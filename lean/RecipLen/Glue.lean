-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.LoopSpace
public import Mathlib.Tactic

/-!
Gluing the filling and resonance bounds along a union of two open sets.
-/

@[expose] public section

noncomputable section

namespace RecipLen

variable (k : Type) [Field k] {X : Type} [TopologicalSpace X]

/-- Singular homology `H_j(A; k)` of a subset. -/
def setHomology (A : Set X) (j : ℕ) : ModuleCat.{0} k := relHomology k (Set.empty_subset A) j

/-- The map in homology induced by an inclusion of subsets. -/
def setHomologyMap {A B : Set X} (h : A ⊆ B) (j : ℕ) : setHomology k A j →ₗ[k] setHomology k B j :=
  relHomologyMap k (Set.empty_subset A) (Set.empty_subset B) subset_rfl h j

theorem setHomologyMap_id (A : Set X) (j : ℕ) :
    setHomologyMap k (subset_refl A) j = LinearMap.id := by
  have h : subsetPairMap (Set.empty_subset A) (Set.empty_subset A) subset_rfl (subset_refl A) =
      CategoryTheory.CategoryStruct.id _ := by
    unfold subsetPairMap
    ext1 <;> exact CategoryTheory.Functor.map_id TopCat.toSSet _
  unfold setHomologyMap relHomologyMap
  rw [h, SSetPair.homologyMap_id]
  rfl

theorem setHomologyMap_comp {A B C : Set X} (h : A ⊆ B) (h' : B ⊆ C) (j : ℕ) :
    setHomologyMap k (h.trans h') j = (setHomologyMap k h' j).comp (setHomologyMap k h j) := by
  have e : subsetPairMap (Set.empty_subset A) (Set.empty_subset C) subset_rfl (h.trans h') =
      CategoryTheory.CategoryStruct.comp
        (subsetPairMap (Set.empty_subset A) (Set.empty_subset B) subset_rfl h)
        (subsetPairMap (Set.empty_subset B) (Set.empty_subset C) subset_rfl h') := by
    unfold subsetPairMap
    ext1
    · exact TopCat.toSSet.map_comp (subsetIncl subset_rfl) (subsetIncl subset_rfl)
    · exact TopCat.toSSet.map_comp (subsetIncl h) (subsetIncl h')
  unfold setHomologyMap relHomologyMap
  rw [e, SSetPair.homologyMap_comp]
  rfl

attribute [irreducible] setHomology setHomologyMap

variable (X) in
/-- Textbook input: the Mayer-Vietoris sequence of two open sets, natural for inclusions. -/
structure MayerVietoris where
  δ : ∀ {A B : Set X}, IsOpen A → IsOpen B → ∀ j : ℕ,
    setHomology k (A ∪ B) (j + 1) →ₗ[k] setHomology k (A ∩ B) j
  exact_union : ∀ {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) (j : ℕ)
    (z : setHomology k (A ∪ B) (j + 1)), δ hA hB j z = 0 ↔
      ∃ (x : setHomology k A (j + 1)) (y : setHomology k B (j + 1)),
        z = setHomologyMap k (Set.subset_union_left : A ⊆ A ∪ B) (j + 1) x +
          setHomologyMap k (Set.subset_union_right : B ⊆ A ∪ B) (j + 1) y
  exact_inter : ∀ {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) (j : ℕ)
    (w : setHomology k (A ∩ B) j), (∃ z, δ hA hB j z = w) ↔
      setHomologyMap k (Set.inter_subset_left : A ∩ B ⊆ A) j w = 0 ∧
        setHomologyMap k (Set.inter_subset_right : A ∩ B ⊆ B) j w = 0
  exact_sum : ∀ {A B : Set X}, IsOpen A → IsOpen B → ∀ (j : ℕ)
    (x : setHomology k A j) (y : setHomology k B j),
      setHomologyMap k (Set.subset_union_left : A ⊆ A ∪ B) j x +
          setHomologyMap k (Set.subset_union_right : B ⊆ A ∪ B) j y = 0 ↔
        ∃ w : setHomology k (A ∩ B) j, setHomologyMap k (Set.inter_subset_left : A ∩ B ⊆ A) j w = x ∧
          setHomologyMap k (Set.inter_subset_right : A ∩ B ⊆ B) j w = -y
  surjective_zero : ∀ {A B : Set X}, IsOpen A → IsOpen B → ∀ z : setHomology k (A ∪ B) 0,
    ∃ (x : setHomology k A 0) (y : setHomology k B 0),
      z = setHomologyMap k (Set.subset_union_left : A ⊆ A ∪ B) 0 x +
        setHomologyMap k (Set.subset_union_right : B ⊆ A ∪ B) 0 y
  natural : ∀ {A B A' B' : Set X} (hA : IsOpen A) (hB : IsOpen B) (hA' : IsOpen A')
    (hB' : IsOpen B') (h : A ⊆ A') (h' : B ⊆ B') (j : ℕ) (z : setHomology k (A ∪ B) (j + 1)),
      δ hA' hB' j (setHomologyMap k (Set.union_subset_union h h') (j + 1) z) =
        setHomologyMap k (Set.inter_subset_inter h h') j (δ hA hB j z)

variable (len : X → ℝ)

/-- The part of `Y` below level `a`. -/
def below (Y : Set X) (a : ℝ) : Set X := Y ∩ {x | len x < a}

/-- (P1): a class below `a` which dies in `Y` dies below `a + D`. -/
def FillingProperty (Y : Set X) (D : ℝ) : Prop :=
  ∀ (j : ℕ) (a : ℝ) (z : setHomology k (below len Y a) j),
    setHomologyMap k (Set.inter_subset_left : below len Y a ⊆ Y) j z = 0 →
    ∀ (h : below len Y a ⊆ below len Y (a + D)), setHomologyMap k h j z = 0

/-- (P2): below the line `χ j - E` the map to the homology of `Y` is zero, above `χ j + E` it is
onto. -/
def ResonanceProperty (Y : Set X) (χ E : ℝ) : Prop :=
  ∀ (j : ℕ) (a : ℝ),
    (a < χ * j - E → setHomologyMap k (Set.inter_subset_left : below len Y a ⊆ Y) j = 0) ∧
    (χ * j + E < a →
      Function.Surjective (setHomologyMap k (Set.inter_subset_left : below len Y a ⊆ Y) j))

variable {k} in
theorem map_map {A B C : Set X} (h : A ⊆ B) (h' : B ⊆ C) {j : ℕ} (x : setHomology k A j) :
    setHomologyMap k h' j (setHomologyMap k h j x) = setHomologyMap k (h.trans h') j x := by
  rw [setHomologyMap_comp k h h']; rfl

omit [TopologicalSpace X] in
theorem below_mono {Y Y' : Set X} (h : Y ⊆ Y') {a b : ℝ} (hab : a ≤ b) :
    below len Y a ⊆ below len Y' b :=
  fun _ hx ↦ ⟨h hx.1, lt_of_lt_of_le hx.2 hab⟩

omit [TopologicalSpace X] in
theorem below_sub (Y : Set X) (a : ℝ) : below len Y a ⊆ Y := Set.inter_subset_left

omit [TopologicalSpace X] in
theorem below_union_sub (A B : Set X) (a : ℝ) :
    below len (A ∪ B) a ⊆ below len A a ∪ below len B a :=
  fun _ hx ↦ hx.1.elim (fun h ↦ .inl ⟨h, hx.2⟩) (fun h ↦ .inr ⟨h, hx.2⟩)

omit [TopologicalSpace X] in
theorem sub_below_union (A B : Set X) (a : ℝ) :
    below len A a ∪ below len B a ⊆ below len (A ∪ B) a :=
  Set.union_subset (below_mono len Set.subset_union_left le_rfl)
    (below_mono len Set.subset_union_right le_rfl)

omit [TopologicalSpace X] in
theorem below_inter_sub (A B : Set X) (a : ℝ) :
    below len (A ∩ B) a ⊆ below len A a ∩ below len B a :=
  fun _ hx ↦ ⟨⟨hx.1.1, hx.2⟩, ⟨hx.1.2, hx.2⟩⟩

omit [TopologicalSpace X] in
theorem sub_below_inter (A B : Set X) (a : ℝ) :
    below len A a ∩ below len B a ⊆ below len (A ∩ B) a :=
  fun _ hx ↦ ⟨⟨hx.1.1, hx.2.1⟩, hx.1.2⟩

variable {k len}

theorem FillingProperty.dies {Y : Set X} {D : ℝ} (hY : FillingProperty k len Y D) {j : ℕ} {a : ℝ}
    (z : setHomology k (below len Y a) j) (hz : setHomologyMap k (below_sub len Y a) j z = 0)
    (h : below len Y a ⊆ below len Y (a + D)) : setHomologyMap k h j z = 0 :=
  hY j a z hz h

theorem ResonanceProperty.dies {Y : Set X} {χ E : ℝ} (hY : ResonanceProperty k len Y χ E) {j : ℕ}
    {a : ℝ} (h : a < χ * j - E) (z : setHomology k (below len Y a) j) :
    setHomologyMap k (below_sub len Y a) j z = 0 :=
  LinearMap.congr_fun ((hY j a).1 h) z

theorem ResonanceProperty.onto {Y : Set X} {χ E : ℝ} (hY : ResonanceProperty k len Y χ E) {j : ℕ}
    {a : ℝ} (h : χ * j + E < a) (x : setHomology k Y j) :
    ∃ v : setHomology k (below len Y a) j, setHomologyMap k (below_sub len Y a) j v = x :=
  (hY j a).2 h x

/-- A class of the union below `a` whose Mayer-Vietoris boundary dies in the intersection splits,
at level `a + D'`, into a class of `A` and a class of `B`. -/
theorem split_level (mv : MayerVietoris k X) (hlen : ∀ a : ℝ, IsOpen {x | len x < a})
    {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) {χ D' E' : ℝ} (hD' : 0 ≤ D')
    (hAB1 : FillingProperty k len (A ∩ B) D') (hAB2 : ResonanceProperty k len (A ∩ B) χ E')
    (j : ℕ) (a : ℝ) (z : setHomology k (below len (A ∪ B) a) j)
    (hz : setHomologyMap k (below_sub len (A ∪ B) a) j z = 0 ∨
      a < χ * j - (E' + χ)) :
    ∃ (x : setHomology k (below len A (a + D')) j) (y : setHomology k (below len B (a + D')) j),
      setHomologyMap k (below_mono len subset_rfl (by linarith)) j z =
        setHomologyMap k (below_mono len Set.subset_union_left le_rfl) j x +
        setHomologyMap k (below_mono len Set.subset_union_right le_rfl) j y := by
  have ha : a ≤ a + D' := by linarith
  have oA : ∀ b, IsOpen (below len A b) := fun b ↦ hA.inter (hlen b)
  have oB : ∀ b, IsOpen (below len B b) := fun b ↦ hB.inter (hlen b)
  cases j with
  | zero =>
    obtain ⟨x, y, e⟩ := mv.surjective_zero (oA (a + D')) (oB (a + D'))
      (setHomologyMap k ((below_mono len subset_rfl ha).trans (below_union_sub len A B _)) 0 z)
    refine ⟨x, y, ?_⟩
    have := congrArg (setHomologyMap k (sub_below_union len A B (a + D')) 0) e
    simpa only [map_map, map_add] using this
  | succ i =>
    set w := mv.δ (oA a) (oB a) i (setHomologyMap k (below_union_sub len A B a) (i + 1) z) with hw
    have hdies : setHomologyMap k (below_sub len (A ∩ B) a) i
        (setHomologyMap k (sub_below_inter len A B a) i w) = 0 := by
      rcases hz with hz | hz
      · have := mv.natural (oA a) (oB a) hA hB (below_sub len A a) (below_sub len B a) i
          (setHomologyMap k (below_union_sub len A B a) (i + 1) z)
        rw [map_map, hz, map_zero, ← hw] at this
        rw [map_map, this]
      · have hlt : a < χ * i - E' := by push_cast at hz; linarith
        exact hAB2.dies hlt _
    have hlev := hAB1.dies _ hdies (below_mono len subset_rfl ha)
    have hzero : mv.δ (oA (a + D')) (oB (a + D')) i
        (setHomologyMap k (Set.union_subset_union (below_mono len subset_rfl ha)
          (below_mono len subset_rfl ha)) (i + 1)
          (setHomologyMap k (below_union_sub len A B a) (i + 1) z)) = 0 := by
      rw [mv.natural (oA a) (oB a) _ _ (below_mono len subset_rfl ha)
        (below_mono len subset_rfl ha), ← hw]
      have := congrArg (setHomologyMap k (below_inter_sub len A B (a + D')) i) hlev
      simpa only [map_map, map_zero] using this
    obtain ⟨x, y, e⟩ := (mv.exact_union _ _ i _).1 hzero
    refine ⟨x, y, ?_⟩
    have := congrArg (setHomologyMap k (sub_below_union len A B (a + D')) (i + 1)) e
    simpa only [map_map, map_add] using this

/-- (P1) for the union. -/
theorem glue_filling (mv : MayerVietoris k X) (hlen : ∀ a : ℝ, IsOpen {x | len x < a})
    {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) {χ D E D' E' : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hD' : 0 ≤ D') (hE' : 0 ≤ E')
    (hA1 : FillingProperty k len A D) (hA2 : ResonanceProperty k len A χ E)
    (hB1 : FillingProperty k len B D) (hB2 : ResonanceProperty k len B χ E)
    (hAB1 : FillingProperty k len (A ∩ B) D') (hAB2 : ResonanceProperty k len (A ∩ B) χ E')
    {j : ℕ} {a : ℝ} (z : setHomology k (below len (A ∪ B) a) j)
    (hz : setHomologyMap k (below_sub len (A ∪ B) a) j z = 0)
    (h : below len (A ∪ B) a ⊆ below len (A ∪ B) (a + (D' + E + E' + 1 + D))) :
    setHomologyMap k h j z = 0 := by
  obtain ⟨x, y, e⟩ := split_level mv hlen hA hB hD' hAB1 hAB2 j a z (.inl hz)
  have hsum : setHomologyMap k Set.subset_union_left j
        (setHomologyMap k (below_sub len A (a + D')) j x) +
      setHomologyMap k Set.subset_union_right j
        (setHomologyMap k (below_sub len B (a + D')) j y) = 0 := by
    have := congrArg (setHomologyMap k
      (below_sub len (A ∪ B) (a + D')) j) e
    simp only [map_map, map_add] at this ⊢
    rw [← this, hz]
  set b := a + D' + E + E' + 1 with hb
  have hab : a + D' ≤ b := by linarith
  have hbD : b ≤ b + D := by linarith
  -- a class of the intersection below `b` which corrects both `x` and `y`
  obtain ⟨v, hvx, hvy⟩ : ∃ v : setHomology k (below len (A ∩ B) b) j,
      setHomologyMap k ((below_sub len (A ∩ B) b).trans Set.inter_subset_left) j v =
        setHomologyMap k (below_sub len A (a + D')) j x ∧
      setHomologyMap k ((below_sub len (A ∩ B) b).trans Set.inter_subset_right) j v =
        -setHomologyMap k (below_sub len B (a + D')) j y := by
    by_cases hlow : a + D' < χ * j - E
    · refine ⟨0, ?_, ?_⟩
      · rw [hA2.dies hlow, map_zero]
      · rw [hB2.dies hlow, map_zero, neg_zero]
    · obtain ⟨ζ, h1, h2⟩ := (mv.exact_sum hA hB j _ _).1 hsum
      obtain ⟨v, rfl⟩ := hAB2.onto (a := b) (by linarith) ζ
      rw [map_map] at h1 h2
      exact ⟨v, h1, h2⟩
  have hx := hA1.dies (a := b) (setHomologyMap k (below_mono len subset_rfl hab) j x -
    setHomologyMap k (below_mono len Set.inter_subset_left le_rfl) j v)
    (by rw [map_sub, map_map, map_map, hvx, sub_self]) (below_mono len subset_rfl hbD)
  have hy := hB1.dies (a := b) (setHomologyMap k (below_mono len subset_rfl hab) j y +
    setHomologyMap k (below_mono len Set.inter_subset_right le_rfl) j v)
    (by rw [map_add, map_map, map_map, hvy, add_neg_cancel]) (below_mono len subset_rfl hbD)
  have hle : b + D ≤ a + (D' + E + E' + 1 + D) := by linarith
  have ex := congrArg (setHomologyMap k
    (below_mono len (Set.subset_union_left : A ⊆ A ∪ B) hle) j) hx
  have ey := congrArg (setHomologyMap k
    (below_mono len (Set.subset_union_right : B ⊆ A ∪ B) hle) j) hy
  have ez := congrArg (setHomologyMap k
    (below_mono len (subset_refl (A ∪ B)) (hab.trans (hbD.trans hle))) j) e
  simp only [map_map, map_add, map_sub, map_zero] at ex ey ez
  rw [ez, sub_eq_zero.1 ex]
  exact (add_comm _ _).trans ey

/-- (P2) for the union, the vanishing half. -/
theorem glue_vanishing (mv : MayerVietoris k X) (hlen : ∀ a : ℝ, IsOpen {x | len x < a})
    {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) {χ E D' E' : ℝ} (hD' : 0 ≤ D')
    (hA2 : ResonanceProperty k len A χ E) (hB2 : ResonanceProperty k len B χ E)
    (hAB1 : FillingProperty k len (A ∩ B) D') (hAB2 : ResonanceProperty k len (A ∩ B) χ E')
    {j : ℕ} {a : ℝ} (h1 : a < χ * j - (E' + χ)) (h2 : a + D' < χ * j - E)
    (z : setHomology k (below len (A ∪ B) a) j) :
    setHomologyMap k (below_sub len (A ∪ B) a) j z = 0 := by
  obtain ⟨x, y, e⟩ := split_level mv hlen hA hB hD' hAB1 hAB2 j a z (.inr h1)
  have hx : setHomologyMap k (below_sub len A (a + D')) j x = 0 :=
    hA2.dies h2 x
  have hy : setHomologyMap k (below_sub len B (a + D')) j y = 0 :=
    hB2.dies h2 y
  have ex := congrArg (setHomologyMap k (Set.subset_union_left : A ⊆ A ∪ B) j) hx
  have ey := congrArg (setHomologyMap k (Set.subset_union_right : B ⊆ A ∪ B) j) hy
  have ez := congrArg (setHomologyMap k
    (below_sub len (A ∪ B) (a + D')) j) e
  simp only [map_map, map_add, map_zero] at ex ey ez
  rw [ez, ex, ey, add_zero]

/-- (P2) for the union, the surjectivity half. -/
theorem glue_surjective (mv : MayerVietoris k X) (hlen : ∀ a : ℝ, IsOpen {x | len x < a})
    {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) {χ D E E' : ℝ} (hD : 0 ≤ D)
    (hA1 : FillingProperty k len A D) (hA2 : ResonanceProperty k len A χ E)
    (hB1 : FillingProperty k len B D) (hB2 : ResonanceProperty k len B χ E)
    (hAB2 : ResonanceProperty k len (A ∩ B) χ E')
    {j : ℕ} {a : ℝ} (h1 : χ * j + E < a) (h2 : χ * j - χ + E' + 1 + D ≤ a)
    (ξ : setHomology k (A ∪ B) j) :
    ∃ z, setHomologyMap k (below_sub len (A ∪ B) a) j z = ξ := by
  have oA : ∀ b, IsOpen (below len A b) := fun b ↦ hA.inter (hlen b)
  have oB : ∀ b, IsOpen (below len B b) := fun b ↦ hB.inter (hlen b)
  -- classes coming from `A` and `B` are represented below `a`
  have hsum : ∀ (x : setHomology k A j) (y : setHomology k B j),
      ∃ z, setHomologyMap k (below_sub len (A ∪ B) a) j z =
        setHomologyMap k Set.subset_union_left j x +
          setHomologyMap k Set.subset_union_right j y := by
    intro x y
    obtain ⟨x, rfl⟩ := hA2.onto h1 x
    obtain ⟨y, rfl⟩ := hB2.onto h1 y
    refine ⟨setHomologyMap k (below_mono len Set.subset_union_left le_rfl) j x +
      setHomologyMap k (below_mono len Set.subset_union_right le_rfl) j y, ?_⟩
    simp only [map_map, map_add]
  cases j with
  | zero =>
    obtain ⟨x, y, rfl⟩ := mv.surjective_zero hA hB ξ
    exact hsum x y
  | succ i =>
    set b := χ * i + E' + 1 with hb
    have hbD : b ≤ b + D := by linarith
    have hba : b + D ≤ a := by push_cast at h2; linarith
    obtain ⟨w, hw⟩ := hAB2.onto (a := b) (by linarith) (mv.δ hA hB i ξ)
    obtain ⟨hwA, hwB⟩ := (mv.exact_inter hA hB i _).1 ⟨ξ, hw.symm⟩
    have hA0 := hA1.dies (a := b) (setHomologyMap k (below_mono len Set.inter_subset_left le_rfl) i w)
      (by rw [map_map] at hwA ⊢; exact hwA) (below_mono len subset_rfl hbD)
    have hB0 := hB1.dies (a := b) (setHomologyMap k (below_mono len Set.inter_subset_right le_rfl) i w)
      (by rw [map_map] at hwB ⊢; exact hwB) (below_mono len subset_rfl hbD)
    obtain ⟨u, hu⟩ := (mv.exact_inter (oA (b + D)) (oB (b + D)) i
      (setHomologyMap k ((below_mono len subset_rfl hbD).trans
        (below_inter_sub len A B (b + D))) i w)).2
      ⟨by rw [map_map] at hA0 ⊢; exact hA0, by rw [map_map] at hB0 ⊢; exact hB0⟩
    have hnat := mv.natural (oA (b + D)) (oB (b + D)) hA hB (below_sub len A _)
      (below_sub len B _) i u
    rw [hu, map_map] at hnat
    obtain ⟨x, y, e⟩ := (mv.exact_union hA hB i (ξ - setHomologyMap k
      (Set.union_subset_union (below_sub len A _) (below_sub len B _)) (i + 1) u)).1
      (by rw [map_sub, hnat, ← hw, sub_self])
    obtain ⟨z, hz⟩ := hsum x y
    refine ⟨z + setHomologyMap k ((sub_below_union len A B (b + D)).trans
      (below_mono len subset_rfl hba)) (i + 1) u, ?_⟩
    rw [map_add, hz, ← e, map_map, sub_add_cancel]

variable (k len)

/-- The gluing step in the proof of Lemma 4.1: both properties pass to a union of two open sets,
with the same slope. -/
theorem glue (mv : MayerVietoris k X) (hlen : ∀ a : ℝ, IsOpen {x | len x < a})
    (hnonneg : ∀ x, 0 ≤ len x) {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) {χ : ℝ} (hχ : 0 < χ)
    {D E D' E' : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E) (hD' : 0 ≤ D') (hE' : 0 ≤ E')
    (hA1 : FillingProperty k len A D) (hA2 : ResonanceProperty k len A χ E)
    (hB1 : FillingProperty k len B D) (hB2 : ResonanceProperty k len B χ E)
    (hAB1 : FillingProperty k len (A ∩ B) D') (hAB2 : ResonanceProperty k len (A ∩ B) χ E') :
    ∃ D'' ≥ 0, ∃ E'' ≥ 0, FillingProperty k len (A ∪ B) D'' ∧
      ResonanceProperty k len (A ∪ B) χ E'' := by
  refine ⟨D' + E + E' + 1 + D, by positivity, E + D' + E' + χ + 1 + D, by positivity,
    fun j a z hz h ↦ glue_filling mv hlen hA hB hD hE hD' hE' hA1 hA2 hB1 hB2 hAB1 hAB2 z hz h,
    fun j a ↦ ⟨fun h ↦ LinearMap.ext fun z ↦ ?_, fun h ξ ↦ ?_⟩⟩
  · exact glue_vanishing mv hlen hA hB hD' hA2 hB2 hAB1 hAB2 (by linarith) (by linarith) z
  · exact glue_surjective mv hlen hA hB hD hA1 hA2 hB1 hB2 hAB2 (by linarith) (by linarith) ξ

end RecipLen
