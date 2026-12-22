-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Glue
public import RecipLen.Section3.Triple

/-!
Filling in each fixed degree for a filtered space, from a finite cover of a filtered space that
contracts level by level. Pure homology: only Mayer-Vietoris sequences and levels.
-/

@[expose] public section

noncomputable section

namespace RecipLen

namespace Fixed

variable {k : Type} [Field k] {X : Type} [TopologicalSpace X] {len : X → ℝ}

theorem map_self {A : Set X} (h : A ⊆ A) {j : ℕ} (z : setHomology k A j) :
    setHomologyMap k h j z = z := by
  rw [setHomologyMap_id]; rfl

theorem relHomologyMap_self_fixed {A B : Set X} (h : A ⊆ B) (hA : A ⊆ A) (hB : B ⊆ B) (j : ℕ)
    (z : relHomology k h j) : relHomologyMap k h h hA hB j z = z := by
  have e : subsetPairMap h h hA hB = CategoryTheory.CategoryStruct.id _ := by
    unfold subsetPairMap
    ext1 <;> exact CategoryTheory.Functor.map_id TopCat.toSSet _
  unfold relHomologyMap
  rw [e, SSetPair.homologyMap_id]
  rfl

theorem subsingleton_empty (j : ℕ) : Subsingleton (setHomology k (∅ : Set X) j) := by
  unfold setHomology
  have h := relHomology_triple_exact k (Set.Subset.refl (∅ : Set X)) (Set.Subset.refl ∅) j
  have e : ∀ z : relHomology k (Set.empty_subset (∅ : Set X)) j, z = 0 := by
    intro z
    have h1 : z ∈ LinearMap.range (relHomologyMap k (Set.Subset.refl (∅ : Set X))
        ((Set.Subset.refl (∅ : Set X)).trans (Set.Subset.refl ∅)) subset_rfl
        (Set.Subset.refl ∅) j) := ⟨z, relHomologyMap_self_fixed _ _ _ j z⟩
    rw [h] at h1
    exact (relHomologyMap_self_fixed _ _ _ j z).symm.trans h1
  exact ⟨fun a b ↦ by rw [e a, e b]⟩

theorem subsingleton_of_empty {A : Set X} (h : A = ∅) (j : ℕ) :
    Subsingleton (setHomology k A j) := by
  subst h; exact subsingleton_empty j

/-- A finitely generated subspace which is exhausted by a monotone family lies in one member. -/
theorem exists_level {E : Type} [AddCommGroup E] [Module k E] {R : Submodule k E} (hR : R.FG)
    (S : ℝ → Submodule k E) (hS : Monotone S) (h : ∀ t ∈ R, ∃ c, 0 ≤ c ∧ t ∈ S c) :
    ∃ c, 0 ≤ c ∧ R ≤ S c := by
  classical
  obtain ⟨s, rfl⟩ := hR
  have h' : ∀ t : E, ∃ c, 0 ≤ c ∧ (t ∈ s → t ∈ S c) := fun t ↦ by
    by_cases ht : t ∈ s
    · obtain ⟨c, hc, hc'⟩ := h t (Submodule.subset_span ht)
      exact ⟨c, hc, fun _ ↦ hc'⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h ht⟩
  choose c hc hc' using h'
  refine ⟨∑ t ∈ s, c t, Finset.sum_nonneg fun t _ ↦ hc t, Submodule.span_le.2 fun t ht ↦ ?_⟩
  exact hS (Finset.single_le_sum (f := c) (fun t _ ↦ hc t) ht) (hc' t ht)

variable (k len) in
/-- Additive filling in degree `j`. -/
def FillAt (Y : Set X) (j : ℕ) : Prop :=
  ∃ β : ℝ, 0 ≤ β ∧ ∀ (a : ℝ) (z : setHomology k (below len Y a) j),
    setHomologyMap k (below_sub len Y a) j z = 0 → ∀ b, a + β ≤ b →
      ∀ h : below len Y a ⊆ below len Y b, setHomologyMap k h j z = 0

variable (k len) in
/-- Additive filling and finite dimension in degree `j`. -/
def Good (Y : Set X) (j : ℕ) : Prop :=
  FillAt k len Y j ∧ Module.Finite k (setHomology k Y j)

variable (k len) in
/-- Homology has compact supports, seen on the levels of a function. -/
structure LevelSupport : Prop where
  onto : ∀ (Y : Set X) (j : ℕ) (z : setHomology k Y j), ∃ c : ℝ, 0 ≤ c ∧
    ∃ w : setHomology k (below len Y c) j, setHomologyMap k (below_sub len Y c) j w = z
  dies : ∀ (Y : Set X) (j : ℕ) (a : ℝ) (z : setHomology k (below len Y a) j),
    setHomologyMap k (below_sub len Y a) j z = 0 → ∃ c : ℝ, 0 ≤ c ∧ a ≤ c ∧
      ∀ h : below len Y a ⊆ below len Y c, setHomologyMap k h j z = 0

theorem zero_of_nonpos (hnn : ∀ x, 0 ≤ len x) {Y : Set X} {a : ℝ} (ha : a ≤ 0) {j : ℕ}
    (z : setHomology k (below len Y a) j) : z = 0 := by
  have : below len Y a = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx ↦ absurd (hnn x) (not_le.2 (lt_of_lt_of_le hx.2 ha))
  have := subsingleton_of_empty (k := k) this j
  exact Subsingleton.elim _ _

/-- A linear map of finite rank on the homology of `Y` has all its values on a finite dimensional
space of classes of one level. -/
theorem range_level (cs : LevelSupport k len) (Y : Set X) (j : ℕ) {E : Type} [AddCommGroup E]
    [Module k E] (T : setHomology k Y j →ₗ[k] E) (hT : (LinearMap.range T).FG) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ W : Submodule k (setHomology k (below len Y c) j), W.FG ∧
      ∀ z, ∃ w ∈ W, T (setHomologyMap k (below_sub len Y c) j w) = T z := by
  obtain ⟨c, hc, hle⟩ := exists_level hT
    (fun c ↦ LinearMap.range (T ∘ₗ setHomologyMap k (below_sub len Y c) j)) (by
      rintro a b hab _ ⟨w, rfl⟩
      refine ⟨setHomologyMap k (below_mono len subset_rfl hab) j w, ?_⟩
      simp only [LinearMap.comp_apply, map_map]) (by
      rintro _ ⟨z, rfl⟩
      obtain ⟨c, hc, w, rfl⟩ := cs.onto Y j z
      exact ⟨c, hc, w, rfl⟩)
  refine ⟨c, hc, ?_⟩
  obtain ⟨s, hs⟩ := hT
  have h' : ∀ t : E, ∃ w : setHomology k (below len Y c) j,
      t ∈ LinearMap.range T → T (setHomologyMap k (below_sub len Y c) j w) = t := fun t ↦ by
    by_cases ht : t ∈ LinearMap.range T
    · obtain ⟨w, hw⟩ := hle ht
      exact ⟨w, fun _ ↦ hw⟩
    · exact ⟨0, fun h ↦ absurd h ht⟩
  choose g hg using h'
  classical
  refine ⟨Submodule.span k (s.image g : Finset _), ⟨_, rfl⟩, fun z ↦ ?_⟩
  have hz : T z ∈ (Submodule.span k (s.image g : Finset _)).map
      (T ∘ₗ setHomologyMap k (below_sub len Y c) j) := by
    have h1 : T z ∈ Submodule.span k (s : Set E) := hs ▸ ⟨z, rfl⟩
    refine (Submodule.span_le.2 fun t ht ↦ ?_) h1
    exact ⟨g t, Submodule.subset_span (by simpa using ⟨t, ht, rfl⟩),
      hg t (hs ▸ Submodule.subset_span ht)⟩
  obtain ⟨w, hw, h⟩ := hz
  exact ⟨w, hw, h⟩

section MV

variable (mv : MayerVietoris k X) (hlen : ∀ a : ℝ, IsOpen {x | len x < a})
  (hnn : ∀ x, 0 ≤ len x) (cs : LevelSupport k len) {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)

include mv hlen hA hB in
theorem split_zero {a b : ℝ} (hab : a ≤ b) (z : setHomology k (below len (A ∪ B) a) 0) :
    ∃ (x : setHomology k (below len A b) 0) (y : setHomology k (below len B b) 0),
      setHomologyMap k (below_mono len subset_rfl hab) 0 z =
        setHomologyMap k (below_mono len Set.subset_union_left le_rfl) 0 x +
        setHomologyMap k (below_mono len Set.subset_union_right le_rfl) 0 y := by
  have oA : ∀ b, IsOpen (below len A b) := fun b ↦ hA.inter (hlen b)
  have oB : ∀ b, IsOpen (below len B b) := fun b ↦ hB.inter (hlen b)
  obtain ⟨x, y, e⟩ := mv.surjective_zero (oA b) (oB b)
    (setHomologyMap k ((below_mono len subset_rfl hab).trans (below_union_sub len A B _)) 0 z)
  refine ⟨x, y, ?_⟩
  have := congrArg (setHomologyMap k (sub_below_union len A B b) 0) e
  rw [map_map, map_add, map_map, map_map] at this
  exact this

include mv hlen hA hB in
/-- A class whose Mayer-Vietoris boundary dies in the intersection splits a little higher. -/
theorem split_succ {i : ℕ} {β : ℝ} (hβ : ∀ (a : ℝ) (z : setHomology k (below len (A ∩ B) a) i),
      setHomologyMap k (below_sub len (A ∩ B) a) i z = 0 → ∀ b, a + β ≤ b →
        ∀ h : below len (A ∩ B) a ⊆ below len (A ∩ B) b, setHomologyMap k h i z = 0)
    {a b : ℝ} (hab : a ≤ b) (hb : a + β ≤ b) (z : setHomology k (below len (A ∪ B) a) (i + 1))
    (hz : mv.δ hA hB i (setHomologyMap k (below_sub len (A ∪ B) a) (i + 1) z) = 0) :
    ∃ (x : setHomology k (below len A b) (i + 1)) (y : setHomology k (below len B b) (i + 1)),
      setHomologyMap k (below_mono len subset_rfl hab) (i + 1) z =
        setHomologyMap k (below_mono len Set.subset_union_left le_rfl) (i + 1) x +
        setHomologyMap k (below_mono len Set.subset_union_right le_rfl) (i + 1) y := by
  have oA : ∀ b, IsOpen (below len A b) := fun b ↦ hA.inter (hlen b)
  have oB : ∀ b, IsOpen (below len B b) := fun b ↦ hB.inter (hlen b)
  set w := mv.δ (oA a) (oB a) i (setHomologyMap k (below_union_sub len A B a) (i + 1) z) with hw
  have hdies : setHomologyMap k (below_sub len (A ∩ B) a) i
      (setHomologyMap k (sub_below_inter len A B a) i w) = 0 := by
    have := mv.natural (oA a) (oB a) hA hB (below_sub len A a) (below_sub len B a) i
      (setHomologyMap k (below_union_sub len A B a) (i + 1) z)
    rw [map_map, hz, ← hw] at this
    rw [map_map, this]
  have hlev := hβ _ _ hdies b hb (below_mono len subset_rfl hab)
  have hzero : mv.δ (oA b) (oB b) i
      (setHomologyMap k (Set.union_subset_union (below_mono len subset_rfl hab)
        (below_mono len subset_rfl hab)) (i + 1)
        (setHomologyMap k (below_union_sub len A B a) (i + 1) z)) = 0 := by
    rw [mv.natural (oA a) (oB a) _ _ (below_mono len subset_rfl hab)
      (below_mono len subset_rfl hab), ← hw]
    have := congrArg (setHomologyMap k (below_inter_sub len A B b) i) hlev
    simpa only [map_map, map_zero] using this
  obtain ⟨x, y, e⟩ := (mv.exact_union _ _ i _).1 hzero
  refine ⟨x, y, ?_⟩
  have := congrArg (setHomologyMap k (sub_below_union len A B b) (i + 1)) e
  simpa only [map_map, map_add] using this

include mv hlen hnn cs hA hB in
/-- Both properties pass to a union. -/
theorem good_union {j : ℕ} (gA : Good k len A j) (gB : Good k len B j)
    (gAB : ∀ i ≤ j, Good k len (A ∩ B) i) : Good k len (A ∪ B) j := by
  have fA := gA.2
  have fB := gB.2
  refine ⟨?_, ?_⟩
  · obtain ⟨βA, hβA0, hβA⟩ := gA.1
    obtain ⟨βB, hβB0, hβB⟩ := gB.1
    have fAB := (gAB j le_rfl).2
    obtain ⟨c, hc, W, -, hW⟩ := range_level cs (A ∩ B) j LinearMap.id
      (IsNoetherian.noetherian _)
    obtain ⟨β, hβ0, hsplit⟩ : ∃ β : ℝ, 0 ≤ β ∧ ∀ (a : ℝ)
        (z : setHomology k (below len (A ∪ B) a) j),
        setHomologyMap k (below_sub len (A ∪ B) a) j z = 0 → ∀ b, a + β ≤ b → ∀ hab : a ≤ b,
        ∃ (x : setHomology k (below len A b) j) (y : setHomology k (below len B b) j),
          setHomologyMap k (below_mono len subset_rfl hab) j z =
            setHomologyMap k (below_mono len Set.subset_union_left le_rfl) j x +
            setHomologyMap k (below_mono len Set.subset_union_right le_rfl) j y := by
      cases j with
      | zero => exact ⟨0, le_rfl, fun a z _ b _ hab ↦ split_zero mv hlen hA hB hab z⟩
      | succ i =>
        obtain ⟨β, hβ0, hβ⟩ := (gAB i i.le_succ).1
        exact ⟨β, hβ0, fun a z hz b hb hab ↦ split_succ mv hlen hA hB hβ hab hb z
          (by rw [hz, map_zero])⟩
    refine ⟨β + c + βA + βB, by positivity, fun a z hz b hb h ↦ ?_⟩
    rcases le_or_gt a 0 with ha | ha
    · rw [zero_of_nonpos hnn ha z, map_zero]
    have h1 : a ≤ a + β + c := by linarith
    obtain ⟨x, y, e⟩ := hsplit a z hz (a + β + c) (by linarith) h1
    have hsum : setHomologyMap k Set.subset_union_left j
          (setHomologyMap k (below_sub len A (a + β + c)) j x) +
        setHomologyMap k Set.subset_union_right j
          (setHomologyMap k (below_sub len B (a + β + c)) j y) = 0 := by
      have := congrArg (setHomologyMap k (below_sub len (A ∪ B) (a + β + c)) j) e
      simp only [map_map, map_add] at this ⊢
      rw [← this, hz]
    obtain ⟨ζ, h2, h3⟩ := (mv.exact_sum hA hB j _ _).1 hsum
    obtain ⟨v, -, hv⟩ := hW ζ
    simp only [LinearMap.id_apply] at hv
    have hcb : c ≤ a + β + c := by linarith
    have hx := hβA (a + β + c) (x - setHomologyMap k (below_mono len Set.inter_subset_left hcb) j v)
      (by rw [map_sub, ← h2, ← hv, map_map, map_map, sub_self]) b (by linarith)
      (below_mono len subset_rfl (by linarith))
    have hy := hβB (a + β + c) (y + setHomologyMap k (below_mono len Set.inter_subset_right hcb) j v)
      (by
        have : setHomologyMap k (below_sub len B (a + β + c)) j y =
          -setHomologyMap k Set.inter_subset_right j ζ := by rw [h3, neg_neg]
        rw [map_add, this, ← hv, map_map, map_map, neg_add_cancel]) b (by linarith)
      (below_mono len subset_rfl (by linarith))
    have ex := congrArg (setHomologyMap k
      (below_mono len (Set.subset_union_left : A ⊆ A ∪ B) (le_refl b)) j) hx
    have ey := congrArg (setHomologyMap k
      (below_mono len (Set.subset_union_right : B ⊆ A ∪ B) (le_refl b)) j) hy
    have ez := congrArg (setHomologyMap k
      (below_mono len (subset_refl (A ∪ B)) (show a + β + c ≤ b by linarith)) j) e
    simp only [map_map, map_add, map_sub, map_zero] at ex ey ez
    rw [ez, sub_eq_zero.1 ex]
    exact (add_comm _ _).trans ey
  · cases j with
    | zero =>
      refine Module.Finite.of_surjective ((setHomologyMap k (Set.subset_union_left : A ⊆ A ∪ B) 0).coprod
        (setHomologyMap k (Set.subset_union_right : B ⊆ A ∪ B) 0)) fun z ↦ ?_
      obtain ⟨x, y, e⟩ := mv.surjective_zero hA hB z
      exact ⟨(x, y), by rw [e]; rfl⟩
    | succ i =>
      have fAB := (gAB i i.le_succ).2
      have : IsNoetherian k (setHomology k (A ∪ B) (i + 1)) :=
        isNoetherian_of_range_eq_ker
          ((setHomologyMap k (Set.subset_union_left : A ⊆ A ∪ B) (i + 1)).coprod
            (setHomologyMap k (Set.subset_union_right : B ⊆ A ∪ B) (i + 1))) (mv.δ hA hB i) (by
          ext z
          rw [LinearMap.mem_ker, mv.exact_union hA hB i z]
          constructor
          · rintro ⟨⟨x, y⟩, rfl⟩; exact ⟨x, y, rfl⟩
          · rintro ⟨x, y, rfl⟩; exact ⟨(x, y), rfl⟩)
      infer_instance

include mv hlen cs hA hB in
/-- Every class of a union splits a little higher, up to a finite dimensional space of classes of
one level. -/
theorem split_mod {j : ℕ} (gAB : ∀ i < j, Good k len (A ∩ B) i) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ W : Submodule k (setHomology k (below len (A ∪ B) K) j), W.FG ∧
      ∀ (a : ℝ), 0 < a → ∀ (z : setHomology k (below len (A ∪ B) a) j) (b : ℝ), a + K ≤ b →
        ∀ (hab : a ≤ b) (hKb : K ≤ b), ∃ w ∈ W,
        ∃ (x : setHomology k (below len A b) j) (y : setHomology k (below len B b) j),
          setHomologyMap k (below_mono len subset_rfl hab) j z =
            setHomologyMap k (below_mono len Set.subset_union_left le_rfl) j x +
            setHomologyMap k (below_mono len Set.subset_union_right le_rfl) j y +
            setHomologyMap k (below_mono len subset_rfl hKb) j w := by
  cases j with
  | zero =>
    refine ⟨0, le_rfl, ⊥, Submodule.fg_bot, fun a ha z b hb hab hKb ↦ ⟨0, Submodule.zero_mem _, ?_⟩⟩
    obtain ⟨x, y, e⟩ := split_zero mv hlen hA hB hab z
    exact ⟨x, y, by rw [e, map_zero, add_zero]⟩
  | succ i =>
    obtain ⟨β, hβ0, hβ⟩ := (gAB i i.lt_succ_self).1
    have fAB := (gAB i i.lt_succ_self).2
    obtain ⟨c, hc, W, hWf, hW⟩ := range_level cs (A ∪ B) (i + 1) (mv.δ hA hB i)
      (IsNoetherian.noetherian _)
    have hcK : c ≤ c + β := by linarith
    refine ⟨c + β, by positivity, W.map (setHomologyMap k (below_mono len subset_rfl hcK) (i + 1)),
      hWf.map _, fun a ha z b hb hab hKb ↦ ?_⟩
    obtain ⟨w, hw, e⟩ := hW (setHomologyMap k (below_sub len (A ∪ B) a) (i + 1) z)
    have h1 : a ≤ a + c := by linarith
    have h2 : c ≤ a + c := by linarith
    have h3 : a + c ≤ b := by linarith
    have h4 : a + c + β ≤ b := by linarith
    obtain ⟨x, y, e'⟩ := split_succ mv hlen hA hB hβ h3 h4 (setHomologyMap k (below_mono len subset_rfl h1) (i + 1) z -
        setHomologyMap k (below_mono len subset_rfl h2) (i + 1) w)
      (by rw [map_sub, map_sub, map_map, map_map, e, sub_self])
    refine ⟨_, ⟨w, hw, rfl⟩, x, y, ?_⟩
    rw [← e', map_sub, map_map, map_map, map_map, sub_add_cancel]

end MV

/-! ### The union over a list -/

variable {ι : Type} (A : ι → Set X)

/-- The union of the sets named in a list. -/
def U : List ι → Set X
  | [] => ∅
  | i :: l => A i ∪ U l

theorem U_open (hA : ∀ i, IsOpen (A i)) : ∀ l, IsOpen (U A l)
  | [] => isOpen_empty
  | i :: l => (hA i).union (U_open hA l)

omit [TopologicalSpace X] in
theorem mem_U {l : List ι} {x : X} : x ∈ U A l ↔ ∃ i ∈ l, x ∈ A i := by
  induction l with
  | nil => simp [U]
  | cons i l ih => simp [U, ih]

theorem good_empty {Y : Set X} (h : Y = ∅) (j : ℕ) : Good k len Y j := by
  have h1 := subsingleton_of_empty (k := k) h j
  refine ⟨⟨0, le_rfl, fun a z _ b _ hab ↦ ?_⟩, inferInstance⟩
  have h2 : below len Y a = ∅ := by rw [h]; exact Set.empty_inter _
  have := subsingleton_of_empty (k := k) h2 j
  rw [Subsingleton.elim z 0, map_zero]

/-- Both properties for the traces of all finite unions, from the members of a family closed under
intersection. -/
theorem good_list (mv : MayerVietoris k X) (hlen : ∀ a : ℝ, IsOpen {x | len x < a})
    (hnn : ∀ x, 0 ≤ len x) (cs : LevelSupport k len) (hA : ∀ i, IsOpen (A i))
    (𝔅 : Set (Set X)) (hopen : ∀ Y ∈ 𝔅, IsOpen Y) (hcl : ∀ Y ∈ 𝔅, ∀ i, Y ∩ A i ∈ 𝔅) {N : ℕ}
    (hg : ∀ Y ∈ 𝔅, ∀ j < N, Good k len Y j) (l : List ι) :
    ∀ Y ∈ 𝔅, ∀ j < N, Good k len (Y ∩ U A l) j := by
  induction l with
  | nil => exact fun Y _ j _ ↦ good_empty (Set.inter_empty _) j
  | cons i l ih =>
    intro Y hY j hj
    have e : Y ∩ U A (i :: l) = (Y ∩ A i) ∪ (Y ∩ U A l) := Set.inter_union_distrib_left _ _ _
    have e' : (Y ∩ A i) ∩ (Y ∩ U A l) = (Y ∩ A i) ∩ U A l := by
      ext x; simp only [Set.mem_inter_iff]; tauto
    rw [e]
    refine good_union mv hlen hnn cs ((hopen Y hY).inter (hA i))
      ((hopen Y hY).inter (U_open A hA l)) (hg _ (hcl Y hY i) j hj) (ih Y hY j hj) fun i' hi' ↦ ?_
    rw [e']
    exact ih _ (hcl Y hY i) i' (lt_of_le_of_lt hi' hj)

end Fixed

end RecipLen
