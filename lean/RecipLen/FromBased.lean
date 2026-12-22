-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Glue
public import RecipLen.Reparam
public import RecipLen.Section3.Triple
public import RecipLen.Textbook

/-!
Last steps in the proof of Lemma 4.1: from an open cover to the whole free loop space, and from
length back to energy.
-/

@[expose] public section

open CategoryTheory
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RecipLen

/-! ### Maps of pairs -/

section Pairs

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The map of pairs given by a continuous map which respects the subsets. -/
def pairMapOf (f : C(X, Y)) {A B : Set X} {A' B' : Set Y} (h : A ⊆ B) (h' : A' ⊆ B')
    (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') : subsetPair h ⟶ subsetPair h' :=
  SSetPair.homMk
    (TopCat.toSSet.map (TopCat.ofHom ⟨hA.restrict f A A', f.continuous.restrict hA⟩ :
      TopCat.of A ⟶ TopCat.of A'))
    (TopCat.toSSet.map (TopCat.ofHom ⟨hB.restrict f B B', f.continuous.restrict hB⟩ :
      TopCat.of B ⟶ TopCat.of B'))
    (by
      change TopCat.toSSet.map _ ≫ TopCat.toSSet.map (subsetIncl h') =
        TopCat.toSSet.map (subsetIncl h) ≫ TopCat.toSSet.map _
      rw [← Functor.map_comp, ← Functor.map_comp]
      rfl)

theorem pairMapOf_comp (f : C(X, Y)) (g : C(Y, Z)) {A B : Set X} {A' B' : Set Y} {A'' B'' : Set Z}
    (h : A ⊆ B) (h' : A' ⊆ B') (h'' : A'' ⊆ B'') (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B')
    (hA' : Set.MapsTo g A' A'') (hB' : Set.MapsTo g B' B'') :
    pairMapOf f h h' hA hB ≫ pairMapOf g h' h'' hA' hB' =
      pairMapOf (g.comp f) h h'' (hA'.comp hA) (hB'.comp hB) := by
  unfold pairMapOf
  ext1
  · exact (TopCat.toSSet.map_comp _ _).symm
  · exact (TopCat.toSSet.map_comp _ _).symm

/-- The map of pairs depends only on the values on the larger subset. -/
theorem pairMapOf_congr {f g : C(X, Y)} {A B : Set X} {A' B' : Set Y} (h : A ⊆ B) (h' : A' ⊆ B')
    (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') (hA' : Set.MapsTo g A A')
    (hB' : Set.MapsTo g B B') (e : ∀ x ∈ B, f x = g x) :
    pairMapOf f h h' hA hB = pairMapOf g h h' hA' hB' := by
  have e1 : hA.restrict f A A' = hA'.restrict g A A' :=
    funext fun x ↦ Subtype.ext (e x (h x.2))
  have e2 : hB.restrict f B B' = hB'.restrict g B B' := funext fun x ↦ Subtype.ext (e x x.2)
  unfold pairMapOf
  simp only [e1, e2]

variable (k : Type) [Field k]

theorem mapOf_mapOf (f : C(X, Y)) (g : C(Y, Z)) {A B : Set X} {A' B' : Set Y} {A'' B'' : Set Z}
    (h : A ⊆ B) (h' : A' ⊆ B') (h'' : A'' ⊆ B'') (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B')
    (hA' : Set.MapsTo g A' A'') (hB' : Set.MapsTo g B' B'') (j : ℕ) (x : relHomology k h j) :
    relHomologyMapOf k g h' h'' hA' hB' j (relHomologyMapOf k f h h' hA hB j x) =
      relHomologyMapOf k (g.comp f) h h'' (hA'.comp hA) (hB'.comp hB) j x := by
  change (SSetPair.homologyMap (pairMapOf g h' h'' hA' hB') (ModuleCat.of k k) j).hom
      ((SSetPair.homologyMap (pairMapOf f h h' hA hB) (ModuleCat.of k k) j).hom x) =
    (SSetPair.homologyMap (pairMapOf (g.comp f) h h'' _ _) (ModuleCat.of k k) j).hom x
  rw [← pairMapOf_comp f g h h' h'' hA hB hA' hB', SSetPair.homologyMap_comp]
  rfl

theorem mapOf_congr {f g : C(X, Y)} {A B : Set X} {A' B' : Set Y} (h : A ⊆ B) (h' : A' ⊆ B')
    (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') (hA' : Set.MapsTo g A A')
    (hB' : Set.MapsTo g B B') (e : ∀ x ∈ B, f x = g x) (j : ℕ) :
    relHomologyMapOf k f h h' hA hB j = relHomologyMapOf k g h h' hA' hB' j := by
  change (SSetPair.homologyMap (pairMapOf f h h' hA hB) (ModuleCat.of k k) j).hom =
    (SSetPair.homologyMap (pairMapOf g h h' hA' hB') (ModuleCat.of k k) j).hom
  rw [pairMapOf_congr h h' hA hB hA' hB' e]

theorem mapsTo_id_of_subset {A B : Set X} (h : A ⊆ B) :
    Set.MapsTo (ContinuousMap.id X) A B := h

/-- The maps given by inclusions are those given by the identity map. -/
theorem relHomologyMap_eq {A B A' B' : Set X} (h : A ⊆ B) (h' : A' ⊆ B') (hA : A ⊆ A')
    (hB : B ⊆ B') (j : ℕ) :
    relHomologyMap k h h' hA hB j = relHomologyMapOf k (ContinuousMap.id X) h h'
      (mapsTo_id_of_subset hA) (mapsTo_id_of_subset hB) j := rfl

theorem relHomologyMap_self {A B : Set X} (h : A ⊆ B) (j : ℕ) :
    relHomologyMap k h h subset_rfl subset_rfl j = LinearMap.id := by
  have e : subsetPairMap h h subset_rfl subset_rfl = 𝟙 _ := by
    unfold subsetPairMap
    ext1 <;> exact CategoryTheory.Functor.map_id TopCat.toSSet _
  unfold relHomologyMap
  rw [e, SSetPair.homologyMap_id]
  rfl

/-- `H_j(A, A) = 0`. -/
theorem subsingleton_relHomology_self (A : Set X) (j : ℕ) :
    Subsingleton (relHomology k (subset_refl A) j) := by
  have h := relHomology_triple_exact k (subset_refl A) (subset_refl A) j
  rw [relHomologyMap_self, LinearMap.range_id, LinearMap.ker_id] at h
  exact (Submodule.subsingleton_iff k).1 (subsingleton_of_bot_eq_top h.symm)

/-- `H_j(B) → H_j(B, A)` is onto when `A` is a retract of `B`. -/
theorem surjective_of_retraction (r : C(X, X)) {A B : Set X} (h : A ⊆ B) (hr : Set.MapsTo r B A)
    (hrA : ∀ x ∈ A, r x = x) (j : ℕ) :
    Function.Surjective
      (relHomologyMap k (Set.empty_subset B) h (Set.empty_subset A) subset_rfl j) := by
  obtain ⟨w, hw⟩ := triple_shortExact k (Set.empty_subset A) h
  have hepi := hw.epi_g
  let ρ := SSetPair.chainComplexMap (pairMapOf r (Set.empty_subset B) (Set.empty_subset A)
    (Set.mapsTo_empty _ _) hr) (ModuleCat.of k k)
  have hρ : SSetPair.chainComplexMap (subsetPairMap (Set.empty_subset A) (Set.empty_subset B)
      subset_rfl h) (ModuleCat.of k k) ≫ ρ = 𝟙 _ := by
    have e : subsetPairMap (Set.empty_subset A) (Set.empty_subset B) subset_rfl h ≫
        pairMapOf r (Set.empty_subset B) (Set.empty_subset A) (Set.mapsTo_empty _ _) hr = 𝟙 _ := by
      change pairMapOf (ContinuousMap.id X) _ _ (Set.mapsTo_empty _ _) (mapsTo_id_of_subset h) ≫
        _ = _
      rw [pairMapOf_comp, pairMapOf_congr (f := r.comp (ContinuousMap.id X))
        (g := ContinuousMap.id X) _ _ _ _
        (Set.mapsTo_empty _ _) (mapsTo_id_of_subset (subset_refl A)) hrA]
      unfold pairMapOf
      ext1 <;> exact CategoryTheory.Functor.map_id TopCat.toSSet _
    rw [← CategoryTheory.Functor.map_comp, e, CategoryTheory.Functor.map_id]
  let split := ShortComplex.Splitting.ofExactOfRetraction _ hw.exact ρ hρ hepi
  intro x
  refine ⟨(HomologicalComplex.homologyMap split.s j).hom x, ?_⟩
  have hs := congrArg (fun φ ↦ HomologicalComplex.homologyMap φ j) split.s_g
  simp only [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at hs
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hs) x

end Pairs

/-! ### From absolute to relative classes -/

section Relative

variable (k : Type) [Field k] {X : Type} [TopologicalSpace X] {len : X → ℝ}

unseal setHomology setHomologyMap in
theorem FillingProperty.dies' {Y : Set X} {D : ℝ} (h1 : FillingProperty k len Y D) {j : ℕ} {a : ℝ}
    (z : relHomology k (Set.empty_subset (below len Y a)) j)
    (hz : relHomologyMap k _ (Set.empty_subset Y) subset_rfl (below_sub len Y a) j z = 0)
    (h : below len Y a ⊆ below len Y (a + D)) :
    relHomologyMap k _ (Set.empty_subset (below len Y (a + D))) subset_rfl h j z = 0 :=
  h1 j a z hz h

unseal setHomology setHomologyMap in
theorem ResonanceProperty.surjective' {Y : Set X} {χ E : ℝ} (h2 : ResonanceProperty k len Y χ E)
    {j : ℕ} {a : ℝ} (ha : χ * j + E < a) :
    Function.Surjective (relHomologyMap k (Set.empty_subset (below len Y a)) (Set.empty_subset Y)
      subset_rfl (below_sub len Y a) j) :=
  (h2 j a).2 ha

/-- The filling property for the pair of `Y` and a retract `A` which lies below level `a`. -/
theorem FillingProperty.dies_pair {Y : Set X} {D : ℝ} (h1 : FillingProperty k len Y D) {A : Set X}
    (r : C(X, X)) (hr : Set.MapsTo r Y A) (hrA : ∀ x ∈ A, r x = x) {j : ℕ} {a : ℝ}
    (hA : A ⊆ below len Y a) (z : relHomology k hA j)
    (hz : relHomologyMap k hA (hA.trans (below_sub len Y a)) subset_rfl (below_sub len Y a) j z = 0)
    (h : below len Y a ⊆ below len Y (a + D)) :
    relHomologyMap k hA (hA.trans h) subset_rfl h j z = 0 := by
  have hrB : Set.MapsTo r (below len Y a) A := hr.mono_left (below_sub len Y a)
  obtain ⟨y, rfl⟩ := surjective_of_retraction k r hA hrB hrA j z
  -- subtract the part of the class which comes from `A`
  set y' := y - relHomologyMapOf k r (Set.empty_subset (below len Y a))
    (Set.empty_subset (below len Y a)) (Set.mapsTo_empty _ _) (hrB.mono_right hA) j y with hy'
  have e1 : relHomologyMap k (Set.empty_subset _) hA (Set.empty_subset A) subset_rfl j y' =
      relHomologyMap k (Set.empty_subset _) hA (Set.empty_subset A) subset_rfl j y := by
    have hsub := subsingleton_relHomology_self k A j
    have e : relHomologyMap k (Set.empty_subset _) hA (Set.empty_subset A) subset_rfl j
        (relHomologyMapOf k r (Set.empty_subset (below len Y a))
          (Set.empty_subset (below len Y a)) (Set.mapsTo_empty _ _) (hrB.mono_right hA) j y) =
        relHomologyMap k (subset_refl A) hA subset_rfl hA j
          (relHomologyMapOf k r (Set.empty_subset (below len Y a)) (subset_refl A)
            (Set.mapsTo_empty _ _) hrB j y) := by
      rw [relHomologyMap_eq, relHomologyMap_eq, mapOf_mapOf, mapOf_mapOf]
    rw [hy', map_sub, e, Subsingleton.elim (relHomologyMapOf k r _ (subset_refl A) _ hrB j y) 0,
      map_zero, sub_zero]
  have e2 : relHomologyMap k (Set.empty_subset _) (Set.empty_subset Y) subset_rfl
      (below_sub len Y a) j y' = 0 := by
    have hY : A ⊆ Y := hA.trans (below_sub len Y a)
    have hker : relHomologyMap k (Set.empty_subset _) (Set.empty_subset Y) subset_rfl
        (below_sub len Y a) j y ∈ LinearMap.ker
          (relHomologyMap k (Set.empty_subset Y) hY (Set.empty_subset A) subset_rfl j) := by
      rw [LinearMap.mem_ker, ← hz]
      simp only [relHomologyMap_eq, mapOf_mapOf]
    rw [← relHomology_triple_exact k (Set.empty_subset A) hY j] at hker
    obtain ⟨w, hw⟩ := hker
    have e3 : relHomologyMap k (Set.empty_subset _) (Set.empty_subset Y) subset_rfl
        (below_sub len Y a) j (relHomologyMapOf k r (Set.empty_subset (below len Y a))
          (Set.empty_subset (below len Y a)) (Set.mapsTo_empty _ _) (hrB.mono_right hA) j y) =
        relHomologyMapOf k r (Set.empty_subset Y) (Set.empty_subset Y) (Set.mapsTo_empty _ _)
          (hr.mono_right hY) j (relHomologyMap k (Set.empty_subset _) (Set.empty_subset Y)
            subset_rfl (below_sub len Y a) j y) := by
      simp only [relHomologyMap_eq, mapOf_mapOf]
      rfl
    rw [hy', map_sub, e3, ← hw, sub_eq_zero, relHomologyMap_eq, mapOf_mapOf]
    exact LinearMap.congr_fun (mapOf_congr k _ _ _ _ _ _ (fun x hx ↦ (hrA x hx).symm) j) w
  have e4 := h1.dies' k y' e2 h
  rw [← e1]
  have e5 : relHomologyMap k hA (hA.trans h) subset_rfl h j
      (relHomologyMap k (Set.empty_subset _) hA (Set.empty_subset A) subset_rfl j y') =
      relHomologyMap k (Set.empty_subset _) (hA.trans h) (Set.empty_subset A) subset_rfl j
        (relHomologyMap k (Set.empty_subset _) (Set.empty_subset _) subset_rfl h j y') := by
    simp only [relHomologyMap_eq, mapOf_mapOf]
  rw [e5, e4, map_zero]

/-- The surjectivity half of the resonance property for the pair of `Y` and a retract `A`. -/
theorem ResonanceProperty.surjective_pair {Y : Set X} {χ E : ℝ}
    (h2 : ResonanceProperty k len Y χ E) {A : Set X} (r : C(X, X)) (hr : Set.MapsTo r Y A)
    (hrA : ∀ x ∈ A, r x = x) {j : ℕ} {a : ℝ} (hA : A ⊆ below len Y a) (ha : χ * j + E < a) :
    Function.Surjective (relHomologyMap k hA (hA.trans (below_sub len Y a)) subset_rfl
      (below_sub len Y a) j) := by
  intro ξ
  obtain ⟨y, rfl⟩ := surjective_of_retraction k r (hA.trans (below_sub len Y a)) hr hrA j ξ
  obtain ⟨x, rfl⟩ := h2.surjective' k ha y
  refine ⟨relHomologyMap k (Set.empty_subset _) hA (Set.empty_subset A) subset_rfl j x, ?_⟩
  simp only [relHomologyMap_eq, mapOf_mapOf]

end Relative

/-! ### Induction over a finite open cover -/

section Cover

variable {k : Type} [Field k] {X : Type} [TopologicalSpace X] {len : X → ℝ}

theorem FillingProperty.mono {Y : Set X} {D D' : ℝ} (h1 : FillingProperty k len Y D)
    (hD : 0 ≤ D) (h : D ≤ D') : FillingProperty k len Y D' := by
  intro j a z hz h'
  have := h1.dies z hz (below_mono len subset_rfl (by linarith))
  rw [← map_map (below_mono len subset_rfl (by linarith : a ≤ a + D))
    (below_mono len subset_rfl (by linarith : a + D ≤ a + D')), this, map_zero]

theorem ResonanceProperty.mono {Y : Set X} {χ E E' : ℝ} (h2 : ResonanceProperty k len Y χ E)
    (h : E ≤ E') : ResonanceProperty k len Y χ E' :=
  fun j a ↦ ⟨fun ha ↦ (h2 j a).1 (by linarith), fun ha ↦ (h2 j a).2 (by linarith)⟩

unseal setHomology in
theorem subsingleton_setHomology {A : Set X} (hA : A = ∅) (j : ℕ) :
    Subsingleton (setHomology k A j) := by
  subst hA
  exact subsingleton_relHomology_self k ∅ j

theorem properties_empty (χ : ℝ) : FillingProperty k len (∅ : Set X) 0 ∧
    ResonanceProperty k len (∅ : Set X) χ 0 := by
  have hs : ∀ j a, Subsingleton (setHomology k (below len (∅ : Set X) a) j) :=
    fun j a ↦ subsingleton_setHomology (Set.empty_inter _) j
  have hs' : ∀ j, Subsingleton (setHomology k (∅ : Set X) j) :=
    fun j ↦ subsingleton_setHomology rfl j
  refine ⟨fun j a z _ h ↦ ?_, fun j a ↦ ⟨fun _ ↦ LinearMap.ext fun z ↦ ?_, fun _ z ↦ ⟨0, ?_⟩⟩⟩
  · have := hs j a
    rw [Subsingleton.elim z 0, map_zero]
  · have := hs' j
    exact Subsingleton.elim _ _
  · have := hs' j
    exact Subsingleton.elim _ _

/-- Both properties for unions of at most `N` intersections of sets of the family. -/
theorem union_induction (mv : MayerVietoris k X) (hlen : ∀ a : ℝ, IsOpen {x | len x < a})
    (hnonneg : ∀ x, 0 ≤ len x) {ι : Type} (W : ι → Set X) (hW : ∀ i, IsOpen (W i))
    {χ D E : ℝ} (hχ : 0 < χ) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (h1 : ∀ I : Finset ι, I.Nonempty → FillingProperty k len (⋂ i ∈ I, W i) D)
    (h2 : ∀ I : Finset ι, I.Nonempty → ResonanceProperty k len (⋂ i ∈ I, W i) χ E) (N : ℕ) :
    ∀ S : Finset (Finset ι), S.card ≤ N → (∀ I ∈ S, I.Nonempty) →
      ∃ D' ≥ 0, ∃ E' ≥ 0, FillingProperty k len (⋃ I ∈ S, ⋂ i ∈ I, W i) D' ∧
        ResonanceProperty k len (⋃ I ∈ S, ⋂ i ∈ I, W i) χ E' := by
  classical
  have hempty : ∃ D' ≥ (0 : ℝ), ∃ E' ≥ (0 : ℝ),
      FillingProperty k len (⋃ I ∈ (∅ : Finset (Finset ι)), ⋂ i ∈ I, W i) D' ∧
        ResonanceProperty k len (⋃ I ∈ (∅ : Finset (Finset ι)), ⋂ i ∈ I, W i) χ E' := by
    have e : (⋃ I ∈ (∅ : Finset (Finset ι)), ⋂ i ∈ I, W i) = ∅ := by simp
    rw [e]
    exact ⟨0, le_rfl, 0, le_rfl, properties_empty χ⟩
  induction N with
  | zero =>
    intro S hS _
    obtain rfl : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hS)
    exact hempty
  | succ N ih =>
    intro S hS hne
    obtain rfl | ⟨I, hI⟩ := S.eq_empty_or_nonempty
    · exact hempty
    have hcard : (S.erase I).card ≤ N := by
      rw [Finset.card_erase_of_mem hI]; omega
    have hopen : ∀ J : Finset ι, IsOpen (⋂ i ∈ J, W i) :=
      fun J ↦ isOpen_biInter_finset fun i _ ↦ hW i
    obtain ⟨D₁, hD₁, E₁, hE₁, hB1, hB2⟩ :=
      ih (S.erase I) hcard fun J hJ ↦ hne J (Finset.mem_of_mem_erase hJ)
    obtain ⟨D₂, hD₂, E₂, hE₂, hC1, hC2⟩ := ih ((S.erase I).image (I ∪ ·))
      (Finset.card_image_le.trans hcard) (by
        intro J hJ
        obtain ⟨J', -, rfl⟩ := Finset.mem_image.1 hJ
        exact (hne I hI).mono Finset.subset_union_left)
    have eU : (⋃ J ∈ S, ⋂ i ∈ J, W i) =
        (⋂ i ∈ I, W i) ∪ ⋃ J ∈ S.erase I, ⋂ i ∈ J, W i := by
      conv_lhs => rw [← Finset.insert_erase hI]
      rw [Finset.set_biUnion_insert]
    have eI : (⋃ J ∈ (S.erase I).image (I ∪ ·), ⋂ i ∈ J, W i) =
        (⋂ i ∈ I, W i) ∩ ⋃ J ∈ S.erase I, ⋂ i ∈ J, W i := by
      rw [Finset.set_biUnion_finset_image, Set.inter_iUnion₂]
      exact Set.iUnion₂_congr fun J _ ↦ by
        ext x
        simp only [Finset.mem_union, Set.mem_iInter, Set.mem_inter_iff, or_imp, forall_and]
    rw [eI] at hC1 hC2
    rw [eU]
    exact glue k len mv hlen hnonneg (hopen I) (isOpen_biUnion fun J _ ↦ hopen J) hχ
      (hD.trans (le_max_left D D₁)) (hE.trans (le_max_left E E₁)) hD₂ hE₂
      ((h1 I (hne I hI)).mono hD (le_max_left _ _)) ((h2 I (hne I hI)).mono (le_max_left _ _))
      (hB1.mono hD₁ (le_max_right _ _)) (hB2.mono (le_max_right _ _)) hC1 hC2

end Cover

/-- Both properties pass from a finite family of open sets, all of whose intersections have them
with one slope, to the union. -/
theorem cover_induction (k : Type) [Field k] {X : Type} [TopologicalSpace X] (len : X → ℝ)
    (mv : MayerVietoris k X) (hlen : ∀ a : ℝ, IsOpen {x | len x < a}) (hnonneg : ∀ x, 0 ≤ len x)
    {ι : Type} [Finite ι] (W : ι → Set X) (hW : ∀ i, IsOpen (W i)) (hcov : (⋃ i, W i) = Set.univ)
    {χ D E : ℝ} (hχ : 0 < χ) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (h1 : ∀ I : Finset ι, I.Nonempty → FillingProperty k len (⋂ i ∈ I, W i) D)
    (h2 : ∀ I : Finset ι, I.Nonempty → ResonanceProperty k len (⋂ i ∈ I, W i) χ E) :
    ∃ D' ≥ 0, ∃ E' ≥ 0, FillingProperty k len Set.univ D' ∧
      ResonanceProperty k len Set.univ χ E' := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨D', hD', E', hE', h⟩ := union_induction mv hlen hnonneg W hW hχ hD hE h1 h2 _
    (Finset.univ.image fun i : ι ↦ ({i} : Finset ι)) le_rfl (by simp)
  have e : (⋃ I ∈ Finset.univ.image fun i : ι ↦ ({i} : Finset ι), ⋂ i ∈ I, W i) = Set.univ := by
    rw [← hcov]; simp
  rw [e] at h
  exact ⟨D', hD', E', hE', h⟩

namespace FinslerMetric

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

/-- The length of a loop as a real number. -/
def realLength (γ : F.LoopSpace) : ℝ := (F.length γ.1).toReal

theorem length_ne_top' (γ : F.LoopSpace) : F.length γ.1 ≠ ⊤ := by
  rw [F.length_eq_V]
  exact Partition.length_ne_top (F.finite_energy γ) le_rfl zero_le_one le_rfl

theorem sq_length_le_energy (γ : C(ParamCircle, M)) : F.length γ ^ 2 ≤ F.energy γ := by
  have h := Partition.sq_length_div_le (d := F.dist) (curve γ) 0 1
  rw [← F.length_eq_V, ← F.energy_eq_V] at h
  simpa using h

theorem energy_const (x : M) : F.energy (ContinuousMap.const ParamCircle x) = 0 := by
  simp [energy, F.dist_self']

/-- A loop is sent to the constant loop at its base point. -/
def toBasePoint : C(F.LoopSpace, F.LoopSpace) where
  toFun γ := ⟨ContinuousMap.const _ (γ.1 0), by rw [F.energy_const]; exact ENNReal.zero_lt_top⟩
  continuous_toFun := by
    refine continuous_induced_rng.2 ?_
    have h : ((fun γ : F.LoopSpace ↦ (γ.1, F.energy γ.1)) ∘ fun γ : F.LoopSpace ↦
        (⟨ContinuousMap.const _ (γ.1 0), by rw [F.energy_const]; exact ENNReal.zero_lt_top⟩ :
          F.LoopSpace)) = fun γ ↦ (ContinuousMap.const ParamCircle (γ.1 0), 0) :=
      funext fun γ ↦ Prod.ext rfl (F.energy_const _)
    rw [h]
    exact (ContinuousMap.continuous_const'.comp
      ((continuous_eval_const (0 : ParamCircle)).comp F.continuous_val)).prodMk continuous_const

theorem toBasePoint_mem (γ : F.LoopSpace) : F.toBasePoint γ ∈ F.constantLoops :=
  ⟨γ.1 0, fun _ ↦ rfl⟩

theorem toBasePoint_eq {γ : F.LoopSpace} (h : γ ∈ F.constantLoops) : F.toBasePoint γ = γ := by
  obtain ⟨x, hx⟩ := h
  exact Subtype.ext (ContinuousMap.ext fun t ↦ (hx 0).trans (hx t).symm)

theorem realLength_lt_iff (γ : F.LoopSpace) (b : ℝ) :
    F.realLength γ < b ↔ F.length γ.1 < ENNReal.ofReal b :=
  (ENNReal.lt_ofReal_iff_toReal_lt (F.length_ne_top' γ)).symm

/-- The sets of loops of length below `a` are open, as `cover_induction` requires. -/
theorem isOpen_realLength_lt [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (hd : F.DistInducesTopology) (a : ℝ) : IsOpen {γ : F.LoopSpace | F.realLength γ < a} := by
  have h : F.realLength = fun γ ↦ F.ll γ 1 := funext fun γ ↦ by
    rw [realLength, F.length_eq_V]; rfl
  rw [h]
  exact isOpen_lt (F.continuous_ll_one hd) continuous_const

/-- A loop of energy below `a²` has length below `a`. -/
theorem sublevel_subset_below {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    F.sublevel a ⊆ below F.realLength Set.univ a.toReal := by
  refine fun γ hγ ↦ ⟨trivial, (F.realLength_lt_iff γ _).2 ?_⟩
  rw [ENNReal.ofReal_toReal ha]
  exact lt_of_pow_lt_pow_left' 2 ((F.sq_length_le_energy γ.1).trans_lt hγ)

/-- From the length filtration of the free loop space to the energy sublevels relative to the
constant loops, in the form of Lemma 4.1. -/
theorem energy_of_length [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (hd : F.DistInducesTopology) (k : Type) [Field k] (hom : HomotopyInvariance k)
    {C χ D E : ℝ} (hχ : 0 < χ) (hC : χ ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (h1 : FillingProperty k F.realLength Set.univ D)
    (h2 : ResonanceProperty k F.realLength Set.univ χ E) :
    ∃ D' ≥ (0 : ℝ), ∃ E' ≥ (0 : ℝ), ∀ (j : ℕ) (a : ℝ≥0∞) (ha : 0 < a),
      (ENNReal.ofReal (C * j + E') < a → Function.Surjective (F.levelMap k ha le_top j)) ∧
      LinearMap.ker (F.levelMap k ha le_top j) ≤
        LinearMap.ker (F.levelMap k ha (le_self_add : a ≤ a + ENNReal.ofReal D') j) := by
  obtain ⟨Φ, hΦ0, hΦE, -, hΦ1, hΦc⟩ :=
    F.exists_reparametrization hd (η := 1) one_pos ENNReal.one_lt_top
  let g : C(F.LoopSpace, F.LoopSpace) := ⟨fun γ ↦ Φ (1, γ), by fun_prop⟩
  have hgM : Set.MapsTo g F.constantLoops F.constantLoops := fun γ hγ ↦ by
    change Φ (1, γ) ∈ _
    rwa [hΦc 1 γ hγ]
  have hgX : ∀ {c : ℝ} {b : ℝ≥0∞}, ENNReal.ofReal c + 1 ≤ b →
      Set.MapsTo g (below F.realLength Set.univ c) (F.sublevel b) := by
    intro c b hcb γ hγ
    have h := ENNReal.add_lt_add_right ENNReal.one_ne_top ((F.realLength_lt_iff γ c).1 hγ.2)
    exact (hΦ1 γ).trans_lt (ENNReal.pow_lt_pow_left two_ne_zero (h.trans_le hcb))
  have hr : Set.MapsTo F.toBasePoint Set.univ F.constantLoops := fun γ _ ↦ F.toBasePoint_mem γ
  -- the end of the deformation induces the same maps as the inclusions
  have hgen : ∀ {a b : ℝ≥0∞} (ha : 0 < a) (hab : a ≤ b) (hg : Set.MapsTo g (F.sublevel a)
      (F.sublevel b)) (j : ℕ), F.levelMap k ha hab j = relHomologyMapOf k g
        (F.constantLoops_subset ha) (F.constantLoops_subset (ha.trans_le hab)) hgM hg j := by
    intro a b ha hab hg j
    exact hom _ _ (ContinuousMap.id _) g Φ hΦ0 (fun _ ↦ rfl) _ _
      (fun s γ hγ ↦ by rwa [hΦc s γ hγ])
      (fun s γ hγ ↦ F.sublevel_mono hab ((hΦE s γ).trans_lt hγ))
      (mapsTo_id_of_subset subset_rfl) (mapsTo_id_of_subset (F.sublevel_mono hab)) _ _ j
  have htop : Set.univ ⊆ F.sublevel ⊤ := fun γ _ ↦ by
    change F.energy γ.1 < ⊤ ^ 2
    rw [ENNReal.top_pow two_ne_zero]
    exact γ.2
  have hMY : ∀ {c : ℝ}, 0 < c → F.constantLoops ⊆ below F.realLength Set.univ c := fun {c} hc ↦
    (F.constantLoops_subset (ENNReal.ofReal_pos.2 hc)).trans
      ((F.sublevel_subset_below ENNReal.ofReal_ne_top).trans
        (below_mono _ subset_rfl (ENNReal.toReal_ofReal hc.le).le))
  refine ⟨D + 1, by positivity, E + 1, by positivity,
    fun j a ha ↦ ⟨fun hja ξ ↦ ?_, fun z hz ↦ ?_⟩⟩
  · by_cases hat : a = ⊤
    · subst hat
      exact ⟨ξ, LinearMap.congr_fun (relHomologyMap_self k (F.constantLoops_subset ha) j) ξ⟩
    have hC0 : 0 ≤ C := hχ.le.trans hC
    have hb : C * j + (E + 1) < a.toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hat).1 hja
    have hCj : χ * j ≤ C * j := by gcongr
    have hχj : 0 ≤ χ * j := by positivity
    have hpos : 0 < a.toReal - 1 := by linarith
    obtain ⟨w, hw⟩ := h2.surjective_pair k F.toBasePoint hr (fun _ h ↦ F.toBasePoint_eq h)
      (hMY hpos) (j := j) (by linarith)
      (relHomologyMap k (F.constantLoops_subset (ha.trans_le le_top)) (Set.subset_univ _)
        subset_rfl (Set.subset_univ _) j ξ)
    have hga : Set.MapsTo g (below F.realLength Set.univ (a.toReal - 1)) (F.sublevel a) := by
      refine hgX ?_
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add hpos.le zero_le_one, sub_add_cancel,
        ENNReal.ofReal_toReal hat]
    refine ⟨relHomologyMapOf k g (hMY hpos) (F.constantLoops_subset ha) hgM hga j w, ?_⟩
    have hgu : Set.MapsTo g Set.univ (F.sublevel ⊤) := fun _ _ ↦ htop trivial
    have hw' := congrArg (relHomologyMapOf k g (Set.subset_univ _)
      (F.constantLoops_subset (ha.trans_le le_top)) hgM hgu j) hw
    have hid := LinearMap.congr_fun (hgen (ha.trans_le le_top) le_rfl
      (hgu.mono_left (Set.subset_univ _)) j) ξ
    rw [relHomologyMap_eq, relHomologyMap_eq, mapOf_mapOf, mapOf_mapOf] at hw'
    unfold levelMap at hid ⊢
    rw [relHomologyMap_self] at hid
    rw [relHomologyMap_eq, mapOf_mapOf]
    exact hw'.trans hid.symm
  · rw [LinearMap.mem_ker] at hz ⊢
    by_cases hat : a = ⊤
    · subst hat
      have hz' : z = 0 :=
        (LinearMap.congr_fun (relHomologyMap_self k (F.constantLoops_subset ha) j) z).symm.trans hz
      rw [hz', map_zero]
    have hpos : 0 < a.toReal := ENNReal.toReal_pos ha.ne' hat
    have hXY := F.sublevel_subset_below hat
    have hDD : below F.realLength Set.univ a.toReal ⊆ below F.realLength Set.univ (a.toReal + D) :=
      below_mono _ subset_rfl (by linarith)
    have h := h1.dies_pair k F.toBasePoint hr (fun _ h ↦ F.toBasePoint_eq h) (hMY hpos)
      (relHomologyMap k (F.constantLoops_subset ha) (hMY hpos) subset_rfl hXY j z) (by
        have hz' := congrArg (relHomologyMap k (F.constantLoops_subset (ha.trans_le le_top))
          (Set.subset_univ _) subset_rfl (Set.subset_univ _) j) hz
        unfold levelMap at hz'
        rw [map_zero, relHomologyMap_eq, relHomologyMap_eq, mapOf_mapOf] at hz'
        rw [relHomologyMap_eq, relHomologyMap_eq, mapOf_mapOf]
        exact hz') hDD
    have hgb : Set.MapsTo g (below F.realLength Set.univ (a.toReal + D))
        (F.sublevel (a + ENNReal.ofReal (D + 1))) := by
      refine hgX ?_
      rw [ENNReal.ofReal_add hpos.le hD, ENNReal.ofReal_toReal hat,
        ENNReal.ofReal_add hD zero_le_one, ENNReal.ofReal_one, add_assoc]
    have h' := congrArg (relHomologyMapOf k g ((hMY hpos).trans hDD)
      (F.constantLoops_subset (ha.trans_le le_self_add)) hgM hgb j) h
    rw [map_zero, relHomologyMap_eq, relHomologyMap_eq, mapOf_mapOf, mapOf_mapOf] at h'
    rw [hgen ha le_self_add (hgb.mono_left (hXY.trans hDD)) j]
    exact h'

end FinslerMetric

end RecipLen
