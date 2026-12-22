-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Equivariant.Split
public import Mathlib.Algebra.DirectSum.LinearMap
public import Mathlib.LinearAlgebra.DFinsupp

/-!
A crossing in Borel homology: when finitely many disjoint closed pieces are attached to an invariant
set, the groups for a finite group of symmetries split over the pieces, and a symmetry that moves
every piece has trace zero.
-/

@[expose] public section

noncomputable section

namespace RecipLen

section Comparison

/-- Textbook input [Brown, Cohomology of Groups, Chapter VII, Section 5, homology of a group with
coefficients in a chain complex: a weak equivalence of chain complexes of `G`-modules induces
isomorphisms in the homology of `G`]: a map of spaces with an action
of a finite group `G` which induces isomorphisms in ordinary homology induces isomorphisms in the
homology of the Borel constructions. Stated for inclusions of pairs of invariant subsets. The passage
to the Borel spaces is one standard step: `G` acts freely on the space `E` of round circles, so that
`E × B → (E × B)/G` is a covering, and the relative singular chains of `(E × B, E × A)` are free over
the group ring with the chains of the Borel spaces as coinvariants. -/
def BorelComparison (k : Type) [Field k] : Prop :=
  ∀ (G : Subgroup circleIsometries) [Finite G] (Y : Type) [TopologicalSpace Y]
    [MulAction circleIsometries Y] [ContinuousConstSMul circleIsometries Y]
    {A B A' B' : Set Y} (h : A ⊆ B) (h' : A' ⊆ B') (hA : A ⊆ A') (hB : B ⊆ B'),
    IsInvariant G A → IsInvariant G B → IsInvariant G A' → IsInvariant G B' →
    (∀ j, Function.Bijective (relHomologyMap k h h' hA hB j)) →
    ∀ j, Function.Bijective (relHomologyMap k (Borel.above_mono G h) (Borel.above_mono G h')
      (Borel.above_mono G hA) (Borel.above_mono G hB) j)

end Comparison

/-! ### Invariant subsets of the Borel space -/

section Above

variable (G : Subgroup circleIsometries) {Y : Type} [MulAction circleIsometries Y]

theorem above_union (A B : Set Y) :
    Borel.above G (A ∪ B) = Borel.above G A ∪ Borel.above G B := by
  ext z
  constructor
  · rintro ⟨e, y, hy | hy, rfl⟩
    · exact .inl ⟨e, y, hy, rfl⟩
    · exact .inr ⟨e, y, hy, rfl⟩
  · rintro (⟨e, y, hy, rfl⟩ | ⟨e, y, hy, rfl⟩)
    · exact ⟨e, y, .inl hy, rfl⟩
    · exact ⟨e, y, .inr hy, rfl⟩

variable {G}

theorem IsInvariant.compl {A : Set Y} (hA : IsInvariant G A) : IsInvariant G Aᶜ := by
  intro g hg y hy h
  apply hy
  have := hA g⁻¹ (G.inv_mem hg) _ h
  rwa [inv_smul_smul] at this

theorem disjoint_above {A B : Set Y} (hB : IsInvariant G B) (h : Disjoint A B) :
    Disjoint (Borel.above G A) (Borel.above G B) := by
  rw [Set.disjoint_left]
  rintro _ ⟨e, y, hy, rfl⟩ h'
  exact Set.disjoint_left.1 h hy ((Borel.mk_mem_above G hB).1 h')

theorem isClosed_above [TopologicalSpace Y] [ContinuousConstSMul circleIsometries Y] {A : Set Y}
    (hA : IsInvariant G A) (hc : IsClosed A) : IsClosed (Borel.above G A) := by
  have e : (Borel.above G A)ᶜ = (fun p : RoundCircles × Y ↦ Borel.mk G p.1 p.2) ''
      (Set.univ ×ˢ Aᶜ) := by
    ext z
    obtain ⟨⟨x, y⟩, rfl⟩ := Borel.mk_surjective G z
    constructor
    · intro h
      exact ⟨(x, y), ⟨trivial, fun hy ↦ h ⟨x, y, hy, rfl⟩⟩, rfl⟩
    · rintro ⟨⟨x', y'⟩, ⟨-, hy'⟩, h⟩ h'
      rw [← h] at h'
      exact hy' ((Borel.mk_mem_above G hA).1 h')
  rw [← isOpen_compl_iff, e]
  exact Borel.isOpenMap_mk G _ (isOpen_univ.prod hc.isOpen_compl)

end Above

/-! ### Pairs with a middle set -/

section Middle

variable (k : Type) [Field k] {X : Type} [TopologicalSpace X]

/-- `H_j(C, A) → H_j(C, B)` is bijective in every degree when `H(B, A) = 0`. -/
theorem bijective_of_subsingleton {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C)
    (h : ∀ j, Subsingleton (relHomology k hAB j)) (j : ℕ) :
    Function.Bijective (relHomologyMap k (hAB.trans hBC) hBC hAB subset_rfl j) := by
  have := h j
  refine ⟨relHomologyMap_injective_of_subsingleton k hAB hBC j, ?_⟩
  obtain ⟨w, hw⟩ := triple_shortExact k hAB hBC
  rcases j with _ | j
  · have := hw.epi_g
    have := HomologicalComplex.epi_homologyMap_of_epi_of_not_rel (SSetPair.chainComplexMap
      (subsetPairMap (hAB.trans hBC) hBC hAB subset_rfl) (ModuleCat.of k k)) 0 (by simp)
    exact (ModuleCat.epi_iff_surjective _).1 this
  · have hex := hw.homology_exact₃ (j + 1) j rfl
    have hz : CategoryTheory.Limits.IsZero (relHomology k hAB j) := by
      have := h j
      exact ModuleCat.isZero_of_subsingleton _
    have hm := hex.epi_f (hz.eq_of_tgt _ _)
    exact (ModuleCat.epi_iff_surjective _).1 hm

end Middle

/-! ### Splitting, in the form for families of sets -/

section Family

variable {k : Type} [Field k] {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]

/-- The statement that `H_j(C, A)` is the direct sum of the groups `H_j(P i, A)`. -/
def SplitsOver (k : Type) [Field k] {A C : Set X} (P : ι → Set X) (hAP : ∀ i, A ⊆ P i)
    (hAC : A ⊆ C) (hPC : ∀ i, P i ⊆ C) (j : ℕ) : Prop :=
  (∀ v : ∀ i, relHomology k (hAP i) j,
    ∑ i, relHomologyMap k (hAP i) hAC subset_rfl (hPC i) j (v i) = 0 → ∀ i, v i = 0) ∧
  ∀ z : relHomology k hAC j, ∃ v : ∀ i, relHomology k (hAP i) j,
    z = ∑ i, relHomologyMap k (hAP i) hAC subset_rfl (hPC i) j (v i)

theorem splitsOver_pieces (hexc : Excision k) {A C : Set X} (O : ι → Set X)
    (hO : ∀ i, IsClosed (O i)) (hdA : ∀ i, Disjoint A (O i))
    (hd : Pairwise fun i i' ↦ Disjoint (O i) (O i')) (P : ι → Set X) (hP : ∀ i, P i = A ∪ O i)
    (hC : C = addPieces A O Finset.univ) (hAP : ∀ i, A ⊆ P i) (hAC : A ⊆ C) (hPC : ∀ i, P i ⊆ C)
    (j : ℕ) : SplitsOver k P hAP hAC hPC j := by
  obtain rfl : P = fun i ↦ A ∪ O i := funext hP
  subst hC
  have h := split_pieces hexc A O hO hdA hd j Finset.univ
  have e : ∀ v : ∀ i, relHomology k (Set.subset_union_left : A ⊆ A ∪ O i) j,
      ∑ i, pieceMap k A O Finset.univ j i (v i) =
        ∑ i, relHomologyMap k (hAP i) hAC subset_rfl (hPC i) j (v i) := fun v ↦
    Finset.sum_congr rfl fun i _ ↦ by rw [pieceMap_of_mem A O j (Finset.mem_univ i)]
  exact ⟨fun v hv i ↦ h.1 v ((e v).trans hv) i (Finset.mem_univ i), fun z ↦ by
    obtain ⟨v, hv⟩ := h.2 z
    exact ⟨v, hv.trans (e v)⟩⟩

/-- The splitting passes along an isomorphism induced by an inclusion. -/
theorem SplitsOver.of_bijective {A C B : Set X} {P : ι → Set X} {hAP : ∀ i, A ⊆ P i} {hAC : A ⊆ C}
    {hPC : ∀ i, P i ⊆ C} {j : ℕ} (h : SplitsOver k P hAP hAC hPC j) (hCB : C ⊆ B)
    (hb : Function.Bijective (relHomologyMap k hAC (hAC.trans hCB) subset_rfl hCB j)) :
    SplitsOver k P hAP (hAC.trans hCB) (fun i ↦ (hPC i).trans hCB) j := by
  have e : ∀ v : ∀ i, relHomology k (hAP i) j,
      ∑ i, relHomologyMap k (hAP i) (hAC.trans hCB) subset_rfl ((hPC i).trans hCB) j (v i) =
        relHomologyMap k hAC (hAC.trans hCB) subset_rfl hCB j
          (∑ i, relHomologyMap k (hAP i) hAC subset_rfl (hPC i) j (v i)) := fun v ↦ by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      (relHomologyMap_trans k (hAP i) hAC _ subset_rfl (hPC i) subset_rfl hCB j _).symm
  refine ⟨fun v hv ↦ h.1 v ((injective_iff_map_eq_zero _).1 hb.1 _ ((e v).symm.trans hv)),
    fun z ↦ ?_⟩
  obtain ⟨y, rfl⟩ := hb.2 z
  obtain ⟨v, rfl⟩ := h.2 y
  exact ⟨v, (e v).symm⟩

/-- A map that moves every piece to another piece has trace zero. -/
theorem SplitsOver.trace_eq_zero {A C : Set X} {P : ι → Set X} {hAP : ∀ i, A ⊆ P i} {hAC : A ⊆ C}
    {hPC : ∀ i, P i ⊆ C} {j : ℕ} (h : SplitsOver k P hAP hAC hPC j)
    [Module.Finite k (relHomology k hAC j)] (f : C(X, X)) (hA : Set.MapsTo f A A)
    (hC : Set.MapsTo f C C) (τ : ι → ι) (hτ : ∀ i, τ i ≠ i)
    (hP : ∀ i, Set.MapsTo f (P i) (P (τ i))) :
    LinearMap.trace k _ (relHomologyMapOf k f hAC hAC hA hC j) = 0 := by
  classical
  let N : ι → Submodule k (relHomology k hAC j) := fun i ↦
    LinearMap.range (relHomologyMap k (hAP i) hAC subset_rfl (hPC i) j)
  have hind : iSupIndep N := by
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv h0 i hi
    have hv' : ∀ i, ∃ w : relHomology k (hAP i) j,
        relHomologyMap k (hAP i) hAC subset_rfl (hPC i) j w = if i ∈ s then v i else 0 := by
      intro i
      by_cases hi : i ∈ s
      · obtain ⟨w, hw⟩ := hv i hi
        exact ⟨w, by rw [hw]; simp [hi]⟩
      · exact ⟨0, by simp [hi]⟩
    choose w hw using hv'
    have hsum : ∑ i, relHomologyMap k (hAP i) hAC subset_rfl (hPC i) j (w i) = 0 := by
      simp only [hw]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
      exact h0
    have := hw i
    rw [h.1 w hsum i, map_zero] at this
    simpa [hi] using this.symm
  have hsup : iSup N = ⊤ := by
    refine eq_top_iff.2 fun z _ ↦ ?_
    obtain ⟨v, rfl⟩ := h.2 z
    exact Submodule.sum_mem _ fun i _ ↦ (le_iSup N i) ⟨v i, rfl⟩
  refine LinearMap.trace_eq_zero_of_mapsTo_ne
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind hsup) τ hτ fun i ↦ ?_
  rintro _ ⟨v, rfl⟩
  refine ⟨relHomologyMapOf k f (hAP i) (hAP (τ i)) hA (hP i) j v, ?_⟩
  simp only [relHomologyMap_eq, mapOf_mapOf]
  rfl

end Family

/-! ### The crossing for Borel homology -/

section BorelCrossing

variable {k : Type} [Field k] (G : Subgroup circleIsometries) {Y : Type} [TopologicalSpace Y]
  [MulAction circleIsometries Y] [ContinuousConstSMul circleIsometries Y] {ι : Type} [Fintype ι]

theorem above_addPieces (A : Set Y) (O : ι → Set Y) :
    Borel.above G (addPieces A O Finset.univ) =
      addPieces (Borel.above G A) (fun i ↦ Borel.above G (O i)) Finset.univ := by
  unfold addPieces
  rw [above_union]
  congr 1
  ext z
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨e, y, hy, rfl⟩
    obtain ⟨i, hi, hy⟩ := Set.mem_iUnion₂.1 hy
    exact ⟨i, hi, e, y, hy, rfl⟩
  · rintro ⟨i, hi, e, y, hy, rfl⟩
    exact ⟨e, y, Set.mem_iUnion₂.2 ⟨i, hi, hy⟩, rfl⟩

variable {G} [Finite G] {A₀ A B : Set Y} {O : ι → Set Y}

/-- **The equivariant splitting.** Let `A₀ ⊆ A ⊆ B` be invariant, with `H(A, A₀) = 0`, and let the
inclusion of `A` with finitely many disjoint closed invariant pieces into `B` be an isomorphism in
ordinary homology relative to `A`. Then in Borel homology the group of `(B, A₀)` is that of
`(B, A)`, and this is the direct sum over the pieces. -/
theorem borel_splitting (hexc : Excision k) (hcmp : BorelComparison k) (h0 : A₀ ⊆ A) (hAB : A ⊆ B)
    (iA₀ : IsInvariant G A₀) (iA : IsInvariant G A) (iB : IsInvariant G B)
    (iO : ∀ i, IsInvariant G (O i)) (hO : ∀ i, IsClosed (O i)) (hdA : ∀ i, Disjoint A (O i))
    (hd : Pairwise fun i i' ↦ Disjoint (O i) (O i')) (hsub : addPieces A O Finset.univ ⊆ B)
    (hz : ∀ j, Subsingleton (relHomology k h0 j))
    (hin : ∀ j, Function.Bijective (relHomologyMap k
      (Set.subset_union_left : A ⊆ addPieces A O Finset.univ) hAB subset_rfl hsub j)) (j : ℕ) :
    Function.Bijective (relHomologyMap k (Borel.above_mono G (h0.trans hAB)) (Borel.above_mono G hAB)
      (Borel.above_mono G h0) subset_rfl j) ∧
    SplitsOver k (fun i ↦ Borel.above G (A ∪ O i))
      (fun _ ↦ Borel.above_mono G Set.subset_union_left) (Borel.above_mono G hAB)
      (fun i ↦ Borel.above_mono G ((piece_subset (Finset.mem_univ i)).trans hsub)) j := by
  have iU : ∀ i, IsInvariant G (A ∪ O i) := fun i g hg y hy ↦
    hy.imp (iA g hg y) (iO i g hg y)
  have iC : IsInvariant G (addPieces A O Finset.univ) := by
    rintro g hg y (hy | hy)
    · exact .inl (iA g hg y hy)
    · obtain ⟨i, hi, hy⟩ := Set.mem_iUnion₂.1 hy
      exact .inr (Set.mem_iUnion₂.2 ⟨i, hi, iO i g hg y hy⟩)
  refine ⟨hcmp G Y (h0.trans hAB) hAB h0 subset_rfl iA₀ iB iA iB
    (bijective_of_subsingleton k h0 hAB hz) j, ?_⟩
  have h1 : SplitsOver k (fun i ↦ Borel.above G (A ∪ O i))
      (fun _ ↦ Borel.above_mono G Set.subset_union_left)
      (Borel.above_mono G (Set.subset_union_left : A ⊆ addPieces A O Finset.univ))
      (fun i ↦ Borel.above_mono G (piece_subset (Finset.mem_univ i))) j :=
    splitsOver_pieces hexc (fun i ↦ Borel.above G (O i)) (fun i ↦ isClosed_above (iO i) (hO i))
      (fun i ↦ disjoint_above (iO i) (hdA i)) (fun i i' h ↦ disjoint_above (iO i') (hd h)) _
      (fun i ↦ above_union G A (O i)) (above_addPieces G A O) _ _ _ j
  exact h1.of_bijective (Borel.above_mono G hsub)
    (hcmp G Y (Set.subset_union_left : A ⊆ addPieces A O Finset.univ) hAB subset_rfl hsub iA iC iA iB
      hin j)

/-- **Trace zero.** In the situation of the splitting let `g` normalize `G` and move every piece to
a different piece. Then `g` acts with trace zero on the Borel cohomology of `(B, A₀)`. -/
theorem trace_borelTurn_eq_zero (hexc : Excision k) (hcmp : BorelComparison k) (h0 : A₀ ⊆ A)
    (hAB : A ⊆ B) (iA₀ : IsInvariant G A₀) (iA : IsInvariant G A) (iB : IsInvariant G B)
    (iO : ∀ i, IsInvariant G (O i)) (hO : ∀ i, IsClosed (O i)) (hdA : ∀ i, Disjoint A (O i))
    (hd : Pairwise fun i i' ↦ Disjoint (O i) (O i')) (hsub : addPieces A O Finset.univ ⊆ B)
    (hz : ∀ j, Subsingleton (relHomology k h0 j))
    (hin : ∀ j, Function.Bijective (relHomologyMap k
      (Set.subset_union_left : A ⊆ addPieces A O Finset.univ) hAB subset_rfl hsub j)) (j : ℕ)
    [Module.Finite k (borelHomology G k (h0.trans hAB) j)] {g : circleIsometries}
    (hg : g ∈ Subgroup.normalizer (G : Set circleIsometries)) (gA₀ : ∀ y ∈ A₀, g • y ∈ A₀)
    (gA : ∀ y ∈ A, g • y ∈ A) (gB : ∀ y ∈ B, g • y ∈ B) (τ : ι → ι) (hτ : ∀ i, τ i ≠ i)
    (gO : ∀ i, ∀ y ∈ O i, g • y ∈ O (τ i)) :
    LinearMap.trace k _ (borelTurn k (h0.trans hAB) hg gA₀ gB j) = 0 := by
  obtain ⟨hb, hs⟩ := borel_splitting (G := G) hexc hcmp h0 hAB iA₀ iA iB iO hO hdA hd hsub hz hin j
  let e := LinearEquiv.ofBijective _ hb
  have hfin : Module.Finite k (relHomology k (Borel.above_mono G hAB) j) := Module.Finite.equiv e
  have mapsTo : ∀ {S T : Set Y}, (∀ y ∈ S, g • y ∈ T) →
      Set.MapsTo (Borel.turn G g hg) (Borel.above G S) (Borel.above G T) := by
    rintro S T h _ ⟨x, y, hy, rfl⟩
    exact ⟨g • x, g • y, h y hy, rfl⟩
  have h1 := hs.trace_eq_zero (Borel.turn G g hg) (mapsTo gA) (mapsTo gB) τ hτ fun i ↦
    mapsTo fun y hy ↦ hy.imp (gA y) (gO i y)
  have h2 : LinearMap.trace k _ (relHomologyMapOf k (Borel.turn G g hg)
      (Borel.above_mono G (h0.trans hAB)) (Borel.above_mono G (h0.trans hAB)) (mapsTo gA₀)
      (mapsTo gB) j) = 0 := by
    rw [← h1, ← LinearMap.trace_conj' _ e]
    congr 1
    refine LinearMap.ext fun z ↦ ?_
    obtain ⟨y, rfl⟩ := e.surjective z
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    change relHomologyMap k _ _ _ _ j _ = relHomologyMapOf k _ _ _ _ _ j (relHomologyMap k _ _ _ _ j y)
    simp only [relHomologyMap_eq, mapOf_mapOf]
    rfl
  have h3 : borelTurn k (h0.trans hAB) hg gA₀ gB j = Module.Dual.transpose (R := k)
      (relHomologyMapOf k (Borel.turn G g hg) (Borel.above_mono G (h0.trans hAB))
        (Borel.above_mono G (h0.trans hAB)) (mapsTo gA₀) (mapsTo gB) j) :=
    LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by
      rw [Module.Dual.transpose_apply]
      unfold borelTurn relCohomologyMapOf
      rfl
  rw [h3]
  exact (LinearMap.trace_transpose' _).trans h2

end BorelCrossing

end RecipLen
