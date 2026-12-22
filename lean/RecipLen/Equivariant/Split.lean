-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Borel
public import RecipLen.FromBased
public import RecipLen.Textbook

/-!
Relative homology of a set to which finitely many disjoint closed pieces are added: it is the direct
sum over the pieces. The same for Borel spaces.
-/

@[expose] public section

open CategoryTheory

noncomputable section

namespace RecipLen

/-! ### Maps of pairs given on the larger subset only -/

section RelMap

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {A B : Set X} {A' B' : Set Y} {A'' B'' : Set Z}

/-- A map of pairs of subsets, defined on the larger subset. -/
def relPairMap (h : A ⊆ B) (h' : A' ⊆ B') (φ : C(B, B')) (hφ : ∀ x : B, x.1 ∈ A → (φ x).1 ∈ A') :
    subsetPair h ⟶ subsetPair h' :=
  SSetPair.homMk
    (TopCat.toSSet.map (TopCat.ofHom ⟨fun x ↦ ⟨(φ ⟨x.1, h x.2⟩).1, hφ _ x.2⟩,
      (continuous_subtype_val.comp (φ.continuous.comp (continuous_inclusion h))).subtype_mk _⟩ :
        TopCat.of A ⟶ TopCat.of A'))
    (TopCat.toSSet.map (TopCat.ofHom φ : TopCat.of B ⟶ TopCat.of B'))
    (by
      change TopCat.toSSet.map _ ≫ TopCat.toSSet.map (subsetIncl h') =
        TopCat.toSSet.map (subsetIncl h) ≫ TopCat.toSSet.map _
      rw [← Functor.map_comp, ← Functor.map_comp]
      rfl)

variable (k : Type) [Field k]

/-- Its map in relative homology. -/
def relMap (h : A ⊆ B) (h' : A' ⊆ B') (φ : C(B, B')) (hφ : ∀ x : B, x.1 ∈ A → (φ x).1 ∈ A') (j : ℕ) :
    relHomology k h j →ₗ[k] relHomology k h' j :=
  (SSetPair.homologyMap (relPairMap h h' φ hφ) (ModuleCat.of k k) j).hom

theorem relMap_relMap (h : A ⊆ B) (h' : A' ⊆ B') (h'' : A'' ⊆ B'') (φ : C(B, B'))
    (hφ : ∀ x : B, x.1 ∈ A → (φ x).1 ∈ A') (ψ : C(B', B''))
    (hψ : ∀ x : B', x.1 ∈ A' → (ψ x).1 ∈ A'') (j : ℕ) (x : relHomology k h j) :
    relMap k h' h'' ψ hψ j (relMap k h h' φ hφ j x) =
      relMap k h h'' (ψ.comp φ) (fun x hx ↦ hψ _ (hφ x hx)) j x := by
  change ((SSetPair.homologyMap (relPairMap h h' φ hφ) (ModuleCat.of k k) j ≫
    SSetPair.homologyMap (relPairMap h' h'' ψ hψ) (ModuleCat.of k k) j).hom x) = _
  rw [← SSetPair.homologyMap_comp]
  have e : relPairMap h h' φ hφ ≫ relPairMap h' h'' ψ hψ =
      relPairMap h h'' (ψ.comp φ) (fun x hx ↦ hψ _ (hφ x hx)) := by
    unfold relPairMap
    ext1
    · exact (TopCat.toSSet.map_comp _ _).symm
    · exact (TopCat.toSSet.map_comp _ _).symm
  rw [e]
  rfl

theorem relMap_id (h : A ⊆ B) {φ : C(B, B)} (hφ : ∀ x : B, x.1 ∈ A → (φ x).1 ∈ A)
    (e : φ = ContinuousMap.id B) (j : ℕ) (x : relHomology k h j) : relMap k h h φ hφ j x = x := by
  subst e
  have e : relPairMap h h (ContinuousMap.id B) hφ = 𝟙 _ := by
    unfold relPairMap
    ext1 <;> exact CategoryTheory.Functor.map_id TopCat.toSSet _
  unfold relMap
  rw [e, SSetPair.homologyMap_id]
  rfl

/-- A homeomorphism of pairs gives a bijection. -/
theorem relMap_bijective (h : A ⊆ B) (h' : A' ⊆ B') (φ : C(B, B'))
    (hφ : ∀ x : B, x.1 ∈ A → (φ x).1 ∈ A') (ψ : C(B', B)) (hψ : ∀ x : B', x.1 ∈ A' → (ψ x).1 ∈ A)
    (e : ψ.comp φ = ContinuousMap.id B) (e' : φ.comp ψ = ContinuousMap.id B') (j : ℕ) :
    Function.Bijective (relMap k h h' φ hφ j) := by
  refine Function.bijective_iff_has_inverse.2 ⟨relMap k h' h ψ hψ j, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [relMap_relMap]; exact relMap_id k h _ e j x
  · rw [relMap_relMap]; exact relMap_id k h' _ e' j x

/-- The inclusion as a continuous map. -/
def inclusionMap {B C : Set X} (h : B ⊆ C) : C(B, C) := ⟨Set.inclusion h, continuous_inclusion h⟩

theorem relHomologyMap_eq_relMap {A B A' B' : Set X} (h : A ⊆ B) (h' : A' ⊆ B') (hA : A ⊆ A')
    (hB : B ⊆ B') (j : ℕ) :
    relHomologyMap k h h' hA hB j = relMap k h h' (inclusionMap hB) (fun _ hx ↦ hA hx) j := rfl

theorem relHomologyMap_trans {A B A' B' A'' B'' : Set X} (h : A ⊆ B) (h' : A' ⊆ B')
    (h'' : A'' ⊆ B'') (hA : A ⊆ A') (hB : B ⊆ B') (hA' : A' ⊆ A'') (hB' : B' ⊆ B'') (j : ℕ)
    (x : relHomology k h j) : relHomologyMap k h' h'' hA' hB' j (relHomologyMap k h h' hA hB j x) =
      relHomologyMap k h h'' (hA.trans hA') (hB.trans hB') j x :=
  relMap_relMap k h h' h'' (inclusionMap hB) (fun _ hx ↦ hA hx) (inclusionMap hB')
    (fun _ hx ↦ hA' hx) j x

end RelMap

/-! ### Excision for subsets that are open in their union -/

section Excision

variable {k : Type} [Field k] {X : Type} [TopologicalSpace X]

/-- Excision for two sets which are open in their union. -/
theorem Excision.relative (hexc : Excision k) {P Q U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hP : P = (P ∪ Q) ∩ U) (hQ : Q = (P ∪ Q) ∩ V) (j : ℕ) :
    Function.Bijective (relHomologyMap k (Set.inter_subset_right : P ∩ Q ⊆ Q)
      (Set.subset_union_left : P ⊆ P ∪ Q) Set.inter_subset_left Set.subset_union_right j) := by
  let v : ↥(P ∪ Q) → X := Subtype.val
  have hP' : IsOpen (v ⁻¹' P) := by
    have : v ⁻¹' P = v ⁻¹' U := by
      ext y
      exact ⟨fun h ↦ (hP.le h).2, fun h ↦ hP.ge ⟨y.2, h⟩⟩
    rw [this]; exact hU.preimage continuous_subtype_val
  have hQ' : IsOpen (v ⁻¹' Q) := by
    have : v ⁻¹' Q = v ⁻¹' V := by
      ext y
      exact ⟨fun h ↦ (hQ.le h).2, fun h ↦ hQ.ge ⟨y.2, h⟩⟩
    rw [this]; exact hV.preimage continuous_subtype_val
  have h0 := hexc ↥(P ∪ Q) (v ⁻¹' P) (v ⁻¹' Q) hP' hQ' j
  let φ : C(↥(v ⁻¹' Q), Q) := ⟨fun y ↦ ⟨y.1.1, y.2⟩, by fun_prop⟩
  let φ' : C(Q, ↥(v ⁻¹' Q)) := ⟨fun x ↦ ⟨⟨x.1, .inr x.2⟩, x.2⟩, by fun_prop⟩
  let χ : C(↥(v ⁻¹' P ∪ v ⁻¹' Q), ↥(P ∪ Q)) := ⟨fun y ↦ y.1, by fun_prop⟩
  let χ' : C(↥(P ∪ Q), ↥(v ⁻¹' P ∪ v ⁻¹' Q)) := ⟨fun x ↦ ⟨x, x.2⟩, by fun_prop⟩
  have b1 := relMap_bijective k (Set.inter_subset_right : v ⁻¹' P ∩ v ⁻¹' Q ⊆ v ⁻¹' Q)
    (Set.inter_subset_right : P ∩ Q ⊆ Q) φ (fun y hy ↦ hy) φ' (fun x hx ↦ hx) rfl rfl j
  have b2 := relMap_bijective k (Set.subset_union_left : v ⁻¹' P ⊆ v ⁻¹' P ∪ v ⁻¹' Q)
    (Set.subset_union_left : P ⊆ P ∪ Q) χ (fun y hy ↦ hy) χ' (fun x hx ↦ hx) rfl rfl j
  have hcomm : ∀ x, relHomologyMap k (Set.inter_subset_right : P ∩ Q ⊆ Q)
      (Set.subset_union_left : P ⊆ P ∪ Q) Set.inter_subset_left Set.subset_union_right j
        (relMap k (Set.inter_subset_right : v ⁻¹' P ∩ v ⁻¹' Q ⊆ v ⁻¹' Q)
          (Set.inter_subset_right : P ∩ Q ⊆ Q) φ (fun y hy ↦ hy) j x) =
        relMap k (Set.subset_union_left : v ⁻¹' P ⊆ v ⁻¹' P ∪ v ⁻¹' Q)
          (Set.subset_union_left : P ⊆ P ∪ Q) χ (fun y hy ↦ hy) j
          (relHomologyMap k (Set.inter_subset_right : v ⁻¹' P ∩ v ⁻¹' Q ⊆ v ⁻¹' Q)
            (Set.subset_union_left : v ⁻¹' P ⊆ v ⁻¹' P ∪ v ⁻¹' Q) Set.inter_subset_left
            Set.subset_union_right j x) := by
    intro x
    exact (relMap_relMap k _ _ (Set.subset_union_left : P ⊆ P ∪ Q) φ (fun y hy ↦ hy)
      (inclusionMap Set.subset_union_right) (fun _ hy ↦ hy.1) j x).trans
        (relMap_relMap k _ (Set.subset_union_left : v ⁻¹' P ⊆ v ⁻¹' P ∪ v ⁻¹' Q) _
          (inclusionMap Set.subset_union_right) (fun _ hy ↦ hy.1) χ (fun y hy ↦ hy) j x).symm
  have b3 : Function.Bijective (fun x ↦ relHomologyMap k (Set.inter_subset_right : P ∩ Q ⊆ Q)
      (Set.subset_union_left : P ⊆ P ∪ Q) Set.inter_subset_left Set.subset_union_right j
        (relMap k (Set.inter_subset_right : v ⁻¹' P ∩ v ⁻¹' Q ⊆ v ⁻¹' Q)
          (Set.inter_subset_right : P ∩ Q ⊆ Q) φ (fun y hy ↦ hy) j x)) := by
    simp only [hcomm]
    exact b2.comp h0
  exact (Function.Bijective.of_comp_iff _ b1).1 b3

/-- Two pieces: `H(C, A) = H(P, A) ⊕ H(Q, A)` when `C = P ∪ Q`, `A = P ∩ Q`, and `P`, `Q` are open
in `C`. -/
theorem split_two (hexc : Excision k) {A P Q C U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hC : P ∪ Q = C) (hA : P ∩ Q = A) (hP : P = C ∩ U) (hQ : Q = C ∩ V) (hAP : A ⊆ P) (hAQ : A ⊆ Q)
    (hPC : P ⊆ C) (hQC : Q ⊆ C) (j : ℕ) :
    (∀ (x : relHomology k hAP j) (y : relHomology k hAQ j),
      relHomologyMap k hAP (hAP.trans hPC) subset_rfl hPC j x +
        relHomologyMap k hAQ (hAP.trans hPC) subset_rfl hQC j y = 0 → x = 0 ∧ y = 0) ∧
    ∀ z : relHomology k (hAP.trans hPC) j, ∃ (x : relHomology k hAP j) (y : relHomology k hAQ j),
      z = relHomologyMap k hAP (hAP.trans hPC) subset_rfl hPC j x +
        relHomologyMap k hAQ (hAP.trans hPC) subset_rfl hQC j y := by
  subst hC hA
  have e1 := hexc.relative hU hV hP hQ j
  have e2 : Function.Bijective (relHomologyMap k hAP hQC hAQ hPC j) := by
    have h := hexc.relative (P := Q) (Q := P) hV hU (by rw [Set.union_comm]; exact hQ)
      (by rw [Set.union_comm]; exact hP) j
    have key : ∀ (S T : Set X) (hS : S = Q ∩ P) (hT : T = Q ∪ P) (a : S ⊆ P) (b : Q ⊆ T)
        (c : S ⊆ Q) (d : P ⊆ T), Function.Bijective (relHomologyMap k a b c d j) := by
      rintro _ _ rfl rfl _ _ _ _; exact h
    exact key _ _ (Set.inter_comm _ _) (Set.union_comm _ _) _ _ _ _
  -- the class of one piece dies relative to that piece
  have z1 : ∀ x : relHomology k hAP j, relHomologyMap k (hAP.trans hPC) hPC hAP subset_rfl j
      (relHomologyMap k hAP (hAP.trans hPC) subset_rfl hPC j x) = 0 := fun x ↦
    LinearMap.mem_ker.1 ((relHomology_triple_exact k hAP hPC j).le ⟨x, rfl⟩)
  have z2 : ∀ y : relHomology k hAQ j, relHomologyMap k (hAP.trans hPC) hQC hAQ subset_rfl j
      (relHomologyMap k hAQ (hAP.trans hPC) subset_rfl hQC j y) = 0 := fun y ↦
    LinearMap.mem_ker.1 ((relHomology_triple_exact k hAQ hQC j).le ⟨y, rfl⟩)
  have c1 : ∀ y : relHomology k hAQ j, relHomologyMap k (hAP.trans hPC) hPC hAP subset_rfl j
      (relHomologyMap k hAQ (hAP.trans hPC) subset_rfl hQC j y) =
        relHomologyMap k hAQ hPC hAP hQC j y := fun y ↦ by
    exact relHomologyMap_trans k _ _ _ _ _ _ _ j _
  have c2 : ∀ x : relHomology k hAP j, relHomologyMap k (hAP.trans hPC) hQC hAQ subset_rfl j
      (relHomologyMap k hAP (hAP.trans hPC) subset_rfl hPC j x) =
        relHomologyMap k hAP hQC hAQ hPC j x := fun x ↦ by
    exact relHomologyMap_trans k _ _ _ _ _ _ _ j _
  refine ⟨fun x y h ↦ ?_, fun z ↦ ?_⟩
  · have hx := congrArg (relHomologyMap k (hAP.trans hPC) hQC hAQ subset_rfl j) h
    rw [map_add, z2, add_zero, c2, map_zero] at hx
    have hy := congrArg (relHomologyMap k (hAP.trans hPC) hPC hAP subset_rfl j) h
    rw [map_add, z1, zero_add, c1, map_zero] at hy
    exact ⟨(injective_iff_map_eq_zero _).1 e2.1 x hx, (injective_iff_map_eq_zero _).1 e1.1 y hy⟩
  · obtain ⟨y, hy⟩ := e1.2 (relHomologyMap k (hAP.trans hPC) hPC hAP subset_rfl j z)
    have hker : z - relHomologyMap k hAQ (hAP.trans hPC) subset_rfl hQC j y ∈
        LinearMap.ker (relHomologyMap k (hAP.trans hPC) hPC hAP subset_rfl j) := by
      rw [LinearMap.mem_ker, map_sub, c1, ← hy, sub_self]
    rw [← relHomology_triple_exact k hAP hPC j] at hker
    obtain ⟨x, hx⟩ := hker
    exact ⟨x, y, by rw [hx, sub_add_cancel]⟩

/-- The set `A` with the pieces `O i`, `i ∈ s`. -/
abbrev addPieces {ι : Type} (A : Set X) (O : ι → Set X) (s : Finset ι) : Set X := A ∪ ⋃ i ∈ s, O i

omit [TopologicalSpace X] in
theorem piece_subset {ι : Type} {A : Set X} {O : ι → Set X} {s : Finset ι} {i : ι} (hi : i ∈ s) :
    A ∪ O i ⊆ addPieces A O s :=
  Set.union_subset_union_right A (Set.subset_biUnion_of_mem (u := O) hi)

open Classical in
/-- The map given by the inclusion of one piece (zero for an index outside `s`). -/
def pieceMap (k : Type) [Field k] {ι : Type} (A : Set X) (O : ι → Set X) (s : Finset ι) (j : ℕ)
    (i : ι) : relHomology k (Set.subset_union_left : A ⊆ A ∪ O i) j →ₗ[k]
      relHomology k (Set.subset_union_left : A ⊆ addPieces A O s) j :=
  if h : i ∈ s then relHomologyMap k _ _ subset_rfl (piece_subset h) j else 0

theorem pieceMap_of_mem {ι : Type} (A : Set X) (O : ι → Set X) {s : Finset ι} (j : ℕ) {i : ι}
    (h : i ∈ s) : pieceMap k A O s j i = relHomologyMap k (Set.subset_union_left : A ⊆ A ∪ O i)
      (Set.subset_union_left : A ⊆ addPieces A O s) subset_rfl (piece_subset h) j := dite_eq_left h

/-- **Splitting over finitely many disjoint closed pieces.** -/
theorem split_pieces (hexc : Excision k) {ι : Type} (A : Set X) (O : ι → Set X)
    (hO : ∀ i, IsClosed (O i)) (hdA : ∀ i, Disjoint A (O i))
    (hd : Pairwise fun i i' ↦ Disjoint (O i) (O i')) (j : ℕ) (s : Finset ι) :
    (∀ v : ∀ i, relHomology k (Set.subset_union_left : A ⊆ A ∪ O i) j,
      ∑ i ∈ s, pieceMap k A O s j i (v i) = 0 → ∀ i ∈ s, v i = 0) ∧
    ∀ z : relHomology k (Set.subset_union_left : A ⊆ addPieces A O s) j,
      ∃ v : ∀ i, relHomology k (Set.subset_union_left : A ⊆ A ∪ O i) j,
        z = ∑ i ∈ s, pieceMap k A O s j i (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ i hi ↦ absurd hi (Finset.notMem_empty i), fun z ↦ ⟨fun _ ↦ 0, ?_⟩⟩
    have key : ∀ (B : Set X) (h : A ⊆ B), B = A → ∀ z : relHomology k h j, z = 0 := by
      intro B h e z
      subst e
      exact @Subsingleton.elim _ (subsingleton_relHomology_self k _ j) _ _
    rw [key _ _ (by simp [addPieces]) z]
    simp
  | insert i s his ih =>
    have hAs : A ⊆ addPieces A O s := Set.subset_union_left
    have hsub : addPieces A O s ⊆ addPieces A O (insert i s) :=
      Set.union_subset_union_right A (Set.biUnion_subset_biUnion_left (Finset.subset_insert i s))
    have hdis : ∀ {x i'}, x ∈ O i → i' ∈ s → x ∉ O i' := fun hx hi' hx' ↦
      Set.disjoint_left.1 (hd (fun h ↦ his (h ▸ hi') : i ≠ _)) hx hx'
    have hmem : ∀ x, x ∈ addPieces A O (insert i s) ↔ x ∈ A ∨ x ∈ O i ∨ ∃ i' ∈ s, x ∈ O i' := by
      intro x; simp [addPieces]
    have hmem' : ∀ x, x ∈ addPieces A O s ↔ x ∈ A ∨ ∃ i' ∈ s, x ∈ O i' := by
      intro x; simp [addPieces]
    have h2 := split_two hexc (A := A) (P := A ∪ O i) (Q := addPieces A O s)
      (C := addPieces A O (insert i s)) (U := (⋃ i' ∈ s, O i')ᶜ) (V := (O i)ᶜ)
      (isClosed_biUnion_finset fun i' _ ↦ hO i').isOpen_compl (hO i).isOpen_compl
      (by ext x; rw [hmem, Set.mem_union, hmem']; simp only [Set.mem_union]; tauto)
      (by
        ext x; rw [Set.mem_inter_iff, hmem']
        refine ⟨fun ⟨h, h'⟩ ↦ ?_, fun h ↦ ⟨.inl h, .inl h⟩⟩
        rcases h with h | h
        · exact h
        · rcases h' with h' | ⟨i', hi', h'⟩
          · exact h'
          · exact absurd h' (hdis h hi'))
      (by
        ext x; rw [Set.mem_inter_iff, hmem]
        simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_iUnion, not_exists, exists_prop, not_and]
        refine ⟨fun h ↦ ⟨by tauto, fun i' hi' hx ↦ ?_⟩, fun ⟨h, h'⟩ ↦ ?_⟩
        · rcases h with h | h
          · exact Set.disjoint_left.1 (hdA i') h hx
          · exact hdis h hi' hx
        · rcases h with h | h | ⟨i', hi', h⟩
          · exact .inl h
          · exact .inr h
          · exact absurd h (h' i' hi'))
      (by
        ext x; rw [Set.mem_inter_iff, hmem, hmem', Set.mem_compl_iff]
        refine ⟨fun h ↦ ⟨by tauto, fun hx ↦ ?_⟩, fun ⟨h, h'⟩ ↦ by tauto⟩
        rcases h with h | ⟨i', hi', h⟩
        · exact Set.disjoint_left.1 (hdA i) h hx
        · exact hdis hx hi' h)
      Set.subset_union_left hAs (piece_subset (Finset.mem_insert_self i s)) hsub j
    -- the sum over `insert i s`
    have hsum : ∀ v : ∀ i, relHomology k (Set.subset_union_left : A ⊆ A ∪ O i) j,
        ∑ i' ∈ insert i s, pieceMap k A O (insert i s) j i' (v i') =
        relHomologyMap k (Set.subset_union_left : A ⊆ A ∪ O i) Set.subset_union_left subset_rfl
          (piece_subset (Finset.mem_insert_self i s)) j (v i) +
        relHomologyMap k hAs Set.subset_union_left subset_rfl hsub j
          (∑ i' ∈ s, pieceMap k A O s j i' (v i')) := by
      intro v
      rw [Finset.sum_insert his, map_sum, pieceMap_of_mem A O j (Finset.mem_insert_self i s)]
      congr 1
      refine Finset.sum_congr rfl fun i' hi' ↦ ?_
      rw [pieceMap_of_mem A O j (Finset.mem_insert_of_mem hi'), pieceMap_of_mem A O j hi']
      exact (relHomologyMap_trans k _ hAs _ subset_rfl (piece_subset hi') subset_rfl hsub j _).symm
    refine ⟨fun v hv ↦ ?_, fun z ↦ ?_⟩
    · rw [hsum] at hv
      obtain ⟨e1, e2⟩ := h2.1 _ _ hv
      intro i' hi'
      rcases Finset.mem_insert.1 hi' with rfl | hi'
      · exact e1
      · exact ih.1 v e2 i' hi'
    · obtain ⟨x, y, hz⟩ := h2.2 z
      obtain ⟨v, hv⟩ := ih.2 y
      refine ⟨Function.update v i x, ?_⟩
      rw [hsum, hz, Function.update_self, hv]
      congr 2
      refine Finset.sum_congr rfl fun i' hi' ↦ ?_
      rw [Function.update_of_ne]
      rintro rfl
      exact his hi'

end Excision

end RecipLen
