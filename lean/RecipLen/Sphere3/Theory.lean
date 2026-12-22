-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Borel
public import RecipLen.Section3.Triple
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
Graded cohomology groups of all pairs in an ordered family of subsets, with restrictions, connecting
maps and the exact sequence of a triple. The groups are the relative singular cohomology groups over
a field, defined as duals of homology.
-/

@[expose] public section

open CategoryTheory

noncomputable section

namespace RecipLen

/-! ### The connecting map of a triple in homology -/

section TripleConn

variable {X : Type} [TopologicalSpace X] (k : Type) [Field k]

/-- The short exact sequence of chain complexes of a triple. -/
def tripleShort {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C) :
    ShortComplex (ChainComplex (ModuleCat.{0} k) ℕ) :=
  ShortComplex.mk _ _ (triple_shortExact k hAB hBC).choose

theorem tripleShort_exact {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C) :
    (tripleShort k hAB hBC).ShortExact :=
  (triple_shortExact k hAB hBC).choose_spec

/-- The connecting map `H_{j+1}(C, B) → H_j(B, A)`. -/
def tripleConn {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C) (j : ℕ) :
    relHomology k hBC (j + 1) →ₗ[k] relHomology k hAB j :=
  ((tripleShort_exact k hAB hBC).δ (j + 1) j (by simp)).hom

theorem range_eq_ker_tripleConn {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C) (j : ℕ) :
    LinearMap.range (relHomologyMap k (hAB.trans hBC) hBC hAB subset_rfl (j + 1)) =
      LinearMap.ker (tripleConn k hAB hBC j) :=
  ((tripleShort_exact k hAB hBC).homology_exact₃ (j + 1) j (by simp)).moduleCat_range_eq_ker

theorem range_tripleConn {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C) (j : ℕ) :
    LinearMap.range (tripleConn k hAB hBC j) =
      LinearMap.ker (relHomologyMap k hAB (hAB.trans hBC) subset_rfl hBC j) :=
  ((tripleShort_exact k hAB hBC).homology_exact₁ (j + 1) j (by simp)).moduleCat_range_eq_ker

theorem relHomologyMap_surjective_zero {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C) :
    Function.Surjective (relHomologyMap k (hAB.trans hBC) hBC hAB subset_rfl 0) := by
  have h := (tripleShort_exact k hAB hBC).epi_g
  have : Epi (HomologicalComplex.homologyMap (tripleShort k hAB hBC).g 0) :=
    HomologicalComplex.epi_homologyMap_of_epi_of_not_rel _ _ (by simp)
  exact (ModuleCat.epi_iff_surjective _).1 this

/-- `H_i(C, B) = 0` when `H_i(B, A) → H_i(C, A)` is onto and `H_{i-1}(B, A) → H_{i-1}(C, A)` is
injective. -/
theorem relHomology_subsingleton_of {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C) (i : ℕ)
    (h1 : Function.Surjective (relHomologyMap k hAB (hAB.trans hBC) subset_rfl hBC i))
    (h2 : ∀ i', i = i' + 1 →
      LinearMap.ker (relHomologyMap k hAB (hAB.trans hBC) subset_rfl hBC i') = ⊥) :
    Subsingleton (relHomology k hBC i) := by
  have e1 : ∀ x, relHomologyMap k (hAB.trans hBC) hBC hAB subset_rfl i x = 0 := by
    intro x
    have : x ∈ LinearMap.range (relHomologyMap k hAB (hAB.trans hBC) subset_rfl hBC i) := h1 x
    rwa [relHomology_triple_exact] at this
  have e2 : Function.Surjective (relHomologyMap k (hAB.trans hBC) hBC hAB subset_rfl i) := by
    cases i with
    | zero => exact relHomologyMap_surjective_zero k hAB hBC
    | succ i =>
      rw [← LinearMap.range_eq_top, range_eq_ker_tripleConn, LinearMap.ker_eq_top,
        ← LinearMap.range_eq_bot, range_tripleConn, h2 i rfl]
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := e2 x
  obtain ⟨y, rfl⟩ := e2 y
  rw [e1, e1]

/-- The map of triples given by inclusions. -/
def tripleMap {A B C A' B' C' : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C) (hAB' : A' ⊆ B')
    (hBC' : B' ⊆ C') (hA : A ⊆ A') (hB : B ⊆ B') (hC : C ⊆ C') :
    tripleShort k hAB hBC ⟶ tripleShort k hAB' hBC' where
  τ₁ := SSetPair.chainComplexMap (subsetPairMap hAB hAB' hA hB) (ModuleCat.of k k)
  τ₂ := SSetPair.chainComplexMap (subsetPairMap (hAB.trans hBC) (hAB'.trans hBC') hA hC)
    (ModuleCat.of k k)
  τ₃ := SSetPair.chainComplexMap (subsetPairMap hBC hBC' hB hC) (ModuleCat.of k k)
  comm₁₂ := by
    change ((SSetPair.chainComplexFunctor _).obj _).map _ ≫
      ((SSetPair.chainComplexFunctor _).obj _).map _ =
      ((SSetPair.chainComplexFunctor _).obj _).map _ ≫
      ((SSetPair.chainComplexFunctor _).obj _).map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  comm₂₃ := by
    change ((SSetPair.chainComplexFunctor _).obj _).map _ ≫
      ((SSetPair.chainComplexFunctor _).obj _).map _ =
      ((SSetPair.chainComplexFunctor _).obj _).map _ ≫
      ((SSetPair.chainComplexFunctor _).obj _).map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl

/-- The connecting map is natural for inclusions of triples. -/
theorem tripleConn_naturality {A B C A' B' C' : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C)
    (hAB' : A' ⊆ B') (hBC' : B' ⊆ C') (hA : A ⊆ A') (hB : B ⊆ B') (hC : C ⊆ C') (j : ℕ)
    (x : relHomology k hBC (j + 1)) :
    relHomologyMap k hAB hAB' hA hB j (tripleConn k hAB hBC j x) =
      tripleConn k hAB' hBC' j (relHomologyMap k hBC hBC' hB hC (j + 1) x) := by
  have h := HomologicalComplex.HomologySequence.δ_naturality
    (tripleMap k hAB hBC hAB' hBC' hA hB hC) (tripleShort_exact k hAB hBC)
    (tripleShort_exact k hAB' hBC') (j + 1) j (by simp)
  exact congrArg (fun f ↦ f.hom x) h

end TripleConn

/-! ### Cohomology of all pairs of an ordered family -/

/-- Cohomology groups `H h j = H^j(X_b, X_a)` for all `h : a ≤ b` in an ordered family, with
restrictions `res`, connecting maps `δ`, and the exact sequence of a triple. -/
structure Coh (k : Type) [Field k] (L : Type) [Preorder L] where
  H : ∀ {a b : L}, a ≤ b → ℕ → Type
  [grp : ∀ {a b : L} (h : a ≤ b) (j : ℕ), AddCommGroup (H h j)]
  [mod : ∀ {a b : L} (h : a ≤ b) (j : ℕ), Module k (H h j)]
  res : ∀ {a b a' b' : L} (h : a ≤ b) (h' : a' ≤ b') (_ : a ≤ a') (_ : b ≤ b') (j : ℕ),
    H h' j →ₗ[k] H h j
  res_self : ∀ {a b : L} (h : a ≤ b) (h1 : a ≤ a) (h2 : b ≤ b) (j : ℕ) (x : H h j),
    res h h h1 h2 j x = x
  res_res : ∀ {a b a' b' a'' b'' : L} (h : a ≤ b) (h' : a' ≤ b') (h'' : a'' ≤ b'')
    (ha : a ≤ a') (hb : b ≤ b') (ha' : a' ≤ a'') (hb' : b' ≤ b'') (j : ℕ) (x : H h'' j),
    res h h' ha hb j (res h' h'' ha' hb' j x) = res h h'' (ha.trans ha') (hb.trans hb') j x
  δ : ∀ {a b c : L} (h : a ≤ b) (h' : b ≤ c) (j : ℕ), H h j →ₗ[k] H h' (j + 1)
  δ_res : ∀ {a b c a' b' c' : L} (h : a ≤ b) (h' : b ≤ c) (g : a' ≤ b') (g' : b' ≤ c')
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (j : ℕ) (x : H g j),
    δ h h' j (res h g ha hb j x) = res h' g' hb hc (j + 1) (δ g g' j x)
  ker_res : ∀ {a b c : L} (h : a ≤ b) (h' : b ≤ c) (j : ℕ),
    LinearMap.ker (res h (h.trans h') le_rfl h' j) =
      LinearMap.range (res (h.trans h') h' h le_rfl j)
  ker_δ : ∀ {a b c : L} (h : a ≤ b) (h' : b ≤ c) (j : ℕ),
    LinearMap.ker (δ h h' j) = LinearMap.range (res h (h.trans h') le_rfl h' j)
  ker_incl : ∀ {a b c : L} (h : a ≤ b) (h' : b ≤ c) (j : ℕ),
    LinearMap.ker (res (h.trans h') h' h le_rfl (j + 1)) = LinearMap.range (δ h h' j)
  ker_incl_zero : ∀ {a b c : L} (h : a ≤ b) (h' : b ≤ c),
    LinearMap.ker (res (h.trans h') h' h le_rfl 0) = ⊥

attribute [instance] Coh.grp Coh.mod

section SetCoh

variable (k : Type) [Field k] {L : Type} [Preorder L] {Z : Type} [TopologicalSpace Z]

theorem ker_dualMap_eq_range_dualMap {k V W U : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U] {f : V →ₗ[k] W} {g : W →ₗ[k] U}
    (h : LinearMap.range f = LinearMap.ker g) :
    LinearMap.ker f.dualMap = LinearMap.range g.dualMap := by
  rw [LinearMap.ker_dualMap_eq_dualAnnihilator_range, LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    h]

theorem relHomologyMap_id' {X : Type} [TopologicalSpace X] {A B : Set X} (h : A ⊆ B) (hA : A ⊆ A)
    (hB : B ⊆ B) (j : ℕ) (x : relHomology k h j) : relHomologyMap k h h hA hB j x = x :=
  LinearMap.congr_fun ((relHomologyMap_eq_mapOf k h h hA hB j).trans
    (relHomologyMapOf_id k h hA hB j)) x

theorem relHomologyMap_comp' {X : Type} [TopologicalSpace X] {A B A' B' A'' B'' : Set X}
    (h : A ⊆ B) (h' : A' ⊆ B') (h'' : A'' ⊆ B'') (hA : A ⊆ A') (hB : B ⊆ B') (hA' : A' ⊆ A'')
    (hB' : B' ⊆ B'') (j : ℕ) (x : relHomology k h j) :
    relHomologyMap k h' h'' hA' hB' j (relHomologyMap k h h' hA hB j x) =
      relHomologyMap k h h'' (hA.trans hA') (hB.trans hB') j x := by
  change ((SSetPair.homologyMap _ (ModuleCat.of k k) j ≫
    SSetPair.homologyMap _ (ModuleCat.of k k) j).hom x) = _
  rw [← SSetPair.homologyMap_comp]
  rfl

/-- The relative singular cohomology of a family of subsets of one space. -/
def setCoh (s : L → Set Z) (hs : Monotone s) : Coh k L where
  H h j := relCohomology k (hs h) j
  res h h' ha hb j := relCohomologyMap k (hs h) (hs h') (hs ha) (hs hb) j
  res_self h h1 h2 j x := by
    refine LinearMap.ext fun y ↦ ?_
    exact congrArg x (relHomologyMap_id' k (hs h) (hs h1) (hs h2) j y)
  res_res h h' h'' ha hb ha' hb' j x := by
    refine LinearMap.ext fun y ↦ ?_
    exact congrArg x (relHomologyMap_comp' k (hs h) (hs h') (hs h'') _ _ _ _ j y)
  δ h h' j := (tripleConn k (hs h) (hs h') j).dualMap
  δ_res h h' g g' ha hb hc j x := by
    refine LinearMap.ext fun y ↦ ?_
    exact congrArg x (tripleConn_naturality k (hs h) (hs h') (hs g) (hs g') (hs ha) (hs hb)
      (hs hc) j y)
  ker_res h h' j := ker_dualMap_eq_range_dualMap (relHomology_triple_exact k (hs h) (hs h') j)
  ker_δ h h' j := ker_dualMap_eq_range_dualMap (range_tripleConn k (hs h) (hs h') j)
  ker_incl h h' j := ker_dualMap_eq_range_dualMap (range_eq_ker_tripleConn k (hs h) (hs h') j)
  ker_incl_zero h h' := LinearMap.ker_eq_bot.2 (LinearMap.dualMap_injective_of_surjective
    (relHomologyMap_surjective_zero k (hs h) (hs h')))

end SetCoh

end RecipLen
