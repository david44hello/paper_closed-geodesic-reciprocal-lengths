-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Borel
public import RecipLen.FromBased
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
The long exact sequence of a triple in relative homology and cohomology, with the connecting map
and its naturality.
-/

@[expose] public section

open CategoryTheory

noncomputable section

namespace RecipLen.Odd

section Homology

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] (k : Type) [Field k]

/-- The connecting map `H_{j+1}(C, B) → H_j(B, A)` of a triple `A ⊆ B ⊆ C`. -/
def bdry {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C) (j : ℕ) :
    relHomology k hBC (j + 1) →ₗ[k] relHomology k hAB j :=
  ((triple_shortExact k hAB hBC).choose_spec.δ (j + 1) j (by simp)).hom

/-- Exactness of `H_{j+1}(C, B) → H_j(B, A) → H_j(C, A)`. -/
theorem range_bdry {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C) (j : ℕ) :
    LinearMap.range (bdry k hAB hBC j) =
      LinearMap.ker (relHomologyMap k hAB (hAB.trans hBC) subset_rfl hBC j) :=
  ((triple_shortExact k hAB hBC).choose_spec.homology_exact₁ (j + 1) j
    (by simp)).moduleCat_range_eq_ker

/-- Exactness of `H_{j+1}(C, A) → H_{j+1}(C, B) → H_j(B, A)`. -/
theorem ker_bdry {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C) (j : ℕ) :
    LinearMap.range (relHomologyMap k (hAB.trans hBC) hBC hAB subset_rfl (j + 1)) =
      LinearMap.ker (bdry k hAB hBC j) :=
  ((triple_shortExact k hAB hBC).choose_spec.homology_exact₃ (j + 1) j
    (by simp)).moduleCat_range_eq_ker

/-- `H_0(C, A) → H_0(C, B)` is onto. -/
theorem relHomologyMap_zero_surjective {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C) :
    Function.Surjective (relHomologyMap k (hAB.trans hBC) hBC hAB subset_rfl 0) := by
  obtain ⟨w, hw⟩ := triple_shortExact k hAB hBC
  have := hw.epi_g
  exact (ModuleCat.epi_iff_surjective _).1
    (HomologicalComplex.epi_homologyMap_of_epi_of_not_rel _ 0 (by simp))

/-- The connecting map is natural for maps of triples. -/
theorem bdry_naturality (f : C(X, X')) {A B C : Set X} {A' B' C' : Set X'} (hAB : A ⊆ B)
    (hBC : B ⊆ C) (hAB' : A' ⊆ B') (hBC' : B' ⊆ C') (hA : Set.MapsTo f A A')
    (hB : Set.MapsTo f B B') (hC : Set.MapsTo f C C') (j : ℕ) :
    (relHomologyMapOf k f hAB hAB' hA hB j).comp (bdry k hAB hBC j) =
      (bdry k hAB' hBC' j).comp (relHomologyMapOf k f hBC hBC' hB hC (j + 1)) := by
  let R := ModuleCat.of k k
  have e1 : pairMapOf f hAB hAB' hA hB ≫ subsetPairMap hAB' (hAB'.trans hBC') subset_rfl hBC' =
      subsetPairMap hAB (hAB.trans hBC) subset_rfl hBC ≫
        pairMapOf f (hAB.trans hBC) (hAB'.trans hBC') hA hC := by
    change pairMapOf f hAB hAB' hA hB ≫ pairMapOf (ContinuousMap.id X') _ _
        (mapsTo_id_of_subset subset_rfl) (mapsTo_id_of_subset hBC') =
      pairMapOf (ContinuousMap.id X) _ _ (mapsTo_id_of_subset subset_rfl)
        (mapsTo_id_of_subset hBC) ≫ _
    rw [pairMapOf_comp, pairMapOf_comp]
    rfl
  have e2 : pairMapOf f (hAB.trans hBC) (hAB'.trans hBC') hA hC ≫
      subsetPairMap (hAB'.trans hBC') hBC' hAB' subset_rfl =
        subsetPairMap (hAB.trans hBC) hBC hAB subset_rfl ≫ pairMapOf f hBC hBC' hB hC := by
    change _ ≫ pairMapOf (ContinuousMap.id X') _ _
        (mapsTo_id_of_subset hAB') (mapsTo_id_of_subset subset_rfl) =
      pairMapOf (ContinuousMap.id X) _ _ (mapsTo_id_of_subset hAB)
        (mapsTo_id_of_subset subset_rfl) ≫ _
    rw [pairMapOf_comp, pairMapOf_comp]
    rfl
  let φ : ShortComplex.mk _ _ (triple_shortExact k hAB hBC).choose ⟶
      ShortComplex.mk _ _ (triple_shortExact k hAB' hBC').choose :=
    { τ₁ := SSetPair.chainComplexMap (pairMapOf f hAB hAB' hA hB) R
      τ₂ := SSetPair.chainComplexMap (pairMapOf f (hAB.trans hBC) (hAB'.trans hBC') hA hC) R
      τ₃ := SSetPair.chainComplexMap (pairMapOf f hBC hBC' hB hC) R
      comm₁₂ := by
        change ((SSetPair.chainComplexFunctor _).obj R).map _ ≫
          ((SSetPair.chainComplexFunctor _).obj R).map _ =
            ((SSetPair.chainComplexFunctor _).obj R).map _ ≫
              ((SSetPair.chainComplexFunctor _).obj R).map _
        rw [← Functor.map_comp, ← Functor.map_comp, e1]
      comm₂₃ := by
        change ((SSetPair.chainComplexFunctor _).obj R).map _ ≫
          ((SSetPair.chainComplexFunctor _).obj R).map _ =
            ((SSetPair.chainComplexFunctor _).obj R).map _ ≫
              ((SSetPair.chainComplexFunctor _).obj R).map _
        rw [← Functor.map_comp, ← Functor.map_comp, e2] }
  exact congrArg ModuleCat.Hom.hom (HomologicalComplex.HomologySequence.δ_naturality φ
    (triple_shortExact k hAB hBC).choose_spec (triple_shortExact k hAB' hBC').choose_spec
    (j + 1) j (by simp))

end Homology

/-! ### Duals of exact sequences -/

theorem ker_dualMap_eq_range {k U V W : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {f : U →ₗ[k] V} {g : V →ₗ[k] W}
    (h : LinearMap.range f = LinearMap.ker g) :
    LinearMap.ker f.dualMap = LinearMap.range g.dualMap := by
  rw [LinearMap.ker_dualMap_eq_dualAnnihilator_range, LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    h]

section Cohomology

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] (k : Type) [Field k]

/-- The connecting map `H^j(B, A) → H^{j+1}(C, B)`. -/
def cobdry {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C) (j : ℕ) :
    relCohomology k hAB j →ₗ[k] relCohomology k hBC (j + 1) := (bdry k hAB hBC j).dualMap

variable {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C)

theorem cohomology_ker_res (j : ℕ) :
    LinearMap.ker (relCohomologyMap k hAB (hAB.trans hBC) subset_rfl hBC j) =
      LinearMap.range (relCohomologyMap k (hAB.trans hBC) hBC hAB subset_rfl j) :=
  ker_dualMap_eq_range (relHomology_triple_exact k hAB hBC j)

theorem cohomology_ker_cobdry (j : ℕ) :
    LinearMap.ker (cobdry k hAB hBC j) =
      LinearMap.range (relCohomologyMap k hAB (hAB.trans hBC) subset_rfl hBC j) :=
  ker_dualMap_eq_range (range_bdry k hAB hBC j)

theorem cohomology_ker_incl (j : ℕ) :
    LinearMap.ker (relCohomologyMap k (hAB.trans hBC) hBC hAB subset_rfl (j + 1)) =
      LinearMap.range (cobdry k hAB hBC j) :=
  ker_dualMap_eq_range (ker_bdry k hAB hBC j)

theorem cohomology_ker_incl_zero :
    LinearMap.ker (relCohomologyMap k (hAB.trans hBC) hBC hAB subset_rfl 0) = ⊥ :=
  LinearMap.ker_eq_bot.2
    (LinearMap.dualMap_injective_of_surjective (relHomologyMap_zero_surjective k hAB hBC))

/-- The connecting map in cohomology is natural for maps of triples. -/
theorem cobdry_naturality (f : C(X, X')) {A' B' C' : Set X'} (hAB' : A' ⊆ B') (hBC' : B' ⊆ C')
    (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') (hC : Set.MapsTo f C C') (j : ℕ) :
    (relCohomologyMapOf k f hBC hBC' hB hC (j + 1)).comp (cobdry k hAB' hBC' j) =
      (cobdry k hAB hBC j).comp (relCohomologyMapOf k f hAB hAB' hA hB j) := by
  rw [relCohomologyMapOf_eq, relCohomologyMapOf_eq]
  exact LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦
    (congrArg φ (LinearMap.congr_fun (bdry_naturality k f hAB hBC hAB' hBC' hA hB hC j) x)).symm

end Cohomology

end RecipLen.Odd
