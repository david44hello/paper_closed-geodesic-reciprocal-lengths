-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Local
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologicalComplexKernels
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.MonoCoprod
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Tactic

/-!
The exact sequence of a triple of subsets in relative singular homology, and its consequences for
dimensions.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

namespace RecipLen

/-- In an abelian category, the cokernels of `i`, `i ≫ k`, `k` for monomorphisms `i`, `k` form a
short exact sequence. -/
theorem shortExact_of_cokernels {D : Type*} [Category* D] [Abelian D] {K L M Q₁ Q₂ Q₃ : D}
    {i : K ⟶ L} {k : L ⟶ M} {m : K ⟶ M} (hm : i ≫ k = m) (hk : Mono k)
    {p₁ : L ⟶ Q₁} (w₁ : i ≫ p₁ = 0) (h₁ : IsColimit (CokernelCofork.ofπ p₁ w₁))
    {p₂ : M ⟶ Q₂} (w₂ : m ≫ p₂ = 0) (h₂ : IsColimit (CokernelCofork.ofπ p₂ w₂))
    {p₃ : M ⟶ Q₃} (w₃ : k ≫ p₃ = 0) (h₃ : IsColimit (CokernelCofork.ofπ p₃ w₃))
    {f : Q₁ ⟶ Q₂} {g : Q₂ ⟶ Q₃} (hf : p₁ ≫ f = k ≫ p₂) (hg : p₂ ≫ g = p₃) :
    ∃ w : f ≫ g = 0, (ShortComplex.mk f g w).ShortExact := by
  have e₁ : Epi p₁ := Cofork.IsColimit.epi h₁
  have e₂ : Epi p₂ := Cofork.IsColimit.epi h₂
  have e₃ : Epi p₃ := Cofork.IsColimit.epi h₃
  have w : f ≫ g = 0 := by
    rw [← cancel_epi p₁, ← Category.assoc, hf, Category.assoc, hg, w₃, comp_zero]
  have eg : Epi g := by
    have : Epi (p₂ ≫ g) := hg ▸ e₃
    exact epi_of_epi p₂ g
  have mf : Mono f := by
    refine Preadditive.mono_of_cancel_zero _ fun {Z} x hx ↦ ?_
    obtain ⟨Z', π, hπ, y, hy⟩ := surjective_up_to_refinements_of_epi p₁ x
    have hy' : (y ≫ k) ≫ p₂ = 0 := by
      rw [Category.assoc, ← hf, ← Category.assoc, ← hy, Category.assoc, hx, comp_zero]
    obtain ⟨Z'', π', hπ', z, hz⟩ :=
      (ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk m p₂ w₂) h₂).exact_up_to_refinements
        (y ≫ k) hy'
    have hz' : π' ≫ y = z ≫ i := by
      rw [← cancel_mono k, Category.assoc, Category.assoc, hm]
      exact hz
    rw [← cancel_epi π, ← cancel_epi π', comp_zero, comp_zero, hy, ← Category.assoc, hz',
      Category.assoc, w₁, comp_zero]
  refine ⟨w, { exact := ShortComplex.exact_of_g_is_cokernel _ ?_, mono_f := mf, epi_g := eg }⟩
  refine CokernelCofork.IsColimit.ofπ' (f := f) g w fun {A} t ht ↦ ?_
  have ht' : k ≫ p₂ ≫ t = 0 := by rw [← Category.assoc, ← hf, Category.assoc, ht, comp_zero]
  refine ⟨h₃.desc (CokernelCofork.ofπ (p₂ ≫ t) ht'), ?_⟩
  rw [← cancel_epi p₂, ← Category.assoc, hg]
  exact h₃.fac (CokernelCofork.ofπ (p₂ ≫ t) ht') WalkingParallelPair.one

section Triple

variable {X : Type} [TopologicalSpace X] (k : Type) [Field k]

/-- The short exact sequence of chain complexes of a triple `A ⊆ B ⊆ C`. -/
theorem triple_shortExact {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C) :
    ∃ w : SSetPair.chainComplexMap
          (subsetPairMap hAB (hAB.trans hBC) subset_rfl hBC) (ModuleCat.of k k) ≫
        SSetPair.chainComplexMap
          (subsetPairMap (hAB.trans hBC) hBC hAB subset_rfl) (ModuleCat.of k k) = 0,
      (ShortComplex.mk _ _ w).ShortExact := by
  let R := ModuleCat.of k k
  have key : SSet.chainComplexMap (subsetPair hAB).hom R ≫
      SSet.chainComplexMap (subsetPair hBC).hom R =
        SSet.chainComplexMap (subsetPair (hAB.trans hBC)).hom R := by
    change ((SSet.chainComplexFunctor _).obj R).map (TopCat.toSSet.map (subsetIncl hAB)) ≫
      ((SSet.chainComplexFunctor _).obj R).map (TopCat.toSSet.map (subsetIncl hBC)) =
        ((SSet.chainComplexFunctor _).obj R).map
          (TopCat.toSSet.map (subsetIncl (hAB.trans hBC)))
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have hmono : Mono (SSet.chainComplexMap (subsetPair hBC).hom R) := inferInstance
  let c (P : SSetPair.{0}) : IsColimit (CokernelCofork.ofπ (f := SSet.chainComplexMap P.hom R)
      (P.chainComplexπ R) (P.chainComplex_condition R)) := P.isColimitCokernelCoforkChainComplex R
  refine shortExact_of_cokernels key hmono
    (p₁ := (subsetPair hAB).chainComplexπ R) ((subsetPair hAB).chainComplex_condition R)
    (c (subsetPair hAB))
    (p₂ := (subsetPair (hAB.trans hBC)).chainComplexπ R)
    ((subsetPair (hAB.trans hBC)).chainComplex_condition R) (c (subsetPair (hAB.trans hBC)))
    (p₃ := (subsetPair hBC).chainComplexπ R) ((subsetPair hBC).chainComplex_condition R)
    (c (subsetPair hBC)) ?_ ?_
  · exact (((SSetPair.chainComplexFunctorπ (ModuleCat.{0} k)).app R).naturality
      (subsetPairMap hAB (hAB.trans hBC) subset_rfl hBC)).symm
  · have h := (((SSetPair.chainComplexFunctorπ (ModuleCat.{0} k)).app R).naturality
      (subsetPairMap (hAB.trans hBC) hBC hAB subset_rfl)).symm
    refine h.trans ?_
    have hid : ((SSetPair.chainComplexFunctorRight (ModuleCat.{0} k)).obj R).map
        (subsetPairMap (hAB.trans hBC) hBC hAB subset_rfl) = 𝟙 _ := by
      change ((SSet.chainComplexFunctor _).obj R).map
        (TopCat.toSSet.map (𝟙 (TopCat.of C))) = 𝟙 _
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    rw [hid]
    exact Category.id_comp _

/-- Exactness of `H_j(B, A) → H_j(C, A) → H_j(C, B)`. -/
theorem relHomology_triple_exact {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C) (j : ℕ) :
    LinearMap.range (relHomologyMap k hAB (hAB.trans hBC) subset_rfl hBC j) =
      LinearMap.ker (relHomologyMap k (hAB.trans hBC) hBC hAB subset_rfl j) := by
  obtain ⟨w, hw⟩ := triple_shortExact k hAB hBC
  exact (hw.homology_exact₂ j).moduleCat_range_eq_ker

/-- `H_j(C, A) → H_j(C, B)` is injective when `H_j(B, A) = 0`. -/
theorem relHomologyMap_injective_of_subsingleton {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C)
    (j : ℕ) [Subsingleton (relHomology k hAB j)] :
    Function.Injective (relHomologyMap k (hAB.trans hBC) hBC hAB subset_rfl j) := by
  rw [← LinearMap.ker_eq_bot, ← relHomology_triple_exact k hAB hBC j, LinearMap.range_eq_bot]
  exact LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero]

/-- `dim H_j(C, A) ≤ dim H_j(B, A) + dim H_j(C, B)`. -/
theorem edim_triple_le {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C) (j : ℕ) :
    edim k (relHomology k (hAB.trans hBC) j) ≤
      edim k (relHomology k hAB j) + edim k (relHomology k hBC j) := by
  unfold edim
  rw [← map_add]
  apply OrderHomClass.mono Cardinal.toENat
  rw [← LinearMap.rank_range_add_rank_ker (relHomologyMap k (hAB.trans hBC) hBC hAB subset_rfl j),
    ← relHomology_triple_exact k hAB hBC j, add_comm]
  gcongr
  · exact rank_range_le _
  · exact Submodule.rank_le _

end Triple

theorem edim_mono_of_injective {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (f : V →ₗ[k] W) (hf : Function.Injective f) :
    edim k V ≤ edim k W :=
  OrderHomClass.mono Cardinal.toENat (LinearMap.rank_le_of_injective f hf)

theorem edim_mono_of_surjective {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (f : V →ₗ[k] W) (hf : Function.Surjective f) :
    edim k W ≤ edim k V := by
  unfold edim
  apply OrderHomClass.mono Cardinal.toENat
  rw [← rank_range_of_surjective f hf]
  exact rank_range_le f

theorem edim_eq_zero_of_subsingleton (k V : Type) [Field k] [AddCommGroup V] [Module k V]
    [Subsingleton V] : edim k V = 0 := by
  simp [edim]

theorem le_edim_of_linearIndependent {k V : Type} [Field k] [AddCommGroup V] [Module k V] {N : ℕ}
    (v : Fin N → V) (hv : LinearIndependent k v) : (N : ℕ∞) ≤ edim k V := by
  have := hv.cardinal_le_rank
  simpa [edim] using this

/-- One term of a sum in `ℕ∞` is at most the sum. -/
theorem enat_le_tsum {ι : Type*} (f : ι → ℕ∞) (i : ι) : f i ≤ ∑' x, f x := by
  classical
  have hs : HasSum f (⨆ s : Finset ι, ∑ x ∈ s, f x) :=
    tendsto_atTop_iSup fun _ _ h ↦ Finset.sum_le_sum_of_subset h
  rw [hs.tsum_eq]
  simpa using le_iSup (fun s : Finset ι ↦ ∑ x ∈ s, f x) {i}

end RecipLen
