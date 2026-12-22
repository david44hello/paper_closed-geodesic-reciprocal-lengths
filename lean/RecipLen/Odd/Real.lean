-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Odd.Inputs
public import RecipLen.Odd.LongExact

/-!
The level system of Section 4 on the real loop space.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RecipLen

namespace Odd

namespace InvPair

variable {Y : Type} [MulAction circleIsometries Y] [TopologicalSpace Y] {P P' P'' : InvPair Y}
  {G G' : Subgroup circleIsometries} (k : Type) [Field k] (j : ℕ)

theorem res_res (hA : P.A ⊆ P'.A) (hB : P.B ⊆ P'.B) (hA' : P'.A ⊆ P''.A) (hB' : P'.B ⊆ P''.B) :
    (res G k j hA hB).comp (res G k j hA' hB') = res G k j (hA.trans hA') (hB.trans hB') := by
  refine LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ congrArg φ ?_
  simp only [relHomologyMap_eq, mapOf_mapOf]
  rfl

theorem restr_res (h : G ≤ G') (hA : P.A ⊆ P'.A) (hB : P.B ⊆ P'.B) :
    (P.restr k j h).comp (res G' k j hA hB) = (res G k j hA hB).comp (P'.restr k j h) := by
  have e : (ContinuousMap.id _).comp (Borel.proj (Y := Y) h) =
      (Borel.proj h).comp (ContinuousMap.id _) := rfl
  unfold res restr borelRestrict
  rw [relCohomologyMap_eq_mapOf, relCohomologyMap_eq_mapOf]
  exact relCohomologyMapOf_square k e _ _ _ _ _ _ _ _ _ _ _ _ j

variable [ContinuousConstSMul circleIsometries Y]
  (hr : rev ∈ Subgroup.normalizer (G : Set circleIsometries))
  (hr' : rev ∈ Subgroup.normalizer (G' : Set circleIsometries))

theorem turn_turn : (P.turn k j hr).comp (P.turn k j hr) = LinearMap.id :=
  borelTurn_sq k P.le rev_mul_self hr _ _ j

theorem turn_res (hA : P.A ⊆ P'.A) (hB : P.B ⊆ P'.B) :
    (P.turn k j hr).comp (res G k j hA hB) = (res G k j hA hB).comp (P'.turn k j hr) := by
  have e : (ContinuousMap.id _).comp (Borel.turn (Y := Y) G rev hr) =
      (Borel.turn G rev hr).comp (ContinuousMap.id _) := rfl
  unfold res turn borelTurn
  rw [relCohomologyMap_eq_mapOf]
  exact relCohomologyMapOf_square k e _ _ _ _ _ _ _ _ _ _ _ _ j

theorem turn_restr (h : G ≤ G') :
    (P.turn k j hr).comp (P.restr k j h) = (P.restr k j h).comp (P.turn k j hr') :=
  borelTurn_restrict k P.le h hr hr' _ _ j

end InvPair

end Odd

namespace FinslerMetric

open RecipLen.Odd

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

/-- The restriction of `A(X_a, M)` to the fixed loops of `C_p`, modulo the class `s`:
`A(X_a, M) → B(X_a^{C_p}, M)[u] = B(X_{a/p}, M)[u]`. The value `ρ a m j x` is the coefficient in
`B^j` of the power `u^i`, `m = j + 2 i`. It is natural in the level and linear over `k[u]`. It is
constructed in `RecipLen.Odd.Fixed`. -/
structure FixedRestriction (p : ℕ) {k : Type} [Field k] (G : GysinData k F.LoopSpace) where
  ρ : ∀ (a : Level) (m j : ℕ), (F.levelPair a).H circleT k m →ₗ[k] (F.levelPair (a.div p)).H ⊥ k j
  ρ_res : ∀ {a b : Level} (h : a ≤ b) (m j : ℕ),
    (ρ a m j).comp (InvPair.res (P := F.levelPair a) (P' := F.levelPair b) circleT k m subset_rfl
        (F.sublevel_mono h)) =
      (InvPair.res (P := F.levelPair (a.div p)) (P' := F.levelPair (b.div p)) ⊥ k j subset_rfl
        (F.sublevel_mono (Level.div_mono h p))).comp (ρ b m j)
  ρ_u : ∀ a m j, (ρ a (m + 2) j).comp (G.u (F.levelPair a) m) = ρ a m j
  ρ_support : ∀ a m j, (∀ i, m ≠ j + 2 * i) → ρ a m j = 0

/-- The groups of Section 4 on the real loop space. -/
def oddSystem {p : ℕ} {k : Type} [Field k] {G : GysinData k F.LoopSpace}
    (R : F.FixedRestriction p G) : OddSystem k p where
  B a j := (F.levelPair a).H ⊥ k j
  A a j := (F.levelPair a).H circleT k j
  Y _ _ h j := (F.crossPair h).H circleT k j
  resB h j := InvPair.res ⊥ k j subset_rfl (F.sublevel_mono h)
  resA h j := InvPair.res circleT k j subset_rfl (F.sublevel_mono h)
  resB_comp _ _ j := InvPair.res_res k j _ _ _ _
  RB a j := (F.levelPair a).turn k j rev_mem_normalizer_one
  RA a j := (F.levelPair a).turn k j rev_mem_normalizer_circleT
  RY _ _ h j := (F.crossPair h).turn k j rev_mem_normalizer_circleT
  RB_sq _ j := InvPair.turn_turn k j _
  RA_sq _ j := InvPair.turn_turn k j _
  RY_sq _ _ _ j := InvPair.turn_turn k j _
  RB_resB _ j := InvPair.turn_res k j _ _ _
  RA_resA _ j := InvPair.turn_res k j _ _ _
  u a j := G.u (F.levelPair a) j
  inn a j := (F.levelPair a).restr k j bot_le
  out a j := G.out (F.levelPair a) j
  u_resA _ j := G.u_res _ _ j
  inn_resA _ j := InvPair.restr_res k j _ _ _
  RA_u _ j := G.turn_u _ j
  RB_inn _ j := InvPair.turn_restr k j _ _ _
  RA_out _ j := G.turn_out _ j
  ker_inn_zero _ := G.ker_zero _
  ker_inn_one _ := G.ker_one _
  ker_inn_succ _ j := G.ker_succ _ j
  inn_zero_surjective _ := G.zero_surjective _
  ker_out _ j := G.ker_out _ j
  range_out _ j := G.range_out _ j
  conn {a _} h j := cobdry k (Borel.above_mono circleT (F.constantLoops_subset a.2))
    (Borel.above_mono circleT (F.sublevel_mono h)) j
  incl {a b} h j := InvPair.res (P := F.levelPair b) (P' := F.crossPair h) circleT k j
    (F.constantLoops_subset a.2) subset_rfl
  RY_conn _ j := cobdry_naturality k _ _ _ _ _ _ _ _ j
  RA_incl _ j := InvPair.turn_res k j _ _ _
  ker_incl_zero {a _} h := cohomology_ker_incl_zero k
    (Borel.above_mono circleT (F.constantLoops_subset a.2))
    (Borel.above_mono circleT (F.sublevel_mono h))
  ker_conn {a _} h j := cohomology_ker_cobdry k
    (Borel.above_mono circleT (F.constantLoops_subset a.2))
    (Borel.above_mono circleT (F.sublevel_mono h)) j
  ker_incl {a _} h j := cohomology_ker_incl k
    (Borel.above_mono circleT (F.constantLoops_subset a.2))
    (Borel.above_mono circleT (F.sublevel_mono h)) j
  ker_resA {a _} h j := cohomology_ker_res k
    (Borel.above_mono circleT (F.constantLoops_subset a.2))
    (Borel.above_mono circleT (F.sublevel_mono h)) j
  ρ := R.ρ
  ρ_resA h m j := R.ρ_res h m j
  ρ_u := R.ρ_u
  ρ_support := R.ρ_support

end FinslerMetric

end RecipLen
