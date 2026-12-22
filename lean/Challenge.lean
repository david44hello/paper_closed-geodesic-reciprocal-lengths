-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Lists
public import RecipLen.Riemannian
public import RecipLen.Surfaces
public import RecipLen.ThreeSphere

/-!
The statements of the main theorem and its consequences with open proofs. The proved versions are in
`RecipLen/Paper/Statements.lean`; the comparator checks that both files say the same.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RecipLen

/-! ### Theorem 1.1 and its consequences -/

section Main

variable {n : ℕ} (hn : 2 ≤ n)
  (N : Type) [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  (hN : (∀ x : N, Finite (FundamentalGroup N x)) ∨ n ≤ 3)
  (hO : OutsideFacts) (hC : CitedLowDim) (hS : SurfaceFacts) (hR : RationalCore)
  (hP : PrintedGeometryCore) (hQ : PrintedGromov) (hT : TopologyCore) (hG : GeodesicCore)
  (hM : TopHomologyClass) (h1 : OneGeneratorCore) (h3 : SphereFacts)
include hn hN hO hC hS hR hP hQ hT hG hM h1 h3

/-- **Theorem 1.1.** `N` is a closed connected smooth manifold of dimension `n ≥ 2` whose
fundamental group is finite, or `n ≤ 3`. For every smooth strongly convex reversible Finsler
metric the sum of the reciprocal lengths of the geometrically distinct prime closed geodesics is
infinite. -/
theorem theorem_1_1 (F : FinslerMetric n N) (r : F.Representatives) : F.reciprocalSum r = ⊤ := by
  sorry

/-- Theorem 1.1 for a smooth Riemannian metric, the special case named in the theorem. -/
theorem theorem_1_1_riemannian (g : RiemannianMetric n N)
    (r : (FinslerMetric.ofRiemannian g).Representatives) :
    (FinslerMetric.ofRiemannian g).reciprocalSum r = ⊤ := by
  sorry

/-- **Equation (1).** `limsup P(L) (log L)^(1+ε) / L = ∞` for every `ε > 0`. -/
theorem equation_1 (F : FinslerMetric n N) {ε : ℝ} (hε : 0 < ε) :
    Filter.limsup (fun L : ℝ ↦ (F.primeCount L : ℝ≥0∞) *
      ENNReal.ofReal (Real.log L ^ (1 + ε)) / ENNReal.ofReal L) Filter.atTop = ⊤ := by
  sorry

/-- The abstract's sentence: for every `ε > 0`, `P(L) > L / (log L)^(1+ε)` for arbitrarily
large `L`. -/
theorem abstract_count (F : FinslerMetric n N) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ L : ℝ in Filter.atTop,
      ENNReal.ofReal (L / Real.log L ^ (1 + ε)) < (F.primeCount L : ℝ≥0∞) := by
  sorry

/-- There are infinitely many geometrically distinct prime closed geodesics. -/
theorem infinitely_many (F : FinslerMetric n N) : F.primeImages.Infinite := by
  sorry

end Main

/-- **Lemma 3.1**, the positive density refinement named in the abstract. `M` is a closed simply
connected manifold whose rational cohomology ring needs at least two generators. There are `c > 0`
and `X₀` such that for every `X ≥ X₀` at least `c X` integers `j` in `[X, 2X]` have at least `c X`
linearly independent classes in the rational homology of degree `j` of the free loop space. -/
theorem many_betti_numbers (hR : RationalCore) (hT : TopologyCore) {n : ℕ} (M : Type)
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [SimplyConnectedSpace M] (hM : ¬ OneGenerator ℚ M)
    (F : FinslerMetric n M) :
    ∃ c > (0 : ℝ), ∃ X₀ : ℝ, ∀ X ≥ X₀, ∃ J : Finset ℕ, c * X ≤ J.card ∧
      ∀ j ∈ J, X ≤ j ∧ (j : ℝ) ≤ 2 * X ∧
        ∃ v : Fin ⌈c * X⌉₊ → relHomology ℚ (Set.empty_subset (Set.univ : Set F.LoopSpace)) j,
          LinearIndependent ℚ v := by
  sorry

end RecipLen
