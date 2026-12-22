-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Cover
public import RecipLen.Growth
public import RecipLen.CohomologyRing
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.Diffeomorph

/-!
Theorem 1.1 from its main pieces. Every input is a named hypothesis.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RecipLen

/-- Every closed connected `n`-manifold satisfying `P` has divergent reciprocal sum, for every
smooth strongly convex reversible Finsler metric. -/
def DivergesOn (n : ℕ) (P : ∀ (M : Type) [TopologicalSpace M], Prop) : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M],
    P M → ∀ (F : FinslerMetric n M) (r : F.Representatives), F.reciprocalSum r = ⊤

/-- The outside facts used in the assembly. -/
structure OutsideFacts : Prop where
  /-- Textbook: uniqueness for the geodesic equation, with regularity of locally minimizing
  curves, and the fact that the distance induces the topology of the manifold. -/
  unique_continuation : ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (F : FinslerMetric n M),
    F.UniqueContinuation ∧ F.DistInducesTopology
  /-- Textbook: the universal covering, with the lifted smooth structure and metric. It is finite
  when the fundamental group is. -/
  universal_cover : ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (F : FinslerMetric n M), (∀ x : M, Finite (FundamentalGroup M x)) →
    ∃ c : FiniteCover F, SimplyConnectedSpace c.Total

/-- Cited theorems in dimensions two and three. -/
structure CitedLowDim : Prop where
  /-- The three-dimensional Poincaré theorem (Perelman), smooth form. -/
  poincare3 : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M], SimplyConnectedSpace M →
    Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  /-- Classification of surfaces: the simply connected closed surface. -/
  surface2 : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M], SimplyConnectedSpace M →
    Nonempty (M ≃ₘ⟮𝓡 2, 𝓡 2⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  /-- Albach, Theorem 1.1: `liminf log P(L) / log L ≥ 2` on the two-sphere. A source may count the two
  directions of a geodesic separately; for a reversible metric this changes `P(L)` by a factor of at
  most two, which `δ` absorbs. -/
  albach : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    (_ : M ≃ₘ⟮𝓡 2, 𝓡 2⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (F : FinslerMetric 2 M) (δ : ℝ), 0 < δ →
    ∀ᶠ L : ℝ in Filter.atTop, ENNReal.ofReal (L ^ (2 - δ)) ≤ (F.primeCount L : ℝ≥0∞)
  /-- Rademacher and Taimanov, Theorem 2. A factor two in the count, for the two directions, is
  absorbed by `c`. -/
  rademacher_taimanov : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M],
    (¬ ∀ x : M, Finite (FundamentalGroup M x)) → ∀ F : FinslerMetric 3 M,
    ∃ c > (0 : ℝ), ∀ᶠ L : ℝ in Filter.atTop,
      ENNReal.ofReal (c * L / Real.log L) ≤ (F.primeCount L : ℝ≥0∞)

/-- Theorem 1.1 on a simply connected closed surface, from Albach's theorem. -/
theorem diverges_simply_connected_surface (hO : OutsideFacts) (hC : CitedLowDim) :
    DivergesOn 2 fun M _ ↦ SimplyConnectedSpace M := by
  intro M _ _ _ _ _ _ hM F r
  obtain ⟨e⟩ := hC.surface2 M hM
  refine F.reciprocalSum_eq_top_of_primeCount r (hO.unique_continuation 2 M F).1
    (fun _ ↦ (hO.unique_continuation 2 M F).2.continuous) one_pos ?_
  filter_upwards [hC.albach M e F 1 one_pos, Filter.eventually_ge_atTop (Real.exp 1)] with L hL h1
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hL
  have hL0 : 0 < L := (Real.exp_pos 1).trans_le h1
  have hlog : 1 ≤ Real.log L := (Real.le_log_iff_exp_le hL0).2 h1
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, one_mul]
  exact div_le_self hL0.le hlog

/-- Theorem 1.1 on a closed surface with finite fundamental group, from Albach's theorem on the
universal covering. -/
theorem diverges_finite_group_dim_two (hO : OutsideFacts) (hC : CitedLowDim) :
    DivergesOn 2 fun M _ ↦ ∀ x : M, Finite (FundamentalGroup M x) := by
  intro M _ _ _ _ _ _ hM F r
  obtain ⟨c, hc⟩ := hO.universal_cover 2 M F hM
  have h := hO.unique_continuation 2 M F
  let r' := c.metric.nonempty_representatives.some
  exact descent F c h.2 h.1 (fun _ ↦ h.2.continuous) r r'
    (diverges_simply_connected_surface hO hC c.Total hc c.metric r')

/-- Theorem 1.1 on a closed three-manifold with infinite fundamental group, from the theorem of
Rademacher and Taimanov. -/
theorem diverges_infinite_group_dim_three (hO : OutsideFacts) (hC : CitedLowDim) :
    DivergesOn 3 fun M _ ↦ ¬ ∀ x : M, Finite (FundamentalGroup M x) := by
  intro M _ _ _ _ _ _ hM F r
  obtain ⟨c, hc, h⟩ := hC.rademacher_taimanov M hM F
  exact F.reciprocalSum_eq_top_of_primeCount r (hO.unique_continuation 3 M F).1
    (fun _ ↦ (hO.unique_continuation 3 M F).2.continuous) hc h

/-- **Theorem 1.1** from the outside facts and the paper's own four cases: several generators
(Section 3), one generator (Proposition 4.4), the three-sphere (Section 5) and surfaces with
infinite fundamental group (Section 6). -/
theorem theorem_1_1_of_cases (hO : OutsideFacts) (hC : CitedLowDim)
    (several : ∀ n, 4 ≤ n → DivergesOn n fun M _ ↦ SimplyConnectedSpace M ∧ ¬ OneGenerator ℚ M)
    (one : ∀ n, 4 ≤ n → DivergesOn n fun M _ ↦ SimplyConnectedSpace M ∧ OneGenerator ℚ M)
    (sphere3 : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M],
      Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      ∀ (F : FinslerMetric 3 M) (r : F.Representatives), F.reciprocalSum r = ⊤)
    (surfaces : DivergesOn 2 fun M _ ↦ ¬ ∀ x : M, Finite (FundamentalGroup M x))
    {n : ℕ} (hn : 2 ≤ n)
    (N : Type) [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    (hN : (∀ x : N, Finite (FundamentalGroup N x)) ∨ n ≤ 3)
    (F : FinslerMetric n N) (r : F.Representatives) :
    F.reciprocalSum r = ⊤ := by
  by_cases hfin : ∀ x : N, Finite (FundamentalGroup N x)
  · obtain ⟨c, hc⟩ := hO.universal_cover n N F hfin
    let r' := c.metric.nonempty_representatives.some
    have hT := (hO.unique_continuation n N F).2
    refine descent F c hT (hO.unique_continuation n N F).1 (fun _ ↦ hT.continuous) r r' ?_
    rcases (by omega : n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | h4
    · exact diverges_simply_connected_surface hO hC c.Total hc c.metric r'
    · exact sphere3 c.Total (hC.poincare3 c.Total hc) c.metric r'
    · by_cases h1 : OneGenerator ℚ c.Total
      · exact one n h4 c.Total ⟨hc, h1⟩ c.metric r'
      · exact several n h4 c.Total ⟨hc, h1⟩ c.metric r'
  · rcases (by have := hN.resolve_left hfin; omega : n = 2 ∨ n = 3) with rfl | rfl
    · exact surfaces N hfin F r
    · exact diverges_infinite_group_dim_three hO hC N hfin F r

end RecipLen
