-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Local

/-!
The conclusion of Lemma 4.1 on the energy sublevels of the free loop space.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RecipLen

variable {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

/-- The two conclusions of **Lemma 4.1** for one field `k`: onto above `C j + E`, and the kernel
dies after `D`. -/
def FillingBound (F : FinslerMetric n M) (k : Type) [Field k] (C D E : ℝ) : Prop :=
  ∀ (j : ℕ) (a : ℝ≥0∞) (ha : 0 < a),
    (ENNReal.ofReal (C * j + E) < a → Function.Surjective (F.levelMap k ha le_top j)) ∧
    LinearMap.ker (F.levelMap k ha le_top j) ≤
      LinearMap.ker (F.levelMap k ha (le_self_add : a ≤ a + ENNReal.ofReal D) j)

end RecipLen
