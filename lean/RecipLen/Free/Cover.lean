-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Free.Main
public import RecipLen.Fixed.Inputs

/-!
The two forms of the convex cover: a cover with a continuous family of paths in each intersection.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology unitInterval

noncomputable section

namespace RecipLen.FinslerMetric

open Partition

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {F : FinslerMetric n M}

/-- A continuous map to the path space is a continuous family of curves. -/
def CurveFamily.ofPaths {Z : Type} [TopologicalSpace Z] (φ : Z → F.PathSpace) (hφ : Continuous φ) :
    F.CurveFamily Z where
  toFun z := pc (φ z).1
  continuous' := ContinuousEval.continuous_eval.comp
    (((F.p_continuous_val.comp hφ).comp continuous_fst).prodMk
      ((continuous_projIcc (h := zero_le_one' ℝ)).comp continuous_snd))
  energy_ne_top z := F.p_finite_energy (φ z)
  continuous_energy := F.p_continuous_energy.comp hφ

theorem GoodCover.hasConvexCover (c : F.GoodCover) : F.HasConvexCover := by
  refine ⟨c.ι, c.fin, c.O, c.isOpen, Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 (c.cover x),
    fun J hJ hne ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := hne
  have hu : c.center J ∈ ⋂ i ∈ J, c.O i := by
    have h := c.path_spec J hJ x₀ hx₀
    rw [← h.1]; exact h.2.2.1 0
  refine ⟨c.center J, hu, .ofPaths (fun x : (⋂ i ∈ J, c.O i : Set M) ↦ c.path J x.1)
    (continuousOn_iff_continuous_restrict.1 (c.continuousOn J hJ)), c.bound,
    fun x ↦ ?_, fun x ↦ ?_, fun x t ht ↦ ?_, fun x ↦ ?_⟩
  · refine Eq.trans ?_ (c.path_spec J hJ x.1 x.2).1
    exact pc_coe _ (0 : I)
  · refine Eq.trans ?_ (c.path_spec J hJ x.1 x.2).2.1
    exact pc_coe _ (1 : I)
  · exact (c.path_spec J hJ x.1 x.2).2.2.1 _
  · have h := (c.path_spec J hJ x.1 x.2).2.2.2
    have hfin : V (cd F.dist (pc (c.path J x.1).1)) 0 1 ≠ ⊤ :=
      Partition.length_ne_top (F.p_finite_energy _) le_rfl zero_le_one le_rfl
    exact (ENNReal.le_ofReal_iff_toReal_le hfin (ENNReal.toReal_nonneg.trans h)).2 h

end RecipLen.FinslerMetric
