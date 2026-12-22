-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Finsler
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
A smooth Riemannian metric gives a Finsler metric, F(x, v) = sqrt(g_x(v, v)).
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RecipLen

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The smooth Riemannian metrics of Mathlib on the tangent bundle of `M`. -/
abbrev RiemannianMetric (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] : Type :=
  Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M ↦ TangentSpace (𝓡 n) x)

theorem quad_iteratedDeriv (a b c : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ (a + s * b + s ^ 2 * c) / 2) 0 = c := by
  have h1 : deriv (fun s : ℝ ↦ (a + s * b + s ^ 2 * c) / 2) = fun s ↦ (b + 2 * s * c) / 2 := by
    funext s
    have h : HasDerivAt (fun s : ℝ ↦ (a + s * b + s ^ 2 * c) / 2)
        ((0 + 1 * b + (2 * s ^ (2 - 1) * 1) * c) / 2) s :=
      ((((hasDerivAt_const s a).add ((hasDerivAt_id s).mul_const b)).add
        (((hasDerivAt_id s).pow 2).mul_const c)).div_const 2)
    rw [h.deriv]; ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
  have h : HasDerivAt (fun s : ℝ ↦ (b + 2 * s * c) / 2) ((0 + 2 * 1 * c) / 2) 0 :=
    (((hasDerivAt_const (0 : ℝ) b).add
      ((((hasDerivAt_id (0 : ℝ)).const_mul 2)).mul_const c)).div_const 2)
  rw [h.deriv]; ring

/-- `v ↦ g(v, v)` is smooth on the tangent bundle. -/
theorem smooth_quadratic (g : RiemannianMetric n M) :
    ContMDiff (𝓡 n).tangent 𝓘(ℝ, ℝ) ∞
      (fun q : TangentBundle (𝓡 n) M ↦ g.inner q.1 q.2 q.2) := by
  intro p
  have hb : ContMDiffAt (𝓡 n).tangent (𝓡 n) ∞ (fun q : TangentBundle (𝓡 n) M ↦ q.1) p :=
    (Bundle.contMDiff_proj (TangentSpace (𝓡 n) : M → Type _)) p
  have h : ContMDiffAt (𝓡 n).tangent ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : TangentBundle (𝓡 n) M ↦
        Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) q.1 (g.inner q.1 q.2 q.2)) p := by
    apply ContMDiffAt.clm_bundle_apply₂ (F₁ := EuclideanSpace ℝ (Fin n))
      (F₂ := EuclideanSpace ℝ (Fin n))
    · exact ContMDiffAt.comp p (g.contMDiff p.1) hb
    · exact contMDiffAt_id
    · exact contMDiffAt_id
  simp only [Bundle.contMDiffAt_totalSpace] at h
  exact h.2

/-- The Finsler metric of a smooth Riemannian metric. -/
def FinslerMetric.ofRiemannian (g : RiemannianMetric n M) : FinslerMetric n M where
  norm x v := Real.sqrt (g.inner x v v)
  smooth_off_zero := by
    intro p hp
    have hq : ContMDiffAt (𝓡 n).tangent 𝓘(ℝ, ℝ) ∞
        (fun q : TangentBundle (𝓡 n) M ↦ g.inner q.1 q.2 q.2) p := smooth_quadratic g p
    have hne : g.inner p.1 p.2 p.2 ≠ 0 := (g.pos p.1 p.2 hp).ne'
    exact ((Real.contDiffAt_sqrt hne).contMDiffAt.comp p hq).contMDiffWithinAt
  pos x v hv := Real.sqrt_pos.2 (g.pos x v hv)
  homogeneous x c v := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc, Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self_eq_abs]
  strongly_convex x v w _ hw := by
    have h : (fun s : ℝ ↦ Real.sqrt (g.inner x (v + s • w) (v + s • w)) ^ 2 / 2) =
        fun s ↦ (g.inner x v v + s * (2 * g.inner x v w) + s ^ 2 * g.inner x w w) / 2 := by
      funext s
      have h0 : 0 ≤ g.inner x (v + s • w) (v + s • w) := by
        by_cases hz : v + s • w = 0
        · simp [hz]
        · exact (g.pos x _ hz).le
      rw [Real.sq_sqrt h0]
      simp only [map_add, map_smul, add_apply,
        smul_apply, smul_eq_mul]
      rw [g.symm x w v]; ring
    rw [h, quad_iteratedDeriv]
    exact g.pos x w hw

end RecipLen
