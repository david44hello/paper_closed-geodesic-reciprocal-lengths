-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
Finsler metrics, closed geodesics and the reciprocal length sum, on an actual smooth manifold.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RecipLen

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- A smooth strongly convex reversible Finsler metric on the smooth `n`-manifold `M`. -/
structure FinslerMetric (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] where
  /-- the norm `F(x, v)` of a tangent vector `v` at `x` -/
  norm : (x : M) → TangentSpace (𝓡 n) x → ℝ
  /-- `F` is smooth off the zero section of the tangent bundle -/
  smooth_off_zero : ContMDiffOn (𝓡 n).tangent 𝓘(ℝ, ℝ) ∞
    (fun p : TangentBundle (𝓡 n) M ↦ norm p.1 p.2) {p | p.2 ≠ 0}
  /-- `F` is positive off the zero section -/
  pos : ∀ (x : M) (v : TangentSpace (𝓡 n) x), v ≠ 0 → 0 < norm x v
  /-- `F(x, c v) = |c| F(x, v)`: homogeneous, and reversible (`c = -1`) -/
  homogeneous : ∀ (x : M) (c : ℝ) (v : TangentSpace (𝓡 n) x), norm x (c • v) = |c| * norm x v
  /-- strong convexity: the fibre Hessian of `F²/2` at every `v ≠ 0` is positive definite -/
  strongly_convex : ∀ (x : M) (v w : TangentSpace (𝓡 n) x), v ≠ 0 → w ≠ 0 →
    0 < iteratedDeriv 2 (fun s : ℝ ↦ norm x (v + s • w) ^ 2 / 2) 0

namespace FinslerMetric

variable (F : FinslerMetric n M)

/-- The Finsler distance: the infimum of the `F`-lengths of `C¹` paths (`⊤` if there is none). -/
def dist (x y : M) : ℝ≥0∞ :=
  letI : ∀ z : M, ENorm (TangentSpace (𝓡 n) z) := fun z ↦ ⟨fun v ↦ ENNReal.ofReal (F.norm z v)⟩
  Manifold.riemannianEDist (𝓡 n) x y

/-- A unit speed geodesic, defined on all of `ℝ`: near every time it realizes the distance. -/
def IsUnitGeodesic (γ : ℝ → M) : Prop :=
  ∀ t : ℝ, ∃ ε > 0, ∀ s ∈ Set.Ioo (t - ε) (t + ε), ∀ s' ∈ Set.Ioo (t - ε) (t + ε),
    F.dist (γ s) (γ s') = ENNReal.ofReal |s - s'|

/-- A prime closed geodesic: a periodic unit speed geodesic, traversed once. Its length is its
least positive period. -/
structure PrimeClosedGeodesic where
  curve : ℝ → M
  length : ℝ
  length_pos : 0 < length
  isGeodesic : F.IsUnitGeodesic curve
  periodic : Function.Periodic curve length
  traversed_once : ∀ T : ℝ, 0 < T → Function.Periodic curve T → length ≤ T

/-- The images in `M` of the prime closed geodesics. Two prime closed geodesics are geometrically
distinct when their images differ, so this set lists each class once. Reversing the direction or
moving the starting point does not change the image. -/
def primeImages : Set (Set M) :=
  {S | ∃ c : F.PrimeClosedGeodesic, Set.range c.curve = S}

/-- A choice of one prime closed geodesic for every image. -/
structure Representatives where
  geodesic : F.primeImages → F.PrimeClosedGeodesic
  range_eq : ∀ S : F.primeImages, Set.range (geodesic S).curve = S

/-- `∑ 1/ℓ(γ)` over the geometrically distinct prime closed geodesics, with values in `[0, ∞]`. -/
def reciprocalSum (r : F.Representatives) : ℝ≥0∞ :=
  ∑' S : F.primeImages, ENNReal.ofReal (r.geodesic S).length⁻¹

/-- `P(L)`: the number, possibly infinite, of images of prime closed geodesics of length at
most `L`. -/
def primeCount (L : ℝ) : ℕ∞ :=
  {S | ∃ c : F.PrimeClosedGeodesic, Set.range c.curve = S ∧ c.length ≤ L}.encard

theorem nonempty_representatives : Nonempty F.Representatives :=
  ⟨⟨fun S ↦ S.2.choose, fun S ↦ S.2.choose_spec⟩⟩

end FinslerMetric

end RecipLen
