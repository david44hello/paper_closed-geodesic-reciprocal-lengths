-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Fixed.Ops
public import RecipLen.Fixed.Support

/-!
Textbook theorems which are not in the library, as named hypotheses.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology unitInterval

noncomputable section

namespace RecipLen

/-- Consequence of [Hatcher, Algebraic Topology, Corollary A.9] (a compact manifold `X` is a
Euclidean neighbourhood retract): for a compact subset `C` of an open subset `O` of `X`, the image
of `H_j(C)` in `H_j(O)` is finite dimensional, and it is zero for all large `j`. Indeed, let
`r : W → X` be a retraction of an open subset `W` of a Euclidean space. A fine cubical grid has a
finite subcomplex `Q` with `C ⊆ Q ⊆ r⁻¹(O)`, and the inclusion of `C` in `O` is the composition of
the inclusion in `Q` and `r`. The homology of `Q` is finite dimensional and zero above its
dimension. -/
def ManifoldCompactImage (k : Type) [Field k] : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace E X] (C O : Set X)
    (h : C ⊆ O),
    IsCompact C → IsOpen O →
      (∀ j, (LinearMap.range (setHomologyMap k h j)).FG) ∧
        ∃ J : ℕ, ∀ j ≥ J, setHomologyMap k h j = 0

namespace FinslerMetric

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

/-- Short geodesics of a compact manifold with a reversible Finsler metric, see [Bao, Chern, Shen,
An Introduction to Riemann-Finsler Geometry, Section 6.3 (short geodesics are minimizing)]. For `d(x, y) < ρ` there is a path from `x` to `y` of constant speed `d(x, y)` which
realizes the distance between any two of its points, and it depends continuously on `(x, y)`. -/
structure ShortGeodesics where
  ρ : ℝ
  ρ_pos : 0 < ρ
  S : M → M → ℝ → M
  continuousOn : ContinuousOn (fun q : (M × M) × ℝ ↦ S q.1.1 q.1.2 q.2)
    ({q | F.dist q.1 q.2 < ENNReal.ofReal ρ} ×ˢ Set.Icc 0 1)
  left : ∀ x y, F.dist x y < ENNReal.ofReal ρ → S x y 0 = x
  right : ∀ x y, F.dist x y < ENNReal.ofReal ρ → S x y 1 = y
  speed : ∀ x y, F.dist x y < ENNReal.ofReal ρ → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    s ≤ t → F.dist (S x y s) (S x y t) = ENNReal.ofReal (t - s) * F.dist x y

/-- [do Carmo, Riemannian Geometry, Chapter 3, Proposition 4.2, and the section on totally normal
neighbourhoods for the dependence on the end points], for an auxiliary Riemannian metric:
a finite cover of `M` by open sets such that every nonempty intersection `V` of
members contains a point `u` and, for every `x` in `V`, a path from `u` to `x` inside `V`, which
depends continuously on `x`, and whose length is bounded. This is all that the structure asks for. In
the source the sets are strongly convex and the paths are the minimal geodesics; that is not required
here. -/
structure GoodCover where
  ι : Type
  fin : Finite ι
  O : ι → Set M
  isOpen : ∀ i, IsOpen (O i)
  cover : ∀ x, ∃ i, x ∈ O i
  bound : ℝ
  center : Finset ι → M
  path : Finset ι → M → F.PathSpace
  continuousOn : ∀ J : Finset ι, J.Nonempty → ContinuousOn (path J) (⋂ i ∈ J, O i)
  path_spec : ∀ J : Finset ι, J.Nonempty → ∀ x ∈ ⋂ i ∈ J, O i,
    (path J x).1 0 = center J ∧ (path J x).1 1 = x ∧ (∀ t, (path J x).1 t ∈ ⋂ i ∈ J, O i) ∧
      F.plen (path J x) ≤ bound

end FinslerMetric

end RecipLen
