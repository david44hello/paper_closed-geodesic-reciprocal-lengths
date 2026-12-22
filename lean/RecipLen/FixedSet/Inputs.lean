-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Textbook

/-!
Textbook facts for the Borel homology of a manifold relative to its fixed set: the invariant tube
and the homology of a manifold above its dimension.
-/

@[expose] public section

open scoped Manifold ContDiff unitInterval

noncomputable section

namespace RecipLen

/-- Textbook input [Bredon, Introduction to Compact Transformation Groups, Chapter VI, Theorem 2.2;
Kawakubo, The Theory of Transformation Groups, on equivariant tubular neighbourhoods], for a finite
group: let `Γ` act smoothly on a smooth manifold `M` without boundary (Hausdorff, second countable, compact or not). The fixed
set is a closed smooth submanifold, since the action is linear in suitable coordinates at a fixed
point. It has an open invariant tube: the image of an equivariant vector bundle over the fixed set
under an equivariant diffeomorphism onto an open set `W`. (The components of the fixed set may have
different dimensions; then `W` is the union of disjoint tubes, one for each dimension.) Stated here
is the consequence that is used, the contraction of the fibres `(s, v) ↦ (1 - s) v`: an equivariant
strong deformation retraction `K` of `W` onto the fixed set. -/
def FixedSetTube : Prop :=
  ∀ (Γ : Type) [Group Γ] [Finite Γ] (N : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin N)) M] [IsManifold (𝓡 N) ∞ M]
    [MulAction Γ M], (∀ g : Γ, ContMDiff (𝓡 N) (𝓡 N) ∞ fun x : M ↦ g • x) →
    ∃ (W : Set M) (hW : ∀ g : Γ, ∀ x ∈ W, g • x ∈ W) (K : C(I × W, W)),
      IsOpen W ∧ MulAction.fixedPoints Γ M ⊆ W ∧ (∀ x, K (0, x) = x) ∧
      (∀ x, (K (1, x)).1 ∈ MulAction.fixedPoints Γ M) ∧
      (∀ s x, x.1 ∈ MulAction.fixedPoints Γ M → K (s, x) = x) ∧
      ∀ (g : Γ) (s : I) (x : W), (K (s, ⟨g • x.1, hW g x.1 x.2⟩)).1 = g • (K (s, x)).1

/-- Textbook input [Hatcher, Algebraic Topology, Theorem 3.26 (c) for closed connected manifolds and
Proposition 3.29 for noncompact connected ones; the homology is the direct sum over the components]:
the homology of a topological `N`-manifold (Hausdorff, second countable, compact or not) vanishes
above degree `N`. -/
def ManifoldHomologyAbove (k : Type) [Field k] : Prop :=
  ∀ (N : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin N)) M], ∀ q > N,
      Subsingleton (relHomology k (Set.empty_subset (Set.univ : Set M)) q)

end RecipLen
