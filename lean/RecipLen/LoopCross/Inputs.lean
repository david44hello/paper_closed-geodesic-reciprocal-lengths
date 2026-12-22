-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Geometry.Main
public import RecipLen.Equivariant.Induced
public import RecipLen.Equivariant.Localization

/-!
Named inputs for the equivariant crossings on the free loop space. Definitions only, no proofs.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace RecipLen

namespace FinslerMetric

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

/-- **The crossing of one critical level, with the map.** Proved in `Homotopy.lean`, for every field,
from the two homotopies in the proof of [Bangert, Long, arXiv 0709.1243v2, Proposition 3.13].

`υ` is the critical level and `μ` the upper level, both for `energy = ∫ F(γ')²`. `{energy < υ}` is the
open sublevel, `closedLevel μ` the closed one, `𝒪` the finite nonempty set of the critical circles at
the level `υ`. The lower level `κ` only serves to say that `υ` is the only critical value in `[κ, μ]`.
The inclusion of the open sublevel with the critical circles into the closed sublevel induces
isomorphisms in homology relative to the open sublevel. -/
def CrossingInclusion (k : Type) [Field k] : Prop :=
  ∀ (κ υ μ : ℝ≥0∞) (_ : κ < υ) (hυμ : υ < μ), 0 < κ → μ < ⊤ →
    (∀ (γ : F.LoopSpace) (L : ℝ), F.IsClosedGeodesic γ.1 L → F.energy γ.1 ∈ Set.Icc κ μ →
      F.energy γ.1 = υ) →
    ∀ 𝒪 : Finset (Set F.LoopSpace), 𝒪.Nonempty →
      (∀ O ∈ 𝒪, ∃ (γ : F.LoopSpace) (L : ℝ), F.IsClosedGeodesic γ.1 L ∧ F.energy γ.1 = υ ∧
        F.circle γ.1 = O) →
      (∀ (γ : F.LoopSpace) (L : ℝ), F.IsClosedGeodesic γ.1 L → F.energy γ.1 = υ → ∃ O ∈ 𝒪, γ ∈ O) →
      ∀ (hC : {δ : F.LoopSpace | F.energy δ.1 < υ} ∪ ⋃ O ∈ 𝒪, O ⊆ F.closedLevel μ) (j : ℕ),
        Function.Bijective (relHomologyMap k
          (Set.subset_union_left : {δ : F.LoopSpace | F.energy δ.1 < υ} ⊆
            {δ : F.LoopSpace | F.energy δ.1 < υ} ∪ ⋃ O ∈ 𝒪, O)
          (fun _ hδ ↦ le_trans (le_of_lt hδ) hυμ.le :
            {δ : F.LoopSpace | F.energy δ.1 < υ} ⊆ F.closedLevel μ) subset_rfl hC j)

/-- What every crossing uses: two textbook facts on geodesics, the printed retraction between levels,
the crossing by inclusion, and two textbook theorems of topology. -/
structure LoopInputs (k : Type) [Field k] : Prop where
  unique : F.UniqueContinuation
  dist : F.DistInducesTopology
  noCritical : F.NoCriticalLevel
  crossing : F.CrossingInclusion k
  excision : Excision k
  comparison : BorelComparison k

end FinslerMetric

/-- Textbook input [Brown, Cohomology of Groups, section VII.7, the spectral sequence
`H_p(G; H_q(B, A; k)) ⇒ H^G_{p+q}(B, A; k)`]: for a finite group `G` and a pair of invariant subsets
whose ordinary homology is finite-dimensional in every degree, the Borel homology is
finite-dimensional in every degree. This sentence is not printed in this form; it follows from the
spectral sequence, since the homology of a finite group with coefficients in a finite-dimensional
representation is finite-dimensional. It is used only to know that the trace of the reversal is the trace
on a finite-dimensional space. -/
def BorelFiniteness (k : Type) [Field k] : Prop :=
  ∀ (G : Subgroup circleIsometries) [Finite G] (Y : Type) [TopologicalSpace Y]
    [MulAction circleIsometries Y] [ContinuousConstSMul circleIsometries Y] {A B : Set Y}
    (h : A ⊆ B), IsInvariant G A → IsInvariant G B →
    (∀ j, Module.Finite k (relHomology k h j)) → ∀ j, Module.Finite k (borelHomology G k h j)

end RecipLen
