-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import GeodesicReciprocal.Defs.Spectrum
public import GeodesicReciprocal.Defs.MainAssembly
import GeodesicReciprocal.Proofs.AnalyticCore

@[expose] public section

namespace GeodesicReciprocal

/-- Equation (1) (Section 1): Quantitative subsequence growth for arbitrarily large `L`
(NOT strengthened to every sufficiently large `L`), derived directly from divergence
of the reciprocal length sum (including the case of infinitely many images below a
finite length bound). -/
theorem corollary_1_1_count {ι : Type*} (S : PrimeSpectrum ι)
    (hdiv : ¬ ReciprocalSumConverges S) :
    (∀ ε : ℝ, 0 < ε → ∀ M : ℝ, 0 < M → ∀ L₀ : ℝ,
      ∃ L : ℝ, L₀ ≤ L ∧ 1 < L ∧
        ∃ s : Finset ι, (∀ i ∈ s, S.ℓ i ≤ L) ∧
          M * L / (Real.log L) ^ (1 + ε) < (s.card : ℝ)) ∧
    ((∀ L : ℝ, (countingSet S L).Finite) →
      ∀ ε : ℝ, 0 < ε →
        Filter.limsup
          (fun L : ℝ => (((Set.ncard (countingSet S L) : ℝ) *
            (Real.log L) ^ (1 + ε) / L : ℝ) : EReal))
          Filter.atTop = ⊤) :=
  corollary_1_1_count_proof S hdiv

/-- Section 6 (finite covering descent): Convergence of the reciprocal prime length sum
downstairs implies convergence upstairs. -/
theorem section_6_covering_descent {ιDown ιUp : Type*}
    (cov : FiniteCoveringData ιDown ιUp) :
    ReciprocalSumConverges cov.down → ReciprocalSumConverges cov.up :=
  section_6_covering_descent_proof cov

/-- Section 6 (3-manifold with infinite `π₁` via Rademacher–Taimanov):
`P(L) ≥ c L / log L` for all large `L` implies divergence of the reciprocal prime length sum. -/
theorem section_6_3mfd_inf_pi1_divergence {ι : Type*} (S : PrimeSpectrum ι)
    (h : RademacherTaimanovGrowth S) :
    ¬ ReciprocalSumConverges S :=
  section_6_3mfd_inf_pi1_divergence_proof S h

/-- Section 6 (closed surface with infinite `π₁`): An injective sequence of primitive
closed geodesic minimizers with linear length bound `ℓ(γ_m) ≤ A + B m` implies
divergence of the reciprocal prime length sum. -/
theorem section_6_surface_inf_pi1_divergence {ι : Type*} (S : PrimeSpectrum ι)
    (h : SurfacePrimitiveMinData ι S) :
    ¬ ReciprocalSumConverges S :=
  section_6_surface_inf_pi1_divergence_proof S h

end GeodesicReciprocal
