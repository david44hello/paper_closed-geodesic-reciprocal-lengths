-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import GeodesicReciprocal.Defs.Spectrum

@[expose] public section

namespace GeodesicReciprocal

/-- Albach's quadratic growth bound on `S²`: `liminf_{L → ∞} log P(L) / log L ≥ 2`
(Section 6, citing [Albach, Theorem 1.1]). Stated cleanly for arbitrary index sets:
either infinitely many images lie below some bound, or for every `η > 0` there is `L₀ > 1`
such that for all `L ≥ L₀`, `L ^ (2 - η) ≤ P(L)`. -/
def AlbachGrowth {ι : Type*} (S : PrimeSpectrum ι) : Prop :=
  (∃ L₀ : ℝ, (countingSet S L₀).Infinite) ∨
  (∀ η : ℝ, 0 < η → ∃ L₀ : ℝ, 1 < L₀ ∧
    ∀ L : ℝ, L₀ ≤ L → L ^ (2 - η) ≤ (Set.ncard (countingSet S L) : ℝ))

/-- Rademacher–Taimanov prime-number lower bound on closed 3-manifolds with infinite `π₁`:
`P(L) ≥ c L / log L` for all sufficiently large `L` (Section 6, citing [RT, Theorem 2]). -/
def RademacherTaimanovGrowth {ι : Type*} (S : PrimeSpectrum ι) : Prop :=
  (∃ L₀ : ℝ, (countingSet S L₀).Infinite) ∨
  (∃ c L₀ : ℝ, 0 < c ∧ 2 ≤ L₀ ∧
    ∀ L : ℝ, L₀ ≤ L → c * L / Real.log L ≤ (Set.ncard (countingSet S L) : ℝ))

/-- Primitive homology classes on a closed orientable surface of genus `≥ 1`:
an injective sequence of prime closed geodesic images of lengths `≤ A + B m`
(Section 6, surface with infinite `π₁`). -/
structure SurfacePrimitiveMinData (ι : Type*) (S : PrimeSpectrum ι) where
  γ : ℕ → ι
  γ_inj : Function.Injective γ
  A : ℝ
  B : ℝ
  hB : 0 < B
  len_le : ∀ m : ℕ, 1 ≤ m → S.ℓ (γ m) ≤ A + B * (m : ℝ)

end GeodesicReciprocal
