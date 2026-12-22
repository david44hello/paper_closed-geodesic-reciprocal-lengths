-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.CommonImage
public import RecipLen.Counting

/-!
From a lower bound for the counting function to the divergence of the sum.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RecipLen.FinslerMetric

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

/-- `P(L)` counts the chosen representatives of length at most `L`. -/
theorem primeCount_eq [T2Space M] (r : F.Representatives) (hU : F.UniqueContinuation)
    (hcont : ∀ γ : ℝ → M, F.IsUnitGeodesic γ → Continuous γ) (L : ℝ) :
    F.primeCount L = (GeodesicReciprocal.countingSet (F.spectrum r) L).encard := by
  rw [← Subtype.val_injective.encard_image]
  unfold primeCount
  congr 1
  ext S
  constructor
  · rintro ⟨c, hc, hL⟩
    refine ⟨⟨S, c, hc⟩, ?_, rfl⟩
    change (r.geodesic ⟨S, c, hc⟩).length ≤ L
    rwa [F.length_eq_of_range_eq hU hcont _ c ((r.range_eq _).trans hc.symm)]
  · rintro ⟨S', hS', rfl⟩
    exact ⟨r.geodesic S', r.range_eq S', hS'⟩

/-- If `P(L) ≥ c L / log L` for all large `L`, then the sum diverges. -/
theorem reciprocalSum_eq_top_of_primeCount [T2Space M] (r : F.Representatives)
    (hU : F.UniqueContinuation) (hcont : ∀ γ : ℝ → M, F.IsUnitGeodesic γ → Continuous γ)
    {c : ℝ} (hc : 0 < c) (h : ∀ᶠ L : ℝ in Filter.atTop,
      ENNReal.ofReal (c * L / Real.log L) ≤ (F.primeCount L : ℝ≥0∞)) :
    F.reciprocalSum r = ⊤ := by
  rw [F.reciprocalSum_eq_top_iff]
  intro hconv
  refine GeodesicReciprocal.section_6_3mfd_inf_pi1_divergence (F.spectrum r) ?_ hconv
  by_cases hinf : ∃ L₀ : ℝ, (GeodesicReciprocal.countingSet (F.spectrum r) L₀).Infinite
  · exact .inl hinf
  · right
    push Not at hinf
    obtain ⟨L₁, hL₁⟩ := Filter.eventually_atTop.1 h
    refine ⟨c, max L₁ 2, hc, le_max_right _ _, fun L hL ↦ ?_⟩
    have h1 := hL₁ L ((le_max_left _ _).trans hL)
    have hfin : (GeodesicReciprocal.countingSet (F.spectrum r) L).Finite := by
      simpa [Set.not_infinite] using hinf L
    rw [F.primeCount_eq r hU hcont, ← hfin.cast_ncard_eq, ENat.toENNReal_coe,
      ← ENNReal.ofReal_natCast] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).1 h1

end RecipLen.FinslerMetric
