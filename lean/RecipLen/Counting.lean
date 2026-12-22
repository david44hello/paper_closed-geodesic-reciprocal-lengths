-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Finsler
public import GeodesicReciprocal.Results
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Tactic

/-!
Equation (1) and the counting sentence of the abstract, from the divergence of the sum.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RecipLen.FinslerMetric

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

/-- The lengths of the chosen representatives, as an abstract length spectrum. -/
def spectrum (r : F.Representatives) : GeodesicReciprocal.PrimeSpectrum F.primeImages where
  ℓ S := (r.geodesic S).length
  pos S := (r.geodesic S).length_pos

theorem reciprocalSum_eq_top_iff (r : F.Representatives) :
    F.reciprocalSum r = ⊤ ↔ ¬ GeodesicReciprocal.ReciprocalSumConverges (F.spectrum r) := by
  have h0 : ∀ S, 0 ≤ (r.geodesic S).length⁻¹ := fun S ↦ (inv_pos.2 (r.geodesic S).length_pos).le
  constructor
  · intro h hs
    exact ENNReal.ofReal_ne_top ((ENNReal.ofReal_tsum_of_nonneg h0 hs).trans h)
  · intro h
    by_contra hne
    apply h
    have := ENNReal.summable_toReal (f := fun S ↦ ENNReal.ofReal (r.geodesic S).length⁻¹) hne
    simpa [GeodesicReciprocal.ReciprocalSumConverges, spectrum, ENNReal.toReal_ofReal (h0 _)]
      using this

/-- Divergence gives `P(L) > K L / (log L)^(1+ε)` for arbitrarily large `L`, for every `ε > 0` and
every `K > 0`. -/
theorem frequently_primeCount_gt (r : F.Representatives) (h : F.reciprocalSum r = ⊤)
    {ε : ℝ} (hε : 0 < ε) {K : ℝ} (hK : 0 < K) :
    ∃ᶠ L : ℝ in Filter.atTop, 1 < L ∧
      ENNReal.ofReal (K * L / Real.log L ^ (1 + ε)) < (F.primeCount L : ℝ≥0∞) := by
  rw [Filter.frequently_atTop]
  intro L₀
  obtain ⟨L, hL, h1, s, hs, hlt⟩ :=
    (GeodesicReciprocal.corollary_1_1_count _ ((F.reciprocalSum_eq_top_iff r).1 h)).1 ε hε K hK L₀
  refine ⟨L, hL, h1, ?_⟩
  have hcard : (s.card : ℕ∞) ≤ F.primeCount L := by
    classical
    rw [← Finset.card_image_of_injective s Subtype.val_injective,
      ← Set.encard_coe_eq_coe_finsetCard]
    apply Set.encard_le_encard
    intro S hS
    obtain ⟨S', hS', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hS)
    exact ⟨r.geodesic S', r.range_eq S', hs S' hS'⟩
  have hcard' : ((s.card : ℕ) : ℝ≥0∞) ≤ (F.primeCount L : ℝ≥0∞) := by
    have := ENat.toENNReal_le.2 hcard
    simpa using this
  refine lt_of_lt_of_le ?_ hcard'
  rw [← ENNReal.ofReal_natCast]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by
    have : 0 < Real.log L := Real.log_pos h1
    positivity)).2 hlt

/-- Equation (1) from the divergence of the sum. -/
theorem limsup_eq_top (r : F.Representatives) (h : F.reciprocalSum r = ⊤) {ε : ℝ} (hε : 0 < ε) :
    Filter.limsup (fun L : ℝ ↦ (F.primeCount L : ℝ≥0∞) *
      ENNReal.ofReal (Real.log L ^ (1 + ε)) / ENNReal.ofReal L) Filter.atTop = ⊤ := by
  rw [eq_top_iff]
  apply le_of_forall_lt
  intro b hb
  obtain ⟨K, hbK⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hb |>.imp fun _ h ↦ h.1
  have hK : (0 : ℝ) < K := by
    have : (0 : ℝ≥0∞) < K := lt_of_le_of_lt bot_le hbK
    exact_mod_cast this
  refine lt_of_lt_of_le hbK (Filter.le_limsup_of_frequently_le ?_)
  refine (F.frequently_primeCount_gt r h hε hK).mono fun L hL ↦ ?_
  obtain ⟨h1, hlt⟩ := hL
  have hL0 : 0 < L := by linarith
  have hlog : 0 < Real.log L ^ (1 + ε) := Real.rpow_pos_of_pos (Real.log_pos h1) _
  rw [ENNReal.le_div_iff_mul_le (.inl (by simpa using hL0)) (.inl ENNReal.ofReal_ne_top)]
  calc (K : ℝ≥0∞) * ENNReal.ofReal L
      = ENNReal.ofReal (K * L / Real.log L ^ (1 + ε)) * ENNReal.ofReal (Real.log L ^ (1 + ε)) := by
        rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hlog.ne',
          ENNReal.ofReal_mul hK.le, ENNReal.ofReal_coe_nnreal]
    _ ≤ _ := by gcongr

end RecipLen.FinslerMetric
