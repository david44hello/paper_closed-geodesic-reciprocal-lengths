-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import GeodesicReciprocal.Proofs.S3Reflection
public import GeodesicReciprocal.Proofs.AnalyticCore
public import Mathlib.Tactic

/-!
Climbing through the events of a length spectrum with convergent reciprocal sum, and the final
count of Section 5 from the properties that it uses.
-/

@[expose] public section

open GeodesicReciprocal MeasureTheory Set DilationWeyl

noncomputable section

namespace RecipLen

variable {ι : Type*} (S : PrimeSpectrum ι)

theorem isRegular_half {x : ℝ} (h : IsRegular S x) : IsRegular S (x / 2) := by
  refine ⟨half_pos h.1, ?_⟩
  rintro ⟨i, m, hm, e⟩
  exact h.2 ⟨i, 2 * m, by omega, by push_cast; linarith⟩

/-- A property which holds at a regular cut `a` and passes through intervals without events and
through single events holds at all later regular cuts. -/
theorem climb (hconv : ReciprocalSumConverges S) {a : ℝ} (ha : IsRegular S a) (P : ℝ → Prop)
    (h0 : P a)
    (hreg : ∀ u v, a ≤ u → u ≤ v → (∀ x ∈ Icc u v, IsRegular S x) → P u → P v)
    (hcross : ∀ u c v, a ≤ u → u < c → c < v → c ∈ EventSet S →
      (∀ x ∈ Icc u v, x ≠ c → IsRegular S x) → P u → P v) :
    ∀ x, a ≤ x → IsRegular S x → P x := by
  classical
  have hfin : ∀ x, (EventSet S ∩ Icc a x).Finite := fun x ↦
    (eventSet_Iic_finite S hconv x).subset fun y hy ↦ ⟨hy.1, hy.2.2⟩
  have key : ∀ N x, (hfin x).toFinset.card = N → a ≤ x → IsRegular S x → P x := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro x hN hax hx
    rcases (hfin x).toFinset.eq_empty_or_nonempty with hE | hE
    · refine hreg a x le_rfl hax (fun y hy ↦ ⟨ha.1.trans_le hy.1, fun hev ↦ ?_⟩) h0
      have : y ∈ (hfin x).toFinset := (hfin x).mem_toFinset.2 ⟨hev, hy⟩
      rw [hE] at this
      exact absurd this (Finset.notMem_empty y)
    · set c := (hfin x).toFinset.max' hE with hc
      have hcE : c ∈ (hfin x).toFinset := Finset.max'_mem _ hE
      obtain ⟨hcev, hac, hcx⟩ := (hfin x).mem_toFinset.1 hcE
      have hac' : a < c := lt_of_le_of_ne hac fun e ↦ ha.2 (e ▸ hcev)
      have hcx' : c < x := lt_of_le_of_ne hcx fun e ↦ hx.2 (e ▸ hcev)
      let E' := insert a ((hfin x).toFinset.erase c)
      have hE' : E'.Nonempty := Finset.insert_nonempty _ _
      set d := E'.max' hE' with hd
      have hdc : d < c := by
        rw [hd, Finset.max'_lt_iff]
        intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact hac'
        · obtain ⟨hyc, hyE⟩ := Finset.mem_erase.1 hy
          exact lt_of_le_of_ne (Finset.le_max' _ _ hyE) hyc
      have had : a ≤ d := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
      set u := (d + c) / 2 with hu
      have hdu : d < u := by rw [hu]; linarith
      have huc : u < c := by rw [hu]; linarith
      have hev : ∀ y, a ≤ y → y ≤ x → y ∈ EventSet S → y ≠ c → y ≤ d := fun y h1 h2 h3 h4 ↦
        Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_erase.2
          ⟨h4, (hfin x).mem_toFinset.2 ⟨h3, h1, h2⟩⟩))
      have hregu : IsRegular S u := ⟨by linarith [ha.1], fun h ↦
        absurd (hev u (by linarith) (by linarith) h huc.ne) (not_le.2 hdu)⟩
      have hcard : (hfin u).toFinset.card < N := by
        rw [← hN]
        refine Finset.card_lt_card ⟨fun y hy ↦ ?_, fun hsub ↦ ?_⟩
        · obtain ⟨h1, h2, h3⟩ := (hfin u).mem_toFinset.1 hy
          exact (hfin x).mem_toFinset.2 ⟨h1, h2, by linarith⟩
        · exact absurd ((hfin u).mem_toFinset.1 (hsub hcE)).2.2 (not_le.2 huc)
      refine hcross u c x (by linarith) huc hcx' hcev (fun y hy hyc ↦
        ⟨by linarith [ha.1, hy.1], fun h ↦ ?_⟩) (ih _ hcard u rfl (by linarith) hregu)
      exact absurd (hev y (by linarith [hy.1]) hy.2 h hyc) (not_le.2 (by linarith [hy.1]))
  exact fun x ↦ key _ x rfl

/-- A regular cut in every interval. -/
theorem exists_isRegular_mem_Ioo (hconv : ReciprocalSumConverges S) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    ∃ x ∈ Ioo u v, IsRegular S x := by
  obtain ⟨x, hx, hxE⟩ := (Set.Ioo_infinite huv).exists_notMem_finite (eventSet_Iic_finite S hconv v)
  exact ⟨x, hx, by linarith [hx.1], fun h ↦ hxE ⟨h, hx.2.le⟩⟩

/-- There is a positive length below which there are no events. -/
theorem exists_first (hconv : ReciprocalSumConverges S) :
    ∃ a > 0, ∀ x, 0 < x → x ≤ a → IsRegular S x := by
  classical
  have hfin := eventSet_Iic_finite S hconv 1
  let E := insert 1 hfin.toFinset
  have hE : E.Nonempty := Finset.insert_nonempty _ _
  have hpos : 0 < E.min' hE := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact one_pos
    · obtain ⟨⟨i, m, hm, rfl⟩, -⟩ := hfin.mem_toFinset.1 hy
      exact mul_pos (by exact_mod_cast hm) (S.pos i)
  refine ⟨E.min' hE / 2, half_pos hpos, fun x hx hxa ↦ ⟨hx, fun h ↦ ?_⟩⟩
  have h1 : E.min' hE ≤ 1 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have h2 := Finset.min'_le E x (Finset.mem_insert_of_mem (hfin.mem_toFinset.2 ⟨h, by
    change x ≤ 1; linarith⟩))
  linarith

/-- **The final count of Section 5**, from the monotonicity under doubling, the
tightness, and the supply of degrees `8 k + 2` at which an odd bottom class first appears. The same
argument as `section_5_s3_divergence_proof`, with only the hypotheses that it uses: the index
function `I` need not be nearly additive with error `n`. -/
theorem final_count (I : ι → ℕ → ℕ) (T : ℝ → ℕ) (D : ℝ) (hD : 0 ≤ D)
    (hconv : ReciprocalSumConverges S) (hconst : ConstOnRegularIntervals S T)
    (hdouble : ∀ a : ℝ, IsRegular S (2 * a) → T a ≤ T (2 * a)) (htight : IsTight T)
    (happ : ∀ H : Finset ι, ∃ c X₀ : ℝ, 0 < c ∧ ∀ X : ℝ, X₀ ≤ X → ∀ x₁ x₂ : ℝ,
      IsRegular S x₁ → x₁ ∈ Icc X (5 * X / 4) → x₁ ∉ StripBadCutSet S H (D + 1) X →
      IsRegular S x₂ → x₂ ∈ Icc (7 * X / 4) (2 * X) → x₂ ∉ StripBadCutSet S H (D + 1) X →
      ∃ Q : Finset ℕ, c * X ≤ (Q.card : ℝ) ∧ (∀ q ∈ Q, q % 8 = 2) ∧
        ∀ q ∈ Q, ∃ (i : ι) (m : ℕ), 1 ≤ m ∧ x₁ < (m : ℝ) * S.ℓ i ∧ (m : ℝ) * S.ℓ i < x₂ ∧
          ¬ IsGoodEvent S T 2 ((m : ℝ) * S.ℓ i) ∧ I i m ≤ q ∧ q ≤ I i m + 6) : False := by
  classical
  have hD1 : 0 < D + 1 := by linarith
  obtain ⟨H, hH⟩ := exists_head_tailRecipSum_lt S hconv (by positivity : 0 < 1 / (64 * (D + 1)))
  obtain ⟨c, X_bot, hc_pos, hbot⟩ := happ H
  have hmono2 : ∀ a : ℝ, IsRegular S a → T (a / ((2 : ℕ) : ℝ)) ≤ T a := by
    intro a ha
    have h2 : 2 * (a / 2) = a := by ring
    have h := hdouble (a / 2) (by rwa [h2])
    rw [h2] at h
    simpa using h
  obtain ⟨X_dil, hX_dil⟩ := lemma_2_3_dilation_proof S hconv T 2 le_rfl hconst htight hmono2
    (c / 4) (by positivity)
  obtain ⟨X, hX_bot, hX_dil2, hXD, hX1⟩ :
      ∃ X : ℝ, X_bot ≤ X ∧ X_dil ≤ 2 * X ∧ D + 1 ≤ X ∧ 1 ≤ X := by
    refine ⟨max (max (max X_bot (X_dil / 2)) (D + 1)) 1, ?_, ?_, ?_, le_max_right _ _⟩
    · exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    · have : X_dil / 2 ≤ max (max (max X_bot (X_dil / 2)) (D + 1)) 1 :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
      linarith
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hBadMeas : volume (StripBadCutSet S H (D + 1) X ∪ EventSet S) < ENNReal.ofReal (X / 4) := by
    have hEv0 : volume (EventSet S) = 0 := (eventSet_countable S hconv).measure_zero volume
    have hSnn := tailRecipSum_nonneg S H
    calc volume (StripBadCutSet S H (D + 1) X ∪ EventSet S)
        ≤ volume (StripBadCutSet S H (D + 1) X) + volume (EventSet S) := measure_union_le _ _
      _ = volume (StripBadCutSet S H (D + 1) X) := by rw [hEv0, add_zero]
      _ ≤ ENNReal.ofReal (2 * (D + 1) * (2 * X + (D + 1)) * tailRecipSum S H) :=
          lemma_2_2_strip_measure_proof S hconv H (D + 1) X hD1 (by linarith)
      _ < ENNReal.ofReal (X / 4) := by
          refine (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr ?_
          have h1 : 2 * (D + 1) * (2 * X + (D + 1)) ≤ 6 * (D + 1) * X := by nlinarith
          have h2 : 64 * (D + 1) * tailRecipSum S H < 1 := by
            have := (lt_div_iff₀ (by positivity : 0 < 64 * (D + 1))).mp hH
            linarith
          nlinarith
  have pick : ∀ u v : ℝ, X ≤ u → v - u = X / 4 → ∃ x, x ∈ Icc u v ∧ IsRegular S x ∧
      x ∉ StripBadCutSet S H (D + 1) X := by
    intro u v hu huv
    by_contra hnone
    push Not at hnone
    have hsub : Icc u v ⊆ StripBadCutSet S H (D + 1) X ∪ EventSet S := by
      intro x hx
      by_cases hEv : x ∈ EventSet S
      · exact Or.inr hEv
      · left; exact hnone x hx ⟨by linarith [hx.1], hEv⟩
    have hle := measure_mono (μ := volume) hsub
    rw [Real.volume_Icc, huv] at hle
    exact not_lt_of_ge hle hBadMeas
  obtain ⟨x₁, hx1I, hx1_reg, hx1_clean⟩ := pick X (5 * X / 4) le_rfl (by ring)
  obtain ⟨x₂, hx2I, hx2_reg, hx2_clean⟩ := pick (7 * X / 4) (2 * X) (by linarith) (by ring)
  obtain ⟨Q, hQ_card, hQ_mod8, hQ_hit⟩ :=
    hbot X hX_bot x₁ x₂ hx1_reg hx1I hx1_clean hx2_reg hx2I hx2_clean
  have hchoose : ∀ q : Q, ∃ lab : ι × ℕ, lab ∈ BadLabelSetUpTo S T 2 (2 * X) ∧
      I lab.1 lab.2 ≤ q.1 ∧ q.1 ≤ I lab.1 lab.2 + 6 := by
    intro ⟨q, hq⟩
    obtain ⟨i, m, hm1, _, hmx2, hbad, hI1, hI2⟩ := hQ_hit q hq
    exact ⟨(i, m), ⟨hm1, le_trans hmx2.le hx2I.2, hbad⟩, hI1, hI2⟩
  choose f hf_mem hf_I1 hf_I2 using hchoose
  have hinj : Function.Injective f := by
    intro q₁ q₂ heq
    have h1 := hf_I1 q₁
    have h2 := hf_I2 q₁
    have h3 := hf_I1 q₂
    have h4 := hf_I2 q₂
    rw [heq] at h1 h2
    have hm1 := hQ_mod8 q₁.1 q₁.2
    have hm2 := hQ_mod8 q₂.1 q₂.2
    exact Subtype.ext (by omega)
  have hBad := hX_dil (2 * X) hX_dil2
  have hQ_le_bad : Q.card ≤ Set.ncard (BadLabelSetUpTo S T 2 (2 * X)) := by
    have : Finite (BadLabelSetUpTo S T 2 (2 * X)) := hBad.1.to_subtype
    let f' : Q → BadLabelSetUpTo S T 2 (2 * X) := fun q => ⟨f q, hf_mem q⟩
    have hinj' : Function.Injective f' := fun a b h => hinj (congrArg Subtype.val h)
    have h1 := Nat.card_le_card_of_injective f' hinj'
    simpa [Set.ncard_def, Nat.card_coe_set_eq] using h1
  have hQ_le_R : (Q.card : ℝ) ≤ (c / 4) * (2 * X) :=
    le_trans (by exact_mod_cast hQ_le_bad) hBad.2
  nlinarith [hQ_card, hQ_le_R, hc_pos, hX1]

end RecipLen
