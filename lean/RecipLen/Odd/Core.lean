-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import GeodesicReciprocal.Proofs.OddPrime
public import Mathlib.Tactic

/-!
The count at the end of Section 4 for an abstract length spectrum. The index
function and the local ranks may depend on the prime `p`, and the index is
used only through the window of degrees in which a label can change a trace.
-/

@[expose] public section

noncomputable section

namespace RecipLen.Odd

open GeodesicReciprocal GeodesicReciprocal.OddPrime
open MeasureTheory Set Filter DilationWeyl

/-- What Section 4 proves for one admissible prime `p`: the codimensions `fullCodim` and `T`, the
trace differences `J` at a cut and `J_inf` on the whole loop space. The slope `C` and the step `g`
do not depend on `p`. -/
structure OddPrimeData {ι : Type*} (S : PrimeSpectrum ι) (n g : ℕ) (C : ℝ) (p : ℕ) where
  I : ι → ℕ → ℕ
  localRank : ι → ℕ → ℕ
  rank_bounded_per_prime : ∀ i : ι, ∃ R : ℕ, ∀ m : ℕ, 1 ≤ m → localRank i m ≤ R
  ε : ℕ
  q0 : ℕ
  hq0_parity : q0 % 2 = ε % 2
  D : ℝ
  E : ℝ
  hD : 0 < D
  fullCodim : ℝ → ℕ
  T : ℝ → ℕ
  J : ℝ → ℕ → ℤ
  J_inf : ℕ → ℤ
  T_le_full : ∀ a, T a ≤ fullCodim a
  T_const : ConstOnRegularIntervals S T
  T_dilation : ∀ a, IsRegular S a → T (a / (p : ℝ)) ≤ T a
  fullCodim_le_strip : ∀ a, IsRegular S a → fullCodim a ≤ stripRankSum S localRank (D + 1) a
  J_inf_nonzero : ∀ k : ℕ, J_inf (q0 + g * k) ≠ 0
  a0 : ℝ
  q_min : ℕ
  J_a0_zero : ∀ q ≥ q_min, J a0 q = 0
  J_b_eq_inf_except : ∀ b, IsRegular S b → ∃ badQ : Finset ℕ, badQ.card ≤ fullCodim b ∧
    ∀ k : ℕ, let q := q0 + g * k
      q_min ≤ q → C * (q : ℝ) + E < b → q ∉ badQ → J b q = J_inf q
  trace_change_hit : ∀ b, IsRegular S b → a0 ≤ b → ∀ q : ℕ, q % 2 = ε % 2 → J b q ≠ J a0 q →
    ∃ (i : ι) (m : ℕ), 1 ≤ m ∧ a0 < (m : ℝ) * S.ℓ i ∧ (m : ℝ) * S.ℓ i < b ∧
      (¬ IsGoodEvent S T p ((m : ℝ) * S.ℓ i) ∨ ((m : ℝ) * S.ℓ i) / (p : ℝ) ∈ EventSet S) ∧
      I i m ≤ q + 1 ∧ q ≤ I i m + 2 * n + 1

/-- Helper: bound on head labels `(i, m)` (`i ∈ H`) up to `2X` whose event divided by `p`
is also an event. -/
theorem head_labels_card {ι : Type*} (S : PrimeSpectrum ι)
    (hconv : ReciprocalSumConverges S) (H : Finset ι) (p : ℕ) (hp : 1 ≤ p)
    (X : ℝ) (hX : 0 ≤ X) :
    let L_head_p : Set (ι × ℕ) :=
      {q : ι × ℕ | q.1 ∈ H ∧ 1 ≤ q.2 ∧ (q.2 : ℝ) * S.ℓ q.1 ≤ 2 * X ∧
        ((q.2 : ℝ) * S.ℓ q.1) / (p : ℝ) ∈ EventSet S}
    L_head_p.Finite ∧
      (Set.ncard L_head_p : ℝ) ≤ (H.card : ℝ) * ((2 * X / (p : ℝ)) * totalRecipSum S) := by
  classical
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hp)
  let L_head_p : Set (ι × ℕ) :=
    {q : ι × ℕ | q.1 ∈ H ∧ 1 ≤ q.2 ∧ (q.2 : ℝ) * S.ℓ q.1 ≤ 2 * X ∧
      ((q.2 : ℝ) * S.ℓ q.1) / (p : ℝ) ∈ EventSet S}
  have hLabP := labelSet_bound_aux S hconv (2 * X / (p : ℝ)) (by positivity)
  have hEvP_fin : (EventSet S ∩ Set.Iic (2 * X / (p : ℝ))).Finite :=
    eventSet_Iic_finite S hconv (2 * X / (p : ℝ))
  have hEvP_card : (Set.ncard (EventSet S ∩ Set.Iic (2 * X / (p : ℝ))) : ℝ) ≤
      (2 * X / (p : ℝ)) * totalRecipSum S := by
    have hsub : EventSet S ∩ Set.Iic (2 * X / (p : ℝ)) ⊆
        (fun q : ι × ℕ => (q.2 : ℝ) * S.ℓ q.1) '' LabelSetUpTo S (2 * X / (p : ℝ)) := by
      rintro c ⟨⟨i, m, hm, rfl⟩, hc⟩
      exact ⟨(i, m), ⟨hm, hc⟩, rfl⟩
    have h1 : Set.ncard (EventSet S ∩ Set.Iic (2 * X / (p : ℝ))) ≤
        Set.ncard (LabelSetUpTo S (2 * X / (p : ℝ))) :=
      le_trans (Set.ncard_le_ncard hsub (hLabP.1.image _)) (Set.ncard_image_le hLabP.1)
    exact le_trans (by exact_mod_cast h1) hLabP.2
  have hHeadP_fin : L_head_p.Finite :=
    (labelSet_bound_aux S hconv (2 * X) (by linarith)).1.subset (fun _ h => ⟨h.2.1, h.2.2.1⟩)
  refine ⟨hHeadP_fin, ?_⟩
  let f : ι × ℕ → ι × ℝ := fun q => (q.1, ((q.2 : ℝ) * S.ℓ q.1) / (p : ℝ))
  have hinj : Set.InjOn f L_head_p := by
    intro q₁ _ q₂ _ heq
    have h1 : q₁.1 = q₂.1 := (Prod.mk.inj heq).1
    have h2 : ((q₁.2 : ℝ) * S.ℓ q₁.1) / (p : ℝ) = ((q₂.2 : ℝ) * S.ℓ q₂.1) / (p : ℝ) :=
      (Prod.mk.inj heq).2
    rw [h1] at h2
    have h3 : (q₁.2 : ℝ) * S.ℓ q₂.1 = (q₂.2 : ℝ) * S.ℓ q₂.1 :=
      (div_left_inj' (ne_of_gt hpR)).mp h2
    have hm : (q₁.2 : ℝ) = (q₂.2 : ℝ) := mul_right_cancel₀ (ne_of_gt (S.pos q₂.1)) h3
    exact Prod.ext h1 (Nat.cast_injective hm)
  have himg : f '' L_head_p ⊆ (H : Set ι) ×ˢ (EventSet S ∩ Set.Iic (2 * X / (p : ℝ))) := by
    rintro _ ⟨⟨i, m⟩, ⟨hiH, _, hm2X, hEv⟩, rfl⟩
    exact ⟨hiH, hEv, div_le_div_of_nonneg_right hm2X hpR.le⟩
  have hnat : Set.ncard L_head_p ≤ H.card * Set.ncard (EventSet S ∩ Set.Iic (2 * X / (p : ℝ))) := by
    calc Set.ncard L_head_p
        = hHeadP_fin.toFinset.card := by
            rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      _ = (hHeadP_fin.toFinset.image f).card := by
            refine (Finset.card_image_of_injOn ?_).symm
            intro a ha b hb h
            exact hinj (hHeadP_fin.mem_toFinset.mp ha) (hHeadP_fin.mem_toFinset.mp hb) h
      _ = Set.ncard (f '' L_head_p) := by
            rw [← Set.ncard_coe_finset, Finset.coe_image, Set.Finite.coe_toFinset]
      _ ≤ Set.ncard ((H : Set ι) ×ˢ (EventSet S ∩ Set.Iic (2 * X / (p : ℝ)))) :=
          Set.ncard_le_ncard himg (H.finite_toSet.prod hEvP_fin)
      _ = H.card * Set.ncard (EventSet S ∩ Set.Iic (2 * X / (p : ℝ))) := by
          rw [Set.ncard_prod, Set.ncard_coe_finset]
  calc (Set.ncard L_head_p : ℝ)
      ≤ (H.card : ℝ) * (Set.ncard (EventSet S ∩ Set.Iic (2 * X / (p : ℝ))) : ℝ) := by
        exact_mod_cast hnat
    _ ≤ (H.card : ℝ) * ((2 * X / (p : ℝ)) * totalRecipSum S) :=
        mul_le_mul_of_nonneg_left hEvP_card (Nat.cast_nonneg _)

/-- Helper: existence of a large finite set of changed degrees in `𝒟` below `b`. -/
theorem changed_degrees_lower {ι : Type*} {S : PrimeSpectrum ι} {n g : ℕ} {C : ℝ} {p : ℕ}
    (hC : 0 < C) (hg : 1 ≤ g) (hg_even : g % 2 = 0) (M : OddPrimeData S n g C p)
    (K_codim : ℕ) (X b : ℝ) (hb_ge : X ≤ b) (hb_reg : IsRegular S b)
    (hb_codim : M.fullCodim b ≤ K_codim)
    (O_const : ℝ)
    (hO_def : O_const = (M.q0 : ℝ) / (g : ℝ) + (M.q_min : ℝ) / (g : ℝ) +
      |M.E| / ((g : ℝ) * C) + (K_codim : ℝ) + 5)
    (hX_big : 8 * (g : ℝ) * C * (O_const + 1) ≤ X) :
    ∃ Q_cand : Finset ℕ,
      (∀ q ∈ Q_cand, q % 2 = M.ε % 2 ∧ M.J b q ≠ M.J M.a0 q) ∧
      X / ((g : ℝ) * C) - O_const ≤ (Q_cand.card : ℝ) := by
  classical
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hg)
  have hC_pos : 0 < C := hC
  have hO_nn : 0 ≤ O_const := by rw [hO_def]; positivity
  obtain ⟨badQ, hbadQ_card, hbadQ_prop⟩ := M.J_b_eq_inf_except b hb_reg
  let numX : ℝ := (X - M.E - C * (M.q0 : ℝ)) / (C * (g : ℝ))
  have hnumX_ge2 : 2 ≤ numX := by
    dsimp only [numX]
    rw [le_div_iff₀ (by positivity)]
    have h1 : M.E ≤ |M.E| := le_abs_self _
    have hq0_eq : C * (M.q0 : ℝ) = (g : ℝ) * C * ((M.q0 : ℝ) / (g : ℝ)) := by
      field_simp [ne_of_gt hg_pos]
    have hE_eq : |M.E| = (g : ℝ) * C * (|M.E| / ((g : ℝ) * C)) := by
      field_simp [ne_of_gt hg_pos, ne_of_gt hC_pos]
    have hO_ge : (g : ℝ) * C * O_const ≥
        C * (M.q0 : ℝ) + |M.E| + 5 * ((g : ℝ) * C) := by
      rw [hO_def]
      have h1' : 0 ≤ (g : ℝ) * C * ((M.q_min : ℝ) / (g : ℝ) + (K_codim : ℝ)) := by positivity
      linarith
    have hgC : 0 < (g : ℝ) * C := mul_pos hg_pos hC_pos
    nlinarith [hX_big, hO_ge, hO_nn, hgC, h1]
  let k_min : ℕ := M.q_min / g + 1
  let k_max : ℕ := Nat.floor numX - 1
  let Q_cand : Finset ℕ := ((Finset.Icc k_min k_max).image (fun k => M.q0 + g * k)) \ badQ
  have hfl_ge2 : 2 ≤ Nat.floor numX := Nat.le_floor hnumX_ge2
  refine ⟨Q_cand, ?_, ?_⟩
  · intro q hq
    rw [Finset.mem_sdiff, Finset.mem_image] at hq
    obtain ⟨⟨k, hkI, rfl⟩, hq_not_bad⟩ := hq
    have hpar : (M.q0 + g * k) % 2 = M.ε % 2 := by
      have h1 := M.hq0_parity
      have hgk : (g * k) % 2 = 0 := by rw [Nat.mul_mod, hg_even, zero_mul, Nat.zero_mod]
      omega
    refine ⟨hpar, ?_⟩
    have hq_ge : M.q_min ≤ M.q0 + g * k := by
      have hk_ge : M.q_min / g + 1 ≤ k := (Finset.mem_Icc.mp hkI).1
      have hg_pos_nat : 0 < g := lt_of_lt_of_le Nat.zero_lt_one hg
      have hdiv := Nat.div_add_mod M.q_min g
      have hmod := Nat.mod_lt M.q_min hg_pos_nat
      have hmul : g * (M.q_min / g + 1) ≤ g * k := Nat.mul_le_mul_left g hk_ge
      rw [mul_add, mul_one] at hmul
      omega
    have hq_lt_b : C * ((M.q0 + g * k : ℕ) : ℝ) + M.E < b := by
      have hk_le : k ≤ k_max := (Finset.mem_Icc.mp hkI).2
      have hk_lt_num : (k : ℝ) < numX := by
        have h1 : (k : ℝ) + 1 ≤ (Nat.floor numX : ℝ) := by
          exact_mod_cast (show k + 1 ≤ Nat.floor numX by dsimp only [k_max] at hk_le; omega)
        have h2 := Nat.floor_le (by linarith : 0 ≤ numX)
        linarith
      have hmul : (k : ℝ) * (C * (g : ℝ)) < X - M.E - C * (M.q0 : ℝ) :=
        (lt_div_iff₀ (by positivity : 0 < C * (g : ℝ))).mp hk_lt_num
      push_cast
      linarith [hb_ge]
    have hEq := hbadQ_prop k hq_ge hq_lt_b hq_not_bad
    rw [hEq, M.J_a0_zero _ hq_ge]
    exact M.J_inf_nonzero k
  · have hinj : Function.Injective (fun k : ℕ => M.q0 + g * k) := by
      intro k₁ k₂ h
      exact Nat.eq_of_mul_eq_mul_left (lt_of_lt_of_le Nat.zero_lt_one hg) (Nat.add_left_cancel h)
    have hcard_img : ((Finset.Icc k_min k_max).image (fun k => M.q0 + g * k)).card =
        (Finset.Icc k_min k_max).card := Finset.card_image_of_injective _ hinj
    have hsdiff : (Finset.Icc k_min k_max).card - badQ.card ≤ Q_cand.card := by
      rw [← hcard_img]
      exact Finset.le_card_sdiff badQ _
    have hIcc_card : (k_max : ℝ) - (k_min : ℝ) ≤ ((Finset.Icc k_min k_max).card : ℝ) := by
      rw [Nat.card_Icc]
      by_cases hle : k_min ≤ k_max
      · rw [show k_max + 1 - k_min = (k_max - k_min) + 1 by omega]
        push_cast [hle]
        linarith
      · push Not at hle
        have : (k_max : ℝ) < (k_min : ℝ) := by exact_mod_cast hle
        linarith [Nat.cast_nonneg (α := ℝ) (k_max + 1 - k_min)]
    have hfl_gt : numX - 1 < (Nat.floor numX : ℝ) := Nat.sub_one_lt_floor numX
    have hkmax_R : (k_max : ℝ) = (Nat.floor numX : ℝ) - 1 := by
      dsimp only [k_max]
      rw [Nat.cast_sub (by omega : 1 ≤ Nat.floor numX)]
      norm_num
    have hbad_le : (badQ.card : ℝ) ≤ (K_codim : ℝ) := by
      exact_mod_cast le_trans hbadQ_card hb_codim
    have hQ_ge_sub : ((Finset.Icc k_min k_max).card : ℝ) - (badQ.card : ℝ) ≤ (Q_cand.card : ℝ) := by
      by_cases hle : badQ.card ≤ (Finset.Icc k_min k_max).card
      · have : (((Finset.Icc k_min k_max).card - badQ.card : ℕ) : ℝ) ≤ (Q_cand.card : ℝ) := by
          exact_mod_cast hsdiff
        rwa [Nat.cast_sub hle] at this
      · push Not at hle
        have : ((Finset.Icc k_min k_max).card : ℝ) < (badQ.card : ℝ) := by exact_mod_cast hle
        linarith [Nat.cast_nonneg (α := ℝ) Q_cand.card]
    have hfrac : numX =
        X / ((g : ℝ) * C) - M.E / ((g : ℝ) * C) - (M.q0 : ℝ) / (g : ℝ) := by
      dsimp only [numX]
      field_simp [ne_of_gt hg_pos, ne_of_gt hC_pos]
    have hE_abs : M.E / ((g : ℝ) * C) ≤ |M.E| / ((g : ℝ) * C) :=
      div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
    have hkmin_le : (k_min : ℝ) ≤ (M.q_min : ℝ) / (g : ℝ) + 1 := by
      dsimp only [k_min]
      push_cast
      gcongr
      exact Nat.cast_div_le
    rw [hO_def]
    linarith

/-- **The count at the end of Section 4.** If the data of Section 4 exist for every large prime `p`,
with the slope `C` and the step `g` of the progression independent of `p`, then the reciprocal sum
diverges. -/
theorem odd_conclusion {ι : Type*} (S : PrimeSpectrum ι) (n g p0 : ℕ) (C : ℝ) (hC : 0 < C)
    (hg : 1 ≤ g) (hg_even : g % 2 = 0)
    (data : ReciprocalSumConverges S → ∀ p, Nat.Prime p → 3 ≤ p → p0 ≤ p →
      Nonempty (OddPrimeData S n g C p)) :
    ¬ ReciprocalSumConverges S := by
  classical
  intro hconv
  let S_tot := totalRecipSum S
  have hStot_nn : 0 ≤ S_tot := totalRecipSum_nonneg S
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hg)
  have hC_pos : 0 < C := hC
  have h2n3_pos : (0 : ℝ) < 2 * (n : ℝ) + 3 := by positivity
  obtain ⟨H, hH⟩ := exists_head_tailRecipSum_lt S hconv
    (by positivity : 0 < 1 / (8 * (2 * (n : ℝ) + 3) * (g : ℝ) * C))
  obtain ⟨P_min, hP_min⟩ := exists_nat_gt
    (8 * (2 * (n : ℝ) + 3) * (g : ℝ) * C * ((H.card : ℝ) * S_tot + 1))
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max (max 3 p0) P_min)
  have hp2 : 2 ≤ p := by
    have := le_trans (le_trans (le_max_left 3 p0) (le_max_left _ P_min)) hp_ge; omega
  have hp0 : p0 ≤ p := le_trans (le_trans (le_max_right 3 p0) (le_max_left _ P_min)) hp_ge
  have hp3 : 3 ≤ p := le_trans (le_trans (le_max_left 3 p0) (le_max_left _ P_min)) hp_ge
  obtain ⟨M⟩ := data hconv p hp_prime hp3 hp0
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 1 ≤ p) (by omega))
  have hp_bound : 2 * (2 * (n : ℝ) + 3) * ((H.card : ℝ) * S_tot / (p : ℝ)) <
      1 / (4 * (g : ℝ) * C) := by
    have hPgt : 8 * (2 * (n : ℝ) + 3) * (g : ℝ) * C * ((H.card : ℝ) * S_tot + 1) < (p : ℝ) :=
      lt_of_lt_of_le hP_min (by exact_mod_cast (le_trans (le_max_right _ P_min) hp_ge))
    rw [lt_div_iff₀ (by positivity : 0 < 4 * (g : ℝ) * C)]
    have h1 : 2 * (2 * (n : ℝ) + 3) * ((H.card : ℝ) * S_tot / (p : ℝ)) *
        (4 * (g : ℝ) * C) =
        (8 * (2 * (n : ℝ) + 3) * (g : ℝ) * C * ((H.card : ℝ) * S_tot)) / (p : ℝ) := by ring
    rw [h1, div_lt_one hpR]
    have h2 : 0 ≤ 8 * (2 * (n : ℝ) + 3) * (g : ℝ) * C := by positivity
    nlinarith
  have hH_bound : 2 * (2 * (n : ℝ) + 3) * tailRecipSum S H < 1 / (4 * (g : ℝ) * C) := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < 8 * (2 * (n : ℝ) + 3) * (g : ℝ) * C)).mp hH
    rw [lt_div_iff₀ (by positivity : 0 < 4 * (g : ℝ) * C)]
    nlinarith
  have hfull_tight : IsTight (M.fullCodim) :=
    lemma_4_2_odd_codim_tight_proof S hconv M.localRank M.rank_bounded_per_prime
      (M.D) (M.hD) (M.fullCodim) (M.fullCodim_le_strip)
  have hT_tight : IsTight (M.T) := by
    intro ε hε
    obtain ⟨K, X₀, hKX⟩ := hfull_tight ε hε
    refine ⟨K, X₀, fun X hX => le_trans (measure_mono ?_) (hKX X hX)⟩
    intro a ⟨haI, haK⟩
    exact ⟨haI, lt_of_lt_of_le haK (M.T_le_full a)⟩
  obtain ⟨K_codim, X_tight, hK_tight⟩ := hfull_tight (1 / 2) (by norm_num)
  let ε_dil : ℝ := 1 / (8 * (2 * (n : ℝ) + 3) * (g : ℝ) * C)
  have hε_dil : 0 < ε_dil := by positivity
  obtain ⟨X_dil, hX_dil⟩ := lemma_2_3_dilation_proof S hconv (M.T) p hp2
    (M.T_const) hT_tight (M.T_dilation) ε_dil hε_dil
  let O_const : ℝ := (M.q0 : ℝ) / (g : ℝ) + (M.q_min : ℝ) / (g : ℝ) +
    |M.E| / ((g : ℝ) * C) + (K_codim : ℝ) + 5
  obtain ⟨X, hX_tight, hX_dil2, hX_a0, hX1, hX_big⟩ :
      ∃ X : ℝ, X_tight ≤ X ∧ X_dil ≤ 2 * X ∧ M.a0 ≤ X ∧ 1 ≤ X ∧
        8 * (g : ℝ) * C * (O_const + 1) ≤ X := by
    refine ⟨max (max (max X_tight (X_dil / 2)) (max M.a0 1)) (8 * (g : ℝ) * C * (O_const + 1)),
      ?_, ?_, ?_, ?_, le_max_right _ _⟩
    · exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    · have : X_dil / 2 ≤ max (max (max X_tight (X_dil / 2)) (max M.a0 1))
          (8 * (g : ℝ) * C * (O_const + 1)) :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
      linarith
    · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
    · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  obtain ⟨b, hbI, hb_reg, hb_codim⟩ :
      ∃ b : ℝ, b ∈ Set.Icc X (2 * X) ∧ IsRegular S b ∧ M.fullCodim b ≤ K_codim := by
    by_contra hnone
    push Not at hnone
    have hsub : Set.Icc X (2 * X) ⊆
        {a : ℝ | a ∈ Set.Icc X (2 * X) ∧ K_codim < M.fullCodim a} ∪ EventSet S := by
      intro a haI
      by_cases hEv : a ∈ EventSet S
      · exact Or.inr hEv
      · left
        have hreg : IsRegular S a := ⟨by linarith [haI.1, hX1], hEv⟩
        exact ⟨haI, hnone a haI hreg⟩
    have hEv0 : volume (EventSet S) = 0 := (eventSet_countable S hconv).measure_zero volume
    have hvol_le : volume (Set.Icc X (2 * X)) ≤ ENNReal.ofReal ((1 / 2) * X) := by
      calc volume (Set.Icc X (2 * X))
          ≤ volume {a : ℝ | a ∈ Set.Icc X (2 * X) ∧ K_codim < M.fullCodim a} +
              volume (EventSet S) :=
            le_trans (measure_mono hsub) (measure_union_le _ _)
        _ ≤ ENNReal.ofReal ((1 / 2) * X) := by rw [hEv0, add_zero]; exact hK_tight X hX_tight
    rw [Real.volume_Icc, show 2 * X - X = X by ring] at hvol_le
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hvol_le
    linarith
  obtain ⟨Q_cand, hQ_changed, hQ_lower⟩ :=
    changed_degrees_lower hC hg hg_even M K_codim X b hbI.1 hb_reg hb_codim
      O_const rfl hX_big
  have hBad := hX_dil (2 * X) hX_dil2
  have hTail := tail_label_bound_aux S hconv H (2 * X) (by linarith)
  obtain ⟨hHeadP_fin, hHeadP_card⟩ :=
    head_labels_card S hconv H p (by omega) X (by linarith)
  let L_all : Finset (ι × ℕ) := hBad.1.toFinset ∪ hTail.1.toFinset ∪ hHeadP_fin.toFinset
  have hQ_sub : Q_cand ⊆ L_all.biUnion (fun q => Finset.Icc (M.I q.1 q.2 - 1)
      (M.I q.1 q.2 + 2 * n + 1)) := by
    intro q hq
    obtain ⟨hpar, hne⟩ := hQ_changed q hq
    obtain ⟨i, m, hm1, _, hmb, hbad_or_p, hI1, hI2⟩ :=
      M.trace_change_hit b hb_reg (le_trans hX_a0 hbI.1) q hpar hne
    have hm2X : (m : ℝ) * S.ℓ i ≤ 2 * X := le_trans hmb.le hbI.2
    have hmem_all : (i, m) ∈ L_all := by
      rcases hbad_or_p with hbad | hp_ev
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (hBad.1.mem_toFinset.mpr ⟨hm1, hm2X, hbad⟩))
      · by_cases hiH : i ∈ H
        · exact Finset.mem_union_right _
            (hHeadP_fin.mem_toFinset.mpr ⟨hiH, hm1, hm2X, hp_ev⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (hTail.1.mem_toFinset.mpr ⟨hiH, hm1, hm2X⟩))
    rw [Finset.mem_biUnion]
    refine ⟨(i, m), hmem_all, ?_⟩
    dsimp only
    exact Finset.mem_Icc.mpr ⟨by omega, hI2⟩
  have hQ_upper_nat : Q_cand.card ≤ (2 * n + 3) * L_all.card := by
    calc Q_cand.card
        ≤ (L_all.biUnion (fun q => Finset.Icc (M.I q.1 q.2 - 1)
            (M.I q.1 q.2 + 2 * n + 1))).card := Finset.card_le_card hQ_sub
      _ ≤ ∑ q ∈ L_all, (Finset.Icc (M.I q.1 q.2 - 1)
            (M.I q.1 q.2 + 2 * n + 1)).card := Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ L_all, (2 * n + 3) := by
          refine Finset.sum_le_sum (fun q _ => ?_)
          rw [Nat.card_Icc]; omega
      _ = (2 * n + 3) * L_all.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hLall_card : (L_all.card : ℝ) ≤
      ε_dil * (2 * X) + 2 * X * tailRecipSum S H + (H.card : ℝ) * ((2 * X / (p : ℝ)) * S_tot) := by
    have hnat : L_all.card ≤
        hBad.1.toFinset.card + hTail.1.toFinset.card + hHeadP_fin.toFinset.card :=
      le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h1 : (hBad.1.toFinset.card : ℝ) ≤ ε_dil * (2 * X) := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; exact hBad.2
    have h2 : (hTail.1.toFinset.card : ℝ) ≤ 2 * X * tailRecipSum S H := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; exact hTail.2
    have h3 : (hHeadP_fin.toFinset.card : ℝ) ≤ (H.card : ℝ) * ((2 * X / (p : ℝ)) * S_tot) := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; exact hHeadP_card
    have hR : (L_all.card : ℝ) ≤
        (hBad.1.toFinset.card : ℝ) + (hTail.1.toFinset.card : ℝ) + (hHeadP_fin.toFinset.card : ℝ) := by
      exact_mod_cast hnat
    linarith [hR, h1, h2, h3]
  have hQ_upper : (Q_cand.card : ℝ) ≤ (2 * (n : ℝ) + 3) *
      (ε_dil * (2 * X) + 2 * X * tailRecipSum S H + (H.card : ℝ) * ((2 * X / (p : ℝ)) * S_tot)) := by
    have h1 : (Q_cand.card : ℝ) ≤ (2 * (n : ℝ) + 3) * (L_all.card : ℝ) := by
      exact_mod_cast hQ_upper_nat
    exact le_trans h1 (mul_le_mul_of_nonneg_left hLall_card (by positivity))
  have hXpos : 0 < X := by linarith
  have hterm1 : (2 * (n : ℝ) + 3) * (ε_dil * (2 * X)) = X / (4 * (g : ℝ) * C) := by
    dsimp only [ε_dil]
    field_simp [ne_of_gt hg_pos, ne_of_gt hC_pos, ne_of_gt h2n3_pos]
    ring
  have hterm2 : (2 * (n : ℝ) + 3) * (2 * X * tailRecipSum S H) < X / (4 * (g : ℝ) * C) := by
    have hmul := mul_lt_mul_of_pos_right hH_bound hXpos
    have hlhs : (2 * (n : ℝ) + 3) * (2 * X * tailRecipSum S H) =
        2 * (2 * (n : ℝ) + 3) * tailRecipSum S H * X := by ring
    have hrhs : 1 / (4 * (g : ℝ) * C) * X = X / (4 * (g : ℝ) * C) := by ring
    linarith [hmul, hlhs, hrhs]
  have hterm3 : (2 * (n : ℝ) + 3) * ((H.card : ℝ) * ((2 * X / (p : ℝ)) * S_tot)) <
      X / (4 * (g : ℝ) * C) := by
    have hmul := mul_lt_mul_of_pos_right hp_bound hXpos
    have hlhs : (2 * (n : ℝ) + 3) * ((H.card : ℝ) * ((2 * X / (p : ℝ)) * S_tot)) =
        2 * (2 * (n : ℝ) + 3) * ((H.card : ℝ) * S_tot / (p : ℝ)) * X := by ring
    have hrhs : 1 / (4 * (g : ℝ) * C) * X = X / (4 * (g : ℝ) * C) := by ring
    linarith [hmul, hlhs, hrhs]
  have hO_lt : O_const < X / (8 * (g : ℝ) * C) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [hX_big, hg_pos, hC_pos]
  have hQ_upper_strict : (Q_cand.card : ℝ) < 3 * X / (4 * (g : ℝ) * C) := by
    have h1 : (2 * (n : ℝ) + 3) *
        (ε_dil * (2 * X) + 2 * X * tailRecipSum S H + (H.card : ℝ) * ((2 * X / (p : ℝ)) * S_tot)) =
        (2 * (n : ℝ) + 3) * (ε_dil * (2 * X)) +
        (2 * (n : ℝ) + 3) * (2 * X * tailRecipSum S H) +
        (2 * (n : ℝ) + 3) * ((H.card : ℝ) * ((2 * X / (p : ℝ)) * S_tot)) := by ring
    have h3 : X / (4 * (g : ℝ) * C) + X / (4 * (g : ℝ) * C) + X / (4 * (g : ℝ) * C) =
        3 * X / (4 * (g : ℝ) * C) := by ring
    linarith [hQ_upper, h1, h3, hterm1, hterm2, hterm3]
  have hQ_lower_strict : 7 * X / (8 * (g : ℝ) * C) < (Q_cand.card : ℝ) := by
    have h4 : X / ((g : ℝ) * C) - X / (8 * (g : ℝ) * C) = 7 * X / (8 * (g : ℝ) * C) := by
      ring
    linarith [hQ_lower, hO_lt, h4]
  have hfinal : 3 * X / (4 * (g : ℝ) * C) < 7 * X / (8 * (g : ℝ) * C) := by
    have h5 : 7 * X / (8 * (g : ℝ) * C) - 3 * X / (4 * (g : ℝ) * C) =
        X / (8 * (g : ℝ) * C) := by ring
    have h6 : 0 < X / (8 * (g : ℝ) * C) := by positivity
    linarith [h5, h6]
  exact absurd (lt_trans hQ_upper_strict (lt_trans hfinal hQ_lower_strict)) (lt_irrefl _)

end RecipLen.Odd
