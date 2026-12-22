-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import GeodesicReciprocal.Defs.Spectrum
public import GeodesicReciprocal.Defs.MainAssembly
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace GeodesicReciprocal

/-- Helper: if `S` converges, then `{i | S.ℓ i ≤ L}` is finite for every `L : ℝ`. -/
private lemma countingSet_finite_of_conv {ι : Type*} (S : PrimeSpectrum ι)
    (hconv : ReciprocalSumConverges S) (L : ℝ) :
    (countingSet S L).Finite := by
  by_cases hL : L ≤ 0
  · have hemp : countingSet S L = ∅ := by
      ext i
      simp only [countingSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_le_of_lt hL (S.pos i)
    rw [hemp]
    exact Set.finite_empty
  · push Not at hL
    have hsub : countingSet S L ⊆ {i : ι | L⁻¹ ≤ (S.ℓ i)⁻¹} := by
      intro i hi
      simp only [countingSet, Set.mem_ofPred_eq] at hi ⊢
      exact inv_anti₀ (S.pos i) hi
    have hfin : {i : ι | L⁻¹ ≤ (S.ℓ i)⁻¹}.Finite := by
      have h0 : (0 : ℝ) < L⁻¹ := inv_pos.mpr hL
      have ht := hconv.tendsto_cofinite_zero
      rw [Metric.tendsto_nhds] at ht
      have hev := ht (L⁻¹) h0
      rw [Filter.eventually_cofinite] at hev
      refine hev.subset ?_
      intro i hi
      simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, not_lt] at hi ⊢
      have hpos : 0 ≤ (S.ℓ i)⁻¹ := inv_nonneg.mpr (S.pos i).le
      rwa [abs_of_nonneg hpos]
    exact hfin.subset hsub

/-- Helper: dyadic convergence bound for Equation (1). -/
private lemma summable_of_polylog_bound {ι : Type*} (S : PrimeSpectrum ι)
    {ε M L₀ : ℝ} (hε : 0 < ε) (hM : 0 < M) (hL₀ : 2 ≤ L₀)
    (hbound : ∀ L : ℝ, L₀ ≤ L → ∀ s : Finset ι, (∀ i ∈ s, S.ℓ i ≤ L) →
      (s.card : ℝ) ≤ M * L / (Real.log L) ^ (1 + ε)) :
    ReciprocalSumConverges S := by
  classical
  have hfin0 : (countingSet S L₀).Finite := by
    by_contra hinf
    have hinf' : (countingSet S L₀).Infinite := hinf
    set N := Nat.floor (M * L₀ / (Real.log L₀) ^ (1 + ε)) + 1
    obtain ⟨s, hs_sub, hs_card⟩ := hinf'.exists_subset_card_eq N
    have hle := hbound L₀ le_rfl s (fun i hi => hs_sub hi)
    rw [hs_card] at hle
    have hgt : M * L₀ / (Real.log L₀) ^ (1 + ε) < (N : ℝ) := by
      dsimp [N]
      push_cast
      exact Nat.lt_floor_add_one _
    linarith
  set F0 : Finset ι := hfin0.toFinset
  set C0 : ℝ := ∑ i ∈ F0, (S.ℓ i)⁻¹
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_rpow_pos : 0 < (Real.log 2) ^ (1 + ε) := Real.rpow_pos_of_pos hlog2_pos _
  have hp_summable : Summable (fun k : ℕ => ((k + 1 : ℝ) ^ (1 + ε))⁻¹) := by
    have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + ε))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + ε)
    have h2 : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ (1 + ε))⁻¹) :=
      (summable_nat_add_iff 1).mpr h1
    exact h2.congr (fun k => by push_cast; rfl)
  set C1 : ℝ := (2 * M / (Real.log 2) ^ (1 + ε)) * ∑' k : ℕ, ((k + 1 : ℝ) ^ (1 + ε))⁻¹
  refine summable_of_sum_le (fun i => inv_nonneg.mpr (S.pos i).le) (c := C0 + C1) ?_
  intro s
  set s0 := s.filter (fun i => S.ℓ i ≤ L₀)
  set sHi := s.filter (fun i => ¬ S.ℓ i ≤ L₀)
  have hsplit : ∑ i ∈ s, (S.ℓ i)⁻¹ = (∑ i ∈ s0, (S.ℓ i)⁻¹) + ∑ i ∈ sHi, (S.ℓ i)⁻¹ := by
    rw [← Finset.sum_filter_add_sum_filter_not s (fun i => S.ℓ i ≤ L₀)]
  rw [hsplit]
  have hs0_le : ∑ i ∈ s0, (S.ℓ i)⁻¹ ≤ C0 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => inv_nonneg.mpr (S.pos i).le)
    intro i hi
    rw [Finset.mem_filter] at hi
    exact hfin0.mem_toFinset.mpr hi.2
  suffices hsHi_le : ∑ i ∈ sHi, (S.ℓ i)⁻¹ ≤ C1 by linarith
  by_cases hsHi_emp : sHi = ∅
  · rw [hsHi_emp, Finset.sum_empty]
    have htsum_nn : 0 ≤ ∑' k : ℕ, ((k + 1 : ℝ) ^ (1 + ε))⁻¹ :=
      tsum_nonneg (fun k => inv_nonneg.mpr (Real.rpow_nonneg (by positivity) _))
    exact mul_nonneg (div_nonneg (by linarith) hlog2_rpow_pos.le) htsum_nn
  · have hne : sHi.Nonempty := Finset.nonempty_iff_ne_empty.mpr hsHi_emp
    set B := sHi.sup' hne S.ℓ
    obtain ⟨K, hK⟩ : ∃ K : ℕ, B ≤ (2 : ℝ) ^ K * L₀ := by
      obtain ⟨K, hK⟩ := exists_nat_gt (B / L₀)
      refine ⟨K, ?_⟩
      have h2K : (K : ℝ) ≤ (2 : ℝ) ^ K := by
        exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := K))
      have hL₀_pos : 0 < L₀ := by linarith
      exact (div_le_iff₀ hL₀_pos).mp (le_trans hK.le h2K)
    set shell : ℕ → Finset ι := fun k =>
      sHi.filter (fun i => (2 : ℝ) ^ k * L₀ < S.ℓ i ∧ S.ℓ i ≤ (2 : ℝ) ^ (k + 1) * L₀)
    have hcover : ∑ i ∈ sHi, (S.ℓ i)⁻¹ ≤ ∑ k ∈ Finset.range K, ∑ i ∈ shell k, (S.ℓ i)⁻¹ := by
      have hsub : sHi ⊆ (Finset.range K).biUnion shell := by
        intro i hi
        have hi_gt : L₀ < S.ℓ i := lt_of_not_ge (Finset.mem_filter.mp hi).2
        have hi_le : S.ℓ i ≤ (2 : ℝ) ^ K * L₀ := le_trans (Finset.le_sup' S.ℓ hi) hK
        have hex : ∃ k : ℕ, S.ℓ i ≤ (2 : ℝ) ^ k * L₀ := ⟨K, hi_le⟩
        set m := Nat.find hex
        have hm_le : S.ℓ i ≤ (2 : ℝ) ^ m * L₀ := Nat.find_spec hex
        have hm_pos : 0 < m := by
          by_contra hm0
          have : m = 0 := Nat.eq_zero_of_not_pos hm0
          rw [this, pow_zero, one_mul] at hm_le
          linarith
        have hm_lt_K : m - 1 < K := by
          have hm_le_K : m ≤ K := Nat.find_min' hex hi_le
          omega
        have hm_prev : (2 : ℝ) ^ (m - 1) * L₀ < S.ℓ i := by
          have := Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos)
          exact lt_of_not_ge this
        rw [Finset.mem_biUnion]
        refine ⟨m - 1, Finset.mem_range.mpr hm_lt_K, ?_⟩
        rw [Finset.mem_filter]
        refine ⟨hi, hm_prev, ?_⟩
        rwa [Nat.sub_add_cancel hm_pos]
      have hbiU_le_R : ∀ (t : Finset ℕ) (f : ℕ → Finset ι) (g : ι → ℝ),
          (∀ i, 0 ≤ g i) → ∑ i ∈ t.biUnion f, g i ≤ ∑ k ∈ t, ∑ i ∈ f k, g i := by
        intro t f g hg
        induction t using Finset.induction_on with
        | empty => simp
        | @insert k t hk ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert hk]
          have h1 := Finset.sum_union_inter (s₁ := f k) (s₂ := t.biUnion f) (f := g)
          have h2 : 0 ≤ ∑ i ∈ f k ∩ t.biUnion f, g i := Finset.sum_nonneg (fun i _ => hg i)
          linarith
      calc ∑ i ∈ sHi, (S.ℓ i)⁻¹
          ≤ ∑ i ∈ (Finset.range K).biUnion shell, (S.ℓ i)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => inv_nonneg.mpr (S.pos i).le)
        _ ≤ ∑ k ∈ Finset.range K, ∑ i ∈ shell k, (S.ℓ i)⁻¹ :=
            hbiU_le_R (Finset.range K) shell (fun i => (S.ℓ i)⁻¹) (fun i => inv_nonneg.mpr (S.pos i).le)
    have hshell : ∀ k : ℕ, ∑ i ∈ shell k, (S.ℓ i)⁻¹ ≤
        (2 * M / (Real.log 2) ^ (1 + ε)) * ((k + 1 : ℝ) ^ (1 + ε))⁻¹ := by
      intro k
      set Lk : ℝ := (2 : ℝ) ^ (k + 1) * L₀
      have hLk_ge : L₀ ≤ Lk := by
        have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
        nlinarith
      have hlow_pos : 0 < (2 : ℝ) ^ k * L₀ := by positivity
      have hcard := hbound Lk hLk_ge (shell k) (fun i hi => (Finset.mem_filter.mp hi).2.2)
      have hsum_le : ∑ i ∈ shell k, (S.ℓ i)⁻¹ ≤ ((shell k).card : ℝ) * ((2 : ℝ) ^ k * L₀)⁻¹ := by
        calc ∑ i ∈ shell k, (S.ℓ i)⁻¹
            ≤ ∑ _i ∈ shell k, ((2 : ℝ) ^ k * L₀)⁻¹ := by
              refine Finset.sum_le_sum ?_
              intro i hi
              exact inv_anti₀ hlow_pos (Finset.mem_filter.mp hi).2.1.le
          _ = ((shell k).card : ℝ) * ((2 : ℝ) ^ k * L₀)⁻¹ := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hlog_ge : ((k + 1 : ℝ) * Real.log 2) ≤ Real.log Lk := by
        have h2pow_le : (2 : ℝ) ^ (k + 1) ≤ Lk := by
          have : (2 : ℝ) ^ (k + 1) * 1 ≤ (2 : ℝ) ^ (k + 1) * L₀ :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
        have h1 : Real.log ((2 : ℝ) ^ (k + 1)) ≤ Real.log Lk :=
          Real.log_le_log (by positivity) h2pow_le
        rw [Real.log_pow] at h1
        simpa [Nat.cast_add, Nat.cast_one] using h1
      have hlog_pos : 0 < (k + 1 : ℝ) * Real.log 2 := by positivity
      have hrpow_le : ((k + 1 : ℝ) * Real.log 2) ^ (1 + ε) ≤ (Real.log Lk) ^ (1 + ε) :=
        Real.rpow_le_rpow hlog_pos.le hlog_ge (by linarith)
      have hLk_eq : Lk * ((2 : ℝ) ^ k * L₀)⁻¹ = 2 := by
        dsimp [Lk]
        rw [pow_succ']
        have hne : (2 : ℝ) ^ k * L₀ ≠ 0 := hlow_pos.ne'
        field_simp [hne]
      calc ∑ i ∈ shell k, (S.ℓ i)⁻¹
          ≤ ((shell k).card : ℝ) * ((2 : ℝ) ^ k * L₀)⁻¹ := hsum_le
        _ ≤ (M * Lk / (Real.log Lk) ^ (1 + ε)) * ((2 : ℝ) ^ k * L₀)⁻¹ :=
            mul_le_mul_of_nonneg_right hcard (inv_nonneg.mpr hlow_pos.le)
        _ = (M * (Lk * ((2 : ℝ) ^ k * L₀)⁻¹)) / (Real.log Lk) ^ (1 + ε) := by ring
        _ = (2 * M) / (Real.log Lk) ^ (1 + ε) := by rw [hLk_eq]; ring
        _ ≤ (2 * M) / ((k + 1 : ℝ) * Real.log 2) ^ (1 + ε) :=
            div_le_div_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos hlog_pos _) hrpow_le
        _ = (2 * M) / ((k + 1 : ℝ) ^ (1 + ε) * (Real.log 2) ^ (1 + ε)) := by
            rw [Real.mul_rpow (by positivity) hlog2_pos.le]
        _ = (2 * M / (Real.log 2) ^ (1 + ε)) * ((k + 1 : ℝ) ^ (1 + ε))⁻¹ := by
            field_simp [hlog2_rpow_pos.ne', (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < k + 1) (1 + ε)).ne']
    calc ∑ i ∈ sHi, (S.ℓ i)⁻¹
        ≤ ∑ k ∈ Finset.range K, ∑ i ∈ shell k, (S.ℓ i)⁻¹ := hcover
      _ ≤ ∑ k ∈ Finset.range K,
            (2 * M / (Real.log 2) ^ (1 + ε)) * ((k + 1 : ℝ) ^ (1 + ε))⁻¹ :=
          Finset.sum_le_sum (fun k _ => hshell k)
      _ = (2 * M / (Real.log 2) ^ (1 + ε)) * ∑ k ∈ Finset.range K, ((k + 1 : ℝ) ^ (1 + ε))⁻¹ := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * M / (Real.log 2) ^ (1 + ε)) * ∑' k : ℕ, ((k + 1 : ℝ) ^ (1 + ε))⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by linarith) hlog2_rpow_pos.le)
          exact hp_summable.sum_le_tsum (Finset.range K)
            (fun k _ => inv_nonneg.mpr (Real.rpow_nonneg (by positivity) _))

/-- Proof of Equation (1) (`corollary_1_1_count`). -/
theorem corollary_1_1_count_proof {ι : Type*} (S : PrimeSpectrum ι)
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
          Filter.atTop = ⊤) := by
  have hpart1 : ∀ ε : ℝ, 0 < ε → ∀ M : ℝ, 0 < M → ∀ L₀ : ℝ,
      ∃ L : ℝ, L₀ ≤ L ∧ 1 < L ∧
        ∃ s : Finset ι, (∀ i ∈ s, S.ℓ i ≤ L) ∧
          M * L / (Real.log L) ^ (1 + ε) < (s.card : ℝ) := by
    intro ε hε M hM L₀
    by_contra hno
    push Not at hno
    have hconv : ReciprocalSumConverges S :=
      summable_of_polylog_bound S hε hM (le_max_right L₀ 2) (fun L hL s hs =>
        hno L (le_trans (le_max_left L₀ 2) hL) (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
          (le_trans (le_max_right L₀ 2) hL)) s hs)
    exact hdiv hconv
  refine ⟨hpart1, ?_⟩
  intro hfin ε hε
  set f : ℝ → EReal := fun L =>
    (((Set.ncard (countingSet S L) : ℝ) * (Real.log L) ^ (1 + ε) / L : ℝ) : EReal)
  have hge_real : ∀ M : ℝ, 0 < M → (M : EReal) ≤ Filter.limsup f Filter.atTop := by
    intro M hM
    refine Filter.le_limsup_of_frequently_le ?_
    rw [Filter.frequently_atTop]
    intro L₀
    obtain ⟨L, hL0, hL1, s, hs, hgt⟩ := hpart1 ε hε M hM L₀
    refine ⟨L, hL0, ?_⟩
    have hscard : (s.card : ℝ) ≤ (Set.ncard (countingSet S L) : ℝ) := by
      have hsub : (s : Set ι) ⊆ countingSet S L := fun i hi => hs i hi
      have hnc : s.card ≤ Set.ncard (countingSet S L) := by
        simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub (hfin L)
      exact_mod_cast hnc
    have hL_pos : 0 < L := by linarith
    have hlog_pos : 0 < Real.log L := Real.log_pos hL1
    have hrpow_pos : 0 < (Real.log L) ^ (1 + ε) := Real.rpow_pos_of_pos hlog_pos _
    have hineq : M ≤ (Set.ncard (countingSet S L) : ℝ) * (Real.log L) ^ (1 + ε) / L := by
      have h1 : M * L / (Real.log L) ^ (1 + ε) ≤ (Set.ncard (countingSet S L) : ℝ) :=
        le_trans hgt.le hscard
      rw [div_le_iff₀ hrpow_pos] at h1
      rw [le_div_iff₀ hL_pos]
      linarith
    exact EReal.coe_le_coe_iff.mpr hineq
  rw [eq_top_iff]
  by_contra hlt
  cases hval : Filter.limsup f Filter.atTop with
  | bot =>
    have h1 := hge_real 1 zero_lt_one
    rw [hval] at h1
    exact absurd h1 (not_le_of_gt (EReal.bot_lt_coe 1))
  | top =>
    exact hlt (le_of_eq hval.symm)
  | coe r =>
    have h1 := hge_real (max r 0 + 1) (by positivity)
    rw [hval] at h1
    have h2 : max r 0 + 1 ≤ r := by exact_mod_cast h1
    linarith [le_max_left r 0]

/-- Proof of Equation (3). -/
theorem eq_2_3_tail_bound_proof {ι : Type*} (S : PrimeSpectrum ι)
    (hconv : ReciprocalSumConverges S) (H : Finset ι) (X : ℝ) (hX : 0 ≤ X) :
    (TailLabelSetUpTo S H X).Finite ∧
      ((Set.ncard (TailLabelSetUpTo S H X) : ℝ) ≤ X * tailRecipSum S H) := by
  classical
  have hfinI : (countingSet S X).Finite := countingSet_finite_of_conv S hconv X
  set F : Finset ι := hfinI.toFinset.filter (fun i => i ∉ H)
  set lbl : Finset (ι × ℕ) :=
    F.biUnion (fun i => (Finset.Icc 1 (Nat.floor (X / S.ℓ i))).map
      ⟨fun m => (i, m), fun _ _ h => (Prod.mk.inj h).2⟩)
  have heq : TailLabelSetUpTo S H X = (lbl : Set (ι × ℕ)) := by
    ext ⟨i, m⟩
    simp only [TailLabelSetUpTo, Set.mem_ofPred_eq, Finset.mem_coe, lbl, Finset.mem_biUnion,
      Finset.mem_map, Finset.mem_Icc, F,
      Finset.mem_filter, Set.Finite.mem_toFinset, countingSet]
    constructor
    · rintro ⟨hiH, hm1, hmle⟩
      have hiX : S.ℓ i ≤ X := by
        have h1m : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        nlinarith [S.pos i]
      have hmfl : m ≤ Nat.floor (X / S.ℓ i) := by
        rw [Nat.le_floor_iff (div_nonneg hX (S.pos i).le)]
        exact (le_div_iff₀ (S.pos i)).mpr hmle
      exact ⟨i, ⟨hiX, hiH⟩, m, ⟨hm1, hmfl⟩, rfl⟩
    · rintro ⟨i', ⟨_, hiH⟩, m', ⟨hm1, hmfl⟩, hpair⟩
      cases hpair
      refine ⟨hiH, hm1, ?_⟩
      have hmle : (m : ℝ) ≤ X / S.ℓ i :=
        le_trans (by exact_mod_cast hmfl) (Nat.floor_le (div_nonneg hX (S.pos i).le))
      exact (le_div_iff₀ (S.pos i)).mp hmle
  rw [heq]
  refine ⟨lbl.finite_toSet, ?_⟩
  rw [Set.ncard_coe_finset]
  have hcard : (lbl.card : ℝ) ≤ ∑ i ∈ F, X * (S.ℓ i)⁻¹ := by
    have h1 : lbl.card ≤ ∑ i ∈ F, Nat.floor (X / S.ℓ i) := by
      calc lbl.card
          ≤ ∑ i ∈ F, ((Finset.Icc 1 (Nat.floor (X / S.ℓ i))).map
              ⟨fun m => (i, m), fun _ _ h => (Prod.mk.inj h).2⟩).card := Finset.card_biUnion_le
        _ = ∑ i ∈ F, Nat.floor (X / S.ℓ i) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.card_map, Nat.card_Icc]
            omega
    calc (lbl.card : ℝ)
        ≤ ∑ i ∈ F, (Nat.floor (X / S.ℓ i) : ℝ) := by exact_mod_cast h1
      _ ≤ ∑ i ∈ F, X * (S.ℓ i)⁻¹ := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          rw [← div_eq_mul_inv]
          exact Nat.floor_le (div_nonneg hX (S.pos i).le)
  have hsum_tail : Summable (fun i : ι => if i ∈ H then (0 : ℝ) else (S.ℓ i)⁻¹) := by
    refine Summable.of_nonneg_of_le
      (fun i => by split_ifs <;> [exact le_rfl; exact inv_nonneg.mpr (S.pos i).le])
      (fun i => ?_) hconv
    split_ifs
    · exact inv_nonneg.mpr (S.pos i).le
    · exact le_rfl
  calc (lbl.card : ℝ)
      ≤ ∑ i ∈ F, X * (S.ℓ i)⁻¹ := hcard
    _ = X * ∑ i ∈ F, (if i ∈ H then (0 : ℝ) else (S.ℓ i)⁻¹) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hiH : i ∉ H := (Finset.mem_filter.mp hi).2
        simp [hiH]
    _ ≤ X * tailRecipSum S H := by
        refine mul_le_mul_of_nonneg_left ?_ hX
        simpa [tailRecipSum] using hsum_tail.sum_le_tsum F
          (fun i _ => by split_ifs <;> [exact le_rfl; exact inv_nonneg.mpr (S.pos i).le])

/-- Proof of Proposition 2.1, index part, for the abstract data `IndexIterationData`. -/
theorem proposition_2_1_index_iteration_proof {ι : Type*} (D : IndexIterationData ι) :
    ∃ (Δ : ι → ℝ) (B : ℝ),
      (∀ i : ι, 0 ≤ Δ i) ∧
      (∀ (i : ι) (m : ℕ), 1 ≤ m → |(D.I i m : ℝ) - (m : ℝ) * Δ i| ≤ (D.n : ℝ)) ∧
      (∀ (i : ι) (m : ℕ), 1 ≤ m →
        |(D.I i (2 * m) : ℝ) - 2 * (D.I i m : ℝ)| ≤ (D.n : ℝ)) ∧
      (∀ (i : ι) (m : ℕ), 1 ≤ m → D.I i m ≤ D.I i (2 * m)) ∧
      (∀ i : ι, Δ i / D.S.ℓ i ≤ B) := by
  let a : ι → ℕ → ℝ := fun i m => (D.I i m : ℝ) + (D.n : ℝ)
  let b : ι → ℕ → ℝ := fun i m => (D.I i m : ℝ) - (D.n : ℝ)
  have ha_sub : ∀ i m r, 1 ≤ m → 1 ≤ r → a i (m + r) ≤ a i m + a i r := by
    intro i m r hm hr
    have h := (abs_le.mp (D.near_add i m r hm hr)).2
    dsimp [a]; linarith
  have hb_sup : ∀ i m r, 1 ≤ m → 1 ≤ r → b i m + b i r ≤ b i (m + r) := by
    intro i m r hm hr
    have h := (abs_le.mp (D.near_add i m r hm hr)).1
    dsimp [b]; linarith
  have ha_mul : ∀ (i : ι) (m k : ℕ), 1 ≤ m → 1 ≤ k → a i (k * m) ≤ (k : ℝ) * a i m := by
    intro i m k hm hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hstep := ha_sub i (k * m) m (Nat.mul_pos hk1 hm) hm
        have hkm : (k + 1) * m = k * m + m := by ring
        rw [hkm]
        have hih := ih hk1
        push_cast
        linarith
  have hb_mul : ∀ (i : ι) (m k : ℕ), 1 ≤ m → 1 ≤ k → (k : ℝ) * b i m ≤ b i (k * m) := by
    intro i m k hm hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hstep := hb_sup i (k * m) m (Nat.mul_pos hk1 hm) hm
        have hkm : (k + 1) * m = k * m + m := by ring
        rw [hkm]
        have hih := ih hk1
        push_cast
        linarith
  have hba : ∀ (i : ι) (m r : ℕ), 1 ≤ m → 1 ≤ r → b i m / (m : ℝ) ≤ a i r / (r : ℝ) := by
    intro i m r hm hr
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have h1 : (r : ℝ) * b i m ≤ b i (r * m) := hb_mul i m r hm hr
    have h2 : b i (r * m) ≤ a i (r * m) := by dsimp [a, b]; linarith
    have h3 : a i (r * m) ≤ (m : ℝ) * a i r := by
      rw [Nat.mul_comm]; exact ha_mul i r m hr hm
    have h4 : (r : ℝ) * b i m ≤ (m : ℝ) * a i r := le_trans h1 (le_trans h2 h3)
    rw [div_le_div_iff₀ hm_pos hr_pos]
    linarith
  let Δ : ι → ℝ := fun i => sInf {x : ℝ | ∃ r : ℕ, 1 ≤ r ∧ x = a i r / (r : ℝ)}
  refine ⟨Δ, 2 * (D.n : ℝ) / D.ρ, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Real.sInf_nonneg ?_
    rintro x ⟨r, hr, rfl⟩
    dsimp [a]
    positivity
  · intro i m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hne : {x : ℝ | ∃ r : ℕ, 1 ≤ r ∧ x = a i r / (r : ℝ)}.Nonempty :=
      ⟨a i 1 / ((1 : ℕ) : ℝ), 1, le_rfl, rfl⟩
    have hbdd : BddBelow {x : ℝ | ∃ r : ℕ, 1 ≤ r ∧ x = a i r / (r : ℝ)} :=
      ⟨0, by rintro x ⟨r, hr, rfl⟩; dsimp [a]; positivity⟩
    have hupper : Δ i ≤ a i m / (m : ℝ) := csInf_le hbdd ⟨m, hm, rfl⟩
    have hlower : b i m / (m : ℝ) ≤ Δ i := by
      refine le_csInf hne ?_
      rintro x ⟨r, hr, rfl⟩
      exact hba i m r hm hr
    have h1 : b i m ≤ (m : ℝ) * Δ i := by
      have := (div_le_iff₀ hm_pos).mp hlower
      linarith
    have h2 : (m : ℝ) * Δ i ≤ a i m := by
      have := (le_div_iff₀ hm_pos).mp hupper
      linarith
    rw [abs_le]
    dsimp [a, b] at h1 h2
    constructor <;> linarith
  · intro i m hm
    have h := D.near_add i m m hm hm
    have h2m : m + m = 2 * m := by ring
    rw [h2m] at h
    simpa [two_mul] using h
  · exact D.double_ge
  · intro i
    have hbdd : BddBelow {x : ℝ | ∃ r : ℕ, 1 ≤ r ∧ x = a i r / (r : ℝ)} :=
      ⟨0, by rintro x ⟨r, hr, rfl⟩; dsimp [a]; positivity⟩
    have hle : Δ i ≤ 2 * (D.n : ℝ) * D.S.ℓ i / D.ρ := by
      by_contra hgt
      push Not at hgt
      set gap := Δ i - 2 * (D.n : ℝ) * D.S.ℓ i / D.ρ
      have hgap_pos : 0 < gap := sub_pos.mpr hgt
      obtain ⟨m, hm⟩ := exists_nat_gt (2 * (D.n : ℝ) / gap)
      have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        have hnn : 0 ≤ 2 * (D.n : ℝ) / gap := by positivity
        linarith
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hΔm : Δ i ≤ a i m / (m : ℝ) := csInf_le hbdd ⟨m, hm1, rfl⟩
      have hlin := D.linear_bound i m hm1
      have ham : a i m / (m : ℝ) ≤ 2 * (D.n : ℝ) / (m : ℝ) + 2 * (D.n : ℝ) * D.S.ℓ i / D.ρ := by
        dsimp [a]
        rw [div_le_iff₀ hm_pos]
        have : (2 * (D.n : ℝ) / (m : ℝ) + 2 * (D.n : ℝ) * D.S.ℓ i / D.ρ) * (m : ℝ) =
            2 * (D.n : ℝ) + 2 * (D.n : ℝ) * (m : ℝ) * D.S.ℓ i / D.ρ := by
          field_simp [hm_pos.ne', D.hρ.ne']
        rw [this]
        have hlin' : (D.I i m : ℝ) ≤ (D.n : ℝ) + 2 * (D.n : ℝ) * (m : ℝ) * D.S.ℓ i / D.ρ := by
          calc (D.I i m : ℝ) ≤ (D.n : ℝ) * (1 + 2 * (m : ℝ) * D.S.ℓ i / D.ρ) := hlin
            _ = (D.n : ℝ) + 2 * (D.n : ℝ) * (m : ℝ) * D.S.ℓ i / D.ρ := by ring
        linarith
      have hsmall : 2 * (D.n : ℝ) / (m : ℝ) < gap := (div_lt_iff₀ hm_pos).mpr (by
        have := (div_lt_iff₀ hgap_pos).mp hm; linarith)
      linarith
    rw [div_le_iff₀ (D.S.pos i)]
    calc Δ i ≤ 2 * (D.n : ℝ) * D.S.ℓ i / D.ρ := hle
      _ = 2 * (D.n : ℝ) / D.ρ * D.S.ℓ i := by ring

/-- Proof of Lemma 2.2 measure bound. -/
theorem lemma_2_2_strip_measure_proof {ι : Type*} (S : PrimeSpectrum ι)
    (hconv : ReciprocalSumConverges S) (H : Finset ι) (D X : ℝ)
    (hD : 0 < D) (hX : 0 ≤ X) :
    MeasureTheory.volume (StripBadCutSet S H D X) ≤
      ENNReal.ofReal (2 * D * (2 * X + D) * tailRecipSum S H) := by
  classical
  have h2XD : 0 ≤ 2 * X + D := by linarith
  obtain ⟨hfin, hcard⟩ := eq_2_3_tail_bound_proof S hconv H (2 * X + D) h2XD
  set F : Finset (ι × ℕ) := hfin.toFinset
  have hsub : StripBadCutSet S H D X ⊆
      ⋃ q ∈ F, Set.Icc ((q.2 : ℝ) * S.ℓ q.1 - D) ((q.2 : ℝ) * S.ℓ q.1 + D) := by
    intro a ha
    rcases ha with ⟨⟨_, ha2X⟩, i, m, hiH, hm1, hdist⟩
    rw [Set.mem_iUnion₂]
    have hq_mem : (i, m) ∈ F := by
      rw [Set.Finite.mem_toFinset]
      refine ⟨hiH, hm1, ?_⟩
      have h1 := (abs_le.mp hdist).1
      linarith
    refine ⟨(i, m), hq_mem, ?_⟩
    rw [Set.mem_Icc]
    have h1 := abs_le.mp hdist
    constructor <;> linarith
  have hvol_i : ∀ q : ι × ℕ,
      MeasureTheory.volume (Set.Icc ((q.2 : ℝ) * S.ℓ q.1 - D) ((q.2 : ℝ) * S.ℓ q.1 + D)) =
        ENNReal.ofReal (2 * D) := by
    intro q
    rw [Real.volume_Icc]
    congr 1
    ring
  calc MeasureTheory.volume (StripBadCutSet S H D X)
      ≤ MeasureTheory.volume (⋃ q ∈ F, Set.Icc ((q.2 : ℝ) * S.ℓ q.1 - D) ((q.2 : ℝ) * S.ℓ q.1 + D)) :=
        MeasureTheory.measure_mono hsub
    _ ≤ ∑ q ∈ F, MeasureTheory.volume
          (Set.Icc ((q.2 : ℝ) * S.ℓ q.1 - D) ((q.2 : ℝ) * S.ℓ q.1 + D)) :=
        MeasureTheory.measure_biUnion_finset_le F _
    _ = ∑ _q ∈ F, ENNReal.ofReal (2 * D) := Finset.sum_congr rfl (fun q _ => hvol_i q)
    _ = (F.card : ENNReal) * ENNReal.ofReal (2 * D) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ENNReal.ofReal ((F.card : ℝ) * (2 * D)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (2 * D * (2 * X + D) * tailRecipSum S H) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hFcard : F.card = Set.ncard (TailLabelSetUpTo S H (2 * X + D)) := by
          rw [Set.ncard_eq_toFinset_card _ hfin]
        rw [hFcard]
        nlinarith

/-- Helper: tail reciprocal sum can be made arbitrarily small by choosing a finite head `H`. -/
lemma exists_finset_tailRecipSum_lt {ι : Type*} (S : PrimeSpectrum ι)
    (hconv : ReciprocalSumConverges S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ H : Finset ι, tailRecipSum S H < δ := by
  classical
  have hhas : Filter.Tendsto (fun s : Finset ι => ∑ b ∈ s, (S.ℓ b)⁻¹) Filter.atTop
      (nhds (totalRecipSum S)) := hconv.hasSum
  rw [Metric.tendsto_atTop] at hhas
  obtain ⟨H, hH⟩ := hhas δ hδ
  refine ⟨H, ?_⟩
  have h1 := hH H le_rfl
  rw [Real.dist_eq] at h1
  have hsum_eq : totalRecipSum S = (∑ i ∈ H, (S.ℓ i)⁻¹) + tailRecipSum S H := by
    have hsplit : (fun i : ι => (S.ℓ i)⁻¹) =
        (fun i : ι => (if i ∈ H then (S.ℓ i)⁻¹ else 0) + (if i ∈ H then 0 else (S.ℓ i)⁻¹)) := by
      ext i; split_ifs <;> ring
    have hs1 : Summable (fun i : ι => if i ∈ H then (S.ℓ i)⁻¹ else 0) :=
      summable_of_ne_finset_zero (s := H) (fun i hi => by simp [hi])
    have hs2 : Summable (fun i : ι => if i ∈ H then 0 else (S.ℓ i)⁻¹) :=
      Summable.of_nonneg_of_le
        (fun i => by split_ifs <;> [exact le_rfl; exact inv_nonneg.mpr (S.pos i).le])
        (fun i => by split_ifs <;> [exact inv_nonneg.mpr (S.pos i).le; exact le_rfl]) hconv
    calc totalRecipSum S
        = ∑' i : ι, ((if i ∈ H then (S.ℓ i)⁻¹ else 0) + (if i ∈ H then 0 else (S.ℓ i)⁻¹)) := by
            unfold totalRecipSum; rw [← hsplit]
      _ = (∑' i : ι, if i ∈ H then (S.ℓ i)⁻¹ else 0) + tailRecipSum S H := by
            unfold tailRecipSum; exact hs1.tsum_add hs2
      _ = (∑ i ∈ H, (S.ℓ i)⁻¹) + tailRecipSum S H := by
            congr 1; rw [tsum_eq_sum (s := H) (fun i hi => by simp [hi])]
            exact Finset.sum_congr rfl (fun i hi => by simp [hi])
  have htail_nn : 0 ≤ tailRecipSum S H :=
    tsum_nonneg (fun i => by split_ifs <;> [exact le_rfl; exact inv_nonneg.mpr (S.pos i).le])
  have hdiff : |(∑ i ∈ H, (S.ℓ i)⁻¹) - totalRecipSum S| = tailRecipSum S H := by
    rw [hsum_eq]
    have : (∑ i ∈ H, (S.ℓ i)⁻¹) - ((∑ i ∈ H, (S.ℓ i)⁻¹) + tailRecipSum S H) = -tailRecipSum S H := by ring
    rw [this, abs_neg, abs_of_nonneg htail_nn]
  rw [← hdiff]
  exact h1

/-- Proof of Lemma 2.2 tightness. -/
theorem lemma_2_2_strip_tight_proof {ι : Type*} (S : PrimeSpectrum ι)
    (hconv : ReciprocalSumConverges S) (localRank : ι → ℕ → ℕ)
    (hbound : ∀ i : ι, ∃ R : ℕ, ∀ m : ℕ, 1 ≤ m → localRank i m ≤ R)
    (D : ℝ) (hD : 0 < D) :
    IsTight (stripRankSum S localRank D) := by
  classical
  intro ε hε
  obtain ⟨H, hH⟩ := exists_finset_tailRecipSum_lt S hconv (show 0 < ε / (6 * D) by positivity)
  choose R hR using hbound
  set K : ℕ := ∑ i ∈ H, (Nat.floor (2 * D / S.ℓ i) + 1) * R i
  refine ⟨K, D, fun X hX => ?_⟩
  have hsub : {a : ℝ | a ∈ Set.Icc X (2 * X) ∧ K < stripRankSum S localRank D a} ⊆
      StripBadCutSet S H D X := by
    intro a ⟨haI, haK⟩
    by_contra hnotbad
    -- Every label within distance `D` of `a` must have `i ∈ H`.
    have honlyH : ∀ q : ι × ℕ, 1 ≤ q.2 → |a - (q.2 : ℝ) * S.ℓ q.1| ≤ D → q.1 ∈ H := by
      intro ⟨i, m⟩ hm1 hdist
      by_contra hiH
      exact hnotbad ⟨haI, i, m, hiH, hm1, hdist⟩
    -- Build finite support of labels within `D` of `a` (subset of `H × [1, ⌊(a+D)/ℓ i⌋]`).
    set supp : Finset (ι × ℕ) :=
      H.biUnion (fun i =>
        ((Finset.Icc (1 : ℕ) (Nat.floor ((a + D) / S.ℓ i))).filter
          (fun (m : ℕ) => |a - (m : ℝ) * S.ℓ i| ≤ D)).map
          ⟨fun (m : ℕ) => (i, m), fun _ _ h => (Prod.mk.inj h).2⟩)
    have htsum_eq : stripRankSum S localRank D a =
        ∑ q ∈ supp, if 1 ≤ q.2 ∧ |a - (q.2 : ℝ) * S.ℓ q.1| ≤ D then localRank q.1 q.2 else 0 := by
      unfold stripRankSum
      refine tsum_eq_sum ?_
      intro ⟨i, m⟩ hq
      split_ifs with hcond
      · exfalso
        apply hq
        have hiH := honlyH (i, m) hcond.1 hcond.2
        have hmle : m ≤ Nat.floor ((a + D) / S.ℓ i) := by
          have ha_nn : 0 ≤ a + D := by linarith [haI.1]
          rw [Nat.le_floor_iff (div_nonneg ha_nn (S.pos i).le)]
          rw [le_div_iff₀ (S.pos i)]
          linarith [(abs_le.mp hcond.2).1]
        rw [Finset.mem_biUnion]
        refine ⟨i, hiH, ?_⟩
        rw [Finset.mem_map]
        exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hcond.1, hmle⟩, hcond.2⟩, rfl⟩
      · rfl
    have hbiU_le : ∀ (s : Finset ι) (f : ι → Finset (ι × ℕ)) (g : ι × ℕ → ℕ),
        ∑ q ∈ s.biUnion f, g q ≤ ∑ i ∈ s, ∑ q ∈ f i, g q := by
      intro s f g
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert hi]
        have h1 := Finset.sum_union_inter (s₁ := f i) (s₂ := s.biUnion f) (f := g)
        omega
    have hsum_le_K : stripRankSum S localRank D a ≤ K := by
      rw [htsum_eq]
      calc ∑ q ∈ supp, (if 1 ≤ q.2 ∧ |a - (q.2 : ℝ) * S.ℓ q.1| ≤ D then localRank q.1 q.2 else 0)
          ≤ ∑ i ∈ H, ∑ q ∈ ((Finset.Icc (1 : ℕ) (Nat.floor ((a + D) / S.ℓ i))).filter
              (fun (m : ℕ) => |a - (m : ℝ) * S.ℓ i| ≤ D)).map
              ⟨fun (m : ℕ) => (i, m), fun _ _ h => (Prod.mk.inj h).2⟩,
              (if 1 ≤ q.2 ∧ |a - (q.2 : ℝ) * S.ℓ q.1| ≤ D then localRank q.1 q.2 else 0) :=
            hbiU_le H _ _
        _ ≤ ∑ i ∈ H, (Nat.floor (2 * D / S.ℓ i) + 1) * R i := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            rw [Finset.sum_map]
            set Ms : Finset ℕ := (Finset.Icc (1 : ℕ) (Nat.floor ((a + D) / S.ℓ i))).filter
              (fun (m : ℕ) => |a - (m : ℝ) * S.ℓ i| ≤ D)
            have hMs_card : Ms.card ≤ Nat.floor (2 * D / S.ℓ i) + 1 := by
              by_cases hne : Ms.Nonempty
              · set m0 : ℕ := Ms.min' hne
                have hm0_mem : m0 ∈ Ms := Finset.min'_mem Ms hne
                have hm0_dist : |a - (m0 : ℝ) * S.ℓ i| ≤ D := (Finset.mem_filter.mp hm0_mem).2
                have hMs_sub : Ms ⊆ Finset.Icc m0 (m0 + Nat.floor (2 * D / S.ℓ i)) := by
                  intro m hm
                  rw [Finset.mem_Icc]
                  refine ⟨Finset.min'_le Ms m hm, ?_⟩
                  have hm_dist : |a - (m : ℝ) * S.ℓ i| ≤ D := (Finset.mem_filter.mp hm).2
                  have hdiff : ((m - m0 : ℕ) : ℝ) * S.ℓ i ≤ 2 * D := by
                    have hge : m0 ≤ m := Finset.min'_le Ms m hm
                    rw [Nat.cast_sub hge]
                    have h1 := abs_le.mp hm_dist
                    have h2 := abs_le.mp hm0_dist
                    linarith
                  have hsub_le : m - m0 ≤ Nat.floor (2 * D / S.ℓ i) := by
                    rw [Nat.le_floor_iff (div_nonneg (by linarith) (S.pos i).le)]
                    exact (le_div_iff₀ (S.pos i)).mpr hdiff
                  omega
                calc Ms.card ≤ (Finset.Icc m0 (m0 + Nat.floor (2 * D / S.ℓ i))).card :=
                      Finset.card_le_card hMs_sub
                  _ = Nat.floor (2 * D / S.ℓ i) + 1 := by rw [Nat.card_Icc]; omega
              · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
                exact Nat.zero_le _
            calc ∑ m ∈ Ms, (if 1 ≤ m ∧ |a - (m : ℝ) * S.ℓ i| ≤ D then localRank i m else 0)
                ≤ ∑ _m ∈ Ms, R i := by
                  refine Finset.sum_le_sum (fun m hm => ?_)
                  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
                  split_ifs
                  · exact hR i m hm1
                  · exact Nat.zero_le _
              _ = Ms.card * R i := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ (Nat.floor (2 * D / S.ℓ i) + 1) * R i := Nat.mul_le_mul_right _ hMs_card
    omega
  calc MeasureTheory.volume {a : ℝ | a ∈ Set.Icc X (2 * X) ∧ K < stripRankSum S localRank D a}
      ≤ MeasureTheory.volume (StripBadCutSet S H D X) := MeasureTheory.measure_mono hsub
    _ ≤ ENNReal.ofReal (2 * D * (2 * X + D) * tailRecipSum S H) :=
        lemma_2_2_strip_measure_proof S hconv H D X hD (le_trans hD.le hX)
    _ ≤ ENNReal.ofReal (ε * X) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have htail_nn : 0 ≤ tailRecipSum S H :=
          tsum_nonneg (fun i => by split_ifs <;> [exact le_rfl; exact inv_nonneg.mpr (S.pos i).le])
        have hX_pos : 0 < X := lt_of_lt_of_le hD hX
        have h1 : 2 * D * (2 * X + D) * tailRecipSum S H ≤ 2 * D * (3 * X) * tailRecipSum S H := by
          have : 2 * D * (2 * X + D) ≤ 2 * D * (3 * X) := by nlinarith
          exact mul_le_mul_of_nonneg_right this htail_nn
        have h2 : 2 * D * (3 * X) * tailRecipSum S H ≤ 2 * D * (3 * X) * (ε / (6 * D)) :=
          mul_le_mul_of_nonneg_left hH.le (by positivity)
        have h3 : 2 * D * (3 * X) * (ε / (6 * D)) = ε * X := by
          field_simp [hD.ne']
          ring
        linarith

/-- Proof of Lemma 3.2 energy allocation. -/
theorem lemma_3_2_gromov_reparam_proof (N : ℕ) (hN : 1 ≤ N) (v : Fin N → ℝ)
    (hv : ∀ i : Fin N, 0 ≤ v i) :
    let tot := 1 + ∑ k : Fin N, v k
    let dt : Fin N → ℝ := fun i => (v i + (1 : ℝ) / (N : ℝ)) / tot
    (∀ i : Fin N, 0 < dt i) ∧
    (∑ i : Fin N, dt i = 1) ∧
    (∀ i : Fin N, v i / dt i ≤ tot) := by
  intro tot dt
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsum_nn : 0 ≤ ∑ k : Fin N, v k := Finset.sum_nonneg (fun k _ => hv k)
  have htot_pos : 0 < tot := by dsimp [tot]; linarith
  refine ⟨?_, ?_, ?_⟩
  · intro i
    dsimp [dt]
    have h1 : 0 < v i + 1 / (N : ℝ) := by have := hv i; positivity
    exact div_pos h1 htot_pos
  · dsimp [dt]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hmul : (N : ℝ) * (1 / (N : ℝ)) = 1 := by field_simp [hN_pos.ne']
    rw [hmul, add_comm]
    exact div_self htot_pos.ne'
  · intro i
    dsimp [dt]
    have hnum_pos : 0 < v i + 1 / (N : ℝ) := by have := hv i; positivity
    rw [div_div_eq_mul_div, div_le_iff₀ hnum_pos]
    have h1 : v i * tot ≤ tot * (v i + 1 / (N : ℝ)) := by nlinarith [div_pos zero_lt_one hN_pos]
    linarith

/-- Proof of Lemma 4.1 reparametrization convexity. -/
theorem lemma_4_1_reparam_convexity_proof (η v ℓ : ℝ) (hη : 0 < η)
    (hv : 0 ≤ v) (hℓ : 0 ≤ ℓ) :
    0 ≤ (v - ℓ) * (v ^ 2 / (η + v) - ℓ ^ 2 / (η + ℓ)) := by
  have h1 : 0 < η + v := by linarith
  have h2 : 0 < η + ℓ := by linarith
  have hid : (v - ℓ) * (v ^ 2 / (η + v) - ℓ ^ 2 / (η + ℓ)) =
      (v - ℓ) ^ 2 * (η * (v + ℓ) + v * ℓ) / ((η + v) * (η + ℓ)) := by
    field_simp [h1.ne', h2.ne']
    ring
  rw [hid]
  positivity

/-- Proof of Lemma 4.1 resonance subadditivity. -/
theorem lemma_4_1_resonance_subadd_proof (c : ℕ → ℝ) (κ : ℝ) (hκ : 0 ≤ κ)
    (hc_nonneg : ∀ r : ℕ, 1 ≤ r → 0 ≤ c r)
    (hsub : ∀ r s : ℕ, 1 ≤ r → 1 ≤ s → c (r + s) ≤ c r + c s)
    (hcut : ∀ r s : ℕ, 2 ≤ r → 1 ≤ s → c r + c s ≤ c (r + s) + c 1 + κ) :
    let μ := sInf {x : ℝ | ∃ r : ℕ, 1 ≤ r ∧ x = c r / (r : ℝ)}
    ∀ r : ℕ, 1 ≤ r → (r : ℝ) * μ ≤ c r ∧ c r ≤ (r : ℝ) * μ + c 1 + κ := by
  intro μ r hr
  have hbdd : BddBelow {x : ℝ | ∃ m : ℕ, 1 ≤ m ∧ x = c m / (m : ℝ)} :=
    ⟨0, by rintro x ⟨m, hm, rfl⟩; exact div_nonneg (hc_nonneg m hm) (by positivity)⟩
  have hne : {x : ℝ | ∃ m : ℕ, 1 ≤ m ∧ x = c m / (m : ℝ)}.Nonempty :=
    ⟨c 1 / ((1 : ℕ) : ℝ), 1, le_rfl, rfl⟩
  have hμ_nn : 0 ≤ μ := Real.sInf_nonneg (by
    rintro x ⟨m, hm, rfl⟩; exact div_nonneg (hc_nonneg m hm) (by positivity))
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  constructor
  · have hle : μ ≤ c r / (r : ℝ) := csInf_le hbdd ⟨r, hr, rfl⟩
    have := (le_div_iff₀ hr_pos).mp hle
    linarith
  · by_cases hr1 : r = 1
    · subst hr1; simp only [Nat.cast_one, one_mul]; linarith
    · have hr2 : 2 ≤ r := by omega
      have hmul_sub : ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → c (k * m) ≤ (k : ℝ) * c m := by
        intro k m hk hm
        induction k with
        | zero => omega
        | succ k ih =>
          by_cases hk0 : k = 0
          · subst hk0; simp
          · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
            have h1 := hsub (k * m) m (Nat.mul_pos hk1 hm) hm
            have h2 : (k + 1) * m = k * m + m := by ring
            rw [h2]; push_cast; linarith [ih hk1]
      let b : ℕ → ℝ := fun n => c n - (c 1 + κ)
      have hb_sup : ∀ m s : ℕ, 2 ≤ m → 1 ≤ s → b m + b s ≤ b (m + s) := by
        intro m s hm hs
        have h := hcut m s hm hs
        dsimp [b]; linarith
      have hmul_sup : ∀ k : ℕ, 1 ≤ k → (k : ℝ) * b r ≤ b (k * r) := by
        intro k hk
        induction k with
        | zero => omega
        | succ k ih =>
          by_cases hk0 : k = 0
          · subst hk0; simp
          · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
            have hkr2 : 2 ≤ k * r := by nlinarith
            have h1 := hb_sup (k * r) r hkr2 hr
            have h2 : (k + 1) * r = k * r + r := by ring
            rw [h2]; push_cast; linarith [ih hk1]
      have hlb : b r / (r : ℝ) ≤ μ := by
        refine le_csInf hne ?_
        rintro x ⟨m, hm, rfl⟩
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have h1 : (m : ℝ) * b r ≤ b (m * r) := hmul_sup m hm
        have h2 : b (m * r) ≤ c (m * r) := by
          dsimp [b]; linarith [hc_nonneg 1 le_rfl]
        have h3 : c (m * r) ≤ (r : ℝ) * c m := by
          rw [Nat.mul_comm]; exact hmul_sub r m hr hm
        rw [div_le_div_iff₀ hr_pos hm_pos]
        linarith
      have hle := (div_le_iff₀ hr_pos).mp hlb
      dsimp [b] at hle
      linarith

/-- Proof of Section 6 finite covering descent (`section_6_covering_descent`). -/
theorem section_6_covering_descent_proof {ιDown ιUp : Type*}
    (cov : FiniteCoveringData ιDown ιUp) :
    ReciprocalSumConverges cov.down → ReciprocalSumConverges cov.up := by
  classical
  intro hconv
  refine summable_of_sum_le (fun j => inv_nonneg.mpr (cov.up.pos j).le)
    (c := (cov.deg : ℝ) * totalRecipSum cov.down) ?_
  intro s
  set img : Finset ιDown := s.image cov.proj
  have hpart : ∑ j ∈ s, (cov.up.ℓ j)⁻¹ =
      ∑ i ∈ img, ∑ j ∈ s.filter (fun j => cov.proj j = i), (cov.up.ℓ j)⁻¹ := by
    rw [Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_image_of_mem cov.proj hj)]
  rw [hpart]
  have hfib : ∀ i ∈ img, ∑ j ∈ s.filter (fun j => cov.proj j = i), (cov.up.ℓ j)⁻¹ ≤
      (cov.deg : ℝ) * (cov.down.ℓ i)⁻¹ := by
    intro i _
    set fib := s.filter (fun j => cov.proj j = i)
    have hcard : fib.card ≤ cov.deg := by
      have hsub : (fib : Set ιUp) ⊆ {j : ιUp | cov.proj j = i} := by
        intro j hj
        exact (Finset.mem_filter.mp hj).2
      have hle : fib.card ≤ Set.ncard {j : ιUp | cov.proj j = i} := by
        simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub (cov.fiber_finite i)
      exact le_trans hle (cov.fiber_card_le i)
    calc ∑ j ∈ fib, (cov.up.ℓ j)⁻¹
        ≤ ∑ _j ∈ fib, (cov.down.ℓ i)⁻¹ := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          have hpi : cov.proj j = i := (Finset.mem_filter.mp hj).2
          rw [← hpi]
          exact inv_anti₀ (cov.down.pos (cov.proj j)) (cov.len_ge j)
      _ = (fib.card : ℝ) * (cov.down.ℓ i)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (cov.deg : ℝ) * (cov.down.ℓ i)⁻¹ := by
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
            (inv_nonneg.mpr (cov.down.pos i).le)
  calc ∑ i ∈ img, ∑ j ∈ s.filter (fun j => cov.proj j = i), (cov.up.ℓ j)⁻¹
      ≤ ∑ i ∈ img, (cov.deg : ℝ) * (cov.down.ℓ i)⁻¹ := Finset.sum_le_sum hfib
    _ = (cov.deg : ℝ) * ∑ i ∈ img, (cov.down.ℓ i)⁻¹ := by rw [← Finset.mul_sum]
    _ ≤ (cov.deg : ℝ) * totalRecipSum cov.down := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        unfold totalRecipSum
        exact hconv.sum_le_tsum img (fun i _ => inv_nonneg.mpr (cov.down.pos i).le)

/-- Proof of Section 6 `S²` divergence via Albach (`AlbachGrowth`). -/
theorem section_6_s2_divergence_proof {ι : Type*} (S : PrimeSpectrum ι)
    (h : AlbachGrowth S) :
    ¬ ReciprocalSumConverges S := by
  intro hconv
  rcases h with ⟨L₀, hinf⟩ | hgrow_all
  · exact hinf (countingSet_finite_of_conv S hconv L₀)
  · obtain ⟨L₀, hL₀1, hgrow0⟩ := hgrow_all ((1 : ℝ) / 2) (by norm_num)
    have hgrow : ∀ L : ℝ, L₀ ≤ L → L ^ ((3 : ℝ) / 2) ≤ (Set.ncard (countingSet S L) : ℝ) := by
      intro L hL
      have := hgrow0 L hL
      rwa [show (2 : ℝ) - (1 : ℝ) / 2 = (3 : ℝ) / 2 by norm_num] at this
    have hP_le : ∀ L : ℝ, 0 < L → (Set.ncard (countingSet S L) : ℝ) ≤ L * totalRecipSum S := by
      intro L hL
      have hfin := countingSet_finite_of_conv S hconv L
      set F := hfin.toFinset
      have h1 : (F.card : ℝ) * L⁻¹ ≤ ∑ i ∈ F, (S.ℓ i)⁻¹ := by
        calc (F.card : ℝ) * L⁻¹ = ∑ _i ∈ F, L⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ F, (S.ℓ i)⁻¹ := by
              refine Finset.sum_le_sum (fun i hi => ?_)
              have hiL : S.ℓ i ≤ L := hfin.mem_toFinset.mp hi
              exact inv_anti₀ (S.pos i) hiL
      have h2 : ∑ i ∈ F, (S.ℓ i)⁻¹ ≤ totalRecipSum S :=
        hconv.sum_le_tsum F (fun i _ => inv_nonneg.mpr (S.pos i).le)
      have hF : F.card = Set.ncard (countingSet S L) := Set.ncard_eq_toFinset_card _ hfin |>.symm
      rw [← hF]
      have h3 : (F.card : ℝ) / L ≤ totalRecipSum S := by
        rw [div_eq_mul_inv]; exact le_trans h1 h2
      linarith [(div_le_iff₀ hL).mp h3]
    -- Pick `L = max L₀ ((totalRecipSum S + 1)^2 + 1)`.
    set M := max (totalRecipSum S) 0 + 1
    set L := max L₀ (M ^ 2 + 1)
    have hL_ge : L₀ ≤ L := le_max_left _ _
    have hL_pos : 0 < L := lt_of_lt_of_le (by linarith) hL_ge
    have hL_gt_M2 : M ^ 2 < L := by
      have : M ^ 2 + 1 ≤ L := le_max_right _ _
      linarith
    have h1 := hgrow L hL_ge
    have h2 := hP_le L hL_pos
    have h3 : L ^ ((3 : ℝ) / 2) ≤ L * totalRecipSum S := le_trans h1 h2
    have hpow : L ^ ((3 : ℝ) / 2) = L * Real.sqrt L := by
      rw [Real.sqrt_eq_rpow]
      have h32 : (3 : ℝ) / 2 = 1 + 1 / 2 := by norm_num
      rw [h32, Real.rpow_add hL_pos, Real.rpow_one]
    rw [hpow] at h3
    have hsqrt : Real.sqrt L ≤ totalRecipSum S := by nlinarith
    have hM_lt_sqrt : M < Real.sqrt L := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ M)]
      exact Real.sqrt_lt_sqrt (by positivity) hL_gt_M2
    linarith [le_max_left (totalRecipSum S) 0]

/-- Proof of Section 6 3-manifold infinite `π₁` divergence via Rademacher–Taimanov
(`section_6_3mfd_inf_pi1_divergence`). -/
theorem section_6_3mfd_inf_pi1_divergence_proof {ι : Type*} (S : PrimeSpectrum ι)
    (h : RademacherTaimanovGrowth S) :
    ¬ ReciprocalSumConverges S := by
  intro hconv
  rcases h with ⟨L₀, hinf⟩ | ⟨c, L₀, hc, hL₀2, hgrow⟩
  · exact hinf (countingSet_finite_of_conv S hconv L₀)
  · -- Dyadic Abel summation on `[2^k L₀, 2^(k+1) L₀]` converts `c L / log L ≤ P(L)`
    -- into divergence of the harmonic series, contradicting `ReciprocalSumConverges S`.
    classical
    have hlogL0_pos : 0 < Real.log L₀ := Real.log_pos (by linarith)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let L : ℕ → ℝ := fun k => (2 : ℝ) ^ k * L₀
    have hL_pos : ∀ k, 0 < L k := fun k => by dsimp [L]; positivity
    have hL_ge : ∀ k, L₀ ≤ L k := fun k => by
      dsimp [L]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    let P : ℕ → ℝ := fun k => (Set.ncard (countingSet S (L k)) : ℝ)
    -- Step 1: For every `K ≥ 1`, `∑_{k=0}^{K-1} (P (k+1) - P k) / L (k+1) ≤ totalRecipSum S`.
    have habel_le : ∀ K : ℕ, ∑ k ∈ Finset.range K, (P (k + 1) - P k) / L (k + 1) ≤ totalRecipSum S := by
      intro K
      have hfinK := countingSet_finite_of_conv S hconv (L K)
      set FK := hfinK.toFinset
      set sh : ℕ → Finset ι := fun k =>
        FK.filter (fun i => L k < S.ℓ i ∧ S.ℓ i ≤ L (k + 1))
      have hdisj : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) sh := by
        intro k1 _ k2 _ hne
        change Disjoint (sh k1) (sh k2)
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        have h1 := (Finset.mem_filter.mp hi1).2
        have h2 := (Finset.mem_filter.mp hi2).2
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have hk : k1 + 1 ≤ k2 := hlt
          have hLle : L (k1 + 1) ≤ L k2 := by
            dsimp [L]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by linarith)
          linarith
        · have hk : k2 + 1 ≤ k1 := hgt
          have hLle : L (k2 + 1) ≤ L k1 := by
            dsimp [L]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by linarith)
          linarith
      have hsh_card : ∀ k ∈ Finset.range K, ((sh k).card : ℝ) = P (k + 1) - P k := by
        intro k hk
        have hklt : k < K := Finset.mem_range.mp hk
        have hfin1 := countingSet_finite_of_conv S hconv (L k)
        have hfin2 := countingSet_finite_of_conv S hconv (L (k + 1))
        have hLk1_le : L (k + 1) ≤ L K := by
          dsimp [L]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hklt) (by linarith)
        have heq_sdiff : sh k = hfin2.toFinset \ hfin1.toFinset := by
          ext i
          simp only [sh, Finset.mem_filter, Finset.mem_sdiff, Set.Finite.mem_toFinset, countingSet,
            FK]
          constructor
          · rintro ⟨_, hgt, hle⟩
            exact ⟨hle, not_le.mpr hgt⟩
          · rintro ⟨hle, hnot⟩
            exact ⟨le_trans hle hLk1_le, lt_of_not_ge hnot, hle⟩
        have hsub12 : hfin1.toFinset ⊆ hfin2.toFinset := by
          intro i hi
          rw [Set.Finite.mem_toFinset] at hi ⊢
          have hLstep : L k ≤ L (k + 1) := by
            dsimp [L]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) (by linarith)
          exact le_trans hi hLstep
        rw [heq_sdiff, Finset.card_sdiff_of_subset hsub12]
        have hcard_le : hfin1.toFinset.card ≤ hfin2.toFinset.card := Finset.card_le_card hsub12
        rw [Nat.cast_sub hcard_le]
        dsimp [P]
        rw [Set.ncard_eq_toFinset_card _ hfin2, Set.ncard_eq_toFinset_card _ hfin1]
      have hsum_sh : ∑ k ∈ Finset.range K, (P (k + 1) - P k) / L (k + 1) ≤
          ∑ i ∈ FK, (S.ℓ i)⁻¹ := by
        calc ∑ k ∈ Finset.range K, (P (k + 1) - P k) / L (k + 1)
            = ∑ k ∈ Finset.range K, ((sh k).card : ℝ) * (L (k + 1))⁻¹ := by
                refine Finset.sum_congr rfl (fun k hk => ?_)
                rw [hsh_card k hk, div_eq_mul_inv]
          _ ≤ ∑ k ∈ Finset.range K, ∑ i ∈ sh k, (S.ℓ i)⁻¹ := by
                refine Finset.sum_le_sum (fun k _ => ?_)
                rw [← nsmul_eq_mul, ← Finset.sum_const]
                refine Finset.sum_le_sum (fun i hi => ?_)
                exact inv_anti₀ (S.pos i) (Finset.mem_filter.mp hi).2.2
          _ = ∑ i ∈ (Finset.range K).biUnion sh, (S.ℓ i)⁻¹ :=
                (Finset.sum_biUnion hdisj).symm
          _ ≤ ∑ i ∈ FK, (S.ℓ i)⁻¹ := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_
                  (fun i _ _ => inv_nonneg.mpr (S.pos i).le)
                intro i hi
                rcases Finset.mem_biUnion.mp hi with ⟨k, _, hki⟩
                exact (Finset.mem_filter.mp hki).1
      exact le_trans hsum_sh (hconv.sum_le_tsum FK (fun i _ => inv_nonneg.mpr (S.pos i).le))
    -- Step 2: Dyadic Abel summation identity using `L (k + 1) = 2 * L k`.
    have habel_id : ∀ K : ℕ,
        ∑ k ∈ Finset.range K, (P (k + 1) - P k) / L (k + 1) =
          (P K / L K - P 0 / L 0) + (1 / 2) * ∑ k ∈ Finset.range K, P k / L k := by
      intro K
      have hterm : ∀ k : ℕ, (P (k + 1) - P k) / L (k + 1) =
          (P (k + 1) / L (k + 1) - P k / L k) + (1 / 2) * (P k / L k) := by
        intro k
        have h2 : L (k + 1) = 2 * L k := by dsimp [L]; rw [pow_succ']; ring
        rw [h2]
        have hne : L k ≠ 0 := (hL_pos k).ne'
        field_simp [hne]
        ring
      calc ∑ k ∈ Finset.range K, (P (k + 1) - P k) / L (k + 1)
          = ∑ k ∈ Finset.range K, ((P (k + 1) / L (k + 1) - P k / L k) + (1 / 2) * (P k / L k)) :=
            Finset.sum_congr rfl (fun k _ => hterm k)
        _ = (∑ k ∈ Finset.range K, (P (k + 1) / L (k + 1) - P k / L k)) +
            ∑ k ∈ Finset.range K, (1 / 2) * (P k / L k) := Finset.sum_add_distrib
        _ = (P K / L K - P 0 / L 0) + (1 / 2) * ∑ k ∈ Finset.range K, P k / L k := by
            rw [Finset.sum_range_sub (fun k => P k / L k), Finset.mul_sum]
    -- Step 3: Harmonic lower bound on `∑_{k < K} P k / L k` contradicts `totalRecipSum S`!
    set C0 : ℝ := Real.log 2 + Real.log L₀
    have hC0_pos : 0 < C0 := by positivity
    have hterm_lb : ∀ k : ℕ, (c / C0) * ((k + 1 : ℝ))⁻¹ ≤ P k / L k := by
      intro k
      have h1 := hgrow (L k) (hL_ge k)
      have hlog_le : Real.log (L k) ≤ (k + 1 : ℝ) * C0 := by
        dsimp [L, C0]
        rw [Real.log_mul (by positivity) (by linarith), Real.log_pow]
        nlinarith
      have hlog_pos : 0 < Real.log (L k) := Real.log_pos (by have := hL_ge k; linarith)
      have hdiv : c * L k / Real.log (L k) / L k ≤ P k / L k :=
        div_le_div_of_nonneg_right h1 (hL_pos k).le
      have hsimp : c * L k / Real.log (L k) / L k = c / Real.log (L k) := by
        field_simp [(hL_pos k).ne', hlog_pos.ne']
      rw [hsimp] at hdiv
      have h2 : c / ((k + 1 : ℝ) * C0) ≤ c / Real.log (L k) :=
        div_le_div_of_nonneg_left hc.le hlog_pos hlog_le
      have h3 : (c / C0) * ((k + 1 : ℝ))⁻¹ = c / ((k + 1 : ℝ) * C0) := by
        field_simp [hC0_pos.ne', (by positivity : (0 : ℝ) < (k + 1 : ℝ)).ne']
      linarith
    have hharm_not_sum : ¬ Summable (fun k : ℕ => ((k + 1 : ℝ))⁻¹) := by
      intro hs
      have h1 : Summable (fun n : ℕ => ((n : ℝ))⁻¹) :=
        (summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using hs)
      exact Real.not_summable_natCast_inv h1
    have hharm_sum : Summable (fun k : ℕ => ((k + 1 : ℝ))⁻¹) := by
      refine summable_of_sum_le (fun k => by positivity)
        (c := (2 * C0 / c) * (totalRecipSum S + P 0 / L 0)) ?_
      intro s
      set K := s.sup id + 1
      have hs_sub : s ⊆ Finset.range K := by
        intro k hk
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
      have h1 : ∑ k ∈ s, ((k + 1 : ℝ))⁻¹ ≤ ∑ k ∈ Finset.range K, ((k + 1 : ℝ))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hs_sub (fun k _ _ => by positivity)
      have h2 : (c / C0) * ∑ k ∈ Finset.range K, ((k + 1 : ℝ))⁻¹ ≤
          ∑ k ∈ Finset.range K, P k / L k := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun k _ => hterm_lb k)
      have h3 := habel_le K
      rw [habel_id K] at h3
      have hPK_nn : 0 ≤ P K / L K := div_nonneg (Nat.cast_nonneg _) (hL_pos K).le
      have h4 : (1 / 2) * ((c / C0) * ∑ k ∈ Finset.range K, ((k + 1 : ℝ))⁻¹) ≤
          totalRecipSum S + P 0 / L 0 := by linarith
      have hpos_coef : 0 < c / (2 * C0) := by positivity
      have h5 : (c / (2 * C0)) * ∑ k ∈ Finset.range K, ((k + 1 : ℝ))⁻¹ ≤
          totalRecipSum S + P 0 / L 0 := by
        have : (c / (2 * C0)) = (1 / 2) * (c / C0) := by field_simp [hC0_pos.ne']
        rw [this, mul_assoc]; exact h4
      have h6 : ∑ k ∈ Finset.range K, ((k + 1 : ℝ))⁻¹ ≤
          (2 * C0 / c) * (totalRecipSum S + P 0 / L 0) := by
        have hmul := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 * C0 / c by positivity)
        have hcancel : (2 * C0 / c) * (c / (2 * C0)) = 1 := by field_simp [hc.ne', hC0_pos.ne']
        rw [← mul_assoc, hcancel, one_mul] at hmul
        exact hmul
      exact le_trans h1 h6
    exact hharm_not_sum hharm_sum

/-- Proof of Section 6 closed surface with infinite `π₁` divergence
(`section_6_surface_inf_pi1_divergence`). -/
theorem section_6_surface_inf_pi1_divergence_proof {ι : Type*} (S : PrimeSpectrum ι)
    (h : SurfacePrimitiveMinData ι S) :
    ¬ ReciprocalSumConverges S := by
  intro hconv
  have hcomp : Summable (fun m : ℕ => (S.ℓ (h.γ (m + 1)))⁻¹) :=
    hconv.comp_injective (h.γ_inj.comp Nat.succ_injective)
  set C := max h.A 0 + h.B
  have hC_pos : 0 < C := by have := h.hB; positivity
  have hharm : Summable (fun m : ℕ => (C * (m + 1 : ℝ))⁻¹) := by
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hcomp
    have hle : S.ℓ (h.γ (m + 1)) ≤ C * (m + 1 : ℝ) := by
      have h1 := h.len_le (m + 1) (Nat.succ_pos m)
      have hm1 : (1 : ℝ) ≤ (m + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hA : h.A ≤ max h.A 0 := le_max_left _ _
      have hA_nn : 0 ≤ max h.A 0 := le_max_right _ _
      push_cast at h1
      dsimp [C]
      nlinarith
    exact inv_anti₀ (S.pos (h.γ (m + 1))) hle
  have hharm' : Summable (fun m : ℕ => ((m + 1 : ℝ))⁻¹) := by
    have hmul := hharm.mul_left C
    refine hmul.congr (fun m => ?_)
    have hm : (m + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hC_pos.ne', hm]
  have h1 : Summable (fun n : ℕ => ((n : ℝ))⁻¹) :=
    (summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using hharm')
  exact Real.not_summable_natCast_inv h1

end GeodesicReciprocal
