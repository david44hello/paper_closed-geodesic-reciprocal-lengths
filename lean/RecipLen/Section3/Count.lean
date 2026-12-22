-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import GeodesicReciprocal.Proofs.AnalyticCore
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Tactic

/-!
The counting argument at the end of Section 3, for an abstract length spectrum with local ranks.
-/

@[expose] public section

noncomputable section

namespace RecipLen

open GeodesicReciprocal

/-- The number of iterates of one prime whose index window `[I, I + 2n]` contains `j` is bounded
independently of `j`, once the mean index `Δ` is positive. -/
theorem card_window_le {n : ℕ} {I : ℕ → ℕ} {Δ : ℝ} (hΔ : 0 < Δ)
    (herr : ∀ m, 1 ≤ m → |(I m : ℝ) - m * Δ| ≤ n) (j : ℕ) (s : Finset ℕ)
    (hs : ∀ m ∈ s, 1 ≤ m ∧ I m ≤ j ∧ j ≤ I m + 2 * n) :
    s.card ≤ ⌊6 * (n : ℝ) / Δ⌋₊ + 1 := by
  by_cases hne : s.Nonempty
  · set m₀ : ℕ := s.min' hne
    obtain ⟨h01, h0I, h0J⟩ := hs _ (s.min'_mem hne)
    have h0err := abs_le.mp (herr m₀ h01)
    have hsub : s ⊆ Finset.Icc m₀ (m₀ + ⌊6 * (n : ℝ) / Δ⌋₊) := by
      intro m hm
      obtain ⟨hm1, hmI, hmJ⟩ := hs m hm
      have hge : m₀ ≤ m := s.min'_le m hm
      have hmerr := abs_le.mp (herr m hm1)
      have hdiff : ((m - m₀ : ℕ) : ℝ) * Δ ≤ 6 * (n : ℝ) := by
        rw [Nat.cast_sub hge]
        have h1 : (I m : ℝ) ≤ (j : ℝ) := by exact_mod_cast hmI
        have h2 : (j : ℝ) ≤ (I m₀ : ℝ) + 2 * (n : ℝ) := by exact_mod_cast h0J
        have h3 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      have hle : m - m₀ ≤ ⌊6 * (n : ℝ) / Δ⌋₊ := by
        rw [Nat.le_floor_iff (div_nonneg (by positivity) hΔ.le)]
        exact (le_div_iff₀ hΔ).mpr hdiff
      rw [Finset.mem_Icc]
      omega
    calc s.card ≤ _ := Finset.card_le_card hsub
      _ = _ := by rw [Nat.card_Icc]; omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- The number of degrees met by the labels outside the finite head `H`. -/
theorem card_tail_degrees_le {ι : Type*} (S : PrimeSpectrum ι) (hconv : ReciprocalSumConverges S)
    (n : ℕ) (I : ι → ℕ → ℕ) (H : Finset ι) {cut : ℝ} (hcut : 0 ≤ cut) :
    ∃ T : Finset ℕ, (T.card : ℝ) ≤ (2 * n + 1) * (cut * tailRecipSum S H) ∧
      ∀ (i : ι) (m : ℕ), i ∉ H → 1 ≤ m → (m : ℝ) * S.ℓ i ≤ cut → ∀ j, I i m ≤ j → j ≤ I i m + 2 * n → j ∈ T := by
  classical
  obtain ⟨hfin, hcard⟩ := eq_2_3_tail_bound_proof S hconv H cut hcut
  refine ⟨hfin.toFinset.biUnion fun q ↦ Finset.Icc (I q.1 q.2) (I q.1 q.2 + 2 * n), ?_, ?_⟩
  · have h1 : (hfin.toFinset.biUnion fun q ↦ Finset.Icc (I q.1 q.2) (I q.1 q.2 + 2 * n)).card ≤
        hfin.toFinset.card * (2 * n + 1) := by
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (2 * n + 1) fun q _ ↦ ?_).trans_eq (smul_eq_mul _ _)
      rw [Nat.card_Icc]
      omega
    have h2 : hfin.toFinset.card = Set.ncard (TailLabelSetUpTo S H cut) :=
      (Set.ncard_eq_toFinset_card _ hfin).symm
    rw [h2] at h1
    calc _ ≤ ((Set.ncard (TailLabelSetUpTo S H cut) * (2 * n + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (2 * n + 1) * (Set.ncard (TailLabelSetUpTo S H cut) : ℝ) := by push_cast; ring
      _ ≤ _ := by gcongr
  · intro i m hi hm hl j h1 h2
    rw [Finset.mem_biUnion]
    exact ⟨(i, m), hfin.mem_toFinset.mpr ⟨hi, hm, hl⟩, Finset.mem_Icc.mpr ⟨h1, h2⟩⟩

/-- **The counting contradiction of Section 3.** For a convergent reciprocal sum there are
arbitrarily large `X` such that among any `c X` degrees in `[X, ∞)` there is one in which the total
local rank of the labels below `C (2 X + 1) + 1` is less than `c X`. -/
theorem exists_degree_of_small_rank {ι : Type*} (S : PrimeSpectrum ι)
    (hconv : ReciprocalSumConverges S) (n : ℕ) (I : ι → ℕ → ℕ) (Δ : ι → ℝ) (hΔ : ∀ i, 0 ≤ Δ i)
    (herr : ∀ i m, 1 ≤ m → |(I i m : ℝ) - m * Δ i| ≤ n) (e : ι → ℕ → ℕ → ℕ∞)
    (hsupp : ∀ i m j, 1 ≤ m → ¬ (I i m ≤ j ∧ j ≤ I i m + 2 * n) → e i m j = 0)
    (hrank : ∀ i, ∃ R : ℕ, ∀ m j, 1 ≤ m → e i m j ≤ R)
    {C c : ℝ} (hC : 0 < C) (hc : 0 < c) (X₀ : ℝ) :
    ∃ X, X₀ ≤ X ∧ 1 ≤ X ∧ (n : ℝ) < X ∧ ∀ J : Finset ℕ, c * X ≤ J.card → (∀ j ∈ J, X ≤ j) →
      ∃ j ∈ J, ∀ L : Finset (ι × ℕ),
        (∀ q ∈ L, 1 ≤ q.2 ∧ q.2 * S.ℓ q.1 ≤ C * (2 * X + 1) + 1) →
          ∑ q ∈ L, e q.1 q.2 j < (⌈c * X⌉₊ : ℕ∞) := by
  classical
  choose R hR using hrank
  set epsTail : ℝ := c / (6 * (2 * n + 1) * C) with hepsdef
  have heps : 0 < epsTail := by positivity
  obtain ⟨H, hH⟩ := exists_finset_tailRecipSum_lt S hconv heps
  set B : ℕ := ∑ i ∈ H, (⌊6 * (n : ℝ) / Δ i⌋₊ + 1) * R i
  set X : ℝ := max (max X₀ 1) (max (3 * (n : ℝ) + 2) (max ((C + 1) / C) ((B + 1) / c)))
  have hX0 : X₀ ≤ X := le_trans (le_max_left _ _) (le_max_left _ _)
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) (le_max_left _ _)
  have hX3 : 3 * (n : ℝ) + 2 ≤ X := le_trans (le_max_left _ _) (le_max_right _ _)
  have hXC : (C + 1) / C ≤ X :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hXB : (B + 1) / c ≤ X :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨X, hX0, hX1, by linarith, fun J hJ hJX ↦ ?_⟩
  set cut : ℝ := C * (2 * X + 1) + 1
  have hcut0 : 0 ≤ cut := by positivity
  have hcutle : cut ≤ 3 * C * X := by
    have h1 : C + 1 ≤ X * C := (div_le_iff₀ hC).mp hXC
    change C * (2 * X + 1) + 1 ≤ 3 * C * X
    linarith
  have hBX : (B : ℝ) < c * X := by
    have h1 : (B : ℝ) + 1 ≤ X * c := (div_le_iff₀ hc).mp hXB
    linarith
  obtain ⟨T, hTcard, hT⟩ := card_tail_degrees_le S hconv n I H hcut0
  have htail0 : 0 ≤ tailRecipSum S H :=
    tsum_nonneg fun i ↦ by split_ifs <;> [exact le_rfl; exact inv_nonneg.mpr (S.pos i).le]
  have hTlt : (T.card : ℝ) < c * X := by
    have h3 : (2 * (n : ℝ) + 1) * (cut * tailRecipSum S H) ≤
        (2 * n + 1) * ((3 * C * X) * epsTail) := by
      gcongr
    have h5 : (2 * (n : ℝ) + 1) * ((3 * C * X) * epsTail) = (c / 2) * X := by
      rw [hepsdef]
      field_simp
      ring
    have h6 : 0 < c * X := by positivity
    linarith
  obtain ⟨j, hjJ, hjT⟩ : ∃ j ∈ J, j ∉ T := by
    by_contra hsub
    push Not at hsub
    have hle : (J.card : ℝ) ≤ T.card := by exact_mod_cast Finset.card_le_card fun j hj ↦ hsub j hj
    linarith
  refine ⟨j, hjJ, fun L hL ↦ ?_⟩
  have hjX : X ≤ j := hJX j hjJ
  -- the labels that contribute
  set L' := L.filter fun q ↦ I q.1 q.2 ≤ j ∧ j ≤ I q.1 q.2 + 2 * n
  have hsum : ∑ q ∈ L, e q.1 q.2 j = ∑ q ∈ L', e q.1 q.2 j := by
    refine (Finset.sum_filter_of_ne fun q hq hne ↦ ?_).symm
    by_contra hcon
    exact hne (hsupp _ _ _ (hL q hq).1 hcon)
  have hL'H : ∀ q ∈ L', q.1 ∈ H := by
    intro q hq
    obtain ⟨hqL, h1, h2⟩ := Finset.mem_filter.mp hq
    by_contra hqH
    exact hjT (hT q.1 q.2 hqH (hL q hqL).1 (hL q hqL).2 j h1 h2)
  have hfib : ∀ i ∈ H, ∑ q ∈ L' with q.1 = i, e q.1 q.2 j ≤
      (((⌊6 * (n : ℝ) / Δ i⌋₊ + 1) * R i : ℕ) : ℕ∞) := by
    intro i _
    have hmem : ∀ q ∈ L'.filter (fun q ↦ q.1 = i),
        q.1 = i ∧ 1 ≤ q.2 ∧ I i q.2 ≤ j ∧ j ≤ I i q.2 + 2 * n := by
      intro q hq
      obtain ⟨hq', rfl⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqL, h1, h2⟩ := Finset.mem_filter.mp hq'
      exact ⟨rfl, (hL q hqL).1, h1, h2⟩
    have hcard : (L'.filter fun q ↦ q.1 = i).card ≤ ⌊6 * (n : ℝ) / Δ i⌋₊ + 1 := by
      rcases (hΔ i).lt_or_eq with hpos | hzero
      · have hinj : Set.InjOn Prod.snd (↑(L'.filter fun q ↦ q.1 = i) : Set (ι × ℕ)) := by
          intro q hq q' hq' h
          exact Prod.ext ((hmem q hq).1.trans (hmem q' hq').1.symm) h
        rw [← Finset.card_image_of_injOn hinj]
        refine card_window_le hpos (herr i) j _ fun m hm ↦ ?_
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hm
        exact (hmem q hq).2
      · have hemp : (L'.filter fun q ↦ q.1 = i) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro q hq
          obtain ⟨_, h1, _, h2⟩ := hmem q hq
          have h3 := (abs_le.mp (herr i q.2 h1)).2
          rw [← hzero, mul_zero, sub_zero] at h3
          have h4 : (j : ℝ) ≤ I i q.2 + 2 * n := by exact_mod_cast h2
          linarith
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le _
    calc ∑ q ∈ L' with q.1 = i, e q.1 q.2 j ≤ ∑ q ∈ L' with q.1 = i, (R i : ℕ∞) := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          obtain ⟨h0, h1, _⟩ := hmem q hq
          rw [h0]
          exact hR i q.2 j h1
      _ = (((L'.filter fun q ↦ q.1 = i).card * R i : ℕ) : ℕ∞) := by
          rw [Finset.sum_const, nsmul_eq_mul]; push_cast; rfl
      _ ≤ _ := by exact_mod_cast Nat.mul_le_mul_right _ hcard
  calc ∑ q ∈ L, e q.1 q.2 j = ∑ i ∈ H, ∑ q ∈ L' with q.1 = i, e q.1 q.2 j := by
        rw [hsum]; exact (Finset.sum_fiberwise_of_maps_to hL'H _).symm
    _ ≤ ∑ i ∈ H, (((⌊6 * (n : ℝ) / Δ i⌋₊ + 1) * R i : ℕ) : ℕ∞) := Finset.sum_le_sum hfib
    _ = (B : ℕ∞) := by rw [← Nat.cast_sum]
    _ < _ := by
        have : B < ⌈c * X⌉₊ := Nat.lt_ceil.mpr hBX
        exact_mod_cast this

end RecipLen
