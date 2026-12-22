-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import GeodesicReciprocal.Defs.Spectrum
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace GeodesicReciprocal

namespace DilationWeyl

open scoped Topology
open MeasureTheory Set Filter

section SpectrumHelpers

/-- Summability of positive reciprocal lengths implies `ι` is countable. -/
lemma countable_of_recip_summable {ι : Type*} (S : PrimeSpectrum ι)
    (hconv : ReciprocalSumConverges S) : Countable ι := by
  have hsupp : Function.support (fun i : ι => (S.ℓ i)⁻¹) = Set.univ := by
    ext i
    simp [Function.mem_support, ne_of_gt (S.pos i)]
  have hc : (Set.univ : Set ι).Countable := by
    rw [← hsupp]
    exact hconv.countable_support
  exact Set.countable_univ_iff.mp hc

/-- Only finitely many primes have length at most `X`. -/
lemma countingSet_finite_of_conv {ι : Type*} (S : PrimeSpectrum ι)
    (hconv : ReciprocalSumConverges S) (X : ℝ) :
    (countingSet S X).Finite := by
  by_cases hX : X ≤ 0
  · refine Set.Finite.subset Set.finite_empty ?_
    intro i hi
    have h1 : 0 < S.ℓ i := S.pos i
    have h2 : S.ℓ i ≤ X := hi
    linarith
  · push Not at hX
    have htend : Tendsto (fun i : ι => (S.ℓ i)⁻¹) cofinite (𝓝 0) :=
      hconv.tendsto_cofinite_zero
    have hev : ∀ᶠ i in cofinite, (S.ℓ i)⁻¹ < X⁻¹ :=
      htend.eventually (gt_mem_nhds (inv_pos.mpr hX))
    rw [Filter.eventually_cofinite] at hev
    refine hev.subset ?_
    intro i hi
    change ¬ (S.ℓ i)⁻¹ < X⁻¹
    push Not
    exact inv_anti₀ (S.pos i) hi

/-- Tail reciprocal sum equals total minus head finite sum. -/
lemma tailRecipSum_add_head {ι : Type*} (S : PrimeSpectrum ι)
    (hconv : ReciprocalSumConverges S) (H : Finset ι) :
    (∑ i ∈ H, (S.ℓ i)⁻¹) + tailRecipSum S H = totalRecipSum S := by
  classical
  unfold tailRecipSum totalRecipSum
  have h1 : Summable (fun i : ι => if i ∈ H then (S.ℓ i)⁻¹ else (0 : ℝ)) :=
    summable_of_ne_finset_zero (s := H) (fun i hi => by simp [hi])
  have h2 : Summable (fun i : ι => if i ∈ H then (0 : ℝ) else (S.ℓ i)⁻¹) := by
    refine Summable.of_nonneg_of_le (fun i => by split_ifs <;> [exact le_rfl; exact le_of_lt (inv_pos.mpr (S.pos i))]) ?_ hconv
    intro i
    split_ifs
    · exact le_of_lt (inv_pos.mpr (S.pos i))
    · exact le_rfl
  have hsum : (∑' i : ι, if i ∈ H then (S.ℓ i)⁻¹ else (0 : ℝ)) = ∑ i ∈ H, (S.ℓ i)⁻¹ := by
    rw [tsum_eq_sum (s := H) (fun i hi => by simp [hi])]
    exact Finset.sum_congr rfl (fun i hi => by simp [hi])
  rw [← hsum, ← h1.tsum_add h2]
  congr 1
  ext i
  split_ifs <;> ring

lemma tailRecipSum_nonneg {ι : Type*} (S : PrimeSpectrum ι) (H : Finset ι) :
    0 ≤ tailRecipSum S H := by
  classical
  unfold tailRecipSum
  exact tsum_nonneg (fun i => by
    split_ifs
    · exact le_rfl
    · exact le_of_lt (inv_pos.mpr (S.pos i)))

lemma totalRecipSum_nonneg {ι : Type*} (S : PrimeSpectrum ι) :
    0 ≤ totalRecipSum S :=
  tsum_nonneg (fun i => le_of_lt (inv_pos.mpr (S.pos i)))

/-- Tail reciprocal sum can be made arbitrarily small by choosing a large enough finite head `H`. -/
lemma exists_head_tailRecipSum_lt {ι : Type*} (S : PrimeSpectrum ι)
    (hconv : ReciprocalSumConverges S) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : Finset ι, tailRecipSum S H < ε := by
  have hhas : HasSum (fun i : ι => (S.ℓ i)⁻¹) (totalRecipSum S) := hconv.hasSum
  
  -- By definition, `HasSum` says that the finite partial sums converge to the total sum along `atTop`:
  have htend : Tendsto (fun s : Finset ι => ∑ i ∈ s, (S.ℓ i)⁻¹) atTop (𝓝 (totalRecipSum S)) :=
    hhas
  have hev2 := htend.eventually (Ioo_mem_nhds (sub_lt_self (totalRecipSum S) hε)
    (lt_add_of_pos_right _ hε))
  rw [Filter.eventually_atTop] at hev2
  obtain ⟨H, hH⟩ := hev2
  refine ⟨H, ?_⟩
  have h1 := (hH H le_rfl).1
  have hadd := tailRecipSum_add_head S hconv H
  linarith

/-- Equation (3) helper: finiteness and `X * S_H` bound for tail labels up to `X`. -/
lemma tail_label_bound_aux {ι : Type*} (S : PrimeSpectrum ι)
    (hconv : ReciprocalSumConverges S) (H : Finset ι) (X : ℝ) (hX : 0 ≤ X) :
    (TailLabelSetUpTo S H X).Finite ∧
      ((Set.ncard (TailLabelSetUpTo S H X) : ℝ) ≤ X * tailRecipSum S H) := by
  classical
  have hfinI : (countingSet S X).Finite := countingSet_finite_of_conv S hconv X
  let F : Finset ι := hfinI.toFinset \ H
  let B : Finset (ι × ℕ) :=
    F.biUnion (fun i => (Finset.Icc 1 (Nat.floor (X / S.ℓ i))).map
      ⟨fun m => (i, m), fun _ _ h => (Prod.mk.inj h).2⟩)
  have hEq : TailLabelSetUpTo S H X = (B : Set (ι × ℕ)) := by
    ext ⟨i, m⟩
    simp only [TailLabelSetUpTo, B, F, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_sdiff,
      Set.Finite.mem_toFinset, countingSet, Set.mem_ofPred_eq, Finset.mem_map, Finset.mem_Icc]
    constructor
    · rintro ⟨hiH, hm1, hmX⟩
      refine ⟨i, ⟨?_, hiH⟩, m, ⟨hm1, ?_⟩, rfl⟩
      · have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hpos : 0 < S.ℓ i := S.pos i
        nlinarith
      · exact Nat.le_floor ((le_div_iff₀ (S.pos i)).mpr hmX)
    · rintro ⟨i', ⟨_, hiH⟩, m', ⟨hm1, hmfl⟩, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      refine ⟨hiH, hm1, ?_⟩
      have hpos : 0 < S.ℓ i' := S.pos i'
      have hle : (m' : ℝ) ≤ X / S.ℓ i' :=
        le_trans (by exact_mod_cast hmfl) (Nat.floor_le (div_nonneg hX hpos.le))
      exact (le_div_iff₀ hpos).mp hle
  rw [hEq]
  refine ⟨B.finite_toSet, ?_⟩
  rw [Set.ncard_coe_finset]
  have hcard : B.card ≤ ∑ i ∈ F, Nat.floor (X / S.ℓ i) := by
    refine le_trans Finset.card_biUnion_le ?_
    refine Finset.sum_le_sum (fun i _ => ?_)
    simp [Nat.card_Icc]
  have hreal : (B.card : ℝ) ≤ ∑ i ∈ F, X * (S.ℓ i)⁻¹ := by
    calc (B.card : ℝ)
        ≤ ((∑ i ∈ F, Nat.floor (X / S.ℓ i) : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = ∑ i ∈ F, (Nat.floor (X / S.ℓ i) : ℝ) := by push_cast; rfl
      _ ≤ ∑ i ∈ F, X / S.ℓ i := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          exact Nat.floor_le (div_nonneg hX (S.pos i).le)
      _ = ∑ i ∈ F, X * (S.ℓ i)⁻¹ := by
          refine Finset.sum_congr rfl (fun i _ => div_eq_mul_inv X (S.ℓ i))
  calc (B.card : ℝ)
      ≤ ∑ i ∈ F, X * (S.ℓ i)⁻¹ := hreal
    _ = X * ∑ i ∈ F, (S.ℓ i)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ X * tailRecipSum S H := by
        refine mul_le_mul_of_nonneg_left ?_ hX
        unfold tailRecipSum
        have hsumm : Summable (fun i : ι => if i ∈ H then (0 : ℝ) else (S.ℓ i)⁻¹) := by
          refine Summable.of_nonneg_of_le (fun i => by split_ifs <;> [exact le_rfl; exact (inv_pos.mpr (S.pos i)).le]) ?_ hconv
          intro i; split_ifs
          · exact (inv_pos.mpr (S.pos i)).le
          · exact le_rfl
        have hsum_eq : ∑ i ∈ F, (S.ℓ i)⁻¹ =
            ∑ i ∈ F, (if i ∈ H then (0 : ℝ) else (S.ℓ i)⁻¹) := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          have hiH : i ∉ H := (Finset.mem_sdiff.mp hi).2
          simp [hiH]
        rw [hsum_eq]
        exact hsumm.sum_le_tsum F (fun i _ => by split_ifs <;> [exact le_rfl; exact (inv_pos.mpr (S.pos i)).le])

lemma labelSet_bound_aux {ι : Type*} (S : PrimeSpectrum ι)
    (hconv : ReciprocalSumConverges S) (X : ℝ) (hX : 0 ≤ X) :
    (LabelSetUpTo S X).Finite ∧
      ((Set.ncard (LabelSetUpTo S X) : ℝ) ≤ X * totalRecipSum S) := by
  have h := tail_label_bound_aux S hconv ∅ X hX
  have hset : LabelSetUpTo S X = TailLabelSetUpTo S ∅ X := by
    ext q; simp [LabelSetUpTo, TailLabelSetUpTo]
  have hsum : tailRecipSum S ∅ = totalRecipSum S := by
    classical
    unfold tailRecipSum totalRecipSum
    simp
  rw [hset, ← hsum]
  exact h

/-- Events up to `X` form a finite set. -/
lemma eventSet_Iic_finite {ι : Type*} (S : PrimeSpectrum ι)
    (hconv : ReciprocalSumConverges S) (X : ℝ) :
    (EventSet S ∩ Set.Iic X).Finite := by
  by_cases hX : X < 0
  · refine Set.Finite.subset Set.finite_empty ?_
    rintro c ⟨⟨i, m, hm, rfl⟩, hcX⟩
    have hpos : 0 < (m : ℝ) * S.ℓ i := by
      have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
      exact mul_pos this (S.pos i)
    have hcX' : (m : ℝ) * S.ℓ i ≤ X := hcX
    linarith
  · push Not at hX
    have hfin := (labelSet_bound_aux S hconv X hX).1
    refine (hfin.image (fun q : ι × ℕ => (q.2 : ℝ) * S.ℓ q.1)).subset ?_
    rintro c ⟨⟨i, m, hm, rfl⟩, hcX⟩
    exact ⟨(i, m), ⟨hm, hcX⟩, rfl⟩

/-- `EventSet S` is countable, hence has Lebesgue measure zero. -/
lemma eventSet_countable {ι : Type*} (S : PrimeSpectrum ι)
    (hconv : ReciprocalSumConverges S) : (EventSet S).Countable := by
  have : Countable ι := countable_of_recip_summable S hconv
  have huniv : (Set.univ : Set (ι × ℕ)).Countable := Set.countable_univ
  refine (huniv.image (fun q : ι × ℕ => (q.2 : ℝ) * S.ℓ q.1)).mono ?_
  rintro c ⟨i, m, _, rfl⟩
  exact ⟨(i, m), trivial, rfl⟩

/-- If `a` is regular, then `a / p` is regular for any integer `p ≥ 1`. -/
lemma isRegular_div_nat {ι : Type*} (S : PrimeSpectrum ι) {a : ℝ} {p : ℕ}
    (hp : 1 ≤ p) (ha : IsRegular S a) : IsRegular S (a / (p : ℝ)) := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hp)
  refine ⟨div_pos ha.1 hpR, ?_⟩
  rintro ⟨i, m, hm, hEq⟩
  apply ha.2
  refine ⟨i, p * m, Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one hp)
    (lt_of_lt_of_le Nat.zero_lt_one hm), ?_⟩
  have hmul : a = (m : ℝ) * S.ℓ i * (p : ℝ) := (div_eq_iff (ne_of_gt hpR)).mp hEq
  push_cast
  linarith

/-- The set of regular cuts is open in `ℝ`. -/
lemma isOpen_isRegular {ι : Type*} (S : PrimeSpectrum ι)
    (hconv : ReciprocalSumConverges S) : IsOpen {a : ℝ | IsRegular S a} := by
  rw [Metric.isOpen_iff]
  intro a ha
  have hfin : (EventSet S ∩ Set.Iic (a + 1)).Finite :=
    eventSet_Iic_finite S hconv (a + 1)
  let F : Finset ℝ := hfin.toFinset
  have haF : a ∉ F := by
    simp [F, ha.2]
  -- Positive distance to `{0}` and every element of `F` and `a + 1`.
  have hpos_set : ∀ c ∈ F, 0 < |a - c| := by
    intro c hc
    have hne : a ≠ c := fun h => haF (h ▸ hc)
    exact abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨r, hr_pos, hr_le1, hr_a, hr_F⟩ :
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ r ≤ a ∧ ∀ c ∈ F, r ≤ |a - c| := by
    by_cases hFe : F.Nonempty
    · let m := F.inf' hFe (fun c => |a - c|)
      have hm : 0 < m := (Finset.lt_inf'_iff hFe).mpr hpos_set
      refine ⟨min (min 1 a) m, lt_min (lt_min one_pos ha.1) hm,
        le_trans (min_le_left _ _) (min_le_left _ _),
        le_trans (min_le_left _ _) (min_le_right _ _), ?_⟩
      intro c hc
      exact le_trans (min_le_right _ _) (Finset.inf'_le (f := fun c => |a - c|) hc)
    · rw [Finset.not_nonempty_iff_eq_empty] at hFe
      refine ⟨min 1 a, lt_min one_pos ha.1, min_le_left _ _, min_le_right _ _, ?_⟩
      simp [hFe]
  refine ⟨r, hr_pos, ?_⟩
  intro x hx
  rw [Metric.mem_ball, Real.dist_eq] at hx
  have hxpos : 0 < x := by linarith [(abs_lt.mp hx).1]
  have hxle : x ≤ a + 1 := by linarith [(abs_lt.mp hx).2]
  refine ⟨hxpos, ?_⟩
  intro hxe
  have hxF : x ∈ F := by simp [F, hxe, hxle]
  have h1 : r ≤ |a - x| := hr_F x hxF
  rw [abs_sub_comm] at h1
  linarith

/-- On a connected (interval) subset of regular cuts, `T` is constant. -/
lemma const_on_Ioo_regular {ι : Type*} {S : PrimeSpectrum ι} {T : ℝ → ℕ}
    (hconst : ConstOnRegularIntervals S T) {l u x y : ℝ}
    (hl : 0 ≤ l) (hreg : ∀ z ∈ Set.Ioo l u, IsRegular S z)
    (hx : x ∈ Set.Ioo l u) (hy : y ∈ Set.Ioo l u) : T x = T y := by
  rcases le_total x y with hxy | hyx
  · refine hconst x y (lt_of_le_of_lt hl hx.1) hxy ?_
    intro z hz
    exact hreg z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hy.2⟩
  · symm
    refine hconst y x (lt_of_le_of_lt hl hy.1) hyx ?_
    intro z hz
    exact hreg z ⟨lt_of_lt_of_le hy.1 hz.1, lt_of_le_of_lt hz.2 hx.2⟩

/-- The set of regular cuts where `T (a / p) < T a` is open. -/
lemma isOpen_badCut {ι : Type*} (S : PrimeSpectrum ι)
    (hconv : ReciprocalSumConverges S) (T : ℝ → ℕ) (p : ℕ) (hp : 2 ≤ p)
    (hconst : ConstOnRegularIntervals S T) :
    IsOpen {a : ℝ | IsRegular S a ∧ T (a / (p : ℝ)) < T a} := by
  have hp1 : 1 ≤ p := le_trans (by omega) hp
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hp1)
  rw [Metric.isOpen_iff]
  intro a ⟨ha_reg, ha_lt⟩
  have hopen := isOpen_isRegular S hconv
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen a ha_reg
  refine ⟨min r a, lt_min hr_pos ha_reg.1, ?_⟩
  intro x hx
  rw [Metric.mem_ball, Real.dist_eq] at hx
  have hx_reg : IsRegular S x := hr_sub (by
    rw [Metric.mem_ball, Real.dist_eq]
    exact lt_of_lt_of_le hx (min_le_left _ _))
  have hIoo : ∀ z ∈ Set.Ioo (a - min r a) (a + min r a), IsRegular S z := by
    intro z hz
    refine hr_sub ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1, hz.2, min_le_left r a]
  have hTx : T x = T a := by
    refine const_on_Ioo_regular hconst (by linarith [min_le_right r a]) hIoo ?_ ?_
    · rw [Set.mem_Ioo]; constructor <;> linarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2]
    · rw [Set.mem_Ioo]; constructor <;> linarith [lt_min hr_pos ha_reg.1]
  have hIoo_div : ∀ z ∈ Set.Ioo ((a - min r a) / (p : ℝ)) ((a + min r a) / (p : ℝ)),
      IsRegular S z := by
    intro z hz
    have hzp : (p : ℝ) * z ∈ Set.Ioo (a - min r a) (a + min r a) := by
      rw [Set.mem_Ioo] at hz ⊢
      constructor
      · have := (div_lt_iff₀ hpR).mp hz.1; linarith
      · have := (lt_div_iff₀ hpR).mp hz.2; linarith
    have := isRegular_div_nat S hp1 (hIoo ((p : ℝ) * z) hzp)
    rwa [mul_div_cancel_left₀ z (ne_of_gt hpR)] at this
  have hTxp : T (x / (p : ℝ)) = T (a / (p : ℝ)) := by
    refine const_on_Ioo_regular hconst
      (div_nonneg (by linarith [min_le_right r a]) hpR.le) hIoo_div ?_ ?_
    · rw [Set.mem_Ioo]
      constructor
      · exact div_lt_div_of_pos_right (by linarith [(abs_lt.mp hx).1]) hpR
      · exact div_lt_div_of_pos_right (by linarith [(abs_lt.mp hx).2]) hpR
    · rw [Set.mem_Ioo]
      constructor
      · exact div_lt_div_of_pos_right (by linarith [lt_min hr_pos ha_reg.1]) hpR
      · exact div_lt_div_of_pos_right (by linarith [lt_min hr_pos ha_reg.1]) hpR
  exact ⟨hx_reg, by rw [hTx, hTxp]; exact ha_lt⟩

/-- `{a | IsRegular S a ∧ K < T a}` is open. -/
lemma isOpen_regular_gt {ι : Type*} (S : PrimeSpectrum ι)
    (hconv : ReciprocalSumConverges S) (T : ℝ → ℕ)
    (hconst : ConstOnRegularIntervals S T) (K : ℕ) :
    IsOpen {a : ℝ | IsRegular S a ∧ K < T a} := by
  rw [Metric.isOpen_iff]
  intro a ⟨ha_reg, ha_gt⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_isRegular S hconv) a ha_reg
  refine ⟨min r a, lt_min hr_pos ha_reg.1, ?_⟩
  intro x hx
  rw [Metric.mem_ball, Real.dist_eq] at hx
  have hx_reg : IsRegular S x := hr_sub (by
    rw [Metric.mem_ball, Real.dist_eq]
    exact lt_of_lt_of_le hx (min_le_left _ _))
  have hIoo : ∀ z ∈ Set.Ioo (a - min r a) (a + min r a), IsRegular S z := by
    intro z hz
    refine hr_sub ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1, hz.2, min_le_left r a]
  have hTx : T x = T a := by
    refine const_on_Ioo_regular hconst (by linarith [min_le_right r a]) hIoo ?_ ?_
    · rw [Set.mem_Ioo]; constructor <;> linarith [(abs_lt.mp hx).1, (abs_lt.mp hx).2]
    · rw [Set.mem_Ioo]; constructor <;> linarith [lt_min hr_pos ha_reg.1]
  exact ⟨hx_reg, by rw [hTx]; exact ha_gt⟩

end SpectrumHelpers

section MeasureStabilization

/-- Rescaling a subset of `[1, p]` by `p^k` multiplies Lebesgue measure by `p^k`. -/
lemma volume_preimage_mul_pos {c : ℝ} (hc : 0 < c) (s : Set ℝ) :
    volume ((fun u : ℝ => c * u) ⁻¹' s) = ENNReal.ofReal c⁻¹ * volume s := by
  have h := MeasureTheory.Measure.addHaar_preimage_smul volume (r := c) (ne_of_gt hc) s
  simpa [smul_eq_mul, abs_of_pos (inv_pos.mpr hc)] using h

/-- Tightness on `[X, 2X]` implies tightness on `[X, p * X]` by covering with dyadic intervals. -/
lemma tight_on_Icc_mul {T : ℝ → ℕ} (htight : IsTight T) (p : ℕ) (hp : 2 ≤ p) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      volume {a : ℝ | a ∈ Set.Icc X ((p : ℝ) * X) ∧ K < T a} ≤ ENNReal.ofReal (ε * X) := by
  intro ε hε
  -- Choose M with p ≤ 2^M
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega) hp)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, p ≤ 2 ^ M := ⟨p, le_of_lt Nat.lt_two_pow_self⟩
  have h2M : (0 : ℝ) < ((2 : ℝ) ^ M) := by positivity
  let ε' : ℝ := ε / ((2 : ℝ) ^ M)
  have hε' : 0 < ε' := div_pos hε h2M
  obtain ⟨K, X₀, hKX⟩ := htight ε' hε'
  refine ⟨K, max X₀ 1, ?_⟩
  intro X hX
  have hX0 : X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hsub : {a : ℝ | a ∈ Set.Icc X ((p : ℝ) * X) ∧ K < T a} ⊆
      ⋃ j ∈ Finset.range M,
        {a : ℝ | a ∈ Set.Icc ((2 : ℝ) ^ j * X) (2 * ((2 : ℝ) ^ j * X)) ∧ K < T a} := by
    intro a ⟨⟨ha1, ha2⟩, haK⟩
    rw [Set.mem_iUnion₂]
    -- Find largest j < M with 2^j * X ≤ a
    have hM_real : (p : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast hM
    have ha_lt : a ≤ (2 : ℝ) ^ M * X := le_trans ha2 (mul_le_mul_of_nonneg_right hM_real (by linarith))
    -- Use existence of smallest j ≤ M with a ≤ 2^j * X, or induction on M:
    suffices hcov : ∀ m : ℕ, 1 ≤ m → a ∈ Set.Icc X ((2 : ℝ) ^ m * X) →
        ∃ j ∈ Finset.range m, a ∈ Set.Icc ((2 : ℝ) ^ j * X) (2 * ((2 : ℝ) ^ j * X)) by
      have hM1 : 1 ≤ M := by
        by_contra h0
        have hM0 : M = 0 := by omega
        rw [hM0] at hM; omega
      obtain ⟨j, hj, haj⟩ := hcov M hM1 ⟨ha1, ha_lt⟩
      exact ⟨j, hj, haj, haK⟩
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      intro ⟨h1, h2⟩
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨0, Finset.mem_range.mpr Nat.zero_lt_one, ?_⟩
        rw [pow_zero, one_mul]
        rw [show (2 : ℝ) ^ (0 + 1) = 2 by norm_num] at h2
        exact ⟨h1, h2⟩
      · by_cases hmid : a ≤ (2 : ℝ) ^ m * X
        · obtain ⟨j, hj, haj⟩ := ih (by omega) ⟨h1, hmid⟩
          exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)), haj⟩
        · push Not at hmid
          refine ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), hmid.le, ?_⟩
          simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using h2
  calc volume {a : ℝ | a ∈ Set.Icc X ((p : ℝ) * X) ∧ K < T a}
      ≤ volume (⋃ j ∈ Finset.range M,
          {a : ℝ | a ∈ Set.Icc ((2 : ℝ) ^ j * X) (2 * ((2 : ℝ) ^ j * X)) ∧ K < T a}) :=
        measure_mono hsub
    _ ≤ ∑ j ∈ Finset.range M,
          volume {a : ℝ | a ∈ Set.Icc ((2 : ℝ) ^ j * X) (2 * ((2 : ℝ) ^ j * X)) ∧ K < T a} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Finset.range M, ENNReal.ofReal (ε' * ((2 : ℝ) ^ j * X)) := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        have hXj : X₀ ≤ (2 : ℝ) ^ j * X := by
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
          nlinarith
        exact hKX ((2 : ℝ) ^ j * X) hXj
    _ = ENNReal.ofReal (∑ j ∈ Finset.range M, ε' * ((2 : ℝ) ^ j * X)) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro j _; positivity
    _ ≤ ENNReal.ofReal (ε * X) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hsum : ∑ j ∈ Finset.range M, ε' * ((2 : ℝ) ^ j * X) =
            (ε' * X) * ∑ j ∈ Finset.range M, (2 : ℝ) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by ring)
        rw [hsum]
        have hgeom : ∑ j ∈ Finset.range M, (2 : ℝ) ^ j = (2 : ℝ) ^ M - 1 := by
          have := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) M
          linarith
        rw [hgeom]
        have hle : (2 : ℝ) ^ M - 1 ≤ (2 : ℝ) ^ M := by linarith
        calc (ε' * X) * ((2 : ℝ) ^ M - 1)
            ≤ (ε' * X) * (2 : ℝ) ^ M := by
              refine mul_le_mul_of_nonneg_left hle (by positivity)
          _ = ε * X := by
              dsimp only [ε']
              field_simp [ne_of_gt h2M]

/-- Bad cuts in `(0, 2X]` have Lebesgue measure `o(X)`. -/
lemma badCut_measure_little_o {ι : Type*} (S : PrimeSpectrum ι)
    (hconv : ReciprocalSumConverges S) (T : ℝ → ℕ) (p : ℕ) (hp : 2 ≤ p)
    (hconst : ConstOnRegularIntervals S T)
    (htight : IsTight T)
    (hmono : ∀ a : ℝ, IsRegular S a → T (a / (p : ℝ)) ≤ T a) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      volume ({a : ℝ | IsRegular S a ∧ T (a / (p : ℝ)) < T a} ∩ Set.Ioc 0 (2 * X)) ≤
        ENNReal.ofReal (ε * X) := by
  let BadCut : Set ℝ := {a : ℝ | IsRegular S a ∧ T (a / (p : ℝ)) < T a}
  have hp1 : 1 ≤ p := le_trans (by omega) hp
  have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega) hp)
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  -- Define U_bad k := {u ∈ [1, p] | p^k * u ∈ BadCut}
  let U_bad : ℕ → Set ℝ := fun k => {u : ℝ | u ∈ Set.Icc (1 : ℝ) (p : ℝ) ∧ (p : ℝ) ^ k * u ∈ BadCut}
  -- Countable bad rays E_all where p^k * u is an event for some k
  let E_all : Set ℝ := ⋃ k : ℕ, (fun u : ℝ => (p : ℝ) ^ k * u) ⁻¹' EventSet S
  have hE_null : volume E_all = 0 := by
    refine measure_iUnion_null (fun k => ?_)
    have hpk : 0 < (p : ℝ) ^ k := pow_pos hp0 k
    rw [volume_preimage_mul_pos hpk]
    have hEv : volume (EventSet S) = 0 := (eventSet_countable S hconv).measure_zero volume
    simp [hEv]
  -- Step 1: volume (⋂ m, ⋃ k ≥ m, U_bad k) = 0
  have hlimsup_zero : volume (⋂ m : ℕ, ⋃ k ≥ m, U_bad k) = 0 := by
    refine le_antisymm ?_ bot_le
    refine le_of_forall_pos_le_add ?_
    intro η hη
    rw [zero_add]
    have hη_real : 0 < η.toReal ∨ η = ⊤ := by
      rcases eq_or_ne η ⊤ with rfl | hne
      · exact Or.inr rfl
      · exact Or.inl (ENNReal.toReal_pos (ne_of_gt hη) hne)
    rcases hη_real with hηpos | rfl
    · obtain ⟨K, X₀, hKX⟩ := tight_on_Icc_mul htight p hp η.toReal hηpos
      -- Pick k₁ with X₀ ≤ p^k₁
      obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, X₀ ≤ (p : ℝ) ^ k₁ := by
        have ht : Tendsto (fun k : ℕ => (p : ℝ) ^ k) atTop atTop :=
          tendsto_pow_atTop_atTop_of_one_lt hpR
        exact (ht.eventually_ge_atTop X₀).exists
      -- Define A k := {u ∈ [1, p] \ E_all | K < T (p^k * u)}
      let A : ℕ → Set ℝ := fun k =>
        {u : ℝ | u ∈ Set.Icc (1 : ℝ) (p : ℝ) ∧ u ∉ E_all ∧ K < T ((p : ℝ) ^ k * u)}
      -- A is monotone in k!
      have hA_mono : Monotone A := by
        intro j k hjk u ⟨huI, huE, huK⟩
        refine ⟨huI, huE, ?_⟩
        have hstep : ∀ n : ℕ, T ((p : ℝ) ^ n * u) ≤ T ((p : ℝ) ^ (n + 1) * u) := by
          intro n
          have hreg : IsRegular S ((p : ℝ) ^ (n + 1) * u) := by
            refine ⟨mul_pos (pow_pos hp0 _) (lt_of_lt_of_le zero_lt_one huI.1), ?_⟩
            intro hmem
            exact huE (Set.mem_iUnion.mpr ⟨n + 1, hmem⟩)
          have hm := hmono ((p : ℝ) ^ (n + 1) * u) hreg
          have heq : (p : ℝ) ^ (n + 1) * u / (p : ℝ) = (p : ℝ) ^ n * u := by
            rw [pow_succ]
            field_simp [ne_of_gt hp0]
          rwa [heq] at hm
        have hle : T ((p : ℝ) ^ j * u) ≤ T ((p : ℝ) ^ k * u) := by
          induction hjk with
          | refl => exact le_rfl
          | step _ ih => exact le_trans ih (hstep _)
        exact lt_of_lt_of_le huK hle
      -- Every u ∈ (⋂ m, ⋃ k ≥ m, U_bad k) \ E_all belongs to ⋃ k, A k
      have hsub : (⋂ m : ℕ, ⋃ k ≥ m, U_bad k) \ E_all ⊆ ⋃ k : ℕ, A (k₁ + k) := by
        intro u ⟨hu_inf, huE⟩
        have huI : u ∈ Set.Icc (1 : ℝ) (p : ℝ) := by
          have := Set.mem_iInter.mp hu_inf 0
          rw [Set.mem_iUnion₂] at this
          obtain ⟨_, _, hmem⟩ := this
          exact hmem.1
        -- Show by induction on n that ∀ n, ∃ k, n ≤ T (p^k * u)
        have hunb : ∀ n : ℕ, ∃ k : ℕ, n ≤ T ((p : ℝ) ^ k * u) := by
          intro n
          induction n with
          | zero => exact ⟨0, Nat.zero_le _⟩
          | succ n ih =>
            obtain ⟨k0, hk0⟩ := ih
            have hmem := Set.mem_iInter.mp hu_inf (k0 + 1)
            rw [Set.mem_iUnion₂] at hmem
            obtain ⟨k, hk_ge, _, hk_bad⟩ := hmem
            -- k ≥ k0 + 1, so k - 1 ≥ k0
            have hkm1 : k0 ≤ k - 1 := by omega
            have hstep : ∀ r : ℕ, T ((p : ℝ) ^ r * u) ≤ T ((p : ℝ) ^ (r + 1) * u) := by
              intro r
              have hreg : IsRegular S ((p : ℝ) ^ (r + 1) * u) := by
                refine ⟨mul_pos (pow_pos hp0 _) (lt_of_lt_of_le zero_lt_one huI.1), ?_⟩
                intro hm; exact huE (Set.mem_iUnion.mpr ⟨r + 1, hm⟩)
              have hm := hmono ((p : ℝ) ^ (r + 1) * u) hreg
              have heq : (p : ℝ) ^ (r + 1) * u / (p : ℝ) = (p : ℝ) ^ r * u := by
                rw [pow_succ]; field_simp [ne_of_gt hp0]
              rwa [heq] at hm
            have hle1 : T ((p : ℝ) ^ k0 * u) ≤ T ((p : ℝ) ^ (k - 1) * u) := by
              have hmono_T : ∀ a b : ℕ, a ≤ b → T ((p : ℝ) ^ a * u) ≤ T ((p : ℝ) ^ b * u) := by
                intro a b hab
                induction hab with
                | refl => exact le_rfl
                | step _ ih' => exact le_trans ih' (hstep _)
              exact hmono_T k0 (k - 1) hkm1
            have hk_eq : (p : ℝ) ^ k * u / (p : ℝ) = (p : ℝ) ^ (k - 1) * u := by
              have hkpos : 1 ≤ k := by omega
              conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
              field_simp [ne_of_gt hp0]
            have hstrict : T ((p : ℝ) ^ (k - 1) * u) < T ((p : ℝ) ^ k * u) := by
              rw [← hk_eq]; exact hk_bad.2
            exact ⟨k, by omega⟩
        obtain ⟨k, hk⟩ := hunb (K + 1)
        refine Set.mem_iUnion.mpr ⟨k, ?_⟩
        exact hA_mono (Nat.le_add_left k k₁) ⟨huI, huE, by omega⟩
      -- Bound volume (A (k₁ + k)) ≤ ENNReal.ofReal η.toReal = η
      have hA_bound : ∀ k : ℕ, volume (A (k₁ + k)) ≤ η := by
        intro k
        have hpk : 0 < (p : ℝ) ^ (k₁ + k) := pow_pos hp0 _
        have hsubA : A (k₁ + k) ⊆ (fun u : ℝ => (p : ℝ) ^ (k₁ + k) * u) ⁻¹'
            {a : ℝ | a ∈ Set.Icc ((p : ℝ) ^ (k₁ + k)) ((p : ℝ) * (p : ℝ) ^ (k₁ + k)) ∧ K < T a} := by
          intro u ⟨huI, _, huK⟩
          refine ⟨⟨?_, ?_⟩, huK⟩
          · simpa [mul_one] using mul_le_mul_of_nonneg_left huI.1 hpk.le
          · rw [mul_comm (p : ℝ)]
            exact mul_le_mul_of_nonneg_left huI.2 hpk.le
        calc volume (A (k₁ + k))
            ≤ volume ((fun u : ℝ => (p : ℝ) ^ (k₁ + k) * u) ⁻¹'
                {a : ℝ | a ∈ Set.Icc ((p : ℝ) ^ (k₁ + k)) ((p : ℝ) * (p : ℝ) ^ (k₁ + k)) ∧ K < T a}) :=
              measure_mono hsubA
          _ = ENNReal.ofReal ((p : ℝ) ^ (k₁ + k))⁻¹ *
                volume {a : ℝ | a ∈ Set.Icc ((p : ℝ) ^ (k₁ + k)) ((p : ℝ) * (p : ℝ) ^ (k₁ + k)) ∧ K < T a} :=
              volume_preimage_mul_pos hpk _
          _ ≤ ENNReal.ofReal ((p : ℝ) ^ (k₁ + k))⁻¹ *
                ENNReal.ofReal (η.toReal * (p : ℝ) ^ (k₁ + k)) := by
              gcongr
              have hXge : X₀ ≤ (p : ℝ) ^ (k₁ + k) :=
                le_trans hk₁ (pow_le_pow_right₀ hpR.le (Nat.le_add_right k₁ k))
              exact hKX ((p : ℝ) ^ (k₁ + k)) hXge
          _ = ENNReal.ofReal (((p : ℝ) ^ (k₁ + k))⁻¹ * (η.toReal * (p : ℝ) ^ (k₁ + k))) := by
              rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hpk.le)]
          _ = ENNReal.ofReal η.toReal := by
              congr 1; field_simp [ne_of_gt hpk]
          _ ≤ η := ENNReal.ofReal_toReal_le
      have hdiff : volume (⋂ m : ℕ, ⋃ k ≥ m, U_bad k) ≤
          volume ((⋂ m : ℕ, ⋃ k ≥ m, U_bad k) \ E_all) + volume E_all := by
        calc volume (⋂ m : ℕ, ⋃ k ≥ m, U_bad k)
            ≤ volume (((⋂ m : ℕ, ⋃ k ≥ m, U_bad k) \ E_all) ∪ E_all) :=
              measure_mono (fun x hx => by by_cases h : x ∈ E_all <;> simp [hx, h])
          _ ≤ volume ((⋂ m : ℕ, ⋃ k ≥ m, U_bad k) \ E_all) + volume E_all :=
              measure_union_le _ _
      rw [hE_null, add_zero] at hdiff
      refine le_trans hdiff (le_trans (measure_mono hsub) ?_)
      have hmono' : Monotone (fun k : ℕ => A (k₁ + k)) :=
        fun i j hij => hA_mono (Nat.add_le_add_left hij k₁)
      rw [hmono'.measure_iUnion]
      exact iSup_le hA_bound
    · exact le_top
  -- Step 2: volume (U_bad k) → 0 as k → ∞ via continuity from above on [1, p]
  have hU_meas : ∀ k : ℕ, MeasurableSet (U_bad k) := by
    intro k
    have hopen : IsOpen BadCut := isOpen_badCut S hconv T p hp hconst
    exact measurableSet_Icc.inter (hopen.measurableSet.preimage (measurable_const.mul measurable_id))
  have hB_tendsto : Tendsto (fun m : ℕ => volume (⋃ k ≥ m, U_bad k)) atTop (𝓝 0) := by
    rw [← hlimsup_zero]
    refine tendsto_measure_iInter_atTop (fun m => ?_) ?_ ?_
    · exact (MeasurableSet.iUnion (fun k => MeasurableSet.iUnion (fun _ => hU_meas k))).nullMeasurableSet
    · intro i j hij
      refine Set.iUnion_mono' (fun k => ⟨k, Set.iUnion_subset (fun hk => Set.subset_iUnion_of_subset (le_trans hij hk) Subset.rfl)⟩)
    · refine ⟨0, ne_of_lt ?_⟩
      refine lt_of_le_of_lt (measure_mono (t := Set.Icc (1 : ℝ) (p : ℝ)) ?_) ?_
      · intro u hu
        rw [Set.mem_iUnion₂] at hu
        obtain ⟨_, _, h1, _⟩ := hu
        exact h1
      · rw [Real.volume_Icc]
        exact ENNReal.ofReal_lt_top
  -- Step 3: Geometric summation gives volume (BadCut ∩ Ioc 0 (2X)) ≤ ε * X for large X
  intro ε hε
  let δ : ℝ := ε * ((p : ℝ) - 1) / (4 * (p : ℝ))
  have hδ : 0 < δ := by
    have : 0 < (p : ℝ) - 1 := sub_pos.mpr hpR
    positivity
  have hev := hB_tendsto.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨k₀, hk₀⟩ := hev
  have hU_small : ∀ k ≥ k₀, volume (U_bad k) ≤ ENNReal.ofReal δ := by
    intro k hk
    refine le_trans (measure_mono ?_) (le_of_lt (hk₀ k hk))
    exact Set.subset_iUnion₂_of_subset k le_rfl Subset.rfl
  -- Choose X₀ large enough
  refine ⟨max ((p : ℝ) ^ k₀) (2 * (p : ℝ) ^ k₀ / ε), ?_⟩
  intro X hX
  have hX_pos : 0 < X := lt_of_lt_of_le (pow_pos hp0 k₀) (le_trans (le_max_left _ _) hX)
  have hpk0_le : (p : ℝ) ^ k₀ ≤ 2 * X := by
    have := le_trans (le_max_left _ _) hX
    linarith
  have hpk0_eps : (p : ℝ) ^ k₀ ≤ (ε / 2) * X := by
    have h1 := le_trans (le_max_right _ _) hX
    have h2 : 2 * (p : ℝ) ^ k₀ ≤ X * ε := (div_le_iff₀ hε).mp h1
    linarith
  -- Find K ≥ k₀ with 2 * X ≤ p ^ (K + 1) and p ^ K ≤ 2 * X
  obtain ⟨K, hK_ge, hK_le, hK_gt⟩ :
      ∃ K : ℕ, k₀ ≤ K ∧ (p : ℝ) ^ K ≤ 2 * X ∧ 2 * X < (p : ℝ) ^ (K + 1) := by
    have hex : ∃ n : ℕ, 2 * X < (p : ℝ) ^ n :=
      (tendsto_pow_atTop_atTop_of_one_lt hpR).eventually_gt_atTop (2 * X) |>.exists
    classical
    let N := Nat.find hex
    have hN_gt : 2 * X < (p : ℝ) ^ N := Nat.find_spec hex
    have hN_pos : 1 ≤ N := by
      by_contra h0
      have hN0 : N = 0 := by omega
      rw [hN0, pow_zero] at hN_gt
      have h1 : (1 : ℝ) ≤ (p : ℝ) ^ k₀ := one_le_pow₀ hpR.le
      linarith
    refine ⟨N - 1, ?_, ?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      have hN_le : N ≤ k₀ := by omega
      have : (p : ℝ) ^ N ≤ (p : ℝ) ^ k₀ := pow_le_pow_right₀ hpR.le hN_le
      linarith
    · have hmin := Nat.find_min hex (show N - 1 < N by omega)
      push Not at hmin
      exact hmin
    · rwa [show N - 1 + 1 = N by omega]
  -- Cover BadCut ∩ Ioc 0 (2X) by Ioc 0 (p^k₀) ∪ ⋃_{k = k₀}^{K} (BadCut ∩ Icc (p^k) (p^{k+1}))
  have hcov : BadCut ∩ Set.Ioc 0 (2 * X) ⊆
      Set.Ioc 0 ((p : ℝ) ^ k₀) ∪
      ⋃ k ∈ Finset.Icc k₀ K, (BadCut ∩ Set.Icc ((p : ℝ) ^ k) ((p : ℝ) ^ (k + 1))) := by
    intro a ⟨ha_bad, ha0, ha2X⟩
    by_cases hle : a ≤ (p : ℝ) ^ k₀
    · exact Or.inl ⟨ha0, hle⟩
    · push Not at hle
      refine Or.inr ?_
      rw [Set.mem_iUnion₂]
      -- Find largest k with p^k ≤ a
      have hex : ∃ n : ℕ, a < (p : ℝ) ^ n := ⟨K + 1, lt_of_le_of_lt ha2X hK_gt⟩
      classical
      let m := Nat.find hex
      have hm_gt : a < (p : ℝ) ^ m := Nat.find_spec hex
      have hm_gt_k0 : k₀ < m := by
        by_contra hmk
        push Not at hmk
        have := pow_le_pow_right₀ hpR.le hmk
        linarith
      have hm_le : m ≤ K + 1 := Nat.find_min' hex (lt_of_le_of_lt ha2X hK_gt)
      refine ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ha_bad, ?_, ?_⟩
      · have := Nat.find_min hex (show m - 1 < m by omega)
        push Not at this
        exact this
      · rw [show m - 1 + 1 = m by omega]
        exact hm_gt.le
  -- Bound each shell BadCut ∩ Icc (p^k) (p^{k+1}) by p^k * δ
  have hshell : ∀ k ∈ Finset.Icc k₀ K,
      volume (BadCut ∩ Set.Icc ((p : ℝ) ^ k) ((p : ℝ) ^ (k + 1))) ≤
        ENNReal.ofReal (δ * (p : ℝ) ^ k) := by
    intro k hk
    have hk_ge : k₀ ≤ k := (Finset.mem_Icc.mp hk).1
    have hpk : 0 < (p : ℝ) ^ k := pow_pos hp0 k
    have hpre : (fun u : ℝ => (p : ℝ) ^ k * u) ⁻¹'
        (BadCut ∩ Set.Icc ((p : ℝ) ^ k) ((p : ℝ) ^ (k + 1))) ⊆ U_bad k := by
      intro u ⟨hu_bad, hu1, hu2⟩
      refine ⟨⟨?_, ?_⟩, hu_bad⟩
      · nlinarith
      · rw [pow_succ] at hu2
        nlinarith
    have hvol := volume_preimage_mul_pos hpk (BadCut ∩ Set.Icc ((p : ℝ) ^ k) ((p : ℝ) ^ (k + 1)))
    have h1 : ENNReal.ofReal ((p : ℝ) ^ k)⁻¹ *
        volume (BadCut ∩ Set.Icc ((p : ℝ) ^ k) ((p : ℝ) ^ (k + 1))) ≤ ENNReal.ofReal δ := by
      rw [← hvol]
      exact le_trans (measure_mono hpre) (hU_small k hk_ge)
    have h2 : ENNReal.ofReal ((p : ℝ) ^ k) * (ENNReal.ofReal ((p : ℝ) ^ k)⁻¹ *
        volume (BadCut ∩ Set.Icc ((p : ℝ) ^ k) ((p : ℝ) ^ (k + 1)))) ≤
        ENNReal.ofReal ((p : ℝ) ^ k) * ENNReal.ofReal δ := by gcongr
    rw [← mul_assoc, ← ENNReal.ofReal_mul hpk.le, mul_inv_cancel₀ (ne_of_gt hpk),
      ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul hpk.le, mul_comm ((p : ℝ) ^ k) δ] at h2
    exact h2
  calc volume (BadCut ∩ Set.Ioc 0 (2 * X))
      ≤ volume (Set.Ioc 0 ((p : ℝ) ^ k₀)) +
          volume (⋃ k ∈ Finset.Icc k₀ K,
            (BadCut ∩ Set.Icc ((p : ℝ) ^ k) ((p : ℝ) ^ (k + 1)))) :=
        le_trans (measure_mono hcov) (measure_union_le _ _)
    _ ≤ ENNReal.ofReal ((p : ℝ) ^ k₀) +
          ∑ k ∈ Finset.Icc k₀ K, ENNReal.ofReal (δ * (p : ℝ) ^ k) := by
        refine add_le_add ?_ (le_trans (measure_biUnion_finset_le _ _) (Finset.sum_le_sum hshell))
        simp [Real.volume_Ioc]
    _ = ENNReal.ofReal ((p : ℝ) ^ k₀ + ∑ k ∈ Finset.Icc k₀ K, δ * (p : ℝ) ^ k) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity),
          ← ENNReal.ofReal_add (pow_nonneg hp0.le k₀)
            (Finset.sum_nonneg (fun k _ => by positivity))]
    _ ≤ ENNReal.ofReal (ε * X) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hsum_le : ∑ k ∈ Finset.Icc k₀ K, δ * (p : ℝ) ^ k ≤
            δ * ((p : ℝ) ^ (K + 1) / ((p : ℝ) - 1)) := by
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ hδ.le
          have hsub_fin : Finset.Icc k₀ K ⊆ Finset.range (K + 1) := by
            intro k hk; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
          calc ∑ k ∈ Finset.Icc k₀ K, (p : ℝ) ^ k
              ≤ ∑ k ∈ Finset.range (K + 1), (p : ℝ) ^ k :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_fin (fun _ _ _ => pow_nonneg hp0.le _)
            _ = ((p : ℝ) ^ (K + 1) - 1) / ((p : ℝ) - 1) := geom_sum_eq (ne_of_gt hpR) (K + 1)
            _ ≤ (p : ℝ) ^ (K + 1) / ((p : ℝ) - 1) := by
                refine div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hpR).le
        have hgeom_bound : δ * ((p : ℝ) ^ (K + 1) / ((p : ℝ) - 1)) ≤ (ε / 2) * X := by
          have hpK1 : (p : ℝ) ^ (K + 1) ≤ 2 * (p : ℝ) * X := by
            rw [pow_succ]; nlinarith
          have hp1pos : 0 < (p : ℝ) - 1 := sub_pos.mpr hpR
          calc δ * ((p : ℝ) ^ (K + 1) / ((p : ℝ) - 1))
              ≤ δ * (2 * (p : ℝ) * X / ((p : ℝ) - 1)) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpK1 hp1pos.le) hδ.le
            _ = (ε / 2) * X := by
                dsimp only [δ]
                field_simp [ne_of_gt hp1pos, ne_of_gt hp0]
                ring
        linarith

end MeasureStabilization

section ShortGapDensity

/-- Elementary block-pigeonhole upper density bound for irrational multiples:
if `α = ℓ₁ / ℓ₂` is irrational, for any `N ≥ 1` there is `δ₀ > 0` such that for all `δ < δ₀`
and all `M`, at most `M / N + 1` integers `m ∈ [1, M]` satisfy `∃ n : ℤ, |m * α - n| < δ`. -/
lemma irrational_near_int_block_bound {α : ℝ} (hirr : Irrational α) (N : ℕ) (hN : 1 ≤ N) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (M : ℕ),
      open Classical in
      ((Finset.Icc 1 M).filter (fun m : ℕ => ∃ n : ℤ, |(m : ℝ) * α - (n : ℝ)| < δ₀)).card ≤
        M / N + 1 := by
  classical
  by_cases hN1 : N = 1
  · subst hN1
    refine ⟨1, one_pos, fun M => ?_⟩
    calc ((Finset.Icc 1 M).filter _).card
        ≤ (Finset.Icc 1 M).card := Finset.card_filter_le _ _
      _ = M := by simp
      _ ≤ M / 1 + 1 := by omega
  · have hN2 : 2 ≤ N := by omega
    have hne : (Finset.Ico 1 N).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    let d : ℕ → ℝ := fun r => |(r : ℝ) * α - (round ((r : ℝ) * α) : ℝ)|
    have hd_pos : ∀ r ∈ Finset.Ico 1 N, 0 < d r := by
      intro r hr
      have hr0 : r ≠ 0 := by
        have := (Finset.mem_Ico.mp hr).1; omega
      refine abs_pos.mpr (sub_ne_zero.mpr ?_)
      intro heq
      apply hirr
      refine ⟨(round ((r : ℝ) * α) : ℚ) / (r : ℚ), ?_⟩
      push_cast
      have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr0
      rw [div_eq_iff hrR]
      simpa [mul_comm] using heq.symm
    let η := (Finset.Ico 1 N).inf' hne d
    have hη_pos : 0 < η := (Finset.lt_inf'_iff hne).mpr hd_pos
    refine ⟨η / 2, half_pos hη_pos, ?_⟩
    intro M
    let S_good := (Finset.Icc 1 M).filter
      (fun m : ℕ => ∃ n : ℤ, |(m : ℝ) * α - (n : ℝ)| < η / 2)
    -- Map m ↦ m / N : injective on S_good, landing in Finset.range (M / N + 1)
    have hinj : Set.InjOn (fun m : ℕ => m / N) (S_good : Set ℕ) := by
      intro m₁ hm₁ m₂ hm₂ hdiv
      dsimp only at hdiv
      by_contra hne_m
      wlog hlt : m₁ < m₂ generalizing m₁ m₂
      · exact this hm₂ hm₁ hdiv.symm (Ne.symm hne_m) (by omega)
      have hdiff_lt : m₂ - m₁ < N := by
        have h1 := Nat.div_add_mod m₁ N
        have h2 := Nat.div_add_mod m₂ N
        have hmod1 : m₁ % N < N := Nat.mod_lt m₁ (by omega)
        have hmod2 : m₂ % N < N := Nat.mod_lt m₂ (by omega)
        rw [hdiv] at h1
        omega
      have hdiff_mem : m₂ - m₁ ∈ Finset.Ico 1 N :=
        Finset.mem_Ico.mpr ⟨by omega, hdiff_lt⟩
      obtain ⟨n₁, hn₁⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hm₁)).2
      obtain ⟨n₂, hn₂⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hm₂)).2
      have hsub_lt : |((m₂ - m₁ : ℕ) : ℝ) * α - ((n₂ - n₁ : ℤ) : ℝ)| < η := by
        have hcast : ((m₂ - m₁ : ℕ) : ℝ) * α - ((n₂ - n₁ : ℤ) : ℝ) =
            ((m₂ : ℝ) * α - (n₂ : ℝ)) - ((m₁ : ℝ) * α - (n₁ : ℝ)) := by
          rw [Nat.cast_sub (le_of_lt hlt), Int.cast_sub]
          ring
        rw [hcast]
        calc |((m₂ : ℝ) * α - (n₂ : ℝ)) - ((m₁ : ℝ) * α - (n₁ : ℝ))|
            ≤ |(m₂ : ℝ) * α - (n₂ : ℝ)| + |(m₁ : ℝ) * α - (n₁ : ℝ)| := abs_sub _ _
          _ < η / 2 + η / 2 := add_lt_add hn₂ hn₁
          _ = η := add_halves η
      have hround_le : d (m₂ - m₁) ≤ |((m₂ - m₁ : ℕ) : ℝ) * α - ((n₂ - n₁ : ℤ) : ℝ)| := by
        dsimp only [d]
        set y : ℝ := ((m₂ - m₁ : ℕ) : ℝ) * α
        set k : ℤ := n₂ - n₁
        by_cases hkeq : k = round y
        · rw [hkeq]
        · have h1 : (1 : ℝ) ≤ |(k : ℝ) - (round y : ℝ)| := by
            have : (1 : ℤ) ≤ |k - round y| := Int.one_le_abs (sub_ne_zero.mpr hkeq)
            exact_mod_cast this
          have htri : |(k : ℝ) - (round y : ℝ)| ≤ |y - (k : ℝ)| + |y - (round y : ℝ)| := by
            have : (k : ℝ) - (round y : ℝ) = (y - (round y : ℝ)) - (y - (k : ℝ)) := by ring
            rw [this]
            calc |(y - (round y : ℝ)) - (y - (k : ℝ))|
                ≤ |y - (round y : ℝ)| + |y - (k : ℝ)| := abs_sub _ _
              _ = |y - (k : ℝ)| + |y - (round y : ℝ)| := add_comm _ _
          have hhalf : |y - (round y : ℝ)| ≤ 1 / 2 := abs_sub_round y
          linarith
      have hη_le : η ≤ d (m₂ - m₁) := Finset.inf'_le d hdiff_mem
      linarith
    have hmaps : Set.MapsTo (fun m : ℕ => m / N) (S_good : Set ℕ)
        (Finset.range (M / N + 1) : Set ℕ) := by
      intro m hm
      have hmM : m ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hm)).1).2
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hmM)))
    calc S_good.card
        = (S_good.image (fun m : ℕ => m / N)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (M / N + 1)).card := by
          refine Finset.card_le_card ?_
          intro k hk
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
          exact Finset.mem_coe.mp (hmaps hm)
      _ = M / N + 1 := Finset.card_range _

/-- For a commensurable pair `(ℓ₁, ℓ₂)`, distinct multiples have a positive minimum spacing. -/
lemma commensurable_min_spacing {ℓ₁ ℓ₂ : ℝ} (h1 : 0 < ℓ₁) (h2 : 0 < ℓ₂)
    (hcomm : ¬ Irrational (ℓ₁ / ℓ₂)) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (m n : ℕ), (m : ℝ) * ℓ₁ ≠ (n : ℝ) * ℓ₂ →
      δ₀ ≤ |(m : ℝ) * ℓ₁ - (n : ℝ) * ℓ₂| := by
  rw [Irrational, not_not] at hcomm
  obtain ⟨q, hq⟩ := hcomm
  have hq_pos : 0 < q := by
    have : (0 : ℝ) < (q : ℝ) := by rw [hq]; exact div_pos h1 h2
    exact_mod_cast this
  have hden_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
  refine ⟨ℓ₂ / (q.den : ℝ), div_pos h2 hden_pos, ?_⟩
  intro m n hne
  have hmul : ℓ₁ = ((q.num : ℝ) / (q.den : ℝ)) * ℓ₂ := by
    have hq' : (q.num : ℝ) / (q.den : ℝ) = ℓ₁ / ℓ₂ := by
      simpa [Rat.cast_def] using hq
    rw [hq', div_mul_cancel₀ _ (ne_of_gt h2)]
  let k : ℤ := (m : ℤ) * q.num - (n : ℤ) * (q.den : ℤ)
  have hk_ne : k ≠ 0 := by
    intro hk0
    apply hne
    have h1' : (m : ℝ) * (q.num : ℝ) = (n : ℝ) * (q.den : ℝ) := by
      have : (k : ℝ) = 0 := by exact_mod_cast hk0
      dsimp only [k] at this
      push_cast at this
      linarith
    rw [hmul]
    field_simp [ne_of_gt hden_pos]
    linarith
  have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
    exact_mod_cast h1
  have hdiff : (m : ℝ) * ℓ₁ - (n : ℝ) * ℓ₂ = (k : ℝ) * (ℓ₂ / (q.den : ℝ)) := by
    rw [hmul]
    dsimp only [k]
    push_cast
    field_simp [ne_of_gt hden_pos]
  rw [hdiff, abs_mul, abs_of_pos (div_pos h2 hden_pos)]
  nlinarith [div_pos h2 hden_pos]

/-- Counting distinct events `c ≤ X` that adjoin an adjacent event within distance `< δ`
(or lie within `< δ` of `0`): the upper density tends to `0` as `δ ↓ 0`. -/
lemma short_gap_events_small {ι : Type*} (S : PrimeSpectrum ι)
    (hconv : ReciprocalSumConverges S) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      let ShortEvents := {c : ℝ | c ∈ EventSet S ∧ c ≤ X ∧
        (c < δ ∨ ∃ c' ∈ EventSet S, c' ≠ c ∧ |c' - c| < δ ∧
          ∀ z ∈ Set.Ioo (min c c') (max c c'), z ∉ EventSet S)}
      ShortEvents.Finite ∧ (Set.ncard ShortEvents : ℝ) ≤ ε * X := by
  classical
  intro ε hε
  -- Step 1: Choose finite head K so that 8 * S_K < ε / 3
  obtain ⟨K, hK⟩ := exists_head_tailRecipSum_lt S hconv (by positivity : 0 < ε / 24)
  -- Step 2: Choose block size N large enough that ∑_{i ∈ K} (K.card / (N * ℓ_i)) < ε / 6
  let headWeight : ℝ := ∑ i ∈ K, (K.card : ℝ) / S.ℓ i
  have hhw_nonneg : 0 ≤ headWeight :=
    Finset.sum_nonneg (fun i _ => div_nonneg (Nat.cast_nonneg _) (S.pos i).le)
  obtain ⟨N, hN1, hN_bound⟩ : ∃ N : ℕ, 1 ≤ N ∧ headWeight / (N : ℝ) < ε / 12 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (12 * headWeight / ε)
    refine ⟨max N 1, le_max_right _ _, ?_⟩
    have hNR : (0 : ℝ) < ((max N 1 : ℕ) : ℝ) := by positivity
    have hNgt : 12 * headWeight / ε < ((max N 1 : ℕ) : ℝ) :=
      lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
    rw [div_lt_iff₀ hNR]
    have := (div_lt_iff₀ hε).mp hNgt
    linarith
  -- Step 3: For each pair (i, j) ∈ K × K, pick δ_{i,j} > 0
  have hpair_delta : ∀ p : ι × ι, ∃ δp : ℝ, 0 < δp ∧
      (∀ X : ℝ, 0 ≤ X →
        (¬ Irrational (S.ℓ p.1 / S.ℓ p.2) →
          ∀ m n : ℕ, (m : ℝ) * S.ℓ p.1 ≠ (n : ℝ) * S.ℓ p.2 →
            δp ≤ |(m : ℝ) * S.ℓ p.1 - (n : ℝ) * S.ℓ p.2|) ∧
        (Irrational (S.ℓ p.1 / S.ℓ p.2) →
          ∀ M : ℕ, ((Finset.Icc 1 M).filter (fun m : ℕ =>
            ∃ n : ℕ, |(m : ℝ) * S.ℓ p.1 - (n : ℝ) * S.ℓ p.2| < δp)).card ≤ M / N + 1)) := by
    intro ⟨i, j⟩
    by_cases hirr : Irrational (S.ℓ i / S.ℓ j)
    · obtain ⟨δ₀, hδ₀, hblk⟩ := irrational_near_int_block_bound hirr N hN1
      refine ⟨δ₀ * S.ℓ j, mul_pos hδ₀ (S.pos j), fun X _ => ⟨fun h => absurd hirr h, fun _ M => ?_⟩⟩
      refine le_trans (Finset.card_le_card ?_) (hblk M)
      intro m hm
      rw [Finset.mem_filter] at hm ⊢
      refine ⟨hm.1, ?_⟩
      obtain ⟨n, hn⟩ := hm.2
      refine ⟨(n : ℤ), ?_⟩
      have hlj : 0 < S.ℓ j := S.pos j
      have h1 : |(m : ℝ) * (S.ℓ i / S.ℓ j) - (n : ℝ)| * S.ℓ j =
          |(m : ℝ) * S.ℓ i - (n : ℝ) * S.ℓ j| := by
        rw [← abs_of_pos hlj, ← abs_mul, abs_of_pos hlj]
        congr 1; field_simp [ne_of_gt hlj]
      have h2 : |(m : ℝ) * (S.ℓ i / S.ℓ j) - (n : ℝ)| * S.ℓ j < δ₀ * S.ℓ j := by
        rw [h1]; exact hn
      exact lt_of_mul_lt_mul_right h2 hlj.le
    · obtain ⟨δ₀, hδ₀, hsp⟩ := commensurable_min_spacing (S.pos i) (S.pos j) hirr
      exact ⟨δ₀, hδ₀, fun X _ => ⟨fun _ => hsp, fun h => absurd h hirr⟩⟩
  choose δp hδp_pos hδp_prop using hpair_delta
  -- Take δ = min(1, min_{(i,j) ∈ K × K} δp (i, j))
  obtain ⟨δ, hδ_pos, hδ_le1, hδ_pairs⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ i ∈ K, ∀ j ∈ K, δ ≤ δp (i, j) := by
    by_cases hKe : (K ×ˢ K).Nonempty
    · let m := (K ×ˢ K).inf' hKe δp
      have hm : 0 < m := (Finset.lt_inf'_iff hKe).mpr (fun q _ => hδp_pos q)
      refine ⟨min 1 m, lt_min one_pos hm, min_le_left _ _, fun i hi j hj => ?_⟩
      exact le_trans (min_le_right _ _) (Finset.inf'_le δp (Finset.mem_product.mpr ⟨hi, hj⟩))
    · rw [Finset.not_nonempty_iff_eq_empty] at hKe
      refine ⟨1, one_pos, le_rfl, fun i hi j hj => ?_⟩
      have : (i, j) ∈ K ×ˢ K := Finset.mem_product.mpr ⟨hi, hj⟩
      rw [hKe] at this; exact absurd this (Finset.notMem_empty _)
  -- Choose X₀ large enough so constant terms + δ are negligible
  let C_const : ℝ := 1 + 4 * tailRecipSum S K + 2 * (K.card : ℝ) ^ 2 +
    2 * headWeight / (N : ℝ)
  refine ⟨δ, hδ_pos, max 1 (3 * C_const / ε), ?_⟩
  intro X hX
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hX
  have hX0 : 0 ≤ X := by linarith
  have hFinAll : (EventSet S ∩ Set.Iic (X + δ)).Finite := eventSet_Iic_finite S hconv (X + δ)
  let ShortEvents := {c : ℝ | c ∈ EventSet S ∧ c ≤ X ∧
    (c < δ ∨ ∃ c' ∈ EventSet S, c' ≠ c ∧ |c' - c| < δ ∧
      ∀ z ∈ Set.Ioo (min c c') (max c c'), z ∉ EventSet S)}
  have hShortFin : ShortEvents.Finite := by
    refine (eventSet_Iic_finite S hconv X).subset ?_
    intro c hc; exact ⟨hc.1, hc.2.1⟩
  refine ⟨hShortFin, ?_⟩
  -- Count the first event once. Each discarded tail event up to X + δ accounts for itself
  -- and at most one immediate neighbor on each side. All other short pairs come from the finite head K.
  let TailEv : Set ℝ := (fun q : ι × ℕ => (q.2 : ℝ) * S.ℓ q.1) '' TailLabelSetUpTo S K (X + δ)
  have hTailLab := tail_label_bound_aux S hconv K (X + δ) (by linarith)
  have hTailEvFin : TailEv.Finite := hTailLab.1.image _
  have hTailEvCard : (Set.ncard TailEv : ℝ) ≤ (X + δ) * tailRecipSum S K := by
    have h1 : Set.ncard TailEv ≤ Set.ncard (TailLabelSetUpTo S K (X + δ)) :=
      Set.ncard_image_le hTailLab.1
    exact le_trans (by exact_mod_cast h1) hTailLab.2
  -- Define A0 (minimum event), ATail (c ∈ TailEv or immediate neighbor of some t ∈ TailEv), AHead (rest)
  let A0 : Set ℝ := {c ∈ ShortEvents | ∀ c' ∈ EventSet S, c ≤ c'}
  let ATailLeft : Set ℝ := {c ∈ ShortEvents | ∃ t ∈ TailEv, c < t ∧ ∀ z ∈ Set.Ioo c t, z ∉ EventSet S}
  let ATailRight : Set ℝ := {c ∈ ShortEvents | ∃ t ∈ TailEv, t < c ∧ ∀ z ∈ Set.Ioo t c, z ∉ EventSet S}
  let ATailSelf : Set ℝ := ShortEvents ∩ TailEv
  let AHead : Set ℝ := {c ∈ ShortEvents |
    ∃ (i j : ι) (m n : ℕ), i ∈ K ∧ j ∈ K ∧ 1 ≤ m ∧ 1 ≤ n ∧
      (m : ℝ) * S.ℓ i = c ∧ (n : ℝ) * S.ℓ j ≠ c ∧
      |(m : ℝ) * S.ℓ i - (n : ℝ) * S.ℓ j| < δ}
  -- Check ShortEvents ⊆ A0 ∪ ATailSelf ∪ ATailLeft ∪ ATailRight ∪ AHead
  have hdecomp : ShortEvents ⊆ A0 ∪ ATailSelf ∪ ATailLeft ∪ ATailRight ∪ AHead := by
    intro c hc
    by_cases hmin : ∀ c' ∈ EventSet S, c ≤ c'
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hc, hmin⟩)))
    · -- Since c is not the minimum event, we get an adjacent event c' with c' ≠ c, |c' - c| < δ,
      -- and no events strictly between c and c'
      have hadj : ∃ c' ∈ EventSet S, c' ≠ c ∧ |c' - c| < δ ∧
          ∀ z ∈ Set.Ioo (min c c') (max c c'), z ∉ EventSet S := by
        rcases hc.2.2 with hcd | hex
        · -- c < δ and not minimum: take the largest event strictly less than c
          push Not at hmin
          obtain ⟨c₀, hc₀_ev, hc₀_lt⟩ := hmin
          have hfin_lt : (EventSet S ∩ Set.Iio c).Finite :=
            (eventSet_Iic_finite S hconv c).subset (fun x hx => ⟨hx.1, le_of_lt hx.2⟩)
          have hne_lt : hfin_lt.toFinset.Nonempty :=
            ⟨c₀, hfin_lt.mem_toFinset.mpr ⟨hc₀_ev, hc₀_lt⟩⟩
          let c' := hfin_lt.toFinset.max' hne_lt
          have hc'_mem : c' ∈ EventSet S ∧ c' < c :=
            hfin_lt.mem_toFinset.mp (Finset.max'_mem _ hne_lt)
          have hc'_pos : 0 < c' := by
            rcases hc'_mem.1 with ⟨i, m, hm, hcm⟩
            rw [hcm]
            exact mul_pos (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)) (S.pos i)
          refine ⟨c', hc'_mem.1, ne_of_lt hc'_mem.2, ?_, ?_⟩
          · rw [abs_of_neg (sub_neg.mpr hc'_mem.2)]; linarith
          · intro z hz hze
            rw [min_eq_right hc'_mem.2.le, max_eq_left hc'_mem.2.le] at hz
            have hz_in : z ∈ hfin_lt.toFinset := hfin_lt.mem_toFinset.mpr ⟨hze, hz.2⟩
            have hle := Finset.le_max' _ z hz_in
            linarith [hz.1]
        · exact hex
      obtain ⟨c', hc'_ev, hc'_ne, hc'_dist, hc'_gap⟩ := hadj
      have hc'_le : c' ≤ X + δ := by
        have := (abs_lt.mp hc'_dist).2
        linarith [hc.2.1]
      -- Check if c ∈ TailEv
      by_cases hc_tail : c ∈ TailEv
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hc, hc_tail⟩)))
      · by_cases hc'_tail : c' ∈ TailEv
        · rcases lt_or_gt_of_ne hc'_ne with hlt | hgt
          · refine Or.inl (Or.inr ⟨hc, c', hc'_tail, hlt, ?_⟩)
            simpa [min_eq_right hlt.le, max_eq_left hlt.le] using hc'_gap
          · refine Or.inl (Or.inl (Or.inr ⟨hc, c', hc'_tail, hgt, ?_⟩))
            simpa [min_eq_left hgt.le, max_eq_right hgt.le] using hc'_gap
        · -- Neither c nor c' is in TailEv, so both have head labels!
          rcases hc.1 with ⟨i, m, hm, hmc⟩
          rcases hc'_ev with ⟨j, n, hn, hnc'⟩
          have hiK : i ∈ K := by
            by_contra hi
            exact hc_tail ⟨(i, m), ⟨hi, hm, by linarith [hc.2.1]⟩, hmc.symm⟩
          have hjK : j ∈ K := by
            by_contra hj
            exact hc'_tail ⟨(j, n), ⟨hj, hn, by linarith⟩, hnc'.symm⟩
          refine Or.inr ⟨hc, i, j, m, n, hiK, hjK, hm, hn, hmc.symm, ?_, ?_⟩
          · rw [← hnc']; exact hc'_ne
          · rw [← hmc, ← hnc', abs_sub_comm]; exact hc'_dist
  -- Bound each of the 5 pieces!
  have hA0_card : Set.ncard A0 ≤ 1 := by
    have hsub : A0.Subsingleton := by
      intro x hx y hy
      exact le_antisymm (hx.2 y hy.1.1) (hy.2 x hx.1.1)
    rcases A0.eq_empty_or_nonempty with hemp | ⟨a, ha⟩
    · rw [hemp, Set.ncard_empty]; exact Nat.zero_le 1
    · rw [hsub.eq_singleton_of_mem ha, Set.ncard_singleton]
  have hTailSelf_card : Set.ncard ATailSelf ≤ Set.ncard TailEv :=
    Set.ncard_le_ncard Set.inter_subset_right hTailEvFin
  have hTailLeft_card : Set.ncard ATailLeft ≤ Set.ncard TailEv := by
    -- Each c ∈ ATailLeft has a witness t(c) ∈ TailEv; the map c ↦ t(c) is injective!
    have hchoose : ∀ c : ATailLeft, ∃ t ∈ TailEv, c.1 < t ∧ ∀ z ∈ Set.Ioo c.1 t, z ∉ EventSet S :=
      fun c => c.2.2
    choose f hf_mem hf_lt hf_gap using hchoose
    have hinj : Function.Injective f := by
      intro c₁ c₂ heq
      by_contra hne
      have hne1 : c₁.1 ≠ c₂.1 := fun h => hne (Subtype.ext h)
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · exact hf_gap c₁ c₂.1 ⟨hlt, heq ▸ hf_lt c₂⟩ c₂.2.1.1
      · exact hf_gap c₂ c₁.1 ⟨hgt, heq.symm ▸ hf_lt c₁⟩ c₁.2.1.1
    have hfinL : ATailLeft.Finite := hShortFin.subset (fun _ h => h.1)
    have : Finite ATailLeft := hfinL.to_subtype
    have : Finite TailEv := hTailEvFin.to_subtype
    let f' : ATailLeft → TailEv := fun c => ⟨f c, hf_mem c⟩
    have hinj' : Function.Injective f' := fun a b h => hinj (congrArg Subtype.val h)
    simpa [Set.ncard_def] using Nat.card_le_card_of_injective f' hinj'
  have hTailRight_card : Set.ncard ATailRight ≤ Set.ncard TailEv := by
    have hchoose : ∀ c : ATailRight, ∃ t ∈ TailEv, t < c.1 ∧ ∀ z ∈ Set.Ioo t c.1, z ∉ EventSet S :=
      fun c => c.2.2
    choose f hf_mem hf_lt hf_gap using hchoose
    have hinj : Function.Injective f := by
      intro c₁ c₂ heq
      by_contra hne
      have hne1 : c₁.1 ≠ c₂.1 := fun h => hne (Subtype.ext h)
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · exact hf_gap c₂ c₁.1 ⟨heq ▸ hf_lt c₁, hlt⟩ c₁.2.1.1
      · exact hf_gap c₁ c₂.1 ⟨heq.symm ▸ hf_lt c₂, hgt⟩ c₂.2.1.1
    have hfinR : ATailRight.Finite := hShortFin.subset (fun _ h => h.1)
    have : Finite ATailRight := hfinR.to_subtype
    have : Finite TailEv := hTailEvFin.to_subtype
    let f' : ATailRight → TailEv := fun c => ⟨f c, hf_mem c⟩
    have hinj' : Function.Injective f' := fun a b h => hinj (congrArg Subtype.val h)
    simpa [Set.ncard_def] using Nat.card_le_card_of_injective f' hinj'
  -- Bound AHead using the pair bounds!
  have hAHead_card : (Set.ncard AHead : ℝ) ≤
      (X + 1) * (headWeight / (N : ℝ)) + (K.card : ℝ) ^ 2 := by
    -- AHead is covered by ⋃ (i, j) ∈ K × K, image of `m ↦ m * ℓ_i` over good m ≤ ⌊X / ℓ_i⌋
    let pairSet : ι × ι → Finset ℝ := fun p =>
      let M := Nat.floor (X / S.ℓ p.1)
      ((Finset.Icc 1 M).filter (fun m : ℕ =>
        ∃ n : ℕ, (m : ℝ) * S.ℓ p.1 ≠ (n : ℝ) * S.ℓ p.2 ∧
          |(m : ℝ) * S.ℓ p.1 - (n : ℝ) * S.ℓ p.2| < δ)).image
        (fun m : ℕ => (m : ℝ) * S.ℓ p.1)
    have hsubH : AHead ⊆ (((K ×ˢ K).biUnion pairSet : Finset ℝ) : Set ℝ) := by
      intro c ⟨hc, i, j, m, n, hiK, hjK, hm1, _, hmc, hne, hdist⟩
      rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨(i, j), Finset.mem_product.mpr ⟨hiK, hjK⟩, ?_⟩
      rw [Finset.mem_image]
      refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, ?_⟩, n, ?_, hdist⟩, hmc⟩
      · exact Nat.le_floor ((le_div_iff₀ (S.pos i)).mpr (by linarith [hc.2.1]))
      · rw [hmc]; exact Ne.symm hne
    have hcard_le : Set.ncard AHead ≤ ∑ p ∈ K ×ˢ K, (pairSet p).card := by
      calc Set.ncard AHead
          ≤ Set.ncard ((((K ×ˢ K).biUnion pairSet : Finset ℝ) : Set ℝ)) :=
            Set.ncard_le_ncard hsubH (Finset.finite_toSet _)
        _ = ((K ×ˢ K).biUnion pairSet).card := Set.ncard_coe_finset _
        _ ≤ ∑ p ∈ K ×ˢ K, (pairSet p).card := Finset.card_biUnion_le
    have hpair_card : ∀ p ∈ K ×ˢ K,
        ((pairSet p).card : ℝ) ≤ (X / S.ℓ p.1) / (N : ℝ) + 1 := by
      intro ⟨i, j⟩ hp_mem
      have hiK : i ∈ K := (Finset.mem_product.mp hp_mem).1
      have hjK : j ∈ K := (Finset.mem_product.mp hp_mem).2
      have hδle : δ ≤ δp (i, j) := hδ_pairs i hiK j hjK
      have hprop := hδp_prop (i, j) X hX0
      by_cases hirr : Irrational (S.ℓ i / S.ℓ j)
      · have h1 : (pairSet (i, j)).card ≤ Nat.floor (X / S.ℓ i) / N + 1 := by
          refine le_trans Finset.card_image_le ?_
          refine le_trans (Finset.card_le_card ?_) (hprop.2 hirr (Nat.floor (X / S.ℓ i)))
          intro m hm
          rw [Finset.mem_filter] at hm ⊢
          refine ⟨hm.1, ?_⟩
          obtain ⟨n, _, hlt⟩ := hm.2
          exact ⟨n, lt_of_lt_of_le hlt hδle⟩
        calc ((pairSet (i, j)).card : ℝ)
            ≤ ((Nat.floor (X / S.ℓ i) / N + 1 : ℕ) : ℝ) := by exact_mod_cast h1
          _ = ((Nat.floor (X / S.ℓ i) / N : ℕ) : ℝ) + 1 := by push_cast; rfl
          _ ≤ (Nat.floor (X / S.ℓ i) : ℝ) / (N : ℝ) + 1 := by
              gcongr
              exact Nat.cast_div_le
          _ ≤ (X / S.ℓ i) / (N : ℝ) + 1 := by
              gcongr
              exact Nat.floor_le (div_nonneg hX0 (S.pos i).le)
      · -- Commensurable: pairSet (i, j) is EMPTY!
        have hemp : pairSet (i, j) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro c hc
          rw [Finset.mem_image] at hc
          obtain ⟨m, hm, _⟩ := hc
          obtain ⟨n, hne, hlt⟩ := (Finset.mem_filter.mp hm).2
          have hge := hprop.1 hirr m n hne
          linarith
        rw [hemp, Finset.card_empty, Nat.cast_zero]
        have : 0 ≤ (X / S.ℓ i) / (N : ℝ) := div_nonneg (div_nonneg hX0 (S.pos i).le) (Nat.cast_nonneg N)
        linarith
    calc (Set.ncard AHead : ℝ)
        ≤ ((∑ p ∈ K ×ˢ K, (pairSet p).card : ℕ) : ℝ) := by exact_mod_cast hcard_le
      _ = ∑ p ∈ K ×ˢ K, ((pairSet p).card : ℝ) := by push_cast; rfl
      _ ≤ ∑ p ∈ K ×ˢ K, ((X / S.ℓ p.1) / (N : ℝ) + 1) := Finset.sum_le_sum hpair_card
      _ = (∑ p ∈ K ×ˢ K, (X / S.ℓ p.1) / (N : ℝ)) + (K.card : ℝ) ^ 2 := by
          rw [Finset.sum_add_distrib]
          simp [Finset.card_product, sq]
      _ = X * (headWeight / (N : ℝ)) + (K.card : ℝ) ^ 2 := by
          congr 1
          rw [Finset.sum_product]
          dsimp only [headWeight]
          have h1 : ∀ i ∈ K, ∑ _j ∈ K, (X / S.ℓ i) / (N : ℝ) =
              X * ((K.card : ℝ) / S.ℓ i) / (N : ℝ) := by
            intro i _
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
          rw [Finset.sum_congr rfl h1, ← Finset.sum_div, ← Finset.mul_sum]
          ring
      _ ≤ (X + 1) * (headWeight / (N : ℝ)) + (K.card : ℝ) ^ 2 := by
          have : 0 ≤ headWeight / (N : ℝ) := by positivity
          nlinarith
  -- Combine all 5 bounds!
  have hfinA0 : A0.Finite := hShortFin.subset (fun _ h => h.1)
  have hfinTS : ATailSelf.Finite := hShortFin.subset (fun _ h => h.1)
  have hfinTL : ATailLeft.Finite := hShortFin.subset (fun _ h => h.1)
  have hfinTR : ATailRight.Finite := hShortFin.subset (fun _ h => h.1)
  have hfinAH : AHead.Finite := hShortFin.subset (fun _ h => h.1)
  have htot_nat : Set.ncard ShortEvents ≤
      Set.ncard A0 + Set.ncard ATailSelf + Set.ncard ATailLeft +
      Set.ncard ATailRight + Set.ncard AHead := by
    have h1 := Set.ncard_le_ncard hdecomp
      ((((hfinA0.union hfinTS).union hfinTL).union hfinTR).union hfinAH)
    refine le_trans h1 ?_
    refine le_trans (Set.ncard_union_le _ _) ?_
    gcongr
    refine le_trans (Set.ncard_union_le _ _) ?_
    gcongr
    refine le_trans (Set.ncard_union_le _ _) ?_
    gcongr
    exact Set.ncard_union_le _ _
  have htot : (Set.ncard ShortEvents : ℝ) ≤
      1 + 3 * ((X + δ) * tailRecipSum S K) + (X + 1) * (headWeight / (N : ℝ)) + (K.card : ℝ) ^ 2 := by
    have hcast : (Set.ncard ShortEvents : ℝ) ≤
        (Set.ncard A0 : ℝ) + (Set.ncard ATailSelf : ℝ) + (Set.ncard ATailLeft : ℝ) +
        (Set.ncard ATailRight : ℝ) + (Set.ncard AHead : ℝ) := by exact_mod_cast htot_nat
    have h0 : (Set.ncard A0 : ℝ) ≤ 1 := by exact_mod_cast hA0_card
    have h1 : (Set.ncard ATailSelf : ℝ) ≤ (X + δ) * tailRecipSum S K :=
      le_trans (by exact_mod_cast hTailSelf_card) hTailEvCard
    have h2 : (Set.ncard ATailLeft : ℝ) ≤ (X + δ) * tailRecipSum S K :=
      le_trans (by exact_mod_cast hTailLeft_card) hTailEvCard
    have h3 : (Set.ncard ATailRight : ℝ) ≤ (X + δ) * tailRecipSum S K :=
      le_trans (by exact_mod_cast hTailRight_card) hTailEvCard
    linarith
  have hC_bound : C_const ≤ (ε / 3) * X := by
    have h1 := le_trans (le_max_right 1 (3 * C_const / ε)) hX
    have h2 : 3 * C_const ≤ X * ε := (div_le_iff₀ hε).mp h1
    linarith
  have hS_nonneg := tailRecipSum_nonneg S K
  have hhw_div_nonneg : 0 ≤ headWeight / (N : ℝ) := div_nonneg hhw_nonneg (Nat.cast_nonneg N)
  calc (Set.ncard ShortEvents : ℝ)
      ≤ 1 + 3 * ((X + δ) * tailRecipSum S K) + (X + 1) * (headWeight / (N : ℝ)) + (K.card : ℝ) ^ 2 :=
        htot
    _ ≤ (3 * tailRecipSum S K + headWeight / (N : ℝ)) * X + C_const := by
        dsimp only [C_const]
        have h1 : 3 * δ * tailRecipSum S K ≤ 4 * tailRecipSum S K := by nlinarith
        have h2 : headWeight / (N : ℝ) ≤ 2 * headWeight / (N : ℝ) := by
          rw [mul_div_assoc]; linarith
        nlinarith [sq_nonneg (K.card : ℝ)]
    _ ≤ (ε / 8 + ε / 12) * X + (ε / 3) * X := by
        nlinarith [hK, hN_bound, hC_bound, hX0]
    _ ≤ ε * X := by nlinarith [hX0, hε]

end ShortGapDensity

end DilationWeyl

section MainDilation

open MeasureTheory Set Filter DilationWeyl

/-- Proof of Lemma 2.3 (dilation lemma). -/
theorem lemma_2_3_dilation_proof {ι : Type*} (S : PrimeSpectrum ι)
    (hconv : ReciprocalSumConverges S) (T : ℝ → ℕ) (p : ℕ) (hp : 2 ≤ p)
    (hconst : ConstOnRegularIntervals S T)
    (htight : IsTight T)
    (hmono : ∀ a : ℝ, IsRegular S a → T (a / (p : ℝ)) ≤ T a) :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      (BadLabelSetUpTo S T p X).Finite ∧
      ((Set.ncard (BadLabelSetUpTo S T p X) : ℝ) ≤ ε * X) := by
  classical
  have hp1 : 1 ≤ p := le_trans (by omega) hp
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hp1)
  -- First prove: bad events up to X have count o(X)
  have hbad_events : ∀ η : ℝ, 0 < η → ∃ X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X →
      let BadEv := {c : ℝ | c ∈ EventSet S ∧ c ≤ X ∧ ¬ IsGoodEvent S T p c}
      BadEv.Finite ∧ (Set.ncard BadEv : ℝ) ≤ η * X := by
    intro η hη
    -- Choose δ > 0 so short-gap events up to X have count ≤ (η / 2) * X for X ≥ X_short
    obtain ⟨δ, hδ_pos, X_short, hShort⟩ := short_gap_events_small S hconv (η / 2) (half_pos hη)
    -- Choose X_meas so BadCut ∩ (0, 2X] has measure ≤ (η * δ / 4) * X for X ≥ X_meas
    obtain ⟨X_meas, hMeas⟩ := badCut_measure_little_o S hconv T p hp hconst htight hmono
      (η * δ / 4) (by positivity)
    refine ⟨max (max X_short X_meas) (max δ 1), ?_⟩
    intro X hX
    have hXs : X_short ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
    have hXm : X_meas ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hXd : δ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
    have hX1 : 1 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
    let BadEv := {c : ℝ | c ∈ EventSet S ∧ c ≤ X ∧ ¬ IsGoodEvent S T p c}
    let ShortEvents := {c : ℝ | c ∈ EventSet S ∧ c ≤ X ∧
      (c < δ ∨ ∃ c' ∈ EventSet S, c' ≠ c ∧ |c' - c| < δ ∧
        ∀ z ∈ Set.Ioo (min c c') (max c c'), z ∉ EventSet S)}
    let LongLeft := {c ∈ BadEv | c ∉ ShortEvents ∧
      ∃ a : ℝ, a < c ∧ IsRegular S a ∧ (∀ x ∈ Set.Ioo a c, IsRegular S x) ∧
        T a ≠ T (a / (p : ℝ))}
    let LongRight := {c ∈ BadEv | c ∉ ShortEvents ∧
      ∃ a : ℝ, c < a ∧ IsRegular S a ∧ (∀ x ∈ Set.Ioo c a, IsRegular S x) ∧
        T a ≠ T (a / (p : ℝ))}
    have hBadFin : BadEv.Finite :=
      (eventSet_Iic_finite S hconv X).subset (fun _ h => ⟨h.1, h.2.1⟩)
    refine ⟨hBadFin, ?_⟩
    have hcov : BadEv ⊆ ShortEvents ∪ LongLeft ∪ LongRight := by
      intro c hc
      by_cases hsh : c ∈ ShortEvents
      · exact Or.inl (Or.inl hsh)
      · have hng := hc.2.2
        unfold IsGoodEvent at hng
        push Not at hng
        obtain ⟨a, ha_reg, ha_gap, ha_ne⟩ := hng
        have hne : a ≠ c := fun h => ha_reg.2 (h ▸ hc.1)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine Or.inl (Or.inr ⟨hc, hsh, a, hlt, ha_reg, ?_, ha_ne⟩)
          simpa [min_eq_left hlt.le, max_eq_right hlt.le] using ha_gap
        · refine Or.inr ⟨hc, hsh, a, hgt, ha_reg, ?_, ha_ne⟩
          simpa [min_eq_right hgt.le, max_eq_left hgt.le] using ha_gap
    -- For every c ∈ LongLeft, Ioo (c - δ) c ⊆ BadCut ∩ Ioc 0 (2X), AND these intervals are pairwise disjoint!
    let BadCut : Set ℝ := {a : ℝ | IsRegular S a ∧ T (a / (p : ℝ)) < T a}
    have hLL_sub : ∀ c ∈ LongLeft, Set.Ioo (c - δ) c ⊆ BadCut ∩ Set.Ioc 0 (2 * X) := by
      intro c ⟨hc, hnotsh, a, hac, ha_reg, ha_gap, ha_ne⟩ x hx
      have hc_ge_d : δ ≤ c := by
        by_contra hlt; push Not at hlt
        exact hnotsh ⟨hc.1, hc.2.1, Or.inl hlt⟩
      have hno_ev : ∀ z ∈ Set.Ioo (c - δ) c, IsRegular S z := by
        intro z hz
        refine ⟨by linarith [hz.1, hc_ge_d], ?_⟩
        intro hze
        -- There is an event in (c - δ, c), so the largest event < c is in (c - δ, c), contradicting hnotsh!
        have hfin_lt : (EventSet S ∩ Set.Iio c).Finite :=
          (eventSet_Iic_finite S hconv c).subset (fun y hy => ⟨hy.1, le_of_lt hy.2⟩)
        have hne_lt : hfin_lt.toFinset.Nonempty := ⟨z, hfin_lt.mem_toFinset.mpr ⟨hze, hz.2⟩⟩
        let c' := hfin_lt.toFinset.max' hne_lt
        have hc'_mem : c' ∈ EventSet S ∧ c' < c :=
          hfin_lt.mem_toFinset.mp (Finset.max'_mem _ hne_lt)
        have hz_le_c' : z ≤ c' := Finset.le_max' _ z (hfin_lt.mem_toFinset.mpr ⟨hze, hz.2⟩)
        apply hnotsh
        refine ⟨hc.1, hc.2.1, Or.inr ⟨c', hc'_mem.1, ne_of_lt hc'_mem.2, ?_, ?_⟩⟩
        · rw [abs_of_neg (sub_neg.mpr hc'_mem.2)]; linarith [hz.1]
        · intro w hw hwe
          rw [min_eq_right hc'_mem.2.le, max_eq_left hc'_mem.2.le] at hw
          have := Finset.le_max' _ w (hfin_lt.mem_toFinset.mpr ⟨hwe, hw.2⟩)
          linarith [hw.1]
      have hTx : T x = T a := by
        rcases le_total a x with hax | hxa
        · symm
          refine hconst a x ha_reg.1 hax (fun z hz => ?_)
          by_cases hza : z = a
          · rwa [hza]
          · exact ha_gap z ⟨lt_of_le_of_ne hz.1 (Ne.symm hza), lt_of_le_of_lt hz.2 hx.2⟩
        · refine hconst x a (by linarith [hx.1, hc_ge_d]) hxa (fun z hz => ?_)
          exact hno_ev z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_lt hz.2 hac⟩
      have hTxp : T (x / (p : ℝ)) = T (a / (p : ℝ)) := by
        rcases le_total a x with hax | hxa
        · symm
          refine hconst (a / (p : ℝ)) (x / (p : ℝ)) (div_pos ha_reg.1 hpR)
            (div_le_div_of_nonneg_right hax hpR.le) (fun z hz => ?_)
          have hzp : (p : ℝ) * z ∈ Set.Icc a x := by
            constructor
            · have := (div_le_iff₀ hpR).mp hz.1; linarith
            · have := (le_div_iff₀ hpR).mp hz.2; linarith
          have hregpz : IsRegular S ((p : ℝ) * z) := by
            by_cases hza : (p : ℝ) * z = a
            · rwa [hza]
            · exact ha_gap _ ⟨lt_of_le_of_ne hzp.1 (Ne.symm hza), lt_of_le_of_lt hzp.2 hx.2⟩
          have := isRegular_div_nat S hp1 hregpz
          rwa [mul_div_cancel_left₀ z (ne_of_gt hpR)] at this
        · refine hconst (x / (p : ℝ)) (a / (p : ℝ)) (div_pos (by linarith [hx.1, hc_ge_d]) hpR)
            (div_le_div_of_nonneg_right hxa hpR.le) (fun z hz => ?_)
          have hzp : (p : ℝ) * z ∈ Set.Icc x a := by
            constructor
            · have := (div_le_iff₀ hpR).mp hz.1; linarith
            · have := (le_div_iff₀ hpR).mp hz.2; linarith
          have hregpz : IsRegular S ((p : ℝ) * z) :=
            hno_ev _ ⟨lt_of_lt_of_le hx.1 hzp.1, lt_of_le_of_lt hzp.2 hac⟩
          have := isRegular_div_nat S hp1 hregpz
          rwa [mul_div_cancel_left₀ z (ne_of_gt hpR)] at this
      have hx_reg : IsRegular S x := hno_ev x hx
      have hle : T (x / (p : ℝ)) ≤ T x := hmono x hx_reg
      have hlt : T (x / (p : ℝ)) < T x := lt_of_le_of_ne hle (by rw [hTx, hTxp]; exact Ne.symm ha_ne)
      exact ⟨⟨hx_reg, hlt⟩, ⟨hx_reg.1, by linarith [hx.2, hc.2.1, hX1]⟩⟩
    -- Pairwise disjointness of `Ioo (c - δ) c` for `c ∈ LongLeft`!
    have hLL_disj : Set.PairwiseDisjoint LongLeft (fun c => Set.Ioo (c - δ) c) := by
      intro c₁ hc₁ c₂ hc₂ hne
      wlog hlt : c₁ < c₂ generalizing c₁ c₂
      · exact (this hc₂ hc₁ (Ne.symm hne) (by rcases lt_or_gt_of_ne hne with h | h <;> [exact absurd h hlt; exact h])).symm
      -- Since c₁, c₂ ∈ EventSet S and c₂ ∉ ShortEvents, we must have c₁ ≤ c₂ - δ!
      have hsep : c₁ ≤ c₂ - δ := by
        by_contra hlt2; push Not at hlt2
        -- There is an event c₁ in (c₂ - δ, c₂), so largest event < c₂ is within δ of c₂!
        have hfin_lt : (EventSet S ∩ Set.Iio c₂).Finite :=
          (eventSet_Iic_finite S hconv c₂).subset (fun y hy => ⟨hy.1, le_of_lt hy.2⟩)
        have hne_lt : hfin_lt.toFinset.Nonempty := ⟨c₁, hfin_lt.mem_toFinset.mpr ⟨hc₁.1.1, hlt⟩⟩
        let c' := hfin_lt.toFinset.max' hne_lt
        have hc'_mem := hfin_lt.mem_toFinset.mp (Finset.max'_mem _ hne_lt)
        have hc1_le : c₁ ≤ c' := Finset.le_max' _ c₁ (hfin_lt.mem_toFinset.mpr ⟨hc₁.1.1, hlt⟩)
        apply hc₂.2.1
        refine ⟨hc₂.1.1, hc₂.1.2.1, Or.inr ⟨c', hc'_mem.1, ne_of_lt hc'_mem.2, ?_, ?_⟩⟩
        · rw [abs_of_neg (sub_neg.mpr hc'_mem.2)]; linarith
        · intro w hw hwe
          rw [min_eq_right hc'_mem.2.le, max_eq_left hc'_mem.2.le] at hw
          have := Finset.le_max' _ w (hfin_lt.mem_toFinset.mpr ⟨hwe, hw.2⟩)
          linarith [hw.1]
      change Disjoint (Set.Ioo (c₁ - δ) c₁) (Set.Ioo (c₂ - δ) c₂)
      rw [Set.disjoint_left]
      intro x hx1 hx2
      linarith [hx1.2, hx2.1]
    -- Same for LongRight: `Ioo c (c + δ) ⊆ BadCut ∩ Ioc 0 (2X)` and pairwise disjoint!
    have hLR_sub : ∀ c ∈ LongRight, Set.Ioo c (c + δ) ⊆ BadCut ∩ Set.Ioc 0 (2 * X) := by
      intro c ⟨hc, hnotsh, a, hca, ha_reg, ha_gap, ha_ne⟩ x hx
      have hc_pos : 0 < c := by
        rcases hc.1 with ⟨i, m, hm, hcm⟩
        rw [hcm]
        exact mul_pos (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)) (S.pos i)
      have hno_ev : ∀ z ∈ Set.Ioo c (c + δ), IsRegular S z := by
        intro z hz
        refine ⟨by linarith [hz.1, hc_pos], ?_⟩
        intro hze
        have hfin_gt : (EventSet S ∩ Set.Ioo c (c + δ)).Finite :=
          (eventSet_Iic_finite S hconv (c + δ)).subset (fun y hy => ⟨hy.1, le_of_lt hy.2.2⟩)
        have hne_gt : hfin_gt.toFinset.Nonempty := ⟨z, hfin_gt.mem_toFinset.mpr ⟨hze, hz⟩⟩
        let c' := hfin_gt.toFinset.min' hne_gt
        have hc'_mem := hfin_gt.mem_toFinset.mp (Finset.min'_mem _ hne_gt)
        apply hnotsh
        refine ⟨hc.1, hc.2.1, Or.inr ⟨c', hc'_mem.1, ne_of_gt hc'_mem.2.1, ?_, ?_⟩⟩
        · rw [abs_of_pos (sub_pos.mpr hc'_mem.2.1)]; linarith [hc'_mem.2.2]
        · intro w hw hwe
          rw [min_eq_left hc'_mem.2.1.le, max_eq_right hc'_mem.2.1.le] at hw
          have hw_in : w ∈ hfin_gt.toFinset :=
            hfin_gt.mem_toFinset.mpr ⟨hwe, hw.1, lt_trans hw.2 hc'_mem.2.2⟩
          have := Finset.min'_le _ w hw_in
          linarith [hw.2]
      have hTx : T x = T a := by
        rcases le_total x a with hxa | hax
        · refine hconst x a (by linarith [hx.1, hc_pos]) hxa (fun z hz => ?_)
          by_cases hza : z = a
          · rwa [hza]
          · exact ha_gap z ⟨lt_of_lt_of_le hx.1 hz.1, lt_of_le_of_ne hz.2 hza⟩
        · symm
          refine hconst a x ha_reg.1 hax (fun z hz => ?_)
          exact hno_ev z ⟨lt_of_lt_of_le hca hz.1, lt_of_le_of_lt hz.2 hx.2⟩
      have hTxp : T (x / (p : ℝ)) = T (a / (p : ℝ)) := by
        rcases le_total x a with hxa | hax
        · refine hconst (x / (p : ℝ)) (a / (p : ℝ)) (div_pos (by linarith [hx.1, hc_pos]) hpR)
            (div_le_div_of_nonneg_right hxa hpR.le) (fun z hz => ?_)
          have hzp : (p : ℝ) * z ∈ Set.Icc x a := by
            constructor
            · have := (div_le_iff₀ hpR).mp hz.1; linarith
            · have := (le_div_iff₀ hpR).mp hz.2; linarith
          have hregpz : IsRegular S ((p : ℝ) * z) := by
            by_cases hza : (p : ℝ) * z = a
            · rwa [hza]
            · exact ha_gap _ ⟨lt_of_lt_of_le hx.1 hzp.1, lt_of_le_of_ne hzp.2 hza⟩
          have := isRegular_div_nat S hp1 hregpz
          rwa [mul_div_cancel_left₀ z (ne_of_gt hpR)] at this
        · symm
          refine hconst (a / (p : ℝ)) (x / (p : ℝ)) (div_pos ha_reg.1 hpR)
            (div_le_div_of_nonneg_right hax hpR.le) (fun z hz => ?_)
          have hzp : (p : ℝ) * z ∈ Set.Icc a x := by
            constructor
            · have := (div_le_iff₀ hpR).mp hz.1; linarith
            · have := (le_div_iff₀ hpR).mp hz.2; linarith
          have hregpz : IsRegular S ((p : ℝ) * z) :=
            hno_ev _ ⟨lt_of_lt_of_le hca hzp.1, lt_of_le_of_lt hzp.2 hx.2⟩
          have := isRegular_div_nat S hp1 hregpz
          rwa [mul_div_cancel_left₀ z (ne_of_gt hpR)] at this
      have hx_reg : IsRegular S x := hno_ev x hx
      have hle : T (x / (p : ℝ)) ≤ T x := hmono x hx_reg
      have hlt : T (x / (p : ℝ)) < T x := lt_of_le_of_ne hle (by rw [hTx, hTxp]; exact Ne.symm ha_ne)
      exact ⟨⟨hx_reg, hlt⟩, ⟨hx_reg.1, by linarith [hx.2, hc.2.1, hXd]⟩⟩
    have hLR_disj : Set.PairwiseDisjoint LongRight (fun c => Set.Ioo c (c + δ)) := by
      intro c₁ hc₁ c₂ hc₂ hne
      wlog hlt : c₁ < c₂ generalizing c₁ c₂
      · exact (this hc₂ hc₁ (Ne.symm hne) (by rcases lt_or_gt_of_ne hne with h | h <;> [exact absurd h hlt; exact h])).symm
      have hsep : c₁ + δ ≤ c₂ := by
        by_contra hlt2; push Not at hlt2
        have hfin_gt : (EventSet S ∩ Set.Ioo c₁ (c₁ + δ)).Finite :=
          (eventSet_Iic_finite S hconv (c₁ + δ)).subset (fun y hy => ⟨hy.1, le_of_lt hy.2.2⟩)
        have hne_gt : hfin_gt.toFinset.Nonempty :=
          ⟨c₂, hfin_gt.mem_toFinset.mpr ⟨hc₂.1.1, hlt, hlt2⟩⟩
        let c' := hfin_gt.toFinset.min' hne_gt
        have hc'_mem := hfin_gt.mem_toFinset.mp (Finset.min'_mem _ hne_gt)
        apply hc₁.2.1
        refine ⟨hc₁.1.1, hc₁.1.2.1, Or.inr ⟨c', hc'_mem.1, ne_of_gt hc'_mem.2.1, ?_, ?_⟩⟩
        · rw [abs_of_pos (sub_pos.mpr hc'_mem.2.1)]; linarith [hc'_mem.2.2]
        · intro w hw hwe
          rw [min_eq_left hc'_mem.2.1.le, max_eq_right hc'_mem.2.1.le] at hw
          have := Finset.min'_le _ w
            (hfin_gt.mem_toFinset.mpr ⟨hwe, hw.1, lt_trans hw.2 hc'_mem.2.2⟩)
          linarith [hw.2]
      change Disjoint (Set.Ioo c₁ (c₁ + δ)) (Set.Ioo c₂ (c₂ + δ))
      rw [Set.disjoint_left]
      intro x hx1 hx2
      linarith [hx1.2, hx2.1]
    -- Measure argument bounds LongLeft.ncard and LongRight.ncard each by (η / 4) * X
    have hLL_fin : LongLeft.Finite := hBadFin.subset (fun _ h => h.1)
    have hLR_fin : LongRight.Finite := hBadFin.subset (fun _ h => h.1)
    have hLL_card : (Set.ncard LongLeft : ℝ) ≤ (η / 4) * X := by
      let F := hLL_fin.toFinset
      have hFcard : Set.ncard LongLeft = F.card := by
        rw [← Set.ncard_coe_finset F, Set.Finite.coe_toFinset]
      rw [hFcard]
      have hsum : ∑ c ∈ F, volume (Set.Ioo (c - δ) c) ≤ volume (BadCut ∩ Set.Ioc 0 (2 * X)) := by
        rw [← measure_biUnion_finset (fun c₁ h₁ c₂ h₂ hne =>
          hLL_disj (hLL_fin.mem_toFinset.mp h₁) (hLL_fin.mem_toFinset.mp h₂) hne)
          (fun _ _ => measurableSet_Ioo)]
        refine measure_mono ?_
        intro x hx
        rw [Set.mem_iUnion₂] at hx
        obtain ⟨c, hc, hxc⟩ := hx
        exact hLL_sub c (hLL_fin.mem_toFinset.mp hc) hxc
      have hvol_eq : ∑ c ∈ F, volume (Set.Ioo (c - δ) c) =
          ENNReal.ofReal ((F.card : ℝ) * δ) := by
        simp only [Real.volume_Ioo, sub_sub_cancel, Finset.sum_const, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      rw [hvol_eq] at hsum
      have hle := le_trans hsum (hMeas X hXm)
      have hreal : (F.card : ℝ) * δ ≤ (η * δ / 4) * X :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
      have : (F.card : ℝ) * δ ≤ ((η / 4) * X) * δ := by linarith
      exact le_of_mul_le_mul_right this hδ_pos
    have hLR_card : (Set.ncard LongRight : ℝ) ≤ (η / 4) * X := by
      let F := hLR_fin.toFinset
      have hFcard : Set.ncard LongRight = F.card := by
        rw [← Set.ncard_coe_finset F, Set.Finite.coe_toFinset]
      rw [hFcard]
      have hsum : ∑ c ∈ F, volume (Set.Ioo c (c + δ)) ≤ volume (BadCut ∩ Set.Ioc 0 (2 * X)) := by
        rw [← measure_biUnion_finset (fun c₁ h₁ c₂ h₂ hne =>
          hLR_disj (hLR_fin.mem_toFinset.mp h₁) (hLR_fin.mem_toFinset.mp h₂) hne)
          (fun _ _ => measurableSet_Ioo)]
        refine measure_mono ?_
        intro x hx
        rw [Set.mem_iUnion₂] at hx
        obtain ⟨c, hc, hxc⟩ := hx
        exact hLR_sub c (hLR_fin.mem_toFinset.mp hc) hxc
      have hvol_eq : ∑ c ∈ F, volume (Set.Ioo c (c + δ)) =
          ENNReal.ofReal ((F.card : ℝ) * δ) := by
        simp only [Real.volume_Ioo, add_sub_cancel_left, Finset.sum_const, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      rw [hvol_eq] at hsum
      have hle := le_trans hsum (hMeas X hXm)
      have hreal : (F.card : ℝ) * δ ≤ (η * δ / 4) * X :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
      have : (F.card : ℝ) * δ ≤ ((η / 4) * X) * δ := by linarith
      exact le_of_mul_le_mul_right this hδ_pos
    have hSh := hShort X hXs
    have htot_nat : Set.ncard BadEv ≤
        Set.ncard ShortEvents + Set.ncard LongLeft + Set.ncard LongRight := by
      refine le_trans (Set.ncard_le_ncard hcov ((hSh.1.union hLL_fin).union hLR_fin)) ?_
      refine le_trans (Set.ncard_union_le _ _) ?_
      gcongr
      exact Set.ncard_union_le _ _
    have htot : (Set.ncard BadEv : ℝ) ≤
        (Set.ncard ShortEvents : ℝ) + (Set.ncard LongLeft : ℝ) + (Set.ncard LongRight : ℝ) := by
      exact_mod_cast htot_nat
    linarith [hSh.2, hLL_card, hLR_card]
  -- Second truncation: split BadLabelSetUpTo into head H and tail outside H!
  intro ε hε
  obtain ⟨H, hH⟩ := exists_head_tailRecipSum_lt S hconv (half_pos hε)
  let η : ℝ := ε / (2 * ((H.card : ℝ) + 1))
  have hη : 0 < η := by positivity
  obtain ⟨X₁, hX₁⟩ := hbad_events η hη
  refine ⟨max X₁ 0, ?_⟩
  intro X hX
  have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX0 : 0 ≤ X := le_trans (le_max_right _ _) hX
  have hLabFin := (labelSet_bound_aux S hconv X hX0).1
  have hBadLabFin : (BadLabelSetUpTo S T p X).Finite :=
    hLabFin.subset (fun _ h => ⟨h.1, h.2.1⟩)
  refine ⟨hBadLabFin, ?_⟩
  let HeadBad := {q ∈ BadLabelSetUpTo S T p X | q.1 ∈ H}
  let TailBad := TailLabelSetUpTo S H X
  have hsub : BadLabelSetUpTo S T p X ⊆ HeadBad ∪ TailBad := by
    intro q hq
    by_cases hi : q.1 ∈ H
    · exact Or.inl ⟨hq, hi⟩
    · exact Or.inr ⟨hi, hq.1, hq.2.1⟩
  have hTail := tail_label_bound_aux S hconv H X hX0
  have hBadEv := hbad_events η hη
  obtain ⟨hEvFin, hEvCard⟩ := hX₁ X hX1
  let BadEv := {c : ℝ | c ∈ EventSet S ∧ c ≤ X ∧ ¬ IsGoodEvent S T p c}
  -- Inject HeadBad into H ×ˢ BadEv via (i, m) ↦ (i, m * S.ℓ i)
  have hHeadFin : HeadBad.Finite := hBadLabFin.subset (fun _ h => h.1)
  have hHeadCard : Set.ncard HeadBad ≤ H.card * Set.ncard BadEv := by
    let f : ι × ℕ → ι × ℝ := fun q => (q.1, (q.2 : ℝ) * S.ℓ q.1)
    have hinj : Set.InjOn f HeadBad := by
      intro q₁ _ q₂ _ heq
      have h1 : q₁.1 = q₂.1 := (Prod.mk.inj heq).1
      have h2 : (q₁.2 : ℝ) * S.ℓ q₁.1 = (q₂.2 : ℝ) * S.ℓ q₂.1 := (Prod.mk.inj heq).2
      rw [h1] at h2
      have hm : (q₁.2 : ℝ) = (q₂.2 : ℝ) := mul_right_cancel₀ (ne_of_gt (S.pos q₂.1)) h2
      exact Prod.ext h1 (Nat.cast_injective hm)
    have himg : f '' HeadBad ⊆ (H : Set ι) ×ˢ BadEv := by
      rintro _ ⟨⟨i, m⟩, ⟨⟨hm1, hmX, hng⟩, hiH⟩, rfl⟩
      exact ⟨hiH, ⟨i, m, hm1, rfl⟩, hmX, hng⟩
    calc Set.ncard HeadBad
        = hHeadFin.toFinset.card := by
            rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      _ = (hHeadFin.toFinset.image f).card := by
            refine (Finset.card_image_of_injOn ?_).symm
            intro a ha b hb h
            exact hinj (hHeadFin.mem_toFinset.mp ha) (hHeadFin.mem_toFinset.mp hb) h
      _ = Set.ncard (f '' HeadBad) := by
            rw [← Set.ncard_coe_finset, Finset.coe_image, Set.Finite.coe_toFinset]
      _ ≤ Set.ncard ((H : Set ι) ×ˢ BadEv) :=
          Set.ncard_le_ncard himg (H.finite_toSet.prod hEvFin)
      _ = Set.ncard (H : Set ι) * Set.ncard BadEv := Set.ncard_prod
      _ = H.card * Set.ncard BadEv := by rw [Set.ncard_coe_finset]
  have htot_nat : Set.ncard (BadLabelSetUpTo S T p X) ≤ Set.ncard HeadBad + Set.ncard TailBad :=
    le_trans (Set.ncard_le_ncard hsub (hHeadFin.union hTail.1)) (Set.ncard_union_le _ _)
  have hHeadR : (Set.ncard HeadBad : ℝ) ≤ (ε / 2) * X := by
    calc (Set.ncard HeadBad : ℝ)
        ≤ (H.card : ℝ) * (Set.ncard BadEv : ℝ) := by exact_mod_cast hHeadCard
      _ ≤ (H.card : ℝ) * (η * X) :=
          mul_le_mul_of_nonneg_left hEvCard (Nat.cast_nonneg _)
      _ ≤ ((H.card : ℝ) + 1) * (η * X) := by
          have : 0 ≤ η * X := by positivity
          nlinarith
      _ = (ε / 2) * X := by
          dsimp only [η]
          have hpos : (0 : ℝ) < (H.card : ℝ) + 1 := by positivity
          field_simp [ne_of_gt hpos]
  have hTailR : (Set.ncard TailBad : ℝ) ≤ (ε / 2) * X := by
    calc (Set.ncard TailBad : ℝ)
        ≤ X * tailRecipSum S H := hTail.2
      _ ≤ X * (ε / 2) := mul_le_mul_of_nonneg_left hH.le hX0
      _ = (ε / 2) * X := mul_comm _ _
  have htotR : (Set.ncard (BadLabelSetUpTo S T p X) : ℝ) ≤
      (Set.ncard HeadBad : ℝ) + (Set.ncard TailBad : ℝ) := by exact_mod_cast htot_nat
  linarith

end MainDilation

end GeodesicReciprocal
