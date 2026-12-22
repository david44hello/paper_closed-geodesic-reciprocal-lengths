-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Sphere3.Base

/-!
Lemma 5.1 on the free loop space: the splitting at the half level, the restriction at a far event,
the bound at near events, and the potential as the abstract data of the sparse count.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal
open GeodesicReciprocal

noncomputable section

namespace RecipLen

namespace FinslerMetric

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {F : FinslerMetric 3 M}

namespace CutData

variable {r : F.Representatives} {C : ReflectionCalculus F.reflectionGroups}

/-- A label at half the length, run through twice. -/
def doubleLabel {c : ℝ} (q : F.LabelAt r (c / 2)) : F.LabelAt r c :=
  ⟨(q.1.1, 2 * q.1.2), by
    have := q.2.1
    change 1 ≤ 2 * q.1.2
    omega, by
    have := q.2.2
    push_cast
    linarith⟩

theorem halve_doubleLabel {c : ℝ} (q : F.LabelAt r (c / 2)) :
    F.halve (F.labelPiece r (doubleLabel q)) = F.labelPiece r q := F.halve_piece_even c _ _

theorem label_cases {c : ℝ} (q : F.LabelAt r c) :
    (∃ q', q = doubleLabel q') ∨ F.halve (F.labelPiece r q) = F.lev (c / 2) := by
  obtain ⟨⟨S, m⟩, h1, h2⟩ := q
  rcases Nat.even_or_odd' m with ⟨m', rfl | rfl⟩
  · refine .inl ⟨⟨(S, m'), ?_, ?_⟩, rfl⟩
    · change 1 ≤ m'
      change 1 ≤ 2 * m' at h1
      omega
    · push_cast at h2
      change (m' : ℝ) * _ = c / 2
      linarith
  · exact .inr (F.halve_piece_odd c _ _)

variable (hs : CutData r C) {I : F.primeImages → ℕ → ℕ} {Δ : F.primeImages → ℝ} {B : ℝ}
  {R : F.primeImages → ℕ} {u c v : ℝ}

theorem half_regular (hreg : ∀ x ∈ Set.Icc u v, x ≠ c → IsRegular (F.spectrum r) x) :
    ∀ x ∈ Set.Icc (u / 2) (v / 2), x ≠ c / 2 → IsRegular (F.spectrum r) x := fun x hx hxc ↦ by
  have := isRegular_half _ (hreg (2 * x) ⟨by linarith [hx.1], by linarith [hx.2]⟩ fun h ↦
    hxc (by linarith))
  rwa [mul_div_cancel_left₀ _ (two_ne_zero)] at this

include hs

section Crossing

variable (hu : 0 < u) (huc : u < c) (hcv : c < v)
  (hreg : ∀ x ∈ Set.Icc u v, x ≠ c → IsRegular (F.spectrum r) x)
include hu huc hcv hreg

/-- The splitting over the labels at the half level: odd labels do not contribute. -/
theorem split_half (j : ℕ) : F.reflectionGroups.R.SplitsOver
    (F.reflectionGroups.mono (F.lev_mono hcv.le))
    (P := fun q : F.LabelAt r c ↦ F.reflectionGroups.D (F.labelPiece r q))
    (fun _ ↦ F.reflectionGroups.mono (F.lev_le_piece c _ _))
    (fun q ↦ F.reflectionGroups.mono
      (F.piece_le_lev hcv ((hu.trans huc).trans hcv) _ _ q.2.2)) j := by
  set T := F.reflectionGroups.R
  have huc' : u / 2 < c / 2 := by linarith
  have hcv' : c / 2 < v / 2 := by linarith
  have H0 := hs.split_R (half_pos hu) huc' hcv' (half_regular hreg) j
  have e1 : F.lev (c / 2) = F.reflectionGroups.D (F.lev c) := (F.halve_lev c).symm
  have e2 : F.lev (v / 2) = F.reflectionGroups.D (F.lev v) := (F.halve_lev v).symm
  have ht := T.res_bijective_congr (F.lev_mono hcv'.le)
    (F.reflectionGroups.mono (F.lev_mono hcv.le)) e1 e2 e1.le e2.le j
  have e3 : ∀ q : F.LabelAt r (c / 2),
      F.labelPiece r q = F.reflectionGroups.D (F.labelPiece r (doubleLabel q)) := fun q ↦
    (halve_doubleLabel q).symm
  have hρ := fun q : F.LabelAt r (c / 2) ↦ T.res_bijective_congr
    (F.lev_le_piece (c / 2) (r.geodesic q.1.1) q.1.2)
    (F.reflectionGroups.mono (F.lev_le_piece c (r.geodesic (doubleLabel q).1.1) (doubleLabel q).1.2))
    e1 (e3 q) e1.le (e3 q).le j
  refine Coh.SplitsOver.of (fun x hx ↦ ?_) fun y ↦ ?_
  · refine (injective_iff_map_eq_zero _).1 ht.1 x (H0.eq_zero fun q ↦ ?_)
    rw [T.res_res]
    have h2 := congrArg (T.res (F.lev_le_piece (c / 2) (r.geodesic q.1.1) q.1.2)
      (F.reflectionGroups.mono (F.lev_le_piece c (r.geodesic (doubleLabel q).1.1)
        (doubleLabel q).1.2)) e1.le (e3 q).le j) (hx (doubleLabel q))
    rw [T.res_res, map_zero] at h2
    exact h2
  · obtain ⟨x₀, hx₀⟩ := H0.exists_of fun q ↦ T.res
      (F.lev_le_piece (c / 2) (r.geodesic q.1.1) q.1.2)
      (F.reflectionGroups.mono (F.lev_le_piece c (r.geodesic (doubleLabel q).1.1)
        (doubleLabel q).1.2)) e1.le (e3 q).le j (y (doubleLabel q))
    obtain ⟨x, rfl⟩ := ht.2 x₀
    refine ⟨x, fun q ↦ ?_⟩
    rcases label_cases q with ⟨q', rfl⟩ | hq
    · refine (hρ q').1 ?_
      have h1 := hx₀ q'
      rw [T.res_res] at h1
      rw [T.res_res]
      exact h1
    · have : Subsingleton (T.H (F.reflectionGroups.mono
          (F.lev_le_piece c (r.geodesic q.1.1) q.1.2)) j) :=
        T.subsingleton_congr _ (le_refl (F.lev (c / 2))) (F.halve_lev c) hq j
          (T.subsingleton_self _ j)
      exact Subsingleton.elim _ _

variable (hI : IndexData r I Δ B R)

omit hu huc hcv hreg in
include hI in
/-- The degrees of a label at the half level. -/
theorem label_half (q : F.LabelAt r c) : ∃ I' : ℕ, |(2 * I' : ℤ) - I q.1.1 q.1.2| ≤ 6 ∧
    ∀ i, ¬ (I' ≤ i ∧ i ≤ I' + 6) → Subsingleton (F.reflectionGroups.R.H
      (F.reflectionGroups.mono (F.lev_le_piece c (r.geodesic q.1.1) q.1.2)) i) := by
  rcases label_cases q with ⟨q', rfl⟩ | hq
  · refine ⟨I q'.1.1 q'.1.2, hI.double q'.1.1 q'.1.2 q'.2.1, fun i hi ↦ ?_⟩
    exact F.reflectionGroups.R.subsingleton_congr _
      (F.lev_le_piece (c / 2) (r.geodesic q'.1.1) q'.1.2) (F.halve_lev c) (halve_doubleLabel q') i
      (hs.label_zero hI q' i hi)
  · refine ⟨I q.1.1 q.1.2 / 2, ?_, fun i _ ↦ ?_⟩
    · rw [abs_le]
      constructor <;> omega
    · exact F.reflectionGroups.R.subsingleton_congr _ (le_refl (F.lev (c / 2))) (F.halve_lev c) hq i
        (F.reflectionGroups.R.subsingleton_self _ i)

/-- The restriction for the pair above the critical level and for the whole crossing. -/
theorem εLow_cross_iff (q j : ℕ) :
    Function.Bijective (C.εLow (F.lev_mono (huc.trans hcv).le) q j) ↔
      Function.Bijective (C.εLow (F.lev_mono hcv.le) q j) :=
  C.εLow_bijective_congr _ _ (F.lev_mono huc.le) le_rfl q j
    (F.reflectionGroups.K.incl_bijective (F.lev_mono huc.le) (F.lev_mono hcv.le)
      (hs.K_zero_below hu huc.le (reg_below hcv hreg)) q)
    fun l _ ↦ F.reflectionGroups.R.incl_bijective (F.reflectionGroups.mono (F.lev_mono huc.le))
      (F.reflectionGroups.mono (F.lev_mono hcv.le))
      (hs.half_zero_below hu huc.le (reg_below hcv hreg)) l

/-- On every label the restriction is bijective in high degrees. -/
theorem label_high (q : F.LabelAt r c) : ∃ N, ∀ i ≥ N, Function.Bijective
    (C.εLow (F.lev_le_piece c (r.geodesic q.1.1) q.1.2) i i) := by
  have ru := hreg u ⟨le_rfl, (huc.trans hcv).le⟩ huc.ne
  have rv := hreg v ⟨(huc.trans hcv).le, le_rfl⟩ hcv.ne'
  obtain ⟨N, hN⟩ := C.εLow_bijective_pair (F.base_le u) (F.lev_mono (huc.trans hcv).le)
    (hs.loc_ε hu (hs.reg ru)) (hs.loc_ε (hu.trans (huc.trans hcv)) (hs.reg rv))
  refine ⟨N, fun i hi ↦ ?_⟩
  exact C.εLow_bijective_piece (F.lev_mono hcv.le) (P := F.labelPiece r (x := c))
    (fun _ ↦ F.lev_le_piece c _ _)
    (fun q ↦ F.piece_le_lev hcv ((hu.trans huc).trans hcv) _ _ q.2.2) i i
    (hs.split_K hu huc hcv hreg i) (fun l _ ↦ hs.split_half hu huc hcv hreg l)
    ((hs.εLow_cross_iff hu huc hcv hreg i i).1 (hN i hi)) q

include hI in
/-- **The restriction at a far event**. -/
theorem far_event {j : ℕ} (hj : 1 ≤ j)
    (hfar : ∀ q : F.LabelAt r c, 21 < |(2 * j : ℤ) - I q.1.1 q.1.2|) :
    Subsingleton (F.reflectionGroups.R.H
      (F.reflectionGroups.mono (F.lev_mono (huc.trans hcv).le)) (j + 1)) ∧
      ∀ q, 2 * j - 1 ≤ q → q ≤ 2 * j - 1 + 2 →
        Function.Bijective (C.εLow (F.lev_mono (huc.trans hcv).le) q j) := by
  have key : ∀ q : F.LabelAt r c, Subsingleton (F.reflectionGroups.R.H (F.reflectionGroups.mono
      (F.lev_le_piece c (r.geodesic q.1.1) q.1.2)) (j + 1)) ∧
      ∀ i, 2 * j - 1 ≤ i → i ≤ 2 * j + 1 →
        Function.Bijective (C.εLow (F.lev_le_piece c (r.geodesic q.1.1) q.1.2) i j) := by
    intro q
    obtain ⟨I', h2, h3⟩ := hs.label_half hI q
    exact C.εLow_bijective_label _ h2 (hs.label_zero hI q) h3
      (hs.label_high hu huc hcv hreg q) hj (hfar q)
  constructor
  · have h1 := (hs.split_half hu huc hcv hreg (j + 1)).subsingleton fun q ↦ (key q).1
    have h2 := F.reflectionGroups.R.incl_bijective (F.reflectionGroups.mono (F.lev_mono huc.le))
      (F.reflectionGroups.mono (F.lev_mono hcv.le))
      (hs.half_zero_below hu huc.le (reg_below hcv hreg)) (j + 1)
    exact h2.2.subsingleton
  · intro q hq hq'
    refine (hs.εLow_cross_iff hu huc hcv hreg q j).2 ?_
    exact C.εLow_bijective_of_pieces (F.lev_mono hcv.le) (P := F.labelPiece r (x := c))
      (fun _ ↦ F.lev_le_piece c _ _)
      (fun q ↦ F.piece_le_lev hcv ((hu.trans huc).trans hcv) _ _ q.2.2) q j
      (hs.split_K hu huc hcv hreg q) (fun l _ ↦ hs.split_half hu huc hcv hreg l)
      fun i ↦ (key i).2 q hq (by omega)

include hI in
/-- The crossing group at the half level. -/
theorem cross_half (A : Finset F.primeImages) (hA : ∀ q : F.LabelAt r c, q.1.1 ∈ A) :
    (∀ l, Module.Finite (ZMod 2) (F.reflectionGroups.R.H
      (F.reflectionGroups.mono (F.lev_mono (huc.trans hcv).le)) l)) ∧
    ∀ N, ∑ l ∈ Finset.range N, Module.finrank (ZMod 2) (F.reflectionGroups.R.H
      (F.reflectionGroups.mono (F.lev_mono (huc.trans hcv).le)) l) ≤ ∑ S ∈ A, R S := by
  have huc' : u / 2 < c / 2 := by linarith
  have hcv' : c / 2 < v / 2 := by linarith
  constructor
  · intro l
    exact F.reflectionGroups.R.finite_congr _ (F.lev_mono (huc'.trans hcv').le) (F.halve_lev u)
      (F.halve_lev v) l (hs.cross_R hI (half_pos hu) huc' hcv' (half_regular hreg) l).1
  · intro N
    have e : ∀ l, Module.finrank (ZMod 2) (F.reflectionGroups.R.H
        (F.reflectionGroups.mono (F.lev_mono (huc.trans hcv).le)) l) = Module.finrank (ZMod 2)
          (F.reflectionGroups.R.H (F.lev_mono (huc'.trans hcv').le) l) := fun l ↦
      F.reflectionGroups.R.finrank_congr _ _ (F.halve_lev u) (F.halve_lev v) l
    simp only [e]
    exact hs.cross_rank hI (half_pos hu) huc' hcv' (half_regular hreg) A
      (fun q ↦ hA (doubleLabel q)) N

end Crossing

/-- The potential `Φ_j` at the cut `x = 2 a`. -/
def potAt (C : ReflectionCalculus F.reflectionGroups) (j : ℕ) (x : ℝ) : ℕ :=
  C.pot (F.base_le x) j (2 * j - 1)

variable (hI : IndexData r I Δ B R)

omit hs in
theorem Icc_regular {x₁ x₂ : ℝ} (h1 : IsRegular (F.spectrum r) x₁) (h2 : IsRegular (F.spectrum r) x₂)
    (h3 : ∀ y ∈ Set.Ioo x₁ c, IsRegular (F.spectrum r) y)
    (h4 : ∀ y ∈ Set.Ioo c x₂, IsRegular (F.spectrum r) y) :
    ∀ x ∈ Set.Icc x₁ x₂, x ≠ c → IsRegular (F.spectrum r) x := by
  intro x hx hxc
  rcases hx.1.eq_or_lt with rfl | h5
  · exact h1
  rcases hx.2.eq_or_lt with rfl | h6
  · exact h2
  rcases lt_or_gt_of_ne hxc with h7 | h7
  · exact h3 x ⟨h5, h7⟩
  · exact h4 x ⟨h7, h6⟩

/-- **The potential on the free loop space** as data for the count of Lemma 5.1. -/
def sparseData : S3SparseData F.primeImages where
  S := F.spectrum r
  I := I
  Φ j a := potAt C j (2 * a)
  Φ_const j := by
    intro a b ha hab hreg
    change potAt C j (2 * (a / 2)) = potAt C j (2 * (b / 2))
    rw [mul_div_cancel₀ _ two_ne_zero, mul_div_cancel₀ _ two_ne_zero]
    refine C.pot_congr (F.base_le a) (F.base_le b) le_rfl (F.lev_mono hab) j _ (fun q ↦ ?_) fun l ↦ ?_
    · have hz := hs.K_zero_below ha hab fun x hx ↦ hreg x ⟨hx.1, hx.2.le⟩
      exact F.reflectionGroups.K.res_bijective (F.base_le a) (F.lev_mono hab) q (hz q) (hz (q + 1))
    · have hz := hs.half_zero_below ha hab fun x hx ↦ hreg x ⟨hx.1, hx.2.le⟩
      exact F.reflectionGroups.R.res_bijective (F.reflectionGroups.mono (F.base_le a))
        (F.reflectionGroups.mono (F.lev_mono hab)) l (hz l) (hz (l + 1))
  Φ_zero_small j x hx h := by
    rw [mul_div_cancel₀ _ two_ne_zero]
    refine C.pot_eq_zero _ _ _ (fun l ↦ ?_) fun l ↦ ?_
    · refine F.reflectionGroups.R.subsingleton_congr _ (F.base_le (x / 2)) F.halve_lev_zero
        (F.halve_lev x) l (C.R_subsingleton _ l fun i _ ↦ hs.zero_small (half_pos hx) (fun c hc ↦ ?_) i)
      linarith [h c hc]
    · exact C.K_subsingleton _ l fun i _ ↦ C.R_subsingleton _ i fun i' _ ↦ hs.zero_small hx h i'
  Φ_far_mono j c x₁ x₂ hj _ h1 h2 h1c hc2 h3 h4 hfar := by
    rw [mul_div_cancel₀ _ two_ne_zero, mul_div_cancel₀ _ two_ne_zero]
    have hreg := Icc_regular h1 h2 h3 h4
    have hfin := hs.finite_labelAt c
    obtain ⟨A, hA⟩ : ∃ A : Finset F.primeImages, ∀ q : F.LabelAt r c, q.1.1 ∈ A :=
      ⟨(Set.finite_range fun q : F.LabelAt r c ↦ q.1.1).toFinset, fun q ↦ by simp⟩
    have i1 := hs.base_half hI h1
    have i2 := (hs.cross_half h1.1 h1c hc2 hreg hI A hA).1
    have i3 := hs.base_K hI h1
    have i4 : ∀ l, Module.Finite (ZMod 2)
        (F.reflectionGroups.K.H (F.lev_mono (h1c.trans hc2).le) l) := fun l ↦
      C.K_finite _ l fun i _ ↦ (hs.cross_R hI h1.1 h1c hc2 hreg i).1
    obtain ⟨f1, f2⟩ := hs.far_event h1.1 h1c hc2 hreg hI hj fun q ↦ hfar q.1.1 q.1.2 q.2.1 q.2.2
    exact C.pot_le_of_far (F.base_le x₁) (F.lev_mono (h1c.trans hc2).le) j (2 * j - 1) f1 f2
  head_step_bound A := by
    refine ⟨6 * ∑ S ∈ A, R S, fun j c x₁ x₂ _ _ h1 h2 h1c hc2 h3 h4 hA ↦ ?_⟩
    rw [mul_div_cancel₀ _ two_ne_zero, mul_div_cancel₀ _ two_ne_zero]
    have hreg := Icc_regular h1 h2 h3 h4
    have hA' : ∀ q : F.LabelAt r c, q.1.1 ∈ A := fun q ↦ hA q.1.1 q.1.2 q.2.1 q.2.2
    have i1 := hs.base_half hI h1
    obtain ⟨i2, j2⟩ := hs.cross_half h1.1 h1c hc2 hreg hI A hA'
    have i3 := hs.base_K hI h1
    have i5 := fun i ↦ (hs.cross_R hI h1.1 h1c hc2 hreg i).1
    have i4 : ∀ l, Module.Finite (ZMod 2)
        (F.reflectionGroups.K.H (F.lev_mono (h1c.trans hc2).le) l) := fun l ↦
      C.K_finite _ l fun i _ ↦ i5 i
    have k1 := C.pot_le_add (F.base_le x₁) (F.lev_mono (h1c.trans hc2).le) j (2 * j - 1)
    have k2 := j2 (j + 1)
    rw [← Fin.sum_univ_eq_sum_range (fun l ↦ Module.finrank (ZMod 2) (F.reflectionGroups.R.H
      (F.reflectionGroups.mono (F.lev_mono (h1c.trans hc2).le)) l)),
      ← Module.finrank_pi_fintype] at k2
    replace k2 : Module.finrank (ZMod 2) (F.reflectionGroups.R.Low
      (F.reflectionGroups.mono (F.lev_mono (h1c.trans hc2).le)) j) ≤ ∑ S ∈ A, R S := k2
    have k3 := fun J ↦ (C.finrank_K_le (F.lev_mono (h1c.trans hc2).le) i5 J).trans
      (hs.cross_rank hI h1.1 h1c hc2 hreg A hA' (J + 1))
    have k4 := k3 (2 * j - 1 + 1)
    have k5 := k3 (2 * j - 1 + 2)
    refine k1.trans ?_
    change _ ≤ C.pot (F.base_le x₁) j (2 * j - 1) + _
    omega

end CutData

end FinslerMetric

end RecipLen
