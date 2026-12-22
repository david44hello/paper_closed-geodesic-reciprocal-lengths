-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.LoopSpace
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Tactic

/-!
The space of round circles in the Hilbert space `ℓ²` is contractible. A round circle is given by an
orthonormal pair; the pairs are moved by two linear homotopies, each followed by the Gram-Schmidt
process, first to pairs orthogonal to the first two basis vectors and then to these two vectors.
-/

@[expose] public section

open scoped ENNReal unitInterval

noncomputable section

namespace RecipLen.Odd

/-- The real Hilbert space of square summable sequences. -/
abbrev Ell : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-! ### The shift by two places -/

/-- The inclusion of the coordinate line `i + 2`. -/
def place (i : ℕ) : ℝ →ₗᵢ[ℝ] Ell where
  toLinearMap := lp.lsingle (𝕜 := ℝ) (E := fun _ : ℕ ↦ ℝ) 2 (i + 2)
  norm_map' x := lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num) (i + 2) x

theorem place_apply_self (i : ℕ) (x : ℝ) : place i x (i + 2) = x :=
  lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 2 (i + 2) x

theorem place_apply_ne {i j : ℕ} (x : ℝ) (h : j ≠ i + 2) : place i x j = 0 :=
  lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 (i + 2) x h

theorem orthogonalFamily_shift : OrthogonalFamily ℝ (fun _ : ℕ ↦ ℝ) place := by
  intro i j hij x y
  have h := lp.inner_single_left (𝕜 := ℝ) (G := fun _ : ℕ ↦ ℝ) (i + 2) x (place j y)
  refine h.trans ?_
  rw [place_apply_ne y (by omega), inner_zero_right]

/-- The shift by two places. -/
def shift : Ell →ₗᵢ[ℝ] Ell := orthogonalFamily_shift.linearIsometry

theorem hasSum_shift (x : Ell) (j : ℕ) :
    HasSum (fun i ↦ place i (x i) j) (shift x j) :=
  (orthogonalFamily_shift.hasSum_linearIsometry x).map (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 j)
    (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 j).continuous

theorem shift_low (x : Ell) {j : ℕ} (hj : j < 2) : shift x j = 0 := by
  refine (hasSum_shift x j).unique ?_
  have : (fun i ↦ place i (x i) j) = fun _ ↦ 0 :=
    funext fun i ↦ place_apply_ne _ (by omega)
  rw [this]
  exact hasSum_zero

theorem shift_add_two (x : Ell) (j : ℕ) : shift x (j + 2) = x j := by
  refine (hasSum_shift x (j + 2)).unique ?_
  have h := hasSum_single (f := fun i ↦ place i (x i) (j + 2)) j
    fun i hi ↦ place_apply_ne _ (by omega)
  rwa [place_apply_self] at h

/-! ### Independent pairs and orthonormal pairs -/

/-- The two vectors are linearly independent. -/
def Ind (x : Ell × Ell) : Prop := ∀ a b : ℝ, a • x.1 + b • x.2 = 0 → a = 0 ∧ b = 0

/-- The two vectors are orthonormal. -/
def Ortho (x : Ell × Ell) : Prop := ‖x.1‖ = 1 ∧ ‖x.2‖ = 1 ∧ inner ℝ x.1 x.2 = 0

theorem Ortho.ind {x : Ell × Ell} (h : Ortho x) : Ind x := by
  obtain ⟨h1, h2, h3⟩ := h
  intro a b hab
  have e1 : inner ℝ x.1 (a • x.1 + b • x.2) = a := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, h3, real_inner_self_eq_norm_sq, h1]
    ring
  have e2 : inner ℝ x.2 (a • x.1 + b • x.2) = b := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm, h3,
      real_inner_self_eq_norm_sq, h2]
    ring
  rw [hab, inner_zero_right] at e1 e2
  exact ⟨e1.symm, e2.symm⟩

/-- The first vector of the Gram-Schmidt process. -/
def gsFst (x : Ell × Ell) : Ell := ‖x.1‖⁻¹ • x.1

/-- The second vector of the Gram-Schmidt process, before normalization. -/
def gsRest (x : Ell × Ell) : Ell := x.2 - (inner ℝ (gsFst x) x.2 : ℝ) • gsFst x

theorem Ind.fst_ne {x : Ell × Ell} (h : Ind x) : ‖x.1‖ ≠ 0 := by
  intro h0
  have := (h 1 0 (by rw [norm_eq_zero.1 h0]; simp)).1
  exact one_ne_zero this

theorem Ind.rest_ne {x : Ell × Ell} (h : Ind x) : ‖gsRest x‖ ≠ 0 := by
  intro h0
  have h1 : x.2 - (inner ℝ (gsFst x) x.2 : ℝ) • gsFst x = 0 := norm_eq_zero.1 h0
  have := (h (-(inner ℝ (gsFst x) x.2 * ‖x.1‖⁻¹)) 1 (by
    rw [gsFst, smul_smul, ← gsFst] at h1
    rw [one_smul, neg_smul, neg_add_eq_sub]
    exact h1)).2
  exact one_ne_zero this

/-- The Gram-Schmidt process. -/
def gs (x : Ell × Ell) : Ell × Ell := (gsFst x, ‖gsRest x‖⁻¹ • gsRest x)

theorem norm_gsFst {x : Ell × Ell} (h : Ind x) : ‖gsFst x‖ = 1 := by
  rw [gsFst, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h.fst_ne]

theorem ortho_gs {x : Ell × Ell} (h : Ind x) : Ortho (gs x) := by
  refine ⟨norm_gsFst h, ?_, ?_⟩
  · change ‖‖gsRest x‖⁻¹ • gsRest x‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h.rest_ne]
  · change inner ℝ (gsFst x) (‖gsRest x‖⁻¹ • gsRest x) = 0
    rw [inner_smul_right, gsRest, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_gsFst h]
    ring

theorem gs_of_ortho {x : Ell × Ell} (h : Ortho x) : gs x = x := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : gsFst x = x.1 := by rw [gsFst, h1, inv_one, one_smul]
  have e2 : gsRest x = x.2 := by rw [gsRest, e1, h3, zero_smul, sub_zero]
  exact Prod.ext e1 (by change ‖gsRest x‖⁻¹ • gsRest x = x.2; rw [e2, h2, inv_one, one_smul])

/-- The Gram-Schmidt process as a map to orthonormal pairs. -/
def gsMap : C({x : Ell × Ell // Ind x}, {x : Ell × Ell // Ortho x}) where
  toFun x := ⟨gs x.1, ortho_gs x.2⟩
  continuous_toFun := by
    have h1 : Continuous fun x : {x : Ell × Ell // Ind x} ↦ gsFst x.1 :=
      ((continuous_fst.comp continuous_subtype_val).norm.inv₀ fun x ↦ x.2.fst_ne).smul
        (continuous_fst.comp continuous_subtype_val)
    have h3 : Continuous fun x : {x : Ell × Ell // Ind x} ↦ (inner ℝ (gsFst x.1) x.1.2 : ℝ) :=
      h1.inner (continuous_snd.comp continuous_subtype_val)
    have h2 : Continuous fun x : {x : Ell × Ell // Ind x} ↦ gsRest x.1 :=
      (continuous_snd.comp continuous_subtype_val).sub (h3.smul h1)
    exact (h1.prodMk ((h2.norm.inv₀ fun x ↦ x.2.rest_ne).smul h2)).subtype_mk _

/-! ### The two homotopies -/

/-- The first basis vectors. -/
def basisPair : Ell × Ell := (lp.single 2 0 1, lp.single 2 1 1)

theorem ortho_basisPair : Ortho basisPair := by
  refine ⟨?_, ?_, ?_⟩
  · change ‖(lp.single 2 0 (1 : ℝ) : Ell)‖ = 1
    rw [lp.norm_single (by norm_num), norm_one]
  · change ‖(lp.single 2 1 (1 : ℝ) : Ell)‖ = 1
    rw [lp.norm_single (by norm_num), norm_one]
  · change inner ℝ (lp.single 2 0 (1 : ℝ) : Ell) (lp.single 2 1 (1 : ℝ) : Ell) = 0
    rw [lp.inner_single_left, lp.single_apply_ne _ _ _ (by norm_num)]
    exact inner_zero_right _

theorem coord_eq {x y : Ell} (h : x = y) (j : ℕ) : x j = y j := by rw [h]

/-- The combination of the identity and the shift is injective. -/
theorem eq_zero_of_shift {t : ℝ} {x : Ell} (h : (1 - t) • x + t • shift x = 0) : x = 0 := by
  have hj : ∀ j, (1 - t) * x j + t * shift x j = 0 := fun j ↦ coord_eq h j
  by_cases ht : t = 1
  · refine lp.ext (funext fun j ↦ ?_)
    have := hj (j + 2)
    rw [shift_add_two, ht] at this
    simpa using this
  · have ht' : 1 - t ≠ 0 := sub_ne_zero.2 (Ne.symm ht)
    refine lp.ext (funext fun j ↦ ?_)
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    have h1 := hj j
    have h2 : shift x j = 0 := by
      rcases lt_or_ge j 2 with hlt | hge
      · exact shift_low x hlt
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hge
        rw [shift_add_two]
        exact ih i (by omega)
    rw [h2, mul_zero, add_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left ht'

/-- The first homotopy: from the identity to the shift. -/
def move₁ (t : ℝ) (x : Ell × Ell) : Ell × Ell :=
  ((1 - t) • x.1 + t • shift x.1, (1 - t) • x.2 + t • shift x.2)

/-- The second homotopy: from the shift to the constant pair. -/
def move₂ (t : ℝ) (x : Ell × Ell) : Ell × Ell :=
  ((1 - t) • shift x.1 + t • basisPair.1, (1 - t) • shift x.2 + t • basisPair.2)

theorem ind_move₁ (t : ℝ) {x : Ell × Ell} (h : Ind x) : Ind (move₁ t x) := by
  intro a b hab
  refine h a b (eq_zero_of_shift (t := t) ?_)
  rw [← hab]
  simp only [move₁, map_add, map_smul, smul_add, smul_smul]
  rw [mul_comm (1 - t) a, mul_comm (1 - t) b, mul_comm t a, mul_comm t b]
  abel

theorem ind_move₂ (t : ℝ) {x : Ell × Ell} (h : Ind x) : Ind (move₂ t x) := by
  intro a b hab
  have hj : ∀ j, a * ((1 - t) * shift x.1 j + t * basisPair.1 j) +
      b * ((1 - t) * shift x.2 j + t * basisPair.2 j) = 0 := fun j ↦ coord_eq hab j
  have b00 : basisPair.1 0 = 1 := lp.single_apply_self _ _ _
  have b01 : basisPair.1 1 = 0 := lp.single_apply_ne _ _ _ (by norm_num)
  have b10 : basisPair.2 0 = 0 := lp.single_apply_ne _ _ _ (by norm_num)
  have b11 : basisPair.2 1 = 1 := lp.single_apply_self _ _ _
  have h0 := hj 0
  have h1 := hj 1
  rw [shift_low _ (by norm_num), shift_low _ (by norm_num), b00, b10] at h0
  rw [shift_low _ (by norm_num), shift_low _ (by norm_num), b01, b11] at h1
  by_cases ht : t = 0
  · refine h a b (shift.injective ?_)
    rw [map_zero, ← hab, ht]
    simp [move₂]
  · exact ⟨by simpa [ht] using h0, by simpa [ht] using h1⟩

/-- One homotopy of orthonormal pairs. -/
def moveMap (m : ℝ → Ell × Ell → Ell × Ell) (hc : Continuous fun q : ℝ × (Ell × Ell) ↦ m q.1 q.2)
    (hm : ∀ t x, Ind x → Ind (m t x)) :
    C(I × {x : Ell × Ell // Ortho x}, {x : Ell × Ell // Ortho x}) :=
  gsMap.comp ⟨fun q ↦ ⟨m q.1 q.2.1, hm _ _ q.2.2.ind⟩,
    (hc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

theorem continuous_move₁ : Continuous fun q : ℝ × (Ell × Ell) ↦ move₁ q.1 q.2 := by
  have := shift.continuous
  unfold move₁
  fun_prop

theorem continuous_move₂ : Continuous fun q : ℝ × (Ell × Ell) ↦ move₂ q.1 q.2 := by
  have := shift.continuous
  unfold move₂
  fun_prop

/-- The space of orthonormal pairs is contractible. -/
theorem nullhomotopic_ortho : (ContinuousMap.id {x : Ell × Ell // Ortho x}).Nullhomotopic := by
  refine ⟨⟨basisPair, ortho_basisPair⟩, ?_⟩
  let H₁ : ContinuousMap.Homotopy (ContinuousMap.id {x : Ell × Ell // Ortho x})
      ((moveMap move₁ continuous_move₁ fun t _ ↦ ind_move₁ t).comp
        ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))) :=
    { toContinuousMap := moveMap move₁ continuous_move₁ fun t _ ↦ ind_move₁ t
      map_zero_left := fun x ↦ Subtype.ext (by
        change gs (move₁ 0 x.1) = x.1
        have : move₁ 0 x.1 = x.1 := by simp [move₁]
        rw [this, gs_of_ortho x.2])
      map_one_left := fun _ ↦ rfl }
  let H₂ : ContinuousMap.Homotopy ((moveMap move₁ continuous_move₁ fun t _ ↦ ind_move₁ t).comp
        ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _)))
      (ContinuousMap.const {x : Ell × Ell // Ortho x} ⟨basisPair, ortho_basisPair⟩) :=
    { toContinuousMap := moveMap move₂ continuous_move₂ fun t _ ↦ ind_move₂ t
      map_zero_left := fun x ↦ Subtype.ext (by
        change gs (move₂ 0 x.1) = gs (move₁ 1 x.1)
        congr 1
        simp [move₁, move₂])
      map_one_left := fun x ↦ Subtype.ext (by
        change gs (move₂ 1 x.1) = basisPair
        have : move₂ 1 x.1 = basisPair := by simp [move₂]
        rw [this, gs_of_ortho ortho_basisPair]) }
  exact ⟨H₁.trans H₂⟩

/-! ### Round circles and orthonormal pairs -/

theorem ortho_points (e : RoundCircles) :
    Ortho (e.1 ((0 : ℝ) : ParamCircle), e.1 ((1 / 4 : ℝ) : ParamCircle)) := by
  obtain ⟨u, v, hu, hv, huv, he⟩ := e.2
  have h0 : e.1 ((0 : ℝ) : ParamCircle) = u := by rw [he]; simp
  have h1 : e.1 ((1 / 4 : ℝ) : ParamCircle) = v := by
    rw [he, show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two,
      Real.sin_pi_div_two, zero_smul, one_smul, zero_add]
  rw [h0, h1]
  exact ⟨hu, hv, huv⟩

/-- The orthonormal pair of a round circle: its points at the times `0` and `1/4`. -/
def pairOf : C(RoundCircles, {x : Ell × Ell // Ortho x}) where
  toFun e := ⟨(e.1 ((0 : ℝ) : ParamCircle), e.1 ((1 / 4 : ℝ) : ParamCircle)), ortho_points e⟩
  continuous_toFun := by
    have h : Continuous fun e : RoundCircles ↦ e.1 := continuous_subtype_val
    exact Continuous.subtype_mk (((continuous_eval_const _).comp h).prodMk
      ((continuous_eval_const _).comp h)) ortho_points

theorem toCircle_re (t : ℝ) : ((AddCircle.toCircle (t : ParamCircle) : Circle) : ℂ).re =
    Real.cos (2 * Real.pi * t) := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one, Complex.exp_ofReal_mul_I_re]

theorem toCircle_im (t : ℝ) : ((AddCircle.toCircle (t : ParamCircle) : Circle) : ℂ).im =
    Real.sin (2 * Real.pi * t) := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one, Complex.exp_ofReal_mul_I_im]

/-- The round circle of an orthonormal pair, as a loop. -/
def loopOf (x : Ell × Ell) : C(ParamCircle, Ell) where
  toFun t := ((AddCircle.toCircle t : Circle) : ℂ).re • x.1 + ((AddCircle.toCircle t : Circle) : ℂ).im • x.2
  continuous_toFun := by
    have h : Continuous fun t : ParamCircle ↦ ((AddCircle.toCircle t : Circle) : ℂ) :=
      continuous_subtype_val.comp AddCircle.continuous_toCircle
    exact ((Complex.continuous_re.comp h).smul continuous_const).add
      ((Complex.continuous_im.comp h).smul continuous_const)

theorem loopOf_coe (x : Ell × Ell) (t : ℝ) : loopOf x (t : ParamCircle) =
    Real.cos (2 * Real.pi * t) • x.1 + Real.sin (2 * Real.pi * t) • x.2 := by
  change ((AddCircle.toCircle (t : ParamCircle) : Circle) : ℂ).re • x.1 + ((AddCircle.toCircle (t : ParamCircle) : Circle) : ℂ).im • x.2 = _
  rw [toCircle_re, toCircle_im]

/-- The round circle of an orthonormal pair. -/
def circleOf : C({x : Ell × Ell // Ortho x}, RoundCircles) where
  toFun x := ⟨loopOf x.1, x.1.1, x.1.2, x.2.1, x.2.2.1, x.2.2.2, loopOf_coe x.1⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    have h : Continuous fun q : {x : Ell × Ell // Ortho x} × ParamCircle ↦
        ((AddCircle.toCircle q.2 : Circle) : ℂ) :=
      continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_snd)
    exact ((Complex.continuous_re.comp h).smul
      (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).add
      ((Complex.continuous_im.comp h).smul
        (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))

theorem circleOf_pairOf : circleOf.comp pairOf = ContinuousMap.id RoundCircles := by
  refine ContinuousMap.ext fun e ↦ Subtype.ext (ContinuousMap.ext fun t ↦ ?_)
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
  obtain ⟨u, v, hu, hv, huv, he⟩ := e.2
  have h0 : e.1 ((0 : ℝ) : ParamCircle) = u := by rw [he]; simp
  have h1 : e.1 ((1 / 4 : ℝ) : ParamCircle) = v := by
    rw [he, show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two,
      Real.sin_pi_div_two, zero_smul, one_smul, zero_add]
  refine (loopOf_coe _ s).trans (Eq.trans ?_ (he s).symm)
  change Real.cos (2 * Real.pi * s) • e.1 ((0 : ℝ) : ParamCircle) +
    Real.sin (2 * Real.pi * s) • e.1 ((1 / 4 : ℝ) : ParamCircle) = _
  rw [h0, h1]

/-- **The space of round circles is contractible.** -/
theorem contractibleSpace_roundCircles : ContractibleSpace RoundCircles := by
  rw [contractible_iff_id_nullhomotopic, ← circleOf_pairOf]
  exact (nullhomotopic_ortho.comp_right circleOf).comp_left pairOf

end RecipLen.Odd
