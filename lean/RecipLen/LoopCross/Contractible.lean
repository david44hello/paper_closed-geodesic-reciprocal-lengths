-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Action
public import Mathlib.Topology.Homotopy.Contractible

/-!
The space of parametrized round circles in the Hilbert space is contractible. The proof moves a
frame `(x, y)` along `(1 - s) x + s T x`, with the shift `T` by two places, makes it orthonormal
again, and then turns `(T x, T y)` into the first two unit vectors.
-/

@[expose] public section

open scoped Topology unitInterval

noncomputable section

namespace RecipLen

namespace RoundCircles

/-- The Hilbert space of the square summable sequences. -/
abbrev Hilb : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-! ### Unit vectors and the shift -/

/-- The unit vectors. -/
def unitVec (i : ℕ) : Hilb := lp.single 2 i (1 : ℝ)

theorem unitVec_apply (i j : ℕ) : unitVec i j = if j = i then 1 else 0 := by
  rw [unitVec, lp.coeFn_single, Pi.single_apply]

theorem inner_unitVec (i : ℕ) (x : Hilb) : inner ℝ (unitVec i) x = x i := by
  rw [unitVec, lp.inner_single_left]; simp

theorem orthonormal_unitVec : Orthonormal ℝ unitVec := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_unitVec, unitVec_apply]

theorem orthonormal_shifted : Orthonormal ℝ fun i : ℕ ↦ unitVec (i + 2) :=
  orthonormal_unitVec.comp _ fun _ _ h ↦ by simpa using h

/-- The shift by two places, an isometry of the Hilbert space into itself. -/
def shift : Hilb →ₗᵢ[ℝ] Hilb := orthonormal_shifted.orthogonalFamily.linearIsometry

theorem hasSum_shift (x : Hilb) (i : ℕ) :
    HasSum (fun j : ℕ ↦ x j * if i = j + 2 then 1 else 0) (shift x i) := by
  have h := (innerSL ℝ (unitVec i)).hasSum
    (orthonormal_shifted.orthogonalFamily.hasSum_linearIsometry x)
  have e : (fun j : ℕ ↦ x j * if i = j + 2 then (1 : ℝ) else 0) = fun j : ℕ ↦ innerSL ℝ (unitVec i)
      (LinearIsometry.toSpanSingleton ℝ Hilb (orthonormal_shifted.1 j) (x j)) := by
    funext j
    rw [innerSL_apply_apply, LinearIsometry.toSpanSingleton_apply, inner_smul_right, inner_unitVec,
      unitVec_apply]
  rw [e, ← inner_unitVec i (shift x)]
  exact h

theorem shift_low (x : Hilb) {i : ℕ} (hi : i < 2) : shift x i = 0 := by
  refine (hasSum_shift x i).unique ?_
  convert hasSum_zero with j
  rw [ite_eq_right (by omega), mul_zero]

theorem shift_high (x : Hilb) (i : ℕ) : shift x (i + 2) = x i := by
  refine (hasSum_shift x (i + 2)).unique ?_
  have h := hasSum_single (f := fun j : ℕ ↦ x j * if i + 2 = j + 2 then (1 : ℝ) else 0) i
    fun j hj ↦ by rw [ite_eq_right (by omega), mul_zero]
  simpa using h

/-- The shift has no eigenvalue `-1`. -/
theorem eq_zero_of_shift_eq_neg {x : Hilb} (h : shift x = -x) : x = 0 := by
  have h' : ∀ i, shift x i = -x i := fun i ↦ by rw [h]; rfl
  have key : ∀ i, x i = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      rcases lt_or_ge i 2 with hi | hi
      · have := h' i
        rw [shift_low x hi] at this
        linarith
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
        have := h' (j + 2)
        rw [shift_high, ih j (by omega)] at this
        linarith
  exact lp.ext (funext key)

/-- The straight path from the identity to the shift. -/
def path (s : ℝ) (x : Hilb) : Hilb := (1 - s) • x + s • shift x

/-- Every map of the path is injective. -/
theorem eq_zero_of_path {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {x : Hilb} (h : path s x = 0) : x = 0 := by
  by_contra hx
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h2 : (1 - s) • x = -(s • shift x) := eq_neg_of_add_eq_zero_left h
  have h3 := congrArg norm h2
  rw [norm_neg, norm_smul, norm_smul, shift.norm_map, Real.norm_of_nonneg (by linarith),
    Real.norm_of_nonneg h0] at h3
  have h4 : 1 - s = s := mul_right_cancel₀ hn.ne' h3
  have h5 : s ≠ 0 := by intro h; linarith
  refine hx (eq_zero_of_shift_eq_neg ?_)
  rw [h4, ← smul_neg] at h2
  have h6 : x = -shift x := smul_right_injective Hilb h5 h2
  exact neg_eq_iff_eq_neg.1 h6.symm

/-! ### Round circles from frames -/

/-- `t ↦ cos (2 π t)` on the parameter circle. -/
def cosC : C(ParamCircle, ℝ) :=
  ⟨Function.Periodic.lift (f := fun t : ℝ ↦ Real.cos (2 * Real.pi * t)) (c := (1 : ℝ)) fun t ↦ by
    change Real.cos (2 * Real.pi * (t + 1)) = _
    rw [mul_add, mul_one, Real.cos_add_two_pi], continuous_coinduced_dom.2 (by
      change Continuous fun t : ℝ ↦ Real.cos (2 * Real.pi * t); fun_prop)⟩

/-- `t ↦ sin (2 π t)` on the parameter circle. -/
def sinC : C(ParamCircle, ℝ) :=
  ⟨Function.Periodic.lift (f := fun t : ℝ ↦ Real.sin (2 * Real.pi * t)) (c := (1 : ℝ)) fun t ↦ by
    change Real.sin (2 * Real.pi * (t + 1)) = _
    rw [mul_add, mul_one, Real.sin_add_two_pi], continuous_coinduced_dom.2 (by
      change Continuous fun t : ℝ ↦ Real.sin (2 * Real.pi * t); fun_prop)⟩

/-- An orthonormal pair of vectors. -/
def IsFrame (u v : Hilb) : Prop := ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ u v = 0

/-- The round circle of an orthonormal pair. -/
def ofFrame (u v : Hilb) (h : IsFrame u v) : RoundCircles :=
  ⟨⟨fun t ↦ cosC t • u + sinC t • v, by fun_prop⟩, u, v, h.1, h.2.1, h.2.2, fun _ ↦ rfl⟩

theorem ofFrame_congr {u v u' v' : Hilb} (hu : u = u') (hv : v = v') (h : IsFrame u v)
    (h' : IsFrame u' v') : ofFrame u v h = ofFrame u' v' h' := by
  subst hu hv; rfl

theorem continuous_ofFrame {Z : Type} [TopologicalSpace Z] {u v : Z → Hilb} (cu : Continuous u)
    (cv : Continuous v) (h : ∀ z, IsFrame (u z) (v z)) :
    Continuous fun z ↦ ofFrame (u z) (v z) (h z) := by
  refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
  change Continuous fun p : Z × ParamCircle ↦ cosC p.2 • u p.1 + sinC p.2 • v p.1
  fun_prop

/-- The first vector of the frame of a round circle. -/
def fst (e : RoundCircles) : Hilb := e.1 ((0 : ℝ) : ParamCircle)

/-- The second vector of the frame of a round circle. -/
def snd (e : RoundCircles) : Hilb := e.1 ((1 / 4 : ℝ) : ParamCircle)

theorem continuous_fst' : Continuous fst :=
  (continuous_eval_const (F := C(ParamCircle, Hilb)) _).comp continuous_subtype_val

theorem continuous_snd' : Continuous snd :=
  (continuous_eval_const (F := C(ParamCircle, Hilb)) _).comp continuous_subtype_val

theorem isFrame (e : RoundCircles) : IsFrame (fst e) (snd e) ∧
    ∀ h : IsFrame (fst e) (snd e), ofFrame (fst e) (snd e) h = e := by
  obtain ⟨u, v, hu, hv, huv, he⟩ := e.2
  have h0 : fst e = u := by rw [fst, he]; simp
  have h1 : snd e = v := by
    rw [snd, he, show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring]; simp
  rw [h0, h1]
  refine ⟨⟨hu, hv, huv⟩, fun h ↦ Subtype.ext (ContinuousMap.ext fun t ↦ ?_)⟩
  induction t using QuotientAddGroup.induction_on with
  | H t => exact (he t).symm

/-! ### Making a pair orthonormal -/

/-- The first vector, normalized. -/
def gsFst (a : Hilb) : Hilb := ‖a‖⁻¹ • a

/-- The second vector, made orthogonal to the first one. -/
def gsRest (a b : Hilb) : Hilb := b - inner ℝ (gsFst a) b • gsFst a

theorem norm_normalize {a : Hilb} (ha : a ≠ 0) : ‖gsFst a‖ = 1 := by
  rw [gsFst, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 ha)]

theorem isFrame_gs {a b : Hilb} (ha : a ≠ 0) (hb : gsRest a b ≠ 0) :
    IsFrame (gsFst a) (gsFst (gsRest a b)) := by
  refine ⟨norm_normalize ha, norm_normalize hb, ?_⟩
  have h : inner ℝ (gsFst a) (gsRest a b) = 0 := by
    rw [gsRest, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_normalize ha]
    ring
  change inner ℝ (gsFst a) (‖gsRest a b‖⁻¹ • gsRest a b) = 0
  rw [inner_smul_right, h, mul_zero]

theorem gs_of_isFrame {a b : Hilb} (h : IsFrame a b) : gsFst a = a ∧ gsFst (gsRest a b) = b := by
  have h1 : gsFst a = a := by rw [gsFst, h.1, inv_one, one_smul]
  have h2 : gsRest a b = b := by rw [gsRest, h1, h.2.2, zero_smul, sub_zero]
  exact ⟨h1, by rw [h2, gsFst, h.2.1, inv_one, one_smul]⟩

theorem path_ne_zero (s : I) {x y : Hilb} (h : IsFrame x y) :
    path s x ≠ 0 ∧ gsRest (path s x) (path s y) ≠ 0 := by
  have hx : x ≠ 0 := norm_ne_zero_iff.1 (by rw [h.1]; exact one_ne_zero)
  refine ⟨fun h' ↦ hx (eq_zero_of_path s.2.1 s.2.2 h'), fun h' ↦ ?_⟩
  set μ : ℝ := inner ℝ (gsFst (path s x)) (path s y) * ‖path s x‖⁻¹
  have e : gsRest (path s x) (path s y) = path s (y - μ • x) := by
    have e1 : gsRest (path s x) (path s y) = path s y - μ • path s x := by
      change path s y - _ • (‖path s x‖⁻¹ • path s x) = _
      rw [smul_smul]
    rw [e1]
    simp only [path, map_sub, map_smul]
    module
  rw [e] at h'
  have h2 := sub_eq_zero.1 (eq_zero_of_path s.2.1 s.2.2 h')
  have h3 : μ = 0 := by
    have := h.2.2
    rwa [h2, inner_smul_right, real_inner_self_eq_norm_sq, h.1, one_pow, mul_one] at this
  have h4 := h.2.1
  rw [h2, h3, zero_smul, norm_zero] at h4
  exact zero_ne_one h4

/-! ### The two homotopies -/

theorem continuous_path {Z : Type} [TopologicalSpace Z] {s : Z → ℝ} {x : Z → Hilb} (hs : Continuous s)
    (hx : Continuous x) : Continuous fun z ↦ path (s z) (x z) := by
  have := shift.continuous
  unfold path
  fun_prop

theorem continuous_gsFst {Z : Type} [TopologicalSpace Z] {a : Z → Hilb} (ha : Continuous a)
    (h : ∀ z, a z ≠ 0) : Continuous fun z ↦ gsFst (a z) :=
  (ha.norm.inv₀ fun z ↦ norm_ne_zero_iff.2 (h z)).smul ha

/-- The first homotopy: from the identity to the shift. -/
def toShift : C(I × RoundCircles, RoundCircles) where
  toFun p := ofFrame (gsFst (path p.1 (fst p.2))) (gsFst (gsRest (path p.1 (fst p.2))
    (path p.1 (snd p.2)))) (isFrame_gs (path_ne_zero p.1 (isFrame p.2).1).1
      (path_ne_zero p.1 (isFrame p.2).1).2)
  continuous_toFun := by
    have ca : Continuous fun p : I × RoundCircles ↦ path p.1 (fst p.2) :=
      continuous_path (continuous_subtype_val.comp continuous_fst) (continuous_fst'.comp continuous_snd)
    have cb : Continuous fun p : I × RoundCircles ↦ path p.1 (snd p.2) :=
      continuous_path (continuous_subtype_val.comp continuous_fst) (continuous_snd'.comp continuous_snd)
    have cu := continuous_gsFst ca fun p ↦ (path_ne_zero p.1 (isFrame p.2).1).1
    have ci : Continuous fun p : I × RoundCircles ↦
        inner ℝ (gsFst (path p.1 (fst p.2))) (path p.1 (snd p.2)) := cu.inner cb
    have cs : Continuous fun p : I × RoundCircles ↦
        inner ℝ (gsFst (path p.1 (fst p.2))) (path p.1 (snd p.2)) • gsFst (path p.1 (fst p.2)) :=
      ci.smul cu
    have cw : Continuous fun p : I × RoundCircles ↦
        gsRest (path p.1 (fst p.2)) (path p.1 (snd p.2)) := cb.sub cs
    exact continuous_ofFrame cu (continuous_gsFst cw fun p ↦ (path_ne_zero p.1 (isFrame p.2).1).2) _

theorem isFrame_shift {x y : Hilb} (h : IsFrame x y) : IsFrame (shift x) (shift y) :=
  ⟨by rw [shift.norm_map, h.1], by rw [shift.norm_map, h.2.1], by rw [shift.inner_map_map, h.2.2]⟩

theorem isFrame_unitVec : IsFrame (unitVec 0) (unitVec 1) :=
  ⟨orthonormal_unitVec.1 0, orthonormal_unitVec.1 1, orthonormal_unitVec.2 zero_ne_one⟩

theorem isFrame_turn {x y : Hilb} (h : IsFrame x y) (θ : ℝ) :
    IsFrame (Real.cos θ • shift x + Real.sin θ • unitVec 0)
      (Real.cos θ • shift y + Real.sin θ • unitVec 1) := by
  have hs := isFrame_shift h
  have h0 : ∀ (z : Hilb) {i : ℕ}, i < 2 → inner ℝ (shift z) (unitVec i) = 0 := fun z i hi ↦ by
    rw [real_inner_comm, inner_unitVec, shift_low z hi]
  refine ⟨norm_comb_eq_one hs.1 isFrame_unitVec.1 (h0 x (by norm_num)) (Real.cos_sq_add_sin_sq θ),
    norm_comb_eq_one hs.2.1 isFrame_unitVec.2.1 (h0 y (by norm_num)) (Real.cos_sq_add_sin_sq θ), ?_⟩
  have h1 : inner ℝ (unitVec 0) (shift y) = 0 := by rw [real_inner_comm]; exact h0 y (by norm_num)
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hs.2.2,
    h0 x one_lt_two, h1, isFrame_unitVec.2.2, mul_zero, add_zero]

/-- The second homotopy: from the shift to a constant map. -/
def toConst : C(I × RoundCircles, RoundCircles) where
  toFun p := ofFrame _ _ (isFrame_turn (isFrame p.2).1 (Real.pi / 2 * p.1))
  continuous_toFun := by
    have h1 : Continuous fun p : I × RoundCircles ↦ shift (fst p.2) :=
      shift.continuous.comp (continuous_fst'.comp continuous_snd)
    have h2 : Continuous fun p : I × RoundCircles ↦ shift (snd p.2) :=
      shift.continuous.comp (continuous_snd'.comp continuous_snd)
    exact continuous_ofFrame (by fun_prop) (by fun_prop) _

/-- **The space of the round circles is contractible.** -/
instance : ContractibleSpace RoundCircles := by
  rw [contractible_iff_id_nullhomotopic]
  let mid : C(RoundCircles, RoundCircles) := ⟨fun e ↦ toShift (1, e), by fun_prop⟩
  refine ⟨ofFrame _ _ isFrame_unitVec, ContinuousMap.Homotopic.trans (g := mid)
    ⟨{ toContinuousMap := toShift, map_zero_left := fun e ↦ ?_, map_one_left := fun e ↦ rfl }⟩
    ⟨{ toContinuousMap := toConst, map_zero_left := fun e ↦ ?_, map_one_left := fun e ↦ ?_ }⟩⟩
  · obtain ⟨hf, he⟩ := isFrame e
    have h0 : ∀ x : Hilb, path ((0 : I) : ℝ) x = x := fun x ↦ by simp [path]
    refine Eq.trans ?_ (he hf)
    refine ofFrame_congr ?_ ?_ (isFrame_gs (path_ne_zero 0 hf).1 (path_ne_zero 0 hf).2) hf
    · change gsFst (path ((0 : I) : ℝ) (fst e)) = _
      rw [h0]; exact (gs_of_isFrame hf).1
    · change gsFst (gsRest (path ((0 : I) : ℝ) (fst e)) (path ((0 : I) : ℝ) (snd e))) = _
      rw [h0, h0]; exact (gs_of_isFrame hf).2
  · obtain ⟨hf, -⟩ := isFrame e
    have h1 : ∀ x : Hilb, path ((1 : I) : ℝ) x = shift x := fun x ↦ by simp [path]
    refine ofFrame_congr ?_ ?_ (isFrame_turn hf _)
      (isFrame_gs (path_ne_zero 1 hf).1 (path_ne_zero 1 hf).2)
    · change _ = gsFst (path ((1 : I) : ℝ) (fst e))
      rw [h1, (gs_of_isFrame (isFrame_shift hf)).1]; simp
    · change _ = gsFst (gsRest (path ((1 : I) : ℝ) (fst e)) (path ((1 : I) : ℝ) (snd e)))
      rw [h1, h1, (gs_of_isFrame (isFrame_shift hf)).2]; simp
  · exact ofFrame_congr (by simp) (by simp) (isFrame_turn (isFrame e).1 _) isFrame_unitVec

end RoundCircles

end RecipLen
