-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.LoopCross.Contractible

/-!
Two homotopies of the space of round circles which commute with the changes of parameter: from the
identity to an isometry onto every second coordinate, by a path of injective linear maps and the
polar decomposition of frames, and from there to a second circle in the complementary coordinates.
-/

@[expose] public section

open scoped Topology unitInterval

noncomputable section

namespace RecipLen

namespace RoundCircles

/-- The inner product of the Hilbert space. -/
local notation "⟪" x ", " y "⟫" => inner ℝ (x : Hilb) (y : Hilb)

/-! ### The action on frames -/

theorem val_eq (e : RoundCircles) (t : ParamCircle) :
    e.1 t = cosC t • fst e + sinC t • snd e :=
  congrArg (fun e' : RoundCircles ↦ e'.1 t) ((isFrame e).2 (isFrame e).1).symm

/-- The numbers `c, s, ε` describe the action of `g` on the frame of a circle. -/
def Turns (g : circleIsometries) (c s ε : ℝ) : Prop :=
  c ^ 2 + s ^ 2 = 1 ∧ ε ^ 2 = 1 ∧ ∀ t, cosC (app g⁻¹ t) = c * cosC t - ε * s * sinC t ∧
    sinC (app g⁻¹ t) = s * cosC t + ε * c * sinC t

theorem exists_turns (g : circleIsometries) : ∃ c s ε : ℝ, Turns g c s ε := by
  obtain ⟨s, hs⟩ := g⁻¹.2
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective s
  have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * r)
  rcases hs with hs | hs
  · refine ⟨_, _, 1, hcs, one_pow 2, fun t ↦ ?_⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
    change cosC (g⁻¹.1 _) = _ ∧ sinC (g⁻¹.1 _) = _
    rw [hs]
    change Real.cos (2 * Real.pi * (r + x)) = Real.cos (2 * Real.pi * r) * Real.cos (2 * Real.pi * x)
      - 1 * Real.sin (2 * Real.pi * r) * Real.sin (2 * Real.pi * x) ∧
      Real.sin (2 * Real.pi * (r + x)) = Real.sin (2 * Real.pi * r) * Real.cos (2 * Real.pi * x)
      + 1 * Real.cos (2 * Real.pi * r) * Real.sin (2 * Real.pi * x)
    rw [mul_add, Real.cos_add, Real.sin_add]
    constructor <;> ring
  · refine ⟨_, _, -1, hcs, by norm_num, fun t ↦ ?_⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
    change cosC (g⁻¹.1 _) = _ ∧ sinC (g⁻¹.1 _) = _
    rw [hs]
    change Real.cos (2 * Real.pi * (r - x)) = Real.cos (2 * Real.pi * r) * Real.cos (2 * Real.pi * x)
      - (-1) * Real.sin (2 * Real.pi * r) * Real.sin (2 * Real.pi * x) ∧
      Real.sin (2 * Real.pi * (r - x)) = Real.sin (2 * Real.pi * r) * Real.cos (2 * Real.pi * x)
      + (-1) * Real.cos (2 * Real.pi * r) * Real.sin (2 * Real.pi * x)
    rw [mul_sub, Real.cos_sub, Real.sin_sub]
    constructor <;> ring

theorem Turns.frame_smul {g : circleIsometries} {c s ε : ℝ} (h : Turns g c s ε) (e : RoundCircles) :
    fst (g • e) = c • fst e + s • snd e ∧ snd (g • e) = ε • (-s • fst e + c • snd e) := by
  have h0 : cosC ((0 : ℝ) : ParamCircle) = 1 ∧ sinC ((0 : ℝ) : ParamCircle) = 0 := by
    change Real.cos (2 * Real.pi * 0) = 1 ∧ Real.sin (2 * Real.pi * 0) = 0
    simp
  have h1 : cosC ((1 / 4 : ℝ) : ParamCircle) = 0 ∧ sinC ((1 / 4 : ℝ) : ParamCircle) = 1 := by
    change Real.cos (2 * Real.pi * (1 / 4)) = 0 ∧ Real.sin (2 * Real.pi * (1 / 4)) = 1
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring]
    simp
  constructor
  · change e.1 (app g⁻¹ _) = _
    rw [val_eq, (h.2.2 _).1, (h.2.2 _).2, h0.1, h0.2]
    module
  · change e.1 (app g⁻¹ _) = _
    rw [val_eq, (h.2.2 _).1, (h.2.2 _).2, h1.1, h1.2]
    module

theorem Turns.ofFrame_eq {g : circleIsometries} {c s ε : ℝ} (h : Turns g c s ε) {a b a' b' : Hilb}
    (hab : IsFrame a b) (hab' : IsFrame a' b') (ea : a' = c • a + s • b)
    (eb : b' = ε • (-s • a + c • b)) : ofFrame a' b' hab' = g • ofFrame a b hab := by
  subst ea eb
  refine Subtype.ext (ContinuousMap.ext fun t ↦ ?_)
  change cosC t • (c • a + s • b) + sinC t • (ε • (-s • a + c • b)) =
    cosC (app g⁻¹ t) • a + sinC (app g⁻¹ t) • b
  rw [(h.2.2 t).1, (h.2.2 t).2]
  module

/-! ### Isometries onto a part of the coordinates -/

/-- The isometry which moves the coordinate `i` to the place `ν i`. -/
def spread (ν : ℕ → ℕ) (hν : Function.Injective ν) : Hilb →ₗᵢ[ℝ] Hilb :=
  (orthonormal_unitVec.comp ν hν).orthogonalFamily.linearIsometry

theorem hasSum_spread {ν : ℕ → ℕ} (hν : Function.Injective ν) (x : Hilb) (i : ℕ) :
    HasSum (fun j : ℕ ↦ x j * if i = ν j then 1 else 0) (spread ν hν x i) := by
  have h := (innerSL ℝ (unitVec i)).hasSum
    ((orthonormal_unitVec.comp ν hν).orthogonalFamily.hasSum_linearIsometry x)
  have e : (fun j : ℕ ↦ x j * if i = ν j then (1 : ℝ) else 0) = fun j : ℕ ↦ innerSL ℝ (unitVec i)
      (LinearIsometry.toSpanSingleton ℝ Hilb ((orthonormal_unitVec.comp ν hν).1 j) (x j)) := by
    funext j
    rw [innerSL_apply_apply, LinearIsometry.toSpanSingleton_apply, inner_smul_right, inner_unitVec]
    exact congrArg (x j * ·) (unitVec_apply (ν j) i).symm
  rw [e, ← inner_unitVec i (spread ν hν x)]
  exact h

theorem spread_of_forall_ne {ν : ℕ → ℕ} (hν : Function.Injective ν) (x : Hilb) {i : ℕ}
    (hi : ∀ j, i ≠ ν j) : spread ν hν x i = 0 := by
  refine (hasSum_spread hν x i).unique ?_
  convert hasSum_zero with j
  rw [ite_eq_right (hi _), mul_zero]

theorem spread_apply {ν : ℕ → ℕ} (hν : Function.Injective ν) (x : Hilb) (i : ℕ) :
    spread ν hν x (ν i) = x i := by
  refine (hasSum_spread hν x (ν i)).unique ?_
  have h := hasSum_single (f := fun j : ℕ ↦ x j * if ν i = ν j then (1 : ℝ) else 0) i
    fun j hj ↦ by rw [ite_eq_right fun h ↦ hj (hν h).symm, mul_zero]
  simpa using h

/-- The isometry onto the even coordinates. -/
def toEven : Hilb →ₗᵢ[ℝ] Hilb := spread (fun i ↦ 2 * i) fun _ _ h ↦ by simpa using h

/-- The isometry onto the odd coordinates. -/
def toOdd : Hilb →ₗᵢ[ℝ] Hilb := spread (fun i ↦ 2 * i + 1) fun _ _ h ↦ by simpa using h

theorem inner_toEven_toOdd (x y : Hilb) : ⟪toEven x, toOdd y⟫ = 0 := by
  rw [lp.inner_eq_tsum]
  refine (tsum_congr fun i ↦ ?_).trans tsum_zero
  rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
  · rw [show toOdd y (2 * j) = 0 from spread_of_forall_ne _ _ fun j ↦ by omega, inner_zero_right]
  · rw [show toEven x (2 * j + 1) = 0 from spread_of_forall_ne _ _ fun j ↦ by omega,
      inner_zero_left]

/-- The straight path from the identity to the isometry onto the even coordinates. -/
def move (s : ℝ) : Hilb →ₗ[ℝ] Hilb := (1 - s) • LinearMap.id + s • toEven.toLinearMap

theorem move_apply (s : ℝ) (x : Hilb) : move s x = (1 - s) • x + s • toEven x := rfl

theorem eq_zero_of_toEven_eq_neg {x : Hilb} (h : toEven x = -x) : x = 0 := by
  have h' : ∀ i, toEven x i = -x i := fun i ↦ by rw [h]; rfl
  have key : ∀ i, x i = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      have h1 := h' i
      rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
      · rw [show toEven x (2 * j) = x j from spread_apply _ x j] at h1
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · have h2 : x 0 = -x 0 := h1
          change x 0 = 0
          linarith
        · rw [ih j (by omega)] at h1
          linarith
      · rw [show toEven x (2 * j + 1) = 0 from spread_of_forall_ne _ _ fun j ↦ by omega] at h1
        linarith
  exact lp.ext (funext key)

theorem eq_zero_of_move {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {x : Hilb} (h : move s x = 0) :
    x = 0 := by
  by_contra hx
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h2 : (1 - s) • x = -(s • toEven x) := eq_neg_of_add_eq_zero_left h
  have h3 := congrArg norm h2
  rw [norm_neg, norm_smul, norm_smul, toEven.norm_map, Real.norm_of_nonneg (by linarith),
    Real.norm_of_nonneg h0] at h3
  have h4 : 1 - s = s := mul_right_cancel₀ hn.ne' h3
  have h5 : s ≠ 0 := by intro h; linarith
  refine hx (eq_zero_of_toEven_eq_neg ?_)
  rw [h4, ← smul_neg] at h2
  have h6 : x = -toEven x := smul_right_injective Hilb h5 h2
  exact neg_eq_iff_eq_neg.1 h6.symm

/-! ### The polar decomposition of a frame -/

/-- The square root of the Gram determinant. -/
def gramRoot (a b : Hilb) : ℝ := √(⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2)

/-- The trace of the square root of the Gram matrix. -/
def gramTrace (a b : Hilb) : ℝ := √(⟪a, a⟫ + ⟪b, b⟫ + 2 * gramRoot a b)

/-- The first vector of `(a, b) (Gram matrix)^(-1/2)`. -/
def polarFst (a b : Hilb) : Hilb :=
  (gramTrace a b * gramRoot a b)⁻¹ • ((⟪b, b⟫ + gramRoot a b) • a - ⟪a, b⟫ • b)

/-- The second vector of `(a, b) (Gram matrix)^(-1/2)`. -/
def polarSnd (a b : Hilb) : Hilb :=
  (gramTrace a b * gramRoot a b)⁻¹ • ((⟪a, a⟫ + gramRoot a b) • b - ⟪a, b⟫ • a)

theorem gram_pos {a b : Hilb} (ha : a ≠ 0) (hw : ⟪a, a⟫ • b - ⟪a, b⟫ • a ≠ 0) :
    0 < ⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2 := by
  have h1 : 0 < ⟪a, a⟫ := real_inner_self_pos.2 ha
  have h2 := real_inner_self_pos.2 hw
  have h3 : ⟪⟪a, a⟫ • b - ⟪a, b⟫ • a, ⟪a, a⟫ • b - ⟪a, b⟫ • a⟫ =
      ⟪a, a⟫ * (⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2) := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm a b]
    ring
  rw [h3] at h2
  exact pos_of_mul_pos_right h2 h1.le

theorem gramTrace_mul_gramRoot_pos {a b : Hilb} (h : 0 < ⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2) :
    0 < gramTrace a b * gramRoot a b := by
  have h1 : 0 < gramRoot a b := Real.sqrt_pos.2 h
  have ha : 0 ≤ ⟪a, a⟫ := real_inner_self_nonneg
  have hb : 0 ≤ ⟪b, b⟫ := real_inner_self_nonneg
  exact mul_pos (Real.sqrt_pos.2 (by linarith)) h1

theorem isFrame_polar {a b : Hilb} (h : 0 < ⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2) :
    IsFrame (polarFst a b) (polarSnd a b) := by
  have hk := gramTrace_mul_gramRoot_pos h
  have h1 : gramRoot a b ^ 2 = ⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2 := Real.sq_sqrt h.le
  have h2 : gramTrace a b ^ 2 = ⟪a, a⟫ + ⟪b, b⟫ + 2 * gramRoot a b := by
    have ha : 0 ≤ ⟪a, a⟫ := real_inner_self_nonneg
    have hb : 0 ≤ ⟪b, b⟫ := real_inner_self_nonneg
    exact Real.sq_sqrt (by have := Real.sqrt_nonneg (⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2); unfold gramRoot; linarith)
  have key : ∀ x : Hilb, ⟪x, x⟫ = (gramTrace a b * gramRoot a b) ^ 2 →
      ‖(gramTrace a b * gramRoot a b)⁻¹ • x‖ = 1 := by
    intro x hx
    rw [real_inner_self_eq_norm_sq] at hx
    have hx' : ‖x‖ = gramTrace a b * gramRoot a b :=
      (pow_left_inj₀ (norm_nonneg _) hk.le two_ne_zero).1 hx
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hk.le, hx', inv_mul_cancel₀ hk.ne']
  refine ⟨key _ ?_, key _ ?_, ?_⟩
  · simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm a b]
    rw [mul_pow, h2]
    linear_combination (-⟪a, a⟫ + ⟪a, a⟫ - (⟪b, b⟫ + 2 * gramRoot a b) - ⟪a, a⟫) * h1 + ⟪a, a⟫ * h1
  · simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm a b]
    rw [mul_pow, h2]
    linear_combination (-(⟪a, a⟫ + 2 * gramRoot a b)) * h1
  · unfold polarFst polarSnd
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm a b]
    linear_combination ((gramTrace a b * gramRoot a b)⁻¹ ^ 2 * ⟪a, b⟫) * h1

theorem polar_of_isFrame {a b : Hilb} (h : IsFrame a b) : polarFst a b = a ∧ polarSnd a b = b := by
  have h1 : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h.1]; norm_num
  have h2 : ⟪b, b⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h.2.1]; norm_num
  have h3 : gramRoot a b = 1 := by rw [gramRoot, h1, h2, h.2.2]; norm_num
  have h4 : gramTrace a b = 2 := by
    rw [gramTrace, h1, h2, h3, show (1 + 1 + 2 * 1 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  constructor
  · rw [polarFst, h2, h3, h4, h.2.2]; module
  · rw [polarSnd, h1, h3, h4, h.2.2]; module

/-- The polar decomposition commutes with the changes of parameter. -/
theorem polar_turn {c s ε : ℝ} (h : c ^ 2 + s ^ 2 = 1) (hε : ε ^ 2 = 1) (a b : Hilb) :
    polarFst (c • a + s • b) (ε • (-s • a + c • b)) = c • polarFst a b + s • polarSnd a b ∧
      polarSnd (c • a + s • b) (ε • (-s • a + c • b)) =
        ε • (-s • polarFst a b + c • polarSnd a b) := by
  have h1 : ⟪c • a + s • b, c • a + s • b⟫ =
      c ^ 2 * ⟪a, a⟫ + 2 * c * s * ⟪a, b⟫ + s ^ 2 * ⟪b, b⟫ := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm a b]
    ring
  have h2 : ⟪ε • (-s • a + c • b), ε • (-s • a + c • b)⟫ =
      s ^ 2 * ⟪a, a⟫ - 2 * c * s * ⟪a, b⟫ + c ^ 2 * ⟪b, b⟫ := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm a b]
    linear_combination (s ^ 2 * ⟪a, a⟫ - 2 * c * s * ⟪a, b⟫ + c ^ 2 * ⟪b, b⟫) * hε
  have h3 : ⟪c • a + s • b, ε • (-s • a + c • b)⟫ =
      ε * (-c * s * ⟪a, a⟫ + (c ^ 2 - s ^ 2) * ⟪a, b⟫ + c * s * ⟪b, b⟫) := by
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm a b]
    ring
  have h4 : gramRoot (c • a + s • b) (ε • (-s • a + c • b)) = gramRoot a b := by
    unfold gramRoot
    rw [h1, h2, h3]
    congr 1
    linear_combination (-(-c * s * ⟪a, a⟫ + (c ^ 2 - s ^ 2) * ⟪a, b⟫ + c * s * ⟪b, b⟫) ^ 2) * hε +
      ((⟪a, a⟫ * ⟪b, b⟫ - ⟪a, b⟫ ^ 2) * (c ^ 2 + s ^ 2 + 1)) * h
  have h5 : gramTrace (c • a + s • b) (ε • (-s • a + c • b)) = gramTrace a b := by
    unfold gramTrace
    rw [h1, h2, h4]
    congr 1
    linear_combination (⟪a, a⟫ + ⟪b, b⟫) * h
  unfold polarFst polarSnd
  rw [h1, h2, h3, h4, h5]
  generalize (gramTrace a b * gramRoot a b)⁻¹ = κ
  generalize gramRoot a b = δ
  generalize ⟪a, a⟫ = α
  generalize ⟪b, b⟫ = γ
  generalize ⟪a, b⟫ = β
  have comb : ∀ {x y x' y' : ℝ}, x = x' → y = y' → x • a + y • b = x' • a + y' • b := by
    rintro _ _ _ _ rfl rfl; rfl
  constructor
  · refine Eq.trans ?_ ((comb (x := κ * (c * ((s ^ 2 * α - 2 * c * s * β + c ^ 2 * γ) + δ) +
      ε ^ 2 * (-c * s * α + (c ^ 2 - s ^ 2) * β + c * s * γ) * s))
      (y := κ * (s * ((s ^ 2 * α - 2 * c * s * β + c ^ 2 * γ) + δ) -
      ε ^ 2 * (-c * s * α + (c ^ 2 - s ^ 2) * β + c * s * γ) * c))
      (x' := κ * (c * (γ + δ) - s * β)) (y' := κ * (s * (α + δ) - c * β)) ?_ ?_).trans ?_)
    · module
    · linear_combination (κ * (c * γ - s * β)) * h +
        (κ * s * (-c * s * α + (c ^ 2 - s ^ 2) * β + c * s * γ)) * hε
    · linear_combination (κ * (s * α - c * β)) * h -
        (κ * c * (-c * s * α + (c ^ 2 - s ^ 2) * β + c * s * γ)) * hε
    · module
  · refine Eq.trans ?_ ((comb (x := κ * ε * (-s * ((c ^ 2 * α + 2 * c * s * β + s ^ 2 * γ) + δ) -
      (-c * s * α + (c ^ 2 - s ^ 2) * β + c * s * γ) * c))
      (y := κ * ε * (c * ((c ^ 2 * α + 2 * c * s * β + s ^ 2 * γ) + δ) -
      (-c * s * α + (c ^ 2 - s ^ 2) * β + c * s * γ) * s))
      (x' := κ * ε * (-s * (γ + δ) - c * β)) (y' := κ * ε * (c * (α + δ) + s * β)) ?_ ?_).trans ?_)
    · module
    · linear_combination (-(κ * ε * (s * γ + c * β))) * h
    · linear_combination (κ * ε * (c * α + s * β)) * h
    · module

/-! ### The two homotopies -/

theorem gram_move_pos (s : I) {x y : Hilb} (h : IsFrame x y) :
    0 < ⟪move s x, move s x⟫ * ⟪move s y, move s y⟫ - ⟪move s x, move s y⟫ ^ 2 := by
  have hx : x ≠ 0 := norm_ne_zero_iff.1 (by rw [h.1]; exact one_ne_zero)
  have ha : move s x ≠ 0 := fun h' ↦ hx (eq_zero_of_move s.2.1 s.2.2 h')
  refine gram_pos ha fun h' ↦ ha ?_
  rw [← map_smul, ← map_smul, ← map_sub] at h'
  have h1 := congrArg (inner ℝ y) (eq_zero_of_move s.2.1 s.2.2 h')
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm x y, h.2.2,
    real_inner_self_eq_norm_sq y, h.2.1, inner_zero_right] at h1
  exact (inner_self_eq_zero (𝕜 := ℝ)).1 (by linarith)

theorem continuous_move {Z : Type} [TopologicalSpace Z] {s : Z → ℝ} {x : Z → Hilb}
    (hs : Continuous s) (hx : Continuous x) : Continuous fun z ↦ move (s z) (x z) := by
  have h1 : Continuous fun z ↦ toEven (x z) := toEven.continuous.comp hx
  exact ((continuous_const.sub hs).smul hx).add (hs.smul h1)

theorem continuous_polar {Z : Type} [TopologicalSpace Z] {a b : Z → Hilb} (ca : Continuous a)
    (cb : Continuous b) (h : ∀ z, 0 < ⟪a z, a z⟫ * ⟪b z, b z⟫ - ⟪a z, b z⟫ ^ 2) :
    (Continuous fun z ↦ polarFst (a z) (b z)) ∧ Continuous fun z ↦ polarSnd (a z) (b z) := by
  have caa : Continuous fun z ↦ ⟪a z, a z⟫ := ca.inner ca
  have cbb : Continuous fun z ↦ ⟪b z, b z⟫ := cb.inner cb
  have cab : Continuous fun z ↦ ⟪a z, b z⟫ := ca.inner cb
  have cδ : Continuous fun z ↦ gramRoot (a z) (b z) := ((caa.mul cbb).sub (cab.pow 2)).sqrt
  have cτ : Continuous fun z ↦ gramTrace (a z) (b z) :=
    ((caa.add cbb).add (continuous_const.mul cδ)).sqrt
  have cκ := (cτ.mul cδ).inv₀ fun z ↦ (gramTrace_mul_gramRoot_pos (h z)).ne'
  exact ⟨cκ.smul (((cbb.add cδ).smul ca).sub (cab.smul cb)),
    cκ.smul (((caa.add cδ).smul cb).sub (cab.smul ca))⟩

/-- The first homotopy: from the identity to the isometry onto the even coordinates. -/
def spreading : C(I × RoundCircles, RoundCircles) where
  toFun p := ofFrame (polarFst (move p.1 (fst p.2)) (move p.1 (snd p.2)))
    (polarSnd (move p.1 (fst p.2)) (move p.1 (snd p.2)))
    (isFrame_polar (gram_move_pos p.1 (isFrame p.2).1))
  continuous_toFun := by
    have ca : Continuous fun p : I × RoundCircles ↦ move p.1 (fst p.2) :=
      continuous_move (continuous_subtype_val.comp continuous_fst)
        (continuous_fst'.comp continuous_snd)
    have cb : Continuous fun p : I × RoundCircles ↦ move p.1 (snd p.2) :=
      continuous_move (continuous_subtype_val.comp continuous_fst)
        (continuous_snd'.comp continuous_snd)
    have h := continuous_polar ca cb fun p ↦ gram_move_pos p.1 (isFrame p.2).1
    exact continuous_ofFrame h.1 h.2 _

theorem spreading_smul (g : circleIsometries) (s : I) (e : RoundCircles) :
    spreading (s, g • e) = g • spreading (s, e) := by
  obtain ⟨c, ν, ε, h⟩ := exists_turns g
  have h1 := polar_turn h.1 h.2.1 (move s (fst e)) (move s (snd e))
  have ea : move s (fst (g • e)) = c • move s (fst e) + ν • move s (snd e) := by
    rw [(h.frame_smul e).1, map_add, map_smul, map_smul]
  have eb : move s (snd (g • e)) = ε • (-ν • move s (fst e) + c • move s (snd e)) := by
    rw [(h.frame_smul e).2, map_smul, map_add, map_smul, map_smul]
  exact h.ofFrame_eq (isFrame_polar (gram_move_pos s (isFrame e).1))
    (isFrame_polar (gram_move_pos s (isFrame (g • e)).1)) ((congrArg₂ polarFst ea eb).trans h1.1)
    ((congrArg₂ polarSnd ea eb).trans h1.2)

theorem spreading_zero (e : RoundCircles) : spreading (0, e) = e := by
  obtain ⟨hf, he⟩ := isFrame e
  have h0 : ∀ x : Hilb, move ((0 : I) : ℝ) x = x := fun x ↦ by simp [move_apply]
  refine Eq.trans ?_ (he hf)
  exact ofFrame_congr ((congrArg₂ polarFst (h0 _) (h0 _)).trans (polar_of_isFrame hf).1)
    ((congrArg₂ polarSnd (h0 _) (h0 _)).trans (polar_of_isFrame hf).2)
    (isFrame_polar (gram_move_pos 0 hf)) hf

theorem isFrame_map (L : Hilb →ₗᵢ[ℝ] Hilb) {x y : Hilb} (h : IsFrame x y) : IsFrame (L x) (L y) :=
  ⟨by rw [L.norm_map, h.1], by rw [L.norm_map, h.2.1], by rw [L.inner_map_map, h.2.2]⟩

theorem isFrame_mix {x y x' y' : Hilb} (h : IsFrame x y) (h' : IsFrame x' y') (θ : ℝ) :
    IsFrame (Real.cos θ • toEven x + Real.sin θ • toOdd x')
      (Real.cos θ • toEven y + Real.sin θ • toOdd y') := by
  have h1 := isFrame_map toEven h
  have h2 := isFrame_map toOdd h'
  refine ⟨norm_comb_eq_one h1.1 h2.1 (inner_toEven_toOdd _ _) (Real.cos_sq_add_sin_sq θ),
    norm_comb_eq_one h1.2.1 h2.2.1 (inner_toEven_toOdd _ _) (Real.cos_sq_add_sin_sq θ), ?_⟩
  have h3 : ⟪toOdd x', toEven y⟫ = 0 := by rw [real_inner_comm]; exact inner_toEven_toOdd _ _
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h1.2.2, h2.2.2, h3,
    inner_toEven_toOdd, mul_zero, add_zero]

/-- The second homotopy: from a circle in the even coordinates to a second one in the odd
coordinates. -/
def mixing : C(I × (RoundCircles × RoundCircles), RoundCircles) where
  toFun p := ofFrame _ _ (isFrame_mix (isFrame p.2.1).1 (isFrame p.2.2).1 (Real.pi / 2 * p.1))
  continuous_toFun := by
    have h1 := toEven.continuous
    have h2 := toOdd.continuous
    have h3 := continuous_fst'
    have h4 := continuous_snd'
    exact continuous_ofFrame (by fun_prop) (by fun_prop) _

theorem mixing_smul (g : circleIsometries) (s : I) (e e' : RoundCircles) :
    mixing (s, g • e, g • e') = g • mixing (s, e, e') := by
  obtain ⟨c, ν, ε, h⟩ := exists_turns g
  refine h.ofFrame_eq (isFrame_mix (isFrame e).1 (isFrame e').1 _)
    (isFrame_mix (isFrame (g • e)).1 (isFrame (g • e')).1 _) ?_ ?_
  · dsimp only
    rw [(h.frame_smul e).1, (h.frame_smul e').1]
    simp only [map_add, map_smul]
    module
  · dsimp only
    rw [(h.frame_smul e).2, (h.frame_smul e').2]
    simp only [map_add, map_smul]
    module

theorem spreading_one (e e' : RoundCircles) : spreading (1, e) = mixing (0, e, e') := by
  obtain ⟨hf, -⟩ := isFrame e
  have h1 : ∀ x : Hilb, move ((1 : I) : ℝ) x = toEven x := fun x ↦ by simp [move_apply]
  have h2 := polar_of_isFrame (isFrame_map toEven hf)
  refine ofFrame_congr ((congrArg₂ polarFst (h1 _) (h1 _)).trans (h2.1.trans ?_))
    ((congrArg₂ polarSnd (h1 _) (h1 _)).trans (h2.2.trans ?_))
    (isFrame_polar (gram_move_pos 1 hf)) (isFrame_mix hf (isFrame e').1 _)
  · simp
  · simp

theorem mixing_one (e e' e'' : RoundCircles) : mixing (1, e, e') = mixing (1, e'', e') := by
  refine ofFrame_congr ?_ ?_ (isFrame_mix (isFrame e).1 (isFrame e').1 _)
    (isFrame_mix (isFrame e'').1 (isFrame e').1 _)
  · simp
  · simp

end RoundCircles

end RecipLen
