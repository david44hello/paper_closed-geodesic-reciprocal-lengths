-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Reparam
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
The action of O(2) on the free loop space and on the round circles, by change of parameter, and
the loops fixed by the rotation by 1/p.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace RecipLen

/-! ### Changes of variable in suprema of partition sums -/

namespace Partition

variable {c c' : ℝ → ℝ → ℝ≥0∞} {a b s : ℝ}

/-- A monotone change of variable. -/
theorem V_map_le {φ : ℝ → ℝ} (hφ : Monotone φ) (K : ℝ≥0∞)
    (h : ∀ x y, x ≤ y → c' x y ≤ K * c (φ x) (φ y)) : V c' a b ≤ K * V c (φ a) (φ b) := by
  refine V_le (W := fun y ↦ K * V c (φ a) (φ y)) fun x y hx hxy _ ↦ ?_
  calc K * V c (φ a) (φ x) + c' x y
      ≤ K * V c (φ a) (φ x) + K * c (φ x) (φ y) := add_le_add le_rfl (h x y hxy)
    _ = K * (V c (φ a) (φ x) + c (φ x) (φ y)) := (mul_add _ _ _).symm
    _ ≤ K * V c (φ a) (φ y) := mul_le_mul_right
        ((add_le_add le_rfl (le_V (hφ hxy))).trans (V_add_le (hφ hx) (hφ hxy))) _

/-- A change of variable which reverses the order. -/
theorem V_map_le_anti {φ : ℝ → ℝ} (hφ : Antitone φ)
    (h : ∀ x y, x ≤ y → c' x y ≤ c (φ y) (φ x)) : V c' a b ≤ V c (φ b) (φ a) := by
  refine V_le (W := fun y ↦ V c (φ y) (φ a)) fun x y hx hxy _ ↦ ?_
  rw [add_comm]
  exact (add_le_add ((h x y hxy).trans (le_V (hφ hxy))) le_rfl).trans
    (V_add_le (hφ hxy) (hφ hx))

theorem V_shift (h : ∀ x y, c' x y = c (s + x) (s + y)) :
    V c' a b = V c (s + a) (s + b) := by
  refine le_antisymm ?_ ?_
  · have := V_map_le (c := c) (c' := c') (a := a) (b := b) (φ := fun x ↦ s + x)
      (fun x y hxy ↦ by simpa using hxy) 1 (fun x y _ ↦ by rw [one_mul, h])
    simpa using this
  · have := V_map_le (c := c') (c' := c) (a := s + a) (b := s + b) (φ := fun x ↦ x - s)
      (fun x y hxy ↦ by simpa using hxy) 1 (fun x y _ ↦ by simp [h])
    simpa using this

theorem V_reflect (h : ∀ x y, c' x y = c (s - y) (s - x)) :
    V c' a b = V c (s - b) (s - a) := by
  refine le_antisymm ?_ ?_
  · exact V_map_le_anti (φ := fun x ↦ s - x) (fun x y hxy ↦ sub_le_sub_left hxy s)
      (fun x y _ ↦ (h x y).le)
  · have := V_map_le_anti (c := c') (c' := c) (a := s - b) (b := s - a) (φ := fun x ↦ s - x)
      (fun x y hxy ↦ sub_le_sub_left hxy s) (fun x y _ ↦ by simp [h])
    simpa using this

section Periodic

variable (hc : ∀ x y z, x ≤ y → y ≤ z → c x z ≤ c x y + c y z)
  (hp : ∀ x y, c (1 + x) (1 + y) = c x y)

include hc hp

/-- The value over one period does not depend on the starting point. -/
theorem V_period (h0 : 0 ≤ s) (h1 : s ≤ 1) : V c s (s + 1) = V c 0 1 := by
  rw [← V_add hc h1 (show (1 : ℝ) ≤ s + 1 by linarith), ← V_add hc h0 h1, add_comm]
  congr 1
  have := V_shift (c := c) (c' := c) (s := 1) (a := 0) (b := s) fun x y ↦ (hp x y).symm
  rw [this, add_zero, add_comm s 1]

/-- The value over `p` periods. -/
theorem V_periods (p : ℕ) (h0 : c 0 0 = 0) : V c 0 p = p * V c 0 1 := by
  induction p with
  | zero => simp [V_self h0]
  | succ p ih =>
    have hs : ∀ m : ℕ, ∀ x y, c x y = c (m + x) (m + y) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        intro x y
        rw [ihm, ← hp]
        congr 1 <;> push_cast <;> ring
    have := V_shift (c := c) (c' := c) (s := p) (a := 0) (b := 1) (hs p)
    push_cast
    rw [← V_add hc (show (0 : ℝ) ≤ p by positivity) (show (p : ℝ) ≤ p + 1 by linarith), ih, this,
      add_zero, add_mul, one_mul]

/-- Turning the period. -/
theorem V_turn (h0 : 0 ≤ s) (h1 : s ≤ 1) (h : ∀ x y, c' x y = c (s + x) (s + y)) :
    V c' 0 1 = V c 0 1 := by
  rw [V_shift h, add_zero, V_period hc hp h0 h1]

/-- Turning the period and reversing the direction. -/
theorem V_turn_reflect (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (h : ∀ x y, c' x y = c (s + 1 - y) (s + 1 - x)) : V c' 0 1 = V c 0 1 := by
  rw [V_reflect h, sub_zero, add_sub_cancel_right, V_period hc hp h0 h1]

/-- Running `p` times through the period. -/
theorem V_multiply {p : ℕ} (hp0 : 0 < p) (h0 : c 0 0 = 0) {K : ℝ≥0∞} (hK : K ≠ 0) (hK' : K ≠ ⊤)
    (h : ∀ x y, x ≤ y → c' x y = K * c (p * x) (p * y)) : V c' 0 1 = K * (p * V c 0 1) := by
  have hp1 : (0 : ℝ) < p := by exact_mod_cast hp0
  rw [← V_periods hc hp p h0]
  refine le_antisymm ?_ ?_
  · have := V_map_le (c := c) (c' := c') (a := 0) (b := 1) (φ := fun x ↦ p * x)
      (fun x y hxy ↦ mul_le_mul_of_nonneg_left hxy hp1.le) K (fun x y hxy ↦ (h x y hxy).le)
    simpa using this
  · have := V_map_le (c := c') (c' := c) (a := 0) (b := p) (φ := fun x ↦ x / p)
      (fun x y hxy ↦ div_le_div_of_nonneg_right hxy hp1.le) K⁻¹ (fun x y hxy ↦ by
        rw [h _ _ (div_le_div_of_nonneg_right hxy hp1.le), ← mul_assoc,
          ENNReal.inv_mul_cancel hK hK', one_mul, mul_div_cancel₀ _ hp1.ne',
          mul_div_cancel₀ _ hp1.ne'])
    rw [zero_div, div_self hp1.ne'] at this
    calc K * V c 0 p ≤ K * (K⁻¹ * V c' 0 1) := mul_le_mul_right this _
      _ = V c' 0 1 := by rw [← mul_assoc, ENNReal.mul_inv_cancel hK hK', one_mul]

end Periodic

end Partition

open Partition

/-! ### Rotations and reversal as elements of `O(2)` -/

/-- The rotation `t ↦ s + t`, as an element of `O(2)`. -/
def rot (s : ParamCircle) : circleIsometries :=
  ⟨Homeomorph.addLeft s, s, .inl fun _ ↦ rfl⟩

/-- The reversal `t ↦ -t`, as an element of `O(2)`. -/
def rev : circleIsometries := ⟨reversal, 0, .inr fun t ↦ (zero_sub t).symm⟩

/-- The value of an element of `O(2)` at a point of the parameter circle. -/
def app (g : circleIsometries) (t : ParamCircle) : ParamCircle := g.1 t

theorem app_mul (g h : circleIsometries) (t : ParamCircle) : app (g * h) t = app g (app h t) := rfl

@[simp] theorem app_one (t : ParamCircle) : app 1 t = t := rfl

@[simp] theorem app_inv_app (g : circleIsometries) (t : ParamCircle) : app g⁻¹ (app g t) = t :=
  g.1.symm_apply_apply t

@[simp] theorem app_app_inv (g : circleIsometries) (t : ParamCircle) : app g (app g⁻¹ t) = t :=
  g.1.apply_symm_apply t

@[simp] theorem app_rot (s t : ParamCircle) : app (rot s) t = s + t := rfl

@[simp] theorem app_rev (t : ParamCircle) : app rev t = -t := rfl

theorem circleIsometries_ext {g h : circleIsometries} (H : ∀ t, app g t = app h t) : g = h :=
  Subtype.ext (Homeomorph.ext H)

@[simp] theorem rot_inv (s : ParamCircle) : (rot s)⁻¹ = rot (-s) := by
  rw [inv_eq_iff_mul_eq_one]
  exact circleIsometries_ext fun t ↦ by simp [app_mul]

theorem rot_add (s r : ParamCircle) : rot (s + r) = rot s * rot r :=
  circleIsometries_ext fun t ↦ by simp [app_mul, add_assoc]

@[simp] theorem rot_zero : rot 0 = 1 := circleIsometries_ext fun t ↦ by simp

theorem rev_mul_self : rev * rev = 1 := circleIsometries_ext fun t ↦ by simp [app_mul]

@[simp] theorem rev_inv : rev⁻¹ = rev := by rw [inv_eq_iff_mul_eq_one, rev_mul_self]

theorem rev_mul_rot (s : ParamCircle) : rev * rot s = rot (-s) * rev :=
  circleIsometries_ext fun t ↦ by simp [app_mul]; abel

/-- Every element of `O(2)` is a rotation, or the reversal followed by a rotation. -/
theorem eq_rot_or (g : circleIsometries) : ∃ s, g = rot s ∨ g = rot s * rev := by
  obtain ⟨s, h | h⟩ := g.2
  · exact ⟨s, .inl (circleIsometries_ext h)⟩
  · exact ⟨s, .inr (circleIsometries_ext fun t ↦ (h t).trans (sub_eq_add_neg s t))⟩

/-- An element of `O(2)` as a continuous map. -/
def appMap (g : circleIsometries) : C(ParamCircle, ParamCircle) := ⟨app g, g.1.continuous⟩

@[simp] theorem appMap_apply (g : circleIsometries) (t : ParamCircle) : appMap g t = app g t := rfl

/-- The map `t ↦ p t` of the parameter circle. -/
def multiply (p : ℕ) : C(ParamCircle, ParamCircle) := ⟨fun t ↦ p • t, continuous_nsmul p⟩

@[simp] theorem multiply_apply (p : ℕ) (t : ParamCircle) : multiply p t = p • t := rfl

namespace FinslerMetric

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

/-! ### Energy and length are invariant -/

theorem ce_shift (f : ℝ → M) (s x y : ℝ) :
    ce F.dist (fun t ↦ f (s + t)) x y = ce F.dist f (s + x) (s + y) := by
  simp [ce]

theorem ce_reflect (f : ℝ → M) (s x y : ℝ) :
    ce F.dist (fun t ↦ f (s - t)) x y = ce F.dist f (s - y) (s - x) := by
  simp [ce, F.dist_comm' (f (s - y))]

theorem curve_period (γ : C(ParamCircle, M)) (t : ℝ) : curve γ (1 + t) = curve γ t := by
  simp only [curve, AddCircle.coe_add, AddCircle.coe_period, zero_add]

/-- A quantity of partition type which does not change under shifts and reflections of the
parameter is invariant under `O(2)`. -/
theorem V_comp (κ : (ℝ → M) → ℝ → ℝ → ℝ≥0∞)
    (hc : ∀ f x y z, x ≤ y → y ≤ z → κ f x z ≤ κ f x y + κ f y z)
    (hs : ∀ f s x y, κ (fun t ↦ f (s + t)) x y = κ f (s + x) (s + y))
    (hr : ∀ f s x y, κ (fun t ↦ f (s - t)) x y = κ f (s - y) (s - x))
    (γ : C(ParamCircle, M)) (g : circleIsometries) :
    V (κ (curve (γ.comp (appMap g)))) 0 1 = V (κ (curve γ)) 0 1 := by
  have hper : ∀ x y, κ (curve γ) (1 + x) (1 + y) = κ (curve γ) x y := fun x y ↦ by
    rw [← hs]; congr 1; exact funext (curve_period γ)
  obtain ⟨s, hs' | hs'⟩ := g.2
  · obtain ⟨r, hr', rfl⟩ := AddCircle.eq_coe_Ico s
    refine V_turn (hc _) hper hr'.1 hr'.2.le fun x y ↦ ?_
    rw [← hs]; congr 1; funext t
    change γ (g.1 t) = γ _
    rw [hs', AddCircle.coe_add]
  · obtain ⟨r, hr', rfl⟩ := AddCircle.eq_coe_Ico s
    refine V_turn_reflect (hc _) hper hr'.1 hr'.2.le fun x y ↦ ?_
    rw [← hr]; congr 1; funext t
    change γ (g.1 t) = γ _
    rw [hs', AddCircle.coe_sub, AddCircle.coe_add, AddCircle.coe_period, add_zero]

/-- The energy does not change under rotations and reversal of the parameter. -/
theorem energy_comp (γ : C(ParamCircle, M)) (g : circleIsometries) :
    F.energy (γ.comp (appMap g)) = F.energy γ := by
  rw [energy_eq_V, energy_eq_V]
  exact V_comp (fun f ↦ ce F.dist f) (fun f ↦ ce_sub F.dist_triangle' f) F.ce_shift F.ce_reflect γ g

/-- The length does not change under rotations and reversal of the parameter. -/
theorem length_comp (γ : C(ParamCircle, M)) (g : circleIsometries) :
    F.length (γ.comp (appMap g)) = F.length γ := by
  rw [length_eq_V, length_eq_V]
  exact V_comp (fun f ↦ cd F.dist f) (fun f _ _ _ _ _ ↦ F.dist_triangle' _ _ _)
    (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ F.dist_comm' _ _) γ g

/-- `energy_comp` for a homeomorphism of the parameter circle which belongs to `O(2)`. -/
theorem energy_comp_of_mem (γ : C(ParamCircle, M)) {g : ParamCircle ≃ₜ ParamCircle}
    (hg : g ∈ circleIsometries) :
    F.energy (γ.comp (g : C(ParamCircle, ParamCircle))) = F.energy γ :=
  F.energy_comp γ ⟨g, hg⟩

/-- `length_comp` for a homeomorphism of the parameter circle which belongs to `O(2)`. -/
theorem length_comp_of_mem (γ : C(ParamCircle, M)) {g : ParamCircle ≃ₜ ParamCircle}
    (hg : g ∈ circleIsometries) :
    F.length (γ.comp (g : C(ParamCircle, ParamCircle))) = F.length γ :=
  F.length_comp γ ⟨g, hg⟩

theorem curve_multiply (γ : C(ParamCircle, M)) (p : ℕ) (t : ℝ) :
    curve (γ.comp (multiply p)) t = curve γ (p * t) := by
  change γ (p • (t : ParamCircle)) = γ _
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]

/-- Running `p` times through a loop multiplies the energy by `p²`. -/
theorem energy_multiply (γ : C(ParamCircle, M)) {p : ℕ} (hp : 0 < p) :
    F.energy (γ.comp (multiply p)) = p ^ 2 * F.energy γ := by
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp.ne'
  have hp1 : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
  have hper : ∀ x y, ce F.dist (curve γ) (1 + x) (1 + y) = ce F.dist (curve γ) x y := fun x y ↦ by
    rw [← ce_shift]; congr 1; exact funext (curve_period γ)
  rw [energy_eq_V, energy_eq_V, V_multiply (c := ce F.dist (curve γ))
    (ce_sub F.dist_triangle' _) hper hp (ce_self F.dist_self' _ _) hp0 hp1, ← mul_assoc, sq]
  intro x y hxy
  have h1 : ENNReal.ofReal (p * y - p * x) = p * ENNReal.ofReal (y - x) := by
    rw [← mul_sub, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  simp only [ce, curve_multiply]
  rw [h1, ← mul_div_assoc, ENNReal.mul_div_mul_left _ _ hp0 hp1]

/-- Running `p` times through a loop multiplies the length by `p`. -/
theorem length_multiply (γ : C(ParamCircle, M)) {p : ℕ} (hp : 0 < p) :
    F.length (γ.comp (multiply p)) = p * F.length γ := by
  have hper : ∀ x y, cd F.dist (curve γ) (1 + x) (1 + y) = cd F.dist (curve γ) x y := fun x y ↦ by
    simp only [cd, curve_period]
  rw [length_eq_V, length_eq_V, V_multiply (c := cd F.dist (curve γ)) (K := 1)
    (fun _ _ _ _ _ ↦ F.dist_triangle' _ _ _) hper hp (F.dist_self' _) one_ne_zero
    ENNReal.one_ne_top, one_mul]
  intro x y _
  simp only [cd, curve_multiply, one_mul]

/-! ### The action on the free loop space -/

/-- `O(2)` acts on the free loop space by change of parameter, `(g • γ)(t) = γ(g⁻¹ t)`. -/
instance : MulAction circleIsometries F.LoopSpace where
  smul g γ := ⟨γ.1.comp (appMap g⁻¹), by rw [energy_comp]; exact γ.2⟩
  one_smul γ := Subtype.ext (ContinuousMap.ext fun t ↦ by
    change γ.1 (app 1⁻¹ t) = _; rw [inv_one, app_one])
  mul_smul g h γ := Subtype.ext (ContinuousMap.ext fun t ↦ by
    change γ.1 (app (g * h)⁻¹ t) = γ.1 (app h⁻¹ (app g⁻¹ t)); rw [mul_inv_rev, app_mul])

theorem smul_val (g : circleIsometries) (γ : F.LoopSpace) :
    (g • γ).1 = γ.1.comp (appMap g⁻¹) := rfl

theorem smul_apply (g : circleIsometries) (γ : F.LoopSpace) (t : ParamCircle) :
    (g • γ).1 t = γ.1 (app g⁻¹ t) := rfl

@[simp] theorem energy_smul (g : circleIsometries) (γ : F.LoopSpace) :
    F.energy (g • γ).1 = F.energy γ.1 := F.energy_comp _ _

theorem loopSpace_ext {γ δ : F.LoopSpace} (h : ∀ t, γ.1 t = δ.1 t) : γ = δ :=
  Subtype.ext (ContinuousMap.ext h)

theorem continuous_loopSpace_iff {Z : Type*} [TopologicalSpace Z] {f : Z → F.LoopSpace} :
    Continuous f ↔ (Continuous fun z ↦ (f z).1) ∧ Continuous fun z ↦ F.energy (f z).1 := by
  rw [continuous_induced_rng]; exact continuous_prodMk

/-- Every element of `O(2)` acts by a homeomorphism of the free loop space. -/
instance : ContinuousConstSMul circleIsometries F.LoopSpace where
  continuous_const_smul g := F.continuous_loopSpace_iff.2
    ⟨(ContinuousMap.continuous_precomp _).comp F.continuous_val, by
      simpa using F.continuous_energy⟩

/-- The energy sublevels are invariant. -/
theorem smul_mem_sublevel (a : ℝ≥0∞) (g : circleIsometries) {γ : F.LoopSpace}
    (h : γ ∈ F.sublevel a) : g • γ ∈ F.sublevel a := by
  change F.energy (g • γ).1 < a ^ 2
  rw [energy_smul]; exact h

/-- Constant loops are fixed. -/
theorem smul_eq_of_mem_constantLoops (g : circleIsometries) {γ : F.LoopSpace}
    (h : γ ∈ F.constantLoops) : g • γ = γ := by
  obtain ⟨x, hx⟩ := h
  exact F.loopSpace_ext fun t ↦ by rw [smul_apply, hx, hx]

/-- The set of constant loops is invariant. -/
theorem smul_mem_constantLoops (g : circleIsometries) {γ : F.LoopSpace}
    (h : γ ∈ F.constantLoops) : g • γ ∈ F.constantLoops := by
  rwa [F.smul_eq_of_mem_constantLoops g h]

end FinslerMetric

/-! ### The free action on the round circles -/

namespace RoundCircles

theorem norm_comb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u v : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) (a b a' b' : ℝ) :
    inner ℝ (a • u + b • v) (a' • u + b' • v) = a * a' + b * b' := by
  have hvu : inner ℝ v u = 0 := by rw [real_inner_comm]; exact huv
  simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, huv, hvu, hu, hv]
  ring

theorem norm_comb_eq_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u v : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ‖a • u + b • v‖ = 1 := by
  have h1 := norm_comb hu hv huv a b a b
  rw [real_inner_self_eq_norm_sq] at h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by rw [h1]; linarith)

/-- `O(2)` acts on the round circles by change of parameter. -/
instance : MulAction circleIsometries RoundCircles where
  smul g e := ⟨e.1.comp (appMap g⁻¹), by
    obtain ⟨u, v, hu, hv, huv, he⟩ := e.2
    obtain ⟨s, hs⟩ := g⁻¹.2
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective s
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * r)
    rcases hs with hs | hs
    · refine ⟨Real.cos (2 * Real.pi * r) • u + Real.sin (2 * Real.pi * r) • v,
        -Real.sin (2 * Real.pi * r) • u + Real.cos (2 * Real.pi * r) • v,
        norm_comb_eq_one hu hv huv hcs, norm_comb_eq_one hu hv huv (by rw [neg_sq]; linarith),
        by rw [norm_comb hu hv huv]; ring, fun t ↦ ?_⟩
      change e.1 (g⁻¹.1 t) = _
      rw [hs]
      refine (he (r + t)).trans ?_
      rw [mul_add, Real.cos_add, Real.sin_add]
      module
    · refine ⟨Real.cos (2 * Real.pi * r) • u + Real.sin (2 * Real.pi * r) • v,
        Real.sin (2 * Real.pi * r) • u + (-Real.cos (2 * Real.pi * r)) • v,
        norm_comb_eq_one hu hv huv hcs, norm_comb_eq_one hu hv huv (by rw [neg_sq]; linarith),
        by rw [norm_comb hu hv huv]; ring, fun t ↦ ?_⟩
      change e.1 (g⁻¹.1 t) = _
      rw [hs]
      refine (he (r - t)).trans ?_
      rw [mul_sub, Real.cos_sub, Real.sin_sub]
      module⟩
  one_smul e := Subtype.ext (ContinuousMap.ext fun t ↦ by
    change e.1 (app 1⁻¹ t) = _; rw [inv_one, app_one])
  mul_smul g h e := Subtype.ext (ContinuousMap.ext fun t ↦ by
    change e.1 (app (g * h)⁻¹ t) = e.1 (app h⁻¹ (app g⁻¹ t)); rw [mul_inv_rev, app_mul])

theorem smul_apply (g : circleIsometries) (e : RoundCircles) (t : ParamCircle) :
    (g • e).1 t = e.1 (app g⁻¹ t) := rfl

instance : ContinuousConstSMul circleIsometries RoundCircles where
  continuous_const_smul _ := Continuous.subtype_mk
    ((ContinuousMap.continuous_precomp _).comp continuous_subtype_val) _

/-- A round circle is an injective loop. -/
theorem injective (e : RoundCircles) : Function.Injective e.1 := by
  obtain ⟨u, v, hu, hv, huv, he⟩ := e.2
  intro a b hab
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective b
  have h := (he x).symm.trans (hab.trans (he y))
  have h1 := congrArg (inner ℝ ((1 : ℝ) • u + (0 : ℝ) • v)) h
  have h2 := congrArg (inner ℝ ((0 : ℝ) • u + (1 : ℝ) • v)) h
  rw [norm_comb hu hv huv, norm_comb hu hv huv] at h1 h2
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj (by simpa using h1) (by simpa using h2))
  have h3 : x - y = k := by
    have := Real.pi_pos
    have h4 : 2 * Real.pi * (x - y - k) = 0 := by linarith
    rcases mul_eq_zero.1 h4 with h5 | h5 <;> linarith
  change (x : ParamCircle) = (y : ParamCircle)
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  exact ⟨k, by simp [h3]⟩

/-- **The action of `O(2)` on the round circles is free.** -/
theorem eq_one_of_smul_eq {g : circleIsometries} {e : RoundCircles} (h : g • e = e) : g = 1 := by
  rw [← inv_eq_one]
  refine circleIsometries_ext fun t ↦ e.injective ?_
  exact congrArg (fun e' : RoundCircles ↦ e'.1 t) h

instance : IsCancelSMul circleIsometries RoundCircles :=
  isCancelSMul_iff_eq_one_of_smul_eq.2 fun _ _ h ↦ eq_one_of_smul_eq h

/-- The action of every subgroup on the round circles is free. -/
instance (G : Subgroup circleIsometries) : IsCancelSMul G RoundCircles :=
  isCancelSMul_iff_eq_one_of_smul_eq.2 fun g _ h ↦
    Subtype.ext (eq_one_of_smul_eq (g := g.1) h)

end RoundCircles

/-! ### Iteration of loops, and the loops fixed by the rotation by `1/p` -/

section Multiply

variable {p : ℕ} (hp : 0 < p)

include hp

theorem multiply_surjective : Function.Surjective (multiply p) := by
  intro t
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
  have hp1 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  refine ⟨((x / p : ℝ) : ParamCircle), ?_⟩
  rw [multiply_apply, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hp1]

theorem isQuotientMap_multiply : Topology.IsQuotientMap (multiply p) :=
  (multiply p).continuous.isClosedMap.isQuotientMap (multiply p).continuous
    (multiply_surjective hp)

/-- Two points with the same `p`-fold multiple differ by a multiple of `1/p`. -/
theorem exists_zsmul_of_multiply_eq {s t : ParamCircle} (h : p • s = p • t) :
    ∃ m : ℤ, s = t + m • ((1 / p : ℝ) : ParamCircle) := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (s - t)
  have hp1 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have h1 : ((p • x : ℝ) : ParamCircle) = 0 := by
    rw [AddCircle.coe_nsmul]
    change p • (QuotientAddGroup.mk x : ParamCircle) = 0
    rw [hx, smul_sub, h, sub_self]
  obtain ⟨m, hm⟩ := AddCircle.coe_eq_zero_iff (p := (1 : ℝ)).1 h1
  refine ⟨m, ?_⟩
  rw [← sub_eq_iff_eq_add', ← hx, ← AddCircle.coe_zsmul]
  change (x : ParamCircle) = _
  congr 1
  simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one] at hm ⊢
  rw [hm]; field_simp

omit hp in
theorem nsmul_inv_eq_zero (hp : 0 < p) : p • ((1 / p : ℝ) : ParamCircle) = 0 := by
  have hp1 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_one_div_cancel hp1]
  exact AddCircle.coe_period 1

end Multiply

namespace FinslerMetric

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M) {p : ℕ} (hp : 0 < p)

/-- The `p`-fold iterate `t ↦ γ(p t)` of a loop. -/
def iter (γ : F.LoopSpace) : F.LoopSpace :=
  ⟨γ.1.comp (multiply p), by
    rw [F.energy_multiply _ hp]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top (ENNReal.natCast_lt_top p)) γ.2⟩

theorem iter_apply (γ : F.LoopSpace) (t : ParamCircle) : (F.iter hp γ).1 t = γ.1 (p • t) := rfl

theorem energy_iter (γ : F.LoopSpace) : F.energy (F.iter hp γ).1 = p ^ 2 * F.energy γ.1 :=
  F.energy_multiply _ hp

theorem length_iter (γ : F.LoopSpace) : F.length (F.iter hp γ).1 = p * F.length γ.1 :=
  F.length_multiply _ hp

theorem natCast_sq_ne_top (p : ℕ) : (p : ℝ≥0∞) ^ 2 ≠ ⊤ :=
  ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)

theorem continuous_iter : Continuous (F.iter hp) := by
  refine F.continuous_loopSpace_iff.2
    ⟨(ContinuousMap.continuous_precomp _).comp F.continuous_val, ?_⟩
  simp only [energy_iter]
  exact (ENNReal.continuous_const_mul (natCast_sq_ne_top p)).comp F.continuous_energy

/-- Iteration turns the rotation by `p s` into the rotation by `s`. -/
theorem iter_rot_smul (s : ParamCircle) (γ : F.LoopSpace) :
    F.iter hp (rot (p • s) • γ) = rot s • F.iter hp γ :=
  F.loopSpace_ext fun t ↦ by simp [iter_apply, smul_apply, smul_add]

/-- Iteration commutes with the reversal. -/
theorem iter_rev_smul (γ : F.LoopSpace) : F.iter hp (rev • γ) = rev • F.iter hp γ :=
  F.loopSpace_ext fun t ↦ by simp [iter_apply, smul_apply]

/-- The loops fixed by the rotation by `1/p`. -/
def fixedLoops (p : ℕ) : Set F.LoopSpace :=
  MulAction.fixedBy F.LoopSpace (rot ((1 / p : ℝ) : ParamCircle))

/-- The loops fixed by the rotation by `1/p` are the loops fixed by the cyclic group which it
generates. -/
theorem fixedLoops_eq_fixedPoints (p : ℕ) : F.fixedLoops p =
    MulAction.fixedPoints (Subgroup.zpowers (rot ((1 / p : ℝ) : ParamCircle))) F.LoopSpace := by
  ext γ
  have h : rot ((1 / p : ℝ) : ParamCircle) ∈ MulAction.stabilizer circleIsometries γ ↔
      Subgroup.zpowers (rot ((1 / p : ℝ) : ParamCircle)) ≤
        MulAction.stabilizer circleIsometries γ := Subgroup.zpowers_le.symm
  exact h.trans ⟨fun h' g ↦ h' g.2, fun h' g hg ↦ h' ⟨g, hg⟩⟩

theorem iter_mem_fixedLoops (γ : F.LoopSpace) : F.iter hp γ ∈ F.fixedLoops p := by
  change rot _ • F.iter hp γ = F.iter hp γ
  rw [← iter_rot_smul, nsmul_inv_eq_zero hp, rot_zero, one_smul]

theorem periodic_of_mem_fixedLoops {γ : F.LoopSpace} (h : γ ∈ F.fixedLoops p) :
    Function.Periodic γ.1 ((1 / p : ℝ) : ParamCircle) := fun t ↦ by
  have h1 := congrArg (fun δ : F.LoopSpace ↦ δ.1 (t + ((1 / p : ℝ) : ParamCircle))) h
  refine h1.symm.trans ?_
  change (rot _ • γ).1 _ = _
  rw [smul_apply, rot_inv, app_rot, neg_add_cancel_comm_assoc]

include hp in
theorem factorsThrough_multiply (γ : F.fixedLoops p) :
    Function.FactorsThrough γ.1.1 (multiply p) := fun s t h ↦ by
  obtain ⟨m, rfl⟩ := exists_zsmul_of_multiply_eq hp h
  exact (F.periodic_of_mem_fixedLoops γ.2).zsmul m t

/-- The loop which a loop fixed by the rotation by `1/p` runs through `p` times. -/
def root (γ : F.fixedLoops p) : C(ParamCircle, M) :=
  (isQuotientMap_multiply hp).lift γ.1.1 (F.factorsThrough_multiply hp γ)

theorem root_apply (γ : F.fixedLoops p) (t : ParamCircle) : F.root hp γ (p • t) = γ.1.1 t :=
  congrArg (fun f : C(ParamCircle, M) ↦ f t)
    ((isQuotientMap_multiply hp).lift_comp γ.1.1 (F.factorsThrough_multiply hp γ))

theorem root_comp (γ : F.fixedLoops p) : (F.root hp γ).comp (multiply p) = γ.1.1 :=
  ContinuousMap.ext fun t ↦ F.root_apply hp γ t

theorem natCast_sq_ne_zero {p : ℕ} (hp : 0 < p) : (p : ℝ≥0∞) ^ 2 ≠ 0 :=
  pow_ne_zero 2 (by exact_mod_cast hp.ne')

theorem energy_root (γ : F.fixedLoops p) :
    F.energy (F.root hp γ) = ((p : ℝ≥0∞) ^ 2)⁻¹ * F.energy γ.1.1 := by
  rw [← F.root_comp hp γ, F.energy_multiply _ hp, ← mul_assoc,
    ENNReal.inv_mul_cancel (natCast_sq_ne_zero hp) (natCast_sq_ne_top p), one_mul]

/-- **Iteration is a homeomorphism of the free loop space onto the loops fixed by the rotation by
`1/p`.** -/
def iterHomeo : F.LoopSpace ≃ₜ F.fixedLoops p where
  toFun γ := ⟨F.iter hp γ, F.iter_mem_fixedLoops hp γ⟩
  invFun γ := ⟨F.root hp γ, by
    rw [energy_root]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (natCast_sq_ne_zero hp).bot_lt) γ.1.2⟩
  left_inv γ := F.loopSpace_ext fun t ↦ by
    obtain ⟨s, rfl⟩ := multiply_surjective hp t
    exact F.root_apply hp _ s
  right_inv γ := Subtype.ext (F.loopSpace_ext fun t ↦ F.root_apply hp γ t)
  continuous_toFun := (F.continuous_iter hp).subtype_mk _
  continuous_invFun := by
    refine F.continuous_loopSpace_iff.2 ⟨?_, ?_⟩
    · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      have hq : Topology.IsQuotientMap (Prod.map (id : F.fixedLoops p → F.fixedLoops p) (multiply p)) :=
        (isProperMap_id.prodMap (multiply p).continuous.isProperMap).isClosedMap.isQuotientMap
          (continuous_id.prodMap (multiply p).continuous)
          (Function.surjective_id.prodMap (multiply_surjective hp))
      rw [hq.continuous_iff]
      have h1 : Continuous fun z : F.fixedLoops p × ParamCircle ↦ z.1.1.1 z.2 :=
        (F.continuous_val.comp (continuous_subtype_val.comp continuous_fst)).eval continuous_snd
      exact h1.congr fun z ↦ (F.root_apply hp z.1 z.2).symm
    · simp only [energy_root]
      exact (ENNReal.continuous_const_mul (ENNReal.inv_ne_top.2 (natCast_sq_ne_zero hp))).comp
        (F.continuous_energy.comp continuous_subtype_val)

@[simp] theorem iterHomeo_apply (γ : F.LoopSpace) : (F.iterHomeo hp γ).1 = F.iter hp γ := rfl

/-- Iteration takes exactly the sublevel `X_{a/p}` into the sublevel `X_a`. -/
theorem iter_mem_sublevel_iff (a : ℝ≥0∞) (γ : F.LoopSpace) :
    F.iter hp γ ∈ F.sublevel a ↔ γ ∈ F.sublevel (a / p) := by
  change F.energy (F.iter hp γ).1 < a ^ 2 ↔ F.energy γ.1 < (a / p) ^ 2
  have h : (a / p) ^ 2 = a ^ 2 / p ^ 2 := by
    rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, div_eq_mul_inv]
  rw [energy_iter, h, ENNReal.lt_div_iff_mul_lt (.inl (natCast_sq_ne_zero hp))
    (.inl (natCast_sq_ne_top p)), mul_comm]

/-- **The `p`-fold iterates of `X_{a/p}` are the loops in `X_a` fixed by the rotation by `1/p`.** -/
theorem image_iter_sublevel (a : ℝ≥0∞) :
    F.iter hp '' F.sublevel (a / p) = F.sublevel a ∩ F.fixedLoops p := by
  ext γ
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    exact ⟨(F.iter_mem_sublevel_iff hp a δ).2 hδ, F.iter_mem_fixedLoops hp δ⟩
  · rintro ⟨h1, h2⟩
    have h3 : F.iter hp ((F.iterHomeo hp).symm ⟨γ, h2⟩) = γ :=
      congrArg Subtype.val ((F.iterHomeo hp).apply_symm_apply ⟨γ, h2⟩)
    exact ⟨_, (F.iter_mem_sublevel_iff hp a _).1 (h3.symm ▸ h1), h3⟩

/-- Iteration restricts to a homeomorphism of `X_{a/p}` onto the fixed loops in `X_a`. -/
def iterHomeoSublevel (a : ℝ≥0∞) :
    F.sublevel (a / p) ≃ₜ {γ : F.fixedLoops p | γ.1 ∈ F.sublevel a} :=
  (F.iterHomeo hp).subtype fun γ ↦ (F.iter_mem_sublevel_iff hp a γ).symm

/-- Iteration maps the constant loops onto the constant loops. -/
theorem image_iter_constantLoops : F.iter hp '' F.constantLoops = F.constantLoops := by
  have h : ∀ γ ∈ F.constantLoops, F.iter hp γ = γ := by
    rintro γ ⟨x, hx⟩
    exact F.loopSpace_ext fun t ↦ by rw [iter_apply, hx, hx]
  ext γ
  exact ⟨by rintro ⟨δ, hδ, rfl⟩; rwa [h δ hδ], fun hγ ↦ ⟨γ, hγ, h γ hγ⟩⟩

end FinslerMetric

end RecipLen
