-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Free.Window
public import RecipLen.FromBased

/-!
Loops from continuous families of curves, and conjugation of a loop by a moving part of a path.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology unitInterval

noncomputable section

namespace RecipLen.FinslerMetric

open Partition

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

/-- A continuous family of curves on `[0, 1]` whose energy is finite and depends continuously on
the parameter: continuity in the strong `H¹` sense. -/
structure CurveFamily (Z : Type) [TopologicalSpace Z] where
  toFun : Z → ℝ → M
  continuous' : Continuous fun p : Z × ℝ ↦ toFun p.1 p.2
  energy_ne_top : ∀ z, V (ce F.dist (toFun z)) 0 1 ≠ ⊤
  continuous_energy : Continuous fun z ↦ V (ce F.dist (toFun z)) 0 1

namespace CurveFamily

variable {F} {Z : Type} [TopologicalSpace Z]

/-- Change of the parameter space. -/
def comp {Y : Type} [TopologicalSpace Y] (c : F.CurveFamily Z) (φ : C(Y, Z)) :
    F.CurveFamily Y where
  toFun y := c.toFun (φ y)
  continuous' := c.continuous'.comp ((φ.continuous.comp continuous_fst).prodMk continuous_snd)
  energy_ne_top y := c.energy_ne_top (φ y)
  continuous_energy := c.continuous_energy.comp φ.continuous

/-- The reversed curves. -/
def reverse (c : F.CurveFamily Z) : F.CurveFamily Z where
  toFun z t := c.toFun z (1 - t)
  continuous' := c.continuous'.comp (f := fun p : Z × ℝ ↦ (p.1, 1 - p.2)) (by fun_prop)
  energy_ne_top z := by
    have h := energy_window_affine_neg (a := 0) (b := 1) (c.toFun z) F.dist_comm' 1 one_pos
    simp only [one_mul, mul_one, mul_zero, sub_zero, sub_self, ENNReal.ofReal_one] at h
    rw [h]; exact c.energy_ne_top z
  continuous_energy := by
    have h : (fun z ↦ V (ce F.dist fun t ↦ c.toFun z (1 - t)) 0 1) =
        fun z ↦ V (ce F.dist (c.toFun z)) 0 1 := funext fun z ↦ by
      have h := energy_window_affine_neg (a := 0) (b := 1) (c.toFun z) F.dist_comm' 1 one_pos
      simpa only [one_mul, mul_one, mul_zero, sub_zero, sub_self, ENNReal.ofReal_one] using h
    rw [h]; exact c.continuous_energy

theorem length_reverse (c : F.CurveFamily Z) (z : Z) :
    V (cd F.dist (c.reverse.toFun z)) 0 1 = V (cd F.dist (c.toFun z)) 0 1 := by
  have h := length_window_affine_neg (a := 0) (b := 1) (c.toFun z) F.dist_comm' 1 one_pos
  change V (cd F.dist fun t ↦ c.toFun z (1 - t)) 0 1 = _
  simpa only [one_mul, mul_one, mul_zero, sub_zero, sub_self] using h

variable (F) in
/-- The loops themselves, as a family over the loop space. -/
def loops : F.CurveFamily F.LoopSpace where
  toFun γ := curve γ.1
  continuous' := ContinuousEval.continuous_eval.comp
    ((F.continuous_val.comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd))
  energy_ne_top := F.finite_energy
  continuous_energy := by
    have h : (fun γ : F.LoopSpace ↦ V (ce F.dist (curve γ.1)) 0 1) = fun γ ↦ F.energy γ.1 :=
      funext fun γ ↦ (F.energy_eq_V γ.1).symm
    rw [h]; exact F.continuous_energy

theorem loops_closed (γ : F.LoopSpace) : (loops F).toFun γ 0 = (loops F).toFun γ 1 := by
  have h : ((1 : ℝ) : ParamCircle) = ((0 : ℝ) : ParamCircle) := by simp
  change γ.1 ((0 : ℝ) : ParamCircle) = γ.1 ((1 : ℝ) : ParamCircle)
  rw [h]

/-! ### Closed families are maps to the loop space -/

variable (c : F.CurveFamily Z) (hc : ∀ z, c.toFun z 0 = c.toFun z 1)

/-- the family on the circle -/
def onCircle (p : Z × ParamCircle) : M := c.toFun p.1 (AddCircle.equivIco 1 0 p.2 : ℝ)

include hc in
theorem onCircle_coe (z : Z) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    c.onCircle (z, (t : ParamCircle)) = c.toFun z t := by
  unfold onCircle
  rcases ht.2.eq_or_lt with rfl | hlt
  · have h1 : ((1 : ℝ) : ParamCircle) = ((0 : ℝ) : ParamCircle) := by simp
    rw [h1, AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := 0) (x := 0) (by simp), hc]
  · rw [AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := 0) (x := t) (by simp [ht.1, hlt])]

include hc in
theorem continuous_onCircle : Continuous c.onCircle := by
  let q : I → ParamCircle := fun u ↦ ((u : ℝ) : ParamCircle)
  have hq : Continuous q := (AddCircle.continuous_mk' 1).comp continuous_subtype_val
  have hqs : Function.Surjective q := by
    intro x
    have h := (AddCircle.equivIco (1 : ℝ) 0 x).2
    exact ⟨⟨(AddCircle.equivIco (1 : ℝ) 0 x : ℝ), h.1, by simpa using h.2.le⟩,
      AddCircle.coe_equivIco⟩
  have hprop : IsProperMap (Prod.map (id : Z → Z) q) :=
    (Homeomorph.refl _).isProperMap.prodMap hq.isProperMap
  have hquot := hprop.isClosedMap.isQuotientMap hprop.continuous
    (Function.surjective_id.prodMap hqs)
  rw [hquot.continuous_iff]
  have : c.onCircle ∘ Prod.map id q = fun p ↦ c.toFun p.1 (p.2 : ℝ) := by
    funext p
    exact c.onCircle_coe hc p.1 p.2.2
  rw [this]
  exact c.continuous'.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

/-- one closed curve as a loop -/
def loopAt (z : Z) : C(ParamCircle, M) :=
  ⟨fun x ↦ c.onCircle (z, x), (c.continuous_onCircle hc).comp (.prodMk_right z)⟩

theorem curve_loopAt (z : Z) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    curve (c.loopAt hc z) t = c.toFun z t := c.onCircle_coe hc z ht

theorem energy_loopAt (z : Z) : F.energy (c.loopAt hc z) = V (ce F.dist (c.toFun z)) 0 1 := by
  rw [F.energy_eq_V]
  refine V_window_congr fun x y hx hxy hy ↦ ?_
  simp only [ce, c.curve_loopAt hc z ⟨hx, hxy.trans hy⟩, c.curve_loopAt hc z ⟨hx.trans hxy, hy⟩]

/-- A closed family is a continuous map to the loop space. -/
def toLoops : C(Z, F.LoopSpace) where
  toFun z := ⟨c.loopAt hc z, by
    rw [c.energy_loopAt hc]; exact lt_top_iff_ne_top.2 (c.energy_ne_top z)⟩
  continuous_toFun := by
    refine continuous_induced_rng.2 (Continuous.prodMk ?_ ?_)
    · exact ContinuousMap.continuous_of_continuous_uncurry _ (c.continuous_onCircle hc)
    · have h : (fun z ↦ F.energy (c.loopAt hc z)) = fun z ↦ V (ce F.dist (c.toFun z)) 0 1 :=
        funext fun z ↦ c.energy_loopAt hc z
      exact h ▸ c.continuous_energy

theorem curve_toLoops (z : Z) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    curve (c.toLoops hc z).1 t = c.toFun z t := c.curve_loopAt hc z ht

theorem length_toLoops (z : Z) :
    F.length (c.toLoops hc z).1 = V (cd F.dist (c.toFun z)) 0 1 := by
  rw [F.length_eq_V]
  refine V_window_congr fun x y hx hxy hy ↦ ?_
  simp only [cd, c.curve_toLoops hc z ⟨hx, hxy.trans hy⟩, c.curve_toLoops hc z ⟨hx.trans hxy, hy⟩]

end CurveFamily

theorem loop_ext {γ γ' : F.LoopSpace}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, curve γ.1 t = curve γ'.1 t) : γ = γ' := by
  refine Subtype.ext (ContinuousMap.ext fun x ↦ ?_)
  have hx := (AddCircle.equivIco (1 : ℝ) 0 x).2
  have h1 := h _ ⟨hx.1, by simpa using hx.2.le⟩
  simpa [curve, AddCircle.coe_equivIco] using h1

/-! ### Conjugation by a moving part of a path -/

section Conj

variable {F} {Z : Type} [TopologicalSpace Z]

/-- The data for a conjugation: loops `g`, paths `c`, and the part `[ρ, ρ + 3 τ]` of the path that
is run through on the way to the loop, in the time `τ`. -/
structure ConjData (c g : F.CurveFamily Z) (ρ τ : Z → ℝ) : Prop where
  cρ : Continuous ρ
  cτ : Continuous τ
  ρ_nonneg : ∀ z, 0 ≤ ρ z
  τ_nonneg : ∀ z, 0 ≤ τ z
  le_one : ∀ z, ρ z + 3 * τ z ≤ 1
  start : ∀ z, c.toFun z (ρ z + 3 * τ z) = g.toFun z 0
  stop : ∀ z, c.toFun z (ρ z + 3 * τ z) = g.toFun z 1

theorem mid_start {a : ℝ} (_ : 1 - 2 * a ≠ 0) :
    -(a / (1 - 2 * a)) + (1 - 2 * a)⁻¹ * a = 0 := by
  rw [← div_eq_inv_mul, neg_add_cancel]

theorem mid_end {a : ℝ} (ha : 1 - 2 * a ≠ 0) :
    -(a / (1 - 2 * a)) + (1 - 2 * a)⁻¹ * (1 - a) = 1 := by
  rw [← div_eq_inv_mul, neg_add_eq_sub, ← sub_div, div_eq_one_iff_eq ha]
  ring

/-- Along the path, around the loop, and back. -/
def conjFun (c g : F.CurveFamily Z) (ρ τ : Z → ℝ) (z : Z) (t : ℝ) : M :=
  if t ≤ τ z then c.toFun z (ρ z + 3 * t)
  else if t ≤ 1 - τ z then g.toFun z (-(τ z / (1 - 2 * τ z)) + (1 - 2 * τ z)⁻¹ * t)
  else c.toFun z (ρ z + 3 - 3 * t)

namespace ConjData

variable {c g : F.CurveFamily Z} {ρ τ : Z → ℝ} (h : ConjData c g ρ τ)
include h

theorem τ_le (z : Z) : τ z ≤ 1 / 3 := by
  have h1 := h.ρ_nonneg z; have h2 := h.le_one z; linarith

theorem pos (z : Z) : 0 < 1 - 2 * τ z := by have := h.τ_le z; linarith

theorem eq_first {z : Z} {t : ℝ} (ht : t ≤ τ z) :
    conjFun c g ρ τ z t = c.toFun z (ρ z + 3 * t) := if_pos ht

theorem eq_mid {z : Z} {t : ℝ} (ht : τ z ≤ t) (ht' : t ≤ 1 - τ z) :
    conjFun c g ρ τ z t = g.toFun z (-(τ z / (1 - 2 * τ z)) + (1 - 2 * τ z)⁻¹ * t) := by
  unfold conjFun
  split_ifs with h1
  · obtain rfl := le_antisymm h1 ht
    rw [h.start, mid_start (h.pos z).ne']
  · rfl

theorem eq_last {z : Z} {t : ℝ} (ht : 1 - τ z ≤ t) :
    conjFun c g ρ τ z t = c.toFun z (ρ z + 3 - 3 * t) := by
  have h3 := h.τ_le z
  unfold conjFun
  split_ifs with h1 h2
  · linarith
  · obtain rfl := le_antisymm h2 ht
    rw [show ρ z + 3 - 3 * (1 - τ z) = ρ z + 3 * τ z by ring, h.stop, mid_end (h.pos z).ne']
  · rfl

theorem continuous_conjFun : Continuous fun p : Z × ℝ ↦ conjFun c g ρ τ p.1 p.2 := by
  have hρ := h.cρ.comp (continuous_fst (X := Z) (Y := ℝ))
  have hτ := h.cτ.comp (continuous_fst (X := Z) (Y := ℝ))
  have hinv : Continuous fun p : Z × ℝ ↦ (1 - 2 * τ p.1)⁻¹ :=
    (continuous_const.sub (continuous_const.mul hτ)).inv₀ fun p ↦ (h.pos p.1).ne'
  unfold conjFun
  refine Continuous.if_le ?_ (Continuous.if_le ?_ ?_ continuous_snd (continuous_const.sub hτ) ?_)
    continuous_snd hτ ?_
  · exact c.continuous'.comp (f := fun p : Z × ℝ ↦ (p.1, ρ p.1 + 3 * p.2))
      (continuous_fst.prodMk (hρ.add (continuous_const.mul continuous_snd)))
  · refine g.continuous'.comp
      (f := fun p : Z × ℝ ↦ (p.1, -(τ p.1 / (1 - 2 * τ p.1)) + (1 - 2 * τ p.1)⁻¹ * p.2))
      (continuous_fst.prodMk (Continuous.add ?_ (hinv.mul continuous_snd)))
    exact (hτ.div (continuous_const.sub (continuous_const.mul hτ)) fun p ↦ (h.pos p.1).ne').neg
  · exact c.continuous'.comp (f := fun p : Z × ℝ ↦ (p.1, ρ p.1 + 3 - 3 * p.2))
      (continuous_fst.prodMk ((hρ.add continuous_const).sub (continuous_const.mul continuous_snd)))
  · rintro ⟨z, t⟩ ht
    have h1 := h.eq_mid (z := z) (t := t) (by have := h.τ_le z; simp only at ht; linarith) ht.le
    have h2 := h.eq_last (z := z) (t := t) ht.ge
    exact h1.symm.trans h2
  · rintro ⟨z, t⟩ ht
    simp only at ht
    have h1 := h.eq_first (z := z) (t := t) ht.le
    have h3 : t ≤ 1 - τ z := by have := h.τ_le z; linarith
    have h2 := h.eq_mid (z := z) (t := t) ht.ge h3
    simp only [h3, ite_true]
    exact h1.symm.trans h2

theorem energy_conjFun (z : Z) : V (ce F.dist (conjFun c g ρ τ z)) 0 1 =
    ENNReal.ofReal 3 * V (ce F.dist (c.toFun z)) (ρ z) (ρ z + 3 * τ z) +
      ENNReal.ofReal (1 - 2 * τ z)⁻¹ * V (ce F.dist (g.toFun z)) 0 1 +
        ENNReal.ofReal 3 * V (ce F.dist (c.toFun z)) (ρ z) (ρ z + 3 * τ z) := by
  have h0 := h.τ_nonneg z
  have h1 := h.τ_le z
  have hp := h.pos z
  rw [← energy_add F.dist_triangle' _ (m := 1 - τ z) (by linarith) (by linarith),
    ← energy_add F.dist_triangle' _ (m := τ z) h0 (by linarith)]
  congr 1
  · congr 1
    · have e := energy_window_affine (d := F.dist) (a := 0) (b := τ z) (c.toFun z) (ρ z)
        (m := 3) three_pos
      rw [mul_zero, add_zero] at e
      rw [← e]
      refine V_window_congr fun x y hx hxy hy ↦ ?_
      simp only [ce, h.eq_first (hxy.trans hy), h.eq_first hy]
    · have e := energy_window_affine (d := F.dist) (a := τ z) (b := 1 - τ z) (g.toFun z)
        (-(τ z / (1 - 2 * τ z))) (inv_pos.2 hp)
      rw [mid_start hp.ne', mid_end hp.ne'] at e
      rw [← e]
      refine V_window_congr fun x y hx hxy hy ↦ ?_
      simp only [ce, h.eq_mid hx (hxy.trans hy), h.eq_mid (hx.trans hxy) hy]
  · have e := energy_window_affine_neg (d := F.dist) (a := 1 - τ z) (b := 1) (c.toFun z) F.dist_comm'
      (ρ z + 3) (m := 3) three_pos
    rw [show ρ z + 3 - 3 * 1 = ρ z by ring,
      show ρ z + 3 - 3 * (1 - τ z) = ρ z + 3 * τ z by ring] at e
    rw [← e]
    refine V_window_congr fun x y hx hxy hy ↦ ?_
    simp only [ce, h.eq_last hx, h.eq_last (hx.trans hxy)]

theorem length_conjFun (z : Z) : V (cd F.dist (conjFun c g ρ τ z)) 0 1 =
    V (cd F.dist (c.toFun z)) (ρ z) (ρ z + 3 * τ z) + V (cd F.dist (g.toFun z)) 0 1 +
      V (cd F.dist (c.toFun z)) (ρ z) (ρ z + 3 * τ z) := by
  have h0 := h.τ_nonneg z
  have h1 := h.τ_le z
  have hp := h.pos z
  rw [← length_add F.dist_triangle' _ (m := 1 - τ z) (by linarith) (by linarith),
    ← length_add F.dist_triangle' _ (m := τ z) h0 (by linarith)]
  congr 1
  · congr 1
    · have e := length_window_affine (d := F.dist) (a := 0) (b := τ z) (c.toFun z) (ρ z)
        (m := 3) three_pos
      rw [mul_zero, add_zero] at e
      rw [← e]
      refine V_window_congr fun x y hx hxy hy ↦ ?_
      simp only [cd, h.eq_first (hxy.trans hy), h.eq_first hy]
    · have e := length_window_affine (d := F.dist) (a := τ z) (b := 1 - τ z) (g.toFun z)
        (-(τ z / (1 - 2 * τ z))) (inv_pos.2 hp)
      rw [mid_start hp.ne', mid_end hp.ne'] at e
      rw [← e]
      refine V_window_congr fun x y hx hxy hy ↦ ?_
      simp only [cd, h.eq_mid hx (hxy.trans hy), h.eq_mid (hx.trans hxy) hy]
  · have e := length_window_affine_neg (d := F.dist) (a := 1 - τ z) (b := 1) (c.toFun z) F.dist_comm'
      (ρ z + 3) (m := 3) three_pos
    rw [show ρ z + 3 - 3 * 1 = ρ z by ring,
      show ρ z + 3 - 3 * (1 - τ z) = ρ z + 3 * τ z by ring] at e
    rw [← e]
    refine V_window_congr fun x y hx hxy hy ↦ ?_
    simp only [cd, h.eq_last hx, h.eq_last (hx.trans hxy)]

/-- The conjugated loops as a family. -/
def family (hd : F.DistInducesTopology) : F.CurveFamily Z where
  toFun := conjFun c g ρ τ
  continuous' := h.continuous_conjFun
  energy_ne_top z := by
    have hw : V (ce F.dist (c.toFun z)) (ρ z) (ρ z + 3 * τ z) ≠ ⊤ :=
      Partition.energy_ne_top (c.energy_ne_top z) (h.ρ_nonneg z)
        (by have := h.τ_nonneg z; linarith) (h.le_one z)
    rw [h.energy_conjFun]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (g.energy_ne_top z)⟩,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw⟩
  continuous_energy := by
    have e : (fun z ↦ V (ce F.dist (conjFun c g ρ τ z)) 0 1) = _ := funext h.energy_conjFun
    rw [e]
    have hw := continuous_window (F.continuous_dist' hd) F.dist_self' c.continuous' h.cρ
      (h.cρ.add (continuous_const.mul h.cτ)) F.dist_triangle' c.energy_ne_top c.continuous_energy
      h.ρ_nonneg (fun z ↦ by
        have := h.τ_nonneg z
        change ρ z ≤ ρ z + 3 * τ z
        linarith) h.le_one
    have hw' := (ENNReal.continuous_const_mul (a := ENNReal.ofReal 3) ENNReal.ofReal_ne_top).comp hw
    have hinv : Continuous fun z ↦ ENNReal.ofReal (1 - 2 * τ z)⁻¹ :=
      ENNReal.continuous_ofReal.comp
        ((continuous_const.sub (continuous_const.mul h.cτ)).inv₀ fun z ↦ (h.pos z).ne')
    refine (hw'.add ?_).add hw'
    refine continuous_iff_continuousAt.2 fun z ↦ ENNReal.Tendsto.mul (hinv.tendsto z)
      (.inr (g.energy_ne_top z)) (g.continuous_energy.tendsto z) (.inr ENNReal.ofReal_ne_top)

theorem at_zero (z : Z) : conjFun c g ρ τ z 0 = c.toFun z (ρ z) := by
  rw [h.eq_first (h.τ_nonneg z), mul_zero, add_zero]

theorem at_one (z : Z) : conjFun c g ρ τ z 1 = c.toFun z (ρ z) := by
  rw [h.eq_last (by have := h.τ_nonneg z; linarith)]
  congr 1; ring

/-- When the part of the path is trivial, only the loop remains. -/
theorem eq_loop {z : Z} (hz : τ z = 0) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    conjFun c g ρ τ z t = g.toFun z t := by
  rw [h.eq_mid (by rw [hz]; exact ht.1) (by rw [hz]; linarith [ht.2]), hz]
  congr 1; simp

theorem length_le (z : Z) : V (cd F.dist (conjFun c g ρ τ z)) 0 1 ≤
    2 * V (cd F.dist (c.toFun z)) 0 1 + V (cd F.dist (g.toFun z)) 0 1 := by
  have h2 : V (cd F.dist (c.toFun z)) (ρ z) (ρ z + 3 * τ z) ≤ V (cd F.dist (c.toFun z)) 0 1 :=
    (V_mono_right (by have := h.τ_nonneg z; linarith) (h.le_one z)).trans
      (V_mono_left (h.ρ_nonneg z) (by have := h.τ_nonneg z; have := h.le_one z; linarith))
  rw [h.length_conjFun, two_mul]
  calc _ ≤ V (cd F.dist (c.toFun z)) 0 1 + V (cd F.dist (g.toFun z)) 0 1 +
        V (cd F.dist (c.toFun z)) 0 1 := by gcongr
    _ = _ := by ring

theorem family_closed (hd : F.DistInducesTopology) (z : Z) :
    (h.family hd).toFun z 0 = (h.family hd).toFun z 1 :=
  (h.at_zero z).trans (h.at_one z).symm

/-- The conjugated loops as a map to the loop space. -/
def toLoops (hd : F.DistInducesTopology) : C(Z, F.LoopSpace) :=
  (h.family hd).toLoops (h.family_closed hd)

theorem curve_toLoops (hd : F.DistInducesTopology) (z : Z) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    curve (h.toLoops hd z).1 t = conjFun c g ρ τ z t :=
  (h.family hd).curve_toLoops (h.family_closed hd) z ht

theorem toLoops_start (hd : F.DistInducesTopology) (z : Z) :
    (h.toLoops hd z).1 0 = c.toFun z (ρ z) :=
  (h.curve_toLoops hd z ⟨le_rfl, zero_le_one⟩).trans (h.at_zero z)

theorem toLoops_eq (hd : F.DistInducesTopology) {z : Z} (hz : τ z = 0) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : curve (h.toLoops hd z).1 t = g.toFun z t :=
  (h.curve_toLoops hd z ht).trans (h.eq_loop hz ht)

theorem length_toLoops (hd : F.DistInducesTopology) (z : Z) : F.length (h.toLoops hd z).1 ≤
    2 * V (cd F.dist (c.toFun z)) 0 1 + V (cd F.dist (g.toFun z)) 0 1 :=
  ((h.family hd).length_toLoops (h.family_closed hd) z).trans_le (h.length_le z)

end ConjData

end Conj

end RecipLen.FinslerMetric
