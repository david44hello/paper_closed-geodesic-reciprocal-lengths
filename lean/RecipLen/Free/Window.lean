-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Reparam

/-!
Partition sums under an affine change of time, and continuity of the energy on a moving window.
-/

@[expose] public section

open scoped ENNReal Topology

noncomputable section

namespace RecipLen.Partition

variable {c c' : ℝ → ℝ → ℝ≥0∞} {a b : ℝ} {S : ℝ≥0∞}

theorem V_window_congr (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → c x y = c' x y) : V c a b = V c' a b :=
  le_antisymm (V_le_V fun x y hx hxy hy ↦ (h x y hx hxy hy).le.trans (le_V hxy))
    (V_le_V fun x y hx hxy hy ↦ (h x y hx hxy hy).ge.trans (le_V hxy))

theorem Chain.comp_mono {φ : ℝ → ℝ} (hφ : Monotone φ)
    (h : Chain (fun x y ↦ c (φ x) (φ y)) a b S) : Chain c (φ a) (φ b) S := by
  induction h with
  | nil => exact .nil
  | snoc _ hxy ih => exact ih.snoc (hφ hxy)

theorem V_comp_orderIso (e : ℝ ≃o ℝ) :
    V (fun x y ↦ c (e x) (e y)) a b = V c (e a) (e b) := by
  have key : ∀ (c : ℝ → ℝ → ℝ≥0∞) (e : ℝ ≃o ℝ) (a b : ℝ),
      V (fun x y ↦ c (e x) (e y)) a b ≤ V c (e a) (e b) := fun c e a b ↦
    iSup_le fun S ↦ (S.2.comp_mono e.monotone).le_V
  refine le_antisymm (key c e a b) ?_
  simpa using key (fun x y ↦ c (e x) (e y)) e.symm (e a) (e b)

theorem Chain.neg (h : Chain c a b S) : Chain (fun x y ↦ c (-y) (-x)) (-b) (-a) S := by
  induction h with
  | nil => exact .nil
  | @snoc x y S _ hxy ih =>
    have h1 : Chain (fun x y ↦ c (-y) (-x)) (-y) (-x) (c x y) := by
      simpa using chain_single (c := fun x y ↦ c (-y) (-x)) (neg_le_neg hxy)
    rw [add_comm]
    exact h1.trans ih

theorem V_neg : V (fun x y ↦ c (-y) (-x)) a b = V c (-b) (-a) := by
  have key : ∀ (c : ℝ → ℝ → ℝ≥0∞) (a b : ℝ), V c a b ≤ V (fun x y ↦ c (-y) (-x)) (-b) (-a) :=
    fun c a b ↦ iSup_le fun S ↦ S.2.neg.le_V
  refine le_antisymm ?_ ?_
  · simpa using key (fun x y ↦ c (-y) (-x)) a b
  · simpa using key c (-b) (-a)

theorem V_const_mul (m : ℝ≥0∞) : V (fun x y ↦ m * c x y) a b = m * V c a b := by
  refine le_antisymm (V_le (W := fun y ↦ m * V c a y) fun x y hx hxy _ ↦ ?_) ?_
  · rw [← mul_add]
    exact mul_le_mul_right ((add_le_add_right (le_V hxy) _).trans (V_add_le hx hxy)) m
  · rw [V, ENNReal.mul_iSup]
    refine iSup_le fun S ↦ Chain.le_V ?_
    obtain ⟨S, hS⟩ := S
    change Chain (fun x y ↦ m * c x y) a b (m * S)
    induction hS with
    | nil => simpa using Chain.nil
    | snoc _ hxy ih => rw [mul_add]; exact ih.snoc hxy

/-- The increasing affine map `t ↦ p + m t`. -/
def affine (p : ℝ) {m : ℝ} (hm : 0 < m) : ℝ ≃o ℝ :=
  (OrderIso.mulLeft₀ m hm).trans (OrderIso.addLeft p)

theorem affine_apply (p : ℝ) {m : ℝ} (hm : 0 < m) (t : ℝ) : affine p hm t = p + m * t := rfl

variable {X : Type} {d : X → X → ℝ≥0∞} (f : ℝ → X)

theorem length_window_affine (p : ℝ) {m : ℝ} (hm : 0 < m) :
    V (cd d fun t ↦ f (p + m * t)) a b = V (cd d f) (p + m * a) (p + m * b) :=
  V_comp_orderIso (c := cd d f) (affine p hm)

theorem energy_window_affine (p : ℝ) {m : ℝ} (hm : 0 < m) :
    V (ce d fun t ↦ f (p + m * t)) a b =
      ENNReal.ofReal m * V (ce d f) (p + m * a) (p + m * b) := by
  have h1 := V_comp_orderIso (c := ce d f) (a := a) (b := b) (affine p hm)
  simp only [affine_apply] at h1
  rw [← h1, ← V_const_mul]
  refine V_window_congr fun x y _ _ _ ↦ ?_
  have hm0 : ENNReal.ofReal m ≠ 0 := by simpa using hm
  unfold ce
  rw [show p + m * y - (p + m * x) = m * (y - x) by ring, ENNReal.ofReal_mul hm.le, ← mul_div_assoc,
    ENNReal.mul_div_mul_left _ _ hm0 ENNReal.ofReal_ne_top]

variable (ds : ∀ x y, d x y = d y x)

include ds in
theorem length_window_affine_neg (p : ℝ) {m : ℝ} (hm : 0 < m) :
    V (cd d fun t ↦ f (p - m * t)) a b = V (cd d f) (p - m * b) (p - m * a) := by
  have h1 := length_window_affine (d := d) (a := a) (b := b) (fun t ↦ f (-t)) (-p) hm
  have h2 : (fun t ↦ f (-(-p + m * t))) = fun t ↦ f (p - m * t) := by funext t; congr 1; ring
  rw [h2] at h1
  have h3 : cd d (fun t ↦ f (-t)) = fun x y ↦ cd d f (-y) (-x) := by
    funext x y; exact ds _ _
  rw [h1, h3, V_neg]
  congr 1 <;> ring

include ds in
theorem energy_window_affine_neg (p : ℝ) {m : ℝ} (hm : 0 < m) :
    V (ce d fun t ↦ f (p - m * t)) a b =
      ENNReal.ofReal m * V (ce d f) (p - m * b) (p - m * a) := by
  have h1 := energy_window_affine (d := d) (a := a) (b := b) (fun t ↦ f (-t)) (-p) hm
  have h2 : (fun t ↦ f (-(-p + m * t))) = fun t ↦ f (p - m * t) := by funext t; congr 1; ring
  rw [h2] at h1
  have h3 : ce d (fun t ↦ f (-t)) = fun x y ↦ ce d f (-y) (-x) := by
    funext x y
    unfold ce
    rw [ds, show -x - -y = y - x by ring]
  rw [h1, h3, V_neg]
  congr 2 <;> ring

/-! ### Continuity on a moving window -/

variable [TopologicalSpace X] {Z : Type} [TopologicalSpace Z]
  (hd : Continuous fun p : X × X ↦ d p.1 p.2) (d0 : ∀ x, d x x = 0)
  {f : Z → ℝ → X} (hf : Continuous fun p : Z × ℝ ↦ f p.1 p.2) {u v : Z → ℝ}
  (hu : Continuous u) (hv : Continuous v)

include hd d0 hf hu hv in
/-- The energy on a moving window is lower semicontinuous. -/
theorem lsc_window (z₀ : Z) {r : ℝ≥0∞} (hr : r < V (ce d (f z₀)) (u z₀) (v z₀)) :
    ∀ᶠ z in 𝓝 z₀, r < V (ce d (f z)) (u z) (v z) := by
  obtain ⟨N, t, ht, h0, hN, hlt⟩ := exists_strict_of_lt_V (ce_self d0 (f z₀)) hr
  have hle : u z₀ ≤ v z₀ := h0 ▸ hN ▸ ht.monotone N.zero_le
  rcases hle.eq_or_lt with heq | huv
  · rw [← heq, V_self (ce_self d0 _ _)] at hr
    exact absurd hr not_lt_zero
  have hpos : 0 < v z₀ - u z₀ := sub_pos.2 huv
  set w : ℕ → ℝ := fun j ↦ (t j - u z₀) / (v z₀ - u z₀) with hw
  have hwm : StrictMono w := fun i j hij ↦ by
    simp only [hw]; gcongr; exact ht hij
  set s : Z → ℕ → ℝ := fun z j ↦ u z + (v z - u z) * w j with hs
  have hs0 : ∀ j, s z₀ j = t j := fun j ↦ by
    simp only [hs, hw]; field_simp; ring
  have hsc : ∀ j, Continuous fun z ↦ s z j := fun j ↦ hu.add ((hv.sub hu).mul_const _)
  have hpt : ∀ j, Continuous fun z ↦ f z (s z j) := fun j ↦
    hf.comp (continuous_id.prodMk (hsc j))
  have hcont : ContinuousAt (fun z ↦ ∑ j ∈ Finset.range N, ce d (f z) (s z j) (s z (j + 1))) z₀ := by
    refine tendsto_finsetSum _ fun j _ ↦ ?_
    have hne : ENNReal.ofReal (s z₀ (j + 1) - s z₀ j) ≠ 0 := by
      rw [hs0, hs0]; simpa using ht j.lt_succ_self
    exact ENNReal.Tendsto.div
      (((ENNReal.continuous_pow 2).comp (hd.comp ((hpt j).prodMk (hpt (j + 1))))).tendsto z₀)
      (.inr hne) ((ENNReal.continuous_ofReal.comp ((hsc (j + 1)).sub (hsc j))).tendsto z₀)
      (.inl ENNReal.ofReal_ne_top)
  have hz₀ : r < ∑ j ∈ Finset.range N, ce d (f z₀) (s z₀ j) (s z₀ (j + 1)) := by
    simpa only [hs0] using hlt
  filter_upwards [hcont.eventually (lt_mem_nhds hz₀),
    (hv.sub hu).continuousAt.eventually (lt_mem_nhds hpos)] with z h1 h2
  refine h1.trans_le ?_
  change 0 < v z - u z at h2
  have hsm : StrictMono (s z) := fun i j hij ↦ by
    simp only [hs]
    have := mul_lt_mul_of_pos_left (hwm hij) h2
    linarith
  have h3 := (chain_of_monotone (c := ce d (f z)) hsm.monotone N).le_V
  have e0 : s z 0 = u z := by simp [hs, hw, h0]
  have eN : s z N = v z := by simp [hs, hw, hN, hpos.ne']
  rwa [e0, eN] at h3

variable (dt : ∀ x y z, d x z ≤ d x y + d y z)

include hd d0 hf hu hv dt in
/-- The energy on a moving window is continuous when the total energy is. -/
theorem continuous_window (hfin : ∀ z, V (ce d (f z)) 0 1 ≠ ⊤)
    (hE : Continuous fun z ↦ V (ce d (f z)) 0 1) (h0 : ∀ z, 0 ≤ u z) (huv : ∀ z, u z ≤ v z)
    (h1 : ∀ z, v z ≤ 1) : Continuous fun z ↦ V (ce d (f z)) (u z) (v z) := by
  rw [continuous_iff_continuousAt]
  refine fun z₀ ↦ tendsto_order.2 ⟨fun r hr ↦ lsc_window hd d0 hf hu hv z₀ hr, fun r hr ↦ ?_⟩
  have hsum : ∀ z, V (ce d (f z)) 0 (u z) + V (ce d (f z)) (v z) 1 + V (ce d (f z)) (u z) (v z) =
      V (ce d (f z)) 0 1 := fun z ↦ by
    rw [← energy_add dt (f z) (h0 z) ((huv z).trans (h1 z)), ← energy_add dt (f z) (huv z) (h1 z)]
    ring
  set A : Z → ℝ≥0∞ := fun z ↦ V (ce d (f z)) 0 (u z)
  set B : Z → ℝ≥0∞ := fun z ↦ V (ce d (f z)) (v z) 1
  set W : Z → ℝ≥0∞ := fun z ↦ V (ce d (f z)) (u z) (v z)
  have hA : ∀ z, A z ≠ ⊤ := fun z ↦ ne_top_of_le_ne_top (hfin z)
    (V_mono_right (h0 z) ((huv z).trans (h1 z)))
  have hB : ∀ z, B z ≠ ⊤ := fun z ↦ ne_top_of_le_ne_top (hfin z)
    (V_mono_left ((h0 z).trans (huv z)) (h1 z))
  -- a margin
  obtain ⟨δ, hδ, hδr⟩ : ∃ δ : NNReal, 0 < δ ∧ W z₀ + δ + δ + δ < r := by
    obtain ⟨ε, hε, hεr⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 hr
    refine ⟨ε / 3, by positivity, ?_⟩
    rw [add_assoc, add_assoc, ← ENNReal.coe_add, ← ENNReal.coe_add]
    convert hεr using 3
    ring
  have hlow : ∀ {G : Z → ℝ≥0∞}, G z₀ ≠ ⊤ →
      (∀ r < G z₀, ∀ᶠ z in 𝓝 z₀, r < G z) → ∀ᶠ z in 𝓝 z₀, G z₀ ≤ G z + δ := by
    intro G hG h
    rcases eq_or_ne (G z₀) 0 with h0 | h0
    · exact .of_forall fun z ↦ by rw [h0]; exact zero_le
    filter_upwards [h (G z₀ - δ) (ENNReal.sub_lt_self hG h0 (by simpa using hδ.ne'))] with z hz
    exact tsub_le_iff_right.1 hz.le
  have ev1 := hlow (hA z₀) fun r hr ↦ lsc_window hd d0 hf continuous_const hu z₀ hr
  have ev2 := hlow (hB z₀) fun r hr ↦ lsc_window hd d0 hf hv continuous_const z₀ hr
  have ev3 : ∀ᶠ z in 𝓝 z₀, V (ce d (f z)) 0 1 < V (ce d (f z₀)) 0 1 + δ :=
    hE.continuousAt.eventually (gt_mem_nhds (ENNReal.lt_add_right (hfin z₀) (by simpa using hδ.ne')))
  filter_upwards [ev1, ev2, ev3] with z e1 e2 e3
  rw [← hsum z, ← hsum z₀] at e3
  have h4 : A z + B z + W z < A z + B z + (W z₀ + δ + δ + δ) := by
    calc A z + B z + W z < A z₀ + B z₀ + W z₀ + δ := e3
      _ ≤ (A z + δ) + (B z + δ) + W z₀ + δ := by gcongr
      _ = _ := by ring
  exact (lt_of_add_lt_add_left h4).trans hδr

end RecipLen.Partition
