-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Fixed.Paths

/-!
Sub-paths and concatenation of paths of finite energy, with their energies and lengths.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology unitInterval

noncomputable section

namespace RecipLen

namespace Partition

variable {c c' : ℝ → ℝ → ℝ≥0∞} {a b : ℝ}

theorem V_congr (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → c x y = c' x y) : V c a b = V c' a b :=
  le_antisymm (V_le_V fun x y h1 h2 h3 ↦ (h x y h1 h2 h3).le.trans (le_V h2))
    (V_le_V fun x y h1 h2 h3 ↦ (h x y h1 h2 h3).ge.trans (le_V h2))

theorem V_zero (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → c x y = 0) : V c a b = 0 :=
  le_antisymm (V_le (W := fun _ ↦ 0) fun x y h1 h2 h3 ↦ by simp [h x y h1 h2 h3]) zero_le

theorem V_comp_le {φ : ℝ → ℝ} {r : ℝ≥0∞} (hφ : ∀ x y, a ≤ x → x ≤ y → y ≤ b → φ x ≤ φ y)
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → c x y ≤ r * c' (φ x) (φ y)) :
    V c a b ≤ r * V c' (φ a) (φ b) := by
  refine V_le (W := fun y ↦ r * V c' (φ a) (φ y)) fun x y hx hxy hy ↦ ?_
  calc r * V c' (φ a) (φ x) + c x y ≤ r * V c' (φ a) (φ x) + r * c' (φ x) (φ y) := by
        gcongr; exact h x y hx hxy hy
    _ = r * (V c' (φ a) (φ x) + c' (φ x) (φ y)) := (mul_add _ _ _).symm
    _ ≤ r * V c' (φ a) (φ y) := by
        gcongr
        exact (add_le_add_right (le_V (hφ x y hx hxy hy)) _).trans
          (V_add_le (hφ a x le_rfl hx (hxy.trans hy)) (hφ x y hx hxy hy))

variable {X : Type} (d : X → X → ℝ≥0∞) {f g : ℝ → X} {p q : ℝ}

theorem energy_affine_le (hq : 0 < q) (hg : ∀ u, a ≤ u → u ≤ b → g u = f (p + q * u)) :
    V (ce d g) a b ≤ ENNReal.ofReal q * V (ce d f) (p + q * a) (p + q * b) := by
  refine V_comp_le (φ := fun u ↦ p + q * u) (fun x y _ h _ ↦ by
    have := mul_le_mul_of_nonneg_left h hq.le; linarith) fun x y h1 h2 h3 ↦ ?_
  rw [ce, ce, hg x h1 (h2.trans h3), hg y (h1.trans h2) h3,
    show p + q * y - (p + q * x) = q * (y - x) by ring, ENNReal.ofReal_mul hq.le, ← mul_div_assoc,
    ENNReal.mul_div_mul_left _ _ (by simpa using hq) ENNReal.ofReal_ne_top]

/-- The energy of an affine change of parameter. -/
theorem energy_affine (hq : 0 < q) (hg : ∀ u, a ≤ u → u ≤ b → g u = f (p + q * u)) :
    V (ce d g) a b = ENNReal.ofReal q * V (ce d f) (p + q * a) (p + q * b) := by
  refine le_antisymm (energy_affine_le d hq hg) ?_
  have h := energy_affine_le d (g := f) (f := g) (a := p + q * a) (b := p + q * b) (p := -p / q)
    (q := 1 / q) (by positivity) (fun u h1 h2 ↦ by
      have e : -p / q + 1 / q * u = (u - p) / q := by ring
      have h3 : a ≤ (u - p) / q := by rw [le_div_iff₀ hq]; linarith
      have h4 : (u - p) / q ≤ b := by rw [div_le_iff₀ hq]; linarith
      rw [e, hg _ h3 h4]
      congr 1
      field_simp
      ring)
  have e1 : -p / q + 1 / q * (p + q * a) = a := by field_simp; ring
  have e2 : -p / q + 1 / q * (p + q * b) = b := by field_simp; ring
  rw [e1, e2] at h
  calc _ ≤ ENNReal.ofReal q * (ENNReal.ofReal (1 / q) * V (ce d g) a b) := by gcongr
    _ = V (ce d g) a b := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hq.le, mul_one_div_cancel hq.ne', ENNReal.ofReal_one,
        one_mul]

theorem length_affine_le (hq : 0 < q) (hg : ∀ u, a ≤ u → u ≤ b → g u = f (p + q * u)) :
    V (cd d g) a b ≤ V (cd d f) (p + q * a) (p + q * b) := by
  have := V_comp_le (c := cd d g) (c' := cd d f) (a := a) (b := b) (r := 1)
    (φ := fun u ↦ p + q * u) (fun x y _ h _ ↦ by
      have := mul_le_mul_of_nonneg_left h hq.le; linarith) fun x y h1 h2 h3 ↦ by
        rw [one_mul, cd, cd, hg x h1 (h2.trans h3), hg y (h1.trans h2) h3]
  rwa [one_mul] at this

/-- An affine change of parameter keeps the length. -/
theorem length_affine (hq : 0 < q) (hg : ∀ u, a ≤ u → u ≤ b → g u = f (p + q * u)) :
    V (cd d g) a b = V (cd d f) (p + q * a) (p + q * b) := by
  refine le_antisymm (length_affine_le d hq hg) ?_
  have h := length_affine_le d (g := f) (f := g) (a := p + q * a) (b := p + q * b) (p := -p / q)
    (q := 1 / q) (by positivity) (fun u h1 h2 ↦ by
      have e : -p / q + 1 / q * u = (u - p) / q := by ring
      have h3 : a ≤ (u - p) / q := by rw [le_div_iff₀ hq]; linarith
      have h4 : (u - p) / q ≤ b := by rw [div_le_iff₀ hq]; linarith
      rw [e, hg _ h3 h4]
      congr 1
      field_simp
      ring)
  have e1 : -p / q + 1 / q * (p + q * a) = a := by field_simp; ring
  have e2 : -p / q + 1 / q * (p + q * b) = b := by field_simp; ring
  rwa [e1, e2] at h

/-- If a sum is continuous and finite and both terms are lower semicontinuous, then the terms are
continuous. -/
theorem continuous_of_lsc_add {Z : Type} [TopologicalSpace Z] {f g : Z → ℝ≥0∞}
    (hf : LowerSemicontinuous f) (hg : LowerSemicontinuous g) (hfg : Continuous fun z ↦ f z + g z)
    (hfin : ∀ z, f z + g z ≠ ⊤) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun z ↦ tendsto_order.2 ⟨fun y hy ↦ hf z y hy, fun y hy ↦ ?_⟩
  rcases eq_or_ne (g z) 0 with h0 | h0
  · have h1 : f z + g z < y := by rwa [h0, add_zero]
    filter_upwards [hfg.continuousAt.eventually (gt_mem_nhds h1)] with w hw
    exact lt_of_le_of_lt le_self_add hw
  · have hgt : g z ≠ ⊤ := fun h ↦ hfin z (by rw [h, add_top])
    have hc : Continuous fun s : ℝ≥0∞ ↦ y + s := by fun_prop
    have h1 : f z + g z < y + g z := ENNReal.add_lt_add_right hgt hy
    have h2 : ∀ᶠ s in 𝓝[<] (g z), f z + g z < y + s :=
      (hc.continuousAt.eventually (lt_mem_nhds h1)).filter_mono nhdsWithin_le_nhds
    have : (𝓝[<] (g z)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h0⟩
    obtain ⟨s, hs, hs'⟩ := (h2.and self_mem_nhdsWithin).exists
    filter_upwards [hfg.continuousAt.eventually (gt_mem_nhds hs), hg z s hs'] with w h3 h4
    have h5 : f w + s < y + s := lt_of_le_of_lt (by gcongr) h3
    exact lt_of_add_lt_add_right h5

end Partition

namespace FinslerMetric

open Partition

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

/-- The length of a path. -/
def plen (γ : F.PathSpace) : ℝ := F.pl γ 1

theorem plen_nonneg (γ : F.PathSpace) : 0 ≤ F.plen γ := lam_nonneg _ _

theorem continuous_plen (hd : F.DistInducesTopology) : Continuous F.plen :=
  F.p_continuous_ll_one hd

theorem continuous_pc : Continuous fun q : C(I, M) × ℝ ↦ pc q.1 q.2 :=
  continuous_eval.comp
    (continuous_fst.prodMk ((continuous_projIcc (h := zero_le_one)).comp continuous_snd))

theorem continuous_ppc : Continuous fun q : F.PathSpace × ℝ ↦ pc q.1.1 q.2 :=
  continuous_pc.comp ((F.p_continuous_val.comp continuous_fst).prodMk continuous_snd)

theorem pc_zero (γ : C(I, M)) : pc γ 0 = γ 0 := pc_coe γ 0

theorem pc_one (γ : C(I, M)) : pc γ 1 = γ 1 := pc_coe γ 1

theorem pc_of_mem (γ : C(I, M)) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : pc γ u = γ ⟨u, h0, h1⟩ :=
  pc_coe γ ⟨u, h0, h1⟩

theorem path_ext {α β : F.PathSpace} (h : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → pc α.1 u = pc β.1 u) :
    α = β := by
  apply Subtype.ext
  ext t
  have := h t t.2.1 t.2.2
  rwa [pc_coe, pc_coe] at this

variable {F} in
/-- A family of paths is continuous when it is jointly continuous and its energy is continuous. -/
theorem continuous_toPath {Z : Type} [TopologicalSpace Z] {f : Z → F.PathSpace}
    (h1 : Continuous fun p : Z × I ↦ (f p.1).1 p.2) (h2 : Continuous fun z ↦ F.pE (f z).1) :
    Continuous f :=
  continuous_induced_rng.2 ((ContinuousMap.continuous_of_continuous_uncurry _ h1).prodMk h2)

/-! ### Sub-paths -/

/-- the underlying map of a sub-path -/
def subMap (a b : ℝ) (γ : C(I, M)) : C(I, M) :=
  ⟨fun t ↦ pc γ (a + (b - a) * t),
    continuous_pc.comp (continuous_const.prodMk (by fun_prop))⟩

theorem pc_subMap (a b : ℝ) (γ : C(I, M)) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    pc (subMap a b γ) u = pc γ (a + (b - a) * u) := by
  rw [pc_of_mem _ h0 h1]; rfl

theorem pE_subMap {a b : ℝ} (hab : a ≤ b) (γ : C(I, M)) :
    F.pE (subMap a b γ) = ENNReal.ofReal (b - a) * V (ce F.dist (pc γ)) a b := by
  rcases hab.eq_or_lt with rfl | h
  · rw [sub_self, ENNReal.ofReal_zero, zero_mul]
    refine V_zero fun x y h1 h2 h3 ↦ ?_
    rw [ce, pc_subMap _ _ _ h1 (h2.trans h3), pc_subMap _ _ _ (h1.trans h2) h3]
    simp [F.dist_self']
  · rw [pE, energy_affine F.dist (f := pc γ) (p := a) (sub_pos.2 h)
      fun u h0 h1 ↦ pc_subMap a b γ h0 h1]
    simp

theorem length_subMap {a b : ℝ} (hab : a ≤ b) (γ : C(I, M)) :
    V (cd F.dist (pc (subMap a b γ))) 0 1 = V (cd F.dist (pc γ)) a b := by
  rcases hab.eq_or_lt with rfl | h
  · rw [V_self (cd_self F.dist_self' _ _)]
    refine V_zero fun x y h1 h2 h3 ↦ ?_
    rw [cd, pc_subMap _ _ _ h1 (h2.trans h3), pc_subMap _ _ _ (h1.trans h2) h3]
    simp [F.dist_self']
  · rw [length_affine F.dist (f := pc γ) (p := a) (sub_pos.2 h)
      fun u h0 h1 ↦ pc_subMap a b γ h0 h1]
    simp

open Classical in
/-- The part of a path between the times `a ≤ b`, on the parameter interval `[0, 1]`. -/
def sub (a b : ℝ) (γ : F.PathSpace) : F.PathSpace :=
  if h : 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 then ⟨subMap a b γ.1, by
    rw [F.pE_subMap h.2.1]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (energy_ne_top (F.p_finite_energy γ) h.1 h.2.1 h.2.2).lt_top⟩ else γ

section Sub

variable {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b) (h1 : b ≤ 1) (γ : F.PathSpace)

include h0 hab h1

theorem sub_val : (F.sub a b γ).1 = subMap a b γ.1 := by
  have e : F.sub a b γ = ⟨subMap a b γ.1, _⟩ := dite_eq_left ⟨h0, hab, h1⟩
  rw [e]

theorem pc_sub {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    pc (F.sub a b γ).1 u = pc γ.1 (a + (b - a) * u) := by
  rw [F.sub_val h0 hab h1, pc_subMap a b _ hu hu']

theorem sub_zero' : (F.sub a b γ).1 0 = pc γ.1 a := by
  rw [← pc_zero, F.pc_sub h0 hab h1 γ le_rfl zero_le_one]; simp

theorem sub_one' : (F.sub a b γ).1 1 = pc γ.1 b := by
  rw [← pc_one, F.pc_sub h0 hab h1 γ zero_le_one le_rfl]; simp

theorem plen_sub : F.plen (F.sub a b γ) = (V (cd F.dist (pc γ.1)) a b).toReal := by
  rw [plen, pl, lam, F.sub_val h0 hab h1, F.length_subMap hab]

theorem plen_sub_le : F.plen (F.sub a b γ) ≤ F.plen γ := by
  rw [F.plen_sub h0 hab h1]
  exact ENNReal.toReal_mono (length_ne_top (F.p_finite_energy γ) le_rfl zero_le_one le_rfl)
    ((V_mono_right hab h1).trans (V_mono_left h0 (hab.trans h1)))

end Sub

theorem sub_whole (γ : F.PathSpace) : F.sub 0 1 γ = γ := by
  refine F.path_ext fun u h0 h1 ↦ ?_
  rw [F.pc_sub le_rfl zero_le_one le_rfl γ h0 h1]
  simp

section Families

variable {Z : Type} [TopologicalSpace Z] (hd : F.DistInducesTopology)

theorem continuous_subMap {a b : Z → ℝ} {γ : Z → C(I, M)} (ha : Continuous a) (hb : Continuous b)
    (hγ : Continuous γ) : Continuous fun z ↦ subMap (a z) (b z) (γ z) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact continuous_pc.comp ((hγ.comp continuous_fst).prodMk ((ha.comp continuous_fst).add
    (((hb.comp continuous_fst).sub (ha.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd))))

include hd in
/-- The energy between two times is lower semicontinuous. -/
theorem lsc_V {a b : Z → ℝ} {γ : Z → C(I, M)} (ha : Continuous a) (hb : Continuous b)
    (hγ : Continuous γ) (hab : ∀ z, a z ≤ b z) :
    LowerSemicontinuous fun z ↦ V (ce F.dist (pc (γ z))) (a z) (b z) := by
  intro z y hy
  have hlt : a z < b z := by
    refine lt_of_le_of_ne (hab z) fun h ↦ ?_
    simp only [h, V_self (ce_self F.dist_self' _ _)] at hy
    exact absurd hy not_lt_zero
  have hpos : ENNReal.ofReal (b z - a z) ≠ 0 := by simpa using hlt
  have h1 : y * ENNReal.ofReal (b z - a z) < F.pE (subMap (a z) (b z) (γ z)) := by
    rw [F.pE_subMap (hab z), mul_comm]
    exact ENNReal.mul_lt_mul_right hpos ENNReal.ofReal_ne_top hy
  obtain ⟨m, hm1, hm2⟩ := exists_between h1
  have hc : Continuous fun z ↦ y * ENNReal.ofReal (b z - a z) :=
    (ENNReal.continuous_const_mul hy.ne_top).comp (ENNReal.continuous_ofReal.comp (hb.sub ha))
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hm1),
    (continuous_subMap ha hb hγ).continuousAt.eventually (F.p_lsc_energy hd _ m hm2)] with w h2 h3
  have h4 := h2.trans h3
  rw [F.pE_subMap (hab w), mul_comm] at h4
  exact lt_of_mul_lt_mul_left' h4

include hd in
/-- The energy between two times depends continuously on the path and the times. -/
theorem continuous_V {a b : Z → ℝ} {γ : Z → F.PathSpace} (ha : Continuous a) (hb : Continuous b)
    (hγ : Continuous γ) (h0 : ∀ z, 0 ≤ a z) (hab : ∀ z, a z ≤ b z) (h1 : ∀ z, b z ≤ 1) :
    Continuous fun z ↦ V (ce F.dist (pc (γ z).1)) (a z) (b z) := by
  have hγ' : Continuous fun z ↦ (γ z).1 := F.p_continuous_val.comp hγ
  have e : ∀ z, V (ce F.dist (pc (γ z).1)) (a z) (b z) + (V (ce F.dist (pc (γ z).1)) 0 (a z) +
      V (ce F.dist (pc (γ z).1)) (b z) 1) = F.pE (γ z).1 := fun z ↦ by
    rw [pE, ← energy_add F.dist_triangle' _ (h0 z) ((hab z).trans (h1 z)),
      ← energy_add F.dist_triangle' _ (hab z) (h1 z)]
    ring
  refine continuous_of_lsc_add (F.lsc_V hd ha hb hγ' hab)
    ((F.lsc_V hd continuous_const ha hγ' h0).add (F.lsc_V hd hb continuous_const hγ' h1)) ?_ ?_
  · simp only [e]
    exact F.p_continuous_energy.comp hγ
  · intro z; rw [e]; exact (γ z).2.ne

include hd in
/-- Sub-paths depend continuously on the path and the times. -/
theorem continuous_sub {a b : Z → ℝ} {γ : Z → F.PathSpace} (ha : Continuous a) (hb : Continuous b)
    (hγ : Continuous γ) (h0 : ∀ z, 0 ≤ a z) (hab : ∀ z, a z ≤ b z) (h1 : ∀ z, b z ≤ 1) :
    Continuous fun z ↦ F.sub (a z) (b z) (γ z) := by
  have hγ' : Continuous fun z ↦ (γ z).1 := F.p_continuous_val.comp hγ
  refine continuous_toPath ?_ ?_
  · simp only [fun z ↦ F.sub_val (h0 z) (hab z) (h1 z) (γ z)]
    exact continuous_eval.comp
      (((continuous_subMap ha hb hγ').comp continuous_fst).prodMk continuous_snd)
  · simp only [fun z ↦ F.sub_val (h0 z) (hab z) (h1 z) (γ z), fun z ↦ F.pE_subMap (hab z) (γ z).1]
    refine continuous_iff_continuousAt.2 fun z ↦ ENNReal.Tendsto.mul
      ((ENNReal.continuous_ofReal.comp (hb.sub ha)).tendsto z)
      (.inr (energy_ne_top (F.p_finite_energy (γ z)) (h0 z) (hab z) (h1 z)))
      ((F.continuous_V hd ha hb hγ h0 hab h1).tendsto z) (.inr ENNReal.ofReal_ne_top)

end Families

/-! ### Concatenation -/

/-- the value of a concatenation: `α` on `[0, p]` and `β` on `[p, 1]` -/
def catFun (p : ℝ) (α β : C(I, M)) (t : ℝ) : M :=
  if t ≤ p then pc α (1 / p * t) else pc β (-p / (1 - p) + 1 / (1 - p) * t)

theorem continuous_catFun {Z : Type} [TopologicalSpace Z] {p : ℝ} (h0 : 0 < p) (h1 : p < 1)
    {α β : Z → C(I, M)} (hα : Continuous α) (hβ : Continuous β) (h : ∀ z, α z 1 = β z 0) :
    Continuous fun q : Z × ℝ ↦ catFun p (α q.1) (β q.1) q.2 := by
  refine Continuous.if_le
    (continuous_pc.comp ((hα.comp continuous_fst).prodMk (by fun_prop)))
    (continuous_pc.comp ((hβ.comp continuous_fst).prodMk (by fun_prop)))
    continuous_snd continuous_const fun q hq ↦ ?_
  have h2 : (1 : ℝ) - p ≠ 0 := by linarith
  rw [hq, one_div_mul_cancel h0.ne', show -p / (1 - p) + 1 / (1 - p) * p = 0 by ring, pc_one,
    pc_zero, h]

/-- the underlying map of a concatenation -/
def catMap {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (α β : C(I, M)) (h : α 1 = β 0) : C(I, M) :=
  ⟨fun t ↦ catFun p α β t, (continuous_catFun (Z := Unit) h0 h1 (α := fun _ ↦ α) (β := fun _ ↦ β)
    continuous_const continuous_const fun _ ↦ h).comp
      ((continuous_const (y := ())).prodMk continuous_subtype_val)⟩

section Cat

variable {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (α β : C(I, M)) (h : α 1 = β 0)

theorem pc_catMap {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    pc (catMap h0 h1 α β h) u = catFun p α β u := by
  rw [pc_of_mem _ hu hu']; rfl

theorem pc_catMap_left {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ p) :
    pc (catMap h0 h1 α β h) u = pc α (0 + 1 / p * u) := by
  rw [pc_catMap h0 h1 α β h hu (hu'.trans h1.le), catFun, ite_eq_left hu', zero_add]

theorem pc_catMap_right {u : ℝ} (hu : p ≤ u) (hu' : u ≤ 1) :
    pc (catMap h0 h1 α β h) u = pc β (-p / (1 - p) + 1 / (1 - p) * u) := by
  rcases hu.eq_or_lt with rfl | hlt
  · rw [pc_catMap_left h0 h1 α β h h0.le le_rfl, zero_add, one_div_mul_cancel h0.ne',
      show -p / (1 - p) + 1 / (1 - p) * p = 0 by ring, pc_one, pc_zero, h]
  · rw [pc_catMap h0 h1 α β h (h0.le.trans hu) hu', catFun, ite_eq_right (not_le.2 hlt)]

theorem pE_catMap : F.pE (catMap h0 h1 α β h) =
    ENNReal.ofReal (1 / p) * F.pE α + ENNReal.ofReal (1 / (1 - p)) * F.pE β := by
  have h2 : (0 : ℝ) < 1 - p := by linarith
  rw [pE, ← energy_add F.dist_triangle' _ h0.le h1.le,
    energy_affine F.dist (f := pc α) (p := 0) (q := 1 / p) (by positivity)
      (fun u hu hu' ↦ pc_catMap_left h0 h1 α β h hu hu'),
    energy_affine F.dist (f := pc β) (p := -p / (1 - p)) (q := 1 / (1 - p)) (by positivity)
      (fun u hu hu' ↦ pc_catMap_right h0 h1 α β h hu hu')]
  rw [show (0 : ℝ) + 1 / p * 0 = 0 by ring, show (0 : ℝ) + 1 / p * p = 1 by field_simp; ring,
    show -p / (1 - p) + 1 / (1 - p) * p = 0 by ring,
    show -p / (1 - p) + 1 / (1 - p) * 1 = 1 by field_simp; ring]
  rfl

theorem length_catMap : V (cd F.dist (pc (catMap h0 h1 α β h))) 0 1 =
    V (cd F.dist (pc α)) 0 1 + V (cd F.dist (pc β)) 0 1 := by
  have h2 : (0 : ℝ) < 1 - p := by linarith
  rw [← length_add F.dist_triangle' _ h0.le h1.le,
    length_affine F.dist (f := pc α) (p := 0) (q := 1 / p) (by positivity)
      (fun u hu hu' ↦ pc_catMap_left h0 h1 α β h hu hu'),
    length_affine F.dist (f := pc β) (p := -p / (1 - p)) (q := 1 / (1 - p)) (by positivity)
      (fun u hu hu' ↦ pc_catMap_right h0 h1 α β h hu hu')]
  rw [show (0 : ℝ) + 1 / p * 0 = 0 by ring, show (0 : ℝ) + 1 / p * p = 1 by field_simp; ring,
    show -p / (1 - p) + 1 / (1 - p) * p = 0 by ring,
    show -p / (1 - p) + 1 / (1 - p) * 1 = 1 by field_simp; ring]

end Cat

open Classical in
/-- The concatenation of two paths, the first one on `[0, p]` and the second one on `[p, 1]`. -/
def cat (p : ℝ) (α β : F.PathSpace) : F.PathSpace :=
  if h : 0 < p ∧ p < 1 ∧ α.1 1 = β.1 0 then ⟨catMap h.1 h.2.1 α.1 β.1 h.2.2, by
    rw [F.pE_catMap]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top α.2,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top β.2⟩⟩ else β

section Cat

variable {p : ℝ} (h0 : 0 < p) (h1 : p < 1) {α β : F.PathSpace} (h : α.1 1 = β.1 0)

include h0 h1 h

theorem cat_val : (F.cat p α β).1 = catMap h0 h1 α.1 β.1 h := by
  have e : F.cat p α β = ⟨catMap h0 h1 α.1 β.1 h, _⟩ := dite_eq_left ⟨h0, h1, h⟩
  rw [e]

theorem pc_cat_left {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ p) :
    pc (F.cat p α β).1 u = pc α.1 (1 / p * u) := by
  rw [F.cat_val h0 h1 h, pc_catMap_left h0 h1 _ _ h hu hu', zero_add]

theorem pc_cat_right {u : ℝ} (hu : p ≤ u) (hu' : u ≤ 1) :
    pc (F.cat p α β).1 u = pc β.1 (-p / (1 - p) + 1 / (1 - p) * u) := by
  rw [F.cat_val h0 h1 h, pc_catMap_right h0 h1 _ _ h hu hu']

theorem cat_zero : (F.cat p α β).1 0 = α.1 0 := by
  rw [← pc_zero, F.pc_cat_left h0 h1 h le_rfl h0.le, mul_zero, pc_zero]

theorem cat_one : (F.cat p α β).1 1 = β.1 1 := by
  have h2 : (1 : ℝ) - p ≠ 0 := by linarith
  rw [← pc_one, F.pc_cat_right h0 h1 h h1.le le_rfl,
    show -p / (1 - p) + 1 / (1 - p) * 1 = 1 by field_simp; ring, pc_one]

theorem plen_cat : F.plen (F.cat p α β) = F.plen α + F.plen β := by
  unfold plen pl lam
  rw [F.cat_val h0 h1 h, F.length_catMap, ENNReal.toReal_add
    (length_ne_top (F.p_finite_energy α) le_rfl zero_le_one le_rfl)
    (length_ne_top (F.p_finite_energy β) le_rfl zero_le_one le_rfl)]

end Cat

/-- Concatenation is continuous. -/
theorem continuous_cat {Z : Type} [TopologicalSpace Z] {p : ℝ} (h0 : 0 < p) (h1 : p < 1)
    {α β : Z → F.PathSpace} (hα : Continuous α) (hβ : Continuous β)
    (h : ∀ z, (α z).1 1 = (β z).1 0) : Continuous fun z ↦ F.cat p (α z) (β z) := by
  refine continuous_toPath ?_ ?_
  · simp only [fun z ↦ F.cat_val h0 h1 (h z)]
    exact (continuous_catFun h0 h1 (F.p_continuous_val.comp hα) (F.p_continuous_val.comp hβ) h).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  · simp only [fun z ↦ F.cat_val h0 h1 (h z), F.pE_catMap]
    exact ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
      (F.p_continuous_energy.comp hα)).add ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
      (F.p_continuous_energy.comp hβ))

end FinslerMetric

end RecipLen
