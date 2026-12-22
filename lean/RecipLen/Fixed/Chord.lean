-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Fixed.Inputs

/-!
Replacing the pieces of a path by short geodesics, continuously.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology unitInterval

noncomputable section

namespace RecipLen

namespace FinslerMetric

open Partition

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

theorem ofReal_div_sq {s : ℝ} (hs : 0 < s) (D : ℝ≥0∞) :
    ENNReal.ofReal (s / s ^ 2) * D = D / ENNReal.ofReal s := by
  rw [show s / s ^ 2 = 1 / s by field_simp, ENNReal.ofReal_div_of_pos hs, ENNReal.ofReal_one,
    ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_one]

/-- a path is small when it stays within `ρ` of its starting point -/
def Small (ρ : ℝ) (γ : F.PathSpace) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 → F.dist (pc γ.1 0) (pc γ.1 t) < ENNReal.ofReal ρ

variable {F}
variable (G : F.ShortGeodesics)

namespace ShortGeodesics

/-- the path `γ`, with its part before the time `s` replaced by a short geodesic -/
def chordFun (s : ℝ) (γ : C(I, M)) (t : ℝ) : M :=
  if t ≤ s then G.S (pc γ 0) (pc γ s) (t / s) else pc γ t

theorem chordFun_zero (γ : F.PathSpace) (h : F.Small G.ρ γ) {t : ℝ} (ht : 0 ≤ t) :
    G.chordFun 0 γ.1 t = pc γ.1 t := by
  unfold chordFun
  split_ifs with h1
  · obtain rfl := le_antisymm h1 ht
    rw [div_zero, G.left _ _ (h 0 le_rfl zero_le_one)]
  · rfl

theorem dist_left (γ : F.PathSpace) (h : F.Small G.ρ γ) {s t : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (ht : 0 ≤ t) (hts : t ≤ s) :
    F.dist (pc γ.1 0) (G.S (pc γ.1 0) (pc γ.1 s) (t / s)) ≤ F.dist (pc γ.1 0) (pc γ.1 s) := by
  have hm : t / s ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ hts hs⟩
  have h1 := G.speed _ _ (h s hs hs1) 0 ⟨le_rfl, zero_le_one⟩ _ hm hm.1
  rw [G.left _ _ (h s hs hs1), _root_.sub_zero] at h1
  rw [h1]
  calc _ ≤ ENNReal.ofReal 1 * F.dist (pc γ.1 0) (pc γ.1 s) := by gcongr; exact hm.2
    _ = _ := by rw [ENNReal.ofReal_one, one_mul]

variable (hd : F.DistInducesTopology)

include hd in
/-- joint continuity of the deformed path -/
theorem continuous_chordFun {Z : Type} [TopologicalSpace Z] {s : Z → ℝ} {γ : Z → F.PathSpace}
    (hs : Continuous s) (hγ : Continuous γ) (h0 : ∀ z, 0 ≤ s z) (h1 : ∀ z, s z ≤ 1)
    (hsm : ∀ z, F.Small G.ρ (γ z)) :
    Continuous fun q : Z × I ↦ G.chordFun (s q.1) (γ q.1).1 q.2 := by
  have hs' : Continuous fun q : Z × I ↦ s q.1 := hs.comp continuous_fst
  have ht : Continuous fun q : Z × I ↦ (q.2 : ℝ) := continuous_subtype_val.comp continuous_snd
  have hγ' : Continuous fun q : Z × I ↦ γ q.1 := hγ.comp continuous_fst
  have hev : ∀ {u : Z × I → ℝ}, Continuous u → Continuous fun q : Z × I ↦ pc (γ q.1).1 (u q) :=
    fun hu ↦ F.continuous_ppc.comp (hγ'.prodMk hu)
  refine continuous_if_le ht hs' ?_ (hev ht).continuousOn ?_
  · rintro ⟨z, t⟩ (hts : (t : ℝ) ≤ s z)
    rcases (h0 z).eq_or_lt with hz | hz
    · -- at the time `0` everything is close to the starting point
      have ht0 : (t : ℝ) = 0 := le_antisymm (hz ▸ hts) t.2.1
      have hval : G.S (pc (γ z).1 0) (pc (γ z).1 (s z)) (t / s z) = pc (γ z).1 0 := by
        rw [ht0, zero_div, G.left _ _ (hsm z _ (h0 z) (h1 z))]
      intro U hU
      change U ∈ 𝓝 (G.S (pc (γ z).1 0) (pc (γ z).1 (s z)) ((t : ℝ) / s z)) at hU
      rw [hval] at hU
      obtain ⟨r, hr, hrU⟩ := (hd _ _).1 hU
      have hc : Continuous fun q : Z × I ↦ F.dist (pc (γ z).1 0) (pc (γ q.1).1 0) +
          F.dist (pc (γ q.1).1 0) (pc (γ q.1).1 (s q.1)) :=
        ((F.continuous_dist' hd).comp (continuous_const.prodMk (hev continuous_const))).add
          ((F.continuous_dist' hd).comp ((hev continuous_const).prodMk (hev hs')))
      have hlt : F.dist (pc (γ z).1 0) (pc (γ z).1 0) +
          F.dist (pc (γ z).1 0) (pc (γ z).1 (s z)) < r := by
        rw [← hz, F.dist_self', add_zero]; exact hr
      have hev1 := (hc.continuousAt (x := (z, t))).eventually (gt_mem_nhds hlt)
      change ∀ᶠ q in 𝓝[_] (z, t), _ ∈ U
      filter_upwards [hev1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hq'
      apply hrU
      refine lt_of_le_of_lt ((F.dist_triangle' _ (pc (γ q.1).1 0) _).trans ?_) hq
      gcongr
      exact G.dist_left _ (hsm q.1) (h0 q.1) (h1 q.1) q.2.2.1 hq'
    · have hdiv : ContinuousAt (fun q : Z × I ↦ (q.2 : ℝ) / s q.1) (z, t) :=
        ht.continuousAt.div hs'.continuousAt hz.ne'
      have hin : ((pc (γ z).1 0, pc (γ z).1 (s z)), (t : ℝ) / s z) ∈
          ({q | F.dist q.1 q.2 < ENNReal.ofReal G.ρ} ×ˢ Set.Icc 0 1 : Set ((M × M) × ℝ)) :=
        ⟨hsm z _ (h0 z) (h1 z), div_nonneg t.2.1 (h0 z), div_le_one_of_le₀ hts (h0 z)⟩
      have hf : ContinuousAt (fun q : Z × I ↦
          ((pc (γ q.1).1 0, pc (γ q.1).1 (s q.1)), (q.2 : ℝ) / s q.1)) (z, t) :=
        ((hev continuous_const).continuousAt.prodMk (hev hs').continuousAt).prodMk hdiv
      have hw := G.continuousOn _ hin
      refine Filter.Tendsto.comp hw (tendsto_nhdsWithin_iff.2
        ⟨hf.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩)
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact ⟨hsm q.1 _ (h0 q.1) (h1 q.1), div_nonneg q.2.2.1 (h0 q.1), div_le_one_of_le₀ hq (h0 q.1)⟩
  · rintro ⟨z, t⟩ (hts : (t : ℝ) = s z)
    change G.S _ _ ((t : ℝ) / s z) = pc (γ z).1 t
    rcases (h0 z).eq_or_lt with hz | hz
    · rw [hts, ← hz, div_zero, G.left _ _ (by rw [F.dist_self']; simpa using G.ρ_pos)]
    · rw [hts, div_self hz.ne', G.right _ _ (hsm z _ (h0 z) (h1 z))]

/-- the deformed path as a continuous map -/
def chordMap {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {γ : F.PathSpace} (h : F.Small G.ρ γ) : C(I, M) :=
  ⟨fun t ↦ G.chordFun s γ.1 t, (G.continuous_chordFun hd (Z := Unit) (s := fun _ ↦ s)
    (γ := fun _ ↦ γ) continuous_const continuous_const (fun _ ↦ h0) (fun _ ↦ h1) (fun _ ↦ h)).comp
      ((continuous_const (y := ())).prodMk continuous_id)⟩

section Values

variable {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {γ : F.PathSpace} (h : F.Small G.ρ γ)

theorem pc_chordMap {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    pc (G.chordMap hd h0 h1 h) u = G.chordFun s γ.1 u := by
  rw [pc_of_mem _ hu hu']; rfl

theorem chord_left_dist {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ s) (hs : 0 < s) :
    F.dist (pc (G.chordMap hd h0 h1 h) x) (pc (G.chordMap hd h0 h1 h) y) =
      ENNReal.ofReal ((y - x) / s) * F.dist (pc γ.1 0) (pc γ.1 s) := by
  rw [G.pc_chordMap hd h0 h1 h hx ((hxy.trans hy).trans h1),
    G.pc_chordMap hd h0 h1 h (hx.trans hxy) (hy.trans h1), chordFun, chordFun,
    ite_eq_left (hxy.trans hy), ite_eq_left hy, G.speed _ _ (h s h0 h1) _
      ⟨div_nonneg hx h0, div_le_one_of_le₀ (hxy.trans hy) h0⟩ _
      ⟨div_nonneg (hx.trans hxy) h0, div_le_one_of_le₀ hy h0⟩ (by gcongr), ← sub_div]

theorem chord_right {u : ℝ} (hu : s ≤ u) (hu' : u ≤ 1) :
    pc (G.chordMap hd h0 h1 h) u = pc γ.1 u := by
  rw [G.pc_chordMap hd h0 h1 h (h0.trans hu) hu', chordFun]
  split_ifs with h2
  · obtain rfl := le_antisymm h2 hu
    rcases h0.eq_or_lt with hz | hz
    · rw [← hz, div_zero, G.left _ _ (by rw [F.dist_self']; simpa using G.ρ_pos)]
    · rw [div_self hz.ne', G.right _ _ (h u h0 h1)]
  · rfl

theorem pE_chordMap : F.pE (G.chordMap hd h0 h1 h) =
    ce F.dist (pc γ.1) 0 s + V (ce F.dist (pc γ.1)) s 1 := by
  rw [pE, ← energy_add F.dist_triangle' _ h0 h1]
  congr 1
  · rcases h0.eq_or_lt with rfl | hs
    · rw [V_self (ce_self F.dist_self' _ _), ce_self F.dist_self']
    have hle : ∀ x y, 0 ≤ x → x ≤ y → y ≤ s → ce F.dist (pc (G.chordMap hd h0 h1 h)) x y =
        ENNReal.ofReal ((y - x) / s ^ 2) * F.dist (pc γ.1 0) (pc γ.1 s) ^ 2 := by
      intro x y hx hxy hy
      rw [ce, G.chord_left_dist hd h0 h1 h hx hxy hy hs]
      rcases hxy.eq_or_lt with rfl | hlt
      · simp
      · have hpos : 0 < y - x := sub_pos.2 hlt
        have hne : ENNReal.ofReal (y - x) ≠ 0 := by simpa using hlt
        rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), mul_comm, mul_div_assoc, mul_comm,
          ← ENNReal.ofReal_div_of_pos hpos]
        congr 2
        field_simp
    refine le_antisymm ?_ ?_
    · have := V_le (c := ce F.dist (pc (G.chordMap hd h0 h1 h))) (a := 0) (b := s)
        (W := fun y ↦ ENNReal.ofReal (y / s ^ 2) * F.dist (pc γ.1 0) (pc γ.1 s) ^ 2)
        fun x y hx hxy hy ↦ by
          rw [hle x y hx hxy hy, ← add_mul, ← ENNReal.ofReal_add (by positivity)
            (div_nonneg (sub_nonneg.2 hxy) (by positivity))]
          apply le_of_eq
          congr 2
          ring
      refine this.trans (le_of_eq ?_)
      rw [ce, _root_.sub_zero, ofReal_div_sq hs]
    · refine le_trans (le_of_eq ?_) (le_V h0)
      rw [hle 0 s le_rfl h0 le_rfl, ce, _root_.sub_zero, ofReal_div_sq hs]
  · refine V_congr fun x y hx hxy hy ↦ ?_
    rw [ce, ce, G.chord_right hd h0 h1 h hx (hxy.trans hy), G.chord_right hd h0 h1 h (hx.trans hxy) hy]

theorem length_chordMap : V (cd F.dist (pc (G.chordMap hd h0 h1 h))) 0 1 ≤
    V (cd F.dist (pc γ.1)) 0 1 := by
  rw [← length_add F.dist_triangle' _ h0 h1, ← length_add F.dist_triangle' (pc γ.1) h0 h1]
  gcongr
  · refine le_trans ?_ (le_V h0)
    rcases h0.eq_or_lt with rfl | hs
    · rw [V_self (cd_self F.dist_self' _ _)]; exact zero_le
    have := V_le (c := cd F.dist (pc (G.chordMap hd h0 h1 h))) (a := 0) (b := s)
      (W := fun y ↦ ENNReal.ofReal (y / s) * F.dist (pc γ.1 0) (pc γ.1 s))
      fun x y hx hxy hy ↦ by
        rw [cd, G.chord_left_dist hd h0 h1 h hx hxy hy hs, ← add_mul,
          ← ENNReal.ofReal_add (by positivity) (div_nonneg (sub_nonneg.2 hxy) h0)]
        apply le_of_eq
        congr 2
        ring
    refine this.trans (le_of_eq ?_)
    rw [div_self hs.ne', ENNReal.ofReal_one, one_mul, cd]
  · refine le_of_eq (V_congr fun x y hx hxy hy ↦ ?_)
    rw [cd, cd, G.chord_right hd h0 h1 h hx (hxy.trans hy), G.chord_right hd h0 h1 h (hx.trans hxy) hy]

end Values

open Classical in
/-- The path `γ`, with its part before the time `s` replaced by a short geodesic. -/
def chord (s : ℝ) (γ : F.PathSpace) : F.PathSpace :=
  if h : (0 ≤ s ∧ s ≤ 1) ∧ F.Small G.ρ γ then ⟨G.chordMap hd h.1.1 h.1.2 h.2, by
    rw [G.pE_chordMap]
    refine ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt (le_V h.1.1) ?_, ?_⟩
    · exact (energy_ne_top (F.p_finite_energy γ) le_rfl h.1.1 h.1.2).lt_top
    · exact (energy_ne_top (F.p_finite_energy γ) h.1.1 h.1.2 le_rfl).lt_top⟩ else γ

section Values

variable {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {γ : F.PathSpace} (h : F.Small G.ρ γ)

include h0 h1 h in
theorem chord_val : (G.chord hd s γ).1 = G.chordMap hd h0 h1 h := by
  have e : G.chord hd s γ = ⟨G.chordMap hd h0 h1 h, _⟩ := dite_eq_left ⟨⟨h0, h1⟩, h⟩
  rw [e]

include h0 h1 h in
theorem chord_start : (G.chord hd s γ).1 0 = γ.1 0 := by
  rw [G.chord_val hd h0 h1 h, ← pc_zero, G.pc_chordMap hd h0 h1 h le_rfl zero_le_one, chordFun,
    ite_eq_left h0, zero_div, G.left _ _ (h s h0 h1), pc_zero]

include h0 h1 h in
theorem chord_end : (G.chord hd s γ).1 1 = γ.1 1 := by
  rw [G.chord_val hd h0 h1 h, ← pc_one, G.chord_right hd h0 h1 h h1 le_rfl, pc_one]

include h0 h1 h in
theorem plen_chord : F.plen (G.chord hd s γ) ≤ F.plen γ := by
  unfold plen pl lam
  rw [G.chord_val hd h0 h1 h]
  exact ENNReal.toReal_mono (length_ne_top (F.p_finite_energy γ) le_rfl zero_le_one le_rfl)
    (G.length_chordMap hd h0 h1 h)

end Values

theorem chord_zero {γ : F.PathSpace} (h : F.Small G.ρ γ) : G.chord hd 0 γ = γ := by
  refine F.path_ext fun u hu hu' ↦ ?_
  rw [G.chord_val hd le_rfl zero_le_one h, G.chord_right hd le_rfl zero_le_one h hu hu']

/-- The deformation is continuous. -/
theorem continuous_chord {Z : Type} [TopologicalSpace Z] {s : Z → ℝ} {γ : Z → F.PathSpace}
    (hs : Continuous s) (hγ : Continuous γ) (h0 : ∀ z, 0 ≤ s z) (h1 : ∀ z, s z ≤ 1)
    (hsm : ∀ z, F.Small G.ρ (γ z)) : Continuous fun z ↦ G.chord hd (s z) (γ z) := by
  refine continuous_toPath ?_ ?_
  · simp only [fun z ↦ G.chord_val hd (h0 z) (h1 z) (hsm z)]
    exact G.continuous_chordFun hd hs hγ h0 h1 hsm
  · simp only [fun z ↦ G.chord_val hd (h0 z) (h1 z) (hsm z), G.pE_chordMap]
    refine Continuous.add ?_ (F.continuous_V hd hs continuous_const hγ h0 h1 fun _ ↦ le_rfl)
    have hV := F.continuous_V hd continuous_const hs hγ (fun _ ↦ le_rfl) h0 h1
    refine continuous_iff_continuousAt.2 fun z ↦ ?_
    have hev : ∀ {u : Z → ℝ}, Continuous u → Continuous fun q ↦ pc (γ q).1 (u q) :=
      fun hu ↦ F.continuous_ppc.comp (hγ.prodMk hu)
    rcases (h0 z).eq_or_lt with hz | hz
    · have hz' : V (ce F.dist (pc (γ z).1)) 0 (s z) = 0 := by
        rw [← hz, V_self (ce_self F.dist_self' _ _)]
      have ht := hV.tendsto z
      simp only [hz'] at ht
      have hc : ce F.dist (pc (γ z).1) 0 (s z) = 0 := by rw [← hz, ce_self F.dist_self']
      change Filter.Tendsto _ _ (𝓝 (ce F.dist (pc (γ z).1) 0 (s z)))
      rw [hc]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ zero_le)
        fun w ↦ le_V (h0 w)
    · have hnum : Continuous fun q ↦ F.dist (pc (γ q).1 0) (pc (γ q).1 (s q)) ^ 2 :=
        (ENNReal.continuous_pow 2).comp
          ((F.continuous_dist' hd).comp ((hev continuous_const).prodMk (hev hs)))
      refine ENNReal.Tendsto.div (hnum.tendsto z) (.inr ?_)
        ((ENNReal.continuous_ofReal.comp (hs.sub continuous_const)).tendsto z)
        (.inl ENNReal.ofReal_ne_top) |>.congr fun _ ↦ rfl
      simpa using hz

/-- The short geodesic from `x` to `y`, as a member of the space of paths. -/
theorem chord_one_congr {α β : F.PathSpace} (hα : F.Small G.ρ α) (hβ : F.Small G.ρ β)
    (h0 : α.1 0 = β.1 0) (h1 : α.1 1 = β.1 1) : G.chord hd 1 α = G.chord hd 1 β := by
  refine F.path_ext fun u hu hu' ↦ ?_
  rw [G.chord_val hd zero_le_one le_rfl hα, G.chord_val hd zero_le_one le_rfl hβ,
    G.pc_chordMap hd _ _ _ hu hu', G.pc_chordMap hd _ _ _ hu hu', chordFun, chordFun,
    ite_eq_left hu', ite_eq_left hu', pc_zero, pc_one, pc_zero, pc_one, h0, h1]

end ShortGeodesics

end FinslerMetric

end RecipLen
