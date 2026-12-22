-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Fixed.Chord
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
Broken geodesics: concatenation of finitely many paths, the deformation of a path to the broken
geodesic with the same vertices, and homotopies of paths of finite energy.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology unitInterval

noncomputable section

namespace RecipLen

namespace FinslerMetric

open Partition

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

/-! ### Concatenation of finitely many paths -/

/-- The concatenation of `q 0, …, q m`, each on an interval of length `1 / (m + 1)`. -/
def glueN : ℕ → (ℕ → F.PathSpace) → F.PathSpace
  | 0, q => q 0
  | m + 1, q => F.cat ((m + 1) / (m + 2)) (glueN m q) (q (m + 1))

theorem ratio_pos (m : ℕ) : (0 : ℝ) < (m + 1) / (m + 2) := by positivity

theorem ratio_lt (m : ℕ) : ((m : ℝ) + 1) / (m + 2) < 1 := by
  rw [div_lt_one (by positivity)]; linarith

theorem glueN_ends {m : ℕ} {q : ℕ → F.PathSpace} (h : ∀ i < m, (q i).1 1 = (q (i + 1)).1 0) :
    (F.glueN m q).1 0 = (q 0).1 0 ∧ (F.glueN m q).1 1 = (q m).1 1 := by
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    have ih := ih fun i hi ↦ h i (hi.trans m.lt_succ_self)
    have hc : (F.glueN m q).1 1 = (q (m + 1)).1 0 := ih.2.trans (h m m.lt_succ_self)
    exact ⟨(F.cat_zero (ratio_pos m) (ratio_lt m) hc).trans ih.1,
      F.cat_one (ratio_pos m) (ratio_lt m) hc⟩

theorem glueN_comp {m : ℕ} {q : ℕ → F.PathSpace}
    (h : ∀ i < m + 1, (q i).1 1 = (q (i + 1)).1 0) : (F.glueN m q).1 1 = (q (m + 1)).1 0 :=
  (F.glueN_ends fun i hi ↦ h i (hi.trans m.lt_succ_self)).2.trans (h m m.lt_succ_self)

theorem plen_glueN {m : ℕ} {q : ℕ → F.PathSpace} (h : ∀ i < m, (q i).1 1 = (q (i + 1)).1 0) :
    F.plen (F.glueN m q) = ∑ i ∈ Finset.range (m + 1), F.plen (q i) := by
  induction m with
  | zero => simp [glueN]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih fun i hi ↦ h i (hi.trans m.lt_succ_self)]
    exact F.plen_cat (ratio_pos m) (ratio_lt m) (F.glueN_comp h)

theorem continuous_glueN {Z : Type} [TopologicalSpace Z] {m : ℕ} {q : Z → ℕ → F.PathSpace}
    (hq : ∀ i ≤ m, Continuous fun z ↦ q z i)
    (h : ∀ z, ∀ i < m, (q z i).1 1 = (q z (i + 1)).1 0) : Continuous fun z ↦ F.glueN m (q z) := by
  induction m with
  | zero => exact hq 0 le_rfl
  | succ m ih =>
    exact F.continuous_cat (ratio_pos m) (ratio_lt m)
      (ih (fun i hi ↦ hq i (hi.trans m.le_succ)) fun z i hi ↦ h z i (hi.trans m.lt_succ_self))
      (hq (m + 1) le_rfl) fun z ↦ F.glueN_comp (h z)

theorem glueN_congr {m : ℕ} {q q' : ℕ → F.PathSpace} (h : ∀ i ≤ m, q i = q' i) :
    F.glueN m q = F.glueN m q' := by
  induction m with
  | zero => exact h 0 le_rfl
  | succ m ih =>
    unfold glueN
    rw [ih fun i hi ↦ h i (hi.trans m.le_succ), h (m + 1) le_rfl]

/-- Consecutive sub-paths concatenate to a sub-path. -/
theorem cat_sub {a b c p : ℝ} (h0 : 0 ≤ a) (hab : a < b) (hbc : b < c) (h1 : c ≤ 1)
    (hp : p = (b - a) / (c - a)) (γ : F.PathSpace) :
    F.cat p (F.sub a b γ) (F.sub b c γ) = F.sub a c γ := by
  have hca : 0 < c - a := by linarith
  have hba : 0 < b - a := by linarith
  have hcb : 0 < c - b := by linarith
  have hp0 : 0 < p := hp ▸ div_pos hba hca
  have hp1 : p < 1 := by rw [hp, div_lt_one hca]; linarith
  have h1p : 1 - p = (c - b) / (c - a) := by rw [hp]; field_simp; ring
  have hc : (F.sub a b γ).1 1 = (F.sub b c γ).1 0 := by
    rw [F.sub_one' h0 hab.le (hbc.le.trans h1), F.sub_zero' (h0.trans hab.le) hbc.le h1]
  refine F.path_ext fun u hu hu' ↦ ?_
  rw [F.pc_sub h0 (hab.le.trans hbc.le) h1 γ hu hu']
  rcases le_total u p with h | h
  · rw [F.pc_cat_left hp0 hp1 hc hu h, F.pc_sub h0 hab.le (hbc.le.trans h1) γ (by positivity)
      (by rw [one_div_mul_eq_div, div_le_one hp0]; exact h)]
    congr 1
    rw [hp]; field_simp
  · have h2 : 0 < 1 - p := by linarith
    have e : -p / (1 - p) + 1 / (1 - p) * u = (u - p) / (1 - p) := by ring
    rw [F.pc_cat_right hp0 hp1 hc h hu', F.pc_sub (h0.trans hab.le) hbc.le h1 γ
      (by rw [e]; exact div_nonneg (by linarith) h2.le) (by rw [e, div_le_one h2]; linarith), e]
    congr 1
    rw [h1p, hp]; field_simp; ring

/-- the `i`-th of `m + 1` equal pieces of a path -/
def seg (m : ℕ) (γ : F.PathSpace) (i : ℕ) : F.PathSpace :=
  F.sub (i / (m + 1)) ((i + 1) / (m + 1)) γ

theorem seg_mem {m i : ℕ} (hi : i ≤ m) : (0 : ℝ) ≤ i / (m + 1) ∧
    (i : ℝ) / (m + 1) ≤ (i + 1) / (m + 1) ∧ ((i : ℝ) + 1) / (m + 1) ≤ 1 := by
  have h : (i : ℝ) ≤ m := by exact_mod_cast hi
  refine ⟨by positivity, by gcongr; linarith, ?_⟩
  rw [div_le_one (by positivity)]; linarith

theorem seg_start {m i : ℕ} (hi : i ≤ m) (γ : F.PathSpace) :
    (F.seg m γ i).1 0 = pc γ.1 (i / (m + 1)) :=
  F.sub_zero' (seg_mem hi).1 (seg_mem hi).2.1 (seg_mem hi).2.2 γ

theorem seg_end {m i : ℕ} (hi : i ≤ m) (γ : F.PathSpace) :
    (F.seg m γ i).1 1 = pc γ.1 ((i + 1) / (m + 1)) :=
  F.sub_one' (seg_mem hi).1 (seg_mem hi).2.1 (seg_mem hi).2.2 γ

theorem seg_comp {m i : ℕ} (hi : i < m) (γ : F.PathSpace) :
    (F.seg m γ i).1 1 = (F.seg m γ (i + 1)).1 0 := by
  rw [F.seg_end hi.le, F.seg_start hi]; push_cast; rfl

/-- A path is the concatenation of its equal pieces. -/
theorem glueN_seg (m : ℕ) (γ : F.PathSpace) : F.glueN m (F.seg m γ) = γ := by
  have key : ∀ j ≤ m, F.glueN j (F.seg m γ) = F.sub 0 ((j + 1) / (m + 1)) γ := by
    intro j
    induction j with
    | zero => intro _; simp [glueN, seg]
    | succ j ih =>
      intro hj
      have hj' : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
      unfold glueN
      rw [ih (by omega), seg]
      push_cast
      refine F.cat_sub le_rfl (by positivity) (by gcongr; linarith) ?_ ?_ γ
      · rw [div_le_one (by positivity)]; linarith
      · rw [_root_.sub_zero, _root_.sub_zero, div_div_div_cancel_right₀ (by positivity)]
        congr 1; ring
  rw [key m le_rfl, div_self (by positivity), F.sub_whole]

/-! ### Short geodesics as paths, and broken geodesics -/

theorem V_linear {c : ℝ → ℝ → ℝ≥0∞} {A : ℝ≥0∞}
    (h : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → c x y = ENNReal.ofReal (y - x) * A) : V c 0 1 = A := by
  refine le_antisymm ?_ ?_
  · refine (V_le (W := fun y ↦ ENNReal.ofReal y * A) fun x y hx hxy hy ↦ ?_).trans (by simp)
    rw [h x y hx hxy hy, ← add_mul, ← ENNReal.ofReal_add hx (sub_nonneg.2 hxy)]
    apply le_of_eq
    congr 2
    ring
  · refine le_trans (le_of_eq ?_) (le_V zero_le_one)
    rw [h 0 1 le_rfl zero_le_one le_rfl]; simp

theorem dist_lt_top_of_lt {x y : M} {r : ℝ} (h : F.dist x y < ENNReal.ofReal r) : F.dist x y ≠ ⊤ :=
  (h.trans ENNReal.ofReal_lt_top).ne

namespace ShortGeodesics

variable {F} (G : F.ShortGeodesics) (hd : F.DistInducesTopology)

/-- the short geodesic as a map -/
def geoMap (x y : M) (h : F.dist x y < ENNReal.ofReal G.ρ) : C(I, M) :=
  ⟨fun t ↦ G.S x y t, G.continuousOn.comp_continuous (f := fun t : I ↦ ((x, y), (t : ℝ)))
    (by fun_prop) fun t ↦ ⟨h, t.2⟩⟩

theorem pc_geoMap {x y : M} (h : F.dist x y < ENNReal.ofReal G.ρ) {u : ℝ} (h0 : 0 ≤ u)
    (h1 : u ≤ 1) : pc (G.geoMap x y h) u = G.S x y u := by
  rw [pc_of_mem _ h0 h1]; rfl

theorem pE_geoMap {x y : M} (h : F.dist x y < ENNReal.ofReal G.ρ) :
    F.pE (G.geoMap x y h) = F.dist x y ^ 2 := by
  refine V_linear fun u v hu huv hv ↦ ?_
  rw [ce, G.pc_geoMap h hu (huv.trans hv), G.pc_geoMap h (hu.trans huv) hv,
    G.speed x y h u ⟨hu, huv.trans hv⟩ v ⟨hu.trans huv, hv⟩ huv]
  rcases huv.eq_or_lt with rfl | hlt
  · simp
  · have hne : ENNReal.ofReal (v - u) ≠ 0 := by simpa using hlt
    rw [mul_pow, sq (ENNReal.ofReal _), mul_assoc, mul_div_assoc, mul_div_assoc,
      ENNReal.mul_div_cancel hne ENNReal.ofReal_ne_top]

theorem length_geoMap {x y : M} (h : F.dist x y < ENNReal.ofReal G.ρ) :
    V (cd F.dist (pc (G.geoMap x y h))) 0 1 = F.dist x y := by
  refine V_linear fun u v hu huv hv ↦ ?_
  rw [cd, G.pc_geoMap h hu (huv.trans hv), G.pc_geoMap h (hu.trans huv) hv,
    G.speed x y h u ⟨hu, huv.trans hv⟩ v ⟨hu.trans huv, hv⟩ huv]

/-- a constant path -/
def cst (F : FinslerMetric n M) (x : M) : F.PathSpace :=
  ⟨ContinuousMap.const I x, by
    have : F.pE (ContinuousMap.const I x) = 0 := V_zero fun u v _ _ _ ↦ by
      simp [ce, pc, F.dist_self']
    rw [this]; exact ENNReal.zero_lt_top⟩

open Classical in
/-- The short geodesic from `x` to `y`. -/
def geo (x y : M) : F.PathSpace :=
  if h : F.dist x y < ENNReal.ofReal G.ρ then ⟨G.geoMap x y h, by
    rw [G.pE_geoMap h]
    exact ENNReal.pow_lt_top (h.trans ENNReal.ofReal_lt_top)⟩ else cst F x

theorem geo_val {x y : M} (h : F.dist x y < ENNReal.ofReal G.ρ) :
    (G.geo x y).1 = G.geoMap x y h := by
  have e : G.geo x y = ⟨G.geoMap x y h, _⟩ := dite_eq_left h
  rw [e]

theorem geo_start {x y : M} (h : F.dist x y < ENNReal.ofReal G.ρ) : (G.geo x y).1 0 = x := by
  rw [G.geo_val h]; exact G.left x y h

theorem geo_end {x y : M} (h : F.dist x y < ENNReal.ofReal G.ρ) : (G.geo x y).1 1 = y := by
  rw [G.geo_val h]; exact G.right x y h

theorem plen_geo {x y : M} (h : F.dist x y < ENNReal.ofReal G.ρ) :
    F.plen (G.geo x y) = (F.dist x y).toReal := by
  unfold plen pl lam
  rw [G.geo_val h, G.length_geoMap h]

include hd in
theorem continuous_geo {Z : Type} [TopologicalSpace Z] {x y : Z → M} (hx : Continuous x)
    (hy : Continuous y) (h : ∀ z, F.dist (x z) (y z) < ENNReal.ofReal G.ρ) :
    Continuous fun z ↦ G.geo (x z) (y z) := by
  refine continuous_toPath ?_ ?_
  · simp only [fun z ↦ G.geo_val (h z)]
    exact G.continuousOn.comp_continuous
      (f := fun q : Z × I ↦ ((x q.1, y q.1), (q.2 : ℝ))) (by fun_prop) fun q ↦ ⟨h q.1, q.2.2⟩
  · simp only [fun z ↦ G.geo_val (h z), G.pE_geoMap]
    exact (ENNReal.continuous_pow 2).comp ((F.continuous_dist' hd).comp (hx.prodMk hy))

theorem chord_one {γ : F.PathSpace} (h : F.Small G.ρ γ) :
    G.chord hd 1 γ = G.geo (γ.1 0) (γ.1 1) := by
  have h' : F.dist (γ.1 0) (γ.1 1) < ENNReal.ofReal G.ρ := by
    have := h 1 zero_le_one le_rfl
    rwa [pc_zero, pc_one] at this
  refine F.path_ext fun u hu hu' ↦ ?_
  rw [G.chord_val hd zero_le_one le_rfl h, G.pc_chordMap hd _ _ _ hu hu', G.geo_val h',
    G.pc_geoMap h' hu hu', chordFun, ite_eq_left hu', div_one, pc_zero, pc_one]

/-- The broken geodesic with the vertices `x 0, …, x (m + 1)`. -/
def poly (m : ℕ) (x : ℕ → M) : F.PathSpace := F.glueN m fun i ↦ G.geo (x i) (x (i + 1))

variable (F) in
/-- consecutive vertices are close -/
def Close (ρ : ℝ) (m : ℕ) (x : ℕ → M) : Prop :=
  ∀ i ≤ m, F.dist (x i) (x (i + 1)) < ENNReal.ofReal ρ

theorem poly_comp {m : ℕ} {x : ℕ → M} (h : Close F G.ρ m x) (i : ℕ) (hi : i < m) :
    (G.geo (x i) (x (i + 1))).1 1 = (G.geo (x (i + 1)) (x (i + 1 + 1))).1 0 := by
  rw [G.geo_end (h i hi.le), G.geo_start (h (i + 1) hi)]

theorem poly_start {m : ℕ} {x : ℕ → M} (h : Close F G.ρ m x) : (G.poly m x).1 0 = x 0 :=
  (F.glueN_ends (G.poly_comp h)).1.trans (G.geo_start (h 0 m.zero_le))

theorem poly_end {m : ℕ} {x : ℕ → M} (h : Close F G.ρ m x) : (G.poly m x).1 1 = x (m + 1) :=
  (F.glueN_ends (G.poly_comp h)).2.trans (G.geo_end (h m le_rfl))

theorem plen_poly {m : ℕ} {x : ℕ → M} (h : Close F G.ρ m x) :
    F.plen (G.poly m x) ≤ (m + 1) * G.ρ := by
  rw [poly, F.plen_glueN (G.poly_comp h)]
  refine (Finset.sum_le_card_nsmul _ _ G.ρ fun i hi ↦ ?_).trans (by simp)
  have hi' := h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  rw [G.plen_geo hi']
  exact ENNReal.toReal_le_of_le_ofReal G.ρ_pos.le hi'.le

include hd in
theorem continuous_poly {Z : Type} [TopologicalSpace Z] {m : ℕ} {x : Z → ℕ → M}
    (hx : ∀ i ≤ m + 1, Continuous fun z ↦ x z i) (h : ∀ z, Close F G.ρ m (x z)) :
    Continuous fun z ↦ G.poly m (x z) :=
  F.continuous_glueN (fun i hi ↦ G.continuous_geo hd (hx i (hi.trans m.le_succ))
    (hx (i + 1) (Nat.succ_le_succ hi)) fun z ↦ h z i hi) fun z ↦ G.poly_comp (h z)

/-! ### The deformation of a path to a broken geodesic -/

variable (F) in
/-- all `m + 1` pieces of the path are small -/
def Fine (ρ : ℝ) (m : ℕ) (γ : F.PathSpace) : Prop := ∀ i ≤ m, F.Small ρ (F.seg m γ i)

/-- the deformation which replaces the beginning of each piece by a short geodesic -/
def deform (m : ℕ) (s : ℝ) (γ : F.PathSpace) : F.PathSpace :=
  F.glueN m fun i ↦ G.chord hd s (F.seg m γ i)

section Deform

variable {m : ℕ} {γ : F.PathSpace} (h : Fine F G.ρ m γ)

theorem deform_comp {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (h : Fine F G.ρ m γ) (i : ℕ) (hi : i < m) :
    (G.chord hd s (F.seg m γ i)).1 1 = (G.chord hd s (F.seg m γ (i + 1))).1 0 := by
  rw [G.chord_end hd h0 h1 (h i hi.le), G.chord_start hd h0 h1 (h (i + 1) hi), F.seg_comp hi]

include h in
theorem deform_zero : G.deform hd m 0 γ = γ := by
  rw [deform, F.glueN_congr fun i hi ↦ G.chord_zero hd (h i hi)]
  exact F.glueN_seg m γ

include h in
theorem deform_start {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : (G.deform hd m s γ).1 0 = γ.1 0 := by
  rw [deform, (F.glueN_ends (G.deform_comp hd h0 h1 h)).1, G.chord_start hd h0 h1 (h 0 m.zero_le),
    F.seg_start m.zero_le]
  simp [pc_zero]

include h in
theorem deform_end {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : (G.deform hd m s γ).1 1 = γ.1 1 := by
  rw [deform, (F.glueN_ends (G.deform_comp hd h0 h1 h)).2, G.chord_end hd h0 h1 (h m le_rfl),
    F.seg_end le_rfl, div_self (by positivity), pc_one]

include h in
theorem plen_deform {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    F.plen (G.deform hd m s γ) ≤ F.plen γ := by
  conv_rhs => rw [← F.glueN_seg m γ]
  rw [deform, F.plen_glueN (G.deform_comp hd h0 h1 h), F.plen_glueN fun i hi ↦ F.seg_comp hi γ]
  exact Finset.sum_le_sum fun i hi ↦
    G.plen_chord hd h0 h1 (h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))

theorem close_of_fine {ρ : ℝ} {m : ℕ} {γ : F.PathSpace} (hf : Fine F ρ m γ) :
    Close F ρ m fun i ↦ pc γ.1 (i / (m + 1)) := by
  intro i hi
  have := hf i hi 1 zero_le_one le_rfl
  rw [pc_zero, pc_one, F.seg_start hi, F.seg_end hi] at this
  simpa using this

include h in
theorem deform_one : G.deform hd m 1 γ = G.poly m fun i ↦ pc γ.1 (i / (m + 1)) := by
  refine F.glueN_congr fun i hi ↦ ?_
  rw [G.chord_one hd (h i hi), F.seg_start hi, F.seg_end hi]
  push_cast
  rfl

end Deform

theorem continuous_deform {Z : Type} [TopologicalSpace Z] {m : ℕ} {s : Z → ℝ} {γ : Z → F.PathSpace}
    (hs : Continuous s) (hγ : Continuous γ) (h0 : ∀ z, 0 ≤ s z) (h1 : ∀ z, s z ≤ 1)
    (h : ∀ z, Fine F G.ρ m (γ z)) : Continuous fun z ↦ G.deform hd m (s z) (γ z) :=
  F.continuous_glueN (fun i hi ↦ G.continuous_chord hd hs
    (F.continuous_sub hd continuous_const continuous_const hγ (fun _ ↦ (seg_mem hi).1)
      (fun _ ↦ (seg_mem hi).2.1) fun _ ↦ (seg_mem hi).2.2) h0 h1 fun z ↦ h z i hi)
    fun z ↦ G.deform_comp hd (h0 z) (h1 z) (h z)

/-- A bound for the energy gives a partition into small pieces. -/
theorem fine_of_energy {ρ : ℝ} (hρ : 0 < ρ) {e : ℝ} (he : 0 ≤ e) {m : ℕ} (hm : e / (m + 1) < ρ ^ 2)
    {γ : F.PathSpace} (h : F.pE γ.1 ≤ ENNReal.ofReal e) : Fine F ρ m γ := by
  intro i hi t ht0 ht1
  obtain ⟨h0, h1, h2⟩ := seg_mem hi
  unfold seg
  rw [F.pc_sub h0 h1 h2 γ le_rfl zero_le_one, F.pc_sub h0 h1 h2 γ ht0 ht1, mul_zero, add_zero]
  set a : ℝ := i / (m + 1) with ha
  have hstep : ((i : ℝ) + 1) / (m + 1) - a = 1 / (m + 1) := by rw [ha]; ring
  set b : ℝ := a + ((i + 1) / (m + 1) - a) * t with hb
  have hw : 0 ≤ ((i : ℝ) + 1) / (m + 1) - a := by linarith
  have hab : a ≤ b := by rw [hb]; nlinarith
  have hba : b - a ≤ 1 / (m + 1) := by rw [hb, ← hstep]; nlinarith
  have hb1 : b ≤ 1 := by linarith
  have hE := F.p_finite_energy γ
  refine (dist_le_lam F.dist_triangle' hE h0 hab hb1).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hρ).2 ?_)
  have h3 := sq_lam_le F.dist_triangle' hE h0 hab hb1
  have h4 := energy_eq F.dist_triangle' hE (h0.trans hab) hb1 le_rfl
  have h5 : 0 ≤ (V (ce F.dist (pc γ.1)) b 1).toReal := ENNReal.toReal_nonneg
  have h6 : 0 ≤ en F.dist (pc γ.1) a := ENNReal.toReal_nonneg
  have h7 : en F.dist (pc γ.1) 1 ≤ e := ENNReal.toReal_le_of_le_ofReal he h
  have h8 : (en F.dist (pc γ.1) b - en F.dist (pc γ.1) a) * (b - a) ≤ e * (1 / (m + 1)) :=
    mul_le_mul (by linarith) hba (sub_nonneg.2 hab) he
  have h9 : (lam F.dist (pc γ.1) b - lam F.dist (pc γ.1) a) ^ 2 < ρ ^ 2 := by
    refine lt_of_le_of_lt (h3.trans h8) ?_
    rwa [mul_one_div]
  exact lt_of_pow_lt_pow_left₀ 2 hρ.le h9

theorem Fine.mono {ρ ρ' : ℝ} (hρ : ρ ≤ ρ') {m : ℕ} {γ : F.PathSpace} (h : Fine F ρ m γ) :
    Fine F ρ' m γ :=
  fun i hi t h0 h1 ↦ (h i hi t h0 h1).trans_le (ENNReal.ofReal_le_ofReal hρ)

theorem exists_mesh_energy {ρ e : ℝ} (hρ : 0 < ρ) (he : 0 ≤ e) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, e / ((m : ℝ) + 1) < ρ ^ 2 := by
  obtain ⟨m₀, hm⟩ := exists_nat_gt (e / ρ ^ 2)
  refine ⟨m₀, fun m hm' ↦ ?_⟩
  have hρ2 : 0 < ρ ^ 2 := pow_pos hρ 2
  have h1 : (m₀ : ℝ) ≤ m := by exact_mod_cast hm'
  rw [div_lt_iff₀ hρ2] at hm
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

theorem exists_fine (γ : F.PathSpace) : ∃ m₀ : ℕ, ∀ m ≥ m₀, Fine F G.ρ m γ := by
  have hE := F.p_finite_energy γ
  obtain ⟨m₀, hm⟩ := exists_mesh_energy G.ρ_pos (e := (F.pE γ.1).toReal) ENNReal.toReal_nonneg
  exact ⟨m₀, fun m hm' ↦ fine_of_energy G.ρ_pos ENNReal.toReal_nonneg (hm m hm')
    (ENNReal.ofReal_toReal hE).ge⟩

/-! ### Homotopies of paths of finite energy -/

/-- the paths from `x` to `y` -/
def between (F : FinslerMetric n M) (x y : M) : Set F.PathSpace := {γ | γ.1 0 = x ∧ γ.1 1 = y}

include hd in
theorem joined_deform {m : ℕ} {γ : F.PathSpace} (h : Fine F G.ρ m γ) :
    JoinedIn (between F (γ.1 0) (γ.1 1)) γ (G.poly m fun i ↦ pc γ.1 (i / (m + 1))) := by
  refine ⟨⟨⟨fun s : I ↦ G.deform hd m s γ, G.continuous_deform hd continuous_subtype_val
    continuous_const (fun s ↦ s.2.1) (fun s ↦ s.2.2) fun _ ↦ h⟩, ?_, ?_⟩, fun s ↦ ?_⟩
  · exact G.deform_zero hd h
  · exact G.deform_one hd h
  · exact ⟨G.deform_start hd h s.2.1 s.2.2, G.deform_end hd h s.2.1 s.2.2⟩

include hd in
/-- A continuous square is uniformly fine. -/
theorem exists_mesh (H : C(I × I, M)) {ρ : ℝ} (hρ : 0 < ρ) : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ s a b : I,
    |(a : ℝ) - b| ≤ 1 / (m + 1) → F.dist (H (s, a)) (H (s, b)) < ENNReal.ofReal ρ := by
  let C : Set (I × I × I) := {q | ENNReal.ofReal ρ ≤ F.dist (H (q.1, q.2.1)) (H (q.1, q.2.2))}
  have hdc : Continuous fun q : I × I × I ↦ F.dist (H (q.1, q.2.1)) (H (q.1, q.2.2)) :=
    (F.continuous_dist' hd).comp (f := fun q : I × I × I ↦ (H (q.1, q.2.1), H (q.1, q.2.2)))
      (by fun_prop)
  have hC : IsCompact C := (isClosed_le continuous_const hdc).isCompact
  have hg : Continuous fun q : I × I × I ↦ |(q.2.1 : ℝ) - q.2.2| := by fun_prop
  rcases C.eq_empty_or_nonempty with h0 | h0
  · refine ⟨0, fun m _ s a b _ ↦ not_le.1 fun h ↦ ?_⟩
    have : (s, a, b) ∈ C := h
    rw [h0] at this
    exact this
  · obtain ⟨q, hq, hmin⟩ := hC.exists_isMinOn h0 hg.continuousOn
    have hpos : 0 < |(q.2.1 : ℝ) - q.2.2| := by
      refine abs_pos.2 fun h ↦ ?_
      have h1 : q.2.1 = q.2.2 := Subtype.ext (sub_eq_zero.1 h)
      have h2 : ENNReal.ofReal ρ ≤ F.dist (H (q.1, q.2.1)) (H (q.1, q.2.2)) := hq
      rw [h1, F.dist_self'] at h2
      exact absurd h2 (not_le.2 (by simpa using hρ))
    obtain ⟨m₀, hm⟩ := exists_nat_one_div_lt hpos
    refine ⟨m₀, fun m hm' s a b hab ↦ not_le.1 fun h ↦ ?_⟩
    have h1 : |(q.2.1 : ℝ) - q.2.2| ≤ |(a : ℝ) - b| := hmin (show (s, a, b) ∈ C from h)
    have h2 : (1 : ℝ) / (m + 1) ≤ 1 / (m₀ + 1) := by
      have : (m₀ : ℝ) ≤ m := by exact_mod_cast hm'
      gcongr
    linarith

include G hd in
/-- In a simply connected manifold any two paths of finite energy with the same ends are joined by
a continuous family of such paths. -/
theorem joined [SimplyConnectedSpace M] {x y : M} {α β : F.PathSpace} (hα : α ∈ between F x y)
    (hβ : β ∈ between F x y) : JoinedIn (between F x y) α β := by
  let pα : Path x y := ⟨α.1, hα.1, hα.2⟩
  let pβ : Path x y := ⟨β.1, hβ.1, hβ.2⟩
  obtain ⟨H⟩ : Path.Homotopic pα pβ := SimplyConnectedSpace.paths_homotopic pα pβ
  obtain ⟨m1, h1⟩ := G.exists_fine α
  obtain ⟨m2, h2⟩ := G.exists_fine β
  obtain ⟨m3, h3⟩ := exists_mesh hd H.toContinuousMap G.ρ_pos
  set m := max m1 (max m2 m3) with hm
  have f1 := h1 m (le_max_left _ _)
  have f2 := h2 m ((le_max_left _ _).trans (le_max_right _ _))
  have f3 := h3 m ((le_max_right _ _).trans (le_max_right _ _))
  let vt : ℕ → I := fun i ↦ Set.projIcc 0 1 zero_le_one (i / (m + 1))
  have hvt : ∀ i ≤ m + 1, (vt i : ℝ) = i / (m + 1) := fun i hi ↦ by
    have hi' : (i : ℝ) ≤ m + 1 := by exact_mod_cast hi
    have : (i : ℝ) / (m + 1) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, by rw [div_le_one (by positivity)]; exact hi'⟩
    change ((Set.projIcc (0 : ℝ) 1 zero_le_one _ : I) : ℝ) = _
    rw [Set.projIcc_of_mem zero_le_one this]
  have hcl : ∀ s : I, Close F G.ρ m fun i ↦ H (s, vt i) := fun s i hi ↦ by
    refine f3 s _ _ ?_
    rw [hvt i (hi.trans m.le_succ), hvt (i + 1) (Nat.succ_le_succ hi)]
    push_cast
    rw [show (i : ℝ) / (m + 1) - (i + 1) / (m + 1) = -(1 / (m + 1)) by ring, abs_neg,
      abs_of_pos (by positivity)]
  have e0 : (fun i ↦ H (0, vt i)) = fun i : ℕ ↦ pc α.1 (i / (m + 1)) := by
    funext i; exact H.apply_zero (vt i)
  have e1 : (fun i ↦ H (1, vt i)) = fun i : ℕ ↦ pc β.1 (i / (m + 1)) := by
    funext i; exact H.apply_one (vt i)
  have v0 : vt 0 = 0 := by apply Subtype.ext; rw [hvt 0 (Nat.zero_le _)]; simp
  have v1 : vt (m + 1) = 1 := by
    apply Subtype.ext; rw [hvt (m + 1) le_rfl]; push_cast; rw [div_self (by positivity)]
  have j2 : JoinedIn (between F x y) (G.poly m fun i ↦ H (0, vt i))
      (G.poly m fun i ↦ H (1, vt i)) := by
    refine ⟨⟨⟨fun s : I ↦ G.poly m fun i ↦ H (s, vt i), G.continuous_poly hd
      (fun i _ ↦ H.continuous.comp (by fun_prop)) hcl⟩, rfl, rfl⟩, fun s ↦ ?_⟩
    refine ⟨(G.poly_start (hcl s)).trans ?_, (G.poly_end (hcl s)).trans ?_⟩
    · rw [v0]; exact H.source s
    · rw [v1]; exact H.target s
  have j1 := G.joined_deform hd f1
  have j3 := G.joined_deform hd f2
  rw [hα.1, hα.2, ← e0] at j1
  rw [hβ.1, hβ.2, ← e1] at j3
  exact (j1.trans j2).trans j3.symm

include G hd in
/-- Any two points are the ends of a path of finite energy. -/
theorem nonempty_between [PathConnectedSpace M] (x y : M) : (between F x y).Nonempty := by
  let p : Path x y := PathConnectedSpace.somePath x y
  obtain ⟨m, h⟩ := exists_mesh hd (p.toContinuousMap.comp ⟨Prod.snd, continuous_snd⟩ : C(I × I, M))
    G.ρ_pos
  let vt : ℕ → I := fun i ↦ Set.projIcc 0 1 zero_le_one (i / (m + 1))
  have hvt : ∀ i ≤ m + 1, (vt i : ℝ) = i / (m + 1) := fun i hi ↦ by
    have hi' : (i : ℝ) ≤ m + 1 := by exact_mod_cast hi
    have : (i : ℝ) / (m + 1) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, by rw [div_le_one (by positivity)]; exact hi'⟩
    change ((Set.projIcc (0 : ℝ) 1 zero_le_one _ : I) : ℝ) = _
    rw [Set.projIcc_of_mem zero_le_one this]
  have hcl : Close F G.ρ m fun i ↦ p (vt i) := fun i hi ↦ by
    refine h m le_rfl 0 (vt i) (vt (i + 1)) ?_
    change |(vt i : ℝ) - (vt (i + 1) : ℝ)| ≤ 1 / (m + 1)
    rw [hvt i (hi.trans m.le_succ), hvt (i + 1) (Nat.succ_le_succ hi)]
    push_cast
    rw [show (i : ℝ) / (m + 1) - (i + 1) / (m + 1) = -(1 / (m + 1)) by ring, abs_neg,
      abs_of_pos (by positivity)]
  have v0 : vt 0 = 0 := by apply Subtype.ext; rw [hvt 0 (Nat.zero_le _)]; simp
  have v1 : vt (m + 1) = 1 := by
    apply Subtype.ext; rw [hvt (m + 1) le_rfl]; push_cast; rw [div_self (by positivity)]
  refine ⟨G.poly m fun i ↦ p (vt i), (G.poly_start hcl).trans ?_, (G.poly_end hcl).trans ?_⟩
  · rw [v0]; exact p.source
  · rw [v1]; exact p.target

end ShortGeodesics

end FinslerMetric

end RecipLen
