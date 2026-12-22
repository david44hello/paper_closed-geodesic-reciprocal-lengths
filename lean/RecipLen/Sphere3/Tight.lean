-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Sphere3.Far
public import RecipLen.Sphere3.Strip

/-!
Lemma 5.2 on the free loop space: at a clean cut there is no transient class away from finitely many
bands of bounded width, and the transient dimension is tight.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal
open GeodesicReciprocal

noncomputable section

namespace RecipLen

theorem exists_separation (sl : Finset ℝ) :
    ∃ δ > 0, ∀ σ ∈ sl, ∀ σ' ∈ sl, σ < σ' → δ ≤ σ' - σ := by
  classical
  let P := (sl ×ˢ sl).filter fun p ↦ p.1 < p.2
  rcases P.eq_empty_or_nonempty with hP | hP
  · refine ⟨1, one_pos, fun σ h1 σ' h2 h3 ↦ ?_⟩
    have : (σ, σ') ∈ P := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1, h2⟩, h3⟩
    rw [hP] at this
    exact absurd this (Finset.notMem_empty _)
  · obtain ⟨p, hp, hmin⟩ := P.exists_min_image (fun p ↦ p.2 - p.1) hP
    refine ⟨p.2 - p.1, sub_pos.2 (Finset.mem_filter.1 hp).2, fun σ h1 σ' h2 h3 ↦ ?_⟩
    exact hmin (σ, σ') (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h1, h2⟩, h3⟩)

namespace FinslerMetric

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {F : FinslerMetric 3 M}

/-- The slopes of the lines about which transient classes may exist: `0`, the resonance slope, the
index slopes of the primes in `H`, and a slope above all others. -/
def slopes (r : F.Representatives) (Δ : F.primeImages → ℝ) (B α : ℝ) (H : Finset F.primeImages) :
    Finset ℝ :=
  open Classical in
  {0, α, max B α + 1} ∪ H.image fun S ↦ Δ S / (r.geodesic S).length

/-- A cut is clean when its strip of width `w` meets only labels of `H`. -/
def CleanCut (r : F.Representatives) (H : Finset F.primeImages) (w a : ℝ) : Prop :=
  ∀ S (m : ℕ), S ∉ H → 1 ≤ m → w < |a - m * (r.geodesic S).length|

/-- The conclusion of `CutData.comparison` for one set of primes. -/
structure Comparison (F : FinslerMetric 3 M) (r : F.Representatives) (Δ : F.primeImages → ℝ)
    (α w : ℝ) (H : Finset F.primeImages) (b K : ℕ) : Prop where
  rank : ∀ a, IsRegular (F.spectrum r) a → CleanCut r H w a → ∀ j,
    Module.Finite (ZMod 2) (F.reflectionGroups.E.H (F.base_le a) j) ∧
      Module.finrank (ZMod 2) (F.reflectionGroups.E.H (F.base_le a) j) ≤ K
  below : ∀ a, IsRegular (F.spectrum r) a → CleanCut r H w a → ∀ j : ℕ,
    (∀ S ∈ H, (b : ℝ) < |(j : ℝ) - Δ S / (r.geodesic S).length * a|) →
    (b : ℝ) < |(j : ℝ) - α * a| → (j : ℝ) < α * a → ∀ i, j ≤ i + 5 → i ≤ j + 5 →
      Subsingleton (F.reflectionGroups.E.H (F.lev_le_whole a) i)
  above : ∀ a, IsRegular (F.spectrum r) a → CleanCut r H w a → ∀ j : ℕ,
    (∀ S ∈ H, (b : ℝ) < |(j : ℝ) - Δ S / (r.geodesic S).length * a|) →
    (b : ℝ) < |(j : ℝ) - α * a| → α * a < (j : ℝ) → ∀ i, j ≤ i + 5 → i ≤ j + 5 →
      Subsingleton (F.reflectionGroups.E.H (F.base_le a) i)

/-- The degree `j` is farther than `b` from all lines at the cut `a`. -/
def ClearDegree (r : F.Representatives) (Δ : F.primeImages → ℝ) (B α : ℝ)
    (H : Finset F.primeImages) (b : ℕ) (a : ℝ) (j : ℕ) : Prop :=
  ∀ σ ∈ slopes r Δ B α H, (b : ℝ) < |(j : ℝ) - σ * a|

section Clear

variable {r : F.Representatives} {Δ : F.primeImages → ℝ} {B α : ℝ} {H : Finset F.primeImages}
  {b : ℕ} {a : ℝ} {j : ℕ}

theorem zero_mem_slopes : (0 : ℝ) ∈ slopes r Δ B α H := by simp [slopes]
theorem alpha_mem_slopes : α ∈ slopes r Δ B α H := by simp [slopes]
theorem top_mem_slopes : max B α + 1 ∈ slopes r Δ B α H := by simp [slopes]
theorem prime_mem_slopes {S : F.primeImages} (hS : S ∈ H) :
    Δ S / (r.geodesic S).length ∈ slopes r Δ B α H := by
  classical
  unfold slopes
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hS)

theorem ClearDegree.lt (h : ClearDegree r Δ B α H b a j) : b < j := by
  have := h 0 zero_mem_slopes
  rw [zero_mul, sub_zero, abs_of_nonneg (Nat.cast_nonneg j)] at this
  exact_mod_cast this

end Clear

namespace CutData

variable {r : F.Representatives} {C : ReflectionCalculus F.reflectionGroups} (hs : CutData r C)
  {I : F.primeImages → ℕ → ℕ} {Δ : F.primeImages → ℝ} {B : ℝ} {R : F.primeImages → ℕ}
  {α w : ℝ} {H : Finset F.primeImages} {b K : ℕ}

section OneCut

variable (hc : Comparison F r Δ α w H b K)
  (hw3 : ∀ (j : ℕ) (x : F.reflectionGroups.R.H (F.lev_le_whole 0) j),
    C.w _ (j + 2) (C.w _ (j + 1) (C.w _ j x)) = 0)
  {a : ℝ} (ha : IsRegular (F.spectrum r) a) (hcl : CleanCut r H w a) {j : ℕ}
  (hj : ClearDegree r Δ B α H b a j) (hb : 6 ≤ b)
include hc hw3 ha hcl hj hb

theorem clear_slides : C.Slides (F.base_le a) (F.lev_le_whole a) j := by
  have h1 := hj.lt
  have h2 := hj α alpha_mem_slopes
  rcases lt_trichotomy (j : ℝ) (α * a) with h3 | h3 | h3
  · exact C.slides_below _ _ hw3 (by omega) fun i h4 h5 ↦
      hc.below a ha hcl j (fun S hS ↦ hj _ (prime_mem_slopes hS)) h2 h3 i (by omega) (by omega)
  · rw [h3, sub_self, abs_zero] at h2
    exact absurd h2 (not_lt.2 (Nat.cast_nonneg b))
  · exact C.slides_above _ _ hw3 fun i h4 h5 ↦
      hc.above a ha hcl j (fun S hS ↦ hj _ (prime_mem_slopes hS)) h2 h3 i (by omega) (by omega)

/-- Below the resonance line the classes of the whole space are visible at the cut. -/
theorem clear_injective (h3 : (j : ℝ) < α * a) : Function.Injective
    (F.reflectionGroups.R.res (F.base_le a) (F.lev_le_whole 0) le_rfl (F.lev_le_whole a) j) := by
  have h1 := hj.lt
  exact C.res_injective_below (F.base_le a) (F.lev_le_whole a) hw3 (by omega) fun i h4 h5 ↦
    hc.below a ha hcl j (fun S hS ↦ hj _ (prime_mem_slopes hS)) (hj α alpha_mem_slopes) h3 i
      (by omega) (by omega)

omit hb in
/-- Above the resonance line they are not. -/
theorem clear_ext_eq_bot (h3 : α * a < (j : ℝ)) :
    F.reflectionGroups.R.ext (F.base_le a) (F.lev_le_whole a) j = ⊥ :=
  C.ext_eq_bot_above _ _ hw3 fun i h4 h5 ↦
    hc.above a ha hcl j (fun S hS ↦ hj _ (prime_mem_slopes hS)) (hj α alpha_mem_slopes) h3 i
      (by omega) (by omega)

end OneCut

include hs in
/-- **No transient class in a gap**. At a large clean cut `a` with `2a` regular
every class in a degree away from the bands extends to the whole loop space. -/
theorem no_transient (hI : IndexData r I Δ B R) (hc : Comparison F r Δ α w H b K) (hb : 9 ≤ b)
    (hw3 : ∀ (j : ℕ) (x : F.reflectionGroups.R.H (F.lev_le_whole 0) j),
      C.w _ (j + 2) (C.w _ (j + 1) (C.w _ j x)) = 0) :
    ∃ X₀ : ℝ, ∀ X, X₀ ≤ X → ∀ a ∈ Set.Icc X (2 * X), IsRegular (F.spectrum r) a →
      IsRegular (F.spectrum r) (2 * a) → CleanCut r H w a → ∀ j, ClearDegree r Δ B α H b a j →
        F.reflectionGroups.R.ext (F.base_le a) (F.lev_le_whole a) j = ⊤ := by
  classical
  obtain ⟨δ, hδ, hsep⟩ := exists_separation (slopes r Δ B α H)
  obtain ⟨Cη, hCη, hsparse⟩ := lemma_5_1_s3_sparse_proof (sparseData hs hI) hs.hconv (δ / 400)
    (by positivity)
  obtain ⟨X₁, hX₁⟩ := lemma_5_2_gap_no_transient_proof δ (δ / 400) Cη hδ (by positivity)
    (by linarith) hCη
  refine ⟨max (max X₁ 1) ((1000 + 100 * b) / δ), fun X hX a haX ha h2a hcl j hj ↦ ?_⟩
  have hXX₁ : X₁ ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hX1 : 1 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hXδ : 1000 + 100 * (b : ℝ) ≤ δ * X := by
    have := (div_le_iff₀ hδ).1 ((le_max_right _ _).trans hX)
    linarith
  have ha0 := ha.1
  have hbR : (9 : ℝ) ≤ b := by exact_mod_cast hb
  by_contra hne
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ ∉ F.reflectionGroups.R.ext (F.base_le a) (F.lev_le_whole a) j := by
    by_contra h
    push Not at h
    exact hne (eq_top_iff.2 fun y _ ↦ h y)
  have hjb := hj.lt
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (Nat.zero_le b).trans_lt hjb
  -- the two neighboring lines
  let lo := (slopes r Δ B α H).filter fun σ ↦ σ * a < j
  let hi := (slopes r Δ B α H).filter fun σ ↦ (j : ℝ) < σ * a
  have hlo : lo.Nonempty := ⟨0, Finset.mem_filter.2 ⟨zero_mem_slopes, by rwa [zero_mul]⟩⟩
  have hhi : hi.Nonempty := by
    refine ⟨max B α + 1, Finset.mem_filter.2 ⟨top_mem_slopes, ?_⟩⟩
    by_contra hle
    rw [not_lt] at hle
    have h1 := hj _ top_mem_slopes
    rw [abs_of_nonneg (by linarith)] at h1
    have h2 : B * a ≤ max B α * a := mul_le_mul_of_nonneg_right (le_max_left _ _) ha0.le
    have h3 := (hs.base_R hI ha j).2 (by nlinarith)
    refine hy₀ ?_
    rw [Subsingleton.elim y₀ 0]
    exact zero_mem _
  set σ := lo.max' hlo with hσ
  set σ' := hi.min' hhi with hσ'
  obtain ⟨hσS, hσj⟩ := Finset.mem_filter.1 (lo.max'_mem hlo)
  obtain ⟨hσS', hσj'⟩ := Finset.mem_filter.1 (hi.min'_mem hhi)
  rw [← hσ] at hσS hσj
  rw [← hσ'] at hσS' hσj'
  have hσ0 : 0 ≤ σ := lo.le_max' _ (Finset.mem_filter.2 ⟨zero_mem_slopes, by rwa [zero_mul]⟩)
  have hσσ : σ < σ' := lt_of_mul_lt_mul_right (hσj.trans hσj') ha0.le
  have hcase : ∀ τ ∈ slopes r Δ B α H, τ ≤ σ ∨ σ' ≤ τ := by
    intro τ hτ
    rcases lt_trichotomy (τ * a) j with h | h | h
    · exact .inl (lo.le_max' _ (Finset.mem_filter.2 ⟨hτ, h⟩))
    · have := hj τ hτ
      rw [h, sub_self, abs_zero] at this
      exact absurd this (not_lt.2 (Nat.cast_nonneg b))
    · exact .inr (hi.min'_le _ (Finset.mem_filter.2 ⟨hτ, h⟩))
  set d := σ * a with hd
  set gw := (σ' - σ) * a with hω
  have hd0 : 0 ≤ d := mul_nonneg hσ0 ha0.le
  have hdω : d + gw = σ' * a := by rw [hd, hω]; ring
  have hωX : δ * X ≤ gw := by
    have h1 := hsep σ hσS σ' hσS' hσσ
    calc δ * X ≤ δ * a := mul_le_mul_of_nonneg_left haX.1 hδ.le
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 ha0.le
  have hωb : 1000 + 100 * (b : ℝ) ≤ gw := hXδ.trans hωX
  -- the degrees of the gap
  set g₀ := ⌊d + b⌋₊ + 1 with hg₀
  set g₁ := ⌈d + gw - b⌉₊ - 1 with hg₁
  have hg0 : ∀ l : ℕ, g₀ ≤ l ↔ d + b < l := fun l ↦ by
    rw [hg₀, Nat.succ_le_iff, Nat.floor_lt (by positivity)]
  have hg1 : ∀ l : ℕ, 1 ≤ l → (l ≤ g₁ ↔ (l : ℝ) < d + gw - b) := fun l hl ↦ by
    rw [← Nat.lt_ceil]
    omega
  have hclear : ∀ l : ℕ, g₀ ≤ l → l ≤ g₁ → ClearDegree r Δ B α H b a l := by
    intro l h1 h2 τ hτ
    have h3 := (hg0 l).1 h1
    have h4 := (hg1 l (by omega)).1 h2
    rcases hcase τ hτ with h | h
    · have h5 : τ * a ≤ d := mul_le_mul_of_nonneg_right h ha0.le
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have h5 : d + gw ≤ τ * a := by rw [hdω]; exact mul_le_mul_of_nonneg_right h ha0.le
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
  have hj1 : g₀ ≤ j := by
    have := hj σ hσS
    rw [abs_of_nonneg (by linarith)] at this
    exact (hg0 j).2 (by linarith)
  have hj2 : j ≤ g₁ := by
    have := hj σ' hσS'
    rw [abs_sub_comm, abs_of_nonneg (by linarith)] at this
    exact (hg1 j (by omega)).2 (by linarith)
  obtain ⟨y, hy, hyne⟩ := C.exists_chain (F.base_le a) (F.lev_le_whole a) hj1 hj2
    (fun l h1 h2 ↦ clear_slides hc hw3 ha hcl (hclear l h1 h2.le) (by omega)) hy₀
  -- pass to the half cut of `2 a`
  have e0 : F.reflectionGroups.D (F.lev 0) = F.lev 0 := F.halve_lev_zero
  have e1 : F.reflectionGroups.D (F.lev (2 * a)) = F.lev a := by
    refine (F.halve_lev (2 * a)).trans ?_
    rw [mul_div_cancel_left₀ _ two_ne_zero]
  let y' : ∀ l, F.reflectionGroups.R.H (F.reflectionGroups.mono (F.base_le (2 * a))) l := fun l ↦
    F.reflectionGroups.R.res (F.reflectionGroups.mono (F.base_le (2 * a))) (F.base_le a) e0.le e1.le
      l (y l)
  have hy' : ∀ l, g₀ ≤ l → C.w _ l (y' l) = y' (l + 1) := fun l hl ↦ by
    change C.w _ l (F.reflectionGroups.R.res _ _ e0.le e1.le l (y l)) = _
    rw [C.w_res, hy l hl]
  have hyne' : ∀ l, g₀ ≤ l → l ≤ g₁ → y' l ≠ 0 := fun l h1 h2 h ↦ by
    have h3 := (injective_iff_map_eq_zero _).1 (F.reflectionGroups.R.res_bijective_congr
      (F.reflectionGroups.mono (F.base_le (2 * a))) (F.base_le a) e0 e1 e0.le e1.le l).1 _ h
    refine hyne l h1 h2 ?_
    rw [h3]
    exact zero_mem _
  have i1 := hs.base_half hI h2a
  have i2 := hs.base_K hI h2a
  obtain ⟨Z, hZ, hZsum⟩ := hsparse X hX1
  refine hX₁
    { d := d
      hd := hd0
      «ω» := gw
      hω := by linarith
      X := X
      hX := hX1
      δ := δ
      hδ := hδ
      hω_ge := hωX
      η := δ / 400
      hη_pos := by positivity
      hη_small := by linarith
      C_η := Cη
      hC_η := hCη
      Z := Z
      hZ_card := hZ
      Φ := fun k ↦ potAt C k (2 * a)
      hΦ_sum := hZsum a h2a (by linarith [haX.2]) _
      m_Y := ⌊0.047 * gw⌋₊
      hm_Y := by
        have := Nat.lt_floor_add_one (0.047 * gw)
        linarith
      gap_kernel_lower := ?_ } rfl rfl rfl hXX₁
  intro k k' h1 h2 h3 h4
  have m1 : (⌊0.047 * gw⌋₊ : ℝ) ≤ 0.047 * gw := Nat.floor_le (by linarith)
  have p1 := Nat.le_ceil (d + 0.15 * gw)
  have p2 := Nat.ceil_lt_add_one (show 0 ≤ d + 0.15 * gw by linarith)
  have s1 : (⌊0.5 * gw⌋₊ : ℝ) ≤ 0.5 * gw := Nat.floor_le (by linarith)
  have s2 := Nat.lt_floor_add_one (0.5 * gw)
  have hp : g₀ ≤ ⌈d + 0.15 * gw⌉₊ := (hg0 _).2 (by linarith)
  refine C.pot_of_chain (F.base_le (2 * a)) (p := ⌈d + 0.15 * gw⌉₊) (m := ⌊0.047 * gw⌋₊)
    (s := ⌊0.5 * gw⌋₊) y' (fun l hl _ ↦ hy' l (hp.trans hl)) (fun l hl hl' ↦ ?_) ?_ ?_ ?_
  · refine hyne' l (hp.trans hl) ((hg1 l (by omega)).2 ?_)
    have : (l : ℝ) < ⌈d + 0.15 * gw⌉₊ + ⌊0.047 * gw⌋₊ + ⌊0.5 * gw⌋₊ := by exact_mod_cast hl'
    linarith
  · have : (⌈d + 0.15 * gw⌉₊ + ⌊0.047 * gw⌋₊ : ℝ) ≤ k + 1 := by linarith
    exact_mod_cast this
  · have : (k' : ℝ) < ⌈d + 0.15 * gw⌉₊ + ⌊0.5 * gw⌋₊ := by linarith
    exact_mod_cast this
  · have : 2 * k + ⌊0.5 * gw⌋₊ + 1 ≤ 2 * k' := by
      have : (2 * k + ⌊0.5 * gw⌋₊ + 1 : ℝ) ≤ 2 * k' := by linarith
      exact_mod_cast this
    omega

/-- **Lemma 5.2 on the free loop space**, as data for the band argument. -/
def bandData (hI : IndexData r I Δ B R) (w : ℝ) (hw : 0 < w)
    (hcomp : ∀ H : Finset F.primeImages, ∃ b K, 9 ≤ b ∧ Comparison F r Δ α (w + 1) H b K)
    (hw3 : ∀ (j : ℕ) (x : F.reflectionGroups.R.H (F.lev_le_whole 0) j),
      C.w _ (j + 2) (C.w _ (j + 1) (C.w _ j x)) = 0)
    (hrk : ∀ j, Module.Finite (ZMod 2) (F.reflectionGroups.R.H (F.lev_le_whole 0) j) ∧
      Module.finrank (ZMod 2) (F.reflectionGroups.R.H (F.lev_le_whole 0) j) ≤ 2) :
    S3BandTightData F.primeImages where
  S := F.spectrum r
  D_fill := w
  hD_fill := hw
  T := F.transient
  dimB a j := Module.finrank (ZMod 2) (F.reflectionGroups.R.H (F.base_le a) j)
  dimQ a j := F.reflectionGroups.R.codim (F.base_le a) (F.lev_le_whole a) j
  dimQ_le_dimB a j := Nat.sub_le _ _
  band_decomp hconv H := by
    classical
    obtain ⟨b, K, hb, hc⟩ := hcomp H
    obtain ⟨X₀, hX₀⟩ := no_transient hs hI hc hb hw3
    obtain ⟨δ, hδ, hsep⟩ := exists_separation (slopes r Δ B α H)
    refine ⟨(slopes r Δ B α H).card, b + 1, K, max (max X₀ 1) ((3 * b + 10) / δ), ?_⟩
    intro X hX a haX ha h2a hbad
    have hXX₀ : X₀ ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
    have hX1 : 1 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
    have hXδ : 3 * (b : ℝ) + 10 ≤ δ * X := by
      have := (div_le_iff₀ hδ).1 ((le_max_right _ _).trans hX)
      linarith
    have ha0 := ha.1
    have hcl : CleanCut r H (w + 1) a := fun S m hS hm ↦ by
      by_contra hle
      exact hbad ⟨haX, S, m, hS, hm, not_lt.1 hle⟩
    obtain ⟨N, hN⟩ := hs.transient_eq hI ha
    let e := (slopes r Δ B α H).equivFin
    let σ : Fin (slopes r Δ B α H).card → ℝ := fun i ↦ (e.symm i : ℝ)
    have hσ : ∀ i, σ i ∈ slopes r Δ B α H := fun i ↦ (e.symm i).2
    have hno : ∀ j, ClearDegree r Δ B α H b a j →
        F.reflectionGroups.R.ext (F.base_le a) (F.lev_le_whole a) j = ⊤ :=
      hX₀ X hXX₀ a haX ha h2a hcl
    refine ⟨N, fun i ↦ ⌊σ i * a⌋₊, hN N le_rfl, fun j _ hj ↦ ?_, fun i hi ↦ ?_, fun j ↦ ?_, ?_⟩
    · have : ClearDegree r Δ B α H b a j := by
        intro τ hτ
        have h1 := hj (e ⟨τ, hτ⟩)
        beta_reduce at h1
        have h2 : σ (e ⟨τ, hτ⟩) = τ := by simp [σ]
        rw [h2] at h1
        rcases le_or_gt 0 (τ * a) with h0 | h0
        · have h3 := Nat.floor_le h0
          have h4 := Nat.lt_floor_add_one (τ * a)
          have h5 : (b + 1 : ℤ) < |(j : ℤ) - (⌊τ * a⌋₊ : ℤ)| := by
            rw [Int.abs_eq_natAbs]; exact_mod_cast h1
          have h6 : (b + 1 : ℝ) < |(j : ℝ) - (⌊τ * a⌋₊ : ℝ)| := by exact_mod_cast h5
          rcases lt_abs.1 h6 with h7 | h7
          · exact lt_abs.2 (.inl (by linarith))
          · exact lt_abs.2 (.inr (by linarith))
        · rw [Nat.floor_of_nonpos h0.le] at h1
          have h5 : b + 1 < j := by simpa using h1
          have h6 : (b + 1 : ℝ) < j := by exact_mod_cast h5
          exact lt_abs.2 (.inl (by linarith))
      unfold Coh.codim
      rw [hno j this, finrank_top, Nat.sub_self]
    · beta_reduce at hi
      set j := ⌊σ i * a⌋₊ - (b + 1) - 1 with hjdef
      have h0 : 0 ≤ σ i * a := by
        by_contra hneg
        rw [Nat.floor_of_nonpos (not_le.1 hneg).le] at hi
        omega
      have h3 := Nat.floor_le h0
      have h4 := Nat.lt_floor_add_one (σ i * a)
      have h5 : (j : ℝ) = ⌊σ i * a⌋₊ - (b + 1) - 1 := by
        rw [hjdef, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast
        ring
      have : ClearDegree r Δ B α H b a j := by
        intro τ hτ
        rcases lt_trichotomy τ (σ i) with h6 | h6 | h6
        · have h7 := hsep τ hτ (σ i) (hσ i) h6
          have h8 : δ * X ≤ (σ i - τ) * a := (mul_le_mul_of_nonneg_left haX.1 hδ.le).trans
            (mul_le_mul_of_nonneg_right h7 ha0.le)
          exact lt_abs.2 (.inl (by nlinarith))
        · rw [h6]
          exact lt_abs.2 (.inr (by linarith))
        · have h7 := hsep (σ i) (hσ i) τ hτ h6
          have h8 : δ * X ≤ (τ - σ i) * a := (mul_le_mul_of_nonneg_left haX.1 hδ.le).trans
            (mul_le_mul_of_nonneg_right h7 ha0.le)
          exact lt_abs.2 (.inr (by nlinarith))
      have h6 := hno j this
      have := (hrk j).1
      change Module.finrank (ZMod 2) (F.reflectionGroups.R.H (F.base_le a) j) ≤ 2
      rw [← finrank_top (ZMod 2) (F.reflectionGroups.R.H (F.base_le a) j), ← h6]
      exact (LinearMap.finrank_range_le _).trans (hrk j).2
    · exact (C.finrank_R_succ_le (F.base_le a) (fun i ↦ (hc.rank a ha hcl i).1) j).trans
        (Nat.add_le_add_left (hc.rank a ha hcl (j + 1)).2 _)
    · exact (C.finrank_R_zero_le (F.base_le a) (hc.rank a ha hcl 0).1).trans (hc.rank a ha hcl 0).2

end CutData

end FinslerMetric

end RecipLen
