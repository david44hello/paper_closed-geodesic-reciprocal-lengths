-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Sphere3.Tight

/-!
The first appearance of the odd bottom classes on the free loop space: between two clean cuts a
positive proportion of the degrees `8 k + 2` is hit by labels of events which are not good.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal
open GeodesicReciprocal

noncomputable section

namespace RecipLen

/-- The natural numbers at distance at most `b` from a real number. -/
theorem card_near_le (A : Finset ℕ) (z : ℝ) (b : ℕ) :
    (open Classical in A.filter fun q : ℕ ↦ |(q : ℝ) - z| ≤ b).card ≤ 2 * b + 1 := by
  classical
  refine (Finset.card_le_card (t := Finset.Icc ⌈z - b⌉₊ (⌈z - b⌉₊ + 2 * b)) fun q hq ↦ ?_).trans
    (by rw [Nat.card_Icc]; omega)
  obtain ⟨h1, h2⟩ := abs_le.1 (Finset.mem_filter.1 hq).2
  have h3 := Nat.le_ceil (z - (b : ℝ))
  refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (by linarith), ?_⟩
  have : (q : ℝ) ≤ ⌈z - b⌉₊ + 2 * b := by linarith
  exact_mod_cast this

namespace FinslerMetric

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {F : FinslerMetric 3 M}

namespace CutData

variable {r : F.Representatives} {C : ReflectionCalculus F.reflectionGroups} (hs : CutData r C)
  {I : F.primeImages → ℕ → ℕ} {Δ : F.primeImages → ℝ} {B : ℝ} {R : F.primeImages → ℕ}
  {α w : ℝ} {H : Finset F.primeImages} {b K : ℕ}
  {X : ∀ s, F.reflectionGroups.R.H (F.lev_le_whole 0) (4 * s + 2)}

include hs in
/-- **The first appearance of one bottom class**: a class of the whole space with
a torsion lift which is invisible at `x₁` and visible at `x₂` first appears at an event which is not
good, in the window of one of its labels. -/
theorem first_appearance (hI : IndexData r I Δ B R) (hlift : C.LiftsToO2 (F.lev_le_whole 0))
    {q : ℕ} {z : F.reflectionGroups.R.H (F.lev_le_whole 0) q}
    (hz : z ∈ C.torsionLift (F.lev_le_whole 0) q) {x₁ x₂ : ℝ}
    (h1 : IsRegular (F.spectrum r) x₁) (h2 : IsRegular (F.spectrum r) x₂) (h12 : x₁ ≤ x₂)
    (hz1 : F.reflectionGroups.R.res (F.base_le x₁) (F.lev_le_whole 0) le_rfl
      (F.lev_le_whole x₁) q z = 0)
    (hz2 : F.reflectionGroups.R.res (F.base_le x₂) (F.lev_le_whole 0) le_rfl
      (F.lev_le_whole x₂) q z ≠ 0) :
    ∃ (S : F.primeImages) (m : ℕ), 1 ≤ m ∧ x₁ < (m : ℝ) * (F.spectrum r).ℓ S ∧
      (m : ℝ) * (F.spectrum r).ℓ S < x₂ ∧
      ¬ IsGoodEvent (F.spectrum r) F.transient 2 ((m : ℝ) * (F.spectrum r).ℓ S) ∧
      I S m ≤ q ∧ q ≤ I S m + 6 := by
  by_contra hno
  push Not at hno
  refine hz2 (climb (F.spectrum r) hs.hconv h1 (fun x ↦ x ≤ x₂ →
    F.reflectionGroups.R.res (F.base_le x) (F.lev_le_whole 0) le_rfl (F.lev_le_whole x) q z = 0)
    (fun _ ↦ hz1) ?_ ?_ x₂ h12 h2 le_rfl)
  · intro u v hu huv hreg ih hv
    have hzero := hs.R_zero_reg (h1.1.trans_le hu) huv hreg
    refine (injective_iff_map_eq_zero _).1 (F.reflectionGroups.R.res_bijective (F.base_le u)
      (F.lev_mono huv) q (hzero q) (hzero (q + 1))).1 _ ?_
    rw [F.reflectionGroups.R.res_res]
    exact ih (huv.trans hv)
  · intro u c v hu huc hcv _ hreg ih hv
    have hu0 := h1.1.trans_le hu
    have huv := (huc.trans hcv).le
    by_contra hne
    set zv := F.reflectionGroups.R.res (F.base_le v) (F.lev_le_whole 0) le_rfl (F.lev_le_whole v) q z
      with hzv
    have hrestr : F.reflectionGroups.R.res (F.base_le u) (F.base_le v) le_rfl (F.lev_mono huv) q zv
        = 0 := by
      rw [hzv, F.reflectionGroups.R.res_res]
      exact ih (huv.trans hv)
    obtain ⟨y, hy⟩ := F.reflectionGroups.R.exists_of_res_eq_zero (F.base_le u) (F.lev_mono huv) q
      hrestr
    -- a label of the event supports the degree `q`
    obtain ⟨p, hp1, hp2⟩ : ∃ p : F.LabelAt r c, I p.1.1 p.1.2 ≤ q ∧ q ≤ I p.1.1 p.1.2 + 6 := by
      by_contra hnone
      push Not at hnone
      have := (hs.cross_R hI hu0 huc hcv hreg q).2 fun p hp ↦ absurd (hnone p hp.1) (not_lt.2 hp.2)
      rw [Subsingleton.elim y 0, map_zero] at hy
      exact hne hy.symm
    -- the class of degree three kills the new class
    have hη : C.η (F.base_le v) q zv = 0 := by
      rw [← hy, C.η_res, hs.cross_kill hu0 huc hcv hreg q y, map_zero]
    have hrv := hreg v ⟨huv, le_rfl⟩ hcv.ne'
    have hT := hs.transient_half hI hlift hrv
    have hTne : F.transient v ≠ F.transient (v / 2) := fun h ↦
      hne (hT.2 h.le q zv ⟨z, hz, rfl⟩ hη)
    have hc : (p.1.2 : ℝ) * (F.spectrum r).ℓ p.1.1 = c := p.2.2
    refine absurd hp2 (not_le.2 (hno p.1.1 p.1.2 p.2.1 (by rw [hc]; linarith) (by rw [hc]; linarith)
      (fun hgood ↦ hTne ?_) hp1))
    rw [hc] at hgood
    have := hgood v hrv fun x hx ↦ by
      rw [min_eq_right hcv.le, max_eq_left hcv.le] at hx
      exact hreg x ⟨(huc.trans hx.1).le, hx.2.le⟩ hx.1.ne'
    simpa using this

include hs in
/-- **The supply of degrees**. -/
theorem appearances (hI : IndexData r I Δ B R) (hα : 0 < α) (hX : C.SphereDecomposition
    (F.lev_le_whole 0) X) (hc : Comparison F r Δ α (w + 1) H b K) (hb : 9 ≤ b) :
    ∃ c X₀ : ℝ, 0 < c ∧ ∀ Y : ℝ, X₀ ≤ Y → ∀ x₁ x₂ : ℝ,
      IsRegular (F.spectrum r) x₁ → x₁ ∈ Set.Icc Y (5 * Y / 4) →
      x₁ ∉ StripBadCutSet (F.spectrum r) H (w + 1) Y →
      IsRegular (F.spectrum r) x₂ → x₂ ∈ Set.Icc (7 * Y / 4) (2 * Y) →
      x₂ ∉ StripBadCutSet (F.spectrum r) H (w + 1) Y →
      ∃ D : Finset ℕ, c * Y ≤ (D.card : ℝ) ∧ (∀ q ∈ D, q % 8 = 2) ∧
        ∀ q ∈ D, ∃ (S : F.primeImages) (m : ℕ), 1 ≤ m ∧ x₁ < (m : ℝ) * (F.spectrum r).ℓ S ∧
          (m : ℝ) * (F.spectrum r).ℓ S < x₂ ∧
          ¬ IsGoodEvent (F.spectrum r) F.transient 2 ((m : ℝ) * (F.spectrum r).ℓ S) ∧
          I S m ≤ q ∧ q ≤ I S m + 6 := by
  classical
  set sl := slopes r Δ B α H with hsl
  set k₂ : ℕ := 2 * (sl.card * (2 * b + 1)) with hk₂
  refine ⟨α / 64, 64 * (k₂ + 4) / α, by positivity, fun Y hY x₁ x₂ h1 hx₁ hb1 h2 hx₂ hb2 ↦ ?_⟩
  have hYα : 64 * ((k₂ : ℝ) + 4) ≤ α * Y := by
    have := (div_le_iff₀ hα).1 hY
    linarith
  have hY0 : 0 < Y := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hYα) hα.le
  have hcl : ∀ x, x ∈ Set.Icc Y (2 * Y) → x ∉ StripBadCutSet (F.spectrum r) H (w + 1) Y →
      CleanCut r H (w + 1) x := fun x hx hbad S m hS hm ↦ by
    by_contra hle
    exact hbad ⟨hx, S, m, hS, hm, not_lt.1 hle⟩
  have hcl1 := hcl x₁ ⟨hx₁.1, by linarith [hx₁.2]⟩ hb1
  have hcl2 := hcl x₂ ⟨by linarith [hx₂.1], hx₂.2⟩ hb2
  set k₀ := ⌈α * x₁ / 8⌉₊ with hk₀
  set n := ⌊α * Y / 32⌋₊ with hn
  have hk1 := Nat.le_ceil (α * x₁ / 8)
  have hk2 := Nat.ceil_lt_add_one (show 0 ≤ α * x₁ / 8 by have := h1.1; positivity)
  have hn1 : (n : ℝ) ≤ α * Y / 32 := Nat.floor_le (by positivity)
  have hn2 := Nat.lt_floor_add_one (α * Y / 32)
  let A := (Finset.range n).image fun k ↦ 4 * (2 * (k₀ + k)) + 2
  have hA : A.card = n := by
    rw [Finset.card_image_of_injective _ fun k k' h ↦ by simpa using h, Finset.card_range]
  let D := A.filter fun q ↦ ClearDegree r Δ B α H b x₁ q ∧ ClearDegree r Δ B α H b x₂ q
  have hD : n ≤ D.card + k₂ := by
    have hsub : A \ D ⊆ (sl.biUnion fun σ ↦ A.filter fun q : ℕ ↦ |(q : ℝ) - σ * x₁| ≤ b) ∪
        sl.biUnion fun σ ↦ A.filter fun q : ℕ ↦ |(q : ℝ) - σ * x₂| ≤ b := by
      intro q hq
      obtain ⟨hqA, hqD⟩ := Finset.mem_sdiff.1 hq
      have hq' : ¬ (ClearDegree r Δ B α H b x₁ q ∧ ClearDegree r Δ B α H b x₂ q) := fun h ↦
        hqD (Finset.mem_filter.2 ⟨hqA, h⟩)
      rcases not_and_or.1 hq' with h | h
      · unfold ClearDegree at h
        push Not at h
        obtain ⟨σ, hσ, hle⟩ := h
        exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨σ, hσ, Finset.mem_filter.2 ⟨hqA, hle⟩⟩)
      · unfold ClearDegree at h
        push Not at h
        obtain ⟨σ, hσ, hle⟩ := h
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨σ, hσ, Finset.mem_filter.2 ⟨hqA, hle⟩⟩)
    have hcard : ∀ x : ℝ, (sl.biUnion fun σ ↦ A.filter fun q : ℕ ↦ |(q : ℝ) - σ * x| ≤ b).card ≤
        sl.card * (2 * b + 1) := fun x ↦ by
      refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ (2 * b + 1) fun σ _ ↦ ?_).trans_eq
        (smul_eq_mul _ _))
      convert card_near_le A (σ * x) b
    have e1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have e2 : (A \ D).card + D.card = A.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ A)
    have e3 := hcard x₁
    have e4 := hcard x₂
    omega
  refine ⟨D, ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · have : (n : ℝ) ≤ D.card + k₂ := by exact_mod_cast hD
    linarith
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hq).1
    omega
  · obtain ⟨hqA, hc1, hc2⟩ := Finset.mem_filter.1 hq
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hqA
    have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hk
    have q1 : α * x₁ < ((4 * (2 * (k₀ + k)) + 2 : ℕ) : ℝ) := by
      push_cast
      have := Nat.cast_nonneg (α := ℝ) k
      linarith
    have q2 : ((4 * (2 * (k₀ + k)) + 2 : ℕ) : ℝ) < α * x₂ := by
      push_cast
      have e1 : α * (Y / 2) ≤ α * (x₂ - x₁) :=
        mul_le_mul_of_nonneg_left (by linarith [hx₁.2, hx₂.1]) hα.le
      have e2 : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg _
      nlinarith
    refine first_appearance hs hI hX.lifts (hX.X_mem (s := 2 * (k₀ + k)) (even_two_mul _)) h1 h2
      (by linarith [hx₁.2, hx₂.1]) ?_ ?_
    · have h3 := clear_ext_eq_bot hc hX.w_cube h1 hcl1 hc1 q1
      have h4 : F.reflectionGroups.R.res (F.base_le x₁) (F.lev_le_whole 0) le_rfl
          (F.lev_le_whole x₁) _ (X (2 * (k₀ + k))) ∈
            F.reflectionGroups.R.ext (F.base_le x₁) (F.lev_le_whole x₁) _ := ⟨_, rfl⟩
      rwa [h3, Submodule.mem_bot] at h4
    · intro h3
      exact hX.X_ne_zero _ ((injective_iff_map_eq_zero _).1
        (clear_injective hc hX.w_cube h2 hcl2 hc2 (by omega) q2) _ h3)

end CutData

end FinslerMetric

end RecipLen
