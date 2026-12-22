-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Reparam

/-!
The space of paths of finite energy: basic continuity, sub-paths and concatenation.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology unitInterval

noncomputable section

namespace RecipLen

namespace FinslerMetric

open Partition

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

/-- A path as a curve on the line, constant outside of `[0, 1]`. -/
def pc (γ : C(I, M)) (t : ℝ) : M := γ (Set.projIcc 0 1 zero_le_one t)

theorem pc_coe (γ : C(I, M)) (t : I) : pc γ t = γ t := by simp [pc]

/-- The energy of a path: the supremum over partitions of `∑ d(γ tⱼ, γ tⱼ₊₁)² / (tⱼ₊₁ - tⱼ)`. -/
def pE (γ : C(I, M)) : ℝ≥0∞ := V (ce F.dist (pc γ)) 0 1

theorem pE_eq (γ : C(I, M)) : F.pE γ = V (ce F.dist (pc γ)) 0 1 := rfl

theorem pE_eq_iSup (γ : C(I, M)) : F.pE γ = ⨆ (N : ℕ) (t : ℕ → ℝ) (_ : StrictMono t)
    (_ : 0 ≤ t 0 ∧ t N ≤ 1), ∑ j ∈ Finset.range N, ce F.dist (pc γ) (t j) (t (j + 1)) :=
  (iSup_strict_eq_V (c := ce F.dist (pc γ)) (ce_self F.dist_self' (pc γ))).symm

/-- The paths of finite energy, parametrized by the unit interval. -/
def PathSpace : Type := {γ : C(I, M) // F.pE γ < ⊤}

/-- The topology: uniform convergence together with convergence of the energy. -/
instance : TopologicalSpace F.PathSpace :=
  TopologicalSpace.induced (fun γ : F.PathSpace ↦ (γ.1, F.pE γ.1)) inferInstance

/-- length function of a path -/
def pl (γ : F.PathSpace) (t : ℝ) : ℝ := lam F.dist (pc γ.1) t

theorem p_finite_energy (γ : F.PathSpace) : V (ce F.dist (pc γ.1)) 0 1 ≠ ⊤ := γ.2.ne

theorem p_continuous_pair : Continuous fun γ : F.PathSpace ↦ (γ.1, F.pE γ.1) :=
  continuous_induced_dom

theorem p_continuous_val : Continuous fun γ : F.PathSpace ↦ γ.1 :=
  continuous_fst.comp F.p_continuous_pair

theorem p_continuous_energy : Continuous fun γ : F.PathSpace ↦ F.pE γ.1 :=
  continuous_snd.comp F.p_continuous_pair

theorem p_continuous_en : Continuous fun γ : F.PathSpace ↦ en F.dist (pc γ.1) 1 := by
  have : (fun γ : F.PathSpace ↦ en F.dist (pc γ.1) 1) = fun γ ↦ (F.pE γ.1).toReal := by
    funext γ; rw [en, F.pE_eq]
  rw [this, continuous_iff_continuousAt]
  intro γ
  exact (ENNReal.tendsto_toReal γ.2.ne).comp (F.p_continuous_energy.tendsto γ)

section Continuity

variable (hd : F.DistInducesTopology)

include hd in
theorem p_continuous_dist_loop (a b : ℝ) :
    Continuous fun γ : C(I, M) ↦ F.dist (pc γ a) (pc γ b) :=
  (F.continuous_dist' hd).comp
    ((continuous_eval_const (Set.projIcc 0 1 zero_le_one a)).prodMk (continuous_eval_const (Set.projIcc 0 1 zero_le_one b)))

include hd in
theorem p_continuous_toReal_dist {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Continuous fun γ : F.PathSpace ↦ (F.dist (pc γ.1 a) (pc γ.1 b)).toReal := by
  rw [continuous_iff_continuousAt]
  intro γ
  have : F.dist (pc γ.1 a) (pc γ.1 b) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (dist_le_lam F.dist_triangle' (F.p_finite_energy γ) ha hab hb)
  exact (ENNReal.tendsto_toReal this).comp
    (((F.p_continuous_dist_loop hd a b).comp F.p_continuous_val).tendsto γ)

include hd in
theorem p_lsc_ll {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (γ : F.PathSpace) {y : ℝ}
    (hy : y < F.pl γ b - F.pl γ a) : ∀ᶠ γ' in 𝓝 γ, y < F.pl γ' b - F.pl γ' a := by
  have hdiff : ∀ γ' : F.PathSpace,
      F.pl γ' b - F.pl γ' a = (V (cd F.dist (pc γ'.1)) a b).toReal := fun γ' ↦ by
    unfold pl
    rw [← length_eq F.dist_triangle' (F.p_finite_energy γ') ha hab hb, add_sub_cancel_left]
  have hfin := fun γ' : F.PathSpace ↦ length_ne_top (F.p_finite_energy γ') ha hab hb
  simp only [hdiff] at hy ⊢
  rcases lt_or_ge y 0 with h0 | h0
  · exact .of_forall fun _ ↦ h0.trans_le ENNReal.toReal_nonneg
  have h1 := (ENNReal.ofReal_lt_iff_lt_toReal h0 (hfin γ)).2 hy
  obtain ⟨N, t, ht, hta, htb, hlt⟩ := exists_strict_of_lt_V (cd_self F.dist_self' _) h1
  have hc : Continuous fun γ' : F.PathSpace ↦
      ∑ j ∈ Finset.range N, cd F.dist (pc γ'.1) (t j) (t (j + 1)) :=
    continuous_finsetSum _ fun j _ ↦ (F.p_continuous_dist_loop hd _ _).comp F.p_continuous_val
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hlt)] with γ' h
  refine (ENNReal.ofReal_lt_iff_lt_toReal h0 (hfin γ')).1 (h.trans_le ?_)
  have := (chain_of_monotone (c := cd F.dist (pc γ'.1)) ht.monotone N).le_V
  rwa [hta, htb] at this

/-- A strict partition of `[0, 1]` which almost realizes the energy. -/
theorem p_exists_partition (γ : F.PathSpace) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (t : ℕ → ℝ), StrictMono t ∧ t 0 = 0 ∧ t N = 1 ∧
      en F.dist (pc γ.1) 1 ≤ dESum F.dist (pc γ.1) t N + δ := by
  obtain ⟨N, t, ht, h0, hN, h⟩ := exists_strict_approx (ce_self F.dist_self' (pc γ.1))
    zero_le_one (F.p_finite_energy γ) (δ := ENNReal.ofReal δ) (by simpa using hδ)
  refine ⟨N, t, ht, h0, hN, ?_⟩
  have hsum : ∑ j ∈ Finset.range N, ce F.dist (pc γ.1) (t j) (t (j + 1)) =
      ENNReal.ofReal (dESum F.dist (pc γ.1) t N) := by
    rw [dESum, ENNReal.ofReal_sum_of_nonneg fun j _ ↦
      div_nonneg (sq_nonneg _) (sub_nonneg.2 (ht.monotone j.le_succ))]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.1 hj
    have hfin : F.dist (pc γ.1 (t j)) (pc γ.1 (t (j + 1))) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (dist_le_lam F.dist_triangle' (F.p_finite_energy γ) (part_mem ht h0 hN hj'.le).1
          (ht.monotone j.le_succ) (part_mem ht h0 hN hj').2)
    rw [ENNReal.ofReal_div_of_pos (sub_pos.2 (ht j.lt_succ_self)),
      ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin, ce]
  have hnn : 0 ≤ dESum F.dist (pc γ.1) t N := Finset.sum_nonneg fun j _ ↦
    div_nonneg (sq_nonneg _) (sub_nonneg.2 (ht.monotone j.le_succ))
  rw [hsum, ← ENNReal.ofReal_add hnn hδ.le] at h
  exact ENNReal.toReal_le_of_le_ofReal (by linarith) h

include hd in
/-- The length is continuous on the loop space. -/
theorem p_continuous_ll_one : Continuous fun γ : F.PathSpace ↦ F.pl γ 1 := by
  have hz : ∀ γ, F.pl γ 0 = 0 := fun γ ↦ lam_zero F.dist_self' _
  rw [continuous_iff_continuousAt]
  refine fun γ ↦ tendsto_order.2 ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · simpa [hz] using F.p_lsc_ll hd le_rfl zero_le_one le_rfl γ (y := y) (by simpa [hz] using hy)
  · set δ := (y - F.pl γ 1) / 2 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    obtain ⟨N, t, ht, h0, hN, h⟩ := F.p_exists_partition γ (δ := δ ^ 2 / 2) (by positivity)
    have hm := fun {j} ↦ part_mem ht h0 hN (j := j)
    have hc1 : Continuous fun γ' : F.PathSpace ↦ dSum F.dist (pc γ'.1) t N :=
      continuous_finsetSum _ fun j hj ↦ F.p_continuous_toReal_dist hd
        (hm (Finset.mem_range.1 hj).le).1 (ht.monotone j.le_succ) (hm (Finset.mem_range.1 hj)).2
    have hc2 : Continuous fun γ' : F.PathSpace ↦ dESum F.dist (pc γ'.1) t N :=
      continuous_finsetSum _ fun j hj ↦ ((F.p_continuous_toReal_dist hd
        (hm (Finset.mem_range.1 hj).le).1 (ht.monotone j.le_succ)
        (hm (Finset.mem_range.1 hj)).2).pow 2).div_const _
    have hle : dSum F.dist (pc γ.1) t N ≤ F.pl γ 1 := by
      have := Finset.sum_le_sum fun j hj ↦ toReal_dist_le F.dist_triangle' (F.p_finite_energy γ)
        ht h0 hN (Finset.mem_range.1 hj)
      rw [Finset.sum_range_sub (fun j ↦ lam F.dist (pc γ.1) (t j)), h0, hN,
        lam_zero F.dist_self', sub_zero] at this
      exact this
    have ev1 := hc1.continuousAt.eventually
      (gt_mem_nhds (show dSum F.dist (pc γ.1) t N < F.pl γ 1 + δ by linarith))
    have ev2 := (F.p_continuous_en.sub hc2).continuousAt.eventually
      (gt_mem_nhds (show en F.dist (pc γ.1) 1 - dESum F.dist (pc γ.1) t N < δ ^ 2 by
        have : 0 < δ ^ 2 := by positivity
        linarith))
    filter_upwards [ev1, ev2] with γ' h1 h2
    have h3 := length_defect F.dist_self' F.dist_triangle' (F.p_finite_energy γ') ht h0 hN
    have h4 := (abs_lt_of_sq_lt_sq (h3.trans_lt h2) hδ0.le)
    have h5 := (abs_lt.1 h4).2
    change lam F.dist (pc γ'.1) 1 < y
    linarith

include hd in
/-- The energy is lower semicontinuous for uniform convergence. -/
theorem p_lsc_energy : LowerSemicontinuous fun γ : C(I, M) ↦ F.pE γ := by
  simp only [F.pE_eq_iSup]
  refine lowerSemicontinuous_iSup fun N ↦ lowerSemicontinuous_iSup fun t ↦
    lowerSemicontinuous_iSup fun ht ↦ lowerSemicontinuous_iSup fun _ ↦
    Continuous.lowerSemicontinuous ?_
  refine continuous_finsetSum _ fun j _ ↦ ?_
  have h1 : ENNReal.ofReal (t (j + 1) - t j) ≠ 0 := by
    simpa using ht j.lt_succ_self
  exact (ENNReal.continuous_div_const _ h1).comp
    ((ENNReal.continuous_pow 2).comp (F.p_continuous_dist_loop hd (t j) (t (j + 1))))

end Continuity

end FinslerMetric

end RecipLen
