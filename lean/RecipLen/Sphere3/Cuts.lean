-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Sphere3.Inputs
public import RecipLen.Sphere3.Climb
public import RecipLen.Section3
public import RecipLen.Chains

/-!
The groups of the reflection argument at the regular cuts and across the events of the free loop
space: supports, ranks, splitting at the half level, and the restriction at a far degree.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal
open GeodesicReciprocal

noncomputable section

namespace RecipLen

/-! ### Dimensions -/

theorem finite_of_edim_le {k V : Type} [Field k] [AddCommGroup V] [Module k V] {N : ℕ}
    (h : edim k V ≤ N) : Module.Finite k V ∧ Module.finrank k V ≤ N := by
  have h1 : Module.rank k V ≤ N := by
    unfold edim at h
    exact Cardinal.toENat_le_natCast.1 h
  have h2 : Module.Finite k V := Module.rank_lt_aleph0_iff.1 (h1.trans_lt (Cardinal.natCast_lt_aleph0))
  refine ⟨h2, ?_⟩
  rw [← Module.finrank_eq_rank] at h1
  exact_mod_cast h1

theorem subsingleton_of_edim_zero {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (h : edim k V = 0) : Subsingleton V := by
  obtain ⟨h1, h2⟩ := finite_of_edim_le (k := k) (V := V) (N := 0) (by rw [h]; simp)
  exact Module.finrank_zero_iff.1 (Nat.le_zero.1 h2)

theorem edim_eq_natCast_finrank {k V : Type} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V] :
    edim k V = Module.finrank k V := by
  unfold edim
  rw [← Module.finrank_eq_rank]
  simp

theorem subsingleton_dual_congr {X : Type} [TopologicalSpace X] {k : Type} [Field k]
    {A B A' B' : Set X} (eA : A = A') (eB : B = B') (h : A ⊆ B) (h' : A' ⊆ B') (j : ℕ)
    (H : Subsingleton (relHomology k h' j)) : Subsingleton (relCohomology k h j) := by
  subst eA eB
  exact ⟨fun f g ↦ LinearMap.ext fun x ↦ by
    rw [Subsingleton.elim x 0, map_zero, map_zero]⟩

theorem enat_finsetSum_le_tsum {ι : Type*} (f : ι → ℕ∞) (s : Finset ι) : ∑ x ∈ s, f x ≤ ∑' x, f x := by
  have h : HasSum f (⨆ s : Finset ι, ∑ x ∈ s, f x) :=
    tendsto_atTop_iSup fun _ _ h ↦ Finset.sum_le_sum_of_subset h
  rw [h.tsum_eq]
  exact le_iSup (fun s : Finset ι ↦ ∑ x ∈ s, f x) s

theorem Coh.subsingleton_self {k : Type} [Field k] {L : Type} [Preorder L] (T : Coh k L) {a : L}
    (h : a ≤ a) (j : ℕ) : Subsingleton (T.H h j) := by
  refine ⟨fun x y ↦ ?_⟩
  have key : ∀ z : T.H h j, z = 0 := by
    intro z
    have := T.res_incl h h j z
    rwa [T.res_self, T.res_self] at this
  rw [key x, key y]

namespace FinslerMetric

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {F : FinslerMetric 3 M}

/-- The hypotheses at finite cuts, for a metric with convergent reciprocal sum. -/
structure CutData (r : F.Representatives) (C : ReflectionCalculus F.reflectionGroups) : Prop where
  hlen : F.LengthDeterminedByImage
  hconv : ReciprocalSumConverges (F.spectrum r)
  geom : F.GeometryAtFiniteCuts r (ZMod 2)
  cross : CrossingStep r
  kill : LabelKill r C
  loc : F.LocalizationStep

/-- The index function with the window of length six, the mean index and the ranks. -/
structure IndexData (r : F.Representatives) (I : F.primeImages → ℕ → ℕ) (Δ : F.primeImages → ℝ)
    (B : ℝ) (R : F.primeImages → ℕ) : Prop where
  supp : ∀ S m j, 1 ≤ m → ¬ (I S m ≤ j ∧ j ≤ I S m + 6) → ∀ σ,
    Subsingleton (F.localHomology (ZMod 2) (r.geodesic S) m σ j)
  bound_nonneg : 0 ≤ B
  mean : ∀ S, 0 ≤ Δ S ∧ Δ S ≤ B * (r.geodesic S).length
  near : ∀ S m, 1 ≤ m → |(I S m : ℝ) - m * Δ S| ≤ 3
  double : ∀ S m, 1 ≤ m → |(2 * I S m : ℤ) - I S (2 * m)| ≤ 6
  rank : ∀ S m σ, 1 ≤ m → ∑' j, edim (ZMod 2) (F.localHomology (ZMod 2) (r.geodesic S) m σ j) ≤ R S

theorem exists_indexData {r : F.Representatives} (hG : F.GeometryAtFiniteCuts r (ZMod 2)) :
    ∃ I Δ B R, IndexData r I Δ B R := by
  obtain ⟨I, ν, Δ, B, hν, hsupp, hΔ, herr, hdbl⟩ := hG.index
  choose R hR using hG.rank_bounded
  refine ⟨I, Δ, max B 0, R, ⟨fun S m j hm hj σ ↦ hsupp S m σ j hm fun h ↦ hj ⟨h.1, ?_⟩,
    le_max_right _ _, fun S ↦ ⟨(hΔ S).1, (hΔ S).2.trans ?_⟩, fun S m hm ↦ by exact_mod_cast herr S m hm,
    fun S m hm ↦ ?_, hR⟩⟩
  · have := (hν S m hm).2
    omega
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (r.geodesic S).length_pos.le
  · have h1 := (hdbl S m hm).1
    rw [abs_sub_comm] at h1
    have h2 : |(2 * I S m : ℝ) - I S (2 * m)| ≤ 6 := h1.trans (by norm_num)
    exact_mod_cast h2

namespace CutData

variable {r : F.Representatives} {C : ReflectionCalculus F.reflectionGroups} (hs : CutData r C)
include hs

theorem reg {x : ℝ} (h : IsRegular (F.spectrum r) x) : F.IsRegularCut (ENNReal.ofReal x) :=
  isRegularCut_of_notMem hs.hlen r h.1 h.2

/-! ### Intervals without events -/

/-- Nothing changes in homology between two cuts of an interval without events. -/
theorem homology_zero_reg {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ x ∈ Set.Icc a b, IsRegular (F.spectrum r) x) (j : ℕ) : Subsingleton
      (relHomology (ZMod 2) (F.sublevel_mono (ENNReal.ofReal_le_ofReal hab)) j) := by
  have ha' : 0 < ENNReal.ofReal a := ENNReal.ofReal_pos.2 ha
  have hb := hs.geom.constant (ENNReal.ofReal a) (ENNReal.ofReal b) ha'
    (ENNReal.ofReal_le_ofReal hab) fun z hz ↦ by
      have hztop : z ≠ ⊤ := (hz.2.trans_lt ENNReal.ofReal_lt_top).ne
      rw [← ENNReal.ofReal_toReal hztop]
      exact hs.reg (h _ ⟨(ENNReal.ofReal_le_iff_le_toReal hztop).1 hz.1,
        ENNReal.toReal_le_of_le_ofReal (ha.le.trans hab) hz.2⟩)
  exact relHomology_subsingleton_of (ZMod 2) (F.constantLoops_subset ha')
    (F.sublevel_mono (ENNReal.ofReal_le_ofReal hab)) j (hb j).2
    fun i _ ↦ LinearMap.ker_eq_bot.2 (hb i).1

omit hs in
/-- A chain in the open level `c` lies in a level below `c`. -/
theorem exists_lower_level {a c : ℝ} (hac : a < c) (ha : 0 < a) {q : ℕ}
    {z : Chain (ZMod 2) F.LoopSpace q}
    (hz : z ∈ chainsIn (ZMod 2) (F.sublevel (ENNReal.ofReal c)) q) :
    ∃ b, a ≤ b ∧ b < c ∧ z ∈ chainsIn (ZMod 2) (F.sublevel (ENNReal.ofReal b)) q := by
  classical
  have hsup : ∀ σ ∈ z.support, ∀ t, σ t ∈ F.sublevel (ENNReal.ofReal c) := fun σ hσ ↦
    (Finsupp.mem_supported (ZMod 2) z).1 hz hσ
  have hmax : ∀ σ ∈ z.support, ∃ b : Set.Ico a c, ∀ t, σ t ∈ F.sublevel (ENNReal.ofReal b) := by
    intro σ hσ
    obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      ((F.continuous_energy.comp σ.continuous).continuousOn)
    have h1 : F.energy (σ t₀).1 < ENNReal.ofReal c ^ 2 := hsup σ hσ t₀
    set e := F.energy (σ t₀).1 with he
    have hetop : e ≠ ⊤ := (σ t₀).2.ne
    have hc0 : 0 < c := ha.trans hac
    have h2 : e.toReal < c ^ 2 := by
      rw [← ENNReal.ofReal_pow hc0.le] at h1
      exact (ENNReal.lt_ofReal_iff_toReal_lt hetop).1 h1
    have h3 : Real.sqrt e.toReal < c := (Real.sqrt_lt' hc0).2 h2
    refine ⟨⟨max a ((Real.sqrt e.toReal + c) / 2), le_max_left _ _, max_lt hac (by linarith)⟩,
      fun t ↦ ?_⟩
    have h4 : F.energy (σ t).1 ≤ e := ht₀ (Set.mem_univ t)
    refine lt_of_le_of_lt h4 ?_
    have h5 : Real.sqrt e.toReal < max a ((Real.sqrt e.toReal + c) / 2) :=
      lt_max_of_lt_right (by linarith)
    change e < ENNReal.ofReal (max a ((Real.sqrt e.toReal + c) / 2)) ^ 2
    rw [← ENNReal.ofReal_pow (ha.le.trans (le_max_left _ _)),
      ENNReal.lt_ofReal_iff_toReal_lt hetop]
    calc e.toReal = Real.sqrt e.toReal ^ 2 := (Real.sq_sqrt ENNReal.toReal_nonneg).symm
      _ < _ := pow_lt_pow_left₀ h5 (Real.sqrt_nonneg _) two_ne_zero
  have : Nonempty (Set.Ico a c) := ⟨⟨a, le_rfl, hac⟩⟩
  choose! β hβ using hmax
  obtain ⟨b, hb⟩ := (z.support.image β).exists_le
  refine ⟨b, b.2.1, b.2.2, (Finsupp.mem_supported (ZMod 2) z).2 fun σ hσ t ↦ ?_⟩
  exact F.sublevel_mono (ENNReal.ofReal_le_ofReal (hb _ (Finset.mem_image_of_mem β hσ)))
    (hβ σ hσ t)

/-- Nothing changes from a regular cut up to the next critical open level: a chain in the open level
lies in a level below it. -/
theorem below {a c : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (h : ∀ x ∈ Set.Ico a c, IsRegular (F.spectrum r) x) (j : ℕ) :
    Subsingleton (F.reflectionGroups.E.H (F.lev_mono hac) j) := by
  rcases hac.eq_or_lt with rfl | hlt
  · exact F.reflectionGroups.E.subsingleton_self _ j
  refine subsingleton_dual_congr (F.lev_val ha) (F.lev_val (ha.trans hlt)) _
    (F.sublevel_mono (ENNReal.ofReal_le_ofReal hac)) j ?_
  have : Subsingleton (ExplicitRelHomology (ZMod 2) (F.sublevel (ENNReal.ofReal a))
      (F.sublevel (ENNReal.ofReal c)) j) := by
    refine subsingleton_of_forall_eq 0 fun y ↦ ?_
    obtain ⟨z, rfl⟩ := HomologyMod.mk_surjective y
    refine HomologyMod.mk_eq_zero.2 ?_
    obtain ⟨b, hab, hbc, hzb⟩ := exists_lower_level hlt ha z.2.1
    have h0 := hs.homology_zero_reg ha hab (fun x hx ↦ h x ⟨hx.1, hx.2.trans_lt hbc⟩) j
    have h1 : Subsingleton (ExplicitRelHomology (ZMod 2) (F.sublevel (ENNReal.ofReal a))
        (F.sublevel (ENNReal.ofReal b)) j) :=
      (relHomologyEquiv (ZMod 2) _ j).symm.injective.subsingleton
    obtain ⟨s, hs', w, hw, e⟩ := mem_boundariesMod.1 (HomologyMod.mk_eq_zero.1
      (Subsingleton.elim (HomologyMod.mk ⟨z.1, hzb, z.2.2⟩) 0))
    exact mem_boundariesMod.2 ⟨s, hs', w,
      chainsIn_mono (F.sublevel_mono (ENNReal.ofReal_le_ofReal hbc.le)) _ hw, e⟩
  exact (relHomologyEquiv (ZMod 2) _ j).injective.subsingleton

theorem E_zero_reg {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ x ∈ Set.Icc a b, IsRegular (F.spectrum r) x) (j : ℕ) :
    Subsingleton (F.reflectionGroups.E.H (F.lev_mono hab) j) :=
  hs.below ha hab (fun x hx ↦ h x ⟨hx.1, hx.2.le⟩) j

theorem R_zero_below {a c : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (h : ∀ x ∈ Set.Ico a c, IsRegular (F.spectrum r) x) (j : ℕ) :
    Subsingleton (F.reflectionGroups.R.H (F.lev_mono hac) j) :=
  C.R_subsingleton _ j fun i _ ↦ hs.below ha hac h i

theorem R_zero_reg {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ x ∈ Set.Icc a b, IsRegular (F.spectrum r) x) (j : ℕ) :
    Subsingleton (F.reflectionGroups.R.H (F.lev_mono hab) j) :=
  hs.R_zero_below ha hab (fun x hx ↦ h x ⟨hx.1, hx.2.le⟩) j

theorem K_zero_below {a c : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (h : ∀ x ∈ Set.Ico a c, IsRegular (F.spectrum r) x) (j : ℕ) :
    Subsingleton (F.reflectionGroups.K.H (F.lev_mono hac) j) :=
  C.K_subsingleton _ j fun i _ ↦ hs.R_zero_below ha hac h i

omit hs in
/-- The half of an interval without events has no events. -/
theorem half_Ico {a c : ℝ} (h : ∀ x ∈ Set.Ico a c, IsRegular (F.spectrum r) x) :
    ∀ x ∈ Set.Ico (a / 2) (c / 2), IsRegular (F.spectrum r) x := fun x hx ↦ by
  have := isRegular_half _ (h (2 * x) ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  rwa [mul_div_cancel_left₀ _ (two_ne_zero)] at this

/-- The group at the half levels. -/
theorem half_zero_below {a c : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (h : ∀ x ∈ Set.Ico a c, IsRegular (F.spectrum r) x) (j : ℕ) :
    Subsingleton (F.reflectionGroups.R.H (F.reflectionGroups.mono (F.lev_mono hac)) j) :=
  F.reflectionGroups.R.subsingleton_congr _ (F.lev_mono (by linarith : a / 2 ≤ c / 2))
    (F.halve_lev a) (F.halve_lev c) j (hs.R_zero_below (by linarith) (by linarith) (half_Ico h) j)

theorem E_zero_base : ∃ a₀ > 0, ∀ x, 0 < x → x ≤ a₀ → IsRegular (F.spectrum r) x ∧
    ∀ j, Subsingleton (F.reflectionGroups.E.H (F.base_le x) j) := by
  obtain ⟨a₁, ha₁, hsm⟩ := hs.geom.small
  obtain ⟨a₂, ha₂, hfirst⟩ := exists_first _ hs.hconv
  have h1 : min a₁ 1 ≠ ⊤ := ((min_le_right a₁ 1).trans_lt ENNReal.one_lt_top).ne
  have h2 : 0 < (min a₁ 1).toReal := ENNReal.toReal_pos (lt_min ha₁ one_pos).ne' h1
  refine ⟨min (min a₁ 1).toReal a₂, lt_min h2 ha₂, fun x hx hxa ↦
    ⟨hfirst x hx (hxa.trans (min_le_right _ _)), fun j ↦ ?_⟩⟩
  have h3 : ENNReal.ofReal x ≤ a₁ := by
    refine le_trans ?_ (min_le_left a₁ 1)
    rw [← ENNReal.ofReal_toReal h1]
    exact ENNReal.ofReal_le_ofReal (hxa.trans (min_le_left _ _))
  exact subsingleton_dual_congr F.lev_zero_val (F.lev_val hx) _ _ j
    (hsm _ (ENNReal.ofReal_pos.2 hx) h3 j)

/-- The restriction (6) at a regular cut is bijective in high degrees: localization to the fixed
loops, and the Künneth isomorphism there. -/
theorem loc_ε {x : ℝ} (hx : 0 < x) (h : F.IsRegularCut (ENNReal.ofReal x)) :
    ∃ N, ∀ q ≥ N, Function.Bijective (C.εLow (F.base_le x) q q) := by
  obtain ⟨N, hN⟩ := hs.loc x hx h
  refine ⟨N, fun q hq ↦ (C.εLow_bijective_congr (F.base_le_fixLev x) (F.base_le x) le_rfl
    (F.fixLev_le x) q q (hN q hq) fun l _ ↦ ?_).1 (C.ε_fixed _ Set.inter_subset_right q)⟩
  exact F.reflectionGroups.R.res_bijective_congr _ _ rfl (F.halve_fixLev x) _ _ l

/-! ### One crossing -/

theorem finite_labelAt (c : ℝ) : Finite (F.LabelAt r c) :=
  ((finite_labels r hs.hconv c).subset
    (t := {q : F.primeImages × ℕ | 1 ≤ q.2 ∧ q.2 * (r.geodesic q.1).length = c})
    fun _ h ↦ ⟨h.1, h.2.le⟩).to_subtype

omit hs in
/-- At one length every prime has at most one label. -/
theorem label_ext {c : ℝ} {q q' : F.LabelAt r c} (h : q.1.1 = q'.1.1) : q = q' := by
  refine Subtype.ext (Prod.ext h ?_)
  have h1 : (q.1.2 : ℝ) * (r.geodesic q.1.1).length = q'.1.2 * (r.geodesic q.1.1).length := by
    rw [q.2.2, h, q'.2.2]
  exact_mod_cast mul_right_cancel₀ (r.geodesic q.1.1).length_pos.ne' h1

omit hs in
theorem reg_below {u c v : ℝ} (hcv : c < v)
    (hreg : ∀ x ∈ Set.Icc u v, x ≠ c → IsRegular (F.spectrum r) x) :
    ∀ x ∈ Set.Ico u c, IsRegular (F.spectrum r) x := fun x hx ↦
  hreg x ⟨hx.1, (hx.2.trans hcv).le⟩ hx.2.ne

section Labels

variable {I : F.primeImages → ℕ → ℕ} {Δ : F.primeImages → ℝ} {B : ℝ} {R : F.primeImages → ℕ}
  (hI : IndexData r I Δ B R)
include hI

theorem label_zero {c : ℝ} (q : F.LabelAt r c) (j : ℕ)
    (hj : ¬ (I q.1.1 q.1.2 ≤ j ∧ j ≤ I q.1.1 q.1.2 + 6)) :
    Subsingleton (F.reflectionGroups.R.H (F.lev_le_piece c (r.geodesic q.1.1) q.1.2) j) := by
  have := hI.supp q.1.1 q.1.2 j q.2.1 hj 1
  refine subsingleton_of_edim_zero (k := ZMod 2) ?_
  rw [hs.cross.rank]
  exact edim_eq_zero_of_subsingleton _ _

theorem label_rank {c : ℝ} (q : F.LabelAt r c) :
    (∀ j, Module.Finite (ZMod 2)
      (F.reflectionGroups.R.H (F.lev_le_piece c (r.geodesic q.1.1) q.1.2) j)) ∧
    ∀ N, ∑ j ∈ Finset.range N, Module.finrank (ZMod 2)
      (F.reflectionGroups.R.H (F.lev_le_piece c (r.geodesic q.1.1) q.1.2) j) ≤ R q.1.1 := by
  have h1 := hI.rank q.1.1 q.1.2 1 q.2.1
  simp only [← hs.cross.rank c q] at h1
  have hf : ∀ j, Module.Finite (ZMod 2)
      (F.reflectionGroups.R.H (F.lev_le_piece c (r.geodesic q.1.1) q.1.2) j) := fun j ↦
    (finite_of_edim_le ((enat_le_tsum _ j).trans h1)).1
  refine ⟨hf, fun N ↦ ?_⟩
  have h2 := (enat_finsetSum_le_tsum _ (Finset.range N)).trans h1
  simp only [edim_eq_natCast_finrank] at h2
  exact_mod_cast h2

variable {u c v : ℝ} (hu : 0 < u) (huc : u < c) (hcv : c < v)
  (hreg : ∀ x ∈ Set.Icc u v, x ≠ c → IsRegular (F.spectrum r) x)
include hu hreg

omit hI in
theorem split_R (j : ℕ) : F.reflectionGroups.R.SplitsOver (F.lev_mono hcv.le)
    (P := F.labelPiece r (x := c)) (fun _ ↦ F.lev_le_piece c _ _)
    (fun q ↦ F.piece_le_lev hcv ((hu.trans huc).trans hcv) _ _ q.2.2) j :=
  hs.cross.split_R c v (hu.trans huc) hcv
    (fun x hx ↦ hs.reg (hreg x ⟨(huc.trans hx.1).le, hx.2⟩ hx.1.ne')) j

omit hI in
theorem split_K (j : ℕ) : F.reflectionGroups.K.SplitsOver (F.lev_mono hcv.le)
    (P := F.labelPiece r (x := c)) (fun _ ↦ F.lev_le_piece c _ _)
    (fun q ↦ F.piece_le_lev hcv ((hu.trans huc).trans hcv) _ _ q.2.2) j :=
  hs.cross.split_K c v (hu.trans huc) hcv
    (fun x hx ↦ hs.reg (hreg x ⟨(huc.trans hx.1).le, hx.2⟩ hx.1.ne')) j

omit hI in
theorem incl_R (j : ℕ) : Function.Bijective (F.reflectionGroups.R.res
    (F.lev_mono (huc.trans hcv).le) (F.lev_mono hcv.le) (F.lev_mono huc.le) le_rfl j) :=
  F.reflectionGroups.R.incl_bijective (F.lev_mono huc.le) (F.lev_mono hcv.le)
    (hs.R_zero_below hu huc.le (reg_below hcv hreg)) j

omit hI in
/-- The class of degree three kills the crossing group. -/
theorem cross_kill (j : ℕ) (y : F.reflectionGroups.R.H (F.lev_mono (huc.trans hcv).le) j) :
    C.η _ j y = 0 := by
  obtain ⟨y, rfl⟩ := (hs.incl_R hu huc hcv hreg j).2 y
  have h : C.η (F.lev_mono hcv.le) j y = 0 :=
    (hs.split_R hu huc hcv hreg (j + 3)).eq_zero fun q ↦ by
      rw [← C.η_res]
      exact hs.kill c q j _
  rw [C.η_res, h, map_zero]

/-- The crossing group is finite, and zero in the degrees outside the windows of its labels. -/
theorem cross_R (j : ℕ) :
    Module.Finite (ZMod 2) (F.reflectionGroups.R.H (F.lev_mono (huc.trans hcv).le) j) ∧
    ((∀ q : F.LabelAt r c, ¬ (I q.1.1 q.1.2 ≤ j ∧ j ≤ I q.1.1 q.1.2 + 6)) →
      Subsingleton (F.reflectionGroups.R.H (F.lev_mono (huc.trans hcv).le) j)) := by
  have := hs.finite_labelAt c
  have e := LinearEquiv.ofBijective _ (hs.incl_R hu huc hcv hreg j)
  have hsp := hs.split_R hu huc hcv hreg j
  constructor
  · have := hsp.finite fun q ↦ (hs.label_rank hI q).1 j
    exact Module.Finite.equiv e
  · intro h
    have := hsp.subsingleton fun q ↦ hs.label_zero hI q j (h q)
    exact e.symm.injective.subsingleton

/-- The total rank of the crossing group, when its labels belong to a finite set of primes. -/
theorem cross_rank (A : Finset F.primeImages) (hA : ∀ q : F.LabelAt r c, q.1.1 ∈ A) (N : ℕ) :
    ∑ j ∈ Finset.range N, Module.finrank (ZMod 2)
      (F.reflectionGroups.R.H (F.lev_mono (huc.trans hcv).le) j) ≤ ∑ S ∈ A, R S := by
  classical
  have := hs.finite_labelAt c
  have := Fintype.ofFinite (F.LabelAt r c)
  calc _ ≤ ∑ j ∈ Finset.range N, ∑ q : F.LabelAt r c, Module.finrank (ZMod 2)
          (F.reflectionGroups.R.H (F.lev_le_piece c (r.geodesic q.1.1) q.1.2) j) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [← (LinearEquiv.ofBijective _ (hs.incl_R hu huc hcv hreg j)).finrank_eq]
        exact (hs.split_R hu huc hcv hreg j).finrank_le fun q ↦ (hs.label_rank hI q).1 j
    _ = ∑ q : F.LabelAt r c, ∑ j ∈ Finset.range N, Module.finrank (ZMod 2)
          (F.reflectionGroups.R.H (F.lev_le_piece c (r.geodesic q.1.1) q.1.2) j) := Finset.sum_comm
    _ ≤ ∑ q : F.LabelAt r c, R q.1.1 := Finset.sum_le_sum fun q _ ↦ (hs.label_rank hI q).2 N
    _ = ∑ S ∈ Finset.univ.image fun q : F.LabelAt r c ↦ q.1.1, R S := by
        rw [Finset.sum_image fun q _ q' _ h ↦ label_ext h]
    _ ≤ _ := Finset.sum_le_sum_of_subset fun S hS ↦ by
        obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hS
        exact hA q

end Labels

end CutData

end FinslerMetric

end RecipLen
