-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Cuts.Instance

/-!
The paths of finite energy which end at `o`, with the initial point: the weak homotopy lifting
property, and the trivialization near `o` by short geodesics.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace RecipLen.FinslerMetric

open Partition Cuts

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {F : FinslerMetric n M} (hd : F.DistInducesTopology)
  (sg : ShortChords F) {o : M}

variable (F) in
/-- The paths which end at `o`. -/
abbrev Pe (o : M) : Type := {c : F.PathSp // c.1 1 = o}

variable (F) in
/-- The initial point. -/
def ini (o : M) : C(F.Pe o, M) :=
  ⟨fun c ↦ c.1.1 0, (F.continuous_pathVal.comp continuous_subtype_val).eval continuous_const⟩

/-! ### The lifting property -/

section Lifting

/-- The time `1/2 - s`, cut off at `0`. -/
def dn (s : Iv) : Iv := ⟨max 0 (1 / 2 - (s : ℝ)), le_max_left _ _, by
  have := s.2.1
  exact max_le zero_le_one (by linarith)⟩

theorem continuous_dn : Continuous dn := by unfold dn; fun_prop

theorem dn_of_le {s : Iv} (h : 1 / 2 ≤ (s : ℝ)) : dn s = 0 :=
  Subtype.ext (max_eq_left (by linarith))

theorem dn_le (s : Iv) : (dn s : ℝ) ≤ 1 / 2 := max_le (by norm_num) (by linarith [s.2.1])

theorem dn_zero : dn 0 = half := Subtype.ext (by
  change max (0 : ℝ) (1 / 2 - 0) = 1 / 2; norm_num)

variable {Q : Type} [TopologicalSpace Q]

include hd sg in
/-- One step of the lifting: the end of the homotopy moves over a short distance. -/
theorem lift_step (f : C(Q, F.Pe o)) (a b : C(Q × Iv, M)) (hab : ∀ y, F.dist (b y) (a y) <
    ENNReal.ofReal sg.ρ) (hs : ∀ x (s : Iv), (s : ℝ) ≤ 1 / 2 → b (x, s) = a (x, s))
    (K : C(Q × Iv, F.Pe o)) (hK0 : ∀ x, K (x, 0) = f x) (hK : ∀ y, ini F o (K y) = a y) :
    ∃ K' : C(Q × Iv, F.Pe o), (∀ x, K' (x, 0) = f x) ∧ ∀ y, ini F o (K' y) = b y := by
  let C : Q × Iv → F.PathSp := fun y ↦ conc (sg.ch (b y) (a y) (hab y)) (K y).1
    ((sg.ch_one _ _ _).trans (hK y).symm)
  have hC : Continuous C := continuous_conc (sg.continuous_ch b.continuous a.continuous hab)
    (continuous_subtype_val.comp K.continuous) _
  have hC1 : ∀ y, (C y).1 1 = o := fun y ↦ (conc_one _ _ _).trans (K y).2
  refine ⟨⟨fun y ↦ ⟨pathSeg (C y) (dn y.2) 1, (seg_one _ _ _).trans (hC1 y)⟩,
    (continuous_seg hd hC (continuous_dn.comp continuous_snd) continuous_const).subtype_mk _⟩,
    fun x ↦ ?_, fun y ↦ ?_⟩
  · apply Subtype.ext
    change pathSeg (C (x, 0)) (dn 0) 1 = _
    rw [dn_zero, ← hK0]
    exact seg_half_right (sg.ch _ _ (hab (x, 0))) (K (x, 0)).1 ((sg.ch_one _ _ _).trans (hK (x, 0)).symm)
  · change (pathSeg (C y) (dn y.2) 1).1 0 = b y
    rw [seg_zero]
    rcases le_total (1 / 2 : ℝ) y.2 with h | h
    · rw [dn_of_le h]
      exact (conc_zero _ _ _).trans (sg.ch_zero _ _ _)
    · have hle := dn_le y.2
      refine (concC_left (sg.ch _ _ (hab y)).1 (K y).1.1
        ((sg.ch_one _ _ _).trans (hK y).symm) hle).trans ?_
      exact sg.const _ (hs y.1 y.2 h) _

include hd sg in
/-- **The initial point has the weak homotopy lifting property.** -/
theorem ini_fibration : HasWeakLifting (ini F o) := by
  intro d f H hH
  -- a uniform size of the steps
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℕ, 0 < m ∧ ∀ x (s s' : Iv), |(s : ℝ) - s'| ≤ 1 / m →
      F.dist (H (x, s)) (H (x, s')) < ENNReal.ofReal sg.ρ := by
    let g : (Fin d → Iv) × Iv × Iv → ℝ≥0∞ := fun z ↦ F.dist (H (z.1, z.2.1)) (H (z.1, z.2.2))
    have hg : Continuous g := (F.continuous_dist' hd).comp
      ((H.continuous.comp (by fun_prop)).prodMk (H.continuous.comp (by fun_prop)))
    have hO : IsOpen {z | g z < ENNReal.ofReal sg.ρ} := isOpen_lt hg continuous_const
    let dg : (Fin d → Iv) × Iv → (Fin d → Iv) × Iv × Iv := fun z ↦ (z.1, z.2, z.2)
    have hdg : IsCompact (Set.range dg) := isCompact_range (by fun_prop)
    obtain ⟨ε, hε, hsub⟩ := hdg.exists_thickening_subset_open hO (by
      rintro _ ⟨z, rfl⟩
      change F.dist _ _ < _
      rw [F.dist_self']; simpa using sg.ρ_pos)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    refine ⟨m + 1, m.succ_pos, fun x s s' hs ↦ ?_⟩
    have h1 : (x, s, s') ∈ Metric.thickening ε (Set.range dg) := by
      refine Metric.mem_thickening_iff.2 ⟨(x, s, s), ⟨(x, s), rfl⟩, ?_⟩
      rw [Prod.dist_eq, Prod.dist_eq, _root_.dist_self, _root_.dist_self, _root_.dist_comm]
      have h2 : Dist.dist s s' < ε := by
        rw [Subtype.dist_eq, Real.dist_eq]
        push_cast at hs
        exact hs.trans_lt hm
      simpa using h2
    exact hsub h1
  have hm0' : (0 : ℝ) < m := by exact_mod_cast hm0
  -- lifting up to the time `i / m`
  let cl : ℕ → Iv → Iv := fun i s ↦ ⟨min (s : ℝ) (i / m), le_min s.2.1 (by positivity),
    (min_le_left _ _).trans s.2.2⟩
  have hcl : ∀ i, Continuous (cl i) := fun i ↦ by
    change Continuous fun s : Iv ↦ (⟨min (s : ℝ) (i / m), _⟩ : Iv)
    exact (continuous_subtype_val.min continuous_const).subtype_mk _
  have key : ∀ i : ℕ, ∃ K : C((Fin d → Iv) × Iv, F.Pe o), (∀ x, K (x, 0) = f x) ∧
      ∀ y, ini F o (K y) = H (y.1, cl i y.2) := by
    intro i
    induction i with
    | zero =>
      refine ⟨f.comp ContinuousMap.fst, fun x ↦ rfl, fun y ↦ ?_⟩
      refine (hH y.1 _ ?_).symm
      change min ((y.2 : Iv) : ℝ) ((0 : ℕ) / m) ≤ 1 / 2
      refine (min_le_right _ _).trans ?_
      norm_num
    | succ i ih =>
      obtain ⟨K, hK0, hK⟩ := ih
      refine lift_step hd sg f ⟨fun y ↦ H (y.1, cl i y.2), H.continuous.comp
          (continuous_fst.prodMk ((hcl i).comp continuous_snd))⟩
        ⟨fun y ↦ H (y.1, cl (i + 1) y.2), H.continuous.comp
          (continuous_fst.prodMk ((hcl (i + 1)).comp continuous_snd))⟩
        (fun y ↦ hm _ _ _ ?_) (fun x s hs ↦ ?_) K hK0 hK
      · change |min ((y.2 : Iv) : ℝ) (((i + 1 : ℕ) : ℝ) / m) - min ((y.2 : Iv) : ℝ) ((i : ℝ) / m)| ≤ _
        refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
        rw [sub_self, abs_zero]
        refine max_le (by positivity) ?_
        rw [← sub_div, Nat.cast_succ, add_sub_cancel_left, abs_of_nonneg (by positivity)]
      · have h1 : ∀ i, ((cl i s : Iv) : ℝ) ≤ 1 / 2 := fun i ↦ (min_le_left _ _).trans hs
        change H (x, cl (i + 1) s) = H (x, cl i s)
        rw [hH x _ (h1 _), hH x _ (h1 _)]
  obtain ⟨K, hK0, hK⟩ := key m
  refine ⟨K, hK0, fun y ↦ ?_⟩
  rw [hK]
  have : cl m y.2 = y.2 := Subtype.ext (by
    change min ((y.2 : Iv) : ℝ) ((m : ℝ) / m) = _
    rw [div_self hm0'.ne', min_eq_left y.2.2.2])
  rw [this]

end Lifting

/-! ### The trivialization near `o` -/

section Triv

variable {V₀ : Set (M × M)} (hV : V₀ ⊆ closePairs sg) (hoo : (o, o) ∉ V₀)

/-- The path `(o # [o, ξ(0)]) # ξ`. -/
def kP (ξ : {ξ : F.Pe o | (o, ini F o ξ) ∈ V₀}) : F.PathSp :=
  conc (conc (cst F o) (sg.ch o (ξ.1.1.1 0) (hV ξ.2)) (sg.ch_zero _ _ _).symm) ξ.1.1
    ((conc_one _ _ _).trans (sg.ch_one _ _ _))

theorem kP_zero (ξ : {ξ : F.Pe o | (o, ini F o ξ) ∈ V₀}) : (kP sg hV ξ).1 0 = o :=
  (conc_zero _ _ _).trans (conc_zero _ _ _)
theorem kP_one (ξ : {ξ : F.Pe o | (o, ini F o ξ) ∈ V₀}) : (kP sg hV ξ).1 1 = o :=
  (conc_one _ _ _).trans ξ.1.2

theorem continuous_kP :
    Continuous fun ξ : {ξ : F.Pe o | (o, ini F o ξ) ∈ V₀} ↦ kP sg hV ξ := by
  have c1 : Continuous fun ξ : {ξ : F.Pe o | (o, ini F o ξ) ∈ V₀} ↦ ξ.1.1 := by fun_prop
  exact continuous_conc (continuous_conc continuous_const (sg.continuous_ch continuous_const
    ((F.continuous_pathVal.comp c1).eval continuous_const) _) _) c1 _

/-- The time `x / 16`. -/
def sx (x : ℕ) (h : x ≤ 16) : Iv := ⟨(x : ℝ) / 16, by positivity, by
  have : (x : ℝ) ≤ 16 := by exact_mod_cast h
  linarith⟩

/-- The start of the path `[o, ξ(0)]`, its end, and `ξ` as segments of `kP ξ`. -/
theorem kP_seg_right (ξ : {ξ : F.Pe o | (o, ini F o ξ) ∈ V₀}) :
    pathSeg (kP sg hV ξ) (sx 8 (by norm_num)) 1 = ξ.1.1 := by
  rw [kP, seg_conc_right _ _ _ _ _ 0 1
    (by change ((8 : ℕ) : ℝ) / 16 = (1 + 0) / 2; norm_num)
    (by change (1 : ℝ) = (1 + 1) / 2; norm_num), seg_full]

theorem kP_seg_mid (ξ : {ξ : F.Pe o | (o, ini F o ξ) ∈ V₀}) (p q p' q' : Iv)
    (hp : (p : ℝ) = (1 + p') / 4) (hq : (q : ℝ) = (1 + q') / 4) :
    pathSeg (kP sg hV ξ) p q = pathSeg (sg.ch o (ξ.1.1.1 0) (hV ξ.2)) p' q' := by
  have m1 : (1 + (p' : ℝ)) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [p'.2.1], by linarith [p'.2.2]⟩
  have m2 : (1 + (q' : ℝ)) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [q'.2.1], by linarith [q'.2.2]⟩
  refine (seg_conc_left (conc (cst F o) (sg.ch o (ξ.1.1.1 0) (hV ξ.2)) (sg.ch_zero _ _ _).symm)
    ξ.1.1 ((conc_one _ _ _).trans (sg.ch_one _ _ _)) p q ⟨_, m1⟩ ⟨_, m2⟩ (by rw [hp]; ring)
    (by rw [hq]; ring)).trans ?_
  exact seg_conc_right (cst F o) (sg.ch o (ξ.1.1.1 0) (hV ξ.2)) (sg.ch_zero _ _ _).symm _ _ p' q'
    rfl rfl

/-- The path `[w, o] # g`. -/
def tP (x : {w : M | (o, w) ∈ V₀} × F.Bl o) : F.PathSp :=
  conc (sg.ch x.1.1 o (sg.dist_symm (hV x.1.2))) (toPathSp x.2) (by simp)

theorem tP_one (x : {w : M | (o, w) ∈ V₀} × F.Bl o) : (tP sg hV x).1 1 = o := by simp [tP]
theorem tP_zero (x : {w : M | (o, w) ∈ V₀} × F.Bl o) : (tP sg hV x).1 0 = x.1.1 := by simp [tP]

/-- The three times of the homotopy. -/
def q₁ (s : Iv) : Iv := aff (sx 4 (by norm_num)) (sx 12 (by norm_num)) s
def q₂ (s : Iv) : Iv := aff (sx 4 (by norm_num)) (sx 13 (by norm_num)) s
def q₃ (s : Iv) : Iv := aff (sx 8 (by norm_num)) (sx 14 (by norm_num)) s

/-- The homotopy from `[w, o] # ((o # [o, w]) # ξ)` to `ξ`, by contraction of the detour. -/
def hP (c : F.PathSp) (s : Iv) : F.PathSp :=
  conc (pathSeg c (sx 8 (by norm_num)) (q₁ s)) (conc (conc (pathSeg c (q₁ s) (q₂ s)) (pathSeg c (q₂ s) (q₃ s))
    (by simp)) (pathSeg c (q₃ s) 1) (by simp)) (by simp)

theorem hP_zero (c : F.PathSp) (s : Iv) : (hP c s).1 0 = c.1 (sx 8 (by norm_num)) := by simp [hP]
theorem hP_one (c : F.PathSp) (s : Iv) : (hP c s).1 1 = c.1 1 := by simp [hP]

theorem hP_end (c : F.PathSp) : hP c 1 = pathSeg c (sx 8 (by norm_num)) 1 := by
  have e1 : q₁ 1 = sx 12 (by norm_num) := aff_one _ _
  have e2 : q₂ 1 = sx 13 (by norm_num) := aff_one _ _
  have e3 : q₃ 1 = sx 14 (by norm_num) := aff_one _ _
  have h1 := conc_seg c (sx 12 (by norm_num)) (sx 13 (by norm_num)) (sx 14 (by norm_num))
    (by change ((13 : ℕ) : ℝ) / 16 = (((12 : ℕ) : ℝ) / 16 + ((14 : ℕ) : ℝ) / 16) / 2; norm_num)
    (by simp)
  have h2 := conc_seg c (sx 12 (by norm_num)) (sx 14 (by norm_num)) 1
    (by change ((14 : ℕ) : ℝ) / 16 = (((12 : ℕ) : ℝ) / 16 + 1) / 2; norm_num) (by simp)
  have h3 := conc_seg c (sx 8 (by norm_num)) (sx 12 (by norm_num)) 1
    (by change ((12 : ℕ) : ℝ) / 16 = (((8 : ℕ) : ℝ) / 16 + 1) / 2; norm_num) (by simp)
  refine Eq.trans ?_ h3
  refine conc_congr (by rw [e1]) (Eq.trans ?_ h2) _ _
  refine conc_congr (Eq.trans ?_ h1) (by rw [e3]) _ _
  exact conc_congr (by rw [e1, e2]) (by rw [e2, e3]) _ _

theorem hP_start (ξ : {ξ : F.Pe o | (o, ini F o ξ) ∈ V₀})
    (g : F.Bl o) (hg : toPathSp g = kP sg hV ξ) :
    hP (kP sg hV ξ) 0 = tP sg hV (⟨ini F o ξ.1, ξ.2⟩, g) := by
  have e1 : q₁ 0 = sx 4 (by norm_num) := aff_zero _ _
  have e2 : q₂ 0 = sx 4 (by norm_num) := aff_zero _ _
  have e3 : q₃ 0 = sx 8 (by norm_num) := aff_zero _ _
  have r4 : ((sx 4 (by norm_num) : Iv) : ℝ) = (1 + ((0 : Iv) : ℝ)) / 4 := by
    change ((4 : ℕ) : ℝ) / 16 = (1 + 0) / 4; norm_num
  have r8 : ((sx 8 (by norm_num) : Iv) : ℝ) = (1 + ((1 : Iv) : ℝ)) / 4 := by
    change ((8 : ℕ) : ℝ) / 16 = (1 + 1) / 4; norm_num
  refine conc_congr ?_ (Eq.trans ?_ hg.symm) _ _
  · rw [e1, kP_seg_mid sg hV ξ _ _ 1 0 r8 r4]
    refine pathExt fun u ↦ ?_
    refine Eq.trans ?_ (sg.symm ⟨(ini F o ξ.1, o), sg.dist_symm (hV ξ.2)⟩
      ⟨(o, ini F o ξ.1), hV ξ.2⟩ rfl rfl u).symm
    rw [seg_apply]
    congr 1; apply Subtype.ext
    change (1 - (u : ℝ)) * 1 + u * 0 = 1 - u; ring
  · refine conc_congr (conc_congr ?_ ?_ _ _) ?_ _ _
    · rw [e1, e2, kP_seg_mid sg hV ξ _ _ 0 0 r4 r4, seg_self]
      exact congrArg (cst F) (sg.ch_zero _ _ _)
    · rw [e2, e3, kP_seg_mid sg hV ξ _ _ 0 1 r4 r8, seg_full]
    · rw [e3, kP_seg_right]

/-- **The path space of the based loops**, with its trivialization near `o`. -/
def pathGeometry : PathGeometry (cutGeometry hd sg hV hoo) (oneL F o) where
  P := F.Pe o
  π := ini F o
  fib := ini_fibration hd sg
  j := ⟨fun g ↦ ⟨toPathSp g, toP_one g⟩, continuous_toP.subtype_mk _⟩
  π_j := toP_zero
  jinv := ⟨fun x ↦ ofP x.1.1 x.2 x.1.2,
    continuous_ofP (continuous_subtype_val.comp continuous_subtype_val) _ _⟩
  j_jinv := fun x ↦ Subtype.ext (toP_ofP x.1.1 x.2 x.1.2)
  jinv_j := fun g ↦ ofP_toP g
  F := ⟨fun x ↦ ⟨pathSeg (toPathSp x.1) x.2 1, (seg_one _ _ _).trans (toP_one x.1)⟩,
    (continuous_seg hd (continuous_toP.comp continuous_fst) continuous_snd
      continuous_const).subtype_mk _⟩
  π_F := fun x ↦ seg_zero (toPathSp x.1) x.2 1
  F_zero := fun g ↦ Subtype.ext (seg_full _)
  F_one := fun g ↦ Subtype.ext ((seg_self _ _).trans (by
    rw [toP_one]; exact toP_oneL.symm))
  T := ⟨fun ξ ↦ ofP (kP sg hV ξ) (kP_zero sg hV ξ) (kP_one sg hV ξ),
    continuous_ofP (continuous_kP sg hV) _ _⟩
  T_F := fun x h ↦ by
    apply toP_injective
    refine (toP_loopA sg _ _ _ _ (close sg hV (inR 0 (.inl rfl) x))).trans (Eq.trans ?_
      (toP_ofP (kP sg hV ⟨_, h⟩) (kP_zero sg hV _) (kP_one sg hV _)).symm)
    refine conc_congr (conc_congr ?_ (sg.ch_congr ?_ ?_ _ _) _ _) rfl _ _
    · change pathSeg (toPathSp (oneL F o)) 0 0 = cst F o
      rw [seg_self, toP_zero]
    · exact toP_zero _
    · exact (seg_zero _ _ _).symm
  T' := ⟨fun x ↦ ⟨tP sg hV x, tP_one sg hV x⟩, (continuous_conc (sg.continuous_ch
    (by fun_prop) continuous_const _) (continuous_toP.comp continuous_snd) _).subtype_mk _⟩
  π_T' := fun x ↦ tP_zero sg hV x
  Λ := ⟨fun y ↦ ⟨hP (kP sg hV y.1) y.2, (hP_one _ _).trans (kP_one sg hV y.1)⟩, by
    have c1 : Continuous fun y : {ξ : F.Pe o | (o, ini F o ξ) ∈ V₀} × Iv ↦ kP sg hV y.1 :=
      (continuous_kP sg hV).comp continuous_fst
    have d1 : Continuous fun y : {ξ : F.Pe o | (o, ini F o ξ) ∈ V₀} × Iv ↦ q₁ y.2 :=
      continuous_aff.comp (continuous_const.prodMk (continuous_const.prodMk continuous_snd))
    have d2 : Continuous fun y : {ξ : F.Pe o | (o, ini F o ξ) ∈ V₀} × Iv ↦ q₂ y.2 :=
      continuous_aff.comp (continuous_const.prodMk (continuous_const.prodMk continuous_snd))
    have d3 : Continuous fun y : {ξ : F.Pe o | (o, ini F o ξ) ∈ V₀} × Iv ↦ q₃ y.2 :=
      continuous_aff.comp (continuous_const.prodMk (continuous_const.prodMk continuous_snd))
    exact (continuous_conc (continuous_seg hd c1 continuous_const d1) (continuous_conc
      (continuous_conc (continuous_seg hd c1 d1 d2) (continuous_seg hd c1 d2 d3) _)
      (continuous_seg hd c1 d3 continuous_const) _) _).subtype_mk _⟩
  Λ_zero := fun ξ ↦ Subtype.ext (hP_start sg hV ξ _
    (toP_ofP (kP sg hV ξ) (kP_zero sg hV ξ) (kP_one sg hV ξ)))
  Λ_one := fun ξ ↦ Subtype.ext ((hP_end _).trans (kP_seg_right sg hV ξ))
  π_Λ := fun ξ s ↦ (hP_zero _ _).trans (by
    have := congrArg (fun c : F.PathSp ↦ c.1 0) (kP_seg_right sg hV ξ)
    exact (seg_zero _ _ _).symm.trans this)

end Triv

end RecipLen.FinslerMetric
