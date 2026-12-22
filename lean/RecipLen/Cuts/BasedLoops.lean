-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Cuts.PathSpace
public import RecipLen.FromBased

/-!
Based loops as closed paths, and the algebra of segments and concatenations.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace RecipLen.FinslerMetric

open Partition Cuts

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {F : FinslerMetric n M} {X : Type} [TopologicalSpace X]

/-! ### Values and identities of segments and concatenations -/

theorem pathExt {c c' : F.PathSp} (h : ∀ u, c.1 u = c'.1 u) : c = c' :=
  Subtype.ext (ContinuousMap.ext h)

theorem aff_zero (a b : Iv) : aff a b 0 = a := by
  apply Subtype.ext; change (1 - (0 : ℝ)) * a + 0 * b = a; ring

theorem aff_one (a b : Iv) : aff a b 1 = b := by
  apply Subtype.ext; change (1 - (1 : ℝ)) * a + 1 * b = b; ring

theorem aff_self (a u : Iv) : aff a a u = a := by
  apply Subtype.ext; change (1 - (u : ℝ)) * a + u * a = a; ring

theorem seg_apply (c : F.PathSp) (a b u : Iv) : (pathSeg c a b).1 u = c.1 (aff a b u) := rfl

@[simp] theorem seg_zero (c : F.PathSp) (a b : Iv) : (pathSeg c a b).1 0 = c.1 a := by
  rw [seg_apply, aff_zero]

@[simp] theorem seg_one (c : F.PathSp) (a b : Iv) : (pathSeg c a b).1 1 = c.1 b := by
  rw [seg_apply, aff_one]

@[simp] theorem conc_zero (c c' : F.PathSp) (h : c.1 1 = c'.1 0) : (conc c c' h).1 0 = c.1 0 := by
  change concC c.1 c'.1 h 0 = _
  rw [concC_left _ _ _ (by norm_num)]
  congr 1; apply Subtype.ext; rw [dbl_coe (by norm_num)]; norm_num

@[simp] theorem conc_one (c c' : F.PathSp) (h : c.1 1 = c'.1 0) : (conc c c' h).1 1 = c'.1 1 := by
  change concC c.1 c'.1 h 1 = _
  rw [concC_right _ _ _ (by norm_num)]
  congr 1; apply Subtype.ext; rw [dbl'_coe (by norm_num)]; norm_num

theorem conc_congr {c c' d d' : F.PathSp} (h : c = d) (h' : c' = d') (e : c.1 1 = c'.1 0)
    (e' : d.1 1 = d'.1 0) : conc c c' e = conc d d' e' := by subst h; subst h'; rfl

theorem seg_full (c : F.PathSp) : pathSeg c 0 1 = c := by
  refine pathExt fun u ↦ ?_
  rw [seg_apply]; congr 1; apply Subtype.ext
  change (1 - (u : ℝ)) * 0 + u * 1 = u; ring

theorem seg_seg (c : F.PathSp) (a b p q : Iv) :
    pathSeg (pathSeg c a b) p q = pathSeg c (aff a b p) (aff a b q) := by
  refine pathExt fun u ↦ ?_
  rw [seg_apply, seg_apply, seg_apply]; congr 1; apply Subtype.ext
  change (1 - ((1 - (u : ℝ)) * p + u * q)) * a + ((1 - (u : ℝ)) * p + u * q) * b =
    (1 - (u : ℝ)) * ((1 - (p : ℝ)) * a + p * b) + u * ((1 - (q : ℝ)) * a + q * b)
  ring

/-- Joining two adjacent segments of the same speed. -/
theorem conc_seg (c : F.PathSp) (a b e : Iv) (h : (b : ℝ) = (a + e) / 2)
    (h' : (pathSeg c a b).1 1 = (pathSeg c b e).1 0) : conc (pathSeg c a b) (pathSeg c b e) h' = pathSeg c a e := by
  refine pathExt fun u ↦ ?_
  change concC _ _ h' u = c.1 (aff a e u)
  rcases le_total (u : ℝ) (1 / 2) with hu | hu
  · rw [concC_left _ _ _ hu]
    change c.1 (aff a b (dbl u)) = _
    congr 1; apply Subtype.ext
    change (1 - (dbl u : ℝ)) * a + (dbl u : ℝ) * b = (1 - (u : ℝ)) * a + u * e
    rw [dbl_coe hu, h]; ring
  · rw [concC_right _ _ _ hu]
    change c.1 (aff b e (dbl' u)) = _
    congr 1; apply Subtype.ext
    change (1 - (dbl' u : ℝ)) * b + (dbl' u : ℝ) * e = (1 - (u : ℝ)) * a + u * e
    rw [dbl'_coe hu, h]; ring

/-- A segment of a concatenation inside the first half. -/
theorem seg_conc_left (c c' : F.PathSp) (h : c.1 1 = c'.1 0) (p q p' q' : Iv)
    (hp : (p : ℝ) = p' / 2) (hq : (q : ℝ) = q' / 2) : pathSeg (conc c c' h) p q = pathSeg c p' q' := by
  refine pathExt fun u ↦ ?_
  change concC c.1 c'.1 h (aff p q u) = c.1 (aff p' q' u)
  have e : (aff p q u : ℝ) = (aff p' q' u : ℝ) / 2 := by
    change (1 - (u : ℝ)) * p + u * q = ((1 - (u : ℝ)) * p' + u * q') / 2
    rw [hp, hq]; ring
  have h1 : (aff p q u : ℝ) ≤ 1 / 2 := by rw [e]; linarith [(aff p' q' u).2.2]
  rw [concC_left _ _ _ h1]
  congr 1; apply Subtype.ext; rw [dbl_coe h1, e]; ring

/-- A segment of a concatenation inside the second half. -/
theorem seg_conc_right (c c' : F.PathSp) (h : c.1 1 = c'.1 0) (p q p' q' : Iv)
    (hp : (p : ℝ) = (1 + p') / 2) (hq : (q : ℝ) = (1 + q') / 2) :
    pathSeg (conc c c' h) p q = pathSeg c' p' q' := by
  refine pathExt fun u ↦ ?_
  change concC c.1 c'.1 h (aff p q u) = c'.1 (aff p' q' u)
  have e : (aff p q u : ℝ) = (1 + (aff p' q' u : ℝ)) / 2 := by
    change (1 - (u : ℝ)) * p + u * q = (1 + ((1 - (u : ℝ)) * p' + u * q')) / 2
    rw [hp, hq]; ring
  have h1 : 1 / 2 ≤ (aff p q u : ℝ) := by rw [e]; linarith [(aff p' q' u).2.1]
  rw [concC_right _ _ _ h1]
  congr 1; apply Subtype.ext; rw [dbl'_coe h1, e]; ring

theorem seg_half_right (c c' : F.PathSp) (h : c.1 1 = c'.1 0) : pathSeg (conc c c' h) half 1 = c' :=
  Subtype.ext (segC_conc_right c.1 c'.1 h)

/-- The constant path. -/
def cst (F : FinslerMetric n M) (x : M) : F.PathSp :=
  ⟨ContinuousMap.const _ x, by
    refine lt_of_le_of_lt (V_le (W := fun _ ↦ 0) fun s t _ _ _ ↦ ?_) (ENNReal.zero_lt_top)
    change 0 + F.dist x x ^ 2 / _ ≤ 0
    rw [F.dist_self']; simp⟩

@[simp] theorem cst_apply (x : M) (u : Iv) : (cst F x).1 u = x := rfl

theorem seg_self (c : F.PathSp) (a : Iv) : pathSeg c a a = cst F (c.1 a) := by
  refine pathExt fun u ↦ ?_
  rw [seg_apply, aff_self]; rfl

/-- The length of a path with four monotone pieces is unchanged. -/
theorem rL_seg_of_le (c : F.PathSp) {a b : Iv} (h : a ≤ b) :
    rL (pathSeg c a b) = F.le' c b - F.le' c a := by
  rw [rL_seg, abs_of_nonneg (sub_nonneg.2 (le'_mono c h))]

/-! ### Based loops and closed paths -/

variable (F) in
/-- The loops based at `o`. -/
abbrev Bl (o : M) : Type := ({γ : F.LoopSpace | γ.1 0 = o} : Set F.LoopSpace)

/-- The projection of the interval to the circle. -/
def quo : C(Iv, ParamCircle) :=
  ⟨fun u ↦ ((u : ℝ) : ParamCircle), (AddCircle.continuous_mk' 1).comp continuous_subtype_val⟩

theorem quo_surj : Function.Surjective quo := by
  intro x
  have h := (AddCircle.equivIco (1 : ℝ) 0 x).2
  exact ⟨⟨(AddCircle.equivIco (1 : ℝ) 0 x : ℝ), h.1, by simpa using h.2.le⟩, AddCircle.coe_equivIco⟩

theorem quo_zero : quo 0 = 0 := by change ((0 : ℝ) : ParamCircle) = 0; simp

theorem quo_one : quo 1 = 0 := by change ((1 : ℝ) : ParamCircle) = 0; simp

theorem V_congr {c c' : ℝ → ℝ → ℝ≥0∞} {a b : ℝ} (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → c x y = c' x y) :
    V c a b = V c' a b :=
  le_antisymm (V_le_V fun x y hx hxy hy ↦ (h x y hx hxy hy).le.trans (le_V hxy))
    (V_le_V fun x y hx hxy hy ↦ (h x y hx hxy hy).ge.trans (le_V hxy))

theorem ext_quo (γ : C(ParamCircle, M)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ext (γ.comp quo) t = curve γ t := by rw [ext_of_mem _ ht]; rfl

theorem pE_quo (γ : C(ParamCircle, M)) : F.pathE (γ.comp quo) = F.energy γ := by
  rw [F.energy_eq_V]
  exact V_congr fun x y hx hxy hy ↦ by
    rw [ce, ce, ext_quo γ ⟨hx, hxy.trans hy⟩, ext_quo γ ⟨hx.trans hxy, hy⟩]

theorem pL_quo (γ : C(ParamCircle, M)) : F.pL (γ.comp quo) = F.length γ := by
  rw [F.length_eq_V]
  exact V_congr fun x y hx hxy hy ↦ by
    rw [cd, cd, ext_quo γ ⟨hx, hxy.trans hy⟩, ext_quo γ ⟨hx.trans hxy, hy⟩]

variable {o : M}

/-- A based loop as a path. -/
def toPathSp (γ : F.Bl o) : F.PathSp := ⟨γ.1.1.comp quo, by rw [pE_quo]; exact γ.1.2⟩

@[simp] theorem toP_zero (γ : F.Bl o) : (toPathSp γ).1 0 = o := by
  change γ.1.1 (quo 0) = o; rw [quo_zero]; exact γ.2

@[simp] theorem toP_one (γ : F.Bl o) : (toPathSp γ).1 1 = o := by
  change γ.1.1 (quo 1) = o; rw [quo_one]; exact γ.2

theorem continuous_toP : Continuous (toPathSp : F.Bl o → F.PathSp) := by
  have h0 : Continuous fun γ : F.Bl o ↦ γ.1.1 := F.continuous_val.comp continuous_subtype_val
  refine continuous_toPathSp ((ContinuousMap.continuous_precomp quo).comp h0) ?_
  have h1 : ∀ γ : F.Bl o, F.pathE (toPathSp γ).1 = F.energy γ.1.1 := fun γ ↦ pE_quo _
  simp only [h1]
  exact F.continuous_energy.comp continuous_subtype_val

theorem rL_toP (γ : F.Bl o) : rL (toPathSp γ) = F.realLength γ.1 := by
  change (F.pL (γ.1.1.comp quo)).toReal = _
  rw [pL_quo]; rfl

theorem toP_injective : Function.Injective (toPathSp : F.Bl o → F.PathSp) := by
  intro γ γ' h
  apply Subtype.ext; apply Subtype.ext
  ext x
  obtain ⟨u, rfl⟩ := quo_surj x
  exact congrArg (fun c : F.PathSp ↦ c.1 u) h

/-- The value at a point of the circle of the loop given by a closed path. -/
def circFun (c : C(Iv, M)) (x : ParamCircle) : M :=
  c ⟨(AddCircle.equivIco (1 : ℝ) 0 x : ℝ), (AddCircle.equivIco (1 : ℝ) 0 x).2.1, by
    simpa using (AddCircle.equivIco (1 : ℝ) 0 x).2.2.le⟩

theorem circFun_quo (c : C(Iv, M)) (h : c 0 = c 1) (u : Iv) : circFun c (quo u) = c u := by
  rcases u.2.2.eq_or_lt with hu | hu
  · obtain rfl : u = 1 := Subtype.ext hu
    rw [quo_one, ← h]
    unfold circFun
    congr 1; apply Subtype.ext
    change (AddCircle.equivIco (1 : ℝ) 0 0 : ℝ) = 0
    rw [show (0 : ParamCircle) = ((0 : ℝ) : ParamCircle) by simp,
      AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := 0) (x := 0) (by simp)]
  · unfold circFun
    congr 1; apply Subtype.ext
    change (AddCircle.equivIco (1 : ℝ) 0 ((u : ℝ) : ParamCircle) : ℝ) = u
    rw [AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := 0) (x := u) (by simp [u.2.1, hu])]

theorem continuous_circFun {c : X → C(Iv, M)} (hc : Continuous c) (h : ∀ x, c x 0 = c x 1) :
    Continuous fun p : X × ParamCircle ↦ circFun (c p.1) p.2 := by
  have hprop : IsProperMap (Prod.map (id : X → X) quo) :=
    (Homeomorph.refl _).isProperMap.prodMap quo.continuous.isProperMap
  have hquot := hprop.isClosedMap.isQuotientMap hprop.continuous
    (Function.surjective_id.prodMap quo_surj)
  rw [hquot.continuous_iff]
  have : (fun p : X × ParamCircle ↦ circFun (c p.1) p.2) ∘ Prod.map id quo =
      fun p ↦ c p.1 p.2 := by
    funext p
    exact circFun_quo _ (h p.1) p.2
  rw [this]
  exact (hc.comp continuous_fst).eval continuous_snd

/-- The loop given by a closed path. -/
def circC (c : C(Iv, M)) (h : c 0 = c 1) : C(ParamCircle, M) :=
  ⟨circFun c, (continuous_circFun (X := Unit) (c := fun _ ↦ c) continuous_const fun _ ↦ h).comp
    (Continuous.prodMk_right ())⟩

theorem circC_quo (c : C(Iv, M)) (h : c 0 = c 1) : (circC c h).comp quo = c := by
  ext u; exact circFun_quo c h u

/-- A closed path as a based loop. -/
def ofP (c : F.PathSp) (h0 : c.1 0 = o) (h1 : c.1 1 = o) : F.Bl o :=
  ⟨⟨circC c.1 (h0.trans h1.symm), by rw [← pE_quo, circC_quo]; exact c.2⟩, by
    change circFun c.1 0 = o
    rw [← quo_zero, circFun_quo c.1 (h0.trans h1.symm), h0]⟩

@[simp] theorem toP_ofP (c : F.PathSp) (h0 : c.1 0 = o) (h1 : c.1 1 = o) : toPathSp (ofP c h0 h1) = c :=
  Subtype.ext (circC_quo c.1 (h0.trans h1.symm))

theorem ofP_toP (γ : F.Bl o) : ofP (toPathSp γ) (toP_zero γ) (toP_one γ) = γ :=
  toP_injective (toP_ofP _ _ _)

theorem ofP_congr {c c' : F.PathSp} (h : c = c') (h0 : c.1 0 = o) (h1 : c.1 1 = o)
    (h0' : c'.1 0 = o) (h1' : c'.1 1 = o) : ofP c h0 h1 = ofP c' h0' h1' := by subst h; rfl

theorem continuous_ofP {c : X → F.PathSp} (hc : Continuous c) (h0 : ∀ x, (c x).1 0 = o)
    (h1 : ∀ x, (c x).1 1 = o) : Continuous fun x ↦ (ofP (c x) (h0 x) (h1 x) : F.Bl o) := by
  have h2 : ∀ x, F.energy (circC (c x).1 ((h0 x).trans (h1 x).symm)) = F.pathE (c x).1 := fun x ↦ by
    rw [← pE_quo, circC_quo]
  have k1 : Continuous fun x ↦ circC (c x).1 ((h0 x).trans (h1 x).symm) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_circFun (F.continuous_pathVal.comp hc) fun x ↦ (h0 x).trans (h1 x).symm
  have k2 : Continuous fun x ↦ F.energy (circC (c x).1 ((h0 x).trans (h1 x).symm)) :=
    (F.continuous_pathE.comp hc).congr fun x ↦ (h2 x).symm
  have k3 : Continuous fun x ↦ (ofP (c x) (h0 x) (h1 x) : F.Bl o).1 :=
    continuous_induced_rng.2 (k1.prodMk k2)
  exact k3.subtype_mk _

/-- The length of a based loop. -/
def bL (γ : F.Bl o) : ℝ := F.realLength γ.1

theorem bL_ofP (c : F.PathSp) (h0 : c.1 0 = o) (h1 : c.1 1 = o) :
    bL (ofP c h0 h1 : F.Bl o) = rL c := by
  rw [bL, ← rL_toP, toP_ofP]

theorem bL_nonneg (γ : F.Bl o) : 0 ≤ bL γ := ENNReal.toReal_nonneg

theorem continuous_bL (hd : F.DistInducesTopology) : Continuous (bL : F.Bl o → ℝ) := by
  have h := (F.continuous_ll_one hd).comp (continuous_subtype_val (p := fun γ : F.LoopSpace ↦
    γ ∈ {γ : F.LoopSpace | γ.1 0 = o}))
  refine h.congr fun γ ↦ ?_
  change (V (cd F.dist (curve γ.1.1)) 0 1).toReal = (F.length γ.1.1).toReal
  rw [F.length_eq_V]

end RecipLen.FinslerMetric
