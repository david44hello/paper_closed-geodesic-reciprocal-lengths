-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Cuts.Geometry

/-!
The based loops of a Finsler manifold have the geometric data of the two cuts.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace RecipLen.FinslerMetric

open Partition Cuts

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {F : FinslerMetric n M} (hd : F.DistInducesTopology)
  (sg : ShortChords F) {o : M}

/-! ### The two loops -/

section Loops

variable (γ η : F.Bl o) (s h : Iv)
  (hc : F.dist ((toPathSp γ).1 s) ((toPathSp η).1 h) < ENNReal.ofReal sg.ρ)

theorem pathA_zero : (pathA sg γ η s h hc).1 0 = o := by simp [pathA]
theorem pathA_one : (pathA sg γ η s h hc).1 1 = o := by simp [pathA]
theorem pathK_zero : (pathK sg γ η s h hc).1 0 = o := by simp [pathK]
theorem pathK_one : (pathK sg γ η s h hc).1 1 = o := by simp [pathK]

/-- The tested loop. -/
def loopA : F.Bl o := ofP (pathA sg γ η s h hc) (pathA_zero sg γ η s h hc) (pathA_one sg γ η s h hc)

/-- The retained path after the change of parameter with the parameter `l`. -/
def pathB (l : Iv) : F.PathSp := four (pathK sg γ η s h hc) 0 (n₁ l) (n₂ l) (n₃ l) 1

theorem pathB_zero (l : Iv) : (pathB sg γ η s h hc l).1 0 = o :=
  (four_zero _ _ _ _ _ _).trans (pathK_zero sg γ η s h hc)
theorem pathB_one (l : Iv) : (pathB sg γ η s h hc l).1 1 = o :=
  (four_one _ _ _ _ _ _).trans (pathK_one sg γ η s h hc)

/-- The retained loop. -/
def loopB (l : Iv) : F.Bl o :=
  ofP (pathB sg γ η s h hc l) (pathB_zero sg γ η s h hc l) (pathB_one sg γ η s h hc l)

theorem toP_loopA : toPathSp (loopA sg γ η s h hc) = pathA sg γ η s h hc :=
  toP_ofP _ (pathA_zero sg γ η s h hc) (pathA_one sg γ η s h hc)

theorem toP_loopB (l : Iv) : toPathSp (loopB sg γ η s h hc l) = pathB sg γ η s h hc l :=
  toP_ofP _ (pathB_zero sg γ η s h hc l) (pathB_one sg γ η s h hc l)

/-- The two lengths together. -/
theorem len_loops (l : Iv) :
    bL (loopA sg γ η s h hc) + bL (loopB sg γ η s h hc l) ≤ bL η + bL γ + 2 * sg.ρ := by
  have a1 : bL (loopA sg γ η s h hc) = rL (pathA sg γ η s h hc) :=
    bL_ofP _ (pathA_zero sg γ η s h hc) (pathA_one sg γ η s h hc)
  have a2 : bL (loopB sg γ η s h hc l) = rL (pathK sg γ η s h hc) :=
    (bL_ofP _ (pathB_zero sg γ η s h hc l) (pathB_one sg γ η s h hc l)).trans
      (rL_four _ (n₁_le l) (n₂_le l))
  have b1 := sg.rL_ch _ _ hc
  have b2 := sg.rL_ch _ _ (sg.dist_symm hc)
  have c1 : bL γ = F.le' (toPathSp γ) 1 := (rL_toP γ).symm
  have c2 : bL η = F.le' (toPathSp η) 1 := (rL_toP η).symm
  rw [a1, a2, pathA, pathK, rL_conc, rL_conc, rL_conc, rL_conc, rL_seg_of_le _ (show 0 ≤ s from s.2.1),
    rL_seg_of_le _ (show h ≤ 1 from h.2.2), rL_seg_of_le _ (show 0 ≤ h from h.2.1),
    rL_seg_of_le _ (show s ≤ 1 from s.2.2), c1, c2]
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one, le'_zero]
  linarith

variable {γ η s h}

theorem pathA_congr {γ' η' : F.Bl o} {s' h' : Iv}
    (hc' : F.dist ((toPathSp γ').1 s') ((toPathSp η').1 h') < ENNReal.ofReal sg.ρ)
    (e1 : pathSeg (toPathSp γ) 0 s = pathSeg (toPathSp γ') 0 s') (e2 : pathSeg (toPathSp η) h 1 = pathSeg (toPathSp η') h' 1) :
    pathA sg γ η s h hc = pathA sg γ' η' s' h' hc' := by
  have x1 : (toPathSp γ).1 s = (toPathSp γ').1 s' := by
    have := congrArg (fun c : F.PathSp ↦ c.1 1) e1
    simpa using this
  have x2 : (toPathSp η).1 h = (toPathSp η').1 h' := by
    have := congrArg (fun c : F.PathSp ↦ c.1 0) e2
    simpa using this
  exact conc_congr (conc_congr e1 (sg.ch_congr x1 x2 _ _) _ _) e2 _ _

theorem pathK_congr {γ' η' : F.Bl o} {s' h' : Iv}
    (hc' : F.dist ((toPathSp γ').1 s') ((toPathSp η').1 h') < ENNReal.ofReal sg.ρ)
    (e1 : pathSeg (toPathSp γ) s 1 = pathSeg (toPathSp γ') s' 1) (e2 : pathSeg (toPathSp η) 0 h = pathSeg (toPathSp η') 0 h') :
    pathK sg γ η s h hc = pathK sg γ' η' s' h' hc' := by
  have x1 : (toPathSp γ).1 s = (toPathSp γ').1 s' := by
    have := congrArg (fun c : F.PathSp ↦ c.1 0) e1
    simpa using this
  have x2 : (toPathSp η).1 h = (toPathSp η').1 h' := by
    have := congrArg (fun c : F.PathSp ↦ c.1 1) e2
    simpa using this
  exact conc_congr (conc_congr e2 (sg.ch_congr x2 x1 _ _) _ _) e1 _ _

theorem loopA_congr {γ' η' : F.Bl o} {s' h' : Iv}
    (hc' : F.dist ((toPathSp γ').1 s') ((toPathSp η').1 h') < ENNReal.ofReal sg.ρ)
    (e1 : pathSeg (toPathSp γ) 0 s = pathSeg (toPathSp γ') 0 s') (e2 : pathSeg (toPathSp η) h 1 = pathSeg (toPathSp η') h' 1) :
    loopA sg γ η s h hc = loopA sg γ' η' s' h' hc' :=
  toP_injective (by rw [toP_loopA, toP_loopA]; exact pathA_congr sg hc hc' e1 e2)

theorem loopB_congr {γ' η' : F.Bl o} {s' h' l l' : Iv}
    (hc' : F.dist ((toPathSp γ').1 s') ((toPathSp η').1 h') < ENNReal.ofReal sg.ρ)
    (e1 : pathSeg (toPathSp γ) s 1 = pathSeg (toPathSp γ') s' 1) (e2 : pathSeg (toPathSp η) 0 h = pathSeg (toPathSp η') 0 h')
    (e3 : l = l') : loopB sg γ η s h hc l = loopB sg γ' η' s' h' hc' l' := by
  subst e3
  refine toP_injective ?_
  rw [toP_loopB, toP_loopB, pathB, pathB, pathK_congr sg hc hc' e1 e2]

theorem seg_zero_zero (γ γ' : F.Bl o) : pathSeg (toPathSp γ) 0 0 = pathSeg (toPathSp γ') 0 0 := by
  rw [seg_self, seg_self, toP_zero, toP_zero]

theorem seg_one_one (γ γ' : F.Bl o) : pathSeg (toPathSp γ) 1 1 = pathSeg (toPathSp γ') 1 1 := by
  rw [seg_self, seg_self, toP_one, toP_one]

end Loops

/-! ### The parameter of the change of parameter -/

/-- The function `s / (s + (1 - h))`, which is `0` for `s = 0` and `1` for `h = 1`. -/
def lm (s h : Iv) : Iv := Set.projIcc 0 1 zero_le_one ((s : ℝ) / (s + (1 - h)))

theorem lm_zero (h : Iv) : lm 0 h = 0 := by
  apply Subtype.ext
  rw [lm, show ((0 : Iv) : ℝ) = 0 from rfl, zero_div, Set.projIcc_left]

theorem lm_one {s : Iv} (hs : s ≠ 0) : lm s 1 = 1 := by
  have h0 : (s : ℝ) ≠ 0 := fun h ↦ hs (Subtype.ext h)
  apply Subtype.ext
  rw [lm, show ((1 : Iv) : ℝ) = 1 from rfl, sub_self, add_zero, div_self h0, Set.projIcc_right]

theorem continuous_lm {X : Type} [TopologicalSpace X] {s h : X → Iv} (hs : Continuous s)
    (hh : Continuous h) (hne : ∀ x, ¬(s x = 0 ∧ h x = 1)) : Continuous fun x ↦ lm (s x) (h x) := by
  refine continuous_projIcc.comp ((continuous_subtype_val.comp hs).div
    ((continuous_subtype_val.comp hs).add (continuous_const.sub (continuous_subtype_val.comp hh)))
    fun x hx ↦ hne x ?_)
  have h1 := (s x).2.1
  have h2 := (h x).2.2
  change (s x : ℝ) + (1 - (h x : ℝ)) = 0 at hx
  exact ⟨Subtype.ext (by change (s x : ℝ) = 0; linarith),
    Subtype.ext (by change (h x : ℝ) = 1; linarith)⟩

/-! ### The data -/

section Data

variable {V₀ : Set (M × M)} (hV : V₀ ⊆ closePairs sg) (hoo : (o, o) ∉ V₀)

include hV in
theorem close (x : (eD (F := F) o ⁻¹' V₀ : Set _)) :
    F.dist ((toPathSp x.1.2.1).1 x.1.2.2) ((toPathSp x.1.1.1).1 x.1.1.2) < ENNReal.ofReal sg.ρ := hV x.2

include hoo in
theorem not_corner (x : (eD (F := F) o ⁻¹' V₀ : Set _)) : ¬(x.1.2.2 = 0 ∧ x.1.1.2 = 1) := by
  rintro ⟨h1, h2⟩
  have h : ((toPathSp x.1.2.1).1 x.1.2.2, (toPathSp x.1.1.1).1 x.1.1.2) ∈ V₀ := x.2
  rw [h1, h2, toP_zero, toP_one] at h
  exact hoo h

/-- The data of the square. -/
def datD : Datum V₀ (F.Bl o) ((F.Bl o × Iv) × (F.Bl o × Iv)) where
  e := eD o
  A := ⟨fun x ↦ loopA sg x.1.2.1 x.1.1.1 x.1.2.2 x.1.1.2 (close sg hV x), by
    have cγ : Continuous fun x : (eD (F := F) o ⁻¹' V₀ : Set _) ↦ toPathSp x.1.2.1 :=
      continuous_toP.comp (by fun_prop)
    have cη : Continuous fun x : (eD (F := F) o ⁻¹' V₀ : Set _) ↦ toPathSp x.1.1.1 :=
      continuous_toP.comp (by fun_prop)
    have cs : Continuous fun x : (eD (F := F) o ⁻¹' V₀ : Set _) ↦ x.1.2.2 := by fun_prop
    have ch : Continuous fun x : (eD (F := F) o ⁻¹' V₀ : Set _) ↦ x.1.1.2 := by fun_prop
    exact continuous_ofP (continuous_conc (continuous_conc (continuous_seg hd cγ continuous_const cs)
      (sg.continuous_ch ((F.continuous_pathVal.comp cγ).eval cs)
        ((F.continuous_pathVal.comp cη).eval ch) _) _)
      (continuous_seg hd cη ch continuous_const) _) _ _⟩
  B := ⟨fun x ↦ loopB sg x.1.2.1 x.1.1.1 x.1.2.2 x.1.1.2 (close sg hV x) (lm x.1.2.2 x.1.1.2), by
    have cγ : Continuous fun x : (eD (F := F) o ⁻¹' V₀ : Set _) ↦ toPathSp x.1.2.1 :=
      continuous_toP.comp (by fun_prop)
    have cη : Continuous fun x : (eD (F := F) o ⁻¹' V₀ : Set _) ↦ toPathSp x.1.1.1 :=
      continuous_toP.comp (by fun_prop)
    have cs : Continuous fun x : (eD (F := F) o ⁻¹' V₀ : Set _) ↦ x.1.2.2 := by fun_prop
    have ch : Continuous fun x : (eD (F := F) o ⁻¹' V₀ : Set _) ↦ x.1.1.2 := by fun_prop
    have cl := continuous_lm cs ch (not_corner hoo)
    have cK : Continuous fun x : (eD (F := F) o ⁻¹' V₀ : Set _) ↦
        pathK sg x.1.2.1 x.1.1.1 x.1.2.2 x.1.1.2 (close sg hV x) :=
      continuous_conc (continuous_conc (continuous_seg hd cη continuous_const ch)
        (sg.continuous_ch ((F.continuous_pathVal.comp cη).eval ch)
          ((F.continuous_pathVal.comp cγ).eval cs) _) _)
        (continuous_seg hd cγ cs continuous_const) _
    exact continuous_ofP (continuous_four hd cK continuous_const (continuous_n₁.comp cl)
      (continuous_n₂.comp cl) (continuous_n₃.comp cl) continuous_const) _ _⟩

/-- The evaluation pair of the right cut. -/
def eR (F : FinslerMetric n M) (o : M) : C(F.Bl o × Iv, M × M) :=
  (ContinuousMap.const _ o).prodMk (evL o)

/-- The evaluation pair of the left cut. -/
def eL (F : FinslerMetric n M) (o : M) : C(F.Bl o × Iv, M × M) :=
  (evL o).prodMk (ContinuousMap.const _ o)

/-- The side `s = b` with the constant loop as second factor. -/
def inR (b : Iv) (hb : b = 0 ∨ b = 1) :
    C((eR F o ⁻¹' V₀ : Set _), (eD (F := F) o ⁻¹' V₀ : Set _)) :=
  ⟨fun r ↦ ⟨(r.1, (oneL F o, b)), by
    change ((toPathSp (oneL F o)).1 b, (toPathSp r.1.1).1 r.1.2) ∈ V₀
    rw [toP_oneL]; exact r.2⟩, by fun_prop⟩

/-- The side `h = b` with the constant loop as first factor. -/
def inL (b : Iv) (hb : b = 0 ∨ b = 1) :
    C((eL F o ⁻¹' V₀ : Set _), (eD (F := F) o ⁻¹' V₀ : Set _)) :=
  ⟨fun r ↦ ⟨((oneL F o, b), r.1), by
    change ((toPathSp r.1.1).1 r.1.2, (toPathSp (oneL F o)).1 b) ∈ V₀
    rw [toP_oneL]; exact r.2⟩, by fun_prop⟩

/-- The retained path of the right cut. -/
def pathR (r : (eR F o ⁻¹' V₀ : Set _)) : F.PathSp :=
  conc (pathSeg (toPathSp r.1.1) 0 r.1.2) (sg.ch ((toPathSp r.1.1).1 r.1.2) o (sg.dist_symm (hV r.2))) (by simp)

theorem pathR_zero (r : (eR F o ⁻¹' V₀ : Set _)) : (pathR sg hV r).1 0 = o := by simp [pathR]
theorem pathR_one (r : (eR F o ⁻¹' V₀ : Set _)) : (pathR sg hV r).1 1 = o := by simp [pathR]

/-- The retained path of the left cut. -/
def pathL (r : (eL F o ⁻¹' V₀ : Set _)) : F.PathSp :=
  conc (sg.ch o ((toPathSp r.1.1).1 r.1.2) (sg.dist_symm (hV r.2))) (pathSeg (toPathSp r.1.1) r.1.2 1) (by simp)

theorem pathL_zero (r : (eL F o ⁻¹' V₀ : Set _)) : (pathL sg hV r).1 0 = o := by simp [pathL]
theorem pathL_one (r : (eL F o ⁻¹' V₀ : Set _)) : (pathL sg hV r).1 1 = o := by simp [pathL]

/-- The data of the right cut. -/
def datR : Datum V₀ (F.Bl o) (F.Bl o × Iv) where
  e := eR F o
  A := (datD hd sg hV hoo).A.comp (inR 0 (.inl rfl))
  B := ⟨fun r ↦ ofP (pathR sg hV r) (pathR_zero sg hV r) (pathR_one sg hV r), by
    have cη : Continuous fun x : (eR F o ⁻¹' V₀ : Set _) ↦ toPathSp x.1.1 :=
      continuous_toP.comp (by fun_prop)
    have ch : Continuous fun x : (eR F o ⁻¹' V₀ : Set _) ↦ x.1.2 := by fun_prop
    exact continuous_ofP (continuous_conc (continuous_seg hd cη continuous_const ch)
      (sg.continuous_ch ((F.continuous_pathVal.comp cη).eval ch) continuous_const _) _) _ _⟩

/-- The data of the left cut. -/
def datL : Datum V₀ (F.Bl o) (F.Bl o × Iv) where
  e := eL F o
  A := (datD hd sg hV hoo).A.comp (inL 1 (.inr rfl))
  B := ⟨fun r ↦ ofP (pathL sg hV r) (pathL_zero sg hV r) (pathL_one sg hV r), by
    have cη : Continuous fun x : (eL F o ⁻¹' V₀ : Set _) ↦ toPathSp x.1.1 :=
      continuous_toP.comp (by fun_prop)
    have ch : Continuous fun x : (eL F o ⁻¹' V₀ : Set _) ↦ x.1.2 := by fun_prop
    exact continuous_ofP (continuous_conc
      (sg.continuous_ch continuous_const ((F.continuous_pathVal.comp cη).eval ch) _)
      (continuous_seg hd cη ch continuous_const) _) _ _⟩

/-- **The geometric data of the two cuts** for the based loops. -/
def cutGeometry : CutGeometry M (F.Bl o) bL o V₀ sg.ρ where
  ev := evL o
  ev_zero := toP_zero
  ev_one := toP_one
  μ := muL o
  len_μ := bL_muL
  D := datD hd sg hV hoo
  D_e := fun _ ↦ rfl
  len := fun x ↦ len_loops sg _ _ _ _ (close sg hV x) _
  R := datR hd sg hV hoo
  R_e := fun _ ↦ rfl
  L := datL hd sg hV hoo
  L_e := fun _ ↦ rfl
  A_s0 := fun r g h h' ↦ loopA_congr sg (close sg hV ⟨_, h⟩)
    (close sg hV (inR 0 (.inl rfl) ⟨r, h'⟩)) (seg_zero_zero _ _) rfl
  B_s0 := fun r g h h' ↦ by
    apply toP_injective
    refine (toP_loopB sg _ _ _ _ (close sg hV ⟨_, h⟩) _).trans (Eq.trans ?_ (toP_muL _ _).symm)
    change four _ 0 (n₁ (lm 0 r.2)) (n₂ (lm 0 r.2)) (n₃ (lm 0 r.2)) 1 = _
    rw [lm_zero, four_start]
    refine conc_congr (Eq.trans ?_ (toP_ofP (pathR sg hV ⟨r, h'⟩) (pathR_zero sg hV _)
      (pathR_one sg hV _)).symm) (seg_full _) _ _
    exact conc_congr rfl (sg.ch_congr rfl (toP_zero g) _ _) _ _
  A_h1 := fun g s h h' ↦ loopA_congr sg (close sg hV ⟨_, h⟩)
    (close sg hV (inL 1 (.inr rfl) ⟨s, h'⟩)) rfl (seg_one_one _ _)
  B_h1 := fun g s h h' ↦ by
    have hs : s.2 ≠ 0 := fun h0 ↦ not_corner hoo ⟨_, h⟩ ⟨h0, rfl⟩
    apply toP_injective
    refine (toP_loopB sg _ _ _ _ (close sg hV ⟨_, h⟩) _).trans (Eq.trans ?_ (toP_muL _ _).symm)
    change four _ 0 (n₁ (lm s.2 1)) (n₂ (lm s.2 1)) (n₃ (lm s.2 1)) 1 = _
    rw [lm_one hs]
    refine (four_end _ _ _ _ _).trans ?_
    refine conc_congr (seg_full _) (Eq.trans ?_ (toP_ofP (pathL sg hV ⟨s, h'⟩) (pathL_zero sg hV _)
      (pathL_one sg hV _)).symm) _ _
    exact conc_congr (sg.ch_congr (toP_one g) rfl _ _) rfl _ _
  B₁ := (datD hd sg hV hoo).B.comp (inR 1 (.inr rfl))
  B_s1 := fun r g h h' ↦ loopB_congr sg (close sg hV ⟨_, h⟩)
    (close sg hV (inR 1 (.inr rfl) ⟨r, h'⟩)) (seg_one_one _ _) rfl rfl
  B₀ := (datD hd sg hV hoo).B.comp (inL 0 (.inl rfl))
  B_h0 := fun g s h h' ↦ loopB_congr sg (close sg hV ⟨_, h⟩)
    (close sg hV (inL 0 (.inl rfl) ⟨s, h'⟩)) rfl (seg_zero_zero _ _) rfl

end Data

end RecipLen.FinslerMetric
