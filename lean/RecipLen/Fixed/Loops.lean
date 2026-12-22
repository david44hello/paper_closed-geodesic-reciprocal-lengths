-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Fixed.Transfer
public import RecipLen.FromBased

/-!
Loops based at `o` and paths from `o` to `o`: the same space with the same length and energy.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology unitInterval

noncomputable section

namespace RecipLen

namespace FinslerMetric

open Partition Fixed

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {F : FinslerMetric n M} {o : M}

/-- the constant path at `o` -/
def cstP (F : FinslerMetric n M) (o : M) : F.PathTo o := ⟨ShortGeodesics.cst F o, rfl⟩

open Classical in
/-- a path which ends at `o`, seen in the space of these paths -/
def mkP (o : M) (γ : F.PathSpace) : F.PathTo o := if h : γ.1 1 = o then ⟨γ, h⟩ else cstP F o

theorem mkP_val {γ : F.PathSpace} (h : γ.1 1 = o) : (mkP o γ).1 = γ := by
  have e : mkP o γ = ⟨γ, h⟩ := dite_eq_left h
  rw [e]

theorem mkP_self (ξ : F.PathTo o) : mkP o ξ.1 = ξ := Subtype.ext (mkP_val ξ.2)

theorem continuousOn_mkP {X : Type} [TopologicalSpace X] {D : Set X} {f : X → F.PathSpace}
    (hf : ContinuousOn f D) (h : ∀ x ∈ D, (f x).1 1 = o) : ContinuousOn (fun x ↦ mkP o (f x)) D :=
  continuousOn_to (hf.congr fun x hx ↦ mkP_val (h x hx))

/-! ### From loops to paths -/

/-- the map from the unit interval to the parameter circle -/
def wind : C(I, ParamCircle) :=
  ⟨fun t ↦ ((t : ℝ) : ParamCircle), (AddCircle.continuous_mk' 1).comp continuous_subtype_val⟩

theorem pc_wind (γ : C(ParamCircle, M)) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    pc (γ.comp wind) u = curve γ u := by
  rw [pc_of_mem _ h0 h1]; rfl

theorem pE_wind (γ : C(ParamCircle, M)) : F.pE (γ.comp wind) = F.energy γ := by
  rw [F.energy_eq_V]
  refine V_congr fun x y h1 h2 h3 ↦ ?_
  rw [ce, ce, pc_wind γ h1 (h2.trans h3), pc_wind γ (h1.trans h2) h3]

/-- a loop as a path -/
def toPath (γ : F.LoopSpace) : F.PathSpace := ⟨γ.1.comp wind, by rw [pE_wind]; exact γ.2⟩

theorem toPath_zero (γ : F.LoopSpace) : (toPath γ).1 0 = γ.1 0 := by
  change γ.1 (((0 : I) : ℝ) : ParamCircle) = γ.1 0
  simp

theorem toPath_one (γ : F.LoopSpace) : (toPath γ).1 1 = γ.1 0 := by
  change γ.1 ((1 : ℝ) : ParamCircle) = γ.1 0
  rw [show ((1 : ℝ) : ParamCircle) = 0 from AddCircle.coe_period 1]

theorem plen_toPath (γ : F.LoopSpace) : F.plen (toPath γ) = F.realLength γ := by
  unfold plen pl lam realLength
  rw [F.length_eq_V]
  congr 1
  refine V_congr fun x y h1 h2 h3 ↦ ?_
  rw [cd, cd, toPath, pc_wind γ.1 h1 (h2.trans h3), pc_wind γ.1 (h1.trans h2) h3]

theorem continuous_toPathMap : Continuous (toPath : F.LoopSpace → F.PathSpace) := by
  refine continuous_toPath ?_ ?_
  · exact continuous_eval.comp ((F.continuous_val.comp continuous_fst).prodMk
      (wind.continuous.comp continuous_snd))
  · have : (fun γ : F.LoopSpace ↦ F.pE (toPath γ).1) = fun γ ↦ F.energy γ.1 :=
      funext fun γ ↦ pE_wind γ.1
    rw [this]
    exact F.continuous_energy

/-! ### From paths to loops -/

/-- the time in `[0, 1)` of a point of the parameter circle -/
def unwind (x : ParamCircle) : ℝ := (AddCircle.equivIco 1 0 x : ℝ)

theorem unwind_mem (x : ParamCircle) : 0 ≤ unwind x ∧ unwind x ≤ 1 := by
  have h := (AddCircle.equivIco (1 : ℝ) 0 x).2
  have h2 : (AddCircle.equivIco (1 : ℝ) 0 x : ℝ) ≤ 1 := by simpa using h.2.le
  exact ⟨h.1, h2⟩

theorem coe_unwind (x : ParamCircle) : ((unwind x : ℝ) : ParamCircle) = x := AddCircle.coe_equivIco

/-- a path with equal ends is well defined on the circle -/
theorem pc_unwind {γ : C(I, M)} (h : γ 0 = γ 1) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    pc γ (unwind (u : ParamCircle)) = pc γ u := by
  unfold unwind
  rcases h1.eq_or_lt with rfl | hlt
  · have h2 : ((1 : ℝ) : ParamCircle) = ((0 : ℝ) : ParamCircle) := by simp
    rw [h2, AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := 0) (x := 0) (by simp), pc_one, pc_zero, h]
  · rw [AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := 0) (x := u) (by simp [h0, hlt])]

theorem continuous_unwind {Z : Type} [TopologicalSpace Z] {γ : Z → C(I, M)} (hγ : Continuous γ)
    (h : ∀ z, γ z 0 = γ z 1) : Continuous fun q : Z × ParamCircle ↦ pc (γ q.1) (unwind q.2) := by
  have hq : Continuous (wind : I → ParamCircle) := wind.continuous
  have hqs : Function.Surjective (wind : I → ParamCircle) := fun x ↦
    ⟨⟨unwind x, unwind_mem x⟩, coe_unwind x⟩
  have hprop : IsProperMap (Prod.map (id : Z → Z) (wind : I → ParamCircle)) :=
    (Homeomorph.refl _).isProperMap.prodMap hq.isProperMap
  have hquot := hprop.isClosedMap.isQuotientMap hprop.continuous
    (Function.surjective_id.prodMap hqs)
  rw [hquot.continuous_iff]
  have : (fun q : Z × ParamCircle ↦ pc (γ q.1) (unwind q.2)) ∘ Prod.map id (wind : I → ParamCircle) =
      fun q : Z × I ↦ pc (γ q.1) q.2 := by
    funext q
    exact pc_unwind (h q.1) q.2.2.1 q.2.2.2
  rw [this]
  exact continuous_pc.comp ((hγ.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))

/-- the underlying map of the loop -/
def loopMap (γ : C(I, M)) (h : γ 0 = γ 1) : C(ParamCircle, M) :=
  ⟨fun x ↦ pc γ (unwind x), (continuous_unwind (Z := Unit) (γ := fun _ ↦ γ) continuous_const
    fun _ ↦ h).comp ((continuous_const (y := ())).prodMk continuous_id)⟩

theorem curve_loopMap (γ : C(I, M)) (h : γ 0 = γ 1) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    curve (loopMap γ h) u = pc γ u := pc_unwind h h0 h1

theorem energy_loopMap (γ : C(I, M)) (h : γ 0 = γ 1) : F.energy (loopMap γ h) = F.pE γ := by
  rw [F.energy_eq_V]
  refine V_congr fun x y h1 h2 h3 ↦ ?_
  rw [ce, ce, curve_loopMap γ h h1 (h2.trans h3), curve_loopMap γ h (h1.trans h2) h3]

/-- the constant loop -/
def cstL (F : FinslerMetric n M) (o : M) : F.LoopSpace := ⟨ContinuousMap.const _ o, by
  have : F.energy (ContinuousMap.const ParamCircle o) = 0 := by
    rw [F.energy_eq_V]
    exact V_zero fun u v _ _ _ ↦ by simp [ce, curve, F.dist_self']
  rw [this]; exact ENNReal.zero_lt_top⟩

open Classical in
/-- a path from `o` to `o` as a loop -/
def toLoop (ξ : F.PathTo o) : F.LoopSpace :=
  if h : ξ.1.1 0 = ξ.1.1 1 then ⟨loopMap ξ.1.1 h, by rw [energy_loopMap]; exact ξ.1.2⟩ else cstL F o

theorem ends_eq {ξ : F.PathTo o} (h : ξ ∈ PV F o {o}) : ξ.1.1 0 = ξ.1.1 1 :=
  (show st ξ = o from h).trans ξ.2.symm

theorem toLoop_val {ξ : F.PathTo o} (h : ξ.1.1 0 = ξ.1.1 1) :
    (toLoop ξ).1 = loopMap ξ.1.1 h := by
  have e : toLoop ξ = ⟨loopMap ξ.1.1 h, _⟩ := dite_eq_left h
  rw [e]

theorem continuousOn_toLoop : ContinuousOn (toLoop : F.PathTo o → F.LoopSpace) (PV F o {o}) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hv : Continuous fun z : PV F o {o} ↦ z.1.1.1 :=
    F.p_continuous_val.comp (continuous_fst'.comp continuous_subtype_val)
  have e : ∀ z : PV F o {o}, ((PV F o {o}).domRestrict toLoop z).1 = loopMap z.1.1.1 (ends_eq z.2) :=
    fun z ↦ toLoop_val (ends_eq z.2)
  refine continuous_induced_rng.2 (Continuous.prodMk ?_ ?_)
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    refine (continuous_unwind hv fun z ↦ ends_eq z.2).congr fun q ↦ ?_
    exact (congrArg (fun f : C(ParamCircle, M) ↦ f q.2) (e q.1)).symm
  · refine (F.p_continuous_energy.comp (continuous_fst'.comp continuous_subtype_val)).congr
      fun z ↦ ?_
    exact ((congrArg F.energy (e z)).trans (energy_loopMap _ _)).symm

theorem toPath_toLoop {ξ : F.PathTo o} (h : ξ ∈ PV F o {o}) : toPath (toLoop ξ) = ξ.1 := by
  refine F.path_ext fun u h0 h1 ↦ ?_
  rw [toPath, pc_wind _ h0 h1, toLoop_val (ends_eq h), curve_loopMap _ _ h0 h1]

theorem toLoop_zero {ξ : F.PathTo o} (h : ξ ∈ PV F o {o}) : (toLoop ξ).1 0 = o := by
  rw [← toPath_zero, toPath_toLoop h]; exact h

theorem length_toLoop {ξ : F.PathTo o} (h : ξ ∈ PV F o {o}) :
    F.realLength (toLoop ξ) = tlen F o ξ := by
  rw [← plen_toPath, toPath_toLoop h]; rfl

/-- a based loop as a path from `o` to `o` -/
def toP (o : M) (γ : F.LoopSpace) : F.PathTo o := mkP o (toPath γ)

theorem toP_val {γ : F.LoopSpace} (h : γ.1 0 = o) : (toP o γ).1 = toPath γ :=
  mkP_val ((toPath_one γ).trans h)

theorem toP_mem {γ : F.LoopSpace} (h : γ.1 0 = o) : toP o γ ∈ PV F o {o} := by
  change (toP o γ).1.1 0 = o
  rw [toP_val h, toPath_zero, h]

theorem tlen_toP {γ : F.LoopSpace} (h : γ.1 0 = o) : tlen F o (toP o γ) = F.realLength γ := by
  rw [tlen, toP_val h, plen_toPath]

theorem continuousOn_toP : ContinuousOn (toP o : F.LoopSpace → F.PathTo o) {γ | γ.1 0 = o} :=
  continuousOn_mkP continuous_toPathMap.continuousOn fun γ hγ ↦ (toPath_one γ).trans hγ

theorem toP_toLoop {ξ : F.PathTo o} (h : ξ ∈ PV F o {o}) : toP o (toLoop ξ) = ξ := by
  rw [toP, toPath_toLoop h, mkP_self]

theorem toLoop_toP {γ : F.LoopSpace} (h : γ.1 0 = o) : toLoop (toP o γ) = γ := by
  apply Subtype.ext
  rw [toLoop_val (ends_eq (toP_mem h))]
  ext x
  change pc (toP o γ).1.1 (unwind x) = γ.1 x
  rw [toP_val h, toPath, pc_wind _ (unwind_mem x).1 (unwind_mem x).2, curve, coe_unwind]

end FinslerMetric

end RecipLen
