-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Free.Conj
public import RecipLen.Free.Retract
public import RecipLen.Based
public import RecipLen.Section3.Close

/-!
From the based loops to the free loop space: the last part of the proof of Lemma 4.1.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology unitInterval

noncomputable section

namespace RecipLen.FinslerMetric

open Partition

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

/-- Textbook input: a finite cover of a closed manifold by open sets that are strongly convex for an
auxiliary Riemannian metric [do Carmo, Riemannian Geometry, Chapter 3, Proposition 4.2]. A nonempty
intersection `V` of such sets is again strongly convex. So for a point `u` of `V` the minimizing
geodesics from `u` to the points `x` of `V` stay in `V`, depend smoothly on `x` (Chapter 3,
the exponential map is differentiable), hence continuously in the strong `H¹` sense, and have
bounded length. -/
def HasConvexCover : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (U : ι → Set M), (∀ i, IsOpen (U i)) ∧ (⋃ i, U i) = Set.univ ∧
    ∀ J : Finset ι, J.Nonempty → (⋂ i ∈ J, U i).Nonempty →
      ∃ u ∈ ⋂ i ∈ J, U i, ∃ β : F.CurveFamily (⋂ i ∈ J, U i : Set M), ∃ K : ℝ,
        (∀ x, β.toFun x 0 = u) ∧ (∀ x, β.toFun x 1 = x) ∧
        (∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, β.toFun x t ∈ ⋂ i ∈ J, U i) ∧
        ∀ x, V (cd F.dist (β.toFun x)) 0 1 ≤ ENNReal.ofReal K

/-- The loops which start in `A`. -/
def loopsFrom (A : Set M) : Set F.LoopSpace := {γ | γ.1 0 ∈ A}

theorem curve_zero (γ : F.LoopSpace) : curve γ.1 0 = γ.1 0 := rfl

/-- The length of a loop which is a conjugate. -/
theorem realLength_le_of {γ γ' : F.LoopSpace} {L : ℝ≥0∞} {K : ℝ} (hK : 0 ≤ K)
    (hL : L ≤ ENNReal.ofReal K) (h : F.length γ.1 ≤ 2 * L + F.length γ'.1) :
    F.realLength γ ≤ F.realLength γ' + 2 * K := by
  have e : F.length γ'.1 = ENNReal.ofReal (F.realLength γ') :=
    (ENNReal.ofReal_toReal (F.length_ne_top' γ')).symm
  have h1 : F.length γ.1 ≤ ENNReal.ofReal (F.realLength γ' + 2 * K) :=
    calc F.length γ.1 ≤ 2 * L + F.length γ'.1 := h
      _ ≤ ENNReal.ofReal (2 * K) + ENNReal.ofReal (F.realLength γ') := by
        rw [e, ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]; gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (show 0 ≤ F.realLength γ' from
          ENNReal.toReal_nonneg), add_comm]
  exact ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg (by positivity)) h1

variable (hd : F.DistInducesTopology)

/-! ### One path: change of the base point -/

section BasePoint

variable {o u : M} (α : F.CurveFamily Unit) (hα0 : α.toFun () 0 = o) (hα1 : α.toFun () 1 = u)

/-- A path as a constant family. -/
def constFamily (Z : Type) [TopologicalSpace Z] : F.CurveFamily Z :=
  α.comp ⟨fun _ ↦ (), continuous_const⟩

/-- The loops based at `u` as a family. -/
def basedFamily (o : M) : F.CurveFamily (F.basedLoops o) :=
  (CurveFamily.loops F).comp ⟨Subtype.val, continuous_subtype_val⟩

include hα1 in
theorem conjData_based : ConjData (F.constFamily α (F.basedLoops u)) (F.basedFamily u)
    (fun _ ↦ 0) (fun _ ↦ 1 / 3) where
  cρ := continuous_const
  cτ := continuous_const
  ρ_nonneg _ := le_rfl
  τ_nonneg _ := by norm_num
  le_one _ := by norm_num
  start γ := by
    rw [show (0 : ℝ) + 3 * (1 / 3) = 1 by norm_num]
    exact hα1.trans γ.2.symm
  stop γ := by
    rw [show (0 : ℝ) + 3 * (1 / 3) = 1 by norm_num]
    exact (hα1.trans γ.2.symm).trans (CurveFamily.loops_closed γ.1)

/-- Conjugation by a path from `o` to `u` takes loops based at `u` to loops based at `o`. -/
def changeBase : C(F.basedLoops u, F.basedLoops o) where
  toFun γ := ⟨(F.conjData_based α hα1).toLoops hd γ,
    ((F.conjData_based α hα1).toLoops_start hd γ).trans hα0⟩
  continuous_toFun := Continuous.subtype_mk (ContinuousMap.continuous _) _

theorem curve_changeBase (γ : F.basedLoops u) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    curve (F.changeBase hd α hα0 hα1 γ).1.1 t =
      conjFun (F.constFamily α (F.basedLoops u)) (F.basedFamily u) (fun _ ↦ 0) (fun _ ↦ 1 / 3)
        γ t :=
  (F.conjData_based α hα1).curve_toLoops hd γ ht

theorem length_changeBase (γ : F.basedLoops u) : F.length (F.changeBase hd α hα0 hα1 γ).1.1 ≤
    2 * V (cd F.dist (α.toFun ())) 0 1 + F.length γ.1.1 := by
  rw [F.length_eq_V γ.1.1]
  exact (F.conjData_based α hα1).length_toLoops hd γ

/-- The loops based at `u` with a homotopy parameter. -/
def basedFamily' (u : M) : F.CurveFamily (I × F.basedLoops u) :=
  (CurveFamily.loops F).comp ⟨fun p ↦ p.2.1, by fun_prop⟩

include hα1 in
theorem conjData_inner : ConjData (F.constFamily α (I × F.basedLoops u)) (F.basedFamily' u)
    (fun p ↦ (p.1 : ℝ)) (fun p ↦ (1 - (p.1 : ℝ)) / 3) where
  cρ := by fun_prop
  cτ := by fun_prop
  ρ_nonneg p := p.1.2.1
  τ_nonneg p := div_nonneg (sub_nonneg.2 p.1.2.2) three_pos.le
  le_one p := by linarith
  start p := by
    rw [show (p.1 : ℝ) + 3 * ((1 - p.1) / 3) = 1 by ring]
    exact hα1.trans p.2.2.symm
  stop p := by
    rw [show (p.1 : ℝ) + 3 * ((1 - p.1) / 3) = 1 by ring]
    exact (hα1.trans p.2.2.symm).trans (CurveFamily.loops_closed p.2.1)

include hα1 in
theorem conjData_outer : ConjData (F.constFamily α.reverse (I × F.basedLoops u))
    ((F.conjData_inner α hα1).family hd) (fun _ ↦ 0) (fun p ↦ (1 - (p.1 : ℝ)) / 3) where
  cρ := continuous_const
  cτ := by fun_prop
  ρ_nonneg _ := le_rfl
  τ_nonneg p := div_nonneg (sub_nonneg.2 p.1.2.2) three_pos.le
  le_one p := by have := p.1.2.1; linarith
  start p := by
    refine Eq.trans ?_ ((F.conjData_inner α hα1).at_zero p).symm
    change α.toFun () (1 - (0 + 3 * ((1 - (p.1 : ℝ)) / 3))) = α.toFun () (p.1 : ℝ)
    congr 1; ring
  stop p := by
    refine Eq.trans ?_ ((F.conjData_inner α hα1).at_one p).symm
    change α.toFun () (1 - (0 + 3 * ((1 - (p.1 : ℝ)) / 3))) = α.toFun () (p.1 : ℝ)
    congr 1; ring

include hα1 in
theorem outer_start (p : I × F.basedLoops u) :
    ((F.conjData_outer hd α hα1).toLoops hd p).1 0 = u := by
  refine ((F.conjData_outer hd α hα1).toLoops_start hd p).trans ?_
  change α.toFun () (1 - 0) = u
  rw [sub_zero, hα1]

/-- The homotopy from the double conjugation to the identity of the loops based at `u`. -/
def baseHomotopy : C(I × F.basedLoops u, F.basedLoops u) where
  toFun p := ⟨(F.conjData_outer hd α hα1).toLoops hd p, F.outer_start hd α hα1 p⟩
  continuous_toFun := Continuous.subtype_mk (ContinuousMap.continuous _) _

theorem baseHomotopy_one (γ : F.basedLoops u) : F.baseHomotopy hd α hα1 (1, γ) = γ := by
  refine Subtype.ext (F.loop_ext fun t ht ↦ ?_)
  refine ((F.conjData_outer hd α hα1).toLoops_eq hd (z := (1, γ)) (by simp) ht).trans ?_
  exact (F.conjData_inner α hα1).eq_loop (z := (1, γ)) (by simp) ht

theorem baseHomotopy_zero (γ : F.basedLoops u) : F.baseHomotopy hd α hα1 (0, γ) =
    F.changeBase hd α.reverse (o := u) (u := o) (by change α.toFun () (1 - 0) = u; rw [sub_zero, hα1])
      (by change α.toFun () (1 - 1) = o; rw [sub_self, hα0]) (F.changeBase hd α hα0 hα1 γ) := by
  have hmem : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → ¬ t ≤ 1 / 3 → t ≤ 1 - 1 / 3 →
      -((1 / 3 : ℝ) / (1 - 2 * (1 / 3))) + (1 - 2 * (1 / 3))⁻¹ * t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t _ h1 h2
    norm_num at h1 h2 ⊢
    constructor <;> linarith
  refine Subtype.ext (F.loop_ext fun t ht ↦ ?_)
  refine ((F.conjData_outer hd α hα1).curve_toLoops hd (0, γ) ht).trans ?_
  rw [F.curve_changeBase _ _ _ _ _ ht]
  have h0 : (1 - (((0 : I), γ).1 : ℝ)) / 3 = 1 / 3 := by simp
  change conjFun _ _ _ _ _ _ = _
  unfold conjFun
  simp only [h0]
  split_ifs with h1 h2
  · rfl
  · change conjFun (F.constFamily α (I × F.basedLoops u)) (F.basedFamily' u) (fun p ↦ (p.1 : ℝ))
      (fun p ↦ (1 - (p.1 : ℝ)) / 3) (0, γ) _ = curve (F.changeBase hd α hα0 hα1 γ).1.1 _
    rw [F.curve_changeBase _ _ _ _ _ (hmem ht h1 h2)]
    unfold conjFun
    simp only [h0]
    simp only [Set.Icc.coe_zero]
    rfl
  · rfl

theorem length_baseHomotopy (p : I × F.basedLoops u) :
    F.length (F.baseHomotopy hd α hα1 p).1.1 ≤
      2 * V (cd F.dist (α.toFun ())) 0 1 +
        (2 * V (cd F.dist (α.toFun ())) 0 1 + F.length p.2.1.1) := by
  refine ((F.conjData_outer hd α hα1).length_toLoops hd p).trans ?_
  have h1 : V (cd F.dist ((F.constFamily α.reverse (I × F.basedLoops u)).toFun p)) 0 1 =
      V (cd F.dist (α.toFun ())) 0 1 := α.length_reverse ()
  rw [h1, F.length_eq_V p.2.1.1]
  gcongr
  exact (F.conjData_inner α hα1).length_le p

include hd hα0 hα1 in
/-- The two properties do not depend on the base point. -/
theorem based_transfer {k : Type} [Field k] (hom : HomotopyInvariance k) {K : ℝ} (hK : 0 ≤ K)
    (hαK : V (cd F.dist (α.toFun ())) 0 1 ≤ ENNReal.ofReal K) {D χ E : ℝ} (hD : 0 ≤ D)
    (h1 : FillingProperty k F.realLength (F.basedLoops o) D)
    (h2 : ResonanceProperty k F.realLength (F.basedLoops o) χ E) :
    FillingProperty k F.realLength (F.basedLoops u) (D + 2 * (4 * K)) ∧
      ResonanceProperty k F.realLength (F.basedLoops u) χ (E + 4 * K) := by
  have hr0 : α.reverse.toFun () 0 = u := by
    change α.toFun () (1 - 0) = u; rw [sub_zero, hα1]
  have hr1 : α.reverse.toFun () 1 = o := by
    change α.toFun () (1 - 1) = o; rw [sub_self, hα0]
  refine transfer hom (by positivity : 0 ≤ 4 * K) (F.changeBase hd α hα0 hα1)
    (F.changeBase hd α.reverse hr0 hr1) (F.baseHomotopy hd α hα1)
    (F.baseHomotopy_zero hd α hα0 hα1) (F.baseHomotopy_one hd α hα1) (fun γ ↦ ?_) (fun γ ↦ ?_)
    (fun s γ ↦ ?_) hD h1 h2
  · have := F.realLength_le_of hK hαK (F.length_changeBase hd α hα0 hα1 γ)
    linarith
  · have := F.realLength_le_of hK ((α.length_reverse ()).trans_le hαK)
      (F.length_changeBase hd α.reverse hr0 hr1 γ)
    linarith
  · have h3 : V (cd F.dist (α.toFun ())) 0 1 + V (cd F.dist (α.toFun ())) 0 1 ≤
        ENNReal.ofReal (2 * K) := by
      rw [two_mul, ENNReal.ofReal_add hK hK]; gcongr
    have := F.realLength_le_of (γ := (F.baseHomotopy hd α hα1 (s, γ)).1) (γ' := γ.1)
      (by positivity : 0 ≤ 2 * K) h3
      ((F.length_baseHomotopy hd α hα1 (s, γ)).trans_eq (by ring))
    linarith

end BasePoint

/-! ### A convex set: loops that start in it -/

section Convex

variable {A : Set M} {u : M} (hu : u ∈ A) (β : F.CurveFamily A) (hβ0 : ∀ x, β.toFun x 0 = u)
  (hβ1 : ∀ x, β.toFun x 1 = x) (hβA : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, β.toFun x t ∈ A)

/-- The starting point. -/
def startPoint : C(I × F.loopsFrom A, A) :=
  ⟨fun p ↦ ⟨p.2.1.1 0, p.2.2⟩, Continuous.subtype_mk
    (F.evalZero.continuous.comp (continuous_subtype_val.comp continuous_snd)) _⟩

/-- The loops with a homotopy parameter. -/
def fromFamily (A : Set M) : F.CurveFamily (I × F.loopsFrom A) :=
  (CurveFamily.loops F).comp ⟨fun p ↦ p.2.1, by fun_prop⟩

include hβ1 in
theorem conjData_from : ConjData (β.comp (F.startPoint (A := A))) (F.fromFamily A)
    (fun p ↦ (p.1 : ℝ)) (fun p ↦ (1 - (p.1 : ℝ)) / 3) where
  cρ := by fun_prop
  cτ := by fun_prop
  ρ_nonneg p := p.1.2.1
  τ_nonneg p := div_nonneg (sub_nonneg.2 p.1.2.2) three_pos.le
  le_one p := by linarith
  start p := by
    rw [show (p.1 : ℝ) + 3 * ((1 - p.1) / 3) = 1 by ring]
    exact hβ1 _
  stop p := by
    rw [show (p.1 : ℝ) + 3 * ((1 - p.1) / 3) = 1 by ring]
    exact (hβ1 _).trans (CurveFamily.loops_closed p.2.1)

/-- The homotopy from the conjugated loop to the loop. -/
def fromHomotopy : C(I × F.loopsFrom A, F.LoopSpace) := (F.conjData_from β hβ1).toLoops hd

theorem fromHomotopy_start (p : I × F.loopsFrom A) :
    (F.fromHomotopy hd β hβ1 p).1 0 = β.toFun (F.startPoint p) (p.1 : ℝ) :=
  (F.conjData_from β hβ1).toLoops_start hd p

theorem fromHomotopy_one (γ : F.loopsFrom A) : F.fromHomotopy hd β hβ1 (1, γ) = γ.1 :=
  F.loop_ext fun _ ht ↦ (F.conjData_from β hβ1).toLoops_eq hd (z := (1, γ)) (by simp) ht

theorem length_fromHomotopy (p : I × F.loopsFrom A) :
    F.length (F.fromHomotopy hd β hβ1 p).1 ≤
      2 * V (cd F.dist (β.toFun (F.startPoint p))) 0 1 + F.length p.2.1.1 := by
  rw [F.length_eq_V p.2.1.1]
  exact (F.conjData_from β hβ1).length_toLoops hd p

include hd hu hβ0 hβ1 hβA in
/-- The two properties pass from the loops based at `u` to the loops that start in the convex
set. -/
theorem convex_transfer {k : Type} [Field k] (hom : HomotopyInvariance k) {K : ℝ} (hK : 0 ≤ K)
    (hβK : ∀ x, V (cd F.dist (β.toFun x)) 0 1 ≤ ENNReal.ofReal K) {D χ E : ℝ} (hD : 0 ≤ D)
    (h1 : FillingProperty k F.realLength (F.basedLoops u) D)
    (h2 : ResonanceProperty k F.realLength (F.basedLoops u) χ E) :
    FillingProperty k F.realLength (F.loopsFrom A) (D + 2 * (2 * K)) ∧
      ResonanceProperty k F.realLength (F.loopsFrom A) χ (E + 2 * K) := by
  let f : C(F.loopsFrom A, F.basedLoops u) :=
    ⟨fun γ ↦ ⟨F.fromHomotopy hd β hβ1 (0, γ), (F.fromHomotopy_start hd β hβ1 (0, γ)).trans (hβ0 _)⟩,
      Continuous.subtype_mk ((ContinuousMap.continuous _).comp (.prodMk_right 0)) _⟩
  let g : C(F.basedLoops u, F.loopsFrom A) := incl fun γ (hγ : γ.1 0 = u) ↦ by
    change γ.1 0 ∈ A; rwa [hγ]
  have hmem : ∀ p : I × F.loopsFrom A, F.fromHomotopy hd β hβ1 p ∈ F.loopsFrom A := fun p ↦ by
    change (F.fromHomotopy hd β hβ1 p).1 0 ∈ A
    rw [F.fromHomotopy_start hd β hβ1 p]
    exact hβA _ _ p.1.2
  let H : C(I × F.loopsFrom A, F.loopsFrom A) :=
    ⟨fun p ↦ ⟨F.fromHomotopy hd β hβ1 p, hmem p⟩,
      (F.fromHomotopy hd β hβ1).continuous.subtype_mk hmem⟩
  have hlen : ∀ p : I × F.loopsFrom A,
      F.realLength (F.fromHomotopy hd β hβ1 p) ≤ F.realLength p.2.1 + 2 * K := fun p ↦
    F.realLength_le_of hK (hβK _) (F.length_fromHomotopy hd β hβ1 p)
  exact transfer hom (by positivity : 0 ≤ 2 * K) f g H (fun _ ↦ rfl)
    (fun γ ↦ Subtype.ext (F.fromHomotopy_one hd β hβ1 γ)) (fun γ ↦ hlen (0, γ))
    (fun γ ↦ le_add_of_nonneg_right (by positivity)) (fun s γ ↦ hlen (s, γ)) hD h1 h2

end Convex

/-! ### Paths of finite energy between two points -/

section Paths

/-- One path as a family over a point. -/
def onePath (f : ℝ → M) (hf : Continuous f) (hE : V (ce F.dist f) 0 1 ≠ ⊤) : F.CurveFamily Unit where
  toFun _ := f
  continuous' := hf.comp continuous_snd
  energy_ne_top _ := hE
  continuous_energy := continuous_const

/-- Two points are joined by a path of finite energy. -/
def Linked (x y : M) : Prop := ∃ α : F.CurveFamily Unit, α.toFun () 0 = x ∧ α.toFun () 1 = y

variable {F}

theorem Linked.symm {x y : M} (h : F.Linked x y) : F.Linked y x := by
  obtain ⟨α, h0, h1⟩ := h
  refine ⟨α.reverse, ?_, ?_⟩
  · change α.toFun () (1 - 0) = y; rw [sub_zero, h1]
  · change α.toFun () (1 - 1) = x; rw [sub_self, h0]

theorem Linked.trans {x y z : M} (h : F.Linked x y) (h' : F.Linked y z) : F.Linked x z := by
  obtain ⟨α, h0, h1⟩ := h
  obtain ⟨β, h2, h3⟩ := h'
  have hα : Continuous (α.toFun ()) := α.continuous'.comp (.prodMk_right ())
  have hβ : Continuous (β.toFun ()) := β.continuous'.comp (.prodMk_right ())
  let f : ℝ → M := fun t ↦ if t ≤ 1 / 2 then α.toFun () (0 + 2 * t) else β.toFun () (-1 + 2 * t)
  have hf : Continuous f := Continuous.if_le (hα.comp (by fun_prop)) (hβ.comp (by fun_prop))
    continuous_id continuous_const fun t ht ↦ by
      rw [show t = 1 / 2 from ht, show (0 : ℝ) + 2 * (1 / 2) = 1 by norm_num,
        show (-1 : ℝ) + 2 * (1 / 2) = 0 by norm_num, h1, h2]
  have e2 : ∀ t : ℝ, 1 / 2 ≤ t → f t = β.toFun () (-1 + 2 * t) := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | hlt
    · change (if _ then _ else _) = _
      rw [ite_eq_left_of_eq_true _ _ (by simp), show (0 : ℝ) + 2 * (1 / 2) = 1 by norm_num,
        show (-1 : ℝ) + 2 * (1 / 2) = 0 by norm_num, h1, h2]
    · exact ite_eq_right_of_eq_false _ _ (by simpa using hlt)
  have e1 : ∀ t : ℝ, t ≤ 1 / 2 → f t = α.toFun () (0 + 2 * t) := fun t ht ↦
    ite_eq_left_of_eq_true _ _ (by simpa using ht)
  have hE : V (ce F.dist f) 0 1 ≠ ⊤ := by
    rw [← energy_add F.dist_triangle' f (m := 1 / 2) (by norm_num) (by norm_num)]
    have a1 : V (ce F.dist f) 0 (1 / 2) = _ :=
      (V_window_congr fun s t _ hst ht ↦ by simp only [ce, e1 s (hst.trans ht), e1 t ht]).trans
        (energy_window_affine (d := F.dist) (a := 0) (b := 1 / 2) (α.toFun ()) 0 (m := 2) two_pos)
    have a2 : V (ce F.dist f) (1 / 2) 1 = _ :=
      (V_window_congr fun s t hs hst _ ↦ by simp only [ce, e2 s hs, e2 t (hs.trans hst)]).trans
        (energy_window_affine (d := F.dist) (a := 1 / 2) (b := 1) (β.toFun ()) (-1) (m := 2) two_pos)
    rw [a1, a2]
    norm_num
    exact ⟨ENNReal.mul_ne_top (by simp) (α.energy_ne_top ()),
      ENNReal.mul_ne_top (by simp) (β.energy_ne_top ())⟩
  refine ⟨F.onePath f hf hE, ?_, ?_⟩
  · change f 0 = x
    rw [e1 0 (by norm_num)]; simpa using h0
  · change f 1 = z
    rw [e2 1 (by norm_num), show (-1 : ℝ) + 2 * 1 = 1 by norm_num, h3]

theorem HasConvexCover.linked [ConnectedSpace M] (hcov : F.HasConvexCover) (x y : M) :
    F.Linked x y := by
  obtain ⟨ι, _, U, hU, hUc, h⟩ := hcov
  have hloc : ∀ i, ∀ a ∈ U i, ∀ b ∈ U i, F.Linked a b := by
    intro i a ha b hb
    have hi : ∀ {c}, c ∈ U i → c ∈ ⋂ j ∈ ({i} : Finset ι), U j := fun hc ↦ by simpa using hc
    obtain ⟨u, -, β, -, h0, h1, -⟩ := h {i} (Finset.singleton_nonempty i) ⟨a, hi ha⟩
    have key : ∀ c ∈ U i, F.Linked u c := fun c hc ↦
      ⟨β.comp ⟨fun _ ↦ ⟨c, hi hc⟩, continuous_const⟩, h0 _, h1 _⟩
    exact (key a ha).symm.trans (key b hb)
  have hex : ∀ a, ∃ i, a ∈ U i := fun a ↦ Set.mem_iUnion.1 (hUc ▸ Set.mem_univ a)
  have hclopen : IsClopen {b | F.Linked x b} := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun a ha ↦ ?_),
      isOpen_iff_mem_nhds.2 fun a ha ↦ ?_⟩
    · obtain ⟨i, hi⟩ := hex a
      exact Filter.mem_of_superset ((hU i).mem_nhds hi) fun b hb hxb ↦
        ha (Linked.trans hxb (hloc i b hb a hi))
    · obtain ⟨i, hi⟩ := hex a
      exact Filter.mem_of_superset ((hU i).mem_nhds hi) fun b hb ↦
        Linked.trans ha (hloc i a hi b hb)
  obtain ⟨i, hi⟩ := hex x
  have hne : {b | F.Linked x b}.Nonempty := ⟨x, hloc i x hi x hi⟩
  have hall := hclopen.eq_univ hne
  exact (hall ▸ Set.mem_univ y : y ∈ {b | F.Linked x b})

end Paths

/-! ### All free loops -/

theorem iInter_loopsFrom {ι : Type} (U : ι → Set M) (J : Finset ι) :
    ⋂ i ∈ J, F.loopsFrom (U i) = F.loopsFrom (⋂ i ∈ J, U i) := by
  ext γ
  simp [loopsFrom]

include hd in
/-- The filling and resonance properties pass from the based loops to all free loops. -/
theorem free_of_based [T2Space M] [CompactSpace M] [ConnectedSpace M] {k : Type} [Field k]
    (hom : HomotopyInvariance k) (mv : MayerVietoris k F.LoopSpace) (hcov : F.HasConvexCover)
    (o : M) {χ D E : ℝ} (hχ : 0 < χ) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (h1 : FillingProperty k F.realLength (F.basedLoops o) D)
    (h2 : ResonanceProperty k F.realLength (F.basedLoops o) χ E) :
    ∃ D' ≥ 0, ∃ E' ≥ 0, FillingProperty k F.realLength Set.univ D' ∧
      ResonanceProperty k F.realLength Set.univ χ E' := by
  classical
  have hlink := hcov.linked o
  obtain ⟨ι, hι, U, hU, hUc, h⟩ := hcov
  have := Fintype.ofFinite ι
  have hpiece : ∀ J : Finset ι, ∃ D' ≥ (0 : ℝ), ∃ E' ≥ (0 : ℝ), J.Nonempty →
      FillingProperty k F.realLength (⋂ i ∈ J, F.loopsFrom (U i)) D' ∧
        ResonanceProperty k F.realLength (⋂ i ∈ J, F.loopsFrom (U i)) χ E' := by
    intro J
    by_cases hJ : J.Nonempty
    swap
    · exact ⟨0, le_rfl, 0, le_rfl, fun h ↦ absurd h hJ⟩
    rw [F.iInter_loopsFrom]
    rcases (⋂ i ∈ J, U i).eq_empty_or_nonempty with he | hne
    · refine ⟨0, le_rfl, 0, le_rfl, fun _ ↦ ?_⟩
      have : F.loopsFrom (⋂ i ∈ J, U i) = ∅ := by rw [he]; rfl
      rw [this]
      exact properties_empty χ
    · obtain ⟨u, hu, β, K, h0, hb1, hbA, hbK⟩ := h J hJ hne
      obtain ⟨α, ha0, ha1⟩ := hlink u
      set L := (V (cd F.dist (α.toFun ())) 0 1).toReal
      have hαK : V (cd F.dist (α.toFun ())) 0 1 ≤ ENNReal.ofReal L :=
        (ENNReal.ofReal_toReal (Partition.length_ne_top (α.energy_ne_top ()) le_rfl zero_le_one
          le_rfl)).ge
      have hL : 0 ≤ L := ENNReal.toReal_nonneg
      obtain ⟨p1, p2⟩ := F.based_transfer hd α ha0 ha1 hom hL hαK hD h1 h2
      have hbK' : ∀ x, V (cd F.dist (β.toFun x)) 0 1 ≤ ENNReal.ofReal (max K 0) := fun x ↦
        (hbK x).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      obtain ⟨q1, q2⟩ := F.convex_transfer hd hu β h0 hb1 hbA hom (le_max_right K 0) hbK'
        (by positivity) p1 p2
      exact ⟨_, by positivity, _, by positivity, fun _ ↦ ⟨q1, q2⟩⟩
  choose D' hD' E' hE' hp using hpiece
  refine cover_induction k F.realLength mv (F.isOpen_realLength_lt hd) (fun _ ↦ ENNReal.toReal_nonneg)
    (fun i ↦ F.loopsFrom (U i)) (fun i ↦ (hU i).preimage F.evalZero.continuous) ?_ hχ
    (Finset.sum_nonneg fun J _ ↦ hD' J) (Finset.sum_nonneg fun J _ ↦ hE' J)
    (fun J hJ ↦ (hp J hJ).1.mono (hD' J)
      (Finset.single_le_sum (fun J _ ↦ hD' J) (Finset.mem_univ J)))
    (fun J hJ ↦ (hp J hJ).2.mono (Finset.single_le_sum (fun J _ ↦ hE' J) (Finset.mem_univ J)))
  refine Set.eq_univ_of_forall fun γ ↦ ?_
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hUc ▸ Set.mem_univ (γ.1 0) : γ.1 0 ∈ ⋃ i, U i)
  exact Set.mem_iUnion.2 ⟨i, hi⟩

include hd in
/-- **Lemma 4.1** from its based form. -/
theorem fillingBound_of_based [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (hom : ∀ (p : ℕ) [Fact p.Prime], HomotopyInvariance (ZMod p))
    (mv : ∀ (p : ℕ) [Fact p.Prime], MayerVietoris (ZMod p) F.LoopSpace)
    (hcov : F.HasConvexCover) (o : M)
    (hb : ∃ C > (0 : ℝ), ∃ bad : Finset ℕ, ∀ (p : ℕ) [Fact p.Prime], p ∉ bad →
      ∃ χ > (0 : ℝ), χ ≤ C ∧ ∃ D ≥ (0 : ℝ), ∃ E ≥ (0 : ℝ),
        FillingProperty (ZMod p) F.realLength (F.basedLoops o) D ∧
        ResonanceProperty (ZMod p) F.realLength (F.basedLoops o) χ E) :
    ∃ C > (0 : ℝ), ∃ bad : Finset ℕ, ∀ (p : ℕ) [Fact p.Prime], p ∉ bad →
      ∃ D ≥ (0 : ℝ), ∃ E ≥ (0 : ℝ), ∀ (j : ℕ) (a : ℝ≥0∞) (ha : 0 < a),
        (ENNReal.ofReal (C * j + E) < a → Function.Surjective (F.levelMap (ZMod p) ha le_top j)) ∧
        LinearMap.ker (F.levelMap (ZMod p) ha le_top j) ≤
          LinearMap.ker (F.levelMap (ZMod p) ha (le_self_add : a ≤ a + ENNReal.ofReal D) j) := by
  obtain ⟨C, hC, bad, h⟩ := hb
  refine ⟨C, hC, bad, fun p _ hp ↦ ?_⟩
  obtain ⟨χ, hχ, hχC, D, hD, E, hE, h1, h2⟩ := h p hp
  obtain ⟨D', hD', E', hE', h3, h4⟩ := F.free_of_based hd (hom p) (mv p) hcov o hχ hD hE h1 h2
  exact F.energy_of_length hd (ZMod p) (hom p) hχ hχC hD' hE' h3 h4

end RecipLen.FinslerMetric
