-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Fixed.Poly
public import RecipLen.Fixed.Support

/-!
The paths which end at a fixed point: contraction of every level, and the maps between the parts
over small sets given by attaching a path in front.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology unitInterval

noncomputable section

namespace RecipLen

namespace FinslerMetric

open Partition Fixed

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

/-- The paths of finite energy which end at `o`. -/
def PathTo (o : M) : Type := {γ : F.PathSpace // γ.1 1 = o}

instance (o : M) : TopologicalSpace (F.PathTo o) := instTopologicalSpaceSubtype

variable {F} {o : M}

/-- the starting point -/
def st (ξ : F.PathTo o) : M := ξ.1.1 0

variable (F o) in
/-- the length, as a function on the paths which end at `o` -/
def tlen (ξ : F.PathTo o) : ℝ := F.plen ξ.1

variable (F o) in
/-- the paths which start in `V` and end at `o` -/
def PV (V : Set M) : Set (F.PathTo o) := {ξ | st ξ ∈ V}

theorem continuous_fst' : Continuous fun ξ : F.PathTo o ↦ ξ.1 := continuous_subtype_val

theorem continuous_st : Continuous (st : F.PathTo o → M) :=
  (continuous_eval_const (0 : I)).comp (F.p_continuous_val.comp continuous_fst')

theorem isOpen_PV {V : Set M} (hV : IsOpen V) : IsOpen (PV F o V) := hV.preimage continuous_st

theorem isOpen_tlen (hd : F.DistInducesTopology) (a : ℝ) : IsOpen {ξ | tlen F o ξ < a} :=
  isOpen_lt ((F.continuous_plen hd).comp continuous_fst') continuous_const

theorem tlen_nonneg (ξ : F.PathTo o) : 0 ≤ tlen F o ξ := F.plen_nonneg _

theorem continuousOn_to {X : Type} [TopologicalSpace X] {f : X → F.PathTo o} {D : Set X}
    (h : ContinuousOn (fun x ↦ (f x).1) D) : ContinuousOn f D :=
  Topology.IsInducing.subtypeVal.continuousOn_iff.2 h

/-! ### Cutting off the beginning -/

open Classical in
/-- the part of the path after the time `a` -/
def tailP (a : ℝ) (ξ : F.PathTo o) : F.PathTo o :=
  if h : 0 ≤ a ∧ a ≤ 1 then ⟨F.sub a 1 ξ.1, by
    rw [F.sub_one' h.1 h.2 le_rfl, pc_one]; exact ξ.2⟩ else ξ

theorem tailP_val {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (ξ : F.PathTo o) :
    (tailP a ξ).1 = F.sub a 1 ξ.1 := by
  have e : tailP a ξ = ⟨F.sub a 1 ξ.1, _⟩ := dite_eq_left ⟨h0, h1⟩
  rw [e]

theorem tailP_zero (ξ : F.PathTo o) : tailP 0 ξ = ξ :=
  Subtype.ext ((tailP_val le_rfl zero_le_one ξ).trans (F.sub_whole _))

theorem st_tailP {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (ξ : F.PathTo o) :
    st (tailP a ξ) = pc ξ.1.1 a := by
  rw [st, tailP_val h0 h1, F.sub_zero' h0 h1 le_rfl]

theorem tlen_tailP {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (ξ : F.PathTo o) :
    tlen F o (tailP a ξ) ≤ tlen F o ξ := by
  rw [tlen, tailP_val h0 h1]; exact F.plen_sub_le h0 h1 le_rfl _

theorem continuousOn_tailP (hd : F.DistInducesTopology) {X : Type} [TopologicalSpace X] {D : Set X}
    {a : X → ℝ} {f : X → F.PathTo o} (ha : ContinuousOn a D) (hf : ContinuousOn f D)
    (h0 : ∀ x ∈ D, 0 ≤ a x) (h1 : ∀ x ∈ D, a x ≤ 1) :
    ContinuousOn (fun x ↦ tailP (a x) (f x)) D := by
  refine continuousOn_to ?_
  rw [continuousOn_iff_continuous_domRestrict] at ha hf ⊢
  have e : D.domRestrict (fun x ↦ (tailP (a x) (f x)).1) =
      fun x : D ↦ F.sub (D.domRestrict a x) 1 (D.domRestrict f x).1 :=
    funext fun x ↦ tailP_val (h0 x x.2) (h1 x x.2) _
  rw [e]
  exact F.continuous_sub hd ha continuous_const (continuous_fst'.comp hf) (fun x ↦ h0 x x.2)
    (fun x ↦ h1 x x.2) fun _ ↦ le_rfl

/-! ### Attaching a path in front -/

open Classical in
/-- the path `φ x` followed by `ξ`, where `x` is the starting point of `ξ` -/
def att (p : ℝ) (φ : M → F.PathSpace) (ξ : F.PathTo o) : F.PathTo o :=
  if h : 0 < p ∧ p < 1 ∧ (φ (st ξ)).1 1 = st ξ then ⟨F.cat p (φ (st ξ)) ξ.1, by
    rw [F.cat_one h.1 h.2.1 h.2.2]; exact ξ.2⟩ else ξ

section Att

variable {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {φ : M → F.PathSpace} {ξ : F.PathTo o}
  (h : (φ (st ξ)).1 1 = st ξ)

include hp0 hp1 h

theorem att_val : (att p φ ξ).1 = F.cat p (φ (st ξ)) ξ.1 := by
  have e : att p φ ξ = ⟨F.cat p (φ (st ξ)) ξ.1, _⟩ := dite_eq_left ⟨hp0, hp1, h⟩
  rw [e]

theorem st_att : st (att p φ ξ) = (φ (st ξ)).1 0 := by
  rw [st, att_val hp0 hp1 h, F.cat_zero hp0 hp1 h]

theorem tlen_att : tlen F o (att p φ ξ) = F.plen (φ (st ξ)) + tlen F o ξ := by
  rw [tlen, att_val hp0 hp1 h, F.plen_cat hp0 hp1 h]; rfl

/-- Cutting off what was attached gives the path back. -/
theorem tail_att : tailP p (att p φ ξ) = ξ := by
  apply Subtype.ext
  rw [tailP_val hp0.le hp1.le, att_val hp0 hp1 h]
  refine F.path_ext fun u hu hu' ↦ ?_
  have h1p : 0 < 1 - p := by linarith
  rw [F.pc_sub hp0.le hp1.le le_rfl _ hu hu', F.pc_cat_right hp0 hp1 h (by nlinarith) (by nlinarith)]
  congr 1
  field_simp
  ring

end Att

theorem att_congr {p : ℝ} {φ τ : M → F.PathSpace} {ξ : F.PathTo o} (h : φ (st ξ) = τ (st ξ)) :
    att p φ ξ = att p τ ξ := by
  by_cases hc : 0 < p ∧ p < 1 ∧ (φ (st ξ)).1 1 = st ξ
  · apply Subtype.ext
    have hc' : (τ (st ξ)).1 1 = st ξ := by rw [← h]; exact hc.2.2
    rw [att_val hc.1 hc.2.1 hc.2.2, att_val hc.1 hc.2.1 hc', h]
  · have hc' : ¬ (0 < p ∧ p < 1 ∧ (τ (st ξ)).1 1 = st ξ) := by rw [← h]; exact hc
    have e1 : att p φ ξ = ξ := dite_eq_right hc
    have e2 : att p τ ξ = ξ := dite_eq_right hc'
    rw [e1, e2]

/-- `φ x` is a path from a point of `W` to `x`, for `x ∈ V`, continuous in `x`, of length `≤ K`. -/
structure Fam (V W : Set M) (K : ℝ) (φ : M → F.PathSpace) : Prop where
  cont : ContinuousOn φ V
  fin : ∀ x ∈ V, (φ x).1 1 = x
  ini : ∀ x ∈ V, (φ x).1 0 ∈ W
  len : ∀ x ∈ V, F.plen (φ x) ≤ K

/-- `R` contains all paths which start in `W` and are at most `K` longer than a member of `D`. -/
def Above (W : Set M) (K : ℝ) (D R : Set (F.PathTo o)) : Prop :=
  ∀ ξ ∈ D, ∀ η ∈ PV F o W, tlen F o η ≤ tlen F o ξ + K → η ∈ R

theorem Above.mono {W : Set M} {K K' : ℝ} {D R : Set (F.PathTo o)} (h : Above W K' D R)
    (hK : K ≤ K') : Above W K D R := fun ξ hξ η hη hl ↦ h ξ hξ η hη (by linarith)

theorem above_below (V W : Set M) {K a b : ℝ} (h : a + K ≤ b) :
    Above W K (below (tlen F o) (PV F o V) a) (below (tlen F o) (PV F o W) b) := by
  rintro ξ ⟨-, hξ⟩ η hη hl
  have hξ' : tlen F o ξ < a := hξ
  exact ⟨hη, show tlen F o η < b by linarith⟩

theorem above_all (V W : Set M) (K : ℝ) : Above W K (PV F o V) (PV F o W) :=
  fun _ _ _ hη _ ↦ hη

section Homotopies

variable (hd : F.DistInducesTopology) {k : Type} [Field k] (hom : HomotopyInvariance k)

theorem continuousOn_att {X : Type} [TopologicalSpace X] {D : Set X} {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {φ : X → M → F.PathSpace} {f : X → F.PathTo o} (hf : ContinuousOn f D)
    (hφ : ContinuousOn (fun x ↦ φ x (st (f x))) D)
    (h : ∀ x ∈ D, (φ x (st (f x))).1 1 = st (f x)) :
    ContinuousOn (fun x ↦ att p (φ x) (f x)) D := by
  refine continuousOn_to ?_
  rw [continuousOn_iff_continuous_domRestrict] at hf hφ ⊢
  have e : D.domRestrict (fun x ↦ (att p (φ x) (f x)).1) =
      fun x : D ↦ F.cat p (D.domRestrict (fun x ↦ φ x (st (f x))) x) (D.domRestrict f x).1 :=
    funext fun x ↦ att_val hp0 hp1 (h x x.2)
  rw [e]
  exact F.continuous_cat hp0 hp1 hφ (continuous_fst'.comp hf) fun x ↦ h x x.2

/-- Attaching a family is defined on the paths over `V`. -/
theorem Fam.ok {V W : Set M} {K : ℝ} {φ : M → F.PathSpace} (h : Fam V W K φ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {D R : Set (F.PathTo o)} (hD : D ⊆ PV F o V) (hR : Above W K D R) :
    Ok (att p φ) D R := by
  refine ⟨continuousOn_att (φ := fun _ ↦ φ) hp0 hp1 continuousOn_id
    (h.cont.comp continuous_st.continuousOn hD) fun ξ hξ ↦ h.fin _ (hD hξ), fun ξ hξ ↦ ?_⟩
  have h1 := h.fin _ (hD hξ)
  refine hR ξ hξ _ ?_ ?_
  · change st _ ∈ W
    rw [st_att hp0 hp1 h1]; exact h.ini _ (hD hξ)
  · rw [tlen_att hp0 hp1 h1]
    have := h.len _ (hD hξ)
    linarith

include hom in
/-- A homotopy of families gives a homotopy of the maps. -/
theorem homEq_family {V W : Set M} {K : ℝ} (φ : I → M → F.PathSpace)
    (hc : ContinuousOn (fun q : I × M ↦ φ q.1 q.2) (Set.univ ×ˢ V)) (h : ∀ s, Fam V W K (φ s))
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {D R : Set (F.PathTo o)} (hD : D ⊆ PV F o V)
    (hR : Above W K D R) : HomEq k (att p (φ 0)) (att p (φ 1)) D R := by
  refine HomEq.of_homotopy hom (fun s ξ ↦ att p (φ s) ξ) ?_ fun s ξ hξ ↦
    ((h s).ok hp0 hp1 hD hR).2 hξ
  refine continuousOn_att (φ := fun q : I × F.PathTo o ↦ φ q.1) (f := fun q ↦ q.2) hp0 hp1
    continuousOn_snd ?_ fun q hq ↦ (h q.1).fin _ (hD hq.2)
  exact hc.comp (f := fun q : I × F.PathTo o ↦ (q.1, st q.2))
    (continuous_fst.prodMk (continuous_st.comp continuous_snd)).continuousOn
    fun q hq ↦ ⟨trivial, hD hq.2⟩

theorem homEq_congr {V W : Set M} {K : ℝ} {φ τ : M → F.PathSpace} (h : Fam V W K φ)
    (e : ∀ x ∈ V, φ x = τ x) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {D R : Set (F.PathTo o)}
    (hD : D ⊆ PV F o V) (hR : Above W K D R) : HomEq k (att p φ) (att p τ) D R :=
  HomEq.of_eq (h.ok hp0 hp1 hD hR) fun ξ hξ ↦ att_congr (e _ (hD hξ))

include hd hom in
/-- Attaching paths which stay inside `V` is homotopic to the identity. -/
theorem homEq_inside {V : Set M} {K : ℝ} {c : M → F.PathSpace} (h : Fam V V K c)
    (hin : ∀ x ∈ V, ∀ t, (c x).1 t ∈ V) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {D R : Set (F.PathTo o)} (hD : D ⊆ PV F o V) (hR : Above V K D R) :
    HomEq k (att p c) (fun ξ ↦ ξ) D R := by
  have h0 : ∀ s : I, 0 ≤ p * s := fun s ↦ mul_nonneg hp0.le s.2.1
  have h1 : ∀ s : I, p * s ≤ p := fun s ↦ by nlinarith [s.2.2]
  have hK := HomEq.of_homotopy hom (D := D) (R := R) (fun (s : I) ξ ↦ tailP (p * s) (att p c ξ)) (by
    refine continuousOn_tailP hd (by fun_prop) ?_ (fun q _ ↦ h0 q.1) fun q _ ↦ (h1 q.1).trans hp1.le
    exact (h.ok hp0 hp1 hD hR).1.comp continuousOn_snd fun q hq ↦ hq.2) fun s ξ hξ ↦ by
      have hx := h.fin _ (hD hξ)
      refine hR ξ hξ _ ?_ ?_
      · change st _ ∈ V
        rw [st_tailP (h0 s) ((h1 s).trans hp1.le), att_val hp0 hp1 hx,
          F.pc_cat_left hp0 hp1 hx (h0 s) (h1 s)]
        exact hin _ (hD hξ) _
      · refine (tlen_tailP (h0 s) ((h1 s).trans hp1.le) _).trans ?_
        rw [tlen_att hp0 hp1 hx]
        have := h.len _ (hD hξ)
        linarith
  refine (HomEq.of_eq (h.ok hp0 hp1 hD hR) fun ξ _ ↦ ?_).trans
    (hK.trans (HomEq.of_eq hK.symm.choose fun ξ hξ ↦ ?_))
  · simp only [Set.Icc.coe_zero, mul_zero, tailP_zero]
  · simp only [Set.Icc.coe_one, mul_one]
    exact tail_att hp0 hp1 (h.fin _ (hD hξ))

include hd hom in
/-- The levels of the space of paths contract to the constant path. -/
theorem homEq_contract (a : ℝ) : HomEq k (fun ξ ↦ ξ) (tailP 1)
    (below (tlen F o) Set.univ a) (below (tlen F o) Set.univ a) := by
  have hK := HomEq.of_homotopy hom (D := below (tlen F o) Set.univ a)
    (R := below (tlen F o) Set.univ a) (fun (s : I) (ξ : F.PathTo o) ↦ tailP (s : ℝ) ξ)
    (continuousOn_tailP hd (by fun_prop) continuousOn_snd (fun q _ ↦ q.1.2.1) fun q _ ↦ q.1.2.2)
    fun s ξ hξ ↦ ⟨trivial, lt_of_le_of_lt (tlen_tailP s.2.1 s.2.2 ξ) hξ.2⟩
  refine (HomEq.of_eq (ok_incl subset_rfl) fun ξ _ ↦ ?_).trans hK
  exact (tailP_zero ξ).symm

variable (G : F.ShortGeodesics)

include hd hom G in
/-- Over a set which contracts inside itself along paths, any two families of paths from the same
point give homotopic maps. -/
theorem homEq_any [SimplyConnectedSpace M] {V W : Set M} {w u : M} (hw : w ∈ W) {Kc K : ℝ}
    {c : M → F.PathSpace} (hc : Fam V {u} Kc c) (hin : ∀ x ∈ V, ∀ t, (c x).1 t ∈ V)
    {φ τ : M → F.PathSpace} (hφ : Fam V {w} K φ) (hτ : Fam V {w} K τ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) : ∃ K' : ℝ, 0 ≤ K' ∧ ∀ D R : Set (F.PathTo o), D ⊆ PV F o V → Above W K' D R →
      HomEq k (att p φ) (att p τ) D R := by
  rcases V.eq_empty_or_nonempty with hV | ⟨x₀, hx₀⟩
  · refine ⟨0, le_rfl, fun D R hD _ ↦ ?_⟩
    have hD' : D = ∅ := Set.eq_empty_of_forall_notMem fun ξ hξ ↦ by
      have := hD hξ
      rw [hV] at this
      exact this
    subst hD'
    refine ⟨⟨continuousOn_empty _, Set.mapsTo_empty _ _⟩, ⟨continuousOn_empty _, Set.mapsTo_empty _ _⟩,
      fun j z ↦ ?_⟩
    have := subsingleton_empty (k := k) (X := F.PathTo o) j
    rw [Subsingleton.elim z 0, map_zero, map_zero]
  have hu : u ∈ V := by
    have h1 := hin x₀ hx₀ 0
    rwa [show (c x₀).1 0 = u from hc.ini x₀ hx₀] at h1
  have hK0 : 0 ≤ K := (F.plen_nonneg _).trans (hφ.len u hu)
  have hKc0 : 0 ≤ Kc := (F.plen_nonneg _).trans (hc.len u hu)
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  have h2' : (1 : ℝ) / 2 < 1 := by norm_num
  have hpc1 : ∀ x ∈ V, pc (c x).1 1 = x := fun x hx ↦ (pc_one _).trans (hc.fin x hx)
  have hpc0 : ∀ x ∈ V, pc (c x).1 0 = u := fun x hx ↦ (pc_zero _).trans (hc.ini x hx)
  have hcc : Continuous fun q : I × V ↦ c q.2 :=
    (continuousOn_iff_continuous_domRestrict.1 hc.cont).comp continuous_snd
  -- reduction of a continuity statement on `univ ×ˢ V` to the subtype
  have red : ∀ f : I × M → F.PathSpace, (Continuous fun q : I × V ↦ f (q.1, q.2)) →
      ContinuousOn f (Set.univ ×ˢ V) := fun f hf ↦ by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hf.comp (f := fun q : ((Set.univ : Set I) ×ˢ V : Set (I × M)) ↦
      ((q.1.1, ⟨q.1.2, q.2.2⟩) : I × V)) (by fun_prop)
  -- first part: insert the way back and forth along `c`
  have step1 : ∀ τ : M → F.PathSpace, Fam V {w} K τ → ∀ D R : Set (F.PathTo o), D ⊆ PV F o V →
      Above W (K + Kc) D R → HomEq k (att p τ) (att p fun x ↦ F.cat (1 / 2) (τ u) (c x)) D R := by
    intro τ hτ D R hD hR
    have hτc : Continuous fun x : V ↦ τ x := continuousOn_iff_continuous_domRestrict.1 hτ.cont
    have hτs : Continuous fun q : I × V ↦ τ q.2 := hτc.comp continuous_snd
    have e1 : ∀ x ∈ V, (τ x).1 1 = (F.sub 1 1 (c x)).1 0 := fun x hx ↦ by
      rw [hτ.fin x hx, F.sub_zero' zero_le_one le_rfl le_rfl, hpc1 x hx]
    have l1 : ∀ x ∈ V, F.plen (F.cat (1 / 2) (τ x) (F.sub 1 1 (c x))) ≤ K + Kc := fun x hx ↦ by
      rw [F.plen_cat h2 h2' (e1 x hx)]
      have := F.plen_sub_le zero_le_one le_rfl le_rfl (c x)
      linarith [hτ.len x hx, hc.len x hx]
    have a0 : ∀ s : I, (0 : ℝ) ≤ 1 - s / 2 := fun s ↦ by linarith [s.2.2]
    have a1 : ∀ s : I, (1 : ℝ) - s / 2 ≤ 1 := fun s ↦ by linarith [s.2.1]
    have a2 : ∀ s : I, (1 : ℝ) / 2 ≤ 1 - s / 2 := fun s ↦ by linarith [s.2.2]
    have H1 := homEq_family hom (W := W) (K := K + Kc) (fun (s : I) x ↦
      F.sub 0 (1 - s / 2) (F.cat (1 / 2) (τ x) (F.sub 1 1 (c x)))) (red _ (by
        refine F.continuous_sub hd continuous_const (by fun_prop) (F.continuous_cat h2 h2' hτs
          (F.continuous_sub hd continuous_const continuous_const hcc (fun _ ↦ zero_le_one)
            (fun _ ↦ le_rfl) fun _ ↦ le_rfl) fun q ↦ e1 _ q.2.2) (fun _ ↦ le_rfl)
          (fun q ↦ a0 q.1) fun q ↦ a1 q.1)) (fun s ↦
      { cont := by
          rw [continuousOn_iff_continuous_domRestrict]
          exact F.continuous_sub hd continuous_const continuous_const (F.continuous_cat h2 h2' hτc
            (F.continuous_sub hd continuous_const continuous_const
              (continuousOn_iff_continuous_domRestrict.1 hc.cont) (fun _ ↦ zero_le_one)
            (fun _ ↦ le_rfl) fun _ ↦ le_rfl) fun q ↦ e1 _ q.2) (fun _ ↦ le_rfl)
            (fun q ↦ a0 s) fun q ↦ a1 s
        fin := fun x hx ↦ by
          rw [F.sub_one' le_rfl (a0 s) (a1 s), F.pc_cat_right h2 h2' (e1 x hx) (a2 s) (a1 s),
            F.pc_sub zero_le_one le_rfl le_rfl _ (by linarith [a2 s]) (by linarith [a1 s])]
          simpa using hpc1 x hx
        ini := fun x hx ↦ by
          rw [F.sub_zero' le_rfl (a0 s) (a1 s), pc_zero, F.cat_zero h2 h2' (e1 x hx),
            show (τ x).1 0 = w from hτ.ini x hx]
          exact hw
        len := fun x hx ↦ (F.plen_sub_le le_rfl (a0 s) (a1 s) _).trans (l1 x hx) }) hp0 hp1 hD hR
    -- slide the end of `τ` along `c`
    have b0 : ∀ s : I, (0 : ℝ) ≤ 1 - s := fun s ↦ by linarith [s.2.2]
    have b1 : ∀ s : I, (1 : ℝ) - s ≤ 1 := fun s ↦ by linarith [s.2.1]
    have hinV : ∀ x ∈ V, ∀ t : ℝ, pc (c x).1 t ∈ V := fun x hx t ↦ hin x hx _
    have e2 : ∀ s : I, ∀ x ∈ V, (τ (pc (c x).1 (1 - s))).1 1 = (F.sub (1 - s) 1 (c x)).1 0 :=
      fun s x hx ↦ by rw [hτ.fin _ (hinV x hx _), F.sub_zero' (b0 s) (b1 s) le_rfl]
    have cts : Continuous fun q : I × V ↦
        F.cat (1 / 2) (τ (pc (c q.2).1 (1 - q.1))) (F.sub (1 - q.1) 1 (c q.2)) := by
      refine F.continuous_cat h2 h2' ?_ (F.continuous_sub hd (by fun_prop) continuous_const hcc
        (fun q ↦ b0 q.1) (fun q ↦ b1 q.1) fun _ ↦ le_rfl) fun q ↦ e2 q.1 _ q.2.2
      exact hτ.cont.comp_continuous (f := fun q : I × V ↦ pc (c q.2).1 (1 - q.1))
        (F.continuous_ppc.comp (hcc.prodMk (by fun_prop))) fun q ↦ hinV _ q.2.2 _
    have H2 := homEq_family hom (W := W) (K := K + Kc) (fun (s : I) x ↦
      F.cat (1 / 2) (τ (pc (c x).1 (1 - s))) (F.sub (1 - s) 1 (c x))) (red _ cts) (fun s ↦
      { cont := by
          rw [continuousOn_iff_continuous_domRestrict]
          exact cts.comp (f := fun x : V ↦ (s, x)) (by fun_prop)
        fin := fun x hx ↦ by
          rw [F.cat_one h2 h2' (e2 s x hx), F.sub_one' (b0 s) (b1 s) le_rfl, hpc1 x hx]
        ini := fun x hx ↦ by
          rw [F.cat_zero h2 h2' (e2 s x hx),
            show (τ (pc (c x).1 (1 - s))).1 0 = w from hτ.ini _ (hinV x hx _)]
          exact hw
        len := fun x hx ↦ by
          rw [F.plen_cat h2 h2' (e2 s x hx)]
          have := F.plen_sub_le (b0 s) (b1 s) le_rfl (c x)
          linarith [hτ.len _ (hinV x hx (1 - s)), hc.len x hx] }) hp0 hp1 hD hR
    have hτW : Fam V W (K + Kc) τ := ⟨hτ.cont, hτ.fin, fun x hx ↦ by
      rw [show (τ x).1 0 = w from hτ.ini x hx]; exact hw, fun x hx ↦ by linarith [hτ.len x hx]⟩
    have G1 := homEq_congr (k := k) hτW (τ := fun x ↦
      F.sub 0 (1 - (1 : I) / 2) (F.cat (1 / 2) (τ x) (F.sub 1 1 (c x)))) (fun x hx ↦ by
        refine F.path_ext fun v hv hv' ↦ ?_
        have hh : (0 : ℝ) ≤ 1 - ((1 : I) : ℝ) / 2 := a0 1
        have hh' : (1 : ℝ) - ((1 : I) : ℝ) / 2 ≤ 1 := a1 1
        rw [F.pc_sub le_rfl hh hh' _ hv hv', F.pc_cat_left h2 h2' (e1 x hx)
          (by simp; linarith) (by simp; linarith)]
        congr 1
        simp
        ring) hp0 hp1 hD hR
    have O1 := H1.choose
    have G2 : HomEq k (att p fun x ↦ F.sub 0 (1 - (0 : I) / 2)
        (F.cat (1 / 2) (τ x) (F.sub 1 1 (c x))))
        (att p fun x ↦ F.cat (1 / 2) (τ (pc (c x).1 (1 - (0 : I)))) (F.sub (1 - (0 : I)) 1 (c x)))
        D R := HomEq.of_eq O1 fun ξ hξ ↦ by
      have hx := hD hξ
      have : F.sub 0 (1 - (0 : I) / 2) (F.cat (1 / 2) (τ (st ξ)) (F.sub 1 1 (c (st ξ)))) =
          F.cat (1 / 2) (τ (pc (c (st ξ)).1 (1 - (0 : I)))) (F.sub (1 - (0 : I)) 1 (c (st ξ))) := by
        simp only [Set.Icc.coe_zero, zero_div, _root_.sub_zero, F.sub_whole, hpc1 _ hx]
      exact att_congr this
    have G3 : HomEq k (att p fun x ↦ F.cat (1 / 2) (τ (pc (c x).1 (1 - (1 : I))))
        (F.sub (1 - (1 : I)) 1 (c x))) (att p fun x ↦ F.cat (1 / 2) (τ u) (c x)) D R :=
      HomEq.of_eq H2.symm.choose fun ξ hξ ↦ by
      have hx := hD hξ
      have : F.cat (1 / 2) (τ (pc (c (st ξ)).1 (1 - (1 : I)))) (F.sub (1 - (1 : I)) 1 (c (st ξ))) =
          F.cat (1 / 2) (τ u) (c (st ξ)) := by
        simp only [Set.Icc.coe_one, sub_self, F.sub_whole, hpc0 _ hx]
      exact att_congr this
    exact G1.trans (H1.symm.trans (G2.trans (H2.trans G3)))
  -- second part: the two paths `φ u`, `τ u` are homotopic
  obtain ⟨γ, hγ⟩ := G.joined hd (x := w) (y := u) (α := φ u) (β := τ u)
    ⟨hφ.ini u hu, hφ.fin u hu⟩ ⟨hτ.ini u hu, hτ.fin u hu⟩
  obtain ⟨B, hB⟩ := (isCompact_range ((F.continuous_plen hd).comp γ.continuous)).bddAbove
  have hB' : ∀ s, F.plen (γ s) ≤ B := fun s ↦ hB ⟨s, rfl⟩
  have hB0 : 0 ≤ B := (F.plen_nonneg _).trans (hB' 0)
  refine ⟨K + B + Kc, by positivity, fun D R hD hR ↦ ?_⟩
  have e3 : ∀ s, ∀ x ∈ V, (γ s).1 1 = (c x).1 0 := fun s x hx ↦ by
    rw [(hγ s).2]; exact (hc.ini x hx).symm
  have cts : Continuous fun q : I × V ↦ F.cat (1 / 2) (γ q.1) (c q.2) :=
    F.continuous_cat h2 h2' (γ.continuous.comp continuous_fst) hcc fun q ↦ e3 q.1 _ q.2.2
  have H3 := homEq_family hom (W := W) (K := B + Kc) (fun (s : I) x ↦ F.cat (1 / 2) (γ s) (c x))
    (red _ cts) (fun s ↦
      { cont := by
          rw [continuousOn_iff_continuous_domRestrict]
          exact cts.comp (f := fun x : V ↦ (s, x)) (by fun_prop)
        fin := fun x hx ↦ by rw [F.cat_one h2 h2' (e3 s x hx), hc.fin x hx]
        ini := fun x hx ↦ by rw [F.cat_zero h2 h2' (e3 s x hx), (hγ s).1]; exact hw
        len := fun x hx ↦ by
          rw [F.plen_cat h2 h2' (e3 s x hx)]
          linarith [hB' s, hc.len x hx] }) hp0 hp1 hD (hR.mono (by linarith))
  simp only [γ.source, γ.target] at H3
  exact (step1 φ hφ D R hD (hR.mono (by linarith))).trans
    (H3.trans (step1 τ hτ D R hD (hR.mono (by linarith))).symm)

end Homotopies

/-- Attaching two paths one after the other. -/
theorem att_att {β : F.PathSpace} {φ : M → F.PathSpace} {ξ : F.PathTo o}
    (h : (φ (st ξ)).1 1 = st ξ) (hβ : β.1 1 = (φ (st ξ)).1 0) :
    att (1 / 2) (fun _ ↦ β) (att (1 / 2) φ ξ) =
      att (3 / 4) (fun x ↦ F.cat (2 / 3) β (φ x)) ξ := by
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  have h2' : (1 : ℝ) / 2 < 1 := by norm_num
  have h3 : (0 : ℝ) < 2 / 3 := by norm_num
  have h3' : (2 : ℝ) / 3 < 1 := by norm_num
  have h4 : (0 : ℝ) < 3 / 4 := by norm_num
  have h4' : (3 : ℝ) / 4 < 1 := by norm_num
  have e1 : β.1 1 = st (att (1 / 2) φ ξ) := by rw [st_att h2 h2' h, hβ]
  have e2 : (F.cat (2 / 3) β (φ (st ξ))).1 1 = st ξ := by rw [F.cat_one h3 h3' hβ, h]
  apply Subtype.ext
  rw [att_val (φ := fun _ ↦ β) h2 h2' e1, att_val (φ := fun x ↦ F.cat (2 / 3) β (φ x)) h4 h4' e2,
    att_val h2 h2' h]
  have e1' : β.1 1 = (F.cat (1 / 2) (φ (st ξ)) ξ.1).1 0 := by rw [F.cat_zero h2 h2' h, hβ]
  refine F.path_ext fun u hu hu' ↦ ?_
  rcases le_total u (1 / 2) with h5 | h5
  · rw [F.pc_cat_left h2 h2' e1' hu h5, F.pc_cat_left h4 h4' e2 hu (by linarith),
      F.pc_cat_left h3 h3' hβ (by linarith) (by linarith)]
    congr 1; ring
  · rw [F.pc_cat_right h2 h2' e1' h5 hu']
    rcases le_total u (3 / 4) with h6 | h6
    · rw [F.pc_cat_left h2 h2' h (by linarith) (by linarith), F.pc_cat_left h4 h4' e2 hu h6,
        F.pc_cat_right h3 h3' hβ (by linarith) (by linarith)]
      congr 1; ring
    · rw [F.pc_cat_right h2 h2' h (by linarith) (by linarith), F.pc_cat_right h4 h4' e2 h6 hu']
      congr 1; ring

end FinslerMetric

end RecipLen
