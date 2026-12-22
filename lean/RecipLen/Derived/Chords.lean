-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Cuts.Geometry
public import RecipLen.Fixed.Inputs
public import RecipLen.Surfaces.PathMetric
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-!
Paths of constant speed from short chords: a path whose length is the distance of its end points is
run through again proportionally to the distance from its start, and this depends continuously on the
end points.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace RecipLen.FinslerMetric

open Partition Cuts

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {F : FinslerMetric n M}

namespace ShortChords

variable (sg : ShortChords F)

/-- The pairs which are joined by a short chord. -/
abbrev Dom : Type := {p : M × M // F.dist p.1 p.2 < ENNReal.ofReal sg.ρ}

/-- The point of the chord at the time `t`. -/
def pnt (p : sg.Dom) (t : ℝ) : M := ext (sg.chord p).1 t

/-- The distance from the start of the chord. -/
def frm (p : sg.Dom) (t : ℝ) : ℝ := (F.dist p.1.1 (sg.pnt p t)).toReal

theorem pnt_zero (p : sg.Dom) : sg.pnt p 0 = p.1.1 :=
  (ext_of_mem _ ⟨le_rfl, zero_le_one⟩).trans (sg.source p)

theorem pnt_one (p : sg.Dom) : sg.pnt p 1 = p.1.2 :=
  (ext_of_mem _ ⟨zero_le_one, le_rfl⟩).trans (sg.target p)

theorem dist_ends_ne_top (p : sg.Dom) : F.dist p.1.1 p.1.2 ≠ ⊤ := (p.2.trans_le le_top).ne

/-- Two points of a chord cut the distance of the end points in three summands. -/
theorem three (p : sg.Dom) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    F.dist p.1.1 (sg.pnt p s) + F.dist (sg.pnt p s) (sg.pnt p t) + F.dist (sg.pnt p t) p.1.2 =
      F.dist p.1.1 p.1.2 := by
  refine le_antisymm ?_ ?_
  · have h1 : F.dist p.1.1 (sg.pnt p s) ≤ V (cd F.dist (ext (sg.chord p).1)) 0 s := by
      rw [← sg.pnt_zero p]; exact le_V (c := cd F.dist (ext (sg.chord p).1)) hs
    have h2 : F.dist (sg.pnt p s) (sg.pnt p t) ≤ V (cd F.dist (ext (sg.chord p).1)) s t :=
      le_V (c := cd F.dist (ext (sg.chord p).1)) hst
    have h3 : F.dist (sg.pnt p t) p.1.2 ≤ V (cd F.dist (ext (sg.chord p).1)) t 1 := by
      rw [← sg.pnt_one p]; exact le_V (c := cd F.dist (ext (sg.chord p).1)) ht
    refine (add_le_add (add_le_add h1 h2) h3).trans ?_
    refine (add_le_add_left (V_add_le hs hst) _).trans ((V_add_le (hs.trans hst) ht).trans ?_)
    exact (sg.len p).le
  · exact (F.dist_triangle' _ (sg.pnt p t) _).trans
      (add_le_add_left (F.dist_triangle' _ (sg.pnt p s) _) _)

theorem frm_ne_top (p : sg.Dom) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    F.dist p.1.1 (sg.pnt p t) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (sg.dist_ends_ne_top p) ?_
  rw [← sg.three p ht.1 le_rfl ht.2, add_assoc]
  exact le_self_add

/-- The distance between two points of a chord. -/
theorem dist_pnt (p : sg.Dom) {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hst : s ≤ t) : F.dist (sg.pnt p s) (sg.pnt p t) = ENNReal.ofReal (sg.frm p t - sg.frm p s) := by
  have h1 := sg.three p hs.1 hst ht.2
  have h2 := sg.three p ht.1 le_rfl ht.2
  rw [F.dist_self', add_zero] at h2
  have hfin : F.dist (sg.pnt p t) p.1.2 ≠ ⊤ := by
    refine ne_top_of_le_ne_top (sg.dist_ends_ne_top p) ?_
    rw [← h2]; exact le_add_self
  have h3 := (ENNReal.add_left_inj hfin).1 (h1.trans h2.symm)
  have hs1 := sg.frm_ne_top p hs
  have h4 : F.dist (sg.pnt p s) (sg.pnt p t) ≠ ⊤ :=
    ne_top_of_le_ne_top (sg.frm_ne_top p ht) (by rw [← h3]; exact le_add_self)
  have h5 : sg.frm p t = sg.frm p s + (F.dist (sg.pnt p s) (sg.pnt p t)).toReal := by
    unfold frm
    rw [← h3, ENNReal.toReal_add hs1 h4]
  rw [h5, add_sub_cancel_left, ENNReal.ofReal_toReal h4]

theorem frm_mono (p : sg.Dom) {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hst : s ≤ t) : sg.frm p s ≤ sg.frm p t := by
  have h1 := sg.three p hs.1 hst ht.2
  have h2 := sg.three p ht.1 le_rfl ht.2
  rw [F.dist_self', add_zero] at h2
  have hfin : F.dist (sg.pnt p t) p.1.2 ≠ ⊤ := by
    refine ne_top_of_le_ne_top (sg.dist_ends_ne_top p) ?_
    rw [← h2]; exact le_add_self
  have h3 := (ENNReal.add_left_inj hfin).1 (h1.trans h2.symm)
  exact ENNReal.toReal_mono (sg.frm_ne_top p ht) (by rw [← h3]; exact le_self_add)

theorem frm_zero (p : sg.Dom) : sg.frm p 0 = 0 := by
  rw [frm, pnt_zero, F.dist_self', ENNReal.toReal_zero]

theorem frm_one (p : sg.Dom) : sg.frm p 1 = (F.dist p.1.1 p.1.2).toReal := by
  rw [frm, pnt_one]

theorem continuous_pnt : Continuous fun q : sg.Dom × ℝ ↦ sg.pnt q.1 q.2 :=
  (F.continuous_pathVal.comp (sg.cont.comp continuous_fst)).eval
    (continuous_projIcc.comp continuous_snd)

section Reparametrize

variable [T2Space M] (hd : F.DistInducesTopology)

include hd

/-- The distance from the start determines the point of the chord. -/
theorem pnt_eq (p : sg.Dom) {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h : sg.frm p s = sg.frm p t) : sg.pnt p s = sg.pnt p t := by
  rcases le_total s t with hst | hst
  · refine hd.eq_of_dist_eq_zero ?_
    rw [sg.dist_pnt p hs ht hst, h, sub_self, ENNReal.ofReal_zero]
  · refine (hd.eq_of_dist_eq_zero ?_).symm
    rw [sg.dist_pnt p ht hs hst, h, sub_self, ENNReal.ofReal_zero]

omit [T2Space M] in
theorem continuous_frm : Continuous fun q : sg.Dom × unitInterval ↦ sg.frm q.1 q.2 := by
  have h : Continuous fun q : sg.Dom × unitInterval ↦ F.dist q.1.1.1 (sg.pnt q.1 q.2) :=
    (F.continuous_dist' hd).comp
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        (sg.continuous_pnt.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))))
  rw [continuous_iff_continuousAt]
  exact fun q ↦ (ENNReal.tendsto_toReal (sg.frm_ne_top q.1 q.2.2)).comp (h.tendsto q)

omit [T2Space M] in
/-- Every fraction of the distance is attained on the chord. -/
theorem exists_time (p : sg.Dom) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∃ t : unitInterval, sg.frm p t = s * (F.dist p.1.1 p.1.2).toReal := by
  have hc : Continuous fun t : unitInterval ↦ sg.frm p t :=
    (sg.continuous_frm hd).comp (continuous_const.prodMk continuous_id)
  have h0 : (0 : ℝ) ≤ (F.dist p.1.1 p.1.2).toReal := ENNReal.toReal_nonneg
  have := intermediate_value_univ (0 : unitInterval) 1 hc
  refine this ⟨?_, ?_⟩
  · change sg.frm p 0 ≤ _
    rw [sg.frm_zero]; exact mul_nonneg hs.1 h0
  · change _ ≤ sg.frm p 1
    rw [sg.frm_one]; exact mul_le_of_le_one_left h0 hs.2

variable [CompactSpace M]

include sg

/-- **A continuous family of paths of constant speed from short chords.** -/
theorem nonempty_shortGeodesics : Nonempty F.ShortGeodesics := by
  classical
  choose T hT using fun (p : sg.Dom) (s : unitInterval) ↦ sg.exists_time hd p s.2
  let S : M → M → ℝ → M := fun x y s ↦
    if h : F.dist x y < ENNReal.ofReal sg.ρ ∧ s ∈ Set.Icc (0 : ℝ) 1 then
      sg.pnt ⟨(x, y), h.1⟩ (T ⟨(x, y), h.1⟩ ⟨s, h.2⟩) else x
  have hS : ∀ (x y : M) (h : F.dist x y < ENNReal.ofReal sg.ρ) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1),
      S x y s = sg.pnt ⟨(x, y), h⟩ (T ⟨(x, y), h⟩ ⟨s, hs⟩) := fun x y h s hs ↦
    dite_eq_left (⟨h, hs⟩ : F.dist x y < ENNReal.ofReal sg.ρ ∧ s ∈ Set.Icc (0 : ℝ) 1)
  refine ⟨{ ρ := sg.ρ, ρ_pos := sg.ρ_pos, S := S, continuousOn := ?_, left := ?_, right := ?_,
            speed := ?_ }⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    let Z : Set ((M × M) × ℝ) := {q | F.dist q.1 q.2 < ENNReal.ofReal sg.ρ} ×ˢ Set.Icc 0 1
    let pz : Z → sg.Dom := fun z ↦ ⟨z.1.1, z.2.1⟩
    have hpz : Continuous pz := by
      refine Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _
    let K : Set ((Z × M) × unitInterval) := {w | sg.pnt (pz w.1.1) w.2 = w.1.2 ∧
      sg.frm (pz w.1.1) w.2 = w.1.1.1.2 * sg.frm (pz w.1.1) (1 : unitInterval)}
    have hzc : Continuous fun w : (Z × M) × unitInterval ↦ w.1.1 :=
      continuous_fst.comp continuous_fst
    have hK : IsClosed K := by
      refine (isClosed_eq ?_ (continuous_snd.comp continuous_fst)).inter (isClosed_eq ?_ ?_)
      · exact sg.continuous_pnt.comp ((hpz.comp hzc).prodMk
          (continuous_subtype_val.comp continuous_snd))
      · exact (sg.continuous_frm hd).comp ((hpz.comp hzc).prodMk continuous_snd)
      · exact (continuous_snd.comp (continuous_subtype_val.comp hzc)).mul
          ((sg.continuous_frm hd).comp ((hpz.comp hzc).prodMk continuous_const))
    refine continuous_of_isClosed_graph ?_
    convert isClosedMap_fst_of_compactSpace _ hK using 1
    ext ⟨z, m⟩
    have hz := hS z.1.1.1 z.1.1.2 z.2.1 z.1.2 z.2.2
    have h1 : sg.frm (pz z) (1 : unitInterval) = (F.dist z.1.1.1 z.1.1.2).toReal := sg.frm_one (pz z)
    constructor
    · intro h
      have h' : S z.1.1.1 z.1.1.2 z.1.2 = m := h
      refine ⟨((z, m), T (pz z) ⟨z.1.2, z.2.2⟩), ⟨hz.symm.trans h', ?_⟩, rfl⟩
      exact (hT (pz z) ⟨z.1.2, z.2.2⟩).trans (congrArg (z.1.2 * ·) h1.symm)
    · rintro ⟨⟨⟨z', m'⟩, t⟩, ⟨h2, h3⟩, h4⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
      change S z'.1.1.1 z'.1.1.2 z'.1.2 = m'
      refine hz.trans (Eq.trans ?_ h2)
      refine sg.pnt_eq hd (pz z') (T _ _).2 t.2 ?_
      exact (hT (pz z') ⟨z'.1.2, z'.2.2⟩).trans ((congrArg (z'.1.2 * ·) h1.symm).trans h3.symm)
  · intro x y h
    rw [hS x y h 0 ⟨le_rfl, zero_le_one⟩]
    refine Eq.trans ?_ (sg.pnt_zero ⟨(x, y), h⟩)
    refine sg.pnt_eq hd _ (T _ _).2 ⟨le_rfl, zero_le_one⟩ ?_
    rw [hT, sg.frm_zero]; exact zero_mul _
  · intro x y h
    rw [hS x y h 1 ⟨zero_le_one, le_rfl⟩]
    refine Eq.trans ?_ (sg.pnt_one ⟨(x, y), h⟩)
    refine sg.pnt_eq hd _ (T _ _).2 ⟨zero_le_one, le_rfl⟩ ?_
    rw [hT, sg.frm_one]; exact one_mul _
  · intro x y h s hs t ht hst
    rw [hS x y h s hs, hS x y h t ht]
    set p : sg.Dom := ⟨(x, y), h⟩ with hp
    have h1 := hT p ⟨s, hs⟩
    have h2 := hT p ⟨t, ht⟩
    have hL : (0 : ℝ) ≤ (F.dist x y).toReal := ENNReal.toReal_nonneg
    have key : ENNReal.ofReal (t - s) * F.dist x y =
        ENNReal.ofReal (sg.frm p (T p ⟨t, ht⟩) - sg.frm p (T p ⟨s, hs⟩)) := by
      rw [h1, h2, ← sub_mul, ENNReal.ofReal_mul (sub_nonneg.2 hst),
        ENNReal.ofReal_toReal (sg.dist_ends_ne_top p)]
    rw [key]
    rcases le_total (T p ⟨s, hs⟩ : ℝ) (T p ⟨t, ht⟩) with hle | hle
    · exact sg.dist_pnt p (T _ _).2 (T _ _).2 hle
    · have h3 := sg.frm_mono p (T p ⟨t, ht⟩).2 (T p ⟨s, hs⟩).2 hle
      have h4 : sg.frm p (T p ⟨s, hs⟩) ≤ sg.frm p (T p ⟨t, ht⟩) := by
        rw [h1, h2]; exact mul_le_mul_of_nonneg_right hst hL
      have h5 := le_antisymm h4 h3
      rw [sg.pnt_eq hd p (T _ _).2 (T _ _).2 h5, F.dist_self', h5, sub_self, ENNReal.ofReal_zero]

end Reparametrize

end ShortChords

/-- **The short geodesics of constant speed** follow from the short chords. -/
theorem shortGeodesics_of_chords (h : ShortGeodesicsExist) {n : ℕ} {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (F : FinslerMetric n M) (hd : F.DistInducesTopology) : Nonempty F.ShortGeodesics :=
  (h n M F hd).elim fun sg ↦ sg.nonempty_shortGeodesics hd

end RecipLen.FinslerMetric
