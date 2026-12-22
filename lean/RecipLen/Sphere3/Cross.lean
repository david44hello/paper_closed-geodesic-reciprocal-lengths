-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Sphere3.Inputs
public import RecipLen.LoopCross.HighDegrees
public import RecipLen.LoopCross.Main
public import RecipLen.LoopCross.Base
public import RecipLen.Evaluate
public import RecipLen.Section3

/-!
Three steps of the reflection argument on the free loop space: one crossing, the class `h`
kills every label, localization at one cut. From the crossing theorems in homology and the
evaluation at time zero.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology
open GeodesicReciprocal

noncomputable section

namespace RecipLen

/-! ### The groups -/

theorem halfRot_eq_rotP : halfRot = rotP 2 := by
  change rot ((1 / 2 : ℝ) : ParamCircle) = rot ((1 / ((2 : ℕ) : ℝ) : ℝ) : ParamCircle)
  rw [Nat.cast_ofNat]

theorem kleinGroup_eq_kleinGrp : kleinGroup = kleinGrp := by
  unfold kleinGroup
  rw [halfRot_eq_rotP]

instance finite_revGroup : Finite revGroup := inferInstanceAs (Finite revGrp)

instance finite_kleinGroup : Finite kleinGroup := by
  rw [kleinGroup_eq_kleinGrp]
  infer_instance

/-- The reversal fixes the parameter zero. -/
theorem fixesZero_revGroup : FixesZero revGroup := fixesZero_reversal

/-! ### From homology to cohomology -/

section Dual

variable {k : Type} [Field k]

/-- A vector space and its dual have the same dimension in `ℕ ∪ {∞}`. -/
theorem edim_dual (V : Type) [AddCommGroup V] [Module k V] :
    edim k (Module.Dual k V) = edim k V := by
  have top : ∀ (W : Type) [AddCommGroup W] [Module k W], ¬ Module.Finite k W → edim k W = ⊤ := by
    intro W _ _ h
    unfold edim
    rw [Cardinal.toENat_eq_top]
    exact not_lt.1 fun h' ↦ h (Module.rank_lt_aleph0_iff.1 h')
  by_cases h : Module.Finite k V
  · unfold edim
    rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, Subspace.dual_finrank_eq]
  · rw [top V h, top _ fun h' ↦ h (Module.finite_dual_iff k |>.1 h')]

variable {X : Type} [TopologicalSpace X]

theorem edim_relCohomology_congr {A B A' B' : Set X} (eA : A = A') (eB : B = B') (h : A ⊆ B)
    (h' : A' ⊆ B') (j : ℕ) : edim k (relCohomology k h j) = edim k (relHomology k h' j) := by
  subst eA eB
  exact edim_dual _

theorem subsingleton_relCohomology_congr {A B A' B' : Set X} (eA : A = A') (eB : B = B')
    (h : A ⊆ B) (h' : A' ⊆ B') (j : ℕ) (H : Subsingleton (relHomology k h' j)) :
    Subsingleton (relCohomology k h j) := by
  subst eA eB
  exact ⟨fun f g ↦ LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩

theorem mulClass_eq_zero_congr {m : ℕ} (x : CochainCohomology k (∅ : Set X) m) {A B A' B' : Set X}
    (eA : A = A') (eB : B = B') (h : A ⊆ B) (h' : A' ⊆ B') (j : ℕ)
    (H : ∀ y, capHom x h' j y = 0) (u : relCohomology k h j) : mulClass x h j u = 0 := by
  subst eA eB
  exact mulClass_eq_zero_of_capHom x h j H u

theorem SplitsOver.congr {ι : Type} [Fintype ι] {A C A' C' : Set X} {P P' : ι → Set X}
    (eA : A = A') (eC : C = C') (eP : ∀ i, P i = P' i) {hAP' : ∀ i, A' ⊆ P' i} {hAC' : A' ⊆ C'}
    {hPC' : ∀ i, P' i ⊆ C'} {j : ℕ} (H : SplitsOver k P' hAP' hAC' hPC' j) (hAP : ∀ i, A ⊆ P i)
    (hAC : A ⊆ C) (hPC : ∀ i, P i ⊆ C) : SplitsOver k P hAP hAC hPC j := by
  obtain rfl : P = P' := funext eP
  subst eA eC
  exact H

/-- A finite direct sum in homology is a product in cohomology. -/
theorem SplitsOver.dual {ι : Type} [Fintype ι] {A C : Set X} {P : ι → Set X}
    {hAP : ∀ i, A ⊆ P i} {hAC : A ⊆ C} {hPC : ∀ i, P i ⊆ C} {j : ℕ}
    (H : SplitsOver k P hAP hAC hPC j) :
    Function.Bijective fun (u : relCohomology k hAC j) (i : ι) ↦
      relCohomologyMap k (hAP i) hAC subset_rfl (hPC i) j u := by
  classical
  let Φ : (∀ i, relHomology k (hAP i) j) →ₗ[k] relHomology k hAC j :=
    ∑ i, (relHomologyMap k (hAP i) hAC subset_rfl (hPC i) j).comp (LinearMap.proj i)
  have hΦ : ∀ v, Φ v = ∑ i, relHomologyMap k (hAP i) hAC subset_rfl (hPC i) j (v i) := fun v ↦ by
    simp only [Φ, LinearMap.sum_apply]
    rfl
  constructor
  · intro u u' h
    refine LinearMap.ext fun z ↦ ?_
    obtain ⟨v, rfl⟩ := H.2 z
    refine (_root_.map_sum u _ _).trans (Eq.trans ?_ (_root_.map_sum u' _ _).symm)
    exact Finset.sum_congr rfl fun i _ ↦ LinearMap.congr_fun (congrFun h i) (v i)
  · intro y
    have hb : Function.Bijective Φ :=
      ⟨(injective_iff_map_eq_zero _).2 fun v hv ↦ funext (H.1 v ((hΦ v).symm.trans hv)),
        fun z ↦ (H.2 z).imp fun v hv ↦ (hΦ v).trans hv.symm⟩
    let e := LinearEquiv.ofBijective Φ hb
    let s : (∀ i, relHomology k (hAP i) j) →ₗ[k] k := ∑ i, (y i).comp (LinearMap.proj i)
    refine ⟨s.comp e.symm.toLinearMap, funext fun i ↦ LinearMap.ext fun w ↦ ?_⟩
    have h1 : e (Pi.single i w) = relHomologyMap k (hAP i) hAC subset_rfl (hPC i) j w := by
      refine (hΦ _).trans ((Finset.sum_eq_single i (fun i' _ hi ↦ ?_) (by simp)).trans ?_)
      · rw [Pi.single_eq_of_ne hi, map_zero]
      · rw [Pi.single_eq_same]
    change s (e.symm (relHomologyMap k (hAP i) hAC subset_rfl (hPC i) j w)) = y i w
    rw [← h1, e.symm_apply_apply]
    simp only [s, LinearMap.sum_apply]
    refine (Finset.sum_eq_single i (fun i' _ hi ↦ ?_) (by simp)).trans ?_
    · change y i' ((Pi.single i w : ∀ i, relHomology k (hAP i) j) i') = 0
      rw [Pi.single_eq_of_ne hi, map_zero]
    · change y i ((Pi.single i w : ∀ i, relHomology k (hAP i) j) i) = y i w
      rw [Pi.single_eq_same]

end Dual

namespace FinslerMetric

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {F : FinslerMetric n M} {k : Type} [Field k]

/-! ### Cuts close to a level -/

/-- Just below a positive length there are only regular cuts. -/
theorem exists_cut_below (hlen : F.LengthDeterminedByImage) (r : F.Representatives)
    (hconv : ReciprocalSumConverges (F.spectrum r)) {c : ℝ} (hc : 0 < c) :
    ∃ a, 0 < a ∧ a < c ∧ ∀ x ∈ Set.Ico a c, F.IsRegularCut (ENNReal.ofReal x) := by
  classical
  let E := insert 0 (eventsBelow r hconv c)
  have hE : E.Nonempty := Finset.insert_nonempty _ _
  set d := E.max' hE
  have hdc : d < c := by
    rw [Finset.max'_lt_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hc
    · exact (mem_eventsBelow.1 hy).2
  have hd0 : 0 ≤ d := E.le_max' _ (Finset.mem_insert_self _ _)
  refine ⟨(d + c) / 2, by linarith, by linarith, fun x hx ↦ ?_⟩
  refine isRegularCut_of_notMem hlen r (by linarith [hx.1]) fun hev ↦ ?_
  have := E.le_max' _ (Finset.mem_insert_of_mem (mem_eventsBelow.2 ⟨hev, hx.2⟩))
  linarith [hx.1]

/-- Just above a positive length there are only regular cuts. -/
theorem exists_cut_above (hlen : F.LengthDeterminedByImage) (r : F.Representatives)
    (hconv : ReciprocalSumConverges (F.spectrum r)) {c : ℝ} (hc : 0 < c) :
    ∃ b, c < b ∧ ∀ x ∈ Set.Ioc c b, F.IsRegularCut (ENNReal.ofReal x) := by
  classical
  let E := insert (c + 1) ((finite_events r hconv (c + 1)).toFinset.filter (c < ·))
  have hE : E.Nonempty := Finset.insert_nonempty _ _
  set d := E.min' hE
  have hcd : c < d := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · linarith
    · exact (Finset.mem_filter.1 hy).2
  have hd1 : d ≤ c + 1 := E.min'_le _ (Finset.mem_insert_self _ _)
  refine ⟨(c + d) / 2, by linarith, fun x hx ↦ ?_⟩
  refine isRegularCut_of_notMem hlen r (hc.trans hx.1) fun hev ↦ ?_
  have := E.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_filter.2
    ⟨(finite_events r hconv (c + 1)).mem_toFinset.2 ⟨hev, by linarith [hx.2]⟩, hx.1⟩))
  linarith [hx.2]

/-- A crossing with real cuts. -/
theorem crossing_ofReal {a c b : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b)
    (h : ∀ x ∈ Set.Icc a b, x ≠ c → F.IsRegularCut (ENNReal.ofReal x)) :
    F.Crossing (ENNReal.ofReal a) (ENNReal.ofReal c) (ENNReal.ofReal b) where
  lt_left := (ENNReal.ofReal_lt_ofReal_iff (ha.trans hac)).2 hac
  lt_right := (ENNReal.ofReal_lt_ofReal_iff ((ha.trans hac).trans hcb)).2 hcb
  left := h a ⟨le_rfl, (hac.trans hcb).le⟩ hac.ne
  right := h b ⟨(hac.trans hcb).le, le_rfl⟩ hcb.ne'
  only x hx hxc := by
    have hxtop : x ≠ ⊤ := (hx.2.trans_lt ENNReal.ofReal_lt_top).ne
    rw [← ENNReal.ofReal_toReal hxtop] at hxc ⊢
    refine h _ ⟨(ENNReal.ofReal_le_iff_le_toReal hxtop).1 hx.1,
      ENNReal.toReal_le_of_le_ofReal ((ha.trans hac).trans hcb).le hx.2⟩ fun e ↦ hxc (by rw [e])

/-! ### The labels at a length -/

/-- The labels at the length `c`, in the two notations. -/
def labelEquiv (r : F.Representatives) {c : ℝ} (hc : 0 < c) :
    F.LabelAt r c ≃ PairLabel r (ENNReal.ofReal c) :=
  Equiv.subtypeEquivRight fun q ↦ and_congr_right fun _ ↦
    (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) (r.geodesic q.1).length_pos.le)
      hc.le).symm

theorem PairLabel.disjoint {r : F.Representatives} {c : ℝ≥0∞} {q q' : PairLabel r c} (h : q ≠ q') :
    Disjoint q.pair q'.pair := by
  refine Set.disjoint_left.2 fun γ h1 h2 ↦ h ?_
  obtain ⟨σ, h1⟩ := PairLabel.mem_pair.1 h1
  obtain ⟨σ', h2⟩ := PairLabel.mem_pair.1 h2
  have e := Label.eq_of_mem h1 h2
  exact Subtype.ext (Prod.ext (congrArg (fun l : Label r c ↦ l.1.1) e)
    (congrArg (fun l : Label r c ↦ l.1.2.1) e))

variable [T2Space M]

/-- The critical set is invariant. -/
theorem isInvariant_critSet (hL : F.LoopInputs k) (r : F.Representatives)
    (G : Subgroup circleIsometries) (c : ℝ≥0∞) : IsInvariant G (F.critSet c) := by
  rw [← iUnion_pair hL.unique hL.dist r c]
  intro g hg γ hγ
  obtain ⟨q, hq⟩ := Set.mem_iUnion.1 hγ
  exact Set.mem_iUnion.2 ⟨q, isInvariant_pair G _ _ g hg γ hq⟩

/-- The critical set is closed. -/
theorem isClosed_critSet (hL : F.LoopInputs k) (r : F.Representatives)
    (hconv : ReciprocalSumConverges (F.spectrum r)) (c : ℝ≥0∞) : IsClosed (F.critSet c) := by
  have := t2Space_loopSpace (F := F)
  have := finite_label r hconv c
  rw [← iUnion_orb hL.unique hL.dist r c]
  exact isClosed_iUnion_of_finite fun q ↦ (isCompact_orbit hL.dist _ q.2.1 _).isClosed

/-! ### Nothing changes below the next critical level -/

/-- From a regular cut up to the next critical open level nothing changes. -/
theorem subsingleton_below (hL : F.LoopInputs k) (r : F.Representatives)
    (hconv : ReciprocalSumConverges (F.spectrum r)) {a c : ℝ} (ha : 0 < a) (hac : a ≤ c)
    (h : ∀ x ∈ Set.Ico a c, F.IsRegularCut (ENNReal.ofReal x)) (j : ℕ) :
    Subsingleton (relHomology k (F.sublevel_mono (ENNReal.ofReal_le_ofReal hac)) j) := by
  rcases hac.eq_or_lt with rfl | hlt
  · exact subsingleton_relHomology_self k _ j
  · obtain ⟨b, hcb, hb⟩ := exists_cut_above (lengthDeterminedByImage hL.unique hL.dist) r hconv
      (ha.trans hlt)
    refine (crossing_ofReal ha hlt hcb fun x hx hxc ↦ ?_).lower hL r hconv j
    rcases lt_or_gt_of_ne hxc with hx' | hx'
    · exact h x ⟨hx.1, hx'⟩
    · exact hb x ⟨hx', hx.2⟩

/-- **Field `below`.** -/
theorem crossing_below (hL : F.LoopInputs (ZMod 2)) (r : F.Representatives)
    (hconv : ReciprocalSumConverges (F.spectrum r)) (a c : ℝ) (ha : 0 < a) (hac : a ≤ c)
    (h : ∀ x ∈ Set.Ico a c, F.IsRegularCut (ENNReal.ofReal x)) (j : ℕ) :
    Subsingleton (F.reflectionGroups.E.H (F.lev_mono hac) j) :=
  subsingleton_relCohomology_congr (F.lev_val ha) (F.lev_val (ha.trans_le hac)) _ _ j
    (subsingleton_below hL r hconv ha hac h j)

/-! ### The splitting over the labels -/

/-- **The splitting over the labels** in Borel cohomology, for every finite group of symmetries of
the parameter circle. -/
theorem borelCoh_splitsOver (hL : F.LoopInputs k) (r : F.Representatives)
    (hconv : ReciprocalSumConverges (F.spectrum r)) (G : Subgroup circleIsometries) [Finite G]
    (c b : ℝ) (hc : 0 < c) (hcb : c < b)
    (h : ∀ x ∈ Set.Ioc c b, F.IsRegularCut (ENNReal.ofReal x)) (j : ℕ) :
    (borelCoh k F.LoopSpace G).SplitsOver (F.lev_mono hcb.le) (P := F.labelPiece r (x := c))
      (fun _ ↦ F.lev_le_piece c _ _)
      (fun q ↦ F.piece_le_lev hcb (hc.trans hcb) _ _ q.2.2) j := by
  have := t2Space_loopSpace (F := F)
  obtain ⟨a, ha, hac, hreg⟩ := exists_cut_below (lengthDeterminedByImage hL.unique hL.dist) r hconv hc
  have hX : F.Crossing (ENNReal.ofReal a) (ENNReal.ofReal c) (ENNReal.ofReal b) :=
    crossing_ofReal ha hac hcb fun x hx hxc ↦ by
      rcases lt_or_gt_of_ne hxc with hx' | hx'
      · exact hreg x ⟨hx.1, hx'⟩
      · exact h x ⟨hx', hx.2⟩
  let e := labelEquiv r hc
  have := finite_pairLabel r hconv (ENNReal.ofReal c)
  have : Finite (F.LabelAt r c) := Finite.of_equiv _ e.symm
  have := Fintype.ofFinite (F.LabelAt r c)
  have hun : ⋃ q : F.LabelAt r c, (e q).pair = F.critSet (ENNReal.ofReal c) :=
    (e.surjective.iUnion_comp fun q ↦ q.pair).trans (iUnion_pair hL.unique hL.dist r _)
  have key := (hX.borel_splitting hL r hconv G (fun q : F.LabelAt r c ↦ (e q).pair)
    (fun q ↦ ((isCompact_orbit hL.dist _ q.2.1 _).union (isCompact_orbit hL.dist _ q.2.1 _)).isClosed)
    (fun q ↦ isInvariant_pair _ _ _) (fun q q' hq ↦ PairLabel.disjoint (e.injective.ne hq)) hun j).2
  have key' : RecipLen.SplitsOver k (fun q : F.LabelAt r c ↦ Borel.above G (F.labelPiece r q).1)
      (fun q ↦ Borel.above_mono G (F.lev_le_piece c _ _)) (Borel.above_mono G (F.lev_mono hcb.le))
      (fun q ↦ Borel.above_mono G (F.piece_le_lev hcb (hc.trans hcb) _ _ q.2.2)) j :=
    key.congr (congrArg _ (F.lev_val hc)) (congrArg _ (F.lev_val (hc.trans hcb)))
      (fun q ↦ congrArg (fun S ↦ Borel.above G (S ∪ (e q).pair)) (F.lev_val hc)) _ _ _
  exact key'.dual

/-- **Field `split_R`.** -/
theorem crossing_split_R (hL : F.LoopInputs (ZMod 2)) (r : F.Representatives)
    (hconv : ReciprocalSumConverges (F.spectrum r)) (c b : ℝ) (hc : 0 < c) (hcb : c < b)
    (h : ∀ x ∈ Set.Ioc c b, F.IsRegularCut (ENNReal.ofReal x)) (j : ℕ) :
    F.reflectionGroups.R.SplitsOver (F.lev_mono hcb.le) (P := F.labelPiece r (x := c))
      (fun _ ↦ F.lev_le_piece c _ _)
      (fun q ↦ F.piece_le_lev hcb (hc.trans hcb) _ _ q.2.2) j :=
  borelCoh_splitsOver hL r hconv revGroup c b hc hcb h j

/-- **Field `split_K`.** -/
theorem crossing_split_K (hL : F.LoopInputs (ZMod 2)) (r : F.Representatives)
    (hconv : ReciprocalSumConverges (F.spectrum r)) (c b : ℝ) (hc : 0 < c) (hcb : c < b)
    (h : ∀ x ∈ Set.Ioc c b, F.IsRegularCut (ENNReal.ofReal x)) (j : ℕ) :
    F.reflectionGroups.K.SplitsOver (F.lev_mono hcb.le) (P := F.labelPiece r (x := c))
      (fun _ ↦ F.lev_le_piece c _ _)
      (fun q ↦ F.piece_le_lev hcb (hc.trans hcb) _ _ q.2.2) j :=
  borelCoh_splitsOver hL r hconv kleinGroup c b hc hcb h j

/-! ### The rank of a label -/

/-- **Field `rank`.** -/
theorem crossing_rank (hL : F.LoopInputs (ZMod 2)) (hom : HomotopyInvariance (ZMod 2))
    (r : F.Representatives) (c : ℝ) (q : F.LabelAt r c) (j : ℕ) :
    edim (ZMod 2) (F.reflectionGroups.R.H (F.lev_le_piece c (r.geodesic q.1.1) q.1.2) j) =
      edim (ZMod 2) (F.localHomology (ZMod 2) (r.geodesic q.1.1) q.1.2 1 j) := by
  obtain ⟨⟨S, m⟩, hm, rfl⟩ := q
  have hc : 0 < m * (r.geodesic S).length :=
    mul_pos (by exact_mod_cast hm) (r.geodesic S).length_pos
  obtain ⟨e, -⟩ := rev_pair_equiv (k := ZMod 2) hL.excision hom hL.dist r S hm j
  refine (edim_relCohomology_congr (congrArg (Borel.above revGroup) (F.lev_val hc))
    (congrArg (fun A ↦ Borel.above revGroup
      (A ∪ (F.orbit (r.geodesic S) m 1 ∪ F.orbit (r.geodesic S) m (-1)))) (F.lev_val hc)) _
    (Borel.above_mono revGroup Set.subset_union_left) j).trans ?_
  exact (edim_eq_of_bijective e.toLinearMap e.bijective).symm

/-! ### The class of the sphere kills the crossing group -/

/-- **A class of positive degree of the sphere kills the crossing groups** for a finite group of
symmetries which fixes the parameter zero, in homology. -/
theorem capHom_crossing (hL : F.LoopInputs k) (hom : HomotopyInvariance k) (hn : 2 ≤ n)
    (e : M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (r : F.Representatives)
    (hconv : ReciprocalSumConverges (F.spectrum r)) {a c b : ℝ≥0∞} (hX : F.Crossing a c b)
    {G : Subgroup circleIsometries} [Finite G] (hG : FixesZero G) {p : ℕ}
    (x : CochainCohomology k (∅ : Set M) (p + 1)) (j : ℕ)
    (y : relHomology k (Borel.above_mono G (F.sublevel_mono (hX.lt_left.trans hX.lt_right).le))
      (j + (p + 1))) :
    capHom (F.evalClass hG x) _ j y = 0 := by
  have hc := hL.dist
  have := finite_label r hconv c
  have iA := F.isInvariant_sublevel G a
  have iC := F.isInvariant_sublevel G c
  have iB := F.isInvariant_sublevel G b
  have iS := isInvariant_critSet hL r G c
  have iU : IsInvariant G (F.sublevel c ∪ F.critSet c) := fun g hg γ hγ ↦
    hγ.imp (iC g hg γ) (iS g hg γ)
  refine capHom_eq_zero_of_crossing (F.evalClass hG x)
    (Borel.above_mono G (F.sublevel_mono hX.lt_left.le))
    (Borel.above_mono G (Set.subset_union_left : F.sublevel c ⊆ F.sublevel c ∪ F.critSet c))
    (Borel.above_mono G (union_subset_sublevel hX.lt_right subset_rfl)) j ?_ ?_ ?_ y
  · exact (hL.comparison G F.LoopSpace (F.sublevel_mono (hX.lt_left.trans hX.lt_right).le)
      (F.sublevel_mono hX.lt_right.le) (F.sublevel_mono hX.lt_left.le) subset_rfl iA iB iC iB
      (bijective_of_subsingleton k (F.sublevel_mono hX.lt_left.le) (F.sublevel_mono hX.lt_right.le)
        (hX.lower hL r hconv)) j).1
  · exact (hL.comparison G F.LoopSpace
      (Set.subset_union_left : F.sublevel c ⊆ F.sublevel c ∪ F.critSet c)
      (F.sublevel_mono hX.lt_right.le) subset_rfl (union_subset_sublevel hX.lt_right subset_rfl)
      iC iU iC iB (hX.ordinary hL r hconv) (j + (p + 1))).2
  · refine F.evalClass_kills_circles hG hL.excision hom hL.dist hn e x iC iS
      (isClosed_critSet hL r hconv c) (disjoint_critSet subset_rfl)
      (fun q : Label r c ↦ (r.geodesic q.1.1).loop (hc.continuous (r.geodesic q.1.1).isGeodesic)
        q.1.2.1 q.1.2.2)
      (fun q ↦ q.1.2.1 * (r.geodesic q.1.1).length)
      (fun q ↦ (r.geodesic q.1.1).isClosedGeodesic_loop _ q.2.1 q.1.2.2) (fun δ hδ ↦ ?_) j
    rw [← iUnion_orb hL.unique hL.dist r c] at hδ
    obtain ⟨q, hq⟩ := Set.mem_iUnion.1 hδ
    refine ⟨q, ?_⟩
    rw [(r.geodesic q.1.1).circle_loop _ q.2.1]
    exact hq

omit [T2Space M] in
/-- **Field `kills`.** The operator `η` is multiplication by the pullback of a class `g` of degree
three of the sphere under the evaluation at time zero. -/
theorem crossing_kills (hL : F.LoopInputs (ZMod 2)) (hom : HomotopyInvariance (ZMod 2))
    (hn : 2 ≤ n) (e : M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (r : F.Representatives) (hconv : ReciprocalSumConverges (F.spectrum r))
    (C : ReflectionCalculus F.reflectionGroups) (hR : FixesZero revGroup)
    (g : CochainCohomology (ZMod 2) (∅ : Set M) 3)
    (hη : ∀ {a b : InvSet F.LoopSpace} (h : a ≤ b) (j : ℕ) (x : F.reflectionGroups.R.H h j),
      C.η h j x = mulClass (F.evalClass hR g) (Borel.above_mono revGroup h) j x)
    (a c b : ℝ) (ha : 0 < a) (hac : a < c) (hcb : c < b)
    (h : ∀ x ∈ Set.Icc a b, x ≠ c → F.IsRegularCut (ENNReal.ofReal x)) (j : ℕ)
    (x : F.reflectionGroups.R.H (F.lev_mono (hac.trans hcb).le) j) : C.η _ j x = 0 := by
  have : T2Space M := e.isEmbedding.t2Space
  have hX := crossing_ofReal ha hac hcb h
  rw [hη]
  exact mulClass_eq_zero_congr (F.evalClass hR g) (congrArg _ (F.lev_val ha))
    (congrArg _ (F.lev_val ((ha.trans hac).trans hcb))) _ _ j
    (capHom_crossing hL hom hn e r hconv hX hR (p := 2) g j) x

/-! ### The three steps of the paper -/

omit [T2Space M] in
/-- **`h` kills the group of every label**, when the operator `η` is
multiplication by the pullback of a class `g` of degree three of the sphere under the evaluation at
time zero. -/
theorem labelKill (hL : F.LoopInputs (ZMod 2)) (hom : HomotopyInvariance (ZMod 2))
    (hn : 2 ≤ n) (e : M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (r : F.Representatives) (C : ReflectionCalculus F.reflectionGroups) (hR : FixesZero revGroup)
    (g : CochainCohomology (ZMod 2) (∅ : Set M) 3)
    (hη : ∀ {a b : InvSet F.LoopSpace} (h : a ≤ b) (j : ℕ) (x : F.reflectionGroups.R.H h j),
      C.η h j x = mulClass (F.evalClass hR g) (Borel.above_mono revGroup h) j x) :
    LabelKill r C := by
  have : T2Space M := e.isEmbedding.t2Space
  have := t2Space_loopSpace (F := F)
  rintro c ⟨⟨S, m⟩, hm, rfl⟩ j x
  have hc : 0 < m * (r.geodesic S).length :=
    mul_pos (by exact_mod_cast hm) (r.geodesic S).length_pos
  have hgc : ∀ S, Continuous (r.geodesic S).curve := fun S ↦
    hL.dist.continuous (r.geodesic S).isGeodesic
  rw [hη]
  refine mulClass_eq_zero_congr (F.evalClass hR g)
    (congrArg (Borel.above revGroup) (F.lev_val hc))
    (congrArg (fun A ↦ Borel.above revGroup
      (A ∪ (F.orbit (r.geodesic S) m 1 ∪ F.orbit (r.geodesic S) m (-1)))) (F.lev_val hc)) _
    (Borel.above_mono revGroup Set.subset_union_left) j (fun y ↦ ?_) x
  refine F.evalClass_kills_circles hR hL.excision hom hL.dist hn e (p := 2) g
    (F.isInvariant_sublevel revGroup _) (isInvariant_pair revGroup _ _)
    ((isCompact_orbit hL.dist _ hm _).union (isCompact_orbit hL.dist _ hm _)).isClosed
    ((disjoint_sublevel_orbit hL.dist _ hm _).union_right (disjoint_sublevel_orbit hL.dist _ hm _))
    (fun σ : ℤˣ ↦ (r.geodesic S).loop (hgc S) m σ) (fun _ ↦ m * (r.geodesic S).length)
    (fun σ ↦ (r.geodesic S).isClosedGeodesic_loop _ hm σ) (fun δ hδ ↦ ?_) j y
  rcases hδ with hδ | hδ
  · exact ⟨1, by rw [(r.geodesic S).circle_loop _ hm]; exact hδ⟩
  · exact ⟨-1, by rw [(r.geodesic S).circle_loop _ hm]; exact hδ⟩

/-- **One crossing**: the splitting over the labels and the rank of a label. -/
theorem crossingStep (hL : F.LoopInputs (ZMod 2)) (hom : HomotopyInvariance (ZMod 2))
    (r : F.Representatives) (hconv : ReciprocalSumConverges (F.spectrum r)) : CrossingStep r where
  split_R := crossing_split_R hL r hconv
  split_K := crossing_split_K hL r hconv
  rank := crossing_rank hL hom r

omit [T2Space M] in
theorem res_bijective_congr_sets {G G' : Subgroup circleIsometries} (hG : G = G')
    {A B C A' B' C' : Set F.LoopSpace} (eA : A = A') (eB : B = B') (eC : C = C') (h1 : A ⊆ B)
    (h2 : A ⊆ C) (h3 : B ⊆ C) (h1' : A' ⊆ B') (h2' : A' ⊆ C') (h3' : B' ⊆ C') (q : ℕ)
    (H : Function.Bijective (relCohomologyMap k (Borel.above_mono G' h1') (Borel.above_mono G' h2')
      subset_rfl (Borel.above_mono G' h3') q)) :
    Function.Bijective (relCohomologyMap k (Borel.above_mono G h1) (Borel.above_mono G h2)
      subset_rfl (Borel.above_mono G h3) q) := by
  subst hG eA eB eC
  exact H

/-- **Localization at one cut** for the group of the reversal and the half
turn. -/
theorem localizationStep (hL : F.LoopInputs (ZMod 2)) (hom : HomotopyInvariance (ZMod 2))
    (hfix : FixedSetHighDegrees 2 (ZMod 2)) (hpoly : F.PolygonModel) (hsmall : F.SmallSublevels)
    (r : F.Representatives) (hconv : ReciprocalSumConverges (F.spectrum r)) :
    F.LocalizationStep := by
  intro x hx hreg
  obtain ⟨N, hN⟩ := klein_restriction_bijective hL hom hfix hpoly hsmall r hconv hreg
  exact ⟨N + 1, fun q hq ↦ res_bijective_congr_sets kleinGroup_eq_kleinGrp F.lev_zero_val
    (congrArg (· ∩ F.fixedLoops 2) (F.lev_val hx)) (F.lev_val hx) (F.base_le_fixLev x)
    (F.base_le x) (F.fixLev_le x) (Set.subset_inter (F.constantLoops_subset hreg.1)
      fun _ h ↦ F.smul_eq_of_mem_constantLoops (rotP 2) h) (F.constantLoops_subset hreg.1)
    Set.inter_subset_left q (hN q hq)⟩

end FinslerMetric

end RecipLen
