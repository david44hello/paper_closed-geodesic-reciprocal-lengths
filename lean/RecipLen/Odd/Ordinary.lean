-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Odd.LongExact
public import RecipLen.Odd.Assemble
public import RecipLen.Section3
public import RecipLen.FillingBound
public import RecipLen.Several

/-!
Ordinary homology of the energy sublevels at finite cuts: the pairs without events, the pairs of one
crossing, and the strip above a cut.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal
open GeodesicReciprocal

noncomputable section

namespace RecipLen

namespace Odd

/-! ### Consequences of the exact sequence of a triple -/

section Triple

variable {X : Type} [TopologicalSpace X] (k : Type) [Field k] {A B C : Set X} (hAB : A ⊆ B)
  (hBC : B ⊆ C)

/-- `H_*(C, B) = 0` when `H_*(B, A) → H_*(C, A)` is an isomorphism. -/
theorem subsingleton_of_bijective
    (h : ∀ j, Function.Bijective (relHomologyMap k hAB (hAB.trans hBC) subset_rfl hBC j)) (j : ℕ) :
    Subsingleton (relHomology k hBC j) := by
  have hq : ∀ j, relHomologyMap k (hAB.trans hBC) hBC hAB subset_rfl j = 0 := fun j ↦ by
    rw [← LinearMap.ker_eq_top, ← relHomology_triple_exact k hAB hBC j, LinearMap.range_eq_top]
    exact (h j).2
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  cases j with
  | zero =>
    obtain ⟨y, rfl⟩ := relHomologyMap_zero_surjective k hAB hBC x
    rw [hq, LinearMap.zero_apply]
  | succ j =>
    have h1 : bdry k hAB hBC j x = 0 := by
      have : bdry k hAB hBC j x ∈ LinearMap.range (bdry k hAB hBC j) := ⟨x, rfl⟩
      rwa [range_bdry, LinearMap.ker_eq_bot.2 (h j).1, Submodule.mem_bot] at this
    have h2 : x ∈ LinearMap.ker (bdry k hAB hBC j) := h1
    rw [← ker_bdry, hq, LinearMap.range_zero, Submodule.mem_bot] at h2
    exact h2

/-- `H_j(B, A) → H_j(C, A)` is an isomorphism when `H_j(C, B) = 0 = H_{j+1}(C, B)`. -/
theorem bijective_of_subsingleton (j : ℕ) (h : Subsingleton (relHomology k hBC j))
    (h' : Subsingleton (relHomology k hBC (j + 1))) :
    Function.Bijective (relHomologyMap k hAB (hAB.trans hBC) subset_rfl hBC j) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, ← range_bdry, LinearMap.range_eq_bot]
    exact LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero]
  · rw [← LinearMap.range_eq_top, relHomology_triple_exact, LinearMap.ker_eq_top]
    exact LinearMap.ext fun x ↦ Subsingleton.elim _ _

/-- The kernel of `H_j(B, A) → H_j(C, A)` is not larger than `H_{j+1}(C, B)`. -/
theorem edim_ker_le (j : ℕ) :
    edim k (LinearMap.ker (relHomologyMap k hAB (hAB.trans hBC) subset_rfl hBC j)) ≤
      edim k (relHomology k hBC (j + 1)) := by
  rw [← range_bdry]
  exact edim_mono_of_surjective _ (LinearMap.surjective_rangeRestrict (bdry k hAB hBC j))

end Triple

theorem edim_eq_finrank (k V : Type) [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V] :
    edim k V = Module.finrank k V := by
  rw [edim, ← Module.finrank_eq_rank, Cardinal.toENat_nat]

theorem subsingleton_of_edim_eq_zero {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (h : edim k V = 0) : Subsingleton V := by
  rw [edim, Cardinal.toENat_eq_zero] at h
  exact rank_zero_iff.1 h

theorem enat_sum_le_tsum {ι : Type*} (f : ι → ℕ∞) (s : Finset ι) : ∑ i ∈ s, f i ≤ ∑' i, f i := by
  classical
  have hs : HasSum f (⨆ s : Finset ι, ∑ x ∈ s, f x) :=
    tendsto_atTop_iSup fun _ _ h ↦ Finset.sum_le_sum_of_subset h
  rw [hs.tsum_eq]
  exact le_iSup (fun s : Finset ι ↦ ∑ x ∈ s, f x) s

end Odd

namespace FinslerMetric

open RecipLen.Odd

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {F : FinslerMetric n M} (hlen : F.LengthDeterminedByImage)
  (r : F.Representatives) (hconv : ReciprocalSumConverges (F.spectrum r)) {k : Type} [Field k]
  (hG : F.GeometryAtFiniteCuts r k)

/-! ### Regular cuts -/

include hlen in
theorem isRegularCut_ofReal {x : ℝ} (h : IsRegular (F.spectrum r) x) :
    F.IsRegularCut (ENNReal.ofReal x) := isRegularCut_of_notMem hlen r h.1 h.2

/-- A level between two finite levels is finite. -/
theorem eq_ofReal {a b : ℝ} (hb : 0 ≤ b) {z : ℝ≥0∞}
    (hz : z ∈ Set.Icc (ENNReal.ofReal a) (ENNReal.ofReal b)) :
    z = ENNReal.ofReal z.toReal ∧ z.toReal ∈ Set.Icc a b := by
  have hztop : z ≠ ⊤ := (hz.2.trans_lt ENNReal.ofReal_lt_top).ne
  exact ⟨(ENNReal.ofReal_toReal hztop).symm, (ENNReal.ofReal_le_iff_le_toReal hztop).1 hz.1,
    ENNReal.toReal_le_of_le_ofReal hb hz.2⟩

include hlen in
theorem isRegularCut_Icc {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x ∈ Set.Icc a b, IsRegular (F.spectrum r) x) :
    ∀ z ∈ Set.Icc (ENNReal.ofReal a) (ENNReal.ofReal b), F.IsRegularCut z := fun z hz ↦ by
  obtain ⟨h1, h2⟩ := eq_ofReal hb hz
  rw [h1]
  exact isRegularCut_ofReal hlen r (h _ h2)

include hlen in
theorem isRegularCut_crossing {a b c : ℝ} (h : Crossing (F.spectrum r) a b c) :
    ∀ z ∈ Set.Icc (ENNReal.ofReal a) (ENNReal.ofReal b), z ≠ ENNReal.ofReal c →
      F.IsRegularCut z := fun z hz hzc ↦ by
  obtain ⟨h1, h2⟩ := eq_ofReal h.right.1.le hz
  rw [h1]
  exact isRegularCut_ofReal hlen r (h.only _ h2 fun h' ↦ hzc (by rw [h1, h']))

/-! ### Pairs of sublevels -/

/-- The inclusion of sublevels at real levels. -/
theorem sub_real {a b : ℝ} (h : a ≤ b) :
    F.sublevel (ENNReal.ofReal a) ⊆ F.sublevel (ENNReal.ofReal b) :=
  F.sublevel_mono (ENNReal.ofReal_le_ofReal h)

include hlen hG in
theorem subsingleton_pair {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ x ∈ Set.Icc a b, IsRegular (F.spectrum r) x) (j : ℕ) :
    Subsingleton (relHomology k (F.sub_real hab) j) :=
  subsingleton_of_bijective k (F.constantLoops_subset (ENNReal.ofReal_pos.2 ha)) (F.sub_real hab)
    (hG.constant _ _ (ENNReal.ofReal_pos.2 ha) (ENNReal.ofReal_le_ofReal hab)
      (isRegularCut_Icc hlen r (ha.le.trans hab) h)) j

include hlen hG in
/-- The dimension of the group of one crossing. -/
theorem edim_crossing {a b c : ℝ} (h : Crossing (F.spectrum r) a b c) (j : ℕ) :
    edim k (relHomology k (F.sub_real h.le) j) =
      ∑ q ∈ labelsAt r hconv c, labelRank k r q.1 q.2 j := by
  have hc : 0 < c := h.left.1.trans h.lt_event
  rw [← tsum_event_eq k r hconv hc j]
  exact hG.splitting _ _ (ENNReal.ofReal_le_ofReal h.le) (ENNReal.ofReal c)
    ((ENNReal.ofReal_lt_ofReal_iff hc).2 h.lt_event)
    ((ENNReal.ofReal_lt_ofReal_iff h.right.1).2 h.event_lt)
    (isRegularCut_ofReal hlen r h.left) (isRegularCut_ofReal hlen r h.right)
    (isRegularCut_crossing hlen r h) j

open Classical in
/-- The labels between two cuts. -/
def labelsIn (a b : ℝ) : Finset (F.primeImages × ℕ) :=
  (labelsBelow r hconv b).filter fun q ↦ a < q.2 * (F.spectrum r).ℓ q.1

theorem mem_labelsIn {a b : ℝ} {q : F.primeImages × ℕ} : q ∈ labelsIn r hconv a b ↔
    1 ≤ q.2 ∧ a < q.2 * (F.spectrum r).ℓ q.1 ∧ q.2 * (F.spectrum r).ℓ q.1 < b := by
  rw [labelsIn, Finset.mem_filter, mem_labelsBelow]
  tauto

include hlen hG in
/-- The dimension of `H_j(X_b, X_a)` is at most the sum of the local ranks between the cuts. -/
theorem edim_pair_le {a : ℝ} (ha : IsRegular (F.spectrum r) a) (j N : ℕ) :
    ∀ (b : ℝ) (_ : IsRegular (F.spectrum r) b) (hab : a ≤ b),
      {x ∈ EventSet (F.spectrum r) | a < x ∧ x < b}.ncard = N →
        edim k (relHomology k (F.sub_real hab) j) ≤
          ∑ q ∈ labelsIn r hconv a b, labelRank k r q.1 q.2 j := by
  classical
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro b hb hab hN
  rcases last_crossing _ hconv ha hb hab with h | ⟨a', c, haa', hc, hlt⟩
  · have := subsingleton_pair hlen r hG ha.1 hab h j
    rw [edim_eq_zero_of_subsingleton]
    exact zero_le
  · have h1 := ih _ (hN ▸ hlt) a' hc.left haa' rfl
    have h2 := edim_triple_le k (F.sub_real haa') (F.sub_real hc.le) j
    rw [edim_crossing hlen r hconv hG hc j] at h2
    refine h2.trans ((add_le_add_left h1 _).trans ?_)
    have hdisj : Disjoint (labelsIn r hconv a a') (labelsAt r hconv c) := by
      rw [Finset.disjoint_left]
      intro q h3 h4
      have h5 := ((mem_labelsIn r hconv).1 h3).2.2
      rw [(mem_labelsAt.1 h4).2] at h5
      exact lt_asymm hc.lt_event h5
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_le_sum_of_subset fun q hq ↦ ?_
    rcases Finset.mem_union.1 hq with h | h
    · obtain ⟨h3, h4, h5⟩ := (mem_labelsIn r hconv).1 h
      exact (mem_labelsIn r hconv).2 ⟨h3, h4, h5.trans_le hc.le⟩
    · obtain ⟨h3, h4⟩ := mem_labelsAt.1 h
      exact (mem_labelsIn r hconv).2 ⟨h3, h4 ▸ haa'.trans_lt hc.lt_event, h4 ▸ hc.event_lt⟩

/-! ### Total local ranks and the strip -/

/-- The total local rank of a label, both orientations together. -/
def labelTotalRank (k : Type) [Field k] (r : F.Representatives) (S : F.primeImages) (m : ℕ) : ℕ∞ :=
  ∑ σ : ℤˣ, ∑' j, edim k (F.localHomology k (r.geodesic S) m σ j)

/-- The total local rank as a natural number. -/
def labelRankNat (k : Type) [Field k] (r : F.Representatives) (S : F.primeImages) (m : ℕ) : ℕ :=
  (labelTotalRank k r S m).toNat

include hG in
theorem exists_rank_bound (S : F.primeImages) :
    ∃ R : ℕ, ∀ m, 1 ≤ m → labelTotalRank k r S m = labelRankNat k r S m ∧ labelRankNat k r S m ≤ R := by
  obtain ⟨R, hR⟩ := hG.rank_bounded S
  refine ⟨Fintype.card ℤˣ * R, fun m hm ↦ ?_⟩
  have h1 : labelTotalRank k r S m ≤ ((Fintype.card ℤˣ * R : ℕ) : ℕ∞) := by
    calc labelTotalRank k r S m ≤ ∑ _σ : ℤˣ, (R : ℕ∞) := Finset.sum_le_sum fun σ _ ↦ hR m σ hm
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; push_cast; rfl
  have h2 : labelTotalRank k r S m ≠ ⊤ := (h1.trans_lt (ENat.natCast_lt_top _)).ne
  refine ⟨(ENat.natCast_toNat h2).symm, ?_⟩
  have := ENat.toNat_le_toNat h1 (ENat.natCast_ne_top _)
  rwa [ENat.toNat_natCast] at this

theorem sum_labelRank_le (S : F.primeImages) (m N : ℕ) :
    ∑ j ∈ Finset.range N, labelRank k r S m (j + 1) ≤ labelTotalRank k r S m := by
  unfold labelRank labelTotalRank
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  have h := enat_sum_le_tsum (fun j ↦ edim k (F.localHomology k (r.geodesic S) m σ j))
    ((Finset.range N).map ⟨Nat.succ, Nat.succ_injective⟩)
  rw [Finset.sum_map] at h
  exact h

include hconv in
/-- A finite set of labels within the distance `D` of a cut counts at most the strip sum. -/
theorem sum_le_stripRankSum (f : F.primeImages → ℕ → ℕ) (D a : ℝ)
    (L : Finset (F.primeImages × ℕ))
    (hL : ∀ q ∈ L, 1 ≤ q.2 ∧ |a - q.2 * (F.spectrum r).ℓ q.1| ≤ D) :
    ∑ q ∈ L, f q.1 q.2 ≤ stripRankSum (F.spectrum r) f D a := by
  classical
  have hfin := finite_labels r hconv (a + D)
  unfold stripRankSum
  rw [tsum_eq_sum (s := hfin.toFinset) fun q hq ↦ ite_eq_right fun h ↦ hq (hfin.mem_toFinset.2
    ⟨h.1, by have := (abs_le.1 h.2).1; linarith⟩)]
  calc ∑ q ∈ L, f q.1 q.2
      = ∑ q ∈ L, if 1 ≤ q.2 ∧ |a - (q.2 : ℝ) * (F.spectrum r).ℓ q.1| ≤ D then f q.1 q.2 else 0 :=
        Finset.sum_congr rfl fun q hq ↦ (ite_eq_left (hL q hq)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset fun q hq ↦ hfin.mem_toFinset.2
        ⟨(hL q hq).1, by have := (abs_le.1 (hL q hq).2).1; linarith⟩

theorem levelMap_comp {a b c : ℝ≥0∞} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (j : ℕ)
    (x : F.levelHomology k ha j) :
    F.levelMap k (ha.trans_le hab) hbc j (F.levelMap k ha hab j x) =
      F.levelMap k ha (hab.trans hbc) j x := by
  simp only [levelMap, relHomologyMap_eq, mapOf_mapOf]
  rfl

include hconv in
/-- There is a regular cut in every interval of positive length. -/
theorem exists_regular {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    ∃ z, x < z ∧ z < y ∧ IsRegular (F.spectrum r) z := by
  obtain ⟨z, ⟨h1, h2⟩, hz⟩ := (Set.Ioo_infinite hxy).exists_notMem_finite (finite_events r hconv y)
  exact ⟨z, h1, h2, hx.trans_lt h1, fun h ↦ hz ⟨h, h2.le⟩⟩

include hlen hconv hG in
/-- The total kernel dimension at a regular cut `a` is at most the sum of the local
ranks in a strip above `a`. -/
theorem sum_finrank_ker_le {C D E : ℝ} (hD : 0 ≤ D) (hfill : FillingBound F k C D E) {a : ℝ}
    (ha : IsRegular (F.spectrum r) a) (N : ℕ) :
    ∑ j ∈ Finset.range N, Module.finrank k
      (LinearMap.ker (F.levelMap k (ENNReal.ofReal_pos.2 ha.1) le_top j)) ≤
        stripRankSum (F.spectrum r) (labelRankNat k r) (D + 1 + 1) a := by
  have ha' := ENNReal.ofReal_pos.2 ha.1
  obtain ⟨b, hb1, hb2, hb⟩ := exists_regular r hconv (x := a + D) (y := a + D + 1)
    (by linarith [ha.1]) (by linarith)
  have hab : a ≤ b := by linarith
  have hstep : ENNReal.ofReal a + ENNReal.ofReal D ≤ ENNReal.ofReal b := by
    rw [← ENNReal.ofReal_add ha.1.le hD]
    exact ENNReal.ofReal_le_ofReal hb1.le
  have hker : ∀ j, edim k (LinearMap.ker (F.levelMap k ha' le_top j)) ≤
      ∑ q ∈ labelsIn r hconv a b, labelRank k r q.1 q.2 (j + 1) := fun j ↦ by
    have h1 : LinearMap.ker (F.levelMap k ha' le_top j) ≤
        LinearMap.ker (F.levelMap k ha' (ENNReal.ofReal_le_ofReal hab) j) := fun x hx ↦ by
      have h2 : F.levelMap k ha' le_self_add j x = 0 := (hfill j _ ha').2 hx
      rw [LinearMap.mem_ker, ← levelMap_comp ha' le_self_add hstep j x, h2, map_zero]
    refine (edim_mono_of_injective _ (Submodule.inclusion_injective h1)).trans ?_
    exact (edim_ker_le k (F.constantLoops_subset ha') (F.sub_real hab) j).trans
      (edim_pair_le hlen r hconv hG ha (j + 1) _ b hb hab rfl)
  have hfin : ∀ j, Module.Finite k (F.levelHomology k ha' j) :=
    (hG.finite _ (isRegularCut_ofReal hlen r ha)).1
  refine le_trans ?_ (sum_le_stripRankSum r hconv (labelRankNat k r) (D + 1 + 1) a
    (labelsIn r hconv a b) fun q hq ↦ ?_)
  · rw [← Nat.cast_le (α := ℕ∞)]
    push_cast
    calc ∑ j ∈ Finset.range N, (Module.finrank k (LinearMap.ker (F.levelMap k ha' le_top j)) : ℕ∞)
        ≤ ∑ j ∈ Finset.range N, ∑ q ∈ labelsIn r hconv a b, labelRank k r q.1 q.2 (j + 1) :=
          Finset.sum_le_sum fun j _ ↦ by
            have := hfin j
            rw [← edim_eq_finrank]
            exact hker j
      _ = ∑ q ∈ labelsIn r hconv a b, ∑ j ∈ Finset.range N, labelRank k r q.1 q.2 (j + 1) :=
          Finset.sum_comm
      _ ≤ ∑ q ∈ labelsIn r hconv a b, (labelRankNat k r q.1 q.2 : ℕ∞) :=
          Finset.sum_le_sum fun q hq ↦ by
            obtain ⟨R, hR⟩ := exists_rank_bound r hG q.1
            rw [← (hR q.2 ((mem_labelsIn r hconv).1 hq).1).1]
            exact sum_labelRank_le r q.1 q.2 N
  · obtain ⟨h1, h2, h3⟩ := (mem_labelsIn r hconv).1 hq
    exact ⟨h1, abs_le.2 ⟨by linarith, by linarith⟩⟩

end FinslerMetric

end RecipLen
