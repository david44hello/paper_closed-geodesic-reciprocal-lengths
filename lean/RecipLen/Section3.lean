-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Local
public import RecipLen.CommonImage
public import RecipLen.Section3.Triple
public import RecipLen.Section3.Count
public import Mathlib.Tactic

/-!
The contradiction of Section 3 on the real loop space.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal
open GeodesicReciprocal

noncomputable section

namespace RecipLen

namespace FinslerMetric

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

/-- Two prime closed geodesics with the same image have the same length. Regular cuts avoid the
multiples of the lengths of all prime closed geodesics, while the reciprocal sum and the local
groups see one representative for each image. This property connects the two. -/
def LengthDeterminedByImage : Prop :=
  ∀ c c' : F.PrimeClosedGeodesic, Set.range c.curve = Set.range c'.curve → c.length = c'.length

variable {F}

/-! ### Events and regular cuts -/

/-- A positive real number is a regular cut when it is not an event of the chosen
representatives. -/
theorem isRegularCut_of_notMem (hlen : F.LengthDeterminedByImage) (r : F.Representatives)
    {x : ℝ} (hx : 0 < x) (h : x ∉ EventSet (F.spectrum r)) : F.IsRegularCut (ENNReal.ofReal x) := by
  refine ⟨ENNReal.ofReal_pos.2 hx, ENNReal.ofReal_lt_top, fun c m hm he ↦ h ?_⟩
  have hpos : (0 : ℝ) ≤ m * c.length := mul_nonneg (Nat.cast_nonneg m) c.length_pos.le
  rw [ENNReal.ofReal_eq_ofReal_iff hx.le hpos] at he
  let S : F.primeImages := ⟨Set.range c.curve, c, rfl⟩
  exact ⟨S, m, hm, he.trans (by rw [hlen c (r.geodesic S) (r.range_eq S).symm]; rfl)⟩

theorem IsRegularCut.notMem (r : F.Representatives) {x : ℝ}
    (h : F.IsRegularCut (ENNReal.ofReal x)) : x ∉ EventSet (F.spectrum r) := by
  rintro ⟨S, m, hm, rfl⟩
  exact h.2.2 (r.geodesic S) m hm rfl

theorem finite_labels (r : F.Representatives) (hconv : ReciprocalSumConverges (F.spectrum r))
    (L : ℝ) : {q : F.primeImages × ℕ | 1 ≤ q.2 ∧ q.2 * (F.spectrum r).ℓ q.1 ≤ L}.Finite := by
  refine (eq_2_3_tail_bound_proof (F.spectrum r) hconv ∅ (max L 0) (le_max_right _ _)).1.subset ?_
  rintro q ⟨h1, h2⟩
  exact ⟨Finset.notMem_empty _, h1, h2.trans (le_max_left _ _)⟩

theorem finite_events (r : F.Representatives) (hconv : ReciprocalSumConverges (F.spectrum r))
    (L : ℝ) : {x | x ∈ EventSet (F.spectrum r) ∧ x ≤ L}.Finite := by
  refine ((finite_labels r hconv L).image fun q ↦ q.2 * (F.spectrum r).ℓ q.1).subset ?_
  rintro x ⟨⟨S, m, hm, rfl⟩, hx⟩
  exact ⟨(S, m), ⟨hm, hx⟩, rfl⟩

/-- The labels below `x`. -/
def labelsBelow (r : F.Representatives) (hconv : ReciprocalSumConverges (F.spectrum r)) (x : ℝ) :
    Finset (F.primeImages × ℕ) :=
  ((finite_labels r hconv x).subset (t := {q | 1 ≤ q.2 ∧ q.2 * (F.spectrum r).ℓ q.1 < x})
    fun _ h ↦ ⟨h.1, h.2.le⟩).toFinset

/-- The labels of the event `x`. -/
def labelsAt (r : F.Representatives) (hconv : ReciprocalSumConverges (F.spectrum r)) (x : ℝ) :
    Finset (F.primeImages × ℕ) :=
  ((finite_labels r hconv x).subset (t := {q | 1 ≤ q.2 ∧ q.2 * (F.spectrum r).ℓ q.1 = x})
    fun _ h ↦ ⟨h.1, h.2.le⟩).toFinset

/-- The events below `x`. -/
def eventsBelow (r : F.Representatives) (hconv : ReciprocalSumConverges (F.spectrum r)) (x : ℝ) :
    Finset ℝ :=
  ((finite_events r hconv x).subset (t := {y | y ∈ EventSet (F.spectrum r) ∧ y < x})
    fun _ h ↦ ⟨h.1, h.2.le⟩).toFinset

@[simp] theorem mem_labelsBelow {r : F.Representatives}
    {hconv : ReciprocalSumConverges (F.spectrum r)} {x : ℝ} {q : F.primeImages × ℕ} :
    q ∈ labelsBelow r hconv x ↔ 1 ≤ q.2 ∧ q.2 * (F.spectrum r).ℓ q.1 < x := by
  simp [labelsBelow]

@[simp] theorem mem_labelsAt {r : F.Representatives}
    {hconv : ReciprocalSumConverges (F.spectrum r)} {x : ℝ} {q : F.primeImages × ℕ} :
    q ∈ labelsAt r hconv x ↔ 1 ≤ q.2 ∧ q.2 * (F.spectrum r).ℓ q.1 = x := by
  simp [labelsAt]

@[simp] theorem mem_eventsBelow {r : F.Representatives}
    {hconv : ReciprocalSumConverges (F.spectrum r)} {x y : ℝ} :
    y ∈ eventsBelow r hconv x ↔ y ∈ EventSet (F.spectrum r) ∧ y < x := by
  simp [eventsBelow]

/-- Below a regular cut only the events themselves are not regular. -/
theorem isRegularCut_of_le (hlen : F.LengthDeterminedByImage) (r : F.Representatives)
    (hconv : ReciprocalSumConverges (F.spectrum r)) {x : ℝ}
    (hx : F.IsRegularCut (ENNReal.ofReal x)) {z : ℝ≥0∞} (hz : 0 < z) (hzx : z ≤ ENNReal.ofReal x)
    (h : z.toReal ∉ eventsBelow r hconv x) : F.IsRegularCut z := by
  have hztop : z ≠ ⊤ := (hzx.trans_lt ENNReal.ofReal_lt_top).ne
  have hx0 : 0 < x := ENNReal.ofReal_pos.1 hx.1
  have hzx' : z.toReal ≤ x := ENNReal.toReal_le_of_le_ofReal hx0.le hzx
  rw [← ENNReal.ofReal_toReal hztop]
  refine isRegularCut_of_notMem hlen r (ENNReal.toReal_pos hz.ne' hztop) fun hev ↦ ?_
  rcases hzx'.lt_or_eq with hlt | heq
  · exact h (mem_eventsBelow.2 ⟨hev, hlt⟩)
  · exact hx.notMem r (heq ▸ hev)

/-! ### Climbing through the events -/

/-- The local rank of a label, both orientations together. -/
def labelRank (k : Type) [Field k] (r : F.Representatives) (S : F.primeImages) (m j : ℕ) : ℕ∞ :=
  ∑ σ : ℤˣ, edim k (F.localHomology k (r.geodesic S) m σ j)

/-- The sum of local dimensions over one event, as a finite sum over its labels. -/
theorem tsum_event_eq (k : Type) [Field k] (r : F.Representatives)
    (hconv : ReciprocalSumConverges (F.spectrum r)) {c : ℝ} (hc : 0 < c) (j : ℕ) :
    ∑' q : {q : F.primeImages × ℕ × ℤˣ //
        1 ≤ q.2.1 ∧ ENNReal.ofReal (q.2.1 * (r.geodesic q.1).length) = ENNReal.ofReal c},
      edim k (F.localHomology k (r.geodesic q.1.1) q.1.2.1 q.1.2.2 j) =
        ∑ q ∈ labelsAt r hconv c, labelRank k r q.1 q.2 j := by
  classical
  let f : F.primeImages × ℕ × ℤˣ → ℕ∞ :=
    fun q ↦ edim k (F.localHomology k (r.geodesic q.1) q.2.1 q.2.2 j)
  let T : Finset (F.primeImages × ℕ × ℤˣ) :=
    (labelsAt r hconv c ×ˢ (Finset.univ : Finset ℤˣ)).map (Equiv.prodAssoc _ _ _).toEmbedding
  have hT : {q : F.primeImages × ℕ × ℤˣ |
      1 ≤ q.2.1 ∧ ENNReal.ofReal (q.2.1 * (r.geodesic q.1).length) = ENNReal.ofReal c} = ↑T := by
    ext ⟨S, m, σ⟩
    have hpos : (0 : ℝ) ≤ m * (r.geodesic S).length :=
      mul_nonneg (Nat.cast_nonneg m) (r.geodesic S).length_pos.le
    have : (S, m, σ) ∈ T ↔ (S, m) ∈ labelsAt r hconv c := by
      simp only [T, Finset.mem_map_equiv, Finset.mem_product, Finset.mem_univ, and_true]
      rfl
    rw [Finset.mem_coe, this, mem_labelsAt]
    simp only [Set.mem_ofPred_eq, ENNReal.ofReal_eq_ofReal_iff hpos hc.le]
    rfl
  calc _ = ∑' q : {q : F.primeImages × ℕ × ℤˣ | 1 ≤ q.2.1 ∧
          ENNReal.ofReal (q.2.1 * (r.geodesic q.1).length) = ENNReal.ofReal c}, f q := rfl
    _ = ∑' q : (↑T : Set (F.primeImages × ℕ × ℤˣ)), f q := tsum_congr_set_coe f hT
    _ = ∑ q ∈ T, f q := Finset.tsum_subtype' T f
    _ = _ := by
      rw [Finset.sum_map, Finset.sum_product]
      rfl

/-- The dimension of `H_j(X_x, M)` at a regular cut is at most the total local rank of the labels
below the cut. -/
theorem edim_levelHomology_le {k : Type} [Field k] (hlen : F.LengthDeterminedByImage)
    (r : F.Representatives) (hconv : ReciprocalSumConverges (F.spectrum r))
    (hG : F.GeometryAtFiniteCuts r k) (j : ℕ) (N : ℕ) :
    ∀ (x : ℝ) (hx : F.IsRegularCut (ENNReal.ofReal x)), (eventsBelow r hconv x).card = N →
      edim k (F.levelHomology k hx.1 j) ≤ ∑ q ∈ labelsBelow r hconv x, labelRank k r q.1 q.2 j := by
  classical
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro x hx hN
  have hx0 : 0 < x := ENNReal.ofReal_pos.1 hx.1
  rcases (eventsBelow r hconv x).eq_empty_or_nonempty with hE | hE
  · obtain ⟨a₀, ha₀, hsmall⟩ := hG.small
    have hb : 0 < min a₀ (ENNReal.ofReal x) := lt_min ha₀ hx.1
    have hsub := hsmall _ hb (min_le_left _ _) j
    have hbij := hG.constant _ (ENNReal.ofReal x) hb (min_le_right _ _)
      (fun z hz ↦ isRegularCut_of_le hlen r hconv hx (hb.trans_le hz.1) hz.2 (by simp [hE])) j
    have h0 := edim_mono_of_surjective _ hbij.2
    rw [@edim_eq_zero_of_subsingleton k _ _ _ _ hsub] at h0
    exact h0.trans zero_le
  · -- the last event `c` and a cut `a` just below it
    set c := (eventsBelow r hconv x).max' hE
    have hcE : c ∈ eventsBelow r hconv x := Finset.max'_mem _ hE
    obtain ⟨hcev, hcx⟩ := mem_eventsBelow.1 hcE
    have hc0 : 0 < c := by
      obtain ⟨S, m, hm, he⟩ := hcev
      rw [he]
      exact mul_pos (by exact_mod_cast hm) ((F.spectrum r).pos S)
    obtain ⟨c', hc'0, hc'c, hc'⟩ : ∃ c', 0 ≤ c' ∧ c' < c ∧
        ∀ y ∈ eventsBelow r hconv x, y ≠ c → y ≤ c' := by
      let E' := insert 0 ((eventsBelow r hconv x).erase c)
      have hE' : E'.Nonempty := Finset.insert_nonempty _ _
      refine ⟨E'.max' hE', E'.le_max' _ (Finset.mem_insert_self _ _), ?_, fun y hy hyc ↦
        E'.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hyc, hy⟩))⟩
      rw [Finset.max'_lt_iff]
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hc0
      · obtain ⟨hyc, hyE⟩ := Finset.mem_erase.1 hy
        exact lt_of_le_of_ne (Finset.le_max' _ _ hyE) hyc
    set a := (c + c') / 2 with hadef
    have ha0 : 0 < a := by linarith
    have hac : a < c := by linarith
    have hc'a : c' < a := by linarith
    have hax : a ≤ x := (hac.trans hcx).le
    have hareg : F.IsRegularCut (ENNReal.ofReal a) := by
      refine isRegularCut_of_notMem hlen r ha0 fun hev ↦ ?_
      exact absurd (hc' a (mem_eventsBelow.2 ⟨hev, hac.trans hcx⟩) hac.ne) (not_le.2 hc'a)
    have hcard : (eventsBelow r hconv a).card < N := by
      rw [← hN]
      refine Finset.card_lt_card ⟨fun y hy ↦ ?_, fun hsub ↦ ?_⟩
      · obtain ⟨h1, h2⟩ := mem_eventsBelow.1 hy
        exact mem_eventsBelow.2 ⟨h1, h2.trans_le hax⟩
      · exact lt_asymm hac (mem_eventsBelow.1 (hsub hcE)).2
    have hab : ENNReal.ofReal a ≤ ENNReal.ofReal x := ENNReal.ofReal_le_ofReal hax
    have hsplit := hG.splitting (ENNReal.ofReal a) (ENNReal.ofReal x) hab (ENNReal.ofReal c)
      ((ENNReal.ofReal_lt_ofReal_iff hc0).2 hac) ((ENNReal.ofReal_lt_ofReal_iff hx0).2 hcx)
      hareg hx (fun z hz hzc ↦ by
        have hztop : z ≠ ⊤ := (hz.2.trans_lt ENNReal.ofReal_lt_top).ne
        refine isRegularCut_of_le hlen r hconv hx (hareg.1.trans_le hz.1) hz.2 fun hzE ↦ ?_
        have h1 : z.toReal ≤ c' := hc' _ hzE fun h ↦
          hzc (by rw [← h, ENNReal.ofReal_toReal hztop])
        have h2 : a ≤ z.toReal := (ENNReal.ofReal_le_iff_le_toReal hztop).1 hz.1
        linarith) j
    rw [tsum_event_eq k r hconv hc0 j] at hsplit
    have htri := edim_triple_le k (F.constantLoops_subset hareg.1) (F.sublevel_mono hab) j
    rw [hsplit] at htri
    refine htri.trans ((add_le_add_left (ih _ hcard a hareg rfl) _).trans ?_)
    have hdisj : Disjoint (labelsBelow r hconv a) (labelsAt r hconv c) := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      have h3 := (mem_labelsBelow.1 h1).2
      rw [(mem_labelsAt.1 h2).2] at h3
      exact lt_asymm hac h3
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_le_sum_of_subset fun q hq ↦ ?_
    rcases Finset.mem_union.1 hq with h | h
    · obtain ⟨h1, h2⟩ := mem_labelsBelow.1 h
      exact mem_labelsBelow.2 ⟨h1, h2.trans_le hax⟩
    · obtain ⟨h1, h2⟩ := mem_labelsAt.1 h
      exact mem_labelsBelow.2 ⟨h1, h2 ▸ hcx⟩

/-! ### The lower bound from the free loop space -/

theorem sublevel_top : F.sublevel ⊤ = Set.univ :=
  Set.eq_univ_of_forall fun γ ↦ by
    change F.energy γ.1 < ⊤ ^ 2
    rw [ENNReal.top_pow two_ne_zero]
    exact γ.2

/-- Homology of the whole space injects into homology relative to a subset without homology. -/
theorem edim_univ_le {X : Type} [TopologicalSpace X] (k : Type) [Field k] {A L : Set X}
    (hL : L = Set.univ) (hAL : A ⊆ L) (j : ℕ)
    [Subsingleton (relHomology k (Set.empty_subset A) j)] :
    edim k (relHomology k (Set.empty_subset (Set.univ : Set X)) j) ≤ edim k (relHomology k hAL j) := by
  subst hL
  exact edim_mono_of_injective _
    (relHomologyMap_injective_of_subsingleton k (Set.empty_subset A) hAL j)

variable (F)

/-- Last paragraph of Section 3, with the hypothesis that the length of a prime closed geodesic
depends only on its image. -/
theorem section_3_contradiction_of_length_eq (hlen : F.LengthDeterminedByImage)
    (r : F.Representatives) (hS : F.reciprocalSum r ≠ ⊤)
    (hG : F.GeometryAtFiniteCuts r ℚ)
    (hM : ∀ j > n, Subsingleton (relHomology ℚ (Set.empty_subset F.constantLoops) j))
    (h31 : ∃ c > (0 : ℝ), ∃ X₀ : ℝ, ∀ X ≥ X₀, ∃ J : Finset ℕ, c * X ≤ J.card ∧
      ∀ j ∈ J, X ≤ j ∧ (j : ℝ) ≤ 2 * X ∧
        ∃ v : Fin ⌈c * X⌉₊ → relHomology ℚ (Set.empty_subset (Set.univ : Set F.LoopSpace)) j,
          LinearIndependent ℚ v)
    (h32 : ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (a : ℝ≥0∞) (ha : 0 < a),
      ENNReal.ofReal (C * (j + 1)) ≤ a → Function.Surjective (F.levelMap ℚ ha le_top j)) :
    False := by
  have hconv : ReciprocalSumConverges (F.spectrum r) :=
    not_not.1 (mt (F.reciprocalSum_eq_top_iff r).2 hS)
  obtain ⟨c, hc, X₀, h31⟩ := h31
  obtain ⟨C, hC, h32⟩ := h32
  obtain ⟨I, ν, Δ, B, hν, hsupp, hΔ, herr, -⟩ := hG.index
  have hsupp' : ∀ S m j, 1 ≤ m → ¬ (I S m ≤ j ∧ j ≤ I S m + 2 * n) →
      labelRank ℚ r S m j = 0 := by
    intro S m j hm hj
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have := hsupp S m σ j hm fun h ↦ hj ⟨h.1, h.2.trans (by have := (hν S m hm).2; omega)⟩
    exact edim_eq_zero_of_subsingleton _ _
  have hrank : ∀ S, ∃ R : ℕ, ∀ m j, 1 ≤ m → labelRank ℚ r S m j ≤ R := by
    intro S
    obtain ⟨R, hR⟩ := hG.rank_bounded S
    refine ⟨Fintype.card ℤˣ * R, fun m j hm ↦ ?_⟩
    calc labelRank ℚ r S m j ≤ ∑ _σ : ℤˣ, (R : ℕ∞) :=
          Finset.sum_le_sum fun σ _ ↦ (enat_le_tsum _ j).trans (hR m σ hm)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]; push_cast; rfl
  obtain ⟨X, hX₀, hX1, hXn, hX⟩ := exists_degree_of_small_rank (F.spectrum r) hconv n I Δ
    (fun S ↦ (hΔ S).1) herr (labelRank ℚ r) hsupp' hrank hC hc X₀
  obtain ⟨J, hJ, hJ'⟩ := h31 X hX₀
  obtain ⟨j, hjJ, hj⟩ := hX J hJ fun j hj ↦ (hJ' j hj).1
  obtain ⟨hXj, hjX, v, hv⟩ := hJ' j hjJ
  -- a regular cut in the unit interval above `C (2 X + 1)`
  obtain ⟨x, ⟨hx1, hx2⟩, hxev⟩ : ∃ x ∈ Set.Icc (C * (2 * X + 1)) (C * (2 * X + 1) + 1),
      x ∉ {x | x ∈ EventSet (F.spectrum r) ∧ x ≤ C * (2 * X + 1) + 1} :=
    (Set.Icc_infinite (by linarith)).exists_notMem_finite (finite_events r hconv _)
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx1
  have hxreg : F.IsRegularCut (ENNReal.ofReal x) :=
    isRegularCut_of_notMem hlen r hx0 fun h ↦ hxev ⟨h, hx2⟩
  have hsurj := h32 j (ENNReal.ofReal x) hxreg.1 (ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_left (by linarith) hC.le).trans hx1))
  have hjn : n < j := by exact_mod_cast hXn.trans_le hXj
  have := hM j hjn
  have h1 : (⌈c * X⌉₊ : ℕ∞) ≤ edim ℚ (F.levelHomology ℚ hxreg.1 j) :=
    (le_edim_of_linearIndependent v hv).trans
      ((edim_univ_le ℚ sublevel_top (F.constantLoops_subset (hxreg.1.trans_le le_top)) j).trans
        (edim_mono_of_surjective _ hsurj))
  have h2 := edim_levelHomology_le hlen r hconv hG j _ x hxreg rfl
  have h3 := hj (labelsBelow r hconv x) fun q hq ↦
    ⟨(mem_labelsBelow.1 hq).1, (mem_labelsBelow.1 hq).2.le.trans hx2⟩
  exact absurd (h1.trans h2) (not_le.2 h3)

/-- Last paragraph of Section 3 on a Hausdorff manifold, from the two textbook facts on geodesics:
unique continuation and continuity. -/
theorem section_3_contradiction_of_uniqueContinuation [T2Space M] (hU : F.UniqueContinuation)
    (hcont : ∀ γ : ℝ → M, F.IsUnitGeodesic γ → Continuous γ)
    (r : F.Representatives) (hS : F.reciprocalSum r ≠ ⊤)
    (hG : F.GeometryAtFiniteCuts r ℚ)
    (hM : ∀ j > n, Subsingleton (relHomology ℚ (Set.empty_subset F.constantLoops) j))
    (h31 : ∃ c > (0 : ℝ), ∃ X₀ : ℝ, ∀ X ≥ X₀, ∃ J : Finset ℕ, c * X ≤ J.card ∧
      ∀ j ∈ J, X ≤ j ∧ (j : ℝ) ≤ 2 * X ∧
        ∃ v : Fin ⌈c * X⌉₊ → relHomology ℚ (Set.empty_subset (Set.univ : Set F.LoopSpace)) j,
          LinearIndependent ℚ v)
    (h32 : ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (a : ℝ≥0∞) (ha : 0 < a),
      ENNReal.ofReal (C * (j + 1)) ≤ a → Function.Surjective (F.levelMap ℚ ha le_top j)) :
    False :=
  F.section_3_contradiction_of_length_eq (fun c c' h ↦ F.length_eq_of_range_eq hU hcont c c' h)
    r hS hG hM h31 h32

end FinslerMetric

end RecipLen
