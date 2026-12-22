-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Cover.Distance
public import RecipLen.Surfaces.Shortest
public import Mathlib.Tactic

/-!
A closed connected Finsler manifold as a compact length space.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal NNReal Topology

noncomputable section

namespace RecipLen

namespace FinslerMetric

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

theorem len_add (γ : ℝ → M) {a b c : ℝ} (h : a ≤ b) (h' : b ≤ c) :
    F.len γ a b + F.len γ b c = F.len γ a c :=
  letI : ∀ z : M, ENorm (TangentSpace (𝓡 n) z) := fun z ↦ ⟨fun v ↦ ENNReal.ofReal (F.norm z v)⟩
  Manifold.pathELength_add h h'

theorem len_self (γ : ℝ → M) (a : ℝ) : F.len γ a a = 0 := by simp [len_eq]

/-- The length up to time `t` is continuous when the total length is finite. -/
theorem continuousOn_len (γ : ℝ → M) (h : F.len γ 0 1 ≠ ⊤) :
    ContinuousOn (fun t ↦ (F.len γ 0 t).toReal) (Set.Icc 0 1) := by
  have hfin : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 1 → F.len γ a b ≠ ⊤ := fun ha hb ↦
    ne_top_of_le_ne_top h (F.len_mono γ ha hb)
  have hdiff : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
      (F.len γ 0 b).toReal - (F.len γ 0 a).toReal = (F.len γ a b).toReal := fun ha hab hb ↦ by
    rw [← F.len_add γ ha hab, ENNReal.toReal_add (hfin le_rfl (hab.trans hb)) (hfin ha hb),
      add_sub_cancel_left]
  intro x hx
  let g : ℝ → ℝ≥0∞ := fun t ↦
    ENNReal.ofReal (F.norm (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t (1 : ℝ)))
  let μ := MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hg : ∫⁻ t, g t ∂μ ≠ ⊤ := by rw [F.len_eq] at h; exact h
  let s : ℝ → Set ℝ := fun y ↦ Set.Ioo (min x y) (max x y)
  have hs : Filter.Tendsto (μ ∘ s) (𝓝[Set.Icc 0 1] x) (𝓝 0) := by
    have h1 : Filter.Tendsto (fun y : ℝ ↦ ENNReal.ofReal (max x y - min x y)) (𝓝[Set.Icc 0 1] x)
        (𝓝 0) := by
      have : Continuous fun y : ℝ ↦ ENNReal.ofReal (max x y - min x y) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      simpa using (this.tendsto x).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
      fun y ↦ ?_
    refine (MeasureTheory.Measure.restrict_apply_le _ _).trans ?_
    rw [Real.volume_Ioo]
  have h2 := MeasureTheory.tendsto_setLIntegral_zero hg hs
  have h3 : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∫⁻ t in s y, g t ∂μ = F.len γ (min x y) (max x y) := by
    intro y hy
    rw [F.len_eq, MeasureTheory.Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.2 (Set.Ioo_subset_Ioo (le_min hx.1 hy.1) (max_le hx.2 hy.2))]
  have h4 : Filter.Tendsto (fun y ↦ (∫⁻ t in s y, g t ∂μ).toReal) (𝓝[Set.Icc 0 1] x) (𝓝 0) := by
    have h5 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
    rw [ENNReal.toReal_zero] at h5
    exact h5
  refine tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero' (.of_forall fun _ ↦ _root_.dist_nonneg) ?_ h4)
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [h3 y hy, Real.dist_eq]
  rcases le_total x y with hxy | hxy
  · rw [min_eq_left hxy, max_eq_right hxy, hdiff hx.1 hxy hy.2, abs_of_nonneg ENNReal.toReal_nonneg]
  · rw [min_eq_right hxy, max_eq_left hxy, abs_sub_comm, hdiff hy.1 hxy hx.2,
      abs_of_nonneg ENNReal.toReal_nonneg]

/-- Points at distance less than `r` are joined in time `r` by a curve of speed at most one. -/
theorem exists_unit_speed_le {x y : M} {r : ℝ} (h : F.dist x y < ENNReal.ofReal r) :
    ∃ c : ℝ → M, (∀ s t, s ≤ t → F.dist (c s) (c t) ≤ ENNReal.ofReal (t - s)) ∧ c 0 = x ∧
      c r = y := by
  have hr : 0 < r := ENNReal.ofReal_pos.1 ((zero_le).trans_lt h)
  obtain ⟨γ, h0, h1, hγ, hl⟩ := F.exists_len_lt h
  have hfin : F.len γ 0 1 ≠ ⊤ := hl.ne_top
  have hfin' : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 1 → F.len γ a b ≠ ⊤ := fun ha hb ↦
    ne_top_of_le_ne_top hfin (F.len_mono γ ha hb)
  let l : ℝ → ℝ := fun t ↦ (F.len γ 0 t).toReal
  have hl1 : l 1 < r := (ENNReal.lt_ofReal_iff_toReal_lt hfin).1 hl
  have hadd : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 → F.len γ a b = ENNReal.ofReal (l b - l a) := by
    intro a b ha hab hb
    have : l b - l a = (F.len γ a b).toReal := by
      change (F.len γ 0 b).toReal - (F.len γ 0 a).toReal = _
      rw [← F.len_add γ ha hab, ENNReal.toReal_add (hfin' le_rfl (hab.trans hb)) (hfin' ha hb),
        add_sub_cancel_left]
    rw [this, ENNReal.ofReal_toReal (hfin' ha hb)]
  have hlm : ∀ {a b : ℝ}, a ≤ b → b ≤ 1 → l a ≤ l b := fun hab hb ↦
    ENNReal.toReal_mono (hfin' le_rfl hb) (F.len_mono γ le_rfl hab)
  let σ : ℝ → ℝ := fun t ↦ l t + (r - l 1) * t
  have hσ0 : σ 0 = 0 := by simp [σ, l, len_self]
  have hσ1 : σ 1 = r := by simp [σ]
  have hσ : ∀ {a b : ℝ}, a < b → b ≤ 1 → σ a < σ b := fun hab hb ↦
    add_lt_add_of_le_of_lt (hlm hab.le hb) (mul_lt_mul_of_pos_left hab (by linarith))
  have hσc : ContinuousOn σ (Set.Icc 0 1) :=
    (F.continuousOn_len γ hfin).add (by fun_prop)
  have hsurj : ∀ u ∈ Set.Icc (0 : ℝ) r, ∃ t ∈ Set.Icc (0 : ℝ) 1, σ t = u := by
    have := intermediate_value_Icc zero_le_one hσc
    rw [hσ0, hσ1] at this
    exact fun u hu ↦ this hu
  choose! τ hτ hστ using hsurj
  let q : ℝ → ℝ := fun u ↦ max 0 (min r u)
  have hq : ∀ u, q u ∈ Set.Icc 0 r := fun u ↦
    ⟨le_max_left _ _, max_le hr.le (min_le_left _ _)⟩
  have hinj : ∀ u ∈ Set.Icc (0 : ℝ) r, ∀ t ∈ Set.Icc (0 : ℝ) 1, σ t = u → τ u = t := by
    intro u hu t ht h
    rcases lt_trichotomy (τ u) t with h' | h' | h'
    · have := hσ h' ht.2; rw [hστ u hu] at this; linarith
    · exact h'
    · have := hσ h' (hτ u hu).2; rw [hστ u hu] at this; linarith
  refine ⟨fun u ↦ γ (τ (q u)), fun s t hst ↦ ?_, ?_, ?_⟩
  · have hqq : q s ≤ q t := max_le_max le_rfl (min_le_min le_rfl hst)
    have hqd : q t - q s ≤ t - s := by
      simp only [q]
      rcases max_cases 0 (min r t) with h1 | h1 <;> rcases max_cases 0 (min r s) with h2 | h2 <;>
        rcases min_cases r t with h3 | h3 <;> rcases min_cases r s with h4 | h4 <;> linarith
    have hs := hτ _ (hq s)
    have ht := hτ _ (hq t)
    have hττ : τ (q s) ≤ τ (q t) := by
      by_contra! h
      have := hσ h hs.2
      rw [hστ _ (hq s), hστ _ (hq t)] at this
      linarith
    refine (F.dist_le_len (hγ.mono (Set.Icc_subset_Icc hs.1 ht.2)) rfl rfl hττ).trans ?_
    rw [hadd hs.1 hττ ht.2]
    apply ENNReal.ofReal_le_ofReal
    have e1 : l (τ (q s)) + (r - l 1) * τ (q s) = q s := hστ _ (hq s)
    have e2 : l (τ (q t)) + (r - l 1) * τ (q t) = q t := hστ _ (hq t)
    have e3 : (r - l 1) * τ (q s) ≤ (r - l 1) * τ (q t) :=
      mul_le_mul_of_nonneg_left hττ (by linarith)
    linarith
  · have : q 0 = 0 := by simp [q, hr.le]
    change γ (τ (q 0)) = x
    rw [this, hinj 0 ⟨le_rfl, hr.le⟩ 0 ⟨le_rfl, zero_le_one⟩ hσ0, h0]
  · have : q r = r := by simp [q, hr.le]
    change γ (τ (q r)) = y
    rw [this, hinj r ⟨hr.le, le_rfl⟩ 1 ⟨zero_le_one, le_rfl⟩ hσ1, h1]

variable {F}

/-- On a connected manifold the distance is finite. -/
theorem DistInducesTopology.dist_ne_top [ConnectedSpace M] (hT : F.DistInducesTopology)
    (x y : M) : F.dist x y ≠ ⊤ := by
  let S : Set M := {y | F.dist x y < ⊤}
  have hopen : IsOpen S := isOpen_iff_mem_nhds.2 fun y hy ↦
    Filter.mem_of_superset (hT.ball_mem_nhds y one_pos) fun z hz ↦
      (F.dist_triangle x y z).trans_lt (ENNReal.add_lt_top.2 ⟨hy, lt_trans hz ENNReal.one_lt_top⟩)
  have hclosed : IsClosed S := isOpen_compl_iff.1 <| isOpen_iff_mem_nhds.2 fun y hy ↦
    Filter.mem_of_superset (hT.ball_mem_nhds y one_pos) fun z hz hxz ↦ hy <|
      (F.dist_triangle x z y).trans_lt (ENNReal.add_lt_top.2
        ⟨hxz, by rw [F.dist_comm]; exact lt_trans hz ENNReal.one_lt_top⟩)
  have hS : S = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩
    ⟨x, by change F.dist x x < ⊤; rw [F.dist_self]; exact ENNReal.zero_lt_top⟩
  exact (show y ∈ S from hS ▸ Set.mem_univ y).ne

/-- Points at distance zero are equal. -/
theorem DistInducesTopology.eq_of_dist_eq_zero [T2Space M] (hT : F.DistInducesTopology)
    {x y : M} (h : F.dist x y = 0) : x = y := by
  by_contra hne
  obtain ⟨r, hr, hrU⟩ := (hT x {y}ᶜ).1 (isOpen_compl_singleton.mem_nhds hne)
  exact hrU (show F.dist x y < r by rwa [h]) rfl

/-- The Finsler distance as a metric with the topology of the manifold. -/
@[instance_reducible]
def DistInducesTopology.metricSpace [T2Space M] [ConnectedSpace M] (hT : F.DistInducesTopology) :
    MetricSpace M :=
  let m : EMetricSpace M :=
    { edist := F.dist
      edist_self := F.dist_self
      edist_comm := F.dist_comm
      edist_triangle := F.dist_triangle
      eq_of_edist_eq_zero := hT.eq_of_dist_eq_zero }
  have key : ‹TopologicalSpace M› = m.toUniformSpace.toTopologicalSpace := by
    refine TopologicalSpace.ext_nhds fun x ↦ Filter.ext fun U ↦ ?_
    rw [hT x U, (@Metric.nhds_basis_eball M x m.toPseudoEMetricSpace).mem_iff]
    have : ∀ r : ℝ≥0∞, @Metric.eball M m.toEDist x r = {y | F.dist x y < r} := by
      intro r; ext y
      change F.dist y x < r ↔ F.dist x y < r
      rw [F.dist_comm]
    simp only [this]
  @EMetricSpace.toMetricSpace M (m.replaceTopology key) hT.dist_ne_top

/-- Every closed connected Finsler manifold: a nontrivial class with values in a commutative group
contains a periodic unit speed geodesic which is no longer than any given loop of the class. -/
theorem DistInducesTopology.exists_shortest [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [PathConnectedSpace M] (hT : F.DistInducesTopology)
    (hL : ∃ ε > 0, ∀ γ₀ γ₁ : C(AddCircle (1 : ℝ), M),
      (∀ t, F.dist (γ₀ t) (γ₁ t) < ε) → γ₀.Homotopic γ₁)
    {x₀ : M} {A : Type} [CommGroup A] (φ : FundamentalGroup M x₀ →* A) (a b : C(ℝ, M))
    (ha0 : a 0 = x₀) (ha1 : a 1 = x₀) (hb0 : b 0 = x₀) (hb1 : b 1 = x₀) :
    ∃ Ta Tb : ℝ, 0 ≤ Ta ∧ 0 ≤ Tb ∧ ∀ m : ℕ,
      LoopClass.W φ a 0 1 * LoopClass.W φ b 0 1 ^ m ≠ 1 →
      ∃ (γ : C(ℝ, M)) (T : ℝ), 0 < T ∧ T ≤ Ta + m * Tb ∧ Function.Periodic γ T ∧
        F.IsUnitGeodesic γ ∧
        LoopClass.W φ γ 0 T = LoopClass.W φ a 0 1 * LoopClass.W φ b 0 1 ^ m := by
  let _ := hT.metricSpace
  have hd : ∀ x y : M, F.dist x y = ENNReal.ofReal (Dist.dist x y) := fun x y ↦
    (ENNReal.ofReal_toReal (hT.dist_ne_top x y)).symm
  have hlen : LoopClass.LengthSpace M := by
    intro x y r hxy
    have h1 : F.dist x y < ENNReal.ofReal r := by
      rw [hd]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg _root_.dist_nonneg).2 hxy
    obtain ⟨c, hc, h0, h1⟩ := F.exists_unit_speed_le h1
    refine ⟨c, LoopClass.lipschitz_of_le fun s t hst ↦ ?_, h0, h1⟩
    have h2 := hc s t hst
    rw [hd] at h2
    rw [NNReal.coe_one, one_mul]
    exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 hst)).1 h2
  obtain ⟨ε, hε, hH⟩ : ∃ ε > 0, LoopClass.CloseHomotopic M ε := by
    obtain ⟨ε, hε, H⟩ := hL
    rcases eq_or_ne ε ⊤ with rfl | htop
    · exact ⟨1, one_pos, fun γ₀ γ₁ _ ↦ H γ₀ γ₁ fun t ↦ (hT.dist_ne_top _ _).lt_top⟩
    · refine ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, fun γ₀ γ₁ h ↦ H γ₀ γ₁ fun t ↦ ?_⟩
      rw [hd, ENNReal.ofReal_lt_iff_lt_toReal _root_.dist_nonneg htop]
      exact h t
  obtain ⟨Ta, hTa, hA⟩ := LoopClass.exists_reach (φ := φ) hε hH hlen a
  obtain ⟨Tb, hTb, hB⟩ := LoopClass.exists_reach (φ := φ) hε hH hlen b
  rw [ha0, ha1] at hA
  rw [hb0, hb1] at hB
  refine ⟨Ta, Tb, hTa, hTb, fun m hm ↦ ?_⟩
  have h := hA.trans hTa (by positivity) (hB.iterate hTb m)
  obtain ⟨γ, T, hT0, hTle, hper, hW, η, hη, hiso⟩ :=
    LoopClass.exists_local_isometry hε hH hlen hm (by positivity) h
  refine ⟨γ, T, hT0, hTle, hper, fun t ↦ ⟨η / 2, by linarith, fun s hs s' hs' ↦ ?_⟩, hW⟩
  rw [hd, hiso s s' (abs_lt.2 ⟨by linarith [hs.1, hs'.2], by linarith [hs.2, hs'.1]⟩)]

end FinslerMetric

end RecipLen
