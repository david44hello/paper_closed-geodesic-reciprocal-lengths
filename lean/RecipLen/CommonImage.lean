-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Finsler
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Tactic

/-!
A common image determines a prime closed geodesic up to starting point and direction.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace RecipLen

namespace FinslerMetric

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

/-- Textbook input (uniqueness for the geodesic equation): two unit speed geodesics which agree
near one time agree at all times. -/
def UniqueContinuation : Prop :=
  ∀ γ δ : ℝ → M, F.IsUnitGeodesic γ → F.IsUnitGeodesic δ →
    ∀ t₀ : ℝ, (∀ᶠ t in 𝓝 t₀, γ t = δ t) → γ = δ

variable {F}

/-- Shifting the time of a unit speed geodesic gives a unit speed geodesic. -/
theorem IsUnitGeodesic.shift {γ : ℝ → M} (hγ : F.IsUnitGeodesic γ) (a : ℝ) :
    F.IsUnitGeodesic fun t ↦ γ (a + t) := by
  intro t
  obtain ⟨ε, hε, H⟩ := hγ (a + t)
  refine ⟨ε, hε, fun s hs s' hs' ↦ ?_⟩
  have key := H (a + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    (a + s') ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
  rwa [add_sub_add_left_eq_sub] at key

/-- Reversing the time of a unit speed geodesic gives a unit speed geodesic. -/
theorem IsUnitGeodesic.reflect {γ : ℝ → M} (hγ : F.IsUnitGeodesic γ) (a : ℝ) :
    F.IsUnitGeodesic fun t ↦ γ (a - t) := by
  intro t
  obtain ⟨ε, hε, H⟩ := hγ (a - t)
  refine ⟨ε, hε, fun s hs s' hs' ↦ ?_⟩
  have key := H (a - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    (a - s') ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
  rwa [sub_sub_sub_cancel_left, abs_sub_comm] at key

/-- A distance preserving map from an open interval to the line is a shift or a reflection. -/
theorem shift_or_reflect_of_abs_sub_eq {φ : ℝ → ℝ} {t₀ δ : ℝ} (hδ : 0 < δ)
    (hφ : ∀ s ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∀ s' ∈ Set.Ioo (t₀ - δ) (t₀ + δ),
      |φ s - φ s'| = |s - s'|) :
    (∀ s ∈ Set.Ioo (t₀ - δ) (t₀ + δ), φ s = φ t₀ - t₀ + s) ∨
      (∀ s ∈ Set.Ioo (t₀ - δ) (t₀ + δ), φ s = φ t₀ + t₀ - s) := by
  have h₀ : t₀ ∈ Set.Ioo (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  have h₁ : t₀ + δ / 2 ∈ Set.Ioo (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  rcases abs_eq_abs.1 (hφ _ h₁ _ h₀) with h | h
  · refine Or.inl fun s hs ↦ ?_
    rcases abs_eq_abs.1 (hφ s hs _ h₀) with h' | h'
    · linarith
    · rcases abs_eq_abs.1 (hφ s hs _ h₁) with h'' | h'' <;> linarith
  · refine Or.inr fun s hs ↦ ?_
    rcases abs_eq_abs.1 (hφ s hs _ h₀) with h' | h'
    · rcases abs_eq_abs.1 (hφ s hs _ h₁) with h'' | h'' <;> linarith
    · linarith

/-- If the image of `γ` contains the image of `δ`, then near some time `δ` runs inside a short
arc of `γ`, on which `γ` preserves distances (Baire category). -/
theorem exists_common_arc [T2Space M] {γ δ : ℝ → M} (hγ : F.IsUnitGeodesic γ)
    (hγc : Continuous γ) (hδc : Continuous δ) (h : Set.range δ ⊆ Set.range γ) :
    ∃ (J : Set ℝ) (t₀ : ℝ), δ ⁻¹' (γ '' J) ∈ 𝓝 t₀ ∧
      ∀ s ∈ J, ∀ s' ∈ J, F.dist (γ s) (γ s') = ENNReal.ofReal |s - s'| := by
  choose ε hε H using hγ
  let J : ℝ → Set ℝ := fun t ↦ Set.Icc (t - ε t / 2) (t + ε t / 2)
  have hJ : ∀ t, J t ∈ 𝓝 t := fun t ↦
    Icc_mem_nhds (by linarith [hε t]) (by linarith [hε t])
  obtain ⟨S, hS, hcov⟩ := TopologicalSpace.countable_cover_nhds hJ
  have hclosed : ∀ t ∈ S, IsClosed (δ ⁻¹' (γ '' J t)) := fun t _ ↦
    ((isCompact_Icc.image hγc).isClosed).preimage hδc
  have hunion : ⋃ t ∈ S, δ ⁻¹' (γ '' J t) = Set.univ := by
    refine Set.eq_univ_of_forall fun s ↦ ?_
    obtain ⟨u, hu⟩ := h ⟨s, rfl⟩
    have hu' : u ∈ ⋃ t ∈ S, J t := hcov ▸ Set.mem_univ u
    obtain ⟨t, ht, hut⟩ := Set.mem_iUnion₂.1 hu'
    exact Set.mem_iUnion₂.2 ⟨t, ht, u, hut, hu⟩
  obtain ⟨t₀, h₀⟩ := (dense_biUnion_interior_of_closed hclosed hS hunion).nonempty
  obtain ⟨t, -, ht₀⟩ := Set.mem_iUnion₂.1 h₀
  have hsub : J t ⊆ Set.Ioo (t - ε t) (t + ε t) := fun s hs ↦
    ⟨by linarith [hs.1, hε t], by linarith [hs.2, hε t]⟩
  exact ⟨J t, t₀, mem_interior_iff_mem_nhds.1 ht₀,
    fun s hs s' hs' ↦ H t s (hsub hs) s' (hsub hs')⟩

/-- Two unit speed geodesics with nested images agree near some time, up to a shift or a
reflection of the time. -/
theorem exists_eventuallyEq [T2Space M] {γ δ : ℝ → M} (hγ : F.IsUnitGeodesic γ)
    (hδ : F.IsUnitGeodesic δ) (hγc : Continuous γ) (hδc : Continuous δ)
    (h : Set.range δ ⊆ Set.range γ) :
    ∃ a t₀ : ℝ, (∀ᶠ t in 𝓝 t₀, δ t = γ (a + t)) ∨ (∀ᶠ t in 𝓝 t₀, δ t = γ (a - t)) := by
  obtain ⟨J, t₀, hJ, hdist⟩ := exists_common_arc hγ hγc hδc h
  obtain ⟨ε₁, hε₁, H₁⟩ := Metric.mem_nhds_iff.1 hJ
  obtain ⟨ε₂, hε₂, H₂⟩ := hδ t₀
  obtain ⟨r, hr, hr₁, hr₂⟩ : ∃ r > 0, r ≤ ε₁ ∧ r ≤ ε₂ :=
    ⟨min ε₁ ε₂, lt_min hε₁ hε₂, min_le_left _ _, min_le_right _ _⟩
  have hmem : ∀ s ∈ Set.Ioo (t₀ - r) (t₀ + r), ∃ u ∈ J, γ u = δ s := fun s hs ↦
    H₁ (Metric.ball_subset_ball hr₁ (Real.ball_eq_Ioo t₀ r ▸ hs))
  choose! φ hφJ hφ using hmem
  have hsub : Set.Ioo (t₀ - r) (t₀ + r) ⊆ Set.Ioo (t₀ - ε₂) (t₀ + ε₂) :=
    Set.Ioo_subset_Ioo (by linarith) (by linarith)
  have hiso : ∀ s ∈ Set.Ioo (t₀ - r) (t₀ + r), ∀ s' ∈ Set.Ioo (t₀ - r) (t₀ + r),
      |φ s - φ s'| = |s - s'| := fun s hs s' hs' ↦ by
    have e := hdist _ (hφJ s hs) _ (hφJ s' hs')
    rw [hφ s hs, hφ s' hs', H₂ s (hsub hs) s' (hsub hs')] at e
    exact ((ENNReal.ofReal_eq_ofReal_iff (abs_nonneg _) (abs_nonneg _)).1 e).symm
  have hnhds : Set.Ioo (t₀ - r) (t₀ + r) ∈ 𝓝 t₀ :=
    Ioo_mem_nhds (by linarith) (by linarith)
  rcases shift_or_reflect_of_abs_sub_eq hr hiso with hs | hs
  · exact ⟨φ t₀ - t₀, t₀, Or.inl (Filter.mem_of_superset hnhds fun s hs' ↦ by
      simp only [Set.mem_ofPred_eq]; rw [← hs s hs', hφ s hs'])⟩
  · exact ⟨φ t₀ + t₀, t₀, Or.inr (Filter.mem_of_superset hnhds fun s hs' ↦ by
      simp only [Set.mem_ofPred_eq]; rw [← hs s hs', hφ s hs'])⟩

variable (F)

/-- Two prime closed geodesics with the same image differ by the starting point and possibly the
direction. -/
theorem eq_up_to_phase_of_range_eq [T2Space M] (hU : F.UniqueContinuation)
    (hcont : ∀ γ : ℝ → M, F.IsUnitGeodesic γ → Continuous γ)
    (c c' : F.PrimeClosedGeodesic) (h : Set.range c.curve = Set.range c'.curve) :
    ∃ s : ℝ, (∀ t, c'.curve t = c.curve (s + t)) ∨ (∀ t, c'.curve t = c.curve (s - t)) := by
  obtain ⟨a, t₀, H⟩ := exists_eventuallyEq c.isGeodesic c'.isGeodesic
    (hcont _ c.isGeodesic) (hcont _ c'.isGeodesic) h.ge
  refine ⟨a, H.imp (fun H ↦ ?_) fun H ↦ ?_⟩
  · exact congrFun (hU _ _ c'.isGeodesic (c.isGeodesic.shift a) t₀ H)
  · exact congrFun (hU _ _ c'.isGeodesic (c.isGeodesic.reflect a) t₀ H)

/-- One of the two inequalities between the lengths. -/
theorem length_le_of_range_eq [T2Space M] (hU : F.UniqueContinuation)
    (hcont : ∀ γ : ℝ → M, F.IsUnitGeodesic γ → Continuous γ)
    (c c' : F.PrimeClosedGeodesic) (h : Set.range c.curve = Set.range c'.curve) :
    c'.length ≤ c.length := by
  refine c'.traversed_once _ c.length_pos fun t ↦ ?_
  obtain ⟨s, H | H⟩ := F.eq_up_to_phase_of_range_eq hU hcont c c' h
  · rw [H, H, ← add_assoc, c.periodic]
  · rw [H, H, ← sub_sub, c.periodic.sub_eq]

/-- In particular the two lengths agree. -/
theorem length_eq_of_range_eq [T2Space M] (hU : F.UniqueContinuation)
    (hcont : ∀ γ : ℝ → M, F.IsUnitGeodesic γ → Continuous γ)
    (c c' : F.PrimeClosedGeodesic) (h : Set.range c.curve = Set.range c'.curve) :
    c.length = c'.length := by
  exact le_antisymm (F.length_le_of_range_eq hU hcont c' c h.symm)
    (F.length_le_of_range_eq hU hcont c c' h)

end FinslerMetric

end RecipLen
