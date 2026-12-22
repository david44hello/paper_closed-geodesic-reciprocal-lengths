-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.CommonImage
public import RecipLen.Counting
public import RecipLen.Cover.LocalIsometry
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Covering.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
Finite coverings with the lifted Finsler metric, and the statement of the descent step.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RecipLen

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- A finite smooth covering of `N` by a closed manifold, with the lifted metric. -/
structure FiniteCover (F : FinslerMetric n N) where
  Total : Type
  [top : TopologicalSpace Total]
  [charted : ChartedSpace (EuclideanSpace ℝ (Fin n)) Total]
  [smooth : IsManifold (𝓡 n) ∞ Total]
  [t2 : T2Space Total]
  [compact : CompactSpace Total]
  [connected : ConnectedSpace Total]
  proj : Total → N
  covering : IsCoveringMap proj
  localDiffeo : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ proj
  surjective : Function.Surjective proj
  degree : ℕ
  fiber_card : ∀ y : N, (proj ⁻¹' {y}).encard ≤ degree
  metric : FinslerMetric n Total
  isometric : ∀ (x : Total) (v : TangentSpace (𝓡 n) x),
    metric.norm x v = F.norm (proj x) (mfderiv (𝓡 n) (𝓡 n) proj x v)

attribute [instance] FiniteCover.top FiniteCover.charted FiniteCover.smooth FiniteCover.t2
  FiniteCover.compact FiniteCover.connected

/-- A closed geodesic is not its own reverse: `γ(s - t) = γ(t)` for all `t` is impossible. So the
two directions of a prime closed geodesic are two different oriented circles. -/
theorem FinslerMetric.not_self_reverse (F : FinslerMetric n N) {γ : ℝ → N}
    (hγ : F.IsUnitGeodesic γ) (s : ℝ) : ¬ ∀ t, γ (s - t) = γ t := by
  intro h
  obtain ⟨ε, hε, H⟩ := hγ (s / 2)
  have h0 := H (s / 2) ⟨by linarith, by linarith⟩ (s / 2) ⟨by linarith, by linarith⟩
  have h1 := H (s / 2 - ε / 2) ⟨by linarith, by linarith⟩ (s / 2 + ε / 2)
    ⟨by linarith, by linarith⟩
  have h2 : γ (s / 2 - ε / 2) = γ (s / 2 + ε / 2) := by
    rw [← h (s / 2 + ε / 2)]; congr 1; ring
  have h3 := H (s / 2 + ε / 2) ⟨by linarith, by linarith⟩ (s / 2 + ε / 2)
    ⟨by linarith, by linarith⟩
  rw [h2, h3] at h1
  have : |s / 2 - ε / 2 - (s / 2 + ε / 2)| = ε := by
    rw [show s / 2 - ε / 2 - (s / 2 + ε / 2) = -ε by ring, abs_neg, abs_of_pos hε]
  rw [this] at h1
  simp at h1
  linarith

namespace FiniteCover

variable {F : FinslerMetric n N} (c : FiniteCover F)

theorem isPullback : c.metric.IsPullback F c.proj := c.isometric

/-- The projection of a prime closed geodesic is a prime closed geodesic, possibly repeated. -/
theorem exists_prime_proj (hT : F.DistInducesTopology) (g : c.metric.PrimeClosedGeodesic) :
    ∃ g₀ : F.PrimeClosedGeodesic, g₀.curve = c.proj ∘ g.curve ∧ g₀.length ≤ g.length :=
  (c.isPullback.isUnitGeodesic_comp c.localDiffeo c.covering hT g.isGeodesic).exists_prime
    g.length_pos (g.periodic.comp c.proj)

/-- The map from the prime images upstairs to the prime images downstairs. -/
def projImage (hT : F.DistInducesTopology) (S : c.metric.primeImages) : F.primeImages :=
  ⟨c.proj '' S, by
    obtain ⟨g, hg⟩ := S.2
    obtain ⟨g₀, h₀, -⟩ := c.exists_prime_proj hT g
    exact ⟨g₀, by rw [h₀, Set.range_comp, hg]⟩⟩

/-- The length upstairs is at least the length downstairs. -/
theorem length_projImage_le [T2Space N] (hT : F.DistInducesTopology)
    (hU : F.UniqueContinuation) (hcont : ∀ γ : ℝ → N, F.IsUnitGeodesic γ → Continuous γ)
    (r : F.Representatives) (r' : c.metric.Representatives) (S : c.metric.primeImages) :
    (r.geodesic (c.projImage hT S)).length ≤ (r'.geodesic S).length := by
  obtain ⟨g₀, h₀, hl⟩ := c.exists_prime_proj hT (r'.geodesic S)
  refine (F.length_eq_of_range_eq hU hcont _ g₀ ?_).trans_le hl
  rw [r.range_eq, h₀, Set.range_comp, r'.range_eq]
  rfl

/-- An image over the image of the prime `g` has a parametrization which projects exactly
to `g`. -/
theorem exists_lift [T2Space N] (hT : F.DistInducesTopology)
    (hU : F.UniqueContinuation) (hcont : ∀ γ : ℝ → N, F.IsUnitGeodesic γ → Continuous γ)
    (g : F.PrimeClosedGeodesic) (S : c.metric.primeImages)
    (h : c.proj '' (S : Set c.Total) = Set.range g.curve) :
    ∃ γ : ℝ → c.Total, Continuous γ ∧ c.proj ∘ γ = g.curve ∧ Set.range γ = S := by
  obtain ⟨g', hg'⟩ := S.2
  have hc := c.isPullback.continuous_of_isUnitGeodesic c.localDiffeo c.covering hT g'.isGeodesic
  obtain ⟨g₀, h₀, -⟩ := c.exists_prime_proj hT g'
  obtain ⟨s, H | H⟩ := F.eq_up_to_phase_of_range_eq hU hcont g₀ g
    (by rw [h₀, Set.range_comp, hg', h])
  · refine ⟨g'.curve ∘ Equiv.addLeft s, hc.comp (continuous_const.add continuous_id), ?_, ?_⟩
    · funext t; rw [H, h₀]; rfl
    · rw [(Equiv.addLeft s).surjective.range_comp, hg']
  · refine ⟨g'.curve ∘ Equiv.subLeft s, hc.comp (continuous_const.sub continuous_id), ?_, ?_⟩
    · funext t; rw [H, h₀]; rfl
    · rw [(Equiv.subLeft s).surjective.range_comp, hg']

/-- At most `degree` prime images lie over one prime image. -/
theorem encard_projImage_fiber_le [T2Space N] (hT : F.DistInducesTopology)
    (hU : F.UniqueContinuation) (hcont : ∀ γ : ℝ → N, F.IsUnitGeodesic γ → Continuous γ)
    (S₀ : F.primeImages) : {S | c.projImage hT S = S₀}.encard ≤ c.degree := by
  obtain ⟨g, hg⟩ := S₀.2
  have hex : ∀ S : c.metric.primeImages, c.projImage hT S = S₀ →
      ∃ γ : ℝ → c.Total, Continuous γ ∧ c.proj ∘ γ = g.curve ∧ Set.range γ = S := fun S hS ↦
    c.exists_lift hT hU hcont g S (by rw [hg, ← hS]; rfl)
  have : Nonempty c.Total := inferInstance
  choose! γ hγc hγp hγr using hex
  refine (Set.encard_le_encard_of_injOn (f := fun S ↦ γ S 0) (t := c.proj ⁻¹' {g.curve 0})
    (fun S hS ↦ congrFun (hγp S hS) 0) fun S hS S' hS' h ↦ ?_).trans (c.fiber_card _)
  have : γ S = γ S' := c.covering.eq_of_comp_eq (hγc S hS) (hγc S' hS')
    ((hγp S hS).trans (hγp S' hS').symm) 0 h
  exact Subtype.ext (by rw [← hγr S hS, this, hγr S' hS'])

theorem one_le_degree : 1 ≤ c.degree := by
  obtain ⟨x⟩ : Nonempty c.Total := inferInstance
  have h : 1 ≤ (c.proj ⁻¹' {c.proj x}).encard := Set.one_le_encard_iff_nonempty.2 ⟨x, rfl⟩
  exact_mod_cast h.trans (c.fiber_card _)

/-- The covering, as input of the abstract counting statement. -/
def coveringData [T2Space N] (hT : F.DistInducesTopology)
    (hU : F.UniqueContinuation) (hcont : ∀ γ : ℝ → N, F.IsUnitGeodesic γ → Continuous γ)
    (r : F.Representatives) (r' : c.metric.Representatives) :
    GeodesicReciprocal.FiniteCoveringData F.primeImages c.metric.primeImages where
  down := F.spectrum r
  up := c.metric.spectrum r'
  deg := c.degree
  hdeg := c.one_le_degree
  proj := c.projImage hT
  fiber_finite S₀ :=
    (Set.encard_le_coe_iff_finite_ncard_le.1 (c.encard_projImage_fiber_le hT hU hcont S₀)).1
  fiber_card_le S₀ :=
    (Set.encard_le_coe_iff_finite_ncard_le.1 (c.encard_projImage_fiber_le hT hU hcont S₀)).2
  len_ge := c.length_projImage_le hT hU hcont r r'

end FiniteCover

/-- Descent through a finite covering (first paragraph of the proof of Theorem 1.1). The
hypothesis `hT` is the textbook fact that the Finsler distance of `N` induces the topology. -/
theorem descent [T2Space N] [CompactSpace N] [ConnectedSpace N] (F : FinslerMetric n N)
    (c : FiniteCover F) (hT : F.DistInducesTopology)
    (hU : F.UniqueContinuation) (hcont : ∀ γ : ℝ → N, F.IsUnitGeodesic γ → Continuous γ)
    (r : F.Representatives) (r' : c.metric.Representatives)
    (h : c.metric.reciprocalSum r' = ⊤) : F.reciprocalSum r = ⊤ := by
  rw [FinslerMetric.reciprocalSum_eq_top_iff] at h ⊢
  exact fun hs ↦ h (GeodesicReciprocal.section_6_covering_descent
    (c.coveringData hT hU hcont r r') hs)

end RecipLen
