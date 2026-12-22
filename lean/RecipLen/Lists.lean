-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Derived.Level
public import RecipLen.Derived.Small
public import RecipLen.Derived.Unique
public import RecipLen.Derived.TopClass
public import RecipLen.FixedSet.Main
public import RecipLen.OneGenerator
public import RecipLen.Several

/-!
The lists of facts which the main theorem assumes. The longer lists used by the single sections are
derived from them: they also contain statements which follow from the ones assumed here.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RecipLen

/-- The inputs for the ordinary part of Proposition 2.1, without the ranks at one critical level. -/
structure FinslerMetric.GeometryCore {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)
    (k : Type) [Field k] : Prop where
  small : F.SmallSublevels
  noCritical : F.NoCriticalLevel
  meanIndex : F.MeanIndexBound
  frequency : F.MeanFrequencyBound
  monotone : F.IndexMonotone
  nullity : F.NullityOfIterates
  pointRanks : F.PointRanks k

/-- The same for all closed connected manifolds of dimension at least two, all metrics and fields. -/
def PrintedGeometryCore : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)
    (k : Type) [Field k], 2 ≤ n → F.GeometryCore k

/-- Textbook theorems of algebraic topology, without excision and Mayer-Vietoris. -/
structure TopologyCore : Prop where
  homotopy : ∀ (k : Type) [Field k], HomotopyInvariance k
  compactImage : ∀ (k : Type) [Field k], ManifoldCompactImage k
  smallSimplices : ∀ (k : Type) [Field k], Cuts.SmallSimplices k
  serre : ∀ (k : Type) [Field k], Cuts.SerreVanishing k
  thom : ∀ (k : Type) [Field k], Cuts.ThomClass k
  borel : ∀ (k : Type) [Field k], BorelComparison k
  tube : FixedSetTube
  manifoldAbove : ∀ (k : Type) [Field k], ManifoldHomologyAbove k

/-- Theorems on closed manifolds with a reversible Finsler metric, with one input on short
geodesics. -/
structure GeodesicCore : Prop where
  short : ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] (F : FinslerMetric n M),
    F.DistInducesTopology → Nonempty F.UniqueShortGeodesics
  cover : ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M),
    Nonempty F.GoodCover
  polygons : PrintedPolygonModel
  crossing : ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (F : FinslerMetric n M), F.CrossingHomotopy

/-- The theorems on rational homotopy and free loop spaces, without the ones on closed manifolds. -/
structure RationalCore : Prop where
  minimalModel : Lemma31.ExistsMinimalModel
  modelCohomology : Lemma31.ModelComputesCohomology
  freeLoopModel : Lemma31.FreeLoopModel
  loopComparison : Lemma31.LoopComparison
  singleClass : Lemma31.SingleClassIff

/-- The cited theorems for one rational generator, without the ones on the homology of `M`. -/
structure OneGeneratorCore : Prop where
  basedLoops : ∃ cp : ∀ (k : Type) [Field k], Cuts.CrossProduct k,
    (∀ (k : Type) [Field k], Cuts.Kunneth k (cp k)) ∧ FinslerMetric.LoopHomologyOneGenerator cp
  wholeSpace : ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SimplyConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M],
    4 ≤ n → TruncatedPolynomial ℚ M n → ∀ F : FinslerMetric n M, F.WholeSpaceFacts
  circle : ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SimplyConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (F : FinslerMetric n M) (p : ℕ) [Fact p.Prime], p ≠ 2 →
      Nonempty (Odd.CircleData p (ZMod p) F.LoopSpace)

/-! ### The long lists -/

/-- The homology of a closed manifold vanishes above its dimension: a closed manifold is second
countable. -/
theorem TopologyCore.closedAbove (h : TopologyCore) : ManifoldHomologyVanishes ℚ := by
  intro n M _ _ _ _ _ j hj
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) M
  exact h.manifoldAbove ℚ n M j hj

theorem TopologyCore.facts (h : TopologyCore) : TopologyFacts where
  homotopy := h.homotopy
  excision k _ := Cuts.excision_of_smallSimplices (h.smallSimplices k)
  mayerVietoris k _ X _ := Cuts.mayerVietoris_of_smallSimplices (h.smallSimplices k) X
  compactImage := h.compactImage
  smallSimplices := h.smallSimplices
  serre := h.serre
  thom := h.thom
  borel := h.borel
  fixedSet _ k _ hp := fixedSetHighDegrees (h.homotopy k)
    (Cuts.excision_of_smallSimplices (h.smallSimplices k)) h.tube (h.manifoldAbove k) hp

theorem GeodesicCore.facts (h : GeodesicCore) (hO : OutsideFacts) : GeodesicFacts where
  chords := FinslerMetric.shortGeodesicsExist_of_unique h.short
  short n M _ _ _ _ _ _ F :=
    (h.short n M F (hO.unique_continuation n M F).2).map fun G ↦ G.toShortGeodesics
  cover := h.cover
  polygons := h.polygons
  crossing := h.crossing

theorem printedGeometry_of_core (h : PrintedGeometryCore) (hT : TopologyCore) (hG : GeodesicCore) :
    PrintedGeometry := by
  intro n M _ _ _ _ _ _ F k _ hn
  have hI := h n M F k hn
  exact
    { small := hI.small
      noCritical := hI.noCritical
      oneCritical := F.oneCriticalLevel_of_homotopy (hT.homotopy k) (hT.facts.excision k)
        hI.noCritical (hG.crossing n M F)
      meanIndex := hI.meanIndex
      frequency := hI.frequency
      monotone := hI.monotone
      nullity := hI.nullity
      pointRanks := hI.pointRanks }

theorem RationalCore.facts (h : RationalCore) (hT : TopologyCore) : RationalFacts where
  minimalModel := h.minimalModel
  modelCohomology := h.modelCohomology
  freeLoopModel := h.freeLoopModel
  loopComparison := h.loopComparison
  noCohomologyAbove := closedManifoldVanishing_of_homology hT.closedAbove
  singleClass := h.singleClass
  noHomologyAbove := hT.closedAbove

theorem OneGeneratorCore.facts (h : OneGeneratorCore) (hT : TopologyCore) (hM : TopHomologyClass) :
    OneGeneratorFacts where
  topClass := topClass_of_homology hM
  noCohomologyAbove := closedManifoldVanishing_of_homology hT.closedAbove
  basedLoops := h.basedLoops
  wholeSpace := h.wholeSpace
  circle := h.circle

end RecipLen
