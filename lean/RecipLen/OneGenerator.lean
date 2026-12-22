-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.OddJoin
public import RecipLen.LoopCross.Homotopy
public import RecipLen.Based
public import RecipLen.Free.Main
public import RecipLen.Free.Cover
public import RecipLen.FillingBound
public import RecipLen.Assembly

/-!
Section 4: one rational generator, dimension at least four. Every hypothesis is a printed result
or a textbook fact. Its definition gives the source and says where Lean differs.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal
open GeodesicReciprocal

noncomputable section

namespace RecipLen

/-- Textbook theorems of algebraic topology, for all fields of coefficients. The source of each one
stands in its own definition. -/
structure TopologyFacts : Prop where
  homotopy : ∀ (k : Type) [Field k], HomotopyInvariance k
  excision : ∀ (k : Type) [Field k], Excision k
  mayerVietoris : ∀ (k : Type) [Field k] (X : Type) [TopologicalSpace X],
    Nonempty (MayerVietoris k X)
  compactImage : ∀ (k : Type) [Field k], ManifoldCompactImage k
  smallSimplices : ∀ (k : Type) [Field k], Cuts.SmallSimplices k
  serre : ∀ (k : Type) [Field k], Cuts.SerreVanishing k
  thom : ∀ (k : Type) [Field k], Cuts.ThomClass k
  borel : ∀ (k : Type) [Field k], BorelComparison k
  fixedSet : ∀ (p : ℕ) (k : Type) [Field k], FixedSetHighDegrees p k

/-- Textbook and printed theorems on closed manifolds with a reversible Finsler metric: short
geodesics, good covers, polygon models, and the two homotopies at one critical level. -/
structure GeodesicFacts : Prop where
  chords : FinslerMetric.ShortGeodesicsExist
  short : ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M),
    Nonempty F.ShortGeodesics
  cover : ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M),
    Nonempty F.GoodCover
  polygons : PrintedPolygonModel
  crossing : ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (F : FinslerMetric n M), F.CrossingHomotopy

/-- The cited theorems on a closed simply connected manifold of dimension at least four whose
rational cohomology ring is `ℚ[x]/(x^(h+1))`, and on its loop space. -/
structure OneGeneratorFacts : Prop where
  /-- [Hatcher, Theorem 3.26]: the top rational class of a closed simply connected manifold -/
  topClass : TopClass
  /-- [Hatcher, Theorem 3.26 and Proposition 3.29] -/
  noCohomologyAbove : Lemma31.ClosedManifoldVanishing
  /-- the homology cross product, with the Künneth theorem, and [CDZ, Lemma 4.1] for the product
  of loops built from it -/
  basedLoops : ∃ cp : ∀ (k : Type) [Field k], Cuts.CrossProduct k,
    (∀ (k : Type) [Field k], Cuts.Kunneth k (cp k)) ∧ FinslerMetric.LoopHomologyOneGenerator cp
  /-- [CDZ, Proposition 3.1] -/
  wholeSpace : ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SimplyConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M],
    4 ≤ n → TruncatedPolynomial ℚ M n → ∀ F : FinslerMetric n M, F.WholeSpaceFacts
  /-- [CDZ, (2.1), (2.2), (2.3)] -/
  circle : ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SimplyConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (F : FinslerMetric n M) (p : ℕ) [Fact p.Prime], p ≠ 2 →
      Nonempty (Odd.CircleData p (ZMod p) F.LoopSpace)

/-- The inputs which every crossing uses, from the lists of facts. -/
theorem loopInputs (hO : OutsideFacts) (hP : PrintedGeometry) (hT : TopologyFacts)
    (hG : GeodesicFacts) {n : ℕ} (hn : 2 ≤ n) {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M) (r : F.Representatives)
    (hconv : ReciprocalSumConverges (F.spectrum r)) (k : Type) [Field k] : F.LoopInputs k where
  unique := (hO.unique_continuation n M F).1
  dist := (hO.unique_continuation n M F).2
  noCritical := (hP n M F k hn).noCritical
  crossing := FinslerMetric.crossingInclusion_of_homotopy (hT.homotopy k) (hG.crossing n M F)
    (FinslerMetric.isIsolated_of_converges (hO.unique_continuation n M F).1
      (hO.unique_continuation n M F).2 r hconv)
  excision := hT.excision k
  comparison := hT.borel k

variable {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [SimplyConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

/-- **Lemma 4.1.** One generator, dimension at least four: outside finitely many primes the filling
bound holds over `𝔽_p`, with `C` independent of `p`. -/
theorem lemma_4_1 (hO : OutsideFacts) (hT : TopologyFacts) (hG : GeodesicFacts)
    (h1 : OneGeneratorFacts) (hn : 4 ≤ n) (hM' : OneGenerator ℚ M) (F : FinslerMetric n M) :
    ∃ C > (0 : ℝ), ∃ bad : Finset ℕ, ∀ (p : ℕ) [Fact p.Prime], p ∉ bad →
      ∃ D ≥ (0 : ℝ), ∃ E ≥ (0 : ℝ), FillingBound F (ZMod p) C D E := by
  have hM : TruncatedPolynomial ℚ M n := truncated_of_oneGenerator h1.noCohomologyAbove h1.topClass (by omega) hM'
  obtain ⟨hU, hd⟩ := hO.unique_continuation n M F
  obtain ⟨geod⟩ := hG.short n M F
  obtain ⟨cov⟩ := hG.cover n M F
  obtain ⟨cp, hkun, hloop⟩ := h1.basedLoops
  obtain ⟨o⟩ : Nonempty M := inferInstance
  exact F.fillingBound_of_based hd (fun p _ ↦ hT.homotopy (ZMod p))
    (fun p _ ↦ (hT.mayerVietoris (ZMod p) F.LoopSpace).some) (cov.hasConvexCover) o
    (F.based_filling_resonance hn hM hd o cp hkun (fun k _ ↦ hT.smallSimplices k)
      (fun k _ ↦ hT.serre k) (fun k _ ↦ hT.thom k) hG.chords hloop
      (F.based_degree_filling hn hM hd o geod cov (fun p _ ↦ hT.homotopy (ZMod p))
        (fun p _ ↦ (hT.mayerVietoris (ZMod p) (F.PathTo o)).some) fun p _ ↦ hT.compactImage (ZMod p)))

/-- **Proposition 4.4**: one generator, dimension at least four. -/
theorem proposition_4_4 (hO : OutsideFacts) (hP : PrintedGeometry) (hT : TopologyFacts)
    (hG : GeodesicFacts) (h1 : OneGeneratorFacts) (hn : 4 ≤ n) (hM : OneGenerator ℚ M)
    (F : FinslerMetric n M) (r : F.Representatives) : F.reciprocalSum r = ⊤ := by
  obtain ⟨hU, hd⟩ := hO.unique_continuation n M F
  have hconv : F.reciprocalSum r ≠ ⊤ → ReciprocalSumConverges (F.spectrum r) :=
    fun hS ↦ not_not.1 (mt (F.reciprocalSum_eq_top_iff r).2 hS)
  exact proposition_4_4_of hn hM F (fun p _ ↦ hT.homotopy (ZMod p)) hU hd
    (fun hn hM ↦ lemma_4_1 hO hT hG h1 hn hM F) (fun hn hM ↦ h1.wholeSpace n M hn
      (truncated_of_oneGenerator h1.noCohomologyAbove h1.topClass (by omega) hM) F)
    (fun p _ hp ↦ h1.circle n M F p hp) r
    (fun hS p _ ↦ proposition_2_1_of_printed hP F (by omega) hU hd r hS (ZMod p))
    (fun _ p _ _ ↦ F.cyclicLocalization (Fact.out : p.Prime) (hT.homotopy (ZMod p))
      (hT.fixedSet p (ZMod p)) (hG.polygons n M F))
    fun hS p _ _ ↦ F.crossingPieces (Fact.out : p.Prime).pos
      (loopInputs hO hP hT hG (by omega) F r (hconv hS) (ZMod p)) r (hconv hS)

end RecipLen
