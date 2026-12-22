-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.FromBased
public import RecipLen.CohomologyRing
public import RecipLen.Fixed.Main
public import RecipLen.Cuts.Main
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Algebra.Field.ZMod

/-!
Lemma 4.1 on the based loop space.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RecipLen.FinslerMetric

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

/-- The loops based at `o`. -/
def basedLoops (o : M) : Set F.LoopSpace := {γ | γ.1 0 = o}

/-- Additive filling in one fixed degree `b`: a class below length `a` which dies in the based loop
space dies below `a + β`. -/
def DegreeFilling (k : Type) [Field k] (o : M) (b : ℕ) (β : ℝ) : Prop :=
  ∀ (a : ℝ) (z : setHomology k (below F.realLength (F.basedLoops o) a) b),
    setHomologyMap k (Set.inter_subset_left :
      below F.realLength (F.basedLoops o) a ⊆ F.basedLoops o) b z = 0 →
    ∀ (h : below F.realLength (F.basedLoops o) a ⊆ below F.realLength (F.basedLoops o) (a + β)),
      setHomologyMap k h b z = 0

/-- Below a fixed length only boundedly many degrees reach the homology of the based loop space. -/
def BoundedDegrees (k : Type) [Field k] (o : M) : Prop :=
  ∀ a : ℝ, ∃ J : ℕ, ∀ j ≥ J, setHomologyMap k (Set.inter_subset_left :
    below F.realLength (F.basedLoops o) a ⊆ F.basedLoops o) j = 0

section

variable [T2Space M] [CompactSpace M] [SimplyConnectedSpace M] (hn : 4 ≤ n)
  (hM : TruncatedPolynomial ℚ M n)
include hn hM

/-- Filling at a fixed level and in a fixed degree. -/
theorem based_degree_filling (hd : F.DistInducesTopology) (o : M)
    (geod : F.ShortGeodesics) (cov : F.GoodCover)
    (hom : ∀ (p : ℕ) [Fact p.Prime], HomotopyInvariance (ZMod p))
    (mv : ∀ (p : ℕ) [Fact p.Prime], MayerVietoris (ZMod p) (F.PathTo o))
    (cpt : ∀ (p : ℕ) [Fact p.Prime], ManifoldCompactImage (ZMod p)) :
    ∃ bad : Finset ℕ, ∀ (p : ℕ) [Fact p.Prime], p ∉ bad →
      F.BoundedDegrees (ZMod p) o ∧ ∀ b : ℕ, ∃ β ≥ (0 : ℝ), F.DegreeFilling (ZMod p) o b β :=
  ⟨∅, fun p _ _ ↦ based_filling_of_inputs hd geod (hom p) cov o (mv p) (cpt p)⟩

/-- The two cuts and what follows from them. The
slope is bounded by a constant which does not depend on `p`. The hypotheses `cp` to `hloop` are
textbook theorems, stated in `Cuts.Inputs`, `Cuts.Inputs2`, `Cuts.Geometry` and `Cuts.Main`. -/
theorem based_filling_resonance (hd : F.DistInducesTopology) (o : M)
    (cp : ∀ (k : Type) [Field k], Cuts.CrossProduct k)
    (hkun : ∀ (k : Type) [Field k], Cuts.Kunneth k (cp k))
    (hsmall : ∀ (k : Type) [Field k], Cuts.SmallSimplices k)
    (hserre : ∀ (k : Type) [Field k], Cuts.SerreVanishing k)
    (hthom : ∀ (k : Type) [Field k], Cuts.ThomClass k)
    (hgeod : ShortGeodesicsExist) (hloop : LoopHomologyOneGenerator cp)
    (hfix : ∃ bad : Finset ℕ, ∀ (p : ℕ) [Fact p.Prime], p ∉ bad →
      F.BoundedDegrees (ZMod p) o ∧ ∀ b : ℕ, ∃ β ≥ (0 : ℝ), F.DegreeFilling (ZMod p) o b β) :
    ∃ C > (0 : ℝ), ∃ bad : Finset ℕ, ∀ (p : ℕ) [Fact p.Prime], p ∉ bad →
      ∃ χ > (0 : ℝ), χ ≤ C ∧ ∃ D ≥ (0 : ℝ), ∃ E ≥ (0 : ℝ),
        FillingProperty (ZMod p) F.realLength (F.basedLoops o) D ∧
        ResonanceProperty (ZMod p) F.realLength (F.basedLoops o) χ E := by
  obtain ⟨C, hC, bad, h⟩ := F.based_from_cuts hn hM hd o cp hkun hsmall hserre hthom hgeod hloop (by
    obtain ⟨bad, hbad⟩ := hfix
    refine ⟨bad, fun p _ hp ↦ ⟨Cuts.bounded_of_degrees F.realLength (hbad p hp).1, fun b ↦ ?_⟩⟩
    obtain ⟨β, hβ, h⟩ := (hbad p hp).2 b
    exact ⟨β, hβ, Cuts.fillsIn_of_degree F.realLength hβ h⟩)
  refine ⟨C, hC, bad, fun p _ hp ↦ ?_⟩
  obtain ⟨χ, hχ, hχC, D, hD, E, hE, h1, h2⟩ := h p hp
  exact ⟨χ, hχ, hχC, D, hD, E, hE, Cuts.filling_of_chain F.realLength h1,
    Cuts.resonance_of_chain F.realLength h2⟩

end

end RecipLen.FinslerMetric
