-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Cuts.Fibre
public import RecipLen.Cuts.Primitive
public import RecipLen.Cuts.Transfer
public import RecipLen.CohomologyRing
public import RecipLen.Truncated
public import Mathlib.Algebra.Field.ZMod

/-!
Assembly: the filling and resonance bounds of the based loop space from the filling in fixed
degrees and the two cuts.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace RecipLen.FinslerMetric

open Partition Cuts

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The product on the chains of the based loops: cross product followed by concatenation. -/
def pontryagin (F : FinslerMetric n M) (hd : F.DistInducesTopology) (o : M) {k : Type} [Field k]
    (cp : CrossProduct k) : LoopMul k (bL : F.Bl o → ℝ) (oneL F o) :=
  loopMul cp (muL o) bL_muL (oneL F o) (exists_unit_homotopy hd).choose
    (exists_unit_homotopy hd).choose_spec.1 (exists_unit_homotopy hd).choose_spec.2.1
    (exists_unit_homotopy hd).choose_spec.2.2

/-- The reduction of an integral singular chain modulo `p`. -/
def modP (p : ℕ) [Fact p.Prime] {X : Type} [TopologicalSpace X] {q : ℕ} (z : C(TopSimplex q, X) →₀ ℤ) :
    Chain (ZMod p) X q := z.mapRange (Int.cast : ℤ → ZMod p) Int.cast_zero

/-- [CDZ, Lemma 4.1 with (4.1) and (4.2)]: the homology algebra of the based loops of a closed
simply connected manifold whose rational cohomology ring is `ℚ[x]/(x^(h+1))`, with coefficients in
`𝔽_p` for all but finitely many primes. The class `y` is the reduction of one integral class of
degree `lam` (universal coefficients: the integral homology of the loop space has finite type and
rank one in this degree), so it is represented by the reduction of one integral cycle `z` [CDZ, p. 21:
"Choose an integral cycle representing a generator modulo torsion"]. The loops
of finite energy have the homology of all continuous loops [Klingenberg, Lectures on Closed
Geodesics, Theorem 1.2.10; Milnor, Morse Theory, Theorem 17.1]. -/
def LoopHomologyOneGenerator (cp : ∀ (k : Type) [Field k], CrossProduct k) : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] [SimplyConnectedSpace M],
    4 ≤ n → TruncatedPolynomial ℚ M n → ∀ (F : FinslerMetric n M) (hd : F.DistInducesTopology) (o : M),
    ∃ (bad : Finset ℕ) (lam : ℕ) (z : C(TopSimplex lam, F.Bl o) →₀ ℤ),
      ∀ (p : ℕ) [Fact p.Prime], p ∉ bad →
        ∃ (R : LoopRing (F.pontryagin hd o (cp (ZMod p))) n) (h : R.lam * 1 = lam),
          (h ▸ R.y 1 : Chain (ZMod p) (F.Bl o) lam) = modP p z

/-- **The constant does not depend on the prime**: the class `y` is carried by one compact set of
loops for all primes, the union of the simplices of the integral cycle. -/
theorem LoopHomologyOneGenerator.exists_compact {cp : ∀ (k : Type) [Field k], CrossProduct k}
    (hL : LoopHomologyOneGenerator cp) {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M]
    [SimplyConnectedSpace M] (hn : 4 ≤ n) (hM : TruncatedPolynomial ℚ M n) (F : FinslerMetric n M)
    (hd : F.DistInducesTopology) (o : M) :
    ∃ (bad : Finset ℕ) (Q : Set (F.Bl o)), IsCompact Q ∧ ∀ (p : ℕ) [Fact p.Prime], p ∉ bad →
      ∃ R : LoopRing (F.pontryagin hd o (cp (ZMod p))) n,
        R.y 1 ∈ chainsIn (ZMod p) Q (R.lam * 1) := by
  obtain ⟨bad, lam, z, H⟩ := hL n M hn hM F hd o
  refine ⟨bad, ⋃ σ ∈ (z.support : Set (C(TopSimplex lam, F.Bl o))), Set.range σ,
    z.support.finite_toSet.isCompact_biUnion fun σ _ ↦ isCompact_range σ.continuous,
    fun p _ hp ↦ ?_⟩
  obtain ⟨R, h, e⟩ := H p hp
  refine ⟨R, ?_⟩
  subst h
  have e' : R.y 1 = modP p z := e
  rw [e']
  refine (Finsupp.mem_supported (ZMod p) _).2 fun σ hσ t ↦ ?_
  exact Set.mem_biUnion (Finset.mem_coe.2 (Finsupp.support_mapRange (Finset.mem_coe.1 hσ)))
    ⟨t, rfl⟩

variable (F : FinslerMetric n M) [T2Space M] [CompactSpace M] [SimplyConnectedSpace M]

/-- **The based loop space**: the filling bound and the resonance bound follow from the filling in
fixed degrees, with a slope which is bounded independently of the prime. -/
theorem based_from_cuts (hn : 4 ≤ n) (hM : TruncatedPolynomial ℚ M n) (hd : F.DistInducesTopology) (o : M)
    (cp : ∀ (k : Type) [Field k], CrossProduct k)
    (hK : ∀ (k : Type) [Field k], Kunneth k (cp k))
    (hsm : ∀ (k : Type) [Field k], SmallSimplices k)
    (hS : ∀ (k : Type) [Field k], SerreVanishing k)
    (hT : ∀ (k : Type) [Field k], ThomClass k)
    (hsg : ShortGeodesicsExist) (hL : LoopHomologyOneGenerator cp)
    (hfix : ∃ bad : Finset ℕ, ∀ (p : ℕ) [Fact p.Prime], p ∉ bad →
      ChainBounded (ZMod p) (bL : F.Bl o → ℝ) ∧
        ∀ b : ℕ, ∃ β ≥ (0 : ℝ), FillsIn (ZMod p) (bL : F.Bl o → ℝ) b β) :
    ∃ C > (0 : ℝ), ∃ bad : Finset ℕ, ∀ (p : ℕ) [Fact p.Prime], p ∉ bad →
      ∃ χ > (0 : ℝ), χ ≤ C ∧ ∃ D ≥ (0 : ℝ), ∃ E ≥ (0 : ℝ),
        ChainFilling (ZMod p) (bL : F.Bl o → ℝ) D ∧
        ChainResonance (ZMod p) (bL : F.Bl o → ℝ) χ E := by
  obtain ⟨bad, hbad⟩ := hfix
  obtain ⟨bad', Q, hQ, hL⟩ := hL.exists_compact hn hM F hd o
  obtain ⟨sg⟩ := hsg n M F hd
  have hℓ := continuous_bL (o := o) hd
  -- the level of the compact set
  obtain ⟨B, hB⟩ := (hQ.image hℓ).bddAbove
  refine ⟨max B 0 + 1, by positivity, bad ∪ bad', fun p _ hp ↦ ?_⟩
  rw [Finset.mem_union, not_or] at hp
  obtain ⟨hbd, hfill⟩ := hbad p hp.1
  obtain ⟨R, hy⟩ := hL p hp.2
  obtain ⟨L, rfl⟩ := LoopRing.exists_algebra hℓ (cp (ZMod p)) (muL o) (oneL F o) (hK (ZMod p))
    (fun _ _ _ ↦ rfl) R
  obtain ⟨T⟩ := hT (ZMod p) n M (by omega) o (closePairs sg) (closePairs_mem hd sg)
  -- the two cuts
  have hcut : CutProperty (ZMod p) L (2 * sg.ρ + 1) :=
    (cutGeometry hd sg T.sub T.base').cutProperty (hsm (ZMod p)) T.openV T.openW T.cover T.base hℓ
      T.Υ_mem (oneL F o) _ _ _ _ L (PathGeometry.augNonzero (cp (ZMod p)) (hK (ZMod p))
        (hsm (ZMod p)) (hS (ZMod p)) hℓ T (pathGeometry hd sg T.sub T.base') L)
  have hκ : 0 < 2 * sg.ρ + 1 := by linarith [sg.ρ_pos]
  obtain ⟨D, hD, h1⟩ := LoopAlgebra.uniform_filling hℓ bL_nonneg hcut hκ bL_oneL hfill
  obtain ⟨χ, hχ, hχL, E, hE, h2⟩ := LoopAlgebra.resonance hℓ bL_nonneg hcut hκ bL_oneL hbd
  refine ⟨χ, hχ, ?_, D, hD, E, hE, h1, h2⟩
  -- the bound for the slope
  have h3 : L.c 1 ≤ max B 0 + 1 := by
    refine crit_le bL_nonneg (L.y_ne 1) ⟨L.y 1, ⟨chainsIn_mono (fun g hg ↦ ?_) _ hy,
      (L.y_cyc 1).2⟩, by simp⟩
    change bL g < max B 0 + 1
    have := hB ⟨g, hg, rfl⟩
    linarith [le_max_left B 0]
  have h4 : (1 : ℝ) ≤ L.lam := by exact_mod_cast L.lam_pos
  exact hχL.trans ((div_le_self (L.c_nonneg bL_nonneg 1) h4).trans h3)

end RecipLen.FinslerMetric
