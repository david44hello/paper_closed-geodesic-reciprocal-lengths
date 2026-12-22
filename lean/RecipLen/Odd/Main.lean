-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Odd.Geometry
public import RecipLen.Odd.Contractible
public import RecipLen.Section3.Close

/-!
**Proposition 4.4**: one generator, dimension at least four. The reciprocal sum diverges.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal
open GeodesicReciprocal

noncomputable section

namespace RecipLen

namespace FinslerMetric

open RecipLen.Odd

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

/-- The conclusion of Section 4 from Lemma 4.1 and the listed facts, with the length of a prime
closed geodesic determined by its image. -/
theorem diverges_of_fillingBounds_of_length
    (hom : ∀ (p : ℕ) [Fact p.Prime], HomotopyInvariance (ZMod p))
    (hlen : F.LengthDeterminedByImage) (h41 : F.FillingBounds) (h31 : F.WholeSpaceFacts)
    (hK : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → Nonempty (CircleData p (ZMod p) F.LoopSpace))
    (r : F.Representatives)
    (hG : F.reciprocalSum r ≠ ⊤ → ∀ (p : ℕ) [Fact p.Prime], F.GeometryAtFiniteCuts r (ZMod p))
    (hloc : F.reciprocalSum r ≠ ⊤ → ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      F.CyclicLocalization p (ZMod p))
    (hcross : F.reciprocalSum r ≠ ⊤ → ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      F.CrossingPieces r p (ZMod p)) : F.reciprocalSum r = ⊤ := by
  by_contra hS
  obtain ⟨C, hC, bad₁, h41⟩ := h41
  obtain ⟨ε, q0, g, hg, hq, bad₂, h31⟩ := h31
  have hg_even : g % 2 = 0 := by
    have h0 := hq 0
    have h1 := hq 1
    rw [mul_zero, add_zero] at h0
    rw [mul_one] at h1
    omega
  refine odd_conclusion (F.spectrum r) n g ((bad₁ ∪ bad₂).sup id + 1) C hC hg hg_even
    (fun hconv p hp hp3 hpbad ↦ ?_) (not_not.1 (mt (F.reciprocalSum_eq_top_iff r).2 hS))
  have : Fact p.Prime := ⟨hp⟩
  have hbad : ∀ q ∈ bad₁ ∪ bad₂, p ≠ q := fun q hq' h ↦ by
    have : id q ≤ (bad₁ ∪ bad₂).sup id := Finset.le_sup hq'
    rw [id, ← h] at this
    omega
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    exact absurd (Nat.le_of_dvd two_pos this) (by omega)
  obtain ⟨D, hD, E, -, hfill⟩ := h41 p fun h ↦ hbad p (Finset.mem_union_left _ h) rfl
  obtain ⟨hlift, hJ⟩ := h31 p fun h ↦ hbad p (Finset.mem_union_right _ h) rfl
  obtain ⟨K⟩ := hK p hp2
  obtain ⟨I, a0, geo⟩ := exists_geometry contractibleSpace_roundCircles (hom p) hlen r hconv (hG hS p) hD hfill hp.pos K
    (hloc hS p hp2) (hcross hS p hp2) hlift
  exact ⟨OddSystem.primeData hconv hp.pos h2 hC.le (by linarith) geo
    (fun S ↦ by
      obtain ⟨B, hB⟩ := exists_rank_bound r (hG hS p) S
      exact ⟨B, fun m hm ↦ (hB m hm).2⟩) hq hJ⟩

/-- **Proposition 4.4** on a Hausdorff manifold. The hypotheses are the conclusion of Lemma 4.1
(`h41`), Proposition 2.1 (`hG`), the two steps of the paper which are proved in `OddJoin.lean` (`hloc`,
`hcross`), the cited [CDZ, Proposition 3.1] (`h31`) and [CDZ, (2.1), (2.2), (2.3)] (`hK`), and
textbook facts (`hom`, `hU`, `hd`). -/
theorem diverges_of_fillingBounds [T2Space M]
    (hom : ∀ (p : ℕ) [Fact p.Prime], HomotopyInvariance (ZMod p))
    (hU : F.UniqueContinuation) (hd : F.DistInducesTopology)
    (h41 : F.FillingBounds) (h31 : F.WholeSpaceFacts)
    (hK : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → Nonempty (CircleData p (ZMod p) F.LoopSpace))
    (r : F.Representatives)
    (hG : F.reciprocalSum r ≠ ⊤ → ∀ (p : ℕ) [Fact p.Prime], F.GeometryAtFiniteCuts r (ZMod p))
    (hloc : F.reciprocalSum r ≠ ⊤ → ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      F.CyclicLocalization p (ZMod p))
    (hcross : F.reciprocalSum r ≠ ⊤ → ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      F.CrossingPieces r p (ZMod p)) : F.reciprocalSum r = ⊤ :=
  F.diverges_of_fillingBounds_of_length hom
    (fun c c' h ↦ F.length_eq_of_range_eq hU (fun _ ↦ hd.continuous) c c' h)
    h41 h31 hK r hG hloc hcross

end FinslerMetric

/-- **Proposition 4.4** in the form of the paper: a closed simply connected manifold of dimension at
least four whose rational cohomology ring has one generator. -/
theorem proposition_4_4_of {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [SimplyConnectedSpace M]
    (hn : 4 ≤ n) (hM : OneGenerator ℚ M) (F : FinslerMetric n M)
    (hom : ∀ (p : ℕ) [Fact p.Prime], HomotopyInvariance (ZMod p))
    (hU : F.UniqueContinuation) (hd : F.DistInducesTopology)
    (h41 : 4 ≤ n → OneGenerator ℚ M → F.FillingBounds)
    (h31 : 4 ≤ n → OneGenerator ℚ M → F.WholeSpaceFacts)
    (hK : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → Nonempty (Odd.CircleData p (ZMod p) F.LoopSpace))
    (r : F.Representatives)
    (hG : F.reciprocalSum r ≠ ⊤ → ∀ (p : ℕ) [Fact p.Prime], F.GeometryAtFiniteCuts r (ZMod p))
    (hloc : F.reciprocalSum r ≠ ⊤ → ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      F.CyclicLocalization p (ZMod p))
    (hcross : F.reciprocalSum r ≠ ⊤ → ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      F.CrossingPieces r p (ZMod p)) : F.reciprocalSum r = ⊤ :=
  F.diverges_of_fillingBounds hom hU hd (h41 hn hM) (h31 hn hM) hK r hG hloc hcross

end RecipLen
