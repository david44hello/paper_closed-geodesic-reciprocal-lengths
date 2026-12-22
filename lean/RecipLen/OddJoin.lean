-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Odd.Main
public import RecipLen.LoopCross.Main

/-!
For Section 4: the crossing pieces and the localization for the cyclic group of
odd prime order come from the equivariant crossing theorems.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal
open GeodesicReciprocal

noncomputable section

namespace RecipLen

namespace FinslerMetric

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

/-- The splitting at a crossing over the oriented circles, for the group of order `p`. -/
theorem crossingPieces [T2Space M] {p : ℕ} (hp : 0 < p) {k : Type} [Field k]
    (hL : F.LoopInputs k) (r : F.Representatives)
    (hconv : ReciprocalSumConverges (F.spectrum r)) : F.CrossingPieces r p k := by
  intro a b c hac hcb h1 h2 ha hb hreg j
  have := finite_cyc hp
  have := t2Space_loopSpace (F := F)
  have hX : F.Crossing a.1 c.1 b.1 := ⟨h1, h2, ha, hb, hreg⟩
  have hun := iUnion_orb hL.unique hL.dist r c.1
  have := finite_label r hconv c.1
  have := Fintype.ofFinite (Label r c.1)
  have key := fun (_ : Fintype (Label r c.1)) ↦ hX.borel_splitting hL r hconv (cyc p)
    (fun q : Label r c.1 ↦ q.orb) (fun q ↦ (isCompact_orbit hL.dist _ q.2.1 _).isClosed)
    (fun q ↦ isInvariant_orbit (fun _ ↦ exists_rot_of_mem_cyc) _ _ _)
    (fun q q' h ↦ Set.disjoint_left.2 fun γ h1 h2 ↦ h (Label.eq_of_mem h1 h2)) hun j
  refine ⟨(key inferInstance).1, fun {inst} ↦ ⟨_, (key inst).2⟩⟩

/-- Localization at the regular cuts, for the group of prime order `p`. -/
theorem cyclicLocalization {p : ℕ} (hp : p.Prime) {k : Type} [Field k] (hom : HomotopyInvariance k)
    (hL : FixedSetHighDegrees p k) (hpoly : F.PolygonModel) : F.CyclicLocalization p k :=
  fun a ha ↦ F.localization_bijective hom hp hL hpoly a.2 ha.2.1

end FinslerMetric

end RecipLen
