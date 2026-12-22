-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.OneGenerator
public import RecipLen.Sphere3.Main
public import RecipLen.Sphere3.Cross
public import RecipLen.Sphere3.Operators

/-!
Section 5: the three-sphere. Every hypothesis is a printed result
or a textbook fact. Its definition gives the source and says where Lean differs.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal
open GeodesicReciprocal

noncomputable section

namespace RecipLen

/-- The cited theorems on the free loop space of the three-sphere. -/
structure SphereFacts : Prop where
  /-- [Goel, Proposition 3.3], an earlier paper of the same author, for the three-sphere, with `𝔽₂`
  coefficients -/
  resonance : GoelResonance
  /-- the characteristic classes with their textbook sequences, and [CROSS, Proposition 4.1] -/
  decomposition : CrossSphereDecomposition

/-- **Section 5: the three-sphere.** For every smooth strongly convex reversible Finsler metric on a
manifold diffeomorphic to `S³` the reciprocal sum diverges. -/
theorem three_sphere (hO : OutsideFacts) (hP : PrintedGeometry) (hT : TopologyFacts)
    (hG : GeodesicFacts) (h3 : SphereFacts) (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
    (e : Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (F : FinslerMetric 3 M) (r : F.Representatives) : F.reciprocalSum r = ⊤ := by
  obtain ⟨hU, hd⟩ := hO.unique_continuation 3 M F
  obtain ⟨cl, hcl⟩ := h3.decomposition
  obtain ⟨g, X, hX⟩ := hcl M e F
  have hom := hT.homotopy (ZMod 2)
  have hconv : F.reciprocalSum r ≠ ⊤ → ReciprocalSumConverges (F.spectrum r) :=
    fun hS ↦ not_not.1 (mt (F.reciprocalSum_eq_top_iff r).2 hS)
  have hL := fun hS ↦ loopInputs hO hP hT hG (by norm_num : 2 ≤ 3) F r (hconv hS) (ZMod 2)
  exact three_sphere_of_inputs M e F r hU hd
    (fun hS ↦ proposition_2_1_of_printed hP F (by norm_num) hU hd r hS (ZMod 2))
    (fun hS ↦ FinslerMetric.crossingStep (hL hS) hom r (hconv hS))
    (fun hS ↦ FinslerMetric.localizationStep (hL hS) hom (hT.fixedSet 2 (ZMod 2)) (hG.polygons 3 M F)
      (hP 3 M F (ZMod 2) (by norm_num)).small r (hconv hS))
    h3.resonance
    { calculus := F.calculus cl g
      decomposition := ⟨X, hX⟩
      label_kill := fun hS ↦ FinslerMetric.labelKill (hL hS) hom (by norm_num) e.some.toHomeomorph r
        (F.calculus cl g) fixesZero_revGroup g fun h j x ↦
          LinearMap.congr_fun (F.calculus_η cl g h j) x }

end RecipLen
