-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Sphere3.Bottom

/-!
The conclusion of Section 5: the reciprocal sum diverges on the three-sphere, from the named inputs.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal
open GeodesicReciprocal

noncomputable section

namespace RecipLen

/-- What Section 5 needs of the characteristic operators, all for the same ones. In `ThreeSphere.lean`
this is filled with the operators of the real characteristic classes; it is not an input of the
final theorem. -/
structure SphereInputs {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (F : FinslerMetric 3 M) (r : F.Representatives) where
  /-- textbook and [CROSS, (4.2) to (4.5)]: the characteristic operators and the Gysin sequences -/
  calculus : ReflectionCalculus F.reflectionGroups
  /-- cited: [CROSS, Proposition 4.1] -/
  decomposition : ∃ X, calculus.SphereDecomposition (F.lev_le_whole 0) X
  /-- proved in `Cross.lean` for the operators of the real classes -/
  label_kill : F.reciprocalSum r ≠ ⊤ → FinslerMetric.LabelKill r calculus

/-- **Section 5: the three-sphere.** For every smooth strongly convex reversible Finsler metric on a
manifold diffeomorphic to `S³` the sum of the reciprocal lengths of the prime closed geodesics is
infinite. -/
theorem three_sphere_of_inputs (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (e : Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (F : FinslerMetric 3 M) (r : F.Representatives)
    (hU : F.UniqueContinuation) (hd : F.DistInducesTopology)
    (hgeom : F.reciprocalSum r ≠ ⊤ → F.GeometryAtFiniteCuts r (ZMod 2))
    (hcross : F.reciprocalSum r ≠ ⊤ → FinslerMetric.CrossingStep r)
    (hloc : F.reciprocalSum r ≠ ⊤ → F.LocalizationStep)
    (hgoel : GoelResonance) (hin : SphereInputs F r) : F.reciprocalSum r = ⊤ := by
  by_contra hS
  obtain ⟨C, ⟨X, hX⟩, hkill⟩ := hin
  have hconv : ReciprocalSumConverges (F.spectrum r) :=
    not_not.1 (mt (F.reciprocalSum_eq_top_iff r).2 hS)
  have hs : FinslerMetric.CutData r C :=
    { hlen := fun c c' h ↦ F.length_eq_of_range_eq hU (fun _ h ↦ hd.continuous h) c c' h
      hconv := hconv
      geom := hgeom hS
      cross := hcross hS
      kill := hkill hS
      loc := hloc hS }
  obtain ⟨I, Δ, B, R, hI⟩ := FinslerMetric.exists_indexData (hgeom hS)
  obtain ⟨D, Csp, χ, hD, hCsp, hχ, hdeath, hzero, honto, N, hN⟩ := hgoel M e F
  have hcomp : ∀ H : Finset F.primeImages, ∃ b K, 9 ≤ b ∧
      FinslerMetric.Comparison F r Δ χ⁻¹ (D + 1 + 1) H b K := by
    intro H
    obtain ⟨b, K, hb, h⟩ := hs.comparison hI hD hCsp hχ hdeath hzero honto hN H
    have hcl : ∀ a, FinslerMetric.CleanCut r H (D + 1 + 1) a →
        ∀ S (m : ℕ), S ∉ H → 1 ≤ m → D + 1 < |a - m * (r.geodesic S).length| :=
      fun a ha S m h1 h2 ↦ by linarith [ha S m h1 h2]
    exact ⟨b, K, hb, fun a h1 h2 ↦ (h a h1 (hcl a h2)).1,
      fun a h1 h2 j h3 h4 h5 ↦ ((h a h1 (hcl a h2)).2 j h3 h4).1 h5,
      fun a h1 h2 j h3 h4 h5 ↦ ((h a h1 (hcl a h2)).2 j h3 h4).2 h5⟩
  have htight : IsTight F.transient := lemma_5_2_s3_tight_proof
    (FinslerMetric.CutData.bandData hs hI (D + 1) (by linarith) hcomp hX.w_cube hX.finrank_le) hconv
  refine final_count (F.spectrum r) I F.transient (D + 1) (by linarith) hconv
    hs.transient_const (fun a ha ↦ ?_) htight fun H ↦ ?_
  · have := (hs.transient_half hI hX.lifts ha).1
    rwa [mul_div_cancel_left₀ _ two_ne_zero] at this
  · obtain ⟨b, K, hb, hc⟩ := hcomp H
    exact hs.appearances hI (inv_pos.2 hχ) hX hc hb

end RecipLen
