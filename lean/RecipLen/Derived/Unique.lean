-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Derived.Chords

/-!
The short chords from the usual statement on short geodesics: existence, uniqueness and continuous
dependence on the end points. Uniqueness gives the condition on the reversed path.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace RecipLen.FinslerMetric

open Partition Cuts

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {F : FinslerMetric n M}

/-- A curve on `[0, 1]` with constant speed `d(x, y)` which realizes the distance between any two of
its points. -/
def IsMinimal (F : FinslerMetric n M) (x y : M) (g : ℝ → M) : Prop :=
  ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, s ≤ t →
    F.dist (g s) (g t) = ENNReal.ofReal (t - s) * F.dist x y

/-- Short geodesics of a closed manifold with a reversible Finsler metric, see [Bao, Chern, Shen, An
Introduction to Riemann-Finsler Geometry, Section 6.3, short geodesics are minimizing]: for
`d(x, y) < ρ` there is exactly one path of constant speed from `x` to `y` which realizes the
distances, and it depends continuously on `(x, y)`. Uniqueness holds among all curves `g` which
realize the distances: for each `t` the short geodesics from `x` to `g(t)` and from `g(t)` to `y` form
a piecewise smooth curve of length `d(x, y)`, so they are the short geodesic from `x` to `y`, and
`g(t)` lies on it. -/
structure UniqueShortGeodesics (F : FinslerMetric n M) extends F.ShortGeodesics where
  unique : ∀ x y, F.dist x y < ENNReal.ofReal ρ → ∀ g : ℝ → M, g 0 = x → g 1 = y →
    F.IsMinimal x y g → ∀ t ∈ Set.Icc (0 : ℝ) 1, g t = S x y t

/-- The length of a minimal curve. -/
theorem IsMinimal.length {x y : M} {g : ℝ → M} (h : F.IsMinimal x y g) :
    V (cd F.dist g) 0 1 = F.dist x y := by
  have h01 := h 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_le_one
  rw [sub_zero, ENNReal.ofReal_one, one_mul] at h01
  refine le_antisymm ?_ (h01.symm.le.trans (le_V (c := cd F.dist g) zero_le_one))
  refine (V_le (W := fun t ↦ ENNReal.ofReal t * F.dist x y) fun s t hs hst ht ↦ ?_).trans
    (by rw [ENNReal.ofReal_one, one_mul])
  change _ + F.dist (g s) (g t) ≤ _
  rw [h s ⟨hs, hst.trans ht⟩ t ⟨hs.trans hst, ht⟩ hst, ← add_mul,
    ← ENNReal.ofReal_add hs (sub_nonneg.2 hst), add_sub_cancel]

/-- The energy of a minimal curve. -/
theorem IsMinimal.energy {x y : M} {g : ℝ → M} (h : F.IsMinimal x y g) :
    V (ce F.dist g) 0 1 = F.dist x y ^ 2 := by
  have hce : ∀ s t, 0 ≤ s → s < t → t ≤ 1 →
      ce F.dist g s t = ENNReal.ofReal (t - s) * F.dist x y ^ 2 := by
    intro s t hs hst ht
    have h0 : ENNReal.ofReal (t - s) ≠ 0 := (ENNReal.ofReal_pos.2 (sub_pos.2 hst)).ne'
    unfold ce
    rw [h s ⟨hs, hst.le.trans ht⟩ t ⟨hs.trans hst.le, ht⟩ hst.le, mul_pow,
      sq (ENNReal.ofReal (t - s)), mul_assoc, mul_comm (ENNReal.ofReal (t - s)),
      ENNReal.mul_div_cancel_right h0 ENNReal.ofReal_ne_top]
  refine le_antisymm ?_ ?_
  · refine (V_le (W := fun t ↦ ENNReal.ofReal t * F.dist x y ^ 2) fun s t hs hst ht ↦ ?_).trans
      (by rw [ENNReal.ofReal_one, one_mul])
    rcases hst.eq_or_lt with rfl | hlt
    · rw [ce_self F.dist_self' g, add_zero]
    · rw [hce s t hs hlt ht, ← add_mul, ← ENNReal.ofReal_add hs (sub_nonneg.2 hst), add_sub_cancel]
  · have := hce 0 1 le_rfl zero_lt_one le_rfl
    rw [sub_zero, ENNReal.ofReal_one, one_mul] at this
    exact this.symm.le.trans (le_V (c := ce F.dist g) zero_le_one)

/-- The condition depends only on the points with parameters in `[0, 1]`. -/
theorem IsMinimal.congr {x y : M} {g g' : ℝ → M} (h : F.IsMinimal x y g)
    (e : ∀ t ∈ Set.Icc (0 : ℝ) 1, g' t = g t) : F.IsMinimal x y g' := fun s hs t ht hst ↦ by
  rw [e s hs, e t ht]; exact h s hs t ht hst

/-- **The short chords** from the unique short geodesics. -/
theorem UniqueShortGeodesics.nonempty_shortChords [T2Space M] (G : F.UniqueShortGeodesics)
    (hd : F.DistInducesTopology) : Nonempty (ShortChords F) := by
  let D : Type := {p : M × M // F.dist p.1 p.2 < ENNReal.ofReal G.ρ}
  have hc : Continuous fun q : D × Iv ↦ G.S q.1.1.1 q.1.1.2 q.2 :=
    G.continuousOn.comp_continuous (f := fun q : D × Iv ↦ (q.1.1, (q.2 : ℝ)))
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)) fun q ↦ ⟨q.1.2, q.2.2⟩
  let c : D → C(Iv, M) := fun p ↦
    ⟨fun t ↦ G.S p.1.1 p.1.2 t, hc.comp (continuous_const.prodMk continuous_id)⟩
  have hm : ∀ p : D, F.IsMinimal p.1.1 p.1.2 (ext (c p)) := fun p ↦
    IsMinimal.congr (g := G.S p.1.1 p.1.2) (G.speed p.1.1 p.1.2 p.2) fun _ ht ↦ ext_of_mem (c p) ht
  have hE : ∀ p : D, F.pathE (c p) = F.dist p.1.1 p.1.2 ^ 2 := fun p ↦ (hm p).energy
  refine ⟨{
    ρ := G.ρ
    ρ_pos := G.ρ_pos
    chord := fun p ↦ ⟨c p, by rw [hE p]; exact ENNReal.pow_lt_top (p.2.trans_le le_top)⟩
    cont := continuous_toPathSp (ContinuousMap.continuous_of_continuous_uncurry _ hc) ?_
    source := fun p ↦ G.left _ _ p.2
    target := fun p ↦ G.right _ _ p.2
    len := fun p ↦ (hm p).length
    const := ?_
    symm := ?_ }⟩
  · have h2 : Continuous fun p : D ↦ F.dist p.1.1 p.1.2 ^ 2 :=
      (ENNReal.continuous_pow 2).comp ((F.continuous_dist' hd).comp continuous_subtype_val)
    exact h2.congr fun p ↦ (hE p).symm
  · intro p hp u
    have h1 := G.speed p.1.1 p.1.2 p.2 0 ⟨le_rfl, zero_le_one⟩ u u.2 u.2.1
    have h2 : F.dist p.1.1 p.1.2 = 0 := by rw [hp]; exact F.dist_self' _
    rw [h2, mul_zero, G.left _ _ p.2] at h1
    exact (hd.eq_of_dist_eq_zero h1).symm
  · rintro ⟨⟨x, y⟩, h⟩ ⟨⟨y', x'⟩, h'⟩ hx hy u
    obtain rfl : x = x' := hx
    obtain rfl : y = y' := hy
    have h1 := G.unique x y h (fun t ↦ G.S y x (1 - t))
      (by rw [sub_zero]; exact G.right y x h') (by rw [sub_self]; exact G.left y x h')
      (fun s hs t ht hst ↦ by
        rw [F.dist_comm', G.speed y x h' (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (1 - s)
          ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by linarith), F.dist_comm' y x]
        congr 2; ring) u u.2
    exact h1.symm

/-- **One statement on short geodesics.** Existence, uniqueness and continuous dependence give the
short chords, and with them also the short geodesics of constant speed. -/
theorem shortGeodesicsExist_of_unique
    (h : ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] (F : FinslerMetric n M),
      F.DistInducesTopology → Nonempty F.UniqueShortGeodesics) : ShortGeodesicsExist :=
  fun n M _ _ _ _ _ F hd ↦ (h n M F hd).elim fun G ↦ G.nonempty_shortChords hd

end RecipLen.FinslerMetric
