-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Cover.Distance
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Covering.Basic

/-!
A covering which is a local diffeomorphism and preserves the Finsler norms preserves small
distances, and maps unit speed geodesics to unit speed geodesics.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace RecipLen

namespace FinslerMetric

variable {n : ℕ} {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- `p` pulls the metric `F` back to the metric `F'`. -/
def IsPullback (F' : FinslerMetric n M) (F : FinslerMetric n N) (p : M → N) : Prop :=
  ∀ (x : M) (v : TangentSpace (𝓡 n) x), F'.norm x v = F.norm (p x) (mfderiv (𝓡 n) (𝓡 n) p x v)

omit [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 n) ∞ N] in
/-- A smooth local inverse of a local diffeomorphism, on the image of a small open set. -/
theorem exists_local_section {p : M → N} (hp : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ p) (x : M)
    {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ (V : Set M) (q : N → M), x ∈ V ∧ V ⊆ U ∧ IsOpen V ∧ IsOpen (p '' V) ∧
      (∀ y ∈ V, q (p y) = y) ∧ ContMDiffOn (𝓡 n) (𝓡 n) ∞ q (p '' V) := by
  let ψ := (hp x).localInverse
  have hs : ∀ y ∈ ψ.target, p y ∈ ψ.source := fun y hy ↦ by
    have h1 := ψ.map_target' hy
    have h2 : ψ (ψ.invFun y) = y := ψ.right_inv' hy
    have h3 : p (ψ (ψ.invFun y)) = ψ.invFun y := (hp x).localInverse_right_inv h1
    rw [h2] at h3
    rw [h3]; exact h1
  have hV : IsOpen (ψ.target ∩ interior U) := ψ.open_target.inter isOpen_interior
  refine ⟨ψ.target ∩ interior U, ψ, ⟨(hp x).localInverse_mem_target, mem_interior_iff_mem_nhds.2 hU⟩,
    fun y hy ↦ interior_subset hy.2, hV, hp.isOpenMap _ hV,
    fun y hy ↦ (hp x).localInverse_left_inv hy.1, ?_⟩
  refine (hp x).contMDiffOn_localInverse.mono ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hs y hy.1

variable {F' : FinslerMetric n M} {F : FinslerMetric n N} {p : M → N}

/-- A path and its projection have the same length. -/
theorem IsPullback.len_comp (hF : F'.IsPullback F p) (hp : ContMDiff (𝓡 n) (𝓡 n) ∞ p)
    {γ : ℝ → M} {a b : ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Set.Icc a b)) :
    F.len (p ∘ γ) a b = F'.len γ a b := by
  rw [len_eq, len_eq]
  refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) γ t :=
    ((hγ t (Set.Ioo_subset_Icc_self ht)).contMDiffAt
      (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
  have hq : MDifferentiableAt (𝓡 n) (𝓡 n) p (γ t) := (hp (γ t)).mdifferentiableAt (by simp)
  have e : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (p ∘ γ) t (1 : ℝ) =
      mfderiv (𝓡 n) (𝓡 n) p (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t (1 : ℝ)) :=
    DFunLike.congr_fun (mfderiv_comp t hq hd) (1 : ℝ)
  exact congrArg ENNReal.ofReal ((congrArg (F.norm (p (γ t))) e).trans (hF _ _).symm)

omit [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 n) ∞ N] in
theorem contMDiffOn_proj_comp (hp : ContMDiff (𝓡 n) (𝓡 n) ∞ p) {γ : ℝ → M} {S : Set ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ S) : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 (p ∘ γ) S :=
  (hp.of_le (by simp)).comp_contMDiffOn hγ

/-- The projection does not increase distances. -/
theorem IsPullback.dist_proj_le (hF : F'.IsPullback F p) (hp : ContMDiff (𝓡 n) (𝓡 n) ∞ p)
    (x y : M) : F.dist (p x) (p y) ≤ F'.dist x y := by
  refine le_of_forall_gt fun r hr ↦ ?_
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := F'.exists_len_lt hr
  refine lt_of_le_of_lt (F.dist_le_len (contMDiffOn_proj_comp hp hγ) ?_ ?_ zero_le_one)
    ((hF.len_comp hp hγ).trans_lt hlen)
  · simp [h0]
  · simp [h1]

/-- The points of a path stay within its length of the starting point. -/
theorem dist_le_len_of_mem {γ : ℝ → N} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Set.Icc 0 1))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : F.dist (γ 0) (γ t) ≤ F.len γ 0 1 :=
  (F.dist_le_len (hγ.mono (Set.Icc_subset_Icc le_rfl ht.2)) rfl rfl ht.1).trans
    (F.len_mono γ le_rfl ht.2)

/-- The projection is a local isometry. -/
theorem IsPullback.locally_isometric (hF : F'.IsPullback F p)
    (hp : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ p) (hT : F.DistInducesTopology) (x : M) :
    ∃ W ∈ 𝓝 x, ∀ y ∈ W, ∀ z ∈ W, F'.dist y z = F.dist (p y) (p z) := by
  obtain ⟨V, q, hxV, -, hV, hpV, hq, hqs⟩ := exists_local_section hp x Filter.univ_mem
  obtain ⟨r, hr, hball⟩ := (hT (p x) (p '' V)).1 (hpV.mem_nhds ⟨x, hxV, rfl⟩)
  have hρ : 0 < r / 3 := ENNReal.div_pos hr.ne' (by simp)
  refine ⟨V ∩ p ⁻¹' {y | F.dist (p x) y < r / 3}, Filter.inter_mem (hV.mem_nhds hxV)
    (hp.contMDiff.continuous.continuousAt (hT.ball_mem_nhds (p x) hρ)), ?_⟩
  rintro y ⟨hyV, hy⟩ z ⟨hzV, hz⟩
  refine le_antisymm (le_of_forall_gt fun s hs ↦ ?_) (hF.dist_proj_le hp.contMDiff y z)
  have hyz : F.dist (p y) (p z) < r / 3 + r / 3 :=
    (F.dist_triangle (p y) (p x) (p z)).trans_lt
      (ENNReal.add_lt_add (by rw [F.dist_comm]; exact hy) hz)
  obtain ⟨τ, h0, h1, hτ, hlen⟩ := F.exists_len_lt (lt_min hs hyz)
  have hmem : Set.MapsTo τ (Set.Icc 0 1) (p '' V) := fun t ht ↦ by
    apply hball
    change F.dist (p x) (τ t) < r
    calc F.dist (p x) (τ t) ≤ F.dist (p x) (p y) + F.dist (p y) (τ t) := F.dist_triangle _ _ _
      _ < r / 3 + (r / 3 + r / 3) := ENNReal.add_lt_add hy
          ((h0 ▸ dist_le_len_of_mem hτ ht).trans_lt (hlen.trans_le (min_le_right _ _)))
      _ = r := by rw [← add_assoc, ENNReal.add_thirds]
  have hσ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 (q ∘ τ) (Set.Icc 0 1) :=
    (hqs.of_le (by simp)).comp hτ hmem
  have hpq : Set.EqOn (p ∘ q ∘ τ) τ (Set.Icc 0 1) := fun t ht ↦ by
    obtain ⟨w, hw, hw'⟩ := hmem ht
    simp only [Function.comp_apply]
    rw [← hw', hq w hw]
  calc F'.dist y z ≤ F'.len (q ∘ τ) 0 1 :=
        F'.dist_le_len hσ (by simp [h0, hq y hyV]) (by simp [h1, hq z hzV]) zero_le_one
    _ = F.len τ 0 1 := by rw [← hF.len_comp hp.contMDiff hσ, F.len_congr hpq]
    _ < s := hlen.trans_le (min_le_left _ _)

/-- Upstairs too, every neighbourhood contains a ball: a short path upstairs is the lift of its
projection by the local inverse. -/
theorem IsPullback.exists_ball_subset (hF : F'.IsPullback F p)
    (hp : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ p) (hc : IsCoveringMap p)
    (hT : F.DistInducesTopology) (x : M) (U : Set M) (hU : U ∈ 𝓝 x) :
    ∃ r > 0, {y | F'.dist x y < r} ⊆ U := by
  obtain ⟨V, q, hxV, hVU, hV, hpV, hq, hqs⟩ := exists_local_section hp x hU
  obtain ⟨r, hr, hball⟩ := (hT (p x) (p '' V)).1 (hpV.mem_nhds ⟨x, hxV, rfl⟩)
  refine ⟨r, hr, fun y hy ↦ ?_⟩
  obtain ⟨σ, h0, h1, hσ, hlen⟩ := F'.exists_len_lt (show F'.dist x y < r from hy)
  have hτ := contMDiffOn_proj_comp hp.contMDiff hσ
  have hmem : Set.MapsTo (p ∘ σ) (Set.Icc 0 1) (p '' V) := fun t ht ↦ by
    apply hball
    have := dist_le_len_of_mem (F := F) hτ ht
    rw [hF.len_comp hp.contMDiff hσ, Function.comp_apply, h0] at this
    exact this.trans_lt hlen
  have hlift : Set.EqOn σ (q ∘ p ∘ σ) (Set.Icc 0 1) := by
    refine hc.eqOn_of_comp_eqOn isPreconnected_Icc hσ.continuousOn
      (hqs.continuousOn.comp hτ.continuousOn hmem) (fun t ht ↦ ?_)
      (Set.left_mem_Icc.2 zero_le_one) ?_
    · obtain ⟨w, hw, hw'⟩ := hmem ht
      simp only [Function.comp_apply] at hw' ⊢
      rw [← hw', hq w hw]
    · simp [h0, hq x hxV]
  have h1' : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  obtain ⟨w, hw, hw'⟩ := hmem h1'
  have e := hlift h1'
  simp only [Function.comp_apply] at e hw'
  rw [h1] at e hw'
  rw [e, ← hw', hq w hw]
  exact hVU hw

/-- A unit speed geodesic upstairs is continuous. -/
theorem IsPullback.continuous_of_isUnitGeodesic (hF : F'.IsPullback F p)
    (hp : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ p) (hc : IsCoveringMap p)
    (hT : F.DistInducesTopology) {γ : ℝ → M} (hγ : F'.IsUnitGeodesic γ) : Continuous γ :=
  hγ.continuous_of_balls (hF.exists_ball_subset hp hc hT)

/-- The projection of a unit speed geodesic is a unit speed geodesic. -/
theorem IsPullback.isUnitGeodesic_comp (hF : F'.IsPullback F p)
    (hp : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ p) (hc : IsCoveringMap p)
    (hT : F.DistInducesTopology) {γ : ℝ → M} (hγ : F'.IsUnitGeodesic γ) :
    F.IsUnitGeodesic (p ∘ γ) := by
  intro t
  obtain ⟨W, hW, hiso⟩ := hF.locally_isometric hp hT (γ t)
  obtain ⟨ε₁, hε₁, H₁⟩ := Metric.mem_nhds_iff.1
    ((hF.continuous_of_isUnitGeodesic hp hc hT hγ).continuousAt hW)
  obtain ⟨ε₂, hε₂, H₂⟩ := hγ t
  rw [Real.ball_eq_Ioo] at H₁
  have hsub₁ : Set.Ioo (t - min ε₁ ε₂) (t + min ε₁ ε₂) ⊆ Set.Ioo (t - ε₁) (t + ε₁) :=
    Set.Ioo_subset_Ioo (by linarith [min_le_left ε₁ ε₂]) (by linarith [min_le_left ε₁ ε₂])
  have hsub₂ : Set.Ioo (t - min ε₁ ε₂) (t + min ε₁ ε₂) ⊆ Set.Ioo (t - ε₂) (t + ε₂) :=
    Set.Ioo_subset_Ioo (by linarith [min_le_right ε₁ ε₂]) (by linarith [min_le_right ε₁ ε₂])
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun s hs s' hs' ↦ ?_⟩
  rw [← H₂ s (hsub₂ hs) s' (hsub₂ hs')]
  exact (hiso _ (H₁ (hsub₁ hs)) _ (H₁ (hsub₁ hs'))).symm

end FinslerMetric

end RecipLen
