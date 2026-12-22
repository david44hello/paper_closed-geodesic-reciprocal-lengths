-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.CommonImage
public import Mathlib.Tactic

/-!
Lengths of paths and the Finsler distance: triangle inequality, symmetry, topology.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace RecipLen

namespace FinslerMetric

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

/-- Textbook input: the Finsler distance induces the manifold topology. A set is a neighbourhood
of `x` exactly when it contains a ball of positive radius around `x`. -/
def DistInducesTopology : Prop :=
  ∀ (x : M) (U : Set M), U ∈ 𝓝 x ↔ ∃ r > 0, {y | F.dist x y < r} ⊆ U

/-- The `F`-length of a path between the times `a` and `b`. -/
def len (γ : ℝ → M) (a b : ℝ) : ℝ≥0∞ :=
  letI : ∀ z : M, ENorm (TangentSpace (𝓡 n) z) := fun z ↦ ⟨fun v ↦ ENNReal.ofReal (F.norm z v)⟩
  Manifold.pathELength (𝓡 n) γ a b

theorem len_eq (γ : ℝ → M) (a b : ℝ) :
    F.len γ a b = ∫⁻ t in Set.Ioo a b,
      ENNReal.ofReal (F.norm (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t (1 : ℝ))) :=
  letI : ∀ z : M, ENorm (TangentSpace (𝓡 n) z) := fun z ↦ ⟨fun v ↦ ENNReal.ofReal (F.norm z v)⟩
  Manifold.pathELength_eq_lintegral_mfderiv_Ioo

theorem len_mono (γ : ℝ → M) {a b a' b' : ℝ} (h : a' ≤ a) (h' : b ≤ b') :
    F.len γ a b ≤ F.len γ a' b' :=
  letI : ∀ z : M, ENorm (TangentSpace (𝓡 n) z) := fun z ↦ ⟨fun v ↦ ENNReal.ofReal (F.norm z v)⟩
  Manifold.pathELength_mono h h'

theorem len_congr {γ δ : ℝ → M} {a b : ℝ} (h : Set.EqOn γ δ (Set.Icc a b)) :
    F.len γ a b = F.len δ a b :=
  letI : ∀ z : M, ENorm (TangentSpace (𝓡 n) z) := fun z ↦ ⟨fun v ↦ ENNReal.ofReal (F.norm z v)⟩
  Manifold.pathELength_congr h

/-- Homogeneity, in the form used by the library. -/
theorem ofReal_norm_smul (x : M) (c : ℝ) (v : TangentSpace (𝓡 n) x) :
    ENNReal.ofReal (F.norm x (c • v)) = ‖c‖ₑ * ENNReal.ofReal (F.norm x v) := by
  rw [F.homogeneous, ENNReal.ofReal_mul (abs_nonneg c), ← Real.norm_eq_abs, ofReal_norm]

theorem dist_le_len {γ : ℝ → M} {a b : ℝ} {x y : M}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Set.Icc a b)) (ha : γ a = x) (hb : γ b = y)
    (hab : a ≤ b) : F.dist x y ≤ F.len γ a b :=
  letI : ∀ z : M, ENorm (TangentSpace (𝓡 n) z) := fun z ↦ ⟨fun v ↦ ENNReal.ofReal (F.norm z v)⟩
  haveI : ∀ z : M, ENormSMulClass ℝ (TangentSpace (𝓡 n) z) := fun z ↦ ⟨F.ofReal_norm_smul z⟩
  Manifold.riemannianEDist_le_pathELength hγ ha hb hab

theorem exists_len_lt {x y : M} {r : ℝ≥0∞} (h : F.dist x y < r) :
    ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧ ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Set.Icc 0 1) ∧
      F.len γ 0 1 < r :=
  letI : ∀ z : M, ENorm (TangentSpace (𝓡 n) z) := fun z ↦ ⟨fun v ↦ ENNReal.ofReal (F.norm z v)⟩
  Manifold.exists_lt_of_riemannianEDist_lt h

theorem dist_self (x : M) : F.dist x x = 0 :=
  letI : ∀ z : M, ENorm (TangentSpace (𝓡 n) z) := fun z ↦ ⟨fun v ↦ ENNReal.ofReal (F.norm z v)⟩
  haveI : ∀ z : M, ENormSMulClass ℝ (TangentSpace (𝓡 n) z) := fun z ↦ ⟨F.ofReal_norm_smul z⟩
  Manifold.riemannianEDist_self

theorem dist_comm (x y : M) : F.dist x y = F.dist y x :=
  letI : ∀ z : M, ENorm (TangentSpace (𝓡 n) z) := fun z ↦ ⟨fun v ↦ ENNReal.ofReal (F.norm z v)⟩
  haveI : ∀ z : M, ENormSMulClass ℝ (TangentSpace (𝓡 n) z) := fun z ↦ ⟨F.ofReal_norm_smul z⟩
  Manifold.riemannianEDist_comm

theorem dist_triangle (x y z : M) : F.dist x z ≤ F.dist x y + F.dist y z :=
  letI : ∀ z : M, ENorm (TangentSpace (𝓡 n) z) := fun z ↦ ⟨fun v ↦ ENNReal.ofReal (F.norm z v)⟩
  haveI : ∀ z : M, ENormSMulClass ℝ (TangentSpace (𝓡 n) z) := fun z ↦ ⟨F.ofReal_norm_smul z⟩
  Manifold.riemannianEDist_triangle

variable {F}

theorem DistInducesTopology.ball_mem_nhds (h : F.DistInducesTopology) (x : M) {r : ℝ≥0∞}
    (hr : 0 < r) : {y | F.dist x y < r} ∈ 𝓝 x :=
  (h x _).2 ⟨r, hr, subset_rfl⟩

/-- If every neighbourhood contains a ball, then unit speed geodesics are continuous. -/
theorem IsUnitGeodesic.continuous_of_balls
    (h : ∀ (x : M), ∀ U ∈ 𝓝 x, ∃ r > 0, {y | F.dist x y < r} ⊆ U) {γ : ℝ → M}
    (hγ : F.IsUnitGeodesic γ) : Continuous γ := by
  refine continuous_iff_continuousAt.2 fun t U hU ↦ ?_
  obtain ⟨r, hr, hrU⟩ := h _ U hU
  obtain ⟨ε, hε, H⟩ := hγ t
  have h1 : ∀ᶠ s in 𝓝 t, s ∈ Set.Ioo (t - ε) (t + ε) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have h2 : ∀ᶠ s in 𝓝 t, ENNReal.ofReal |t - s| < r := by
    have hc : Continuous fun s : ℝ ↦ ENNReal.ofReal |t - s| :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hr)
  change ∀ᶠ s in 𝓝 t, γ s ∈ U
  filter_upwards [h1, h2] with s hs hs'
  apply hrU
  change F.dist (γ t) (γ s) < r
  rwa [H t ⟨by linarith, by linarith⟩ s hs]

/-- The continuity of unit speed geodesics follows from the topology hypothesis. -/
theorem DistInducesTopology.continuous (h : F.DistInducesTopology) {γ : ℝ → M}
    (hγ : F.IsUnitGeodesic γ) : Continuous γ :=
  hγ.continuous_of_balls fun x U hU ↦ (h x U).1 hU

/-- A unit speed geodesic with a positive period has a least positive period: it is the iterate of
a prime closed geodesic with the same curve. -/
theorem IsUnitGeodesic.exists_prime {γ : ℝ → M} (hγ : F.IsUnitGeodesic γ) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic γ T) :
    ∃ c : F.PrimeClosedGeodesic, c.curve = γ ∧ c.length ≤ T := by
  obtain ⟨ε, hε, H⟩ := hγ 0
  let P : AddSubgroup ℝ :=
    { carrier := {T | Function.Periodic γ T}
      zero_mem' := fun t ↦ by simp
      add_mem' := fun ha hb ↦ ha.add_period hb
      neg_mem' := fun ha ↦ ha.neg }
  have hmem : ∀ S, S ∈ P ↔ Function.Periodic γ S := fun S ↦ Iff.rfl
  have hdisj : Disjoint (P : Set ℝ) (Set.Ioo 0 ε) := by
    refine Set.disjoint_left.2 fun S hS hS' ↦ ?_
    have e := H 0 ⟨by linarith, by linarith⟩ S ⟨by linarith [hS'.1], by linarith [hS'.2]⟩
    have e' : γ S = γ 0 := by simpa using (hmem S).1 hS 0
    rw [e', F.dist_self, zero_sub, abs_neg, abs_of_pos hS'.1] at e
    exact absurd (ENNReal.ofReal_eq_zero.1 e.symm) (not_le.2 hS'.1)
  have hbot : P ≠ ⊥ := fun h ↦ hT.ne' (by simpa [h] using (hmem T).2 hper)
  obtain ⟨b, hb, hb'⟩ := AddSubgroup.exists_isLeast_pos hbot hε hdisj
  exact ⟨⟨γ, b, hb.2, hγ, (hmem b).1 hb.1, fun S hS hS' ↦ hb' ⟨(hmem S).2 hS', hS⟩⟩, rfl,
    hb' ⟨(hmem T).2 hper, hT⟩⟩

end FinslerMetric

end RecipLen
