-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Cap
public import RecipLen.Glue

/-!
Cycles and boundaries inside a subset, on the level of singular chains, and the two properties of
Lemma 4.1 in this form.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace RecipLen.Cuts

variable (k : Type) [Field k] {G : Type} [TopologicalSpace G]

/-- The boundaries of chains in `A`. -/
def bds (A : Set G) (j : ℕ) : Submodule k (Chain k G j) :=
  (chainsIn k A (j + 1)).map (bdry k G j)

/-- The cycles in `A`. -/
def cyc (A : Set G) (j : ℕ) : Submodule k (Chain k G j) :=
  chainsIn k A j ⊓ LinearMap.ker (bdryFrom k G j)

/-- The points below level `a`. -/
def lev (ℓ : G → ℝ) (a : ℝ) : Set G := {g | ℓ g < a}

variable {k}

theorem mem_bds {A : Set G} {j : ℕ} {z : Chain k G j} :
    z ∈ bds k A j ↔ ∃ w ∈ chainsIn k A (j + 1), bdry k G j w = z := Iff.rfl

theorem mem_cyc {A : Set G} {j : ℕ} {z : Chain k G j} :
    z ∈ cyc k A j ↔ z ∈ chainsIn k A j ∧ bdryFrom k G j z = 0 := Iff.rfl

theorem bds_mono {A B : Set G} (h : A ⊆ B) (j : ℕ) : bds k A j ≤ bds k B j :=
  Submodule.map_mono (chainsIn_mono h _)

theorem cyc_mono {A B : Set G} (h : A ⊆ B) (j : ℕ) : cyc k A j ≤ cyc k B j :=
  inf_le_inf_right _ (chainsIn_mono h _)

theorem bdryFrom_bdry (j : ℕ) (w : Chain k G (j + 1)) : bdryFrom k G j (bdry k G j w) = 0 := by
  cases j with
  | zero => rfl
  | succ j => exact bdry_bdry k j w

theorem bds_le_cyc (A : Set G) (j : ℕ) : bds k A j ≤ cyc k A j := by
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨bdry_mem_chainsIn hw, bdryFrom_bdry j w⟩

omit [TopologicalSpace G] in
theorem lev_mono {ℓ : G → ℝ} {a b : ℝ} (h : a ≤ b) : lev ℓ a ⊆ lev ℓ b :=
  fun _ hg ↦ lt_of_lt_of_le hg h

/-- Every chain lies below some level. -/
theorem exists_lev {ℓ : G → ℝ} (hℓ : Continuous ℓ) {j : ℕ} (z : Chain k G j) :
    ∃ a, z ∈ chainsIn k (lev ℓ a) j := by
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨0, zero_mem _⟩
  | add z w hz hw =>
    obtain ⟨a, ha⟩ := hz
    obtain ⟨b, hb⟩ := hw
    exact ⟨max a b, add_mem (chainsIn_mono (lev_mono (le_max_left _ _)) _ ha)
      (chainsIn_mono (lev_mono (le_max_right _ _)) _ hb)⟩
  | single σ c =>
    have hc : IsCompact (Set.range fun t ↦ ℓ (σ t)) := isCompact_range (hℓ.comp σ.continuous)
    obtain ⟨B, hB⟩ := hc.bddAbove
    have hσ : ∀ t, σ t ∈ lev ℓ (B + 1) := fun t ↦ by
      have h1 : ℓ (σ t) ≤ B := hB ⟨t, rfl⟩
      change ℓ (σ t) < B + 1
      linarith
    exact ⟨B + 1, single_mem_chainsIn hσ c⟩

omit [TopologicalSpace G] in
theorem lev_empty {ℓ : G → ℝ} (h0 : ∀ g, 0 ≤ ℓ g) {a : ℝ} (ha : a ≤ 0) : lev ℓ a = ∅ :=
  Set.eq_empty_of_forall_notMem fun g hg ↦ by
    have h1 : ℓ g < a := hg
    linarith [h0 g]

theorem chainsIn_lev_zero {ℓ : G → ℝ} (h0 : ∀ g, 0 ≤ ℓ g) {a : ℝ} (ha : a ≤ 0) {j : ℕ}
    {z : Chain k G j} (hz : z ∈ chainsIn k (lev ℓ a) j) : z = 0 := by
  rw [lev_empty h0 ha, chainsIn_empty] at hz
  exact hz

variable (k)

/-- Additive filling in degree `j`, on chains. -/
def FillsIn (ℓ : G → ℝ) (j : ℕ) (D : ℝ) : Prop :=
  ∀ a, ∀ z ∈ cyc k (lev ℓ a) j, z ∈ bds k Set.univ j → z ∈ bds k (lev ℓ (a + D)) j

/-- The filling property (P1), on chains. -/
def ChainFilling (ℓ : G → ℝ) (D : ℝ) : Prop := ∀ j, FillsIn k ℓ j D

/-- The resonance property (P2), on chains. -/
def ChainResonance (ℓ : G → ℝ) (χ E : ℝ) : Prop :=
  ∀ (j : ℕ) (a : ℝ), (a < χ * j - E → cyc k (lev ℓ a) j ≤ bds k Set.univ j) ∧
    (χ * j + E < a → ∀ z ∈ cyc k (Set.univ : Set G) j, ∃ z' ∈ cyc k (lev ℓ a) j,
      z - z' ∈ bds k Set.univ j)

/-- Below a fixed level only boundedly many degrees reach the homology, on chains. -/
def ChainBounded (ℓ : G → ℝ) : Prop :=
  ∀ a, ∃ J : ℕ, ∀ j ≥ J, cyc k (lev ℓ a) j ≤ bds k Set.univ j

variable {k}

theorem FillsIn.mono {ℓ : G → ℝ} {j : ℕ} {D D' : ℝ} (h : FillsIn k ℓ j D) (hD : D ≤ D') :
    FillsIn k ℓ j D' :=
  fun a z hz hz' ↦ bds_mono (lev_mono (by linarith)) j (h a z hz hz')

end RecipLen.Cuts
