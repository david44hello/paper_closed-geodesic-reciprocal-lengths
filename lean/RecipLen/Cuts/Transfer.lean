-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Cuts.Localize
public import RecipLen.FromBased

/-!
The filling and resonance properties on chains of a subspace give the properties in the homology of
the library.
-/

@[expose] public section

noncomputable section

namespace RecipLen.Cuts

variable (k : Type) [Field k] {X : Type} [TopologicalSpace X]

unseal setHomology setHomologyMap in
/-- The homology of a subset by explicit chains. -/
def setEquiv (A : Set X) (j : ℕ) : setHomology k A j ≃ₗ[k] ExplicitRelHomology k ∅ A j :=
  relHomologyEquiv k (Set.empty_subset A) j

unseal setHomology setHomologyMap in
theorem setEquiv_map {A B : Set X} (h : A ⊆ B) (j : ℕ) (z : setHomology k A j) :
    setEquiv k B j (setHomologyMap k h j z) =
      ExplicitRelHomology.push k (ContinuousMap.id X) (Set.mapsTo_id _) h j (setEquiv k A j z) :=
  relHomologyEquiv_relHomologyMap k (Set.empty_subset A) (Set.empty_subset B) subset_rfl h j z

variable {k}

theorem mem_cyclesMod_empty {A : Set X} {j : ℕ} {z : Chain k X j} :
    z ∈ cyclesMod (chainsIn k (∅ : Set X)) (chainsIn k A) j ↔ z ∈ cyc k A j := by
  unfold cyclesMod cyc
  rw [chainsIn_empty]
  rfl

theorem boundariesMod_empty_eq (A : Set X) (j : ℕ) :
    boundariesMod (chainsIn k (∅ : Set X)) (chainsIn k A) j = bds k A j := by
  unfold boundariesMod bds
  rw [chainsIn_empty, bot_sup_eq]

theorem push_id_mk {A B : Set X} (h : A ⊆ B) (j : ℕ)
    (c : cyclesMod (chainsIn k (∅ : Set X)) (chainsIn k A) j) :
    ExplicitRelHomology.push k (ContinuousMap.id X) (Set.mapsTo_id _) h j (HomologyMod.mk c) =
      HomologyMod.mk ⟨c.1, mem_cyclesMod_empty.2 (cyc_mono h j (mem_cyclesMod_empty.1 c.2))⟩ :=
  congrArg HomologyMod.mk (Subtype.ext (push_id j c.1))

/-- Every class of a subset is represented by a cycle, and its image in a larger set vanishes
exactly when the cycle bounds there. -/
theorem exists_cycle {A : Set X} {j : ℕ} (z : setHomology k A j) :
    ∃ c ∈ cyc k A j, ∀ (B : Set X) (h : A ⊆ B), setHomologyMap k h j z = 0 ↔ c ∈ bds k B j := by
  obtain ⟨c, hc⟩ := HomologyMod.mk_surjective (setEquiv k A j z)
  refine ⟨c.1, mem_cyclesMod_empty.1 c.2, fun B h ↦ ?_⟩
  rw [← (setEquiv k B j).map_eq_zero_iff, setEquiv_map, ← hc, ← boundariesMod_empty_eq,
    push_id_mk, HomologyMod.mk_eq_zero]

/-- The class of a cycle. -/
theorem exists_class {A : Set X} {j : ℕ} {c : Chain k X j} (hc : c ∈ cyc k A j) :
    ∃ z : setHomology k A j, ∀ (B : Set X) (h : A ⊆ B),
      setHomologyMap k h j z = 0 ↔ c ∈ bds k B j := by
  refine ⟨(setEquiv k A j).symm (HomologyMod.mk ⟨c, mem_cyclesMod_empty.2 hc⟩), fun B h ↦ ?_⟩
  rw [← (setEquiv k B j).map_eq_zero_iff, setEquiv_map, LinearEquiv.apply_symm_apply,
    ← boundariesMod_empty_eq, push_id_mk, HomologyMod.mk_eq_zero]

/-- Two classes from different subsets agree in a larger one when the cycles are homologous. -/
theorem exists_class_eq {A B Y : Set X} (hA : A ⊆ Y) (hB : B ⊆ Y) {j : ℕ} (z : setHomology k B j) :
    ∃ c ∈ cyc k B j, ∀ c' ∈ cyc k A j, c - c' ∈ bds k Y j →
      ∃ z' : setHomology k A j, setHomologyMap k hA j z' = setHomologyMap k hB j z := by
  obtain ⟨c, hc⟩ := HomologyMod.mk_surjective (setEquiv k B j z)
  refine ⟨c.1, mem_cyclesMod_empty.1 c.2, fun c' hc' hcc ↦
    ⟨(setEquiv k A j).symm (HomologyMod.mk ⟨c', mem_cyclesMod_empty.2 hc'⟩), ?_⟩⟩
  apply (setEquiv k Y j).injective
  rw [setEquiv_map, setEquiv_map, LinearEquiv.apply_symm_apply, ← hc, eq_comm, ← sub_eq_zero,
    push_id_mk, push_id_mk, ← map_sub, HomologyMod.mk_eq_zero, boundariesMod_empty_eq]
  exact hcc

/-! ### Chains of a subspace -/

variable {Ω : Set X} (len : X → ℝ)

theorem rho_bds {A : Set X} (hA : A ⊆ Ω) {j : ℕ} {z : Chain k X j} (hz : z ∈ bds k A j) :
    rho Ω j z ∈ bds k (Subtype.val ⁻¹' A : Set Ω) j := by
  obtain ⟨w, hw, rfl⟩ := hz
  refine ⟨rho Ω (j + 1) w, rho_mem hw, ?_⟩
  conv_rhs => rw [← push_rho (chainsIn_mono hA _ hw), bdry_push, rho_push]

theorem rho_cyc' {A : Set X} (hA : A ⊆ Ω) {j : ℕ} {z : Chain k X j} (hz : z ∈ cyc k A j) :
    rho Ω j z ∈ cyc k (Subtype.val ⁻¹' A : Set Ω) j := by
  refine ⟨rho_mem hz.1, ?_⟩
  have h' : bdryFrom k X j z = 0 := hz.2
  have e : bdryFrom k Ω j (rho Ω j z) = rho Ω (j - 1) (bdryFrom k X j z) := by
    conv_rhs => rw [← push_rho (chainsIn_mono hA _ hz.1), bdryFrom_push, rho_push]
  change bdryFrom k Ω j (rho Ω j z) = 0
  rw [e, h', map_zero]

theorem push_inc_bds {A : Set Ω} {A' : Set X} (h : ∀ x ∈ A, (x : X) ∈ A') {j : ℕ} {z : Chain k Ω j}
    (hz : z ∈ bds k A j) : push k (inc Ω) j z ∈ bds k A' j :=
  push_mem_bds (f := inc Ω) (A := A) (A' := A') h hz

theorem push_inc_cyc {A : Set Ω} {A' : Set X} (h : ∀ x ∈ A, (x : X) ∈ A') {j : ℕ} {z : Chain k Ω j}
    (hz : z ∈ cyc k A j) : push k (inc Ω) j z ∈ cyc k A' j := by
  refine ⟨push_mem_chainsIn (f := inc Ω) (A := A) (A' := A') h hz.1, ?_⟩
  have h' : bdryFrom k Ω j z = 0 := hz.2
  change bdryFrom k X j _ = 0
  rw [bdryFrom_push, h', map_zero]

/-- The length on the subspace. -/
def subLen (Ω : Set X) (x : Ω) : ℝ := len x

theorem filling_of_chain {D : ℝ} (h : ChainFilling k (subLen len Ω) D) :
    FillingProperty k len Ω D := by
  intro j a z hz hsub
  obtain ⟨c, hc, hcz⟩ := exists_cycle z
  have h1 := (hcz Ω Set.inter_subset_left).1 hz
  rw [hcz]
  have h2 : rho Ω j c ∈ cyc k (lev (subLen len Ω) a) j :=
    cyc_mono (fun x hx ↦ hx.2) _ (rho_cyc' Set.inter_subset_left hc)
  have h3 : rho Ω j c ∈ bds k (Set.univ : Set Ω) j :=
    bds_mono (Set.subset_univ _) _ (rho_bds subset_rfl h1)
  have h4 := push_inc_bds (A' := below len Ω (a + D)) (fun x hx ↦ ⟨x.2, hx⟩) (h j a _ h2 h3)
  rwa [push_rho (chainsIn_mono Set.inter_subset_left _ hc.1)] at h4

theorem resonance_of_chain {χ E : ℝ} (h : ChainResonance k (subLen len Ω) χ E) :
    ResonanceProperty k len Ω χ E := by
  intro j a
  refine ⟨fun ha ↦ LinearMap.ext fun z ↦ ?_, fun ha ζ ↦ ?_⟩
  · obtain ⟨c, hc, hcz⟩ := exists_cycle z
    rw [LinearMap.zero_apply, hcz]
    have h2 : rho Ω j c ∈ cyc k (lev (subLen len Ω) a) j :=
      cyc_mono (fun x hx ↦ hx.2) _ (rho_cyc' Set.inter_subset_left hc)
    have h4 := push_inc_bds (A' := Ω) (fun x _ ↦ x.2) ((h j a).1 ha h2)
    rwa [push_rho (chainsIn_mono Set.inter_subset_left _ hc.1)] at h4
  · obtain ⟨c, hc, hcz⟩ := exists_class_eq (Y := Ω)
      (Set.inter_subset_left : below len Ω a ⊆ Ω) subset_rfl ζ
    obtain ⟨c', hc', e⟩ := (h j a).2 ha (rho Ω j c)
      (cyc_mono (Set.subset_univ _) _ (rho_cyc' subset_rfl hc))
    have h5 := push_inc_bds (A' := Ω) (fun x _ ↦ x.2) e
    rw [map_sub, push_rho hc.1] at h5
    obtain ⟨z', hz'⟩ := hcz _ (push_inc_cyc (A' := below len Ω a) (fun x hx ↦ ⟨x.2, hx⟩) hc') h5
    refine ⟨z', hz'.trans ?_⟩
    rw [setHomologyMap_id]; rfl

/-- Filling in a fixed degree, from the homology of the library to chains. -/
theorem fillsIn_of_degree {b : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ (a : ℝ) (z : setHomology k (below len Ω a) b),
      setHomologyMap k (Set.inter_subset_left : below len Ω a ⊆ Ω) b z = 0 →
      ∀ (h : below len Ω a ⊆ below len Ω (a + β)), setHomologyMap k h b z = 0) :
    FillsIn k (subLen len Ω) b β := by
  intro a c hc hcb
  obtain ⟨z, hz⟩ := exists_class (push_inc_cyc (A' := below len Ω a) (fun x hx ↦ ⟨x.2, hx⟩) hc)
  have h1 := h a z ((hz _ _).2 (push_inc_bds (fun x _ ↦ x.2) hcb))
    (below_mono len subset_rfl (by linarith))
  have h2 := rho_bds (Ω := Ω) Set.inter_subset_left ((hz _ _).1 h1)
  rw [rho_push] at h2
  exact bds_mono (fun x hx ↦ hx.2) _ h2

theorem bounded_of_degrees (h : ∀ a : ℝ, ∃ J : ℕ, ∀ j ≥ J, setHomologyMap k
    (Set.inter_subset_left : below len Ω a ⊆ Ω) j = 0) : ChainBounded k (subLen len Ω) := by
  intro a
  obtain ⟨J, hJ⟩ := h a
  refine ⟨J, fun j hj c hc ↦ ?_⟩
  obtain ⟨z, hz⟩ := exists_class (push_inc_cyc (A' := below len Ω a) (fun x hx ↦ ⟨x.2, hx⟩) hc)
  have h2 := rho_bds (Ω := Ω) subset_rfl ((hz _ (below_sub len Ω a)).1
    (LinearMap.congr_fun (hJ j hj) z))
  rw [rho_push] at h2
  exact bds_mono (Set.subset_univ _) _ h2

end RecipLen.Cuts
