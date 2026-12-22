-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Truncated
public import RecipLen.Section3.Close
public import RecipLen.Geometry.Main
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex

/-!
The rational cohomology of closed manifolds in and above the top degree, from the rational homology,
by duality over a field.
-/

@[expose] public section

open scoped Manifold ContDiff

noncomputable section

namespace RecipLen

/-! ### Duality over a field -/

section Duality

variable {k : Type} [Field k] {X : Type} [TopologicalSpace X]

/-- A cochain which vanishes on all cycles is a coboundary. -/
theorem exists_coboundary_of_zero_on_cycles {j : ℕ} (c : Cochain k X (j + 1))
    (h : ∀ z : Chain k X (j + 1), bdry k X j z = 0 → evalCochain c z = 0) :
    ∃ b : Cochain k X j, c = coboundary b := by
  have hker : evalCochain c ∈ (LinearMap.ker (bdry k X j)).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    exact fun z hz ↦ h z hz
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hker
  obtain ⟨b, hb⟩ := hker
  have hbb : evalCochain (fun σ ↦ b (Finsupp.single σ 1) : Cochain k X j) = b := by
    refine Finsupp.lhom_ext fun σ a ↦ ?_
    rw [evalCochain_single, mul_comm, ← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul,
      mul_one]
  refine ⟨fun σ ↦ b (Finsupp.single σ 1), funext fun σ ↦ ?_⟩
  have h5 := evalCochain_coboundary (fun σ ↦ b (Finsupp.single σ 1) : Cochain k X j)
    (Finsupp.single σ 1)
  rw [evalCochain_single, mul_one, hbb] at h5
  have h6 := LinearMap.congr_fun hb (Finsupp.single σ 1)
  rw [evalCochain_single, mul_one] at h6
  exact h6.symm.trans h5.symm

/-- No homology in degree `j + 1`: every cocycle of this degree is a coboundary. -/
theorem exists_coboundary_of_subsingleton {j : ℕ}
    (h : Subsingleton (relHomology k (Set.empty_subset (Set.univ : Set X)) (j + 1)))
    (c : Cochain k X (j + 1)) (hc : coboundary c = 0) : ∃ b : Cochain k X j, c = coboundary b := by
  refine exists_coboundary_of_zero_on_cycles c fun z hz ↦ ?_
  have hz' : z ∈ cyclesMod (chainsIn k (∅ : Set X)) (chainsIn k Set.univ) (j + 1) :=
    ⟨by simp, by change bdry k X j z ∈ chainsIn k ∅ j; rw [hz]; exact zero_mem _⟩
  obtain ⟨s, hs, w, -, rfl⟩ := mem_boundariesMod.1 (mem_boundariesMod_of_subsingleton _ h hz')
  rw [chainsIn_empty] at hs
  rw [(Submodule.mem_bot k).1 hs, zero_add, ← evalCochain_coboundary, hc, map_zero,
    LinearMap.zero_apply]

/-- Homology in degree `j + 1`: some cocycle of this degree is not a coboundary. -/
theorem exists_cocycle_of_nontrivial {j : ℕ}
    (h : Nontrivial (relHomology k (Set.empty_subset (Set.univ : Set X)) (j + 1))) :
    ∃ c : Cochain k X (j + 1), coboundary c = 0 ∧ ¬ ∃ b : Cochain k X j, c = coboundary b := by
  obtain ⟨z, hz, hzb⟩ : ∃ z : Chain k X (j + 1), bdry k X j z = 0 ∧
      z ∉ LinearMap.range (bdry k X (j + 1)) := by
    by_contra hne
    push Not at hne
    refine not_subsingleton_iff_nontrivial.2 h (subsingleton_of_boundaries _ fun z hz ↦ ?_)
    have hz0 : bdry k X j z ∈ chainsIn k (∅ : Set X) j := hz.2
    rw [chainsIn_empty] at hz0
    obtain ⟨w, hw⟩ := hne z ((Submodule.mem_bot k).1 hz0)
    exact mem_boundariesMod.2 ⟨0, zero_mem _, w, by simp, by rw [zero_add, hw]⟩
  obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_notMem hzb
  have hφφ : evalCochain (fun σ ↦ φ (Finsupp.single σ 1) : Cochain k X (j + 1)) = φ := by
    refine Finsupp.lhom_ext fun σ a ↦ ?_
    rw [evalCochain_single, mul_comm, ← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul,
      mul_one]
  refine ⟨fun σ ↦ φ (Finsupp.single σ 1), funext fun σ ↦ ?_, ?_⟩
  · have h5 := evalCochain_coboundary (fun σ ↦ φ (Finsupp.single σ 1) : Cochain k X (j + 1))
      (Finsupp.single σ 1)
    rw [evalCochain_single, mul_one, hφφ] at h5
    exact h5.trans (LinearMap.mem_ker.1 (hle ⟨_, rfl⟩))
  · rintro ⟨b, hb⟩
    refine hφ ?_
    rw [← hφφ, hb, evalCochain_coboundary, hz, map_zero]

/-- Cocycles are coboundaries as soon as this holds on every connected component. -/
theorem exists_coboundary_of_components {j : ℕ} (c : Cochain k X (j + 1))
    (h : ∀ q : ConnectedComponents X, ∃ b : Cochain k ↥((↑) ⁻¹' {q} : Set X) j,
      pullCochain k ⟨Subtype.val, continuous_subtype_val⟩ (j + 1) c = coboundary b) :
    ∃ b : Cochain k X j, c = coboundary b := by
  choose B hB using h
  let v : ∀ i : ℕ, TopSimplex i := fun i ↦ Convexity.StdSimplex.single 0
  have hmem : ∀ {i : ℕ} (σ : C(TopSimplex i, X)) (t : TopSimplex i),
      σ t ∈ ((↑) ⁻¹' {((σ (v i) : X) : ConnectedComponents X)} : Set X) := by
    intro i σ t
    have hpc : PreconnectedSpace (TopSimplex i) :=
      inferInstanceAs (PreconnectedSpace (Convexity.StdSimplex ℝ (Fin (i + 1))))
    exact ConnectedComponents.coe_eq_coe'.2 ((isPreconnected_range σ.continuous).subset_connectedComponent
      ⟨v i, rfl⟩ ⟨t, rfl⟩)
  let lft : ∀ {i : ℕ} (q : ConnectedComponents X) (σ : C(TopSimplex i, X))
      (_ : ∀ t, σ t ∈ ((↑) ⁻¹' {q} : Set X)), C(TopSimplex i, ↥((↑) ⁻¹' {q} : Set X)) :=
    fun q σ h ↦ ⟨fun t ↦ ⟨σ t, h t⟩, by fun_prop⟩
  let b : Cochain k X j := fun σ ↦ B _ (lft _ σ (hmem σ))
  have hb : ∀ (q : ConnectedComponents X) (σ : C(TopSimplex j, X))
      (h : ∀ t, σ t ∈ ((↑) ⁻¹' {q} : Set X)), b σ = B q (lft q σ h) := by
    intro q σ h
    obtain rfl : ((σ (v j) : X) : ConnectedComponents X) = q := h (v j)
    rfl
  refine ⟨b, funext fun σ ↦ ?_⟩
  refine (congrFun (hB _) (lft _ σ (hmem σ))).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  exact congrArg ((-1 : k) ^ (i : ℕ) * ·) (hb _ (σ.comp (simplexMap (Fin.succAbove i)))
    fun t ↦ hmem σ _).symm

end Duality

/-! ### Closed manifolds -/

/-- **[Hatcher, *Algebraic Topology*, Theorem 3.26 (a) with Proposition 3.25]**: a closed simply
connected `n`-manifold is orientable, so its rational homology of degree `n` is not zero. -/
def TopHomologyClass : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [SimplyConnectedSpace M],
    1 ≤ n → Nontrivial (relHomology ℚ (Set.empty_subset (Set.univ : Set M)) n)

/-- The cochain form of the top class from the homology form. -/
theorem topClass_of_homology (h : TopHomologyClass) : TopClass := by
  intro n M _ _ _ _ _ _ hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  exact exists_cocycle_of_nontrivial (h (j + 1) M hn)

/-- No rational cohomology above the dimension, from the homology form. The manifold need not be
connected. -/
theorem closedManifoldVanishing_of_homology (h : ManifoldHomologyVanishes ℚ) :
    Lemma31.ClosedManifoldVanishing := by
  intro n M _ _ _ _ _ j hj z hz
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hloc : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨b, hb⟩ := exists_coboundary_of_components z fun q ↦ by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
    let C : TopologicalSpace.Opens M := ⟨(↑) ⁻¹' {(x : ConnectedComponents M)}, by
      rw [connectedComponents_preimage_singleton]; exact isOpen_connectedComponent⟩
    have hC : (C : Set M) = connectedComponent x := connectedComponents_preimage_singleton
    have h1 : CompactSpace C := isCompact_iff_compactSpace.1 (by
      rw [hC]; exact isClosed_connectedComponent.isCompact)
    have h2 : ConnectedSpace C := isConnected_iff_connectedSpace.1 (by
      rw [hC]; exact isConnected_connectedComponent)
    exact exists_coboundary_of_subsingleton (X := C) (h n C (i + 1) hj) _
      (by rw [← pullCochain_coboundary, hz, map_zero])
  exact ⟨b, hb.symm⟩

end RecipLen
