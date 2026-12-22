-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Section3
public import RecipLen.FromBased
public import RecipLen.CohomologyRing

/-!
Section 3: the conclusion for several rational generators, from Lemma 3.1, Lemma 3.2 and
Proposition 2.1.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RecipLen

/-- [Hatcher, Theorem 3.26 (c)]: the homology of a closed connected `n`-manifold vanishes above
degree `n`. -/
def ManifoldHomologyVanishes (k : Type) [Field k] : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M], ∀ j > n,
      Subsingleton (relHomology k (Set.empty_subset (Set.univ : Set M)) j)

namespace FinslerMetric

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

/-- The conclusion of Lemma 3.1. -/
def ManyBetti : Prop :=
  ∃ c > (0 : ℝ), ∃ X₀ : ℝ, ∀ X ≥ X₀, ∃ J : Finset ℕ, c * X ≤ J.card ∧
    ∀ j ∈ J, X ≤ j ∧ (j : ℝ) ≤ 2 * X ∧
      ∃ v : Fin ⌈c * X⌉₊ → relHomology ℚ (Set.empty_subset (Set.univ : Set F.LoopSpace)) j,
        LinearIndependent ℚ v

/-- The conclusion of Lemma 3.2 for one field. -/
def LinearBound (k : Type) [Field k] (C : ℝ) : Prop :=
  ∀ j : ℕ, Function.Surjective (relHomologyMap k
    (Set.empty_subset (F.sublevel (ENNReal.ofReal (C * (j + 1)))))
    (Set.empty_subset (Set.univ : Set F.LoopSpace)) subset_rfl (Set.subset_univ _) j)

/-- The constant loops, as a map from the manifold. -/
def constLoop : C(M, F.LoopSpace) where
  toFun x := ⟨ContinuousMap.const _ x, by rw [F.energy_const]; exact ENNReal.zero_lt_top⟩
  continuous_toFun := by
    refine continuous_induced_rng.2 ?_
    have h : ((fun γ : F.LoopSpace ↦ (γ.1, F.energy γ.1)) ∘ fun x : M ↦
        (⟨ContinuousMap.const _ x, by rw [F.energy_const]; exact ENNReal.zero_lt_top⟩ :
          F.LoopSpace)) = fun x ↦ (ContinuousMap.const ParamCircle x, 0) :=
      funext fun x ↦ Prod.ext rfl (F.energy_const _)
    rw [h]
    exact ContinuousMap.continuous_const'.prodMk continuous_const

/-- Evaluation at time zero. -/
def evalZero : C(F.LoopSpace, M) where
  toFun γ := γ.1 0
  continuous_toFun := (continuous_eval_const (0 : ParamCircle)).comp F.continuous_val

/-- The constant loops have no homology above the dimension. -/
theorem subsingleton_constantLoops [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {k : Type} [Field k] (hV : ManifoldHomologyVanishes k) (j : ℕ) (hj : j > n) :
    Subsingleton (relHomology k (Set.empty_subset F.constantLoops) j) := by
  have hM := hV n M j hj
  refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  have hc : Set.MapsTo F.constLoop Set.univ F.constantLoops := fun x _ ↦ ⟨x, fun _ ↦ rfl⟩
  have hz : z = relHomologyMapOf k F.constLoop (Set.empty_subset Set.univ)
      (Set.empty_subset F.constantLoops) (Set.mapsTo_empty _ _) hc j
      (relHomologyMapOf k F.evalZero (Set.empty_subset F.constantLoops)
        (Set.empty_subset Set.univ) (Set.mapsTo_empty _ _) (Set.mapsTo_univ _ _) j z) := by
    rw [mapOf_mapOf, mapOf_congr k (f := F.constLoop.comp F.evalZero) (g := ContinuousMap.id _)
      _ _ _ _ (Set.mapsTo_empty _ _) (mapsTo_id_of_subset subset_rfl)
      (fun γ hγ ↦ F.toBasePoint_eq hγ), ← relHomologyMap_eq k _ _ subset_rfl subset_rfl,
      relHomologyMap_self]
    rfl
  rw [hz, Subsingleton.elim (relHomologyMapOf k F.evalZero _ _ _ _ j z) 0, map_zero]

/-- The absolute form of the linear bound gives the form relative to the constant loops. -/
theorem LinearBound.surjective_levelMap {k : Type} [Field k] {C : ℝ} (h : F.LinearBound k C)
    (j : ℕ) (a : ℝ≥0∞) (ha : 0 < a) (hC : ENNReal.ofReal (C * (j + 1)) ≤ a) :
    Function.Surjective (F.levelMap k ha le_top j) := by
  intro ξ
  have hMt : F.constantLoops ⊆ F.sublevel ⊤ := F.constantLoops_subset (ha.trans_le le_top)
  have hr : Set.MapsTo F.toBasePoint (F.sublevel ⊤) F.constantLoops :=
    fun γ _ ↦ F.toBasePoint_mem γ
  obtain ⟨y, hy⟩ := surjective_of_retraction k F.toBasePoint hMt hr
    (fun γ hγ ↦ F.toBasePoint_eq hγ) j ξ
  obtain ⟨x, hx⟩ := h j (relHomologyMap k (Set.empty_subset (F.sublevel ⊤))
    (Set.empty_subset Set.univ) subset_rfl (Set.subset_univ _) j y)
  refine ⟨relHomologyMap k (Set.empty_subset _) (F.constantLoops_subset ha)
    (Set.empty_subset _) (F.sublevel_mono hC) j x, ?_⟩
  have htop : (Set.univ : Set F.LoopSpace) ⊆ F.sublevel ⊤ := F.sublevel_top.ge
  have hx' := congrArg (relHomologyMap k (Set.empty_subset Set.univ) hMt
    (Set.empty_subset _) htop j) hx
  rw [← hy]
  simp only [levelMap, relHomologyMap_eq, mapOf_mapOf] at hx' ⊢
  exact hx'

/-- **Section 3.** Several rational generators: the reciprocal sum diverges. The hypotheses are the
conclusions of Lemma 3.1, Lemma 3.2 and Proposition 2.1 and three textbook facts. -/
theorem diverges_of_manyBetti [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (hU : F.UniqueContinuation) (hd : F.DistInducesTopology) (hV : ManifoldHomologyVanishes ℚ)
    (h31 : F.ManyBetti) (h32 : ∃ C > (0 : ℝ), F.LinearBound ℚ C) (r : F.Representatives)
    (hG : F.reciprocalSum r ≠ ⊤ → F.GeometryAtFiniteCuts r ℚ) : F.reciprocalSum r = ⊤ := by
  by_contra hS
  obtain ⟨C, hC, h⟩ := h32
  exact F.section_3_contradiction_of_uniqueContinuation hU (fun _ ↦ hd.continuous) r hS (hG hS)
    (fun j hj ↦ F.subsingleton_constantLoops hV j hj) h31
    ⟨C, hC, fun j a ha hCa ↦ h.surjective_levelMap F j a ha hCa⟩

end FinslerMetric

end RecipLen
