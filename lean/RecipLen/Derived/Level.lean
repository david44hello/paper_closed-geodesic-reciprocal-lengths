-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.LoopCross.Homotopy

/-!
The ranks at one critical level from the crossing by inclusion: the closed sublevels, the splitting
over the critical circles, and the count of dimensions.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace RecipLen

/-- A finite sum of cardinals. -/
theorem cardinal_sum_eq_finset_sum {ι : Type} [Fintype ι] (f : ι → Cardinal.{0}) :
    Cardinal.sum f = ∑ i, f i := by
  refine Finite.induction_empty_option
    (P := fun ι ↦ ∀ (_ : Fintype ι) (f : ι → Cardinal.{0}), Cardinal.sum f = ∑ i, f i)
    ?_ ?_ ?_ ι inferInstance f
  · intro α β e h _ f
    have i₀ : Fintype α := Fintype.ofEquiv β e.symm
    rw [← e.sum_comp f, ← h i₀ fun a ↦ f (e a)]
    exact (Cardinal.mk_congr (Equiv.sigmaCongrLeft (β := fun i ↦ (f i).out) e)).symm
  · intro _ f
    rw [Fintype.sum_empty]
    exact Cardinal.mk_eq_zero _
  · intro α _ h i₀ f
    obtain rfl : i₀ = instFintypeOption := Subsingleton.elim _ _
    rw [Fintype.sum_option, ← h inferInstance]
    have h1 : Cardinal.sum f = Cardinal.mk (Σ i, (f i).out) := rfl
    have h2 : Cardinal.sum (fun a ↦ f (some a)) = Cardinal.mk (Σ a, (f (some a)).out) := rfl
    let e : (Σ i, (f i).out) ≃ (f none).out ⊕ Σ a, (f (some a)).out :=
      { toFun := fun x ↦ match x with
          | ⟨none, y⟩ => .inl y
          | ⟨some a, y⟩ => .inr ⟨a, y⟩
        invFun := fun x ↦ match x with
          | .inl y => ⟨none, y⟩
          | .inr ⟨a, y⟩ => ⟨some a, y⟩
        left_inv := by rintro ⟨_ | a, y⟩ <;> rfl
        right_inv := by rintro (y | ⟨a, y⟩) <;> rfl }
    rw [h1, h2, Cardinal.mk_congr e, Cardinal.mk_sum]
    simp only [Cardinal.lift_id, Cardinal.mk_out]

/-- The rank of a finite direct sum. -/
theorem edim_pi_eq_sum {k : Type} [Field k] {ι : Type} [Fintype ι] (V : ι → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] : edim k (∀ i, V i) = ∑ i, edim k (V i) := by
  unfold edim
  rw [rank_pi, cardinal_sum_eq_finset_sum, map_sum]

namespace FinslerMetric

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {F : FinslerMetric n M}

/-- The circle of a rotated loop is the same circle. -/
theorem circle_eq_of_mem {γ : C(ParamCircle, M)} {δ : F.LoopSpace} (h : δ ∈ F.circle γ) :
    F.circle δ.1 = F.circle γ := by
  obtain ⟨s, hs⟩ := h
  ext ε
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨s + u, fun t ↦ by rw [hu, hs]; congr 2; ring⟩
  · rintro ⟨u, hu⟩
    exact ⟨u - s, fun t ↦ by rw [hu, hs]; congr 2; ring⟩

variable (F) in
/-- **The ranks at one critical level**, from the printed homotopies at this level, excision, and the
retraction between levels without closed geodesics. -/
theorem oneCriticalLevel_of_homotopy [T2Space M] {k : Type} [Field k] (hom : HomotopyInvariance k)
    (hexc : Excision k) (hN : F.NoCriticalLevel) (hH : F.CrossingHomotopy) :
    F.OneCriticalLevel k := by
  classical
  intro hiso κ υ μ hκυ hυμ hκ hμ hcrit 𝒪 hne hO hcov j
  have hX : F.CrossingInclusion k := crossingInclusion_of_homotopy hom hH hiso
  have hT : T2Space F.LoopSpace := T2Space.of_injective_continuous Subtype.val_injective F.continuous_val
  let A : Set F.LoopSpace := {δ | F.energy δ.1 < υ}
  let P : 𝒪 → Set F.LoopSpace := fun O ↦ O.1
  have hen : ∀ O ∈ 𝒪, ∀ δ ∈ O, F.energy δ.1 = υ := by
    intro O h δ hδ
    obtain ⟨γ, L, hγ, he, rfl⟩ := hO O h
    rw [(hγ.of_mem_circle hδ).energy_eq, ← hγ.energy_eq, he]
  have hcl : ∀ i, IsClosed (P i) := by
    rintro ⟨O, h⟩
    obtain ⟨γ, L, hγ, -, rfl⟩ := hO O h
    exact (isCompact_circle hγ).isClosed
  have hdA : ∀ i, Disjoint A (P i) := fun i ↦
    Set.disjoint_left.2 fun δ h h' ↦ (ne_of_lt h) (hen _ i.2 δ h')
  have hdis : Pairwise fun i i' ↦ Disjoint (P i) (P i') := by
    rintro ⟨O, h⟩ ⟨O', h'⟩ hii
    refine Set.disjoint_left.2 fun δ hδ hδ' ↦ hii (Subtype.ext ?_)
    obtain ⟨γ, L, -, -, rfl⟩ := hO O h
    obtain ⟨γ', L', -, -, rfl⟩ := hO O' h'
    exact (circle_eq_of_mem hδ).symm.trans (circle_eq_of_mem hδ')
  -- the groups of the circles
  obtain ⟨hinj, hsurj⟩ := split_pieces hexc A P hcl hdA hdis j Finset.univ
  let f : (∀ i, relHomology k (Set.subset_union_left : A ⊆ A ∪ P i) j) →ₗ[k]
      relHomology k (Set.subset_union_left : A ⊆ addPieces A P Finset.univ) j :=
    ∑ i, (pieceMap k A P Finset.univ j i).comp (LinearMap.proj i)
  have hf : ∀ v, f v = ∑ i, pieceMap k A P Finset.univ j i (v i) := fun v ↦ by
    simp only [f, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  have hfb : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).2 fun v hv ↦ funext fun i ↦ ?_, fun z ↦ ?_⟩
    · exact hinj v (by rw [← hf]; exact hv) i (Finset.mem_univ i)
    · obtain ⟨v, hv⟩ := hsurj z
      exact ⟨v, by rw [hf]; exact hv.symm⟩
  have e1 := (edim_pi_eq_sum (k := k) fun i ↦
    relHomology k (Set.subset_union_left : A ⊆ A ∪ P i) j).symm.trans (edim_eq_of_bijective f hfb)
  -- the crossing by inclusion
  have hAμ : A ⊆ F.closedLevel μ := fun _ hδ ↦ le_trans (le_of_lt hδ) hυμ.le
  have hC : A ∪ ⋃ O ∈ 𝒪, O ⊆ F.closedLevel μ := by
    refine Set.union_subset hAμ (Set.iUnion₂_subset fun O h δ hδ ↦ ?_)
    exact (hen O h δ hδ).le.trans hυμ.le
  have e2 : ∀ (C : Set F.LoopSpace) (_ : C = A ∪ ⋃ O ∈ 𝒪, O) (h : A ⊆ C),
      edim k (relHomology k h j) = edim k (relHomology k hAμ j) := by
    rintro C rfl h
    exact edim_eq_of_bijective _ (hX κ υ μ hκυ hυμ hκ hμ hcrit 𝒪 hne hO hcov hC j)
  have hPO : addPieces A P Finset.univ = A ∪ ⋃ O ∈ 𝒪, O := by
    ext δ; simp [addPieces, P]
  -- from the open to the closed lower level
  have hκA : F.closedLevel κ ⊆ A := fun _ hδ ↦ lt_of_le_of_lt hδ hκυ
  have e3 := edim_eq_of_bijective _ (bijective_of_subsingleton_bot k hκA hAμ
    (fun j ↦ subsingleton_closed_open hN k hκ hκυ (fun γ L hγ h1 h2 ↦
      h2.ne (hcrit γ L hγ ⟨h1, h2.le.trans hυμ.le⟩)) j) j)
  exact (Finset.sum_coe_sort 𝒪 fun O ↦ edim k (relHomology k
    (Set.subset_union_left : A ⊆ A ∪ O) j)).symm.trans (e1.trans ((e2 _ hPO _).trans e3.symm))

end FinslerMetric

end RecipLen
