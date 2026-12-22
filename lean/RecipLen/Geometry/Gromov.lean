-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Geometry.Inputs
public import RecipLen.Chains
public import RecipLen.Reparam
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
Lemma 3.2 from Gromov's theorem for one Riemannian metric.

Proved here: extension of scalars, two Finsler metrics on a compact manifold are comparable, a smooth
Riemannian metric exists.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology
open Bundle (TotalSpace ContMDiffRiemannianMetric Trivialization)

noncomputable section

namespace RecipLen

/-! ### Extension of scalars -/

section Scalars

variable {X : Type} [TopologicalSpace X]

/-- Every cycle of degree `j` in `X` is a cycle in `A` plus a boundary. -/
def Fills (k : Type) [Field k] (A : Set X) (j : ℕ) : Prop :=
  ∀ z : Chain k X j, bdryFrom k X j z = 0 → ∃ s ∈ chainsIn k A j, bdryFrom k X j s = 0 ∧
    ∃ w : Chain k X (j + 1), s + bdry k X j w = z

theorem Fills.mono {k : Type} [Field k] {A B : Set X} (h : A ⊆ B) {j : ℕ} (hA : Fills k A j) :
    Fills k B j := fun z hz ↦ by
  obtain ⟨s, hs, hs', w⟩ := hA z hz
  exact ⟨s, chainsIn_mono h j hs, hs', w⟩

theorem chainsIn_empty_eq_bot (k : Type) [Field k] (q : ℕ) : chainsIn k (∅ : Set X) q = ⊥ := by
  have h : {σ : C(TopSimplex q, X) | ∀ t, σ t ∈ (∅ : Set X)} = ∅ := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
    exact ⟨Classical.arbitrary _, id⟩
  rw [chainsIn, h, Finsupp.supported_empty]

theorem mem_cyclesMod_empty {k : Type} [Field k] {A : Set X} {q : ℕ} {z : Chain k X q} :
    z ∈ cyclesMod (chainsIn k (∅ : Set X)) (chainsIn k A) q ↔
      z ∈ chainsIn k A q ∧ bdryFrom k X q z = 0 := by
  rw [cyclesMod, Submodule.mem_inf, Submodule.mem_comap, chainsIn_empty_eq_bot, Submodule.mem_bot]

/-- Surjectivity in homology, in terms of chains. -/
theorem surjective_iff_fills (k : Type) [Field k] (A : Set X) (j : ℕ) :
    Function.Surjective (relHomologyMap k (Set.empty_subset A) (Set.empty_subset (Set.univ : Set X))
      subset_rfl (Set.subset_univ A) j) ↔ Fills k A j := by
  constructor
  · intro h z hz
    have hz' : z ∈ cyclesMod (chainsIn k (∅ : Set X)) (chainsIn k Set.univ) j :=
      mem_cyclesMod_empty.2 ⟨by simp, hz⟩
    obtain ⟨y, hy⟩ := h ((relHomologyEquiv k _ j).symm (HomologyMod.mk ⟨z, hz'⟩))
    have h1 := congrArg (relHomologyEquiv k (Set.empty_subset (Set.univ : Set X)) j) hy
    rw [relHomologyEquiv_relHomologyMap, LinearEquiv.apply_symm_apply] at h1
    obtain ⟨s, hs⟩ := HomologyMod.mk_surjective (relHomologyEquiv k (Set.empty_subset A) j y)
    rw [← hs] at h1
    have h2 : (HomologyMod.mk ⟨z, hz'⟩ : ExplicitRelHomology k ∅ (Set.univ : Set X) j) -
        ExplicitRelHomology.push k (ContinuousMap.id X) (subset_rfl : (∅ : Set X) ⊆ ∅)
          (Set.subset_univ A) j (HomologyMod.mk s) = 0 := sub_eq_zero.2 h1.symm
    let z₁ : cyclesMod (chainsIn k (∅ : Set X)) (chainsIn k Set.univ) j := ⟨z, hz'⟩
    let s₁ : cyclesMod (chainsIn k (∅ : Set X)) (chainsIn k Set.univ) j :=
      ⟨push k (ContinuousMap.id X) j s.1, by
        rw [push_id]
        exact mem_cyclesMod_empty.2 ⟨by simp, (mem_cyclesMod_empty.1 s.2).2⟩⟩
    have h3 : z - push k (ContinuousMap.id X) j s.1 ∈
        boundariesMod (chainsIn k (∅ : Set X)) (chainsIn k Set.univ) j :=
      (HomologyMod.mk_eq_zero (z := z₁ - s₁)).1 h2
    rw [push_id] at h3
    obtain ⟨e, he, w, -, hw⟩ := mem_boundariesMod.1 h3
    rw [chainsIn_empty_eq_bot, Submodule.mem_bot] at he
    rw [he, zero_add] at hw
    obtain ⟨hs1, hs2⟩ := mem_cyclesMod_empty.1 s.2
    exact ⟨s.1, hs1, hs2, w, by rw [hw]; abel⟩
  · intro h y
    obtain ⟨z, hz⟩ := HomologyMod.mk_surjective
      (relHomologyEquiv k (Set.empty_subset (Set.univ : Set X)) j y)
    obtain ⟨s, hs, hs', w, hw⟩ := h z.1 (mem_cyclesMod_empty.1 z.2).2
    refine ⟨(relHomologyEquiv k (Set.empty_subset A) j).symm
      (HomologyMod.mk ⟨s, mem_cyclesMod_empty.2 ⟨hs, hs'⟩⟩), ?_⟩
    apply (relHomologyEquiv k (Set.empty_subset (Set.univ : Set X)) j).injective
    rw [relHomologyEquiv_relHomologyMap, LinearEquiv.apply_symm_apply, ← hz, ← sub_eq_zero]
    let s₁ : cyclesMod (chainsIn k (∅ : Set X)) (chainsIn k Set.univ) j :=
      ⟨push k (ContinuousMap.id X) j s, by
        rw [push_id]; exact mem_cyclesMod_empty.2 ⟨by simp, hs'⟩⟩
    refine (HomologyMod.mk_eq_zero (z := s₁ - z)).2 ?_
    change push k (ContinuousMap.id X) j s - z.1 ∈ _
    rw [push_id]
    refine mem_boundariesMod.2 ⟨0, Submodule.zero_mem _, -w, by simp, ?_⟩
    rw [map_neg, zero_add, ← hw]; abel

/-- An additive map of the coefficients, applied to a chain. -/
def coeffMap {k k' : Type} [Field k] [Field k'] (f : k →+ k') (q : ℕ) :
    Chain k X q →+ Chain k' X q := Finsupp.mapRange.addMonoidHom f

theorem coeffMap_single {k k' : Type} [Field k] [Field k'] (f : k →+ k') {q : ℕ}
    (σ : C(TopSimplex q, X)) (a : k) :
    coeffMap f q (Finsupp.single σ a) = Finsupp.single σ (f a) := by
  simp [coeffMap]

theorem coeffMap_bdry {k k' : Type} [Field k] [Field k'] (f : k →+ k') (q : ℕ)
    (z : Chain k X (q + 1)) : coeffMap f q (bdry k X q z) = bdry k' X q (coeffMap f (q + 1) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | single σ a =>
    rw [coeffMap_single, bdry_single, bdry_single, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases neg_one_pow_eq_or ℤ (i : ℕ) with h | h
    · have h1 : ∀ (K : Type) [Field K], (-1 : K) ^ (i : ℕ) = 1 := fun K _ ↦ by exact_mod_cast congrArg (Int.cast : ℤ → K) h
      rw [h1, h1, one_smul, one_smul, coeffMap_single]
    · have h1 : ∀ (K : Type) [Field K], (-1 : K) ^ (i : ℕ) = -1 := fun K _ ↦ by exact_mod_cast congrArg (Int.cast : ℤ → K) h
      rw [h1, h1, neg_one_smul, neg_one_smul, map_neg, coeffMap_single]

theorem coeffMap_bdryFrom {k k' : Type} [Field k] [Field k'] (f : k →+ k') (q : ℕ)
    (z : Chain k X q) : coeffMap f (q - 1) (bdryFrom k X q z) = bdryFrom k' X q (coeffMap f q z) := by
  rcases q with _ | q
  · simp [bdryFrom]
  · exact coeffMap_bdry f q z

theorem coeffMap_mem {k k' : Type} [Field k] [Field k'] (f : k →+ k') {A : Set X} {q : ℕ}
    {z : Chain k X q} (hz : z ∈ chainsIn k A q) : coeffMap f q z ∈ chainsIn k' A q := by
  refine (Finsupp.mem_supported k' _).2 fun σ hσ ↦ (Finsupp.mem_supported k z).1 hz ?_
  exact Finsupp.support_mapRange (hf := map_zero f) hσ

/-- Surjectivity over a field passes to every larger field. -/
theorem Fills.extend {k k' : Type} [Field k] [Field k'] [Algebra k k'] {A : Set X} {j : ℕ}
    (h : Fills k A j) : Fills k' A j := by
  classical
  intro z hz
  let b := Module.Basis.ofVectorSpace k k'
  let ι : k →+ k' := (algebraMap k k').toAddMonoidHom
  let co : ∀ i, k' →+ k := fun i ↦ (b.coord i).toAddMonoidHom
  have hcyc : ∀ i, bdryFrom k X j (coeffMap (co i) j z) = 0 := fun i ↦ by
    rw [← coeffMap_bdryFrom, hz, map_zero]
  choose s hs hs' w hw using fun i ↦ h _ (hcyc i)
  let J := z.support.biUnion fun σ ↦ (b.repr (z σ)).support
  have hdec : ∑ i ∈ J, b i • coeffMap ι j (coeffMap (co i) j z) = z := by
    ext σ
    rw [Finsupp.finsetSum_apply]
    have h1 : ∀ i, (b i • coeffMap ι j (coeffMap (co i) j z)) σ = b.repr (z σ) i • b i := fun i ↦ by
      rw [Finsupp.smul_apply, smul_eq_mul, Algebra.smul_def, mul_comm]; rfl
    simp only [h1]
    by_cases hσ : z σ = 0
    · simp [hσ]
    · have h2 : (b.repr (z σ)).support ⊆ J :=
        Finset.subset_biUnion_of_mem (fun σ ↦ (b.repr (z σ)).support) (Finsupp.mem_support_iff.2 hσ)
      have h3 := b.linearCombination_repr (z σ)
      rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ h2 _ (by simp)] at h3
      exact h3
  refine ⟨∑ i ∈ J, b i • coeffMap ι j (s i), Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (coeffMap_mem ι (hs i)), ?_, ∑ i ∈ J, b i • coeffMap ι (j + 1) (w i), ?_⟩
  · rw [map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, ← coeffMap_bdryFrom, hs', map_zero, smul_zero]
  · rw [map_sum, ← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hdec
    rw [map_smul, ← coeffMap_bdry, ← smul_add, ← map_add, hw]

/-- Every field is an extension of `ℚ` or of some `ℤ/p`. -/
theorem fills_of_prime_fields {A : Set X} {j : ℕ} (h0 : Fills ℚ A j)
    (hp : ∀ (p : ℕ) [Fact p.Prime], Fills (ZMod p) A j) (k : Type) [Field k] : Fills k A j := by
  obtain ⟨p, hchar⟩ := CharP.exists k
  rcases CharP.char_is_prime_or_zero k p with hprime | rfl
  · have : Fact p.Prime := ⟨hprime⟩
    let _ : Algebra (ZMod p) k := ZMod.algebra k p
    exact (hp p).extend
  · have : CharZero k := CharP.charP_to_charZero k
    exact h0.extend

end Scalars

/-! ### A smooth Riemannian metric exists -/

section RiemannianExistence

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ b, TopologicalSpace (V b)] [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousSMul ℝ (V b)]
  [FiberBundle F V] [VectorBundle ℝ F V]

variable (F) in
/-- The inner product of the model fibre as a bilinear form. -/
def modelForm : F →L[ℝ] F →L[ℝ] ℝ := innerSL ℝ

/-- The inner product of the model fibre, carried to the fibres by a trivialization. -/
def localForm (x₀ y : B) : V y →L[ℝ] V y →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ ((trivializationAt F V x₀).continuousLinearMapAt ℝ y)).comp
    ((modelForm F).comp ((trivializationAt F V x₀).continuousLinearMapAt ℝ y))

omit [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousSMul ℝ (V b)] in
theorem localForm_apply (x₀ y : B) (v w : V y) : localForm (F := F) x₀ y v w =
    inner ℝ ((trivializationAt F V x₀).continuousLinearMapAt ℝ y v)
      ((trivializationAt F V x₀).continuousLinearMapAt ℝ y w) := rfl

omit [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousSMul ℝ (V b)] in
theorem contMDiffOn_localForm [ContMDiffVectorBundle ∞ F V IB] (x₀ : B) :
    ContMDiffOn IB (IB.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) (E := fun y ↦ V y →L[ℝ] V y →L[ℝ] ℝ) y
        (localForm (F := F) x₀ y)) (trivializationAt F V x₀).baseSet := by
  let e' := trivializationAt (F →L[ℝ] F →L[ℝ] ℝ) (fun y ↦ V y →L[ℝ] V y →L[ℝ] ℝ) x₀
  have hmaps : Set.MapsTo (fun y ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
      (E := fun y ↦ V y →L[ℝ] V y →L[ℝ] ℝ) y (localForm (F := F) x₀ y))
      (trivializationAt F V x₀).baseSet e'.source := by
    intro y hy
    refine e'.mem_source.2 ?_
    change y ∈ _ ∩ (_ ∩ _)
    exact ⟨hy, hy, Set.mem_univ _⟩
  rw [e'.contMDiffOn_iff hmaps]
  refine ⟨contMDiffOn_id, ?_⟩
  refine (contMDiffOn_const (c := modelForm F)).congr fun y hy ↦ ?_
  ext v w
  change ContinuousLinearMap.inCoordinates F V (F →L[ℝ] ℝ) (fun x ↦ V x →L[ℝ] ℝ) x₀ y x₀ y
    (localForm (F := F) x₀ y) v w = inner ℝ v w
  rw [inCoordinates_apply_eq₂ (E₃ := fun _ ↦ ℝ) hy hy (Set.mem_univ _), localForm_apply]
  have h : ∀ v, (trivializationAt F V x₀).continuousLinearMapAt ℝ y
      ((trivializationAt F V x₀).symm y v) = v := fun v ↦ by
    have h1 := ((trivializationAt F V x₀).continuousLinearEquivAt ℝ y hy).apply_symm_apply v
    rwa [(trivializationAt F V x₀).coe_continuousLinearEquivAt_eq hy,
      (trivializationAt F V x₀).symm_continuousLinearEquivAt_eq hy,
      (trivializationAt F V x₀).symmL_apply hy] at h1
  rw [h, h]
  simp

omit [∀ b, IsTopologicalAddGroup (V b)] [∀ b, ContinuousSMul ℝ (V b)] in
/-- A positive definite form on a fibre has bounded unit ball. -/
theorem isVonNBounded_of_pos [FiniteDimensional ℝ F] {x : B} (φ : V x →L[ℝ] V x →L[ℝ] ℝ)
    (hpos : ∀ v, v ≠ 0 → 0 < φ v v) : Bornology.IsVonNBounded ℝ {v : V x | φ v v < 1} := by
  let A : V x ≃L[ℝ] F :=
    (trivializationAt F V x).continuousLinearEquivAt ℝ x (mem_baseSet_trivializationAt F V x)
  let ψ : F → ℝ := fun w ↦ φ (A.symm w) (A.symm w)
  have hψc : Continuous ψ := by
    let χ : F →L[ℝ] F →L[ℝ] ℝ :=
      (ContinuousLinearMap.precomp ℝ (A.symm : F →L[ℝ] V x)).comp (φ.comp (A.symm : F →L[ℝ] V x))
    exact χ.continuous.clm_apply continuous_id
  have hψ : ∀ v, v ≠ 0 → 0 < ψ v := fun v hv ↦ hpos _ fun h ↦ hv (A.symm.map_eq_zero_iff.1 h)
  have hhom : ∀ (a : ℝ) v, ψ (a • v) = a * (a * ψ v) := fun a v ↦ by
    change φ (A.symm (a • v)) (A.symm (a • v)) = _
    rw [map_smul, map_smul, map_smul]; rfl
  suffices h : Bornology.IsVonNBounded ℝ {v : F | ψ v < 1} by
    refine (h.image (A.symm : F →L[ℝ] V x)).subset ?_
    intro v hv
    refine ⟨A v, ?_, A.symm_apply_apply v⟩
    change φ (A.symm (A v)) (A.symm (A v)) < 1
    rw [A.symm_apply_apply]; exact hv
  rw [NormedSpace.isVonNBounded_iff]
  let K := Metric.sphere (0 : F) 1
  have hK0 : ∀ w ∈ K, w ≠ 0 := fun w hw h ↦ by simp [K, h] at hw
  obtain ⟨c, hc, hcK⟩ : ∃ c > 0, ∀ w ∈ K, c ≤ ψ w := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun w hw ↦ by rw [h] at hw; exact hw.elim⟩
    · obtain ⟨w₀, hw₀, hmin⟩ := (isCompact_sphere (0 : F) 1).exists_isMinOn h hψc.continuousOn
      exact ⟨ψ w₀, hψ _ (hK0 _ hw₀), fun w hw ↦ hmin hw⟩
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨√(1 / c), fun v hv ↦ ?_⟩
  rw [mem_closedBall_zero_iff]
  by_cases h0 : v = 0
  · rw [h0, norm_zero]; positivity
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have h1 := hcK (‖v‖⁻¹ • v) (by
    simp only [K, mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hn)
  rw [hhom] at h1
  have hv' : ψ v < 1 := hv
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hc]
  have h2 : ‖v‖ ^ 2 * c ≤ ψ v := by
    calc ‖v‖ ^ 2 * c ≤ ‖v‖ ^ 2 * (‖v‖⁻¹ * (‖v‖⁻¹ * ψ v)) := by gcongr
      _ = ψ v := by field_simp
  exact h2.trans hv'.le

/-- A smooth vector bundle over a `σ`-compact Hausdorff manifold has a smooth Riemannian metric. -/
theorem nonempty_contMDiffRiemannianMetric [FiniteDimensional ℝ EB] [IsManifold IB ∞ B] [T2Space B]
    [SigmaCompactSpace B] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V IB] :
    Nonempty (ContMDiffRiemannianMetric IB ∞ F V) := by
  let t : ∀ x : B, Set (V x →L[ℝ] V x →L[ℝ] ℝ) := fun x ↦
    {φ | (∀ v w, φ v w = φ w v) ∧ ∀ v, v ≠ 0 → 0 < φ v v}
  have hconv : ∀ x, Convex ℝ (t x) := by
    rintro x φ ⟨h1, h2⟩ ψ ⟨h3, h4⟩ a b ha hb hab
    refine ⟨fun v w ↦ ?_, fun v hv ↦ ?_⟩
    · change a * φ v w + b * ψ v w = a * φ w v + b * ψ w v
      rw [h1, h3]
    · change 0 < a * φ v v + b * ψ v v
      rcases ha.eq_or_lt with rfl | ha'
      · have : b = 1 := by linarith
        rw [this, zero_mul, one_mul, zero_add]; exact h4 v hv
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' (h2 v hv)) (mul_nonneg hb (h4 v hv).le)
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local IB (n := (⊤ : ℕ∞))
    (F_fiber := F →L[ℝ] F →L[ℝ] ℝ) (fun x ↦ V x →L[ℝ] V x →L[ℝ] ℝ) t hconv (fun x₀ ↦ by
      have hx₀ := mem_baseSet_trivializationAt F V x₀
      refine ⟨_, (trivializationAt F V x₀).open_baseSet.mem_nhds hx₀, localForm (F := F) x₀,
        contMDiffOn_localForm x₀, fun y hy ↦ ⟨fun v w ↦ ?_, fun v hv ↦ ?_⟩⟩
      · rw [localForm_apply, localForm_apply, real_inner_comm]
      · rw [localForm_apply]
        refine real_inner_self_pos.2 fun h ↦ hv ?_
        rw [← (trivializationAt F V x₀).coe_continuousLinearEquivAt_eq hy] at h
        exact ((trivializationAt F V x₀).continuousLinearEquivAt ℝ y hy).map_eq_zero_iff.1 h)
  exact ⟨{ inner := fun x ↦ s x
           symm := fun x v w ↦ (hs x).1 v w
           pos := fun x v hv ↦ (hs x).2 v hv
           isVonNBounded := fun x ↦ isVonNBounded_of_pos (F := F) _ (hs x).2
           contMDiff := s.contMDiff }⟩

end RiemannianExistence

/-- On a compact manifold there is a smooth Riemannian metric. -/
theorem nonempty_riemannianMetric (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] :
    Nonempty (RiemannianMetric n M) :=
  nonempty_contMDiffRiemannianMetric

section Comparison

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-! ### Two Finsler metrics on a compact manifold are comparable -/

/-- The trivialization of the tangent bundle around `x₀`. -/
abbrev tangentTriv (x₀ : M) : Trivialization (EuclideanSpace ℝ (Fin n))
    (Bundle.TotalSpace.proj : TangentBundle (𝓡 n) M → M) :=
  trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n)) x₀

theorem FinslerMetric.norm_zero (F : FinslerMetric n M) (x : M) : F.norm x 0 = 0 := by
  have h := F.homogeneous x 0 0
  simpa using h

/-- The norm of a Finsler metric in a trivialization is continuous off zero. -/
theorem FinslerMetric.continuousAt_triv (F : FinslerMetric n M) (x₀ : M)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) :
    ContinuousAt (fun z : M × EuclideanSpace ℝ (Fin n) ↦
      F.norm z.1 ((tangentTriv x₀).symmL ℝ z.1 z.2)) (x₀, w) := by
  let e := tangentTriv (n := n) x₀
  have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt _ _ x₀
  have h1 : ContinuousAt e.toOpenPartialHomeomorph.symm (x₀, w) :=
    e.toOpenPartialHomeomorph.symm.continuousAt (e.mem_target.2 hx₀)
  have hval : ∀ z : M × EuclideanSpace ℝ (Fin n), z.1 ∈ e.baseSet →
      e.toOpenPartialHomeomorph.symm z =
        (⟨z.1, e.symmL ℝ z.1 z.2⟩ : TangentBundle (𝓡 n) M) := fun z hz ↦ by
    rw [e.symmL_apply hz, e.mk_symm hz]
  have hne : e.symmL ℝ x₀ w ≠ 0 := fun h ↦ hw (by
    have h2 := (e.continuousLinearEquivAt ℝ x₀ hx₀).apply_symm_apply w
    have h3 : (e.continuousLinearEquivAt ℝ x₀ hx₀).symm w = e.symmL ℝ x₀ w :=
      congrFun (e.symm_continuousLinearEquivAt_eq hx₀) w
    rw [h3, h, map_zero] at h2
    exact h2.symm)
  have hopen : IsOpen {p : TangentBundle (𝓡 n) M | p.2 ≠ 0} := by
    have hc : IsClosed {p : TangentBundle (𝓡 n) M | p.2 = 0} := by
      refine isClosed_iff_frequently.2 fun p hp ↦ ?_
      by_contra hne'
      let e' := tangentTriv (n := n) p.1
      have hp1 : p.1 ∈ e'.baseSet := mem_baseSet_trivializationAt _ _ p.1
      have hps : p ∈ e'.source := e'.mem_source.2 hp1
      have h4 : (e' p).2 ≠ 0 := fun h ↦ hne' (by
        have h5 := e'.symm_proj_apply p hp1
        rw [h] at h5
        exact h5.symm.trans ((e'.symmL_apply (R := ℝ) hp1 0).symm.trans (map_zero _)))
      have h5 : ∀ᶠ q in 𝓝 p, q ∈ e'.source ∧ (e' q).2 ≠ 0 :=
        Filter.Eventually.and (e'.open_source.mem_nhds hps)
          ((continuous_snd.continuousAt.comp (e'.continuousOn.continuousAt
            (e'.open_source.mem_nhds hps))).eventually_ne h4)
      obtain ⟨q, hq0, hqs, hq⟩ := (hp.and_eventually h5).exists
      refine hq ?_
      have h6 := e'.apply_eq_prod_continuousLinearEquivAt ℝ q.1 (e'.mem_source.1 hqs) q.2
      change (e' ⟨q.1, q.2⟩).2 = 0
      rw [h6, show q.2 = 0 from hq0, map_zero]
    exact hc.isOpen_compl
  have h2 : ContinuousAt (fun p : TangentBundle (𝓡 n) M ↦ F.norm p.1 p.2)
      (e.toOpenPartialHomeomorph.symm (x₀, w)) := by
    refine F.smooth_off_zero.continuousOn.continuousAt (hopen.mem_nhds ?_)
    rw [hval _ hx₀]; exact hne
  have h3 := h2.comp h1
  refine h3.congr ?_
  have hb : ∀ᶠ z : M × EuclideanSpace ℝ (Fin n) in 𝓝 (x₀, w), z.1 ∈ e.baseSet :=
    continuous_fst.continuousAt.eventually_mem (e.open_baseSet.mem_nhds hx₀)
  filter_upwards [hb] with z hz
  change F.norm _ _ = _
  rw [hval z hz]

/-- On a compact manifold one Finsler metric is at most a multiple of another one. -/
theorem FinslerMetric.exists_le_mul [CompactSpace M] (F G : FinslerMetric n M) :
    ∃ L > (0 : ℝ), ∀ (x : M) (v : TangentSpace (𝓡 n) x), F.norm x v ≤ L * G.norm x v := by
  have hloc : ∀ x₀ : M, ∃ B : ℝ, ∀ᶠ x in 𝓝 x₀, ∀ v : TangentSpace (𝓡 n) x,
      F.norm x v ≤ B * G.norm x v := by
    intro x₀
    let e := tangentTriv (n := n) x₀
    have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt _ _ x₀
    have hinj : ∀ x ∈ e.baseSet, ∀ w, w ≠ 0 → e.symmL ℝ x w ≠ 0 := fun x hx w hw h ↦ hw (by
      have h2 := (e.continuousLinearEquivAt ℝ x hx).apply_symm_apply w
      have h3 : (e.continuousLinearEquivAt ℝ x hx).symm w = e.symmL ℝ x w :=
        congrFun (e.symm_continuousLinearEquivAt_eq hx) w
      rw [h3, h, map_zero] at h2
      exact h2.symm)
    let φ : M × EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦
      F.norm z.1 (e.symmL ℝ z.1 z.2) / G.norm z.1 (e.symmL ℝ z.1 z.2)
    have hφ : ∀ w, w ≠ 0 → ContinuousAt φ (x₀, w) := fun w hw ↦
      (F.continuousAt_triv x₀ hw).div (G.continuousAt_triv x₀ hw) (G.pos _ _ (hinj _ hx₀ w hw)).ne'
    let K := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
    have hK : IsCompact K := isCompact_sphere _ _
    have hK0 : ∀ w ∈ K, w ≠ 0 := fun w hw h ↦ by simp [K, h] at hw
    have hcont : ContinuousOn (fun w ↦ φ (x₀, w)) K := fun w hw ↦
      ((hφ w (hK0 w hw)).comp (Continuous.prodMk_right x₀).continuousAt).continuousWithinAt
    obtain ⟨B₀, hB₀⟩ := (hK.image_of_continuousOn hcont).bddAbove
    refine ⟨B₀ + 1, ?_⟩
    have h1 : ∀ᶠ x in 𝓝 x₀, ∀ w ∈ K, φ (x, w) < B₀ + 1 :=
      hK.eventually_forall_of_forall_eventually fun w hw ↦
        (hφ w (hK0 w hw)).eventually_lt continuousAt_const
          (lt_of_le_of_lt (hB₀ ⟨w, hw, rfl⟩) (lt_add_one _))
    filter_upwards [h1, e.open_baseSet.mem_nhds hx₀] with x hx hxe v
    by_cases hv : v = 0
    · rw [hv, F.norm_zero, G.norm_zero, mul_zero]
    let w := e.continuousLinearEquivAt ℝ x hxe v
    have hw : w ≠ 0 := fun h ↦ hv ((e.continuousLinearEquivAt ℝ x hxe).map_eq_zero_iff.1 h)
    have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    have hu : ‖w‖⁻¹ • w ∈ K := by
      simp only [K, mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hwn
    have hsv : e.symmL ℝ x (‖w‖⁻¹ • w) = ‖w‖⁻¹ • v := by
      rw [map_smul]
      congr 1
      have h3 : (e.continuousLinearEquivAt ℝ x hxe).symm w = e.symmL ℝ x w :=
        congrFun (e.symm_continuousLinearEquivAt_eq hxe) w
      rw [← h3]
      exact (e.continuousLinearEquivAt ℝ x hxe).symm_apply_apply v
    have h4 := hx _ hu
    change F.norm x (e.symmL ℝ x (‖w‖⁻¹ • w)) / G.norm x (e.symmL ℝ x (‖w‖⁻¹ • w)) < _ at h4
    have hpos : 0 < |‖w‖⁻¹| := abs_pos.2 (inv_ne_zero hwn)
    rw [hsv, F.homogeneous, G.homogeneous, mul_div_mul_left _ _ hpos.ne',
      div_lt_iff₀ (G.pos x v hv)] at h4
    exact h4.le
  choose B hB using hloc
  obtain ⟨T, hT⟩ := isCompact_univ.elim_nhds_subcover
    (fun x₀ ↦ {x | ∀ v : TangentSpace (𝓡 n) x, F.norm x v ≤ B x₀ * G.norm x v}) (fun x₀ _ ↦ hB x₀)
  refine ⟨∑ x₀ ∈ T, |B x₀| + 1, by positivity, fun x v ↦ ?_⟩
  obtain ⟨x₀, hx₀, hx⟩ := Set.mem_iUnion₂.1 (hT.2 (Set.mem_univ x))
  have hG : 0 ≤ G.norm x v := by
    by_cases hv : v = 0
    · rw [hv, G.norm_zero]
    · exact (G.pos x v hv).le
  refine (hx v).trans (mul_le_mul_of_nonneg_right ?_ hG)
  have := Finset.single_le_sum (f := fun x₀ ↦ |B x₀|) (fun _ _ ↦ abs_nonneg _) hx₀
  exact (le_abs_self _).trans (this.trans (by linarith))

theorem FinslerMetric.dist_le_mul {F G : FinslerMetric n M} {L : ℝ} (hL : 0 < L)
    (h : ∀ (x : M) (v : TangentSpace (𝓡 n) x), F.norm x v ≤ L * G.norm x v) (x y : M) :
    F.dist x y ≤ ENNReal.ofReal L * G.dist x y := by
  have hL' : ENNReal.ofReal L ≠ 0 := (ENNReal.ofReal_pos.2 hL).ne'
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (.inl hL') (.inl ENNReal.ofReal_ne_top)]
  refine le_of_forall_gt fun r hr ↦ ?_
  obtain ⟨γ, h0, h1, hγ, hlen⟩ := G.exists_len_lt hr
  refine lt_of_le_of_lt ?_ hlen
  rw [ENNReal.div_le_iff_le_mul (.inl hL') (.inl ENNReal.ofReal_ne_top), mul_comm]
  refine (F.dist_le_len hγ h0 h1 zero_le_one).trans ?_
  rw [F.len_eq, G.len_eq, ← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine MeasureTheory.lintegral_mono fun t ↦ ?_
  rw [← ENNReal.ofReal_mul hL.le]
  exact ENNReal.ofReal_le_ofReal (h _ _)

theorem FinslerMetric.energy_le_mul {F G : FinslerMetric n M} {L : ℝ} (hL : 0 < L)
    (h : ∀ (x : M) (v : TangentSpace (𝓡 n) x), F.norm x v ≤ L * G.norm x v)
    (γ : C(ParamCircle, M)) : F.energy γ ≤ ENNReal.ofReal L ^ 2 * G.energy γ := by
  refine iSup_le fun N ↦ iSup_le fun t ↦ iSup_le fun ht ↦ iSup_le fun ht' ↦ ?_
  have h1 : ∑ j ∈ Finset.range N, G.dist (γ (t j : ParamCircle)) (γ (t (j + 1) : ParamCircle)) ^ 2 /
      ENNReal.ofReal (t (j + 1) - t j) ≤ G.energy γ :=
    le_iSup_of_le N (le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le ht' le_rfl)))
  refine le_trans ?_ (mul_le_mul_right h1 _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← mul_div_assoc, ← mul_pow]
  gcongr
  exact FinslerMetric.dist_le_mul hL h _ _

/-! ### Lemma 3.2 -/

/-- **Lemma 3.2** for one Riemannian metric `g` for which the printed theorem holds. -/
theorem lemma_3_2_of_metric [CompactSpace M] (F : FinslerMetric n M) (g : RiemannianMetric n M)
    (hg : F.GromovSurjectivity g) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : Type) [Field k] (j : ℕ),
      Function.Surjective (relHomologyMap k
        (Set.empty_subset (F.sublevel (ENNReal.ofReal (C * (j + 1)))))
        (Set.empty_subset (Set.univ : Set F.LoopSpace)) subset_rfl (Set.subset_univ _) j) := by
  obtain ⟨κ, hκ, H⟩ := hg
  obtain ⟨L, hL, hle⟩ := F.exists_le_mul (FinslerMetric.ofRiemannian g)
  have h2κ : 0 < √(2 * κ) := Real.sqrt_pos.2 (by linarith)
  refine ⟨L * √(2 * κ), mul_pos hL h2κ, fun k _ j ↦ ?_⟩
  rw [surjective_iff_fills]
  -- the sublevel of the `g`-energy lies in the sublevel of the `F`-energy
  have hsub : {γ : F.LoopSpace | (FinslerMetric.ofRiemannian g).energy γ.1 ≤
      ENNReal.ofReal (2 * (κ * (j : ℝ) ^ 2))} ⊆
        F.sublevel (ENNReal.ofReal (L * √(2 * κ) * (j + 1))) := by
    intro γ hγ
    change F.energy γ.1 < _
    refine (FinslerMetric.energy_le_mul hL hle γ.1).trans_lt ?_
    refine (mul_le_mul_right hγ _).trans_lt ?_
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    rw [← ENNReal.ofReal_pow hL.le, ← ENNReal.ofReal_mul (sq_nonneg L),
      ← ENNReal.ofReal_pow (by positivity)]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    have hsq : √(2 * κ) ^ 2 = 2 * κ := Real.sq_sqrt (by linarith)
    have h1 : (L * √(2 * κ) * (j + 1)) ^ 2 = L ^ 2 * (2 * κ) * ((j : ℝ) + 1) ^ 2 := by
      rw [mul_pow, mul_pow, hsq]
    rw [h1]
    have h2 : 0 < L ^ 2 * (2 * κ) := by positivity
    nlinarith
  refine fills_of_prime_fields ?_ (fun p hp ↦ ?_) k
  · exact ((surjective_iff_fills ℚ _ j).1
      (H ℚ (.inr ⟨RingEquiv.refl ℚ⟩) j j le_rfl)).mono hsub
  · exact ((surjective_iff_fills (ZMod p) _ j).1
      (H (ZMod p) (.inl ⟨p, hp.out, ⟨RingEquiv.refl _⟩⟩) j j le_rfl)).mono hsub

/-- **Lemma 3.2** from the printed theorem of Gromov: `H_j(X_{C(j+1)}; k) → H_j(Λ; k)` is onto in
every degree and over every field. The theorem is used for one smooth Riemannian metric, which
exists. -/
theorem lemma_3_2_of_gromov [T2Space M] [CompactSpace M] [SimplyConnectedSpace M]
    (F : FinslerMetric n M)
    (hG : ∀ g : RiemannianMetric n M, F.GromovSurjectivity g) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : Type) [Field k] (j : ℕ),
      Function.Surjective (relHomologyMap k
        (Set.empty_subset (F.sublevel (ENNReal.ofReal (C * (j + 1)))))
        (Set.empty_subset (Set.univ : Set F.LoopSpace)) subset_rfl (Set.subset_univ _) j) := by
  obtain ⟨g⟩ := nonempty_riemannianMetric n M
  exact lemma_3_2_of_metric F g (hG g)

end Comparison

/-- **Lemma 3.2** in the form of `Statements.lean`, from the printed theorem of Gromov. -/
theorem lemma_3_2_of_printed (hP : PrintedGromov) {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [SimplyConnectedSpace M] (F : FinslerMetric n M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : Type) [Field k] (j : ℕ),
      Function.Surjective (relHomologyMap k
        (Set.empty_subset (F.sublevel (ENNReal.ofReal (C * (j + 1)))))
        (Set.empty_subset (Set.univ : Set F.LoopSpace)) subset_rfl (Set.subset_univ _) j) :=
  lemma_3_2_of_gromov F (hP n M F)

end RecipLen
