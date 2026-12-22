-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.FixedSet.Frames
public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.Algebra.ConstMulAction

/-!
A free action of a finite group of isometries of the parameter circle on a manifold has an
equivariant map to the space of round circles.
-/

@[expose] public section

open scoped Topology unitInterval

noncomputable section

namespace RecipLen

open RoundCircles

/-- The inner product of the Hilbert space. -/
local notation "⟪" x ", " y "⟫" => inner ℝ (x : Hilb) (y : Hilb)

variable {G : Subgroup circleIsometries} {A : Type} [TopologicalSpace A] [MulAction G A] {ι : Type}

/-- The circle in the coordinate plane with the number `n`. -/
def planeCircle (n : ℕ) : RoundCircles :=
  ofFrame (unitVec (2 * n)) (unitVec (2 * n + 1))
    ⟨orthonormal_unitVec.1 _, orthonormal_unitVec.1 _, orthonormal_unitVec.2 (by omega)⟩

/-- Points of circles in different coordinate planes are orthogonal. -/
theorem inner_planeCircle {m n : ℕ} (h : m ≠ n) (g g' : circleIsometries) (t t' : ParamCircle) :
    ⟪(g • planeCircle m).1 t, (g' • planeCircle n).1 t'⟫ = 0 := by
  change ⟪cosC (app g⁻¹ t) • unitVec (2 * m) + sinC (app g⁻¹ t) • unitVec (2 * m + 1),
    cosC (app g'⁻¹ t') • unitVec (2 * n) + sinC (app g'⁻¹ t') • unitVec (2 * n + 1)⟫ = 0
  have h0 : ∀ {i j : ℕ}, i ≠ j → ⟪unitVec i, unitVec j⟫ = 0 := fun hij ↦ orthonormal_unitVec.2 hij
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [h0 (by omega), h0 (by omega), h0 (by omega), h0 (by omega)]
  simp

section Sum

variable [Finite G] (lam : PartitionOfUnity ι A) (num : ι → ℕ)

/-- The weight of the circle `g • planeCircle (num i)` at the point `y`. -/
def weight (g : G) (i : ι) (y : A) : ℝ := √(lam i (g⁻¹ • y) / Nat.card G)

/-- The sum of the points with the parameter `t` on all circles, with their weights. -/
def sumAt (t : ParamCircle) (y : A) : Hilb :=
  letI := Fintype.ofFinite G
  ∑ g : G, ∑ᶠ i, weight lam g i y • (g.1 • planeCircle (num i)).1 t

theorem continuous_sumAt [ContinuousConstSMul G A] (t : ParamCircle) :
    Continuous (sumAt (G := G) lam num t) := by
  let := Fintype.ofFinite G
  refine continuous_finsetSum _ fun g _ ↦ continuous_finsum (fun i ↦ ?_) ?_
  · have h : Continuous fun y : A ↦ lam i (g⁻¹ • y) :=
      (lam i).continuous.comp (continuous_const_smul g⁻¹)
    exact ((h.div_const _).sqrt).smul continuous_const
  · refine (lam.locallyFinite.preimage_continuous (continuous_const_smul g⁻¹)).subset fun i y hy ↦ ?_
    intro h
    have h' : lam i (g⁻¹ • y) = 0 := h
    exact hy (by simp [weight, h'])

/-- At one point the sums are finite, over one set of indices. -/
theorem exists_finset (y : A) : ∃ s : Finset ι, (∀ (g : G) (i : ι), i ∉ s → lam i (g⁻¹ • y) = 0) ∧
    (∀ t, sumAt (G := G) lam num t y = letI := Fintype.ofFinite G
      ∑ κ ∈ (Finset.univ : Finset G) ×ˢ s, weight lam κ.1 κ.2 y • (κ.1.1 • planeCircle (num κ.2)).1 t) ∧
    ∀ g : G, ∑ i ∈ s, lam i (g⁻¹ • y) = 1 := by
  classical
  let := Fintype.ofFinite G
  let s : Finset ι := Finset.univ.biUnion fun g : G ↦ lam.finsupport (g⁻¹ • y)
  have hs : ∀ (g : G) (i : ι), i ∉ s → lam i (g⁻¹ • y) = 0 := by
    intro g i hi
    by_contra h
    exact hi (Finset.mem_biUnion.2 ⟨g, Finset.mem_univ _, (lam.mem_finsupport _).2 h⟩)
  refine ⟨s, hs, fun t ↦ ?_, fun g ↦ ?_⟩
  · rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun g _ ↦ finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_
    by_contra h
    exact hi (by simp [weight, hs g i h])
  · refine Eq.trans ?_ (lam.sum_eq_one (Set.mem_univ (g⁻¹ • y)))
    refine (finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_).symm
    by_contra h
    exact hi (hs g i h)

/-- The inner product of two sums, when the supports of the translates of one function are
disjoint. -/
theorem inner_sumAt (hnum : Function.Injective num)
    (hdis : ∀ (i : ι) (g g' : G) (y : A), lam i (g⁻¹ • y) ≠ 0 → lam i (g'⁻¹ • y) ≠ 0 → g = g')
    (t t' : ParamCircle) (θ : ℝ) (hθ : ∀ e : RoundCircles, ⟪e.1 t, e.1 t'⟫ = θ) (y : A) :
    ⟪sumAt (G := G) lam num t y, sumAt (G := G) lam num t' y⟫ = θ := by
  classical
  let := Fintype.ofFinite G
  obtain ⟨s, -, h2, h3⟩ := exists_finset (G := G) lam num y
  rw [h2 t, h2 t', sum_inner]
  have hcard : (Nat.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have key : ∀ κ ∈ (Finset.univ : Finset G) ×ˢ s, ⟪weight lam κ.1 κ.2 y • (κ.1.1 • planeCircle (num κ.2)).1 t,
      ∑ κ' ∈ (Finset.univ : Finset G) ×ˢ s, weight lam κ'.1 κ'.2 y • (κ'.1.1 • planeCircle (num κ'.2)).1 t'⟫ =
      lam κ.2 (κ.1⁻¹ • y) / Nat.card G * θ := by
    intro κ hκ
    rw [inner_sum, Finset.sum_eq_single κ]
    · rw [real_inner_smul_left, real_inner_smul_right, hθ, ← mul_assoc]
      congr 1
      exact Real.mul_self_sqrt (div_nonneg (lam.nonneg _ _) (Nat.cast_nonneg _))
    · rintro ⟨g', i'⟩ - hne
      obtain ⟨g, i⟩ := κ
      rw [real_inner_smul_left, real_inner_smul_right]
      by_cases hi : i = i'
      · subst hi
        by_cases h0 : lam i (g⁻¹ • y) = 0
        · simp [weight, h0]
        by_cases h1 : lam i (g'⁻¹ • y) = 0
        · simp [weight, h1]
        exact absurd (by rw [hdis i g g' y h0 h1]) hne
      · rw [inner_planeCircle fun h ↦ hi (hnum h)]
        simp
    · exact fun h ↦ absurd hκ h
  rw [Finset.sum_congr rfl key, ← Finset.sum_mul, Finset.sum_product]
  have h4 : ∀ g : G, ∑ i ∈ s, lam i (g⁻¹ • y) / Nat.card G = 1 / Nat.card G := fun g ↦ by
    rw [← Finset.sum_div, h3 g]
  rw [Finset.sum_congr rfl fun g _ ↦ h4 g, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    nsmul_eq_mul, mul_one_div_cancel hcard, one_mul]

/-- The sums move with the parameter. -/
theorem sumAt_smul (h : G) (t : ParamCircle) (y : A) :
    sumAt (G := G) lam num t (h • y) = sumAt (G := G) lam num (app h.1⁻¹ t) y := by
  let := Fintype.ofFinite G
  refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g ↦ finsum_congr fun i ↦ ?_
  have e1 : weight lam (h⁻¹ * g) i y = weight lam g i (h • y) := by
    unfold weight
    rw [mul_inv_rev, inv_inv, mul_smul]
  have e2 : app (h⁻¹ * g : G).1⁻¹ (app h.1⁻¹ t) = app g.1⁻¹ t := by
    rw [← app_mul]
    congr 1
    simp
  change _ = weight lam (h⁻¹ * g) i y • (planeCircle (num i)).1 (app (h⁻¹ * g : G).1⁻¹ (app h.1⁻¹ t))
  rw [e1, e2]
  rfl

/-- The sums are linear in the coordinates of the parameter. -/
theorem sumAt_eq (t : ParamCircle) (y : A) : sumAt (G := G) lam num t y =
    cosC t • sumAt (G := G) lam num ((0 : ℝ) : ParamCircle) y +
      sinC t • sumAt (G := G) lam num ((1 / 4 : ℝ) : ParamCircle) y := by
  let := Fintype.ofFinite G
  obtain ⟨s, -, h2, -⟩ := exists_finset (G := G) lam num y
  rw [h2, h2, h2, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [val_eq (κ.1.1 • planeCircle (num κ.2)) t]
  change _ = cosC t • weight lam κ.1 κ.2 y • fst (κ.1.1 • planeCircle (num κ.2)) +
    sinC t • weight lam κ.1 κ.2 y • snd (κ.1.1 • planeCircle (num κ.2))
  module

end Sum

/-- **A free action of a finite group `G` on a Hausdorff, second countable, locally compact space has
an equivariant map to the space of round circles.** -/
theorem exists_equivariant [Finite G] [T2Space A] [SecondCountableTopology A]
    [LocallyCompactSpace A] [ContinuousConstSMul G A]
    (hfree : ∀ (g : G) (y : A), g • y = y → g = 1) :
    ∃ f : C(A, RoundCircles), ∀ (g : G) (y : A), f (g • y) = g.1 • f y := by
  choose U hU hdis using ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self (T := A) G
  obtain ⟨S, hS, hcov⟩ := TopologicalSpace.countable_cover_nhds
    fun y ↦ interior_mem_nhds.2 (hU y)
  have hSc : Countable S := hS.to_subtype
  obtain ⟨num, hnum⟩ := exists_injective_nat S
  obtain ⟨lam, hlam⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : S ↦ interior (U i)) (fun _ ↦ isOpen_interior) (by
      rw [← hcov, Set.biUnion_eq_iUnion])
  have hin : ∀ (i : S) (y : A), lam i y ≠ 0 → y ∈ U i := fun i y h ↦
    interior_subset (hlam i (subset_closure h))
  have hd : ∀ (i : S) (g g' : G) (y : A), lam i (g⁻¹ • y) ≠ 0 → lam i (g'⁻¹ • y) ≠ 0 → g = g' := by
    intro i g g' y h h'
    have h1 := hfree (g'⁻¹ * g) i (hdis i _ ⟨g'⁻¹ • y, ⟨g⁻¹ • y, hin i _ h, by
      dsimp only
      rw [mul_smul, smul_inv_smul]⟩, hin i _ h'⟩)
    exact (inv_mul_eq_one.1 h1).symm
  have hnorm : ∀ (e : RoundCircles) (t : ParamCircle), ‖e.1 t‖ = 1 := fun e t ↦ by
    rw [val_eq]
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective t
    exact norm_comb_eq_one (isFrame e).1.1 (isFrame e).1.2.1 (isFrame e).1.2.2
      (Real.cos_sq_add_sin_sq (2 * Real.pi * x))
  have hone : ∀ (t : ParamCircle) (y : A), ‖sumAt (G := G) lam num t y‖ = 1 := fun t y ↦ by
    have h := inner_sumAt (G := G) lam num hnum hd t t 1
      (fun e ↦ by rw [real_inner_self_eq_norm_sq, hnorm, one_pow]) y
    rw [real_inner_self_eq_norm_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  have hfr : ∀ y, IsFrame (sumAt (G := G) lam num ((0 : ℝ) : ParamCircle) y)
      (sumAt (G := G) lam num ((1 / 4 : ℝ) : ParamCircle) y) := fun y ↦
    ⟨hone _ y, hone _ y, inner_sumAt (G := G) lam num hnum hd _ _ 0 (fun e ↦ (isFrame e).1.2.2) y⟩
  refine ⟨⟨fun y ↦ ofFrame _ _ (hfr y), continuous_ofFrame (continuous_sumAt lam num _)
    (continuous_sumAt lam num _) _⟩, fun g y ↦ Subtype.ext (ContinuousMap.ext fun t ↦ ?_)⟩
  exact ((sumAt_eq lam num t (g • y)).symm.trans (sumAt_smul lam num g t y)).trans
    (sumAt_eq lam num _ y)

end RecipLen
