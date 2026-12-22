-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Odd.Real
public import RecipLen.Odd.Base
public import RecipLen.Odd.Ordinary
public import RecipLen.Odd.Crossing
public import RecipLen.Odd.Fixed

/-!
The geometric properties of the level system of the real loop space.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal
open GeodesicReciprocal

noncomputable section

namespace RecipLen

namespace Odd

/-! ### Comparison of linear maps and duals -/

section Comparison

variable {k V W V' W' : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W'] {i : V →ₗ[k] W} {i' : V' →ₗ[k] W'}
  {t : V →ₗ[k] V'} {t' : W →ₗ[k] W'}

theorem surjective_of_square (ht : Function.Bijective t) (ht' : Function.Bijective t')
    (h : ∀ x, t' (i x) = i' (t x)) (hi : Function.Surjective i') : Function.Surjective i := by
  intro y
  obtain ⟨x', hx'⟩ := hi (t' y)
  obtain ⟨x, rfl⟩ := ht.2 x'
  exact ⟨x, ht'.1 ((h x).trans hx')⟩

theorem injective_of_square (ht : Function.Bijective t) (h : ∀ x, t' (i x) = i' (t x))
    (hi : Function.Injective i') : Function.Injective i := fun x y hxy ↦
  ht.1 (hi (by rw [← h, ← h, hxy]))

theorem finrank_ker_of_square (ht : Function.Bijective t) (ht' : Function.Bijective t')
    (h : ∀ x, t' (i x) = i' (t x)) :
    Module.finrank k (LinearMap.ker i) = Module.finrank k (LinearMap.ker i') := by
  have h1 : (LinearMap.ker i).map (LinearEquiv.ofBijective t ht : V →ₗ[k] V') =
      LinearMap.ker i' := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change i' (t x) = 0
      rw [← h, LinearMap.mem_ker.1 hx, map_zero]
    · intro hy
      obtain ⟨x, rfl⟩ := ht.2 y
      exact ⟨x, ht'.1 (by rw [h, LinearMap.mem_ker.1 hy, map_zero]), rfl⟩
  rw [← h1]
  exact ((LinearEquiv.ofBijective t ht).submoduleMap (LinearMap.ker i)).finrank_eq

/-- Duality over a field: the cokernel of the dual map has the dimension of the kernel. -/
theorem finrank_quotient_range_dualMap [Module.Finite k V] (f : V →ₗ[k] W) :
    Module.finrank k (Module.Dual k V ⧸ LinearMap.range f.dualMap) =
      Module.finrank k (LinearMap.ker f) := by
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    (Subspace.quotAnnihilatorEquiv (LinearMap.ker f)).finrank_eq, Subspace.dual_finrank_eq]

theorem dualMap_bijective {f : V →ₗ[k] W} (hf : Function.Bijective f) :
    Function.Bijective f.dualMap :=
  ⟨LinearMap.dualMap_injective_of_surjective hf.2, LinearMap.dualMap_surjective_of_injective hf.1⟩

end Comparison

end Odd

namespace FinslerMetric

open RecipLen.Odd

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {F : FinslerMetric n M} {k : Type} [Field k]

/-! ### From ordinary homology to the cohomology of `E × X_a` -/

section Transport

variable (hE : ContractibleSpace RoundCircles) (hom : HomotopyInvariance k)

/-- The projection `H_j(E × X_a, E × M) → H_j(X_a, M)`. -/
def levelBase (F : FinslerMetric n M) (k : Type) [Field k] (a : Level) (j : ℕ) :
    borelHomology ⊥ k (F.levelPair a).le j →ₗ[k] F.levelHomology k a.2 j :=
  toBaseHomology k (F.levelPair a).le j

/-- The map `H_j(E × X_a, E × M) → H_j(E × X_b, E × M)`. -/
def levelUp (F : FinslerMetric n M) (k : Type) [Field k] {a b : Level} (h : a ≤ b) (j : ℕ) :
    borelHomology ⊥ k (F.levelPair a).le j →ₗ[k] borelHomology ⊥ k (F.levelPair b).le j :=
  relHomologyMap k _ _ (Borel.above_mono ⊥ subset_rfl) (Borel.above_mono ⊥ (F.sublevel_mono h)) j

theorem levelBase_levelUp {a b : Level} (h : a ≤ b) (j : ℕ)
    (x : borelHomology ⊥ k (F.levelPair a).le j) :
    F.levelBase k b j (F.levelUp k h j x) = F.levelMap k a.2 h j (F.levelBase k a j x) :=
  toBaseHomology_naturality k (F.levelPair a).le (F.levelPair b).le subset_rfl (F.sublevel_mono h) j x

/-- The restriction in the cohomology of `E × X_a`. -/
def levelRes (F : FinslerMetric n M) (k : Type) [Field k] {a b : Level} (h : a ≤ b) (j : ℕ) :
    (F.levelPair b).H ⊥ k j →ₗ[k] (F.levelPair a).H ⊥ k j :=
  InvPair.res ⊥ k j subset_rfl (F.sublevel_mono h)

theorem levelRes_eq {a b : Level} (h : a ≤ b) (j : ℕ) :
    F.levelRes k h j = (F.levelUp k h j).dualMap := rfl

include hE hom

theorem levelBase_bijective (a : Level) (j : ℕ) : Function.Bijective (F.levelBase k a j) :=
  toBaseHomology_bijective k hE hom _ j

theorem finite_levelUp (a : Level) (j : ℕ) (h : Module.Finite k (F.levelHomology k a.2 j)) :
    Module.Finite k (borelHomology ⊥ k (F.levelPair a).le j) :=
  Module.Finite.of_injective _ (levelBase_bijective hE hom a j).1

theorem finite_H (a : Level) (j : ℕ) (h : Module.Finite k (F.levelHomology k a.2 j)) :
    Module.Finite k ((F.levelPair a).H ⊥ k j) := by
  have := finite_levelUp hE hom a j h
  infer_instance

theorem subsingleton_H (a : Level) (j : ℕ) (h : Subsingleton (F.levelHomology k a.2 j)) :
    Subsingleton ((F.levelPair a).H ⊥ k j) := by
  have h1 : ∀ x : borelHomology ⊥ k (F.levelPair a).le j, x = 0 := fun x ↦
    (levelBase_bijective hE hom a j).1 (Subsingleton.elim _ _)
  exact subsingleton_of_forall_eq 0 fun φ ↦ LinearMap.ext fun x ↦ by rw [h1 x, map_zero, map_zero]

theorem levelRes_bijective {a b : Level} (h : a ≤ b) (j : ℕ)
    (hb : Function.Bijective (F.levelMap k a.2 h j)) : Function.Bijective (F.levelRes k h j) := by
  rw [levelRes_eq]
  exact dualMap_bijective ⟨injective_of_square (levelBase_bijective hE hom a j)
    (levelBase_levelUp h j) hb.1, surjective_of_square (levelBase_bijective hE hom a j)
    (levelBase_bijective hE hom b j) (levelBase_levelUp h j) hb.2⟩

theorem levelRes_injective {a b : Level} (h : a ≤ b) (j : ℕ)
    (hb : Function.Surjective (F.levelMap k a.2 h j)) : Function.Injective (F.levelRes k h j) := by
  rw [levelRes_eq]
  exact LinearMap.dualMap_injective_of_surjective (surjective_of_square
    (levelBase_bijective hE hom a j) (levelBase_bijective hE hom b j) (levelBase_levelUp h j) hb)

/-- "By duality over `k`, the full codimension is the total kernel dimension." -/
theorem finrank_quotient_levelRes {a b : Level} (h : a ≤ b) (j : ℕ)
    (hf : Module.Finite k (F.levelHomology k a.2 j)) :
    Module.finrank k ((F.levelPair a).H ⊥ k j ⧸ LinearMap.range (F.levelRes k h j)) =
      Module.finrank k (LinearMap.ker (F.levelMap k a.2 h j)) := by
  have := finite_levelUp hE hom a j hf
  rw [levelRes_eq, finrank_quotient_range_dualMap]
  exact finrank_ker_of_square (levelBase_bijective hE hom a j) (levelBase_bijective hE hom b j)
    (levelBase_levelUp h j)

end Transport

/-! ### All properties together -/

/-- The level system of the real loop space has the properties used in Section 4. -/
theorem exists_geometry (hE : ContractibleSpace RoundCircles) (hom : HomotopyInvariance k)
    (hlen : F.LengthDeterminedByImage) (r : F.Representatives)
    (hconv : ReciprocalSumConverges (F.spectrum r)) (hG : F.GeometryAtFiniteCuts r k)
    {C D E : ℝ} (hD : 0 ≤ D) (hfill : FillingBound F k C D E) {p : ℕ}
    (hp : 0 < p)
    (K : CircleData p k F.LoopSpace)
    (hloc : F.CyclicLocalization p k) (hcross : F.CrossingPieces r p k) {ε : ℕ}
    (lift : ∀ j, j % 2 = ε % 2 → Function.Surjective
      ((F.levelPair Level.top).restr k j (bot_le : ⊥ ≤ circleT))) :
    ∃ (I : F.primeImages → ℕ → ℕ) (a0 : ℝ), Geometry (F.oddSystem (F.fixedRestriction hp K)) (F.spectrum r) n I
      (labelRankNat k r) ε C (D + 1) E a0 := by
  obtain ⟨I, ν, Δ, B, hν, hsupp, -⟩ := hG.index
  obtain ⟨a₀, ha₀, hsmall⟩ := hG.small
  obtain ⟨a0, ha0, ha0'⟩ : ∃ a0, IsRegular (F.spectrum r) a0 ∧ ENNReal.ofReal a0 ≤ a₀ := by
    have h1 : min a₀ 1 ≠ ⊤ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
    have h2 : 0 < (min a₀ 1).toReal := ENNReal.toReal_pos (lt_min ha₀ one_pos).ne' h1
    obtain ⟨z, h3, h4, h5⟩ := exists_regular r hconv le_rfl h2
    refine ⟨z, h5, ?_⟩
    calc ENNReal.ofReal z ≤ ENNReal.ofReal (min a₀ 1).toReal := ENNReal.ofReal_le_ofReal h4.le
      _ = min a₀ 1 := ENNReal.ofReal_toReal h1
      _ ≤ a₀ := min_le_left _ _
  have hreg : ∀ a, IsRegular (F.spectrum r) a → F.IsRegularCut (ENNReal.ofReal a) :=
    fun a ha ↦ isRegularCut_ofReal hlen r ha
  refine ⟨I, a0, ?_⟩
  exact
    { finite := fun a ha j ↦ finite_H hE hom (Level.real a ha.1) j ((hG.finite _ (hreg a ha)).1 j)
      vanish := fun a ha ↦ by
        obtain ⟨J, hJ⟩ := (hG.finite _ (hreg a ha)).2
        exact ⟨J + 1, fun j hj ↦ subsingleton_H hE hom (Level.real a ha.1) j (hJ j (by omega))⟩
      const := fun a b ha hab h j ↦ levelRes_bijective hE hom
        (Level.real_mono ha (ha.trans_le hab) hab) j
        (hG.constant _ _ _ _ (isRegularCut_Icc hlen r (ha.le.trans hab) h) j)
      start_regular := ha0
      start := fun j ↦ subsingleton_H hE hom (Level.real a0 ha0.1) j (hsmall _ _ ha0' j)
      localizes := fun a ha ↦ localizes_of_cyclic hp K hloc _ (hreg a ha)
      cross_trace := fun a b c h _ _ hY j ↦ by
        exact sig_crossing hlen r hconv K.cyclic hcross h hY j
      cross_hit := fun a b c h j hj ↦ by
        have h1 : ∃ j', (j' = j ∨ j' = j + 1) ∧
            edim k (relHomology k (F.sub_real h.le) j') ≠ 0 := by
          by_contra hcon
          push Not at hcon
          refine hj (levelRes_bijective hE hom (Level.real_mono h.left.1 h.right.1 h.le) j ?_)
          exact bijective_of_subsingleton k
            (F.constantLoops_subset (ENNReal.ofReal_pos.2 h.left.1)) (F.sub_real h.le) j
            (subsingleton_of_edim_eq_zero (hcon j (.inl rfl)))
            (subsingleton_of_edim_eq_zero (hcon (j + 1) (.inr rfl)))
        obtain ⟨j', hj', hne⟩ := h1
        rw [edim_crossing hlen r hconv hG h j'] at hne
        obtain ⟨q, hq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        obtain ⟨σ, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        obtain ⟨hm, hc⟩ := mem_labelsAt.1 hq
        have hwin : I q.1 q.2 ≤ j' ∧ j' ≤ I q.1 q.2 + ν q.1 q.2 := by
          by_contra hcon
          have := hsupp q.1 q.2 σ j' hm hcon
          exact hne (edim_eq_zero_of_subsingleton _ _)
        have := (hν q.1 q.2 hm).2
        exact ⟨q.1, q.2, hm, hc, by omega, by omega⟩
      lift := lift
      onto := fun a ha j hj ↦ levelRes_injective hE hom (Level.real a ha.1).le_top j
        ((hfill j _ _).1 ((ENNReal.ofReal_lt_ofReal_iff ha.1).2 hj))
      strip := fun a ha N ↦ by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_))
          (sum_finrank_ker_le hlen r hconv hG hD hfill ha N)
        exact finrank_quotient_levelRes hE hom (Level.real a ha.1).le_top j
          ((hG.finite _ (hreg a ha)).1 j) }

end FinslerMetric

end RecipLen
