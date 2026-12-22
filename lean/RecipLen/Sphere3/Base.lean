-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Sphere3.Cuts

/-!
The groups for the reversal at a regular cut: finiteness and the vanishing line, the number `T(a)`
of transient classes, and its behaviour under doubling.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal
open GeodesicReciprocal

noncomputable section

namespace RecipLen

theorem Coh.codim_congr {k : Type} [Field k] {L : Type} [Preorder L] (T : Coh k L)
    {a b c a' b' c' : L} (h : a ≤ b) (h' : b ≤ c) (g : a' ≤ b') (g' : b' ≤ c') (ha : a = a')
    (hb : b = b') (hc : c = c') (j : ℕ) : T.codim h h' j = T.codim g g' j := by
  subst ha hb hc
  rfl

theorem Coh.codim_eq_zero {k : Type} [Field k] {L : Type} [Preorder L] (T : Coh k L)
    {a b c : L} (h : a ≤ b) (h' : b ≤ c) {j : ℕ} (hz : Subsingleton (T.H h j)) :
    T.codim h h' j = 0 := by
  unfold Coh.codim
  rw [Module.finrank_zero_of_subsingleton, Nat.zero_sub]

namespace FinslerMetric

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {F : FinslerMetric 3 M}

variable (F) in
theorem halve_lev_zero : F.halve (F.lev 0) = F.lev 0 := by
  rw [halve_lev, zero_div]

variable (F) in
/-- `T(x)`: the number of independent classes for the reversal on `X_x` modulo `M` which do not
extend to the whole loop space. -/
def transient (x : ℝ) : ℕ :=
  ∑ᶠ j, F.reflectionGroups.R.codim (F.base_le x) (F.lev_le_whole x) j

namespace CutData

variable {r : F.Representatives} {C : ReflectionCalculus F.reflectionGroups} (hs : CutData r C)
  {I : F.primeImages → ℕ → ℕ} {Δ : F.primeImages → ℝ} {B : ℝ} {R : F.primeImages → ℕ}
include hs

theorem zero_small {x : ℝ} (hx : 0 < x) (h : ∀ c ∈ EventSet (F.spectrum r), x < c) (j : ℕ) :
    Subsingleton (F.reflectionGroups.E.H (F.base_le x) j) := by
  obtain ⟨a₀, ha₀, h0⟩ := hs.E_zero_base
  have h1 : 0 < min a₀ x := lt_min ha₀ hx
  exact F.reflectionGroups.E.subsingleton_total (F.base_le (min a₀ x))
    (F.lev_mono (min_le_right a₀ x)) j ((h0 _ h1 (min_le_left _ _)).2 j)
    (hs.E_zero_reg h1 (min_le_right a₀ x) (fun y hy ↦ ⟨h1.trans_le hy.1, fun hev ↦ absurd (h y hev)
      (not_lt.2 hy.2)⟩) j)

section Index

variable (hI : IndexData r I Δ B R)
include hI

/-- At a regular cut the groups for the reversal are finite, and they vanish above the line
`B x + 9`. -/
theorem base_R {x : ℝ} (hx : IsRegular (F.spectrum r) x) :
    ∀ j, Module.Finite (ZMod 2) (F.reflectionGroups.R.H (F.base_le x) j) ∧
      (B * x + 9 < j → Subsingleton (F.reflectionGroups.R.H (F.base_le x) j)) := by
  obtain ⟨a₀, ha₀, h0⟩ := hs.E_zero_base
  have hsmall : ∀ y, 0 < y → y ≤ a₀ → ∀ j, Subsingleton (F.reflectionGroups.R.H (F.base_le y) j) :=
    fun y hy hya j ↦ C.R_subsingleton _ j fun i _ ↦ (h0 y hy hya).2 i
  rcases le_total x a₀ with hxa | hxa
  · intro j
    have := hsmall x hx.1 hxa j
    exact ⟨inferInstance, fun _ ↦ this⟩
  · refine climb _ hs.hconv (h0 a₀ ha₀ le_rfl).1 (fun x ↦ ∀ j,
      Module.Finite (ZMod 2) (F.reflectionGroups.R.H (F.base_le x) j) ∧
      (B * x + 9 < j → Subsingleton (F.reflectionGroups.R.H (F.base_le x) j))) ?_ ?_ ?_ x hxa hx
    · intro j
      have := hsmall a₀ ha₀ le_rfl j
      exact ⟨inferInstance, fun _ ↦ this⟩
    · intro u v hu huv hreg ih j
      have hz := hs.R_zero_reg (ha₀.trans_le hu) huv hreg j
      refine ⟨F.reflectionGroups.R.finite_total (F.base_le u) (F.lev_mono huv) j (ih j).1
        inferInstance, fun hj ↦ F.reflectionGroups.R.subsingleton_total (F.base_le u)
          (F.lev_mono huv) j ((ih j).2 ?_) hz⟩
      have := mul_le_mul_of_nonneg_left huv hI.bound_nonneg
      linarith
    · intro u c v hu huc hcv _ hreg ih j
      have hcr := hs.cross_R hI (ha₀.trans_le hu) huc hcv hreg j
      refine ⟨F.reflectionGroups.R.finite_total (F.base_le u) (F.lev_mono (huc.trans hcv).le) j
        (ih j).1 hcr.1, fun hj ↦ F.reflectionGroups.R.subsingleton_total (F.base_le u)
          (F.lev_mono (huc.trans hcv).le) j ((ih j).2 ?_) (hcr.2 fun q hq ↦ ?_)⟩
      · have := mul_le_mul_of_nonneg_left (huc.trans hcv).le hI.bound_nonneg
        linarith
      · have h1 := (abs_le.1 (hI.near q.1.1 q.1.2 q.2.1)).2
        have h2 := mul_le_mul_of_nonneg_left (hI.mean q.1.1).2 (Nat.cast_nonneg (α := ℝ) q.1.2)
        have h3 : (q.1.2 : ℝ) * (B * (r.geodesic q.1.1).length) = B * c := by
          linear_combination B * q.2.2
        have h4 := mul_le_mul_of_nonneg_left hcv.le hI.bound_nonneg
        have h5 : (j : ℝ) ≤ I q.1.1 q.1.2 + 6 := by exact_mod_cast hq.2
        linarith

theorem base_K {x : ℝ} (hx : IsRegular (F.spectrum r) x) (j : ℕ) :
    Module.Finite (ZMod 2) (F.reflectionGroups.K.H (F.base_le x) j) :=
  C.K_finite _ j fun i _ ↦ (hs.base_R hI hx i).1

/-- The groups at the half cut. -/
theorem base_half {x : ℝ} (hx : IsRegular (F.spectrum r) x) (j : ℕ) : Module.Finite (ZMod 2)
    (F.reflectionGroups.R.H (F.reflectionGroups.mono (F.base_le x)) j) :=
  F.reflectionGroups.R.finite_congr _ (F.base_le (x / 2)) F.halve_lev_zero (F.halve_lev x) j
    (hs.base_R hI (isRegular_half _ hx) j).1

theorem transient_eq {x : ℝ} (hx : IsRegular (F.spectrum r) x) : ∃ N : ℕ, ∀ n ≥ N,
    F.transient x = ∑ j ∈ Finset.range n,
      F.reflectionGroups.R.codim (F.base_le x) (F.lev_le_whole x) j := by
  refine ⟨⌊B * x + 9⌋₊ + 1, fun n hn ↦ finsum_eq_sum_of_support_subset _ fun j hj ↦ ?_⟩
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra hjn
  refine hj (F.reflectionGroups.R.codim_eq_zero _ _ ((hs.base_R hI hx j).2 ?_))
  exact (Nat.floor_lt' (by omega)).1 (by omega)

/-- **`T` under doubling**: `T(x / 2) ≤ T(x)`, and in the case of equality `η` acts injectively on
the classes with a torsion lift. -/
theorem transient_half (hlift : C.LiftsToO2 (F.lev_le_whole 0)) {x : ℝ}
    (hx : IsRegular (F.spectrum r) x) : F.transient (x / 2) ≤ F.transient x ∧
      (F.transient x ≤ F.transient (x / 2) → ∀ i,
        ∀ y ∈ C.imTorsion (F.base_le x) (F.lev_le_whole x) i, C.η (F.base_le x) i y = 0 → y = 0) := by
  have gR := fun j ↦ (hs.base_R hI hx j).1
  have gR' := hs.base_half hI hx
  obtain ⟨N₁, h1⟩ := C.doubling (F.base_le x) (F.lev_le_whole x) hlift (N := ⌊B * x + 9⌋₊ + 1)
    (fun j hj ↦ (hs.base_R hI hx j).2 ((Nat.floor_lt' (by omega)).1 (by omega)))
    (hs.loc_ε hx.1 (hs.reg hx))
  obtain ⟨N₂, h2⟩ := hs.transient_eq hI hx
  obtain ⟨N₃, h3⟩ := hs.transient_eq hI (isRegular_half _ hx)
  have e2 := h2 (max N₁ (max N₂ N₃)) (by omega)
  have e3 := h3 (max N₁ (max N₂ N₃)) (by omega)
  have e1 := h1 (max N₁ (max N₂ N₃)) (by omega)
  have e4 : ∀ j, F.reflectionGroups.R.codim (F.reflectionGroups.mono (F.base_le x))
      (F.reflectionGroups.mono (F.lev_le_whole x)) j =
        F.reflectionGroups.R.codim (F.base_le (x / 2)) (F.lev_le_whole (x / 2)) j := fun j ↦
    F.reflectionGroups.R.codim_congr _ _ _ _ F.halve_lev_zero (F.halve_lev x) F.halve_whole j
  simp only [e4] at e1
  rw [← e2, ← e3] at e1
  exact e1

omit hI in
theorem transient_const : ConstOnRegularIntervals (F.spectrum r) F.transient := by
  intro a b ha hab hreg
  refine finsum_congr fun j ↦ ?_
  have hz := hs.R_zero_reg ha hab hreg
  have hb := F.reflectionGroups.R.res_bijective (F.base_le a) (F.lev_mono hab) j (hz j) (hz (j + 1))
  let e := LinearEquiv.ofBijective _ hb
  have h1 : (F.reflectionGroups.R.ext (F.base_le b) (F.lev_le_whole b) j).map
      (e : _ →ₗ[ZMod 2] _) = F.reflectionGroups.R.ext (F.base_le a) (F.lev_le_whole a) j := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, (F.reflectionGroups.R.res_res (F.base_le a) (F.base_le b) (F.lev_le_whole 0) le_rfl
        (F.lev_mono hab) le_rfl (F.lev_le_whole b) j x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨x, rfl⟩, F.reflectionGroups.R.res_res (F.base_le a) (F.base_le b)
        (F.lev_le_whole 0) le_rfl (F.lev_mono hab) le_rfl (F.lev_le_whole b) j x⟩
  unfold Coh.codim
  rw [← h1, ← (e.submoduleMap _).finrank_eq, e.finrank_eq]

end Index

end CutData

end FinslerMetric

end RecipLen
