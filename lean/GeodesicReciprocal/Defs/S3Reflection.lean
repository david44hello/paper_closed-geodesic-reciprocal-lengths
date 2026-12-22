-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import GeodesicReciprocal.Defs.Spectrum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

namespace GeodesicReciprocal

/-- Exact `𝔽₂`-linear algebra across a far crossing at degree `j` (`J = 2j`)
in Lemma 5.1 (Proposition 6.8 of [CROSS]). -/
structure S3FarCrossingData where
  L_minus : Type
  L_plus : Type
  A_minus_J1 : Type
  A_plus_J1 : Type
  A_minus_J : Type
  A_plus_J : Type
  Cf : Type
  L_minus_add : AddCommGroup L_minus
  L_minus_mod : Module (ZMod 2) L_minus
  L_minus_fin : Module.Finite (ZMod 2) L_minus
  L_plus_add : AddCommGroup L_plus
  L_plus_mod : Module (ZMod 2) L_plus
  L_plus_fin : Module.Finite (ZMod 2) L_plus
  A_minus_J1_add : AddCommGroup A_minus_J1
  A_minus_J1_mod : Module (ZMod 2) A_minus_J1
  A_minus_J1_fin : Module.Finite (ZMod 2) A_minus_J1
  A_plus_J1_add : AddCommGroup A_plus_J1
  A_plus_J1_mod : Module (ZMod 2) A_plus_J1
  A_plus_J1_fin : Module.Finite (ZMod 2) A_plus_J1
  A_minus_J_add : AddCommGroup A_minus_J
  A_minus_J_mod : Module (ZMod 2) A_minus_J
  A_minus_J_fin : Module.Finite (ZMod 2) A_minus_J
  A_plus_J_add : AddCommGroup A_plus_J
  A_plus_J_mod : Module (ZMod 2) A_plus_J
  A_plus_J_fin : Module.Finite (ZMod 2) A_plus_J
  Cf_add : AddCommGroup Cf
  Cf_mod : Module (ZMod 2) Cf
  Cf_fin : Module.Finite (ZMod 2) Cf
  /-- Projected maps `P_j ε_q : A^q → L` for `q = J - 1, J`. -/
  pi_m_J1 : A_minus_J1 →ₗ[ZMod 2] L_minus
  pi_p_J1 : A_plus_J1 →ₗ[ZMod 2] L_plus
  pi_m_J : A_minus_J →ₗ[ZMod 2] L_minus
  pi_p_J : A_plus_J →ₗ[ZMod 2] L_plus
  /-- Lower triple exact sequence `Cf --ι--> L_+ --ρ--> L_- --dL--> Cf`. -/
  ιL : Cf →ₗ[ZMod 2] L_plus
  ρL : L_plus →ₗ[ZMod 2] L_minus
  dL : L_minus →ₗ[ZMod 2] Cf
  exact_L_plus : LinearMap.ker ρL = LinearMap.range ιL
  exact_L_minus : LinearMap.ker dL = LinearMap.range ρL
  exact_Cf : LinearMap.ker ιL = LinearMap.range dL
  /-- Upper triple sequences using `C^q ≃ P_j C_f` for `q = J-1, J, J+1`. -/
  ιA_J : Cf →ₗ[ZMod 2] A_plus_J
  ρA_J : A_plus_J →ₗ[ZMod 2] A_minus_J
  exact_Ap_J : LinearMap.ker ρA_J = LinearMap.range ιA_J
  exact_Am_J : LinearMap.ker (dL.comp pi_m_J) = LinearMap.range ρA_J
  exact_Cf_J : LinearMap.ker ιA_J = LinearMap.range (dL.comp pi_m_J1)
  /-- Naturality on projected images and surjectivity of `C^q → P_j C_f`. -/
  proj_img_J1 : (LinearMap.range pi_p_J1).map ρL =
    (LinearMap.range pi_m_J1) ⊓ LinearMap.ker dL
  proj_img_J : (LinearMap.range pi_p_J).map ρL =
    (LinearMap.range pi_m_J) ⊓ LinearMap.ker dL
  lift_Cf_J1 : LinearMap.range ιL ≤ LinearMap.range pi_p_J1
  lift_Cf_J : LinearMap.range ιL ≤ LinearMap.range pi_p_J

attribute [instance] S3FarCrossingData.L_minus_add S3FarCrossingData.L_minus_mod
  S3FarCrossingData.L_minus_fin S3FarCrossingData.L_plus_add S3FarCrossingData.L_plus_mod
  S3FarCrossingData.L_plus_fin S3FarCrossingData.A_minus_J1_add S3FarCrossingData.A_minus_J1_mod
  S3FarCrossingData.A_minus_J1_fin S3FarCrossingData.A_plus_J1_add S3FarCrossingData.A_plus_J1_mod
  S3FarCrossingData.A_plus_J1_fin S3FarCrossingData.A_minus_J_add S3FarCrossingData.A_minus_J_mod
  S3FarCrossingData.A_minus_J_fin S3FarCrossingData.A_plus_J_add S3FarCrossingData.A_plus_J_mod
  S3FarCrossingData.A_plus_J_fin S3FarCrossingData.Cf_add S3FarCrossingData.Cf_mod
  S3FarCrossingData.Cf_fin

/-- The crossing potential `Φ_j` before the crossing. -/
noncomputable def S3FarCrossingData.phiMinus (D : S3FarCrossingData) : ℕ :=
  (Module.finrank (ZMod 2) D.L_minus - Module.finrank (ZMod 2) (LinearMap.range D.pi_m_J)) +
  (Module.finrank (ZMod 2) D.L_minus - Module.finrank (ZMod 2) (LinearMap.range D.pi_m_J1)) +
  Module.finrank (ZMod 2) (LinearMap.ker D.pi_m_J)

/-- The crossing potential `Φ_j` after the crossing. -/
noncomputable def S3FarCrossingData.phiPlus (D : S3FarCrossingData) : ℕ :=
  (Module.finrank (ZMod 2) D.L_plus - Module.finrank (ZMod 2) (LinearMap.range D.pi_p_J)) +
  (Module.finrank (ZMod 2) D.L_plus - Module.finrank (ZMod 2) (LinearMap.range D.pi_p_J1)) +
  Module.finrank (ZMod 2) (LinearMap.ker D.pi_p_J)

/-- Potential evolution data across events up to `4X` for Lemma 5.1. -/
structure S3SparseData (ι : Type*) where
  S : PrimeSpectrum ι
  I : ι → ℕ → ℕ
  Φ : ℕ → ℝ → ℕ
  Φ_const : ∀ j : ℕ, ConstOnRegularIntervals S (fun x => Φ j (x / 2))
  /-- Potentials start at zero below the first event. -/
  Φ_zero_small : ∀ j : ℕ, ∀ x : ℝ, 0 < x → (∀ c ∈ EventSet S, x < c) → Φ j (x / 2) = 0
  /-- At a far event (`|2j - I_{i,m}| > 21` for all labels at `c`), `Φ_j` does not increase (`j ≥ 1`). -/
  Φ_far_mono : ∀ (j : ℕ) (c x₁ x₂ : ℝ), 1 ≤ j → c ∈ EventSet S →
    IsRegular S x₁ → IsRegular S x₂ → x₁ < c → c < x₂ →
    (∀ y ∈ Set.Ioo x₁ c, IsRegular S y) → (∀ y ∈ Set.Ioo c x₂, IsRegular S y) →
    (∀ (i : ι) (m : ℕ), 1 ≤ m → (m : ℝ) * S.ℓ i = c → 21 < |(2 * j : ℤ) - (I i m : ℤ)|) →
    Φ j (x₂ / 2) ≤ Φ j (x₁ / 2)
  /-- At events involving only head primes `B`, the jump in `Φ_j` at a near degree is bounded by `C_B` (`j ≥ 1`). -/
  head_step_bound : ∀ B : Finset ι, ∃ C_B : ℕ,
    ∀ (j : ℕ) (c x₁ x₂ : ℝ), 1 ≤ j → c ∈ EventSet S →
      IsRegular S x₁ → IsRegular S x₂ → x₁ < c → c < x₂ →
      (∀ y ∈ Set.Ioo x₁ c, IsRegular S y) → (∀ y ∈ Set.Ioo c x₂, IsRegular S y) →
      (∀ (i : ι) (m : ℕ), 1 ≤ m → (m : ℝ) * S.ℓ i = c → i ∈ B) →
      Φ j (x₂ / 2) ≤ Φ j (x₁ / 2) + C_B

/-- Algebraic data for the quadratic-vs-linear gap contradiction in Lemma 5.2. -/
structure S3GapData where
  d : ℝ
  hd : 0 ≤ d
  ω : ℝ
  hω : 0 < ω
  X : ℝ
  hX : 1 ≤ X
  δ : ℝ
  hδ : 0 < δ
  hω_ge : δ * X ≤ ω
  η : ℝ
  hη_pos : 0 < η
  hη_small : η < δ / 200
  C_η : ℝ
  hC_η : 0 ≤ C_η
  Z : Finset ℕ
  hZ_card : (Z.card : ℝ) ≤ η * X
  Φ : ℕ → ℕ
  hΦ_sum : (∑ j ∈ (Finset.range (Nat.ceil (d + ω) + 2)).filter (fun j => 1 ≤ j ∧ j ∉ Z),
    (Φ j : ℝ)) ≤ C_η * X
  /-- If a transient survives in the gap, then for every `k ∈ [d+0.30ω, d+0.35ω]` with `Φ k < m_Y`,
  every `k' ∈ [d+0.61ω, d+0.64ω]` has `Φ k' ≥ m_Y - Φ k`. -/
  m_Y : ℕ
  hm_Y : 0.045 * ω ≤ (m_Y : ℝ)
  gap_kernel_lower : ∀ k k' : ℕ,
    d + 0.30 * ω ≤ (k : ℝ) → (k : ℝ) ≤ d + 0.35 * ω →
    d + 0.61 * ω ≤ (k' : ℝ) → (k' : ℝ) ≤ d + 0.64 * ω →
    m_Y - Φ k ≤ Φ k'

/-- Band-and-gap tightness data for Lemma 5.2 (`lem:s3tight`):
on cuts `a ∈ [X, 2X]` whose `[a, a + D + 1]` strip contains only head primes `H`,
the distinct slopes partition `[0, σ_* a]` into finitely many bands of bounded width `2b`
and gaps where no transient class survives (by the quadratic-vs-linear contradiction),
while across each band the reflection Gysin recursion `dim B_a^j ≤ dim B_a^{j-1} + M_H`
bounds the transient dimension independently of `X`. -/
structure S3BandTightData (ι : Type*) where
  S : PrimeSpectrum ι
  D_fill : ℝ
  hD_fill : 0 < D_fill
  T : ℝ → ℕ
  dimB : ℝ → ℕ → ℕ
  dimQ : ℝ → ℕ → ℕ
  dimQ_le_dimB : ∀ a j, dimQ a j ≤ dimB a j
  /-- For each finite head `H` (under convergence), on strip-clean cuts `a ∈ [X, 2X]` with
  both `a` and `2a` regular, there are `m` bands of radius `b`, a top cutoff `N_top(a)`,
  zero transients outside the bands, `dim B_a ≤ 2` immediately before each band, and
  uniform ordinary rank bound `M_H` inside bands. -/
  band_decomp : ReciprocalSumConverges S →
    ∀ H : Finset ι, ∃ (m b M_H : ℕ) (X₀ : ℝ),
      ∀ X : ℝ, X₀ ≤ X → ∀ a : ℝ, a ∈ Set.Icc X (2 * X) →
        IsRegular S a → IsRegular S (2 * a) → a ∉ StripBadCutSet S H (D_fill + 1) X →
        ∃ (N_top : ℕ) (centers : Fin m → ℕ),
          T a = ∑ j ∈ Finset.range N_top, dimQ a j ∧
          (∀ j < N_top, (∀ r : Fin m, b < Int.natAbs ((j : ℤ) - (centers r : ℤ))) → dimQ a j = 0) ∧
          (∀ r : Fin m, 0 < centers r - b → dimB a (centers r - b - 1) ≤ 2) ∧
          (∀ j, dimB a (j + 1) ≤ dimB a j + M_H) ∧
          dimB a 0 ≤ M_H

/-- Graded `𝔽₂[U]`-module data for the doubling inequality `Eq. (7)`
(Section 5.5, Lemma 6.12 and Proposition 6.13 of [CROSS]). -/
structure S3DoublingCutData where
  B_2a : Type
  B_a : Type
  B_2a_add : AddCommGroup B_2a
  B_2a_mod : Module (ZMod 2) B_2a
  B_2a_fin : Module.Finite (ZMod 2) B_2a
  B_a_add : AddCommGroup B_a
  B_a_mod : Module (ZMod 2) B_a
  B_a_fin : Module.Finite (ZMod 2) B_a
  V_2a : Submodule (ZMod 2) B_2a
  V_a : Submodule (ZMod 2) B_a
  O : Submodule (ZMod 2) B_2a
  h_map : B_2a →ₗ[ZMod 2] B_2a
  O_le_V2a : O ≤ V_2a
  hO_le_V2a : O.map h_map ≤ V_2a
  /-- Free rank `f = dim B_a` and torsion generator count `t = dim(𝒯 / U𝒯)`. -/
  f : ℕ
  t : ℕ
  dim_B2a_eq : Module.finrank (ZMod 2) B_2a = f + 2 * t
  f_eq_dim_Ba : f = Module.finrank (ZMod 2) B_a
  /-- Global lifts of `O` are torsion (`t ≥ d`) and the complementary quotient of dimension
  `e = dim(V_{2a} / (O + hO))` yields at least `e - (t - d)` independent global classes in `V_a`. -/
  t_ge_d : Module.finrank (ZMod 2) O ≤ t
  dim_Va_ge : (Module.finrank (ZMod 2) V_2a -
      Module.finrank (ZMod 2) (O ⊔ O.map h_map : Submodule (ZMod 2) B_2a)) -
      (t - Module.finrank (ZMod 2) O) ≤ Module.finrank (ZMod 2) V_a

attribute [instance] S3DoublingCutData.B_2a_add S3DoublingCutData.B_2a_mod S3DoublingCutData.B_2a_fin
  S3DoublingCutData.B_a_add S3DoublingCutData.B_a_mod S3DoublingCutData.B_a_fin

/-- Transient dimension `T(2a) = dim B_{2a} - dim V_{2a}`. -/
noncomputable def S3DoublingCutData.T_2a (D : S3DoublingCutData) : ℕ :=
  Module.finrank (ZMod 2) D.B_2a - Module.finrank (ZMod 2) D.V_2a

/-- Transient dimension `T(a) = dim B_a - dim V_a`. -/
noncomputable def S3DoublingCutData.T_a (D : S3DoublingCutData) : ℕ :=
  Module.finrank (ZMod 2) D.B_a - Module.finrank (ZMod 2) D.V_a

/-- Full geometric interface for the three-sphere reflection and doubling argument (Section 5). -/
structure S3ManifoldData (ι : Type*) where
  idxData : IndexIterationData ι
  hn3 : idxData.n = 3
  localRank : ι → ℕ → ℕ
  rank_bounded_per_prime : ∀ i : ι, ∃ R : ℕ, ∀ m : ℕ, 1 ≤ m → localRank i m ≤ R
  T : ℝ → ℕ
  T_const : ReciprocalSumConverges idxData.S → ConstOnRegularIntervals idxData.S T
  T_doubling : ReciprocalSumConverges idxData.S →
    ∀ a : ℝ, IsRegular idxData.S (2 * a) → T a ≤ T (2 * a)
  /-- Global parameters from Section 5.1: filling width `D > 0` and resonance slope `α = 1/χ > 0`. -/
  D_fill : ℝ
  hD_fill : 0 < D_fill
  α : ℝ
  hα : 0 < α
  /-- Tightness of `T(a)` on `[X, 2X]` (from Lemma 5.2, under convergence). -/
  T_tight : ReciprocalSumConverges idxData.S → IsTight T
  /-- First appearance of odd bottom generators in degrees `8k + 2` (under convergence):
  for any finite head `H`, whenever `x₁ ∈ [X, 5X/4]` and `x₂ ∈ [7X/4, 2X]` are strip-clean
  regular cuts, there are at least `c * X` distinct degrees `q ≡ 2 (mod 8)` each supported
  by a label `(i, m)` with `x₁ < m ℓ_i < x₂`, `I_{i,m} ≤ q ≤ I_{i,m} + 6`, and
  `¬ IsGoodEvent S T 2 (m ℓ_i)` (from Eq. `(7)` since `h` kills the first appearance). -/
  bottom_appearances : ReciprocalSumConverges idxData.S →
    ∀ H : Finset ι, ∃ (c : ℝ) (X₀ : ℝ), 0 < c ∧
      ∀ X : ℝ, X₀ ≤ X →
      ∀ x₁ x₂ : ℝ,
        IsRegular idxData.S x₁ → x₁ ∈ Set.Icc X (5 * X / 4) →
        x₁ ∉ StripBadCutSet idxData.S H (D_fill + 1) X →
        IsRegular idxData.S x₂ → x₂ ∈ Set.Icc (7 * X / 4) (2 * X) →
        x₂ ∉ StripBadCutSet idxData.S H (D_fill + 1) X →
        ∃ Q : Finset ℕ, c * X ≤ (Q.card : ℝ) ∧
          (∀ q ∈ Q, q % 8 = 2) ∧
          (∀ q ∈ Q, ∃ (i : ι) (m : ℕ), 1 ≤ m ∧
            x₁ < (m : ℝ) * idxData.S.ℓ i ∧ (m : ℝ) * idxData.S.ℓ i < x₂ ∧
            ¬ IsGoodEvent idxData.S T 2 ((m : ℝ) * idxData.S.ℓ i) ∧
            idxData.I i m ≤ q ∧ q ≤ idxData.I i m + 6)

end GeodesicReciprocal
