-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import GeodesicReciprocal.Defs.Spectrum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

namespace GeodesicReciprocal

/-- Signed involution trace `σ(E, R) = dim ker(R - 1) - dim ker(R + 1)`. -/
noncomputable def invTrace {k : Type*} [Field k] {E : Type*}
    [AddCommGroup E] [Module k E] [Module.Finite k E]
    (R : E →ₗ[k] E) : ℤ :=
  (Module.finrank k (LinearMap.ker (R - LinearMap.id)) : ℤ) -
  (Module.finrank k (LinearMap.ker (R + LinearMap.id)) : ℤ)

/-- Graded `k[u]`-module and circle Gysin sequence data at a regular cut `a` and its
`p`-scaled cut `a/p` (Section 4.2, Lemma 4.2). -/
structure OddGysinCutData (k : Type*) [Field k] (ε : ℕ) where
  N_top : ℕ
  B_a : ℕ → Type
  B_fixed : ℕ → Type
  A_a : ℕ → Type
  B_a_add : ∀ j, AddCommGroup (B_a j)
  B_a_mod : ∀ j, Module k (B_a j)
  B_a_fin : ∀ j, Module.Finite k (B_a j)
  B_fixed_add : ∀ j, AddCommGroup (B_fixed j)
  B_fixed_mod : ∀ j, Module k (B_fixed j)
  B_fixed_fin : ∀ j, Module.Finite k (B_fixed j)
  A_a_add : ∀ j, AddCommGroup (A_a j)
  A_a_mod : ∀ j, Module k (A_a j)
  A_a_fin : ∀ j, Module.Finite k (A_a j)
  u : ∀ j, A_a j →ₗ[k] A_a (j + 2)
  u_bij_high : ∀ j, 2 * N_top ≤ j → Function.Bijective (u j)
  B_a_zero_high : ∀ j, 2 * N_top + 2 ≤ j → Subsingleton (B_a j)
  B_fixed_zero_high : ∀ j, 2 * N_top + 2 ≤ j → Subsingleton (B_fixed j)
  /-- Circle Gysin exact sequence `(4)` in every degree `j`. -/
  gysin_in : ∀ j, A_a j →ₗ[k] B_a j
  gysin_out : ∀ j, B_a (j + 1) →ₗ[k] A_a j
  gysin_in_ker_zero : LinearMap.ker (gysin_in 0) = ⊥
  gysin_in_ker_one : LinearMap.ker (gysin_in 1) = ⊥
  gysin_in_ker_succ : ∀ j, LinearMap.ker (gysin_in (j + 2)) = LinearMap.range (u j)
  gysin_in_surj_zero : Function.Surjective (gysin_in 0)
  gysin_exact_mid : ∀ j, LinearMap.ker (gysin_out j) = LinearMap.range (gysin_in (j + 1))
  gysin_out_range : ∀ j, LinearMap.range (gysin_out j) = LinearMap.ker (u j)
  /-- Extendible subspaces `V_a ⊆ B_a`, `V_fixed ⊆ B_fixed`, and equivariant image `W ⊆ A_a`. -/
  V_a : ∀ j, Submodule k (B_a j)
  V_fixed : ∀ j, Submodule k (B_fixed j)
  W : ∀ j, Submodule k (A_a j)
  u_preserves_W : ∀ j (x : A_a j), x ∈ W j → u j x ∈ W (j + 2)
  /-- Global lift surjectivity in parity `ε`: `V_a^j ⊆ im(W^j → B_a^j)`. -/
  global_lift_onto : ∀ j, j % 2 = ε % 2 → V_a j ≤ (W j).map (gysin_in j)
  /-- Localization `(5)` in parity `ε`: free rank equals `dim B_{a/p, ε}` and
  restriction maps `W` into `V_{a/p, ε}` with torsion kernel. -/
  loc_total :
    Module.finrank k (A_a (2 * N_top + ε % 2)) =
      ∑ j ∈ (Finset.range (2 * N_top + 2)).filter (fun j => j % 2 = ε % 2),
        Module.finrank k (B_fixed j)
  loc_W :
    Module.finrank k (W (2 * N_top + ε % 2)) ≤
      ∑ j ∈ (Finset.range (2 * N_top + 2)).filter (fun j => j % 2 = ε % 2),
        Module.finrank k (V_fixed j)

attribute [instance] OddGysinCutData.B_a_add OddGysinCutData.B_a_mod OddGysinCutData.B_a_fin
  OddGysinCutData.B_fixed_add OddGysinCutData.B_fixed_mod OddGysinCutData.B_fixed_fin
  OddGysinCutData.A_a_add OddGysinCutData.A_a_mod OddGysinCutData.A_a_fin

/-- Parity-`δ` torsion kernel dimension `t_{a, δ} = ∑_{j ≡ δ} dim ker(u : A^j → A^{j+2})`. -/
noncomputable def OddGysinCutData.torsionDim {k : Type*} [Field k] {ε : ℕ}
    (D : OddGysinCutData k ε) (δ : ℕ) : ℕ :=
  ∑ j ∈ (Finset.range (2 * D.N_top)).filter (fun j => j % 2 = δ % 2),
    Module.finrank k (LinearMap.ker (D.u j))

/-- Parity-`ε` codimension `T(a) = dim(B_{a, ε} / V_{a, ε})`. -/
noncomputable def OddGysinCutData.codimA {k : Type*} [Field k] {ε : ℕ}
    (D : OddGysinCutData k ε) : ℕ :=
  ∑ j ∈ (Finset.range (2 * D.N_top + 2)).filter (fun j => j % 2 = ε % 2),
    (Module.finrank k (D.B_a j) - Module.finrank k (D.V_a j))

/-- Parity-`ε` codimension `T(a/p) = dim(B_{a/p, ε} / V_{a/p, ε})`. -/
noncomputable def OddGysinCutData.codimFixed {k : Type*} [Field k] {ε : ℕ}
    (D : OddGysinCutData k ε) : ℕ :=
  ∑ j ∈ (Finset.range (2 * D.N_top + 2)).filter (fun j => j % 2 = ε % 2),
    (Module.finrank k (D.B_fixed j) - Module.finrank k (D.V_fixed j))

/-- Iterated `u`-multiplication `u^m : A^j → A^{j + 2m}` on a graded `k[u]`-module. -/
def iterU {k : Type*} [Field k] (A : ℕ → Type)
    [∀ j, AddCommGroup (A j)] [∀ j, Module k (A j)]
    (u : ∀ j, A j →ₗ[k] A (j + 2)) : ∀ (m j : ℕ), A j →ₗ[k] A (j + 2 * m)
  | 0, _ => LinearMap.id
  | m + 1, j => (u (j + 2 * m)).comp (iterU A u m j)

/-- Equivariant Gysin and triple-sequence data across a good crossing `a_- < c < a_+`
with `c/p` regular (Section 4.3, Lemma 4.3 part 1). -/
structure OddGoodCrossingData (k : Type*) [Field k] (ε : ℕ) where
  hchar : (2 : k) ≠ 0
  B_plus : ℕ → Type
  B_minus : ℕ → Type
  A_plus : ℕ → Type
  A_minus : ℕ → Type
  AY : ℕ → Type
  B_plus_add : ∀ j, AddCommGroup (B_plus j)
  B_plus_mod : ∀ j, Module k (B_plus j)
  B_plus_fin : ∀ j, Module.Finite k (B_plus j)
  B_minus_add : ∀ j, AddCommGroup (B_minus j)
  B_minus_mod : ∀ j, Module k (B_minus j)
  B_minus_fin : ∀ j, Module.Finite k (B_minus j)
  A_plus_add : ∀ j, AddCommGroup (A_plus j)
  A_plus_mod : ∀ j, Module k (A_plus j)
  A_plus_fin : ∀ j, Module.Finite k (A_plus j)
  A_minus_add : ∀ j, AddCommGroup (A_minus j)
  A_minus_mod : ∀ j, Module k (A_minus j)
  A_minus_fin : ∀ j, Module.Finite k (A_minus j)
  AY_add : ∀ j, AddCommGroup (AY j)
  AY_mod : ∀ j, Module k (AY j)
  AY_fin : ∀ j, Module.Finite k (AY j)
  R_Bp : ∀ j, B_plus j →ₗ[k] B_plus j
  R_Bm : ∀ j, B_minus j →ₗ[k] B_minus j
  R_Ap : ∀ j, A_plus j →ₗ[k] A_plus j
  R_Am : ∀ j, A_minus j →ₗ[k] A_minus j
  R_AY : ∀ j, AY j →ₗ[k] AY j
  R_Bp_invol : ∀ j, (R_Bp j).comp (R_Bp j) = LinearMap.id
  R_Bm_invol : ∀ j, (R_Bm j).comp (R_Bm j) = LinearMap.id
  R_Ap_invol : ∀ j, (R_Ap j).comp (R_Ap j) = LinearMap.id
  R_Am_invol : ∀ j, (R_Am j).comp (R_Am j) = LinearMap.id
  R_AY_invol : ∀ j, (R_AY j).comp (R_AY j) = LinearMap.id
  /-- Reversal exchanges the two oriented circles in `H^j_{C_p}(Y)`:
  `σ(A^0(Y)) = 0` and `σ(A^{j+1}(Y)) - σ(A^j(Y)) = 0`. -/
  cp_trace_zero_0 : invTrace (R_AY 0) = 0
  cp_trace_zero_succ : ∀ j, invTrace (R_AY (j + 1)) - invTrace (R_AY j) = 0
  /-- Degree-2 Euler class `u` anti-commuting with reversal (`R^* u = -u`). -/
  u_p : ∀ j, A_plus j →ₗ[k] A_plus (j + 2)
  u_m : ∀ j, A_minus j →ₗ[k] A_minus (j + 2)
  u_p_anti : ∀ j, (R_Ap (j + 2)).comp (u_p j) = -(u_p j).comp (R_Ap j)
  u_m_anti : ∀ j, (R_Am (j + 2)).comp (u_m j) = -(u_m j).comp (R_Am j)
  /-- Good crossing hypothesis: `A_{±, barε}` is torsion-free (`ker u = 0` in parity `1 - ε%2`). -/
  good_p : ∀ j, j % 2 = 1 - ε % 2 → LinearMap.ker (u_p j) = ⊥
  good_m : ∀ j, j % 2 = 1 - ε % 2 → LinearMap.ker (u_m j) = ⊥
  /-- Equivariant Gysin exact sequences on `a_+` and `a_-` (note `(-)` reverses `R`). -/
  gysin_in_p : ∀ j, A_plus j →ₗ[k] B_plus j
  gysin_out_p : ∀ j, B_plus (j + 1) →ₗ[k] A_plus j
  gysin_in_p_equiv : ∀ j, (R_Bp j).comp (gysin_in_p j) = (gysin_in_p j).comp (R_Ap j)
  gysin_out_p_anti : ∀ j, (R_Ap j).comp (gysin_out_p j) = -(gysin_out_p j).comp (R_Bp (j + 1))
  gysin_in_p_ker_0 : LinearMap.ker (gysin_in_p 0) = ⊥
  gysin_in_p_ker_1 : LinearMap.ker (gysin_in_p 1) = ⊥
  gysin_in_p_surj_0 : Function.Surjective (gysin_in_p 0)
  gysin_in_p_ker_succ : ∀ j, LinearMap.ker (gysin_in_p (j + 2)) = LinearMap.range (u_p j)
  gysin_exact_p : ∀ j, LinearMap.ker (gysin_out_p j) = LinearMap.range (gysin_in_p (j + 1))
  gysin_out_p_range : ∀ j, LinearMap.range (gysin_out_p j) = LinearMap.ker (u_p j)
  gysin_in_m : ∀ j, A_minus j →ₗ[k] B_minus j
  gysin_out_m : ∀ j, B_minus (j + 1) →ₗ[k] A_minus j
  gysin_in_m_equiv : ∀ j, (R_Bm j).comp (gysin_in_m j) = (gysin_in_m j).comp (R_Am j)
  gysin_out_m_anti : ∀ j, (R_Am j).comp (gysin_out_m j) = -(gysin_out_m j).comp (R_Bm (j + 1))
  gysin_in_m_ker_0 : LinearMap.ker (gysin_in_m 0) = ⊥
  gysin_in_m_ker_1 : LinearMap.ker (gysin_in_m 1) = ⊥
  gysin_in_m_surj_0 : Function.Surjective (gysin_in_m 0)
  gysin_in_m_ker_succ : ∀ j, LinearMap.ker (gysin_in_m (j + 2)) = LinearMap.range (u_m j)
  gysin_exact_m : ∀ j, LinearMap.ker (gysin_out_m j) = LinearMap.range (gysin_in_m (j + 1))
  gysin_out_m_range : ∀ j, LinearMap.range (gysin_out_m j) = LinearMap.ker (u_m j)
  /-- Equivariant triple sequence `A_+(j) --res--> A_-(j) --δ--> AY(j+1) --ι--> A_+(j+1)`. -/
  res : ∀ j, A_plus j →ₗ[k] A_minus j
  conn : ∀ j, A_minus j →ₗ[k] AY (j + 1)
  incl : ∀ j, AY j →ₗ[k] A_plus j
  res_equiv : ∀ j, (R_Am j).comp (res j) = (res j).comp (R_Ap j)
  conn_equiv : ∀ j, (R_AY (j + 1)).comp (conn j) = (conn j).comp (R_Am j)
  incl_equiv : ∀ j, (R_Ap j).comp (incl j) = (incl j).comp (R_AY j)
  triple_incl_0_inj : LinearMap.ker (incl 0) = ⊥
  triple_exact_Am : ∀ j, LinearMap.ker (conn j) = LinearMap.range (res j)
  triple_exact_AY : ∀ j, LinearMap.ker (incl (j + 1)) = LinearMap.range (conn j)
  triple_exact_Ap : ∀ j, LinearMap.ker (res j) = LinearMap.range (incl j)
  /-- `c/p` regular implies `K = ker(res)` is `u`-torsion by localization `(5)`. -/
  ker_res_torsion : ∀ j (x : A_plus j), x ∈ LinearMap.ker (res j) →
    ∃ m : ℕ, iterU A_plus u_p m j x = 0

attribute [instance] OddGoodCrossingData.B_plus_add OddGoodCrossingData.B_plus_mod
  OddGoodCrossingData.B_plus_fin OddGoodCrossingData.B_minus_add OddGoodCrossingData.B_minus_mod
  OddGoodCrossingData.B_minus_fin OddGoodCrossingData.A_plus_add OddGoodCrossingData.A_plus_mod
  OddGoodCrossingData.A_plus_fin OddGoodCrossingData.A_minus_add OddGoodCrossingData.A_minus_mod
  OddGoodCrossingData.A_minus_fin OddGoodCrossingData.AY_add OddGoodCrossingData.AY_mod
  OddGoodCrossingData.AY_fin

/-- Difference of adjacent reversal traces `J(q) = σ(B^q) - σ(B^{q-1})`, with
zero extension `σ(B^{-1}) = 0` at `q = 0`. -/
noncomputable def traceDiff {k : Type*} [Field k] (B : ℕ → Type)
    [∀ j, AddCommGroup (B j)] [∀ j, Module k (B j)] [∀ j, Module.Finite k (B j)]
    (R : ∀ j, B j →ₗ[k] B j) : ℕ → ℤ
  | 0 => invTrace (R 0)
  | q + 1 => invTrace (R (q + 1)) - invTrace (R q)

/-- Full geometric interface for the one-generator `n ≥ 4` contradiction
(Proposition 4.4). -/
structure OddPrimeManifoldData (ι : Type*) where
  idxData : IndexIterationData ι
  hn4 : 4 ≤ idxData.n
  localRank : ι → ℕ → ℕ
  rank_bounded_per_prime : ∀ i : ι, ∃ R : ℕ, ∀ m : ℕ, 1 ≤ m → localRank i m ≤ R
  /-- Parity `ε = d - 1 mod 2` and step `g ≥ 1` of the progression `𝒟` from `[CDZ, Prop 3.1]`. -/
  ε : ℕ
  g : ℕ
  hg : 1 ≤ g
  q0 : ℕ
  hq0_parity : q0 % 2 = ε % 2
  hg_even : g % 2 = 0
  /-- Uniform surjectivity slope `C > 0` independent of `p`, and finite excluded prime bound `p₀`. -/
  C : ℝ
  hC : 0 < C
  p0 : ℕ
  /-- For each admissible odd prime `p ≥ p₀`, the filtered cohomology data. -/
  D_p : ℕ → ℝ
  E_p : ℕ → ℝ
  hD_p : ∀ p, Nat.Prime p → p0 ≤ p → 0 < D_p p
  /-- Total codimension `dim(B_a / V_a)` and parity-`ε` codimension `T_p(a)`. -/
  fullCodim : ℕ → ℝ → ℕ
  T_p : ℕ → ℝ → ℕ
  J_p : ℕ → ℝ → ℕ → ℤ
  J_inf : ℕ → ℕ → ℤ
  /-- For each admissible prime `p ≥ p₀` (under convergence), the properties from
  Lemmas 4.1, 4.2, 4.3, and CDZ Prop 3.1. -/
  T_le_full : ∀ p, Nat.Prime p → p0 ≤ p → ∀ a, T_p p a ≤ fullCodim p a
  T_const : ReciprocalSumConverges idxData.S →
    ∀ p, Nat.Prime p → p0 ≤ p → ConstOnRegularIntervals idxData.S (T_p p)
  T_dilation : ReciprocalSumConverges idxData.S →
    ∀ p, Nat.Prime p → p0 ≤ p → ∀ a, IsRegular idxData.S a →
      T_p p (a / (p : ℝ)) ≤ T_p p a
  /-- Lemma 4.1 filling bound + triple sequence (under convergence):
  `fullCodim p a ≤ stripRankSum (D_p p + 1) a`. -/
  fullCodim_le_strip : ReciprocalSumConverges idxData.S →
    ∀ p, Nat.Prime p → p0 ≤ p → ∀ a, IsRegular idxData.S a →
      fullCodim p a ≤ stripRankSum idxData.S localRank (D_p p + 1) a
  /-- Global arithmetic progression `𝒟`: `|J_∞(q)| ≥ 1` on `q = q0 + g*k`. -/
  J_inf_nonzero : ∀ p, Nat.Prime p → p0 ≤ p → ∀ k : ℕ, J_inf p (q0 + g * k) ≠ 0
  /-- Lower regular cut `a_0` (under convergence) with finite support `q_min`. -/
  a0 : ℝ
  ha0 : ReciprocalSumConverges idxData.S → IsRegular idxData.S a0
  q_min : ℕ
  J_a0_zero : ∀ p, Nat.Prime p → p0 ≤ p → ∀ q ≥ q_min, J_p p a0 q = 0
  /-- Surjectivity & codimension comparison at regular cut `b` (`Lemma 4.1`, under convergence):
  outside at most `fullCodim p b` degrees `q ∈ 𝒟` with `q ≥ q_min` and `C*q + E_p p < b`,
  we have `J_p p b q = J_inf p q`. -/
  J_b_eq_inf_except : ReciprocalSumConverges idxData.S →
    ∀ p, Nat.Prime p → p0 ≤ p → ∀ b, IsRegular idxData.S b →
      ∃ badQ : Finset ℕ, badQ.card ≤ fullCodim p b ∧
        ∀ k : ℕ, let q := q0 + g * k
          q_min ≤ q → C * (q : ℝ) + E_p p < b → q ∉ badQ → J_p p b q = J_inf p q
  /-- Trace change counting across `(a_0, b]` (from Lemma 4.3, under convergence):
  every degree `q` of parity `ε` with `J_p p b q ≠ J_p p a0 q` must be hit by
  some label `(i, m)` with `a_0 < m ℓ_i < b` that is either NOT `p`-good OR has `(m ℓ_i)/p ∈ EventSet`,
  and each such label hits at most `2n + 3` degrees (supported in `[I - 1, I + 2n + 1]`). -/
  trace_change_hit : ReciprocalSumConverges idxData.S →
    ∀ p, Nat.Prime p → p0 ≤ p → ∀ b, IsRegular idxData.S b → a0 ≤ b →
      ∀ q : ℕ, q % 2 = ε % 2 → J_p p b q ≠ J_p p a0 q →
        ∃ (i : ι) (m : ℕ), 1 ≤ m ∧ a0 < (m : ℝ) * idxData.S.ℓ i ∧ (m : ℝ) * idxData.S.ℓ i < b ∧
          (¬ IsGoodEvent idxData.S (T_p p) p ((m : ℝ) * idxData.S.ℓ i) ∨
            ((m : ℝ) * idxData.S.ℓ i) / (p : ℝ) ∈ EventSet idxData.S) ∧
          idxData.I i m ≤ q + 1 ∧ q ≤ idxData.I i m + 2 * idxData.n + 1

end GeodesicReciprocal
