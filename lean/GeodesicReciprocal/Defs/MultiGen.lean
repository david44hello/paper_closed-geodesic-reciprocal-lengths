-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import GeodesicReciprocal.Defs.Spectrum
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

namespace GeodesicReciprocal

/-- Arithmetic degree identity for the free-loop monomial `(sx_1)⋯(sx_r)(sy)^a(sz)^b`
with `a = u * l / (yDeg - 1)` and `b = (t - u) * l / (zDeg - 1)`. -/
theorem monomialDeg_lcm_eq (e yDeg zDeg t u : ℕ) (hu : u ≤ t) :
    let l := Nat.lcm (yDeg - 1) (zDeg - 1)
    e + (u * l / (yDeg - 1)) * (yDeg - 1) + ((t - u) * l / (zDeg - 1)) * (zDeg - 1) =
      e + t * l := by
  intro l
  have hyl : (yDeg - 1) ∣ l := Nat.dvd_lcm_left _ _
  have hzl : (zDeg - 1) ∣ l := Nat.dvd_lcm_right _ _
  have ha : (u * l / (yDeg - 1)) * (yDeg - 1) = u * l :=
    Nat.div_mul_cancel (dvd_mul_of_dvd_right hyl u)
  have hb : ((t - u) * l / (zDeg - 1)) * (zDeg - 1) = (t - u) * l :=
    Nat.div_mul_cancel (dvd_mul_of_dvd_right hzl (t - u))
  rw [ha, hb, add_assoc, ← add_mul, Nat.add_sub_of_le hu]

/-- A finite-dimensional nonnegatively graded cochain complex over `ℚ`. -/
structure GradedQComplex where
  C : ℕ → Type
  addCommGroup : ∀ j : ℕ, AddCommGroup (C j)
  moduleQ : ∀ j : ℕ, Module ℚ (C j)
  finiteDim : ∀ j : ℕ, Module.Finite ℚ (C j)
  d : ∀ j : ℕ, @LinearMap ℚ ℚ _ _ (RingHom.id ℚ) (C j) (C (j + 1))
    (addCommGroup j).toAddCommMonoid (addCommGroup (j + 1)).toAddCommMonoid
    (moduleQ j) (moduleQ (j + 1))
  d_comp_d : ∀ j : ℕ, (d (j + 1)).comp (d j) = 0

attribute [instance] GradedQComplex.addCommGroup GradedQComplex.moduleQ GradedQComplex.finiteDim

/-- Degree-`j` Betti number of a graded `ℚ`-cochain complex over `ℚ`. -/
noncomputable def GradedQComplex.betti (G : GradedQComplex) : ℕ → ℕ
  | 0 => Module.finrank ℚ (LinearMap.ker (G.d 0))
  | j + 1 =>
    let Z := LinearMap.ker (G.d (j + 1))
    let B : Submodule ℚ Z := (LinearMap.range (G.d j)).comap Z.subtype
    Module.finrank ℚ (Z ⧸ B)

/-- One quotient step `B → B/(x)` by a closed non-zero-divisor `x` of degree `k ≥ 2`
(Section 3, proof of Lemma 3.1). -/
structure ClosedNonZeroDivisorStep (B B' : GradedQComplex) (k : ℕ) where
  hk : 2 ≤ k
  mulX : ∀ j : ℕ, B.C j →ₗ[ℚ] B.C (k + j)
  proj : ∀ j : ℕ, B.C j →ₗ[ℚ] B'.C j
  mulX_inj : ∀ j : ℕ, Function.Injective (mulX j)
  proj_surj : ∀ j : ℕ, Function.Surjective (proj j)
  mulX_comm_d : ∀ j : ℕ, (B.d (k + j)).comp (mulX j) = (mulX (j + 1)).comp (B.d j)
  proj_comm_d : ∀ j : ℕ, (B'.d j).comp (proj j) = (proj (j + 1)).comp (B.d j)
  exact_below : ∀ j : ℕ, j < k → LinearMap.ker (proj j) = ⊥
  exact_above : ∀ j : ℕ, LinearMap.ker (proj (k + j)) = LinearMap.range (mulX j)

/-- Algebraic data of the Vigué-Poirrier–Sullivan free-loop DGA quotient
(Lemma 3.1): `r` successive quotients by even generators `x_1, ..., x_r`,
two odd generators `y, z` of degrees `≥ 3`, and cycles `(sx_1)⋯(sx_r)(sy)^a(sz)^b`
projecting to linearly independent elements in a zero-differential graded algebra. -/
structure SullivanMultiGenData where
  r : ℕ
  xDeg : Fin r → ℕ
  hxDeg_ge : ∀ i : Fin r, 2 ≤ xDeg i
  yDeg : ℕ
  zDeg : ℕ
  hyDeg : 3 ≤ yDeg
  hzDeg : 3 ≤ zDeg
  stage : Fin (r + 1) → GradedQComplex
  step : ∀ i : Fin r, ClosedNonZeroDivisorStep (stage i.castSucc) (stage i.succ) (xDeg i)
  /-- Zero-differential target graded `ℚ`-vector space (projection killing unsuspended generators). -/
  target : ℕ → Type
  targetAdd : ∀ j : ℕ, AddCommGroup (target j)
  targetMod : ∀ j : ℕ, Module ℚ (target j)
  projZero : ∀ j : ℕ, (stage (Fin.last r)).C j →ₗ[ℚ] target j
  projZero_comp_d : ∀ j : ℕ, (projZero (j + 1)).comp ((stage (Fin.last r)).d j) = 0
  /-- Cycle `(sx_1)⋯(sx_r)(sy)^a(sz)^b` in the final quotient. -/
  monomialCycle : ∀ a b : ℕ,
    (stage (Fin.last r)).C ((∑ i : Fin r, (xDeg i - 1)) + a * (yDeg - 1) + b * (zDeg - 1))
  monomialCycle_closed : ∀ a b : ℕ,
    (stage (Fin.last r)).d ((∑ i : Fin r, (xDeg i - 1)) + a * (yDeg - 1) + b * (zDeg - 1))
      (monomialCycle a b) = 0
  /-- Linear independence of projected monomials in degree `e + t * l` for `0 ≤ u ≤ t`. -/
  monomial_proj_indep : ∀ (t : ℕ) (f : Fin (t + 1) → ℚ),
    let l := Nat.lcm (yDeg - 1) (zDeg - 1)
    let e := ∑ i : Fin r, (xDeg i - 1)
    (∑ u : Fin (t + 1),
      f u • projZero (e + t * l)
        (cast (congrArg (stage (Fin.last r)).C
          (monomialDeg_lcm_eq e yDeg zDeg t u.1 (Nat.le_of_lt_succ u.2)))
        (monomialCycle (u.1 * l / (yDeg - 1)) ((t - u.1) * l / (zDeg - 1))))) = 0 →
    ∀ u : Fin (t + 1), f u = 0

attribute [instance] SullivanMultiGenData.targetAdd SullivanMultiGenData.targetMod

/-- Geometric data for the multi-generator contradiction (Section 3):
a prime spectrum with index iteration bounds, per-prime bounded local ranks,
Gromov's linear length surjectivity bound, and the free-loop DGA `SullivanMultiGenData`. -/
structure MultiGenContradictionData (ι : Type*) where
  idxData : IndexIterationData ι
  localRank : ι → ℕ → ℕ
  rank_bounded_per_prime : ∀ i : ι, ∃ R : ℕ, ∀ m : ℕ, 1 ≤ m → localRank i m ≤ R
  sullivan : SullivanMultiGenData
  gromovC : ℝ
  hgromovC : 0 < gromovC
  /-- Sublevel exact sequence + Gromov surjectivity (under convergence): in each high degree
  `j` with `idxData.n < j` and `j ≤ 2X`, the free-loop Betti number is bounded by the combined
  local ranks of labels below a regular cut in `[C(2X+1), C(2X+1)+1]` whose support
  `[I_{i,m}, I_{i,m} + 2n]` contains `j`. -/
  betti_le_crossing_ranks : ReciprocalSumConverges idxData.S →
    ∀ (X : ℝ), 1 ≤ X →
    ∀ j : ℕ, idxData.n < j → (j : ℝ) ≤ 2 * X →
      ((sullivan.stage 0).betti j : ℝ) ≤
        open Classical in
        ∑' q : ι × ℕ,
          if 1 ≤ q.2 ∧ (q.2 : ℝ) * idxData.S.ℓ q.1 ≤ gromovC * (2 * X + 1) + 1 ∧
              idxData.I q.1 q.2 ≤ j ∧ j ≤ idxData.I q.1 q.2 + 2 * idxData.n
          then (localRank q.1 q.2 : ℝ) else 0

end GeodesicReciprocal
