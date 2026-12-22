-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Lemma31.Model
public import GeodesicReciprocal.Proofs.MultiGen
public import Mathlib.Data.Fin.Tuple.Sort

/-!
Two odd generators: the successive division of the free-loop algebra by the even generators
`x_1, …, x_r` below the second odd one, the cycles `(sx_1)⋯(sx_r)(sy)^a(sz)^b`, their independence.
-/

@[expose] public section

noncomputable section

namespace RecipLen.Lemma31

open GeodesicReciprocal

/-! ### Words -/

section Words

variable {ι : Type} {deg : ι → ℕ}

theorem deg_le_wdeg {i : ι} {l : List ι} (hi : i ∈ l) : deg i ≤ wdeg deg l := by
  induction l with
  | nil => simp at hi
  | cons k l ih =>
    rw [wdeg_cons]
    rcases List.mem_cons.1 hi with rfl | hi
    · omega
    · have := ih hi; omega

/-- A letter of a decomposable word has degree at most the total degree minus two. -/
theorem letter_le (h2 : ∀ i, 2 ≤ deg i) {i : ι} {l : List ι} (hl : 2 ≤ l.length) (hi : i ∈ l) :
    deg i + 2 ≤ wdeg deg l := by
  cases l with
  | nil => simp at hi
  | cons k l =>
    rw [wdeg_cons]
    rcases List.mem_cons.1 hi with rfl | hi
    · cases l with
      | nil => simp at hl
      | cons k' l => have := h2 k'; rw [wdeg_cons]; omega
    · have := deg_le_wdeg (deg := deg) hi
      have := h2 k
      omega

theorem gen_sq {i : ι} (h : ¬ Even (deg i)) : gen deg i * gen deg i = 0 := by
  have := gen_gradedCommute.anti h h
  rw [← two_smul ℚ] at this
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero

/-- A word times an odd generator which it already contains is zero. -/
theorem wprod_mul_odd {i : ι} (h : ¬ Even (deg i)) {l : List ι} (hi : i ∈ l) :
    wprod deg l * gen deg i = 0 := by
  induction l with
  | nil => simp at hi
  | cons k l ih =>
    rcases List.mem_cons.1 hi with rfl | hi
    · have hc := homog_comm (wprod_mem (deg := deg) l) (gen_mem_homog i)
      rw [wprod_cons, mul_assoc, hc, mul_smul_comm, ← mul_assoc, gen_sq h, zero_mul, smul_zero]
    · rw [wprod_cons, mul_assoc, ih hi, mul_zero]

/-- Generators of even degree are central. -/
theorem even_central {i : ι} (h : Even (deg i)) (a : FreeGC deg) : gen deg i * a = a * gen deg i := by
  induction a using word_induction with
  | hw l =>
    have := homog_comm (gen_mem_homog i) (wprod_mem (deg := deg) l)
    rwa [(h.mul_right _).neg_one_pow, one_smul] at this
  | h0 => rw [mul_zero, zero_mul]
  | hadd a b ha hb => rw [mul_add, add_mul, ha, hb]
  | hs c a ha => rw [mul_smul_comm, smul_mul_assoc, ha]

end Words

variable (A : MinimalModel)

/-- To put `dv` into a subspace it is enough to do so for decomposable words. -/
theorem MinimalModel.dgen_mem {N : Submodule ℚ (FreeGC A.deg)} (i : A.ι)
    (h : ∀ l : List A.ι, 2 ≤ l.length → wdeg A.deg l = A.deg i + 1 → wprod A.deg l ∈ N) :
    A.dgen i ∈ N := by
  refine Submodule.span_le.2 ?_ (A.minimal i)
  rintro _ ⟨l, hl, hw, rfl⟩
  exact h l hl hw

/-- The data used by the paper: the first two odd generators `y`, `z`, and the even generators
`x_0, …, x_{r-1}` of degree below `|z|`, in nondecreasing order of degree. -/
structure TwoOdd where
  y : A.ι
  z : A.ι
  hy : ¬ Even (A.deg y)
  hz : ¬ Even (A.deg z)
  hyz : y ≠ z
  hle : A.deg y ≤ A.deg z
  r : ℕ
  x : ℕ → A.ι
  even : ∀ k < r, Even (A.deg (x k))
  inj : ∀ k < r, ∀ k' < r, x k = x k' → k = k'
  xmono : ∀ k < r, ∀ k' < r, A.deg (x k) < A.deg (x k') → k < k'
  lt : ∀ k < r, A.deg (x k) < A.deg z
  small : ∀ i, A.deg i < A.deg z → i = y ∨ ∃ k < r, x k = i

/-- Two odd generators give such data. -/
theorem exists_twoOdd {i₀ i₁ : A.ι} (h₀ : ¬ Even (A.deg i₀)) (h₁ : ¬ Even (A.deg i₁))
    (h : i₀ ≠ i₁) : Nonempty (TwoOdd A) := by
  classical
  obtain ⟨y, hy, hymin⟩ := (measure A.deg).wf.has_min {i | ¬ Even (A.deg i)} ⟨i₀, h₀⟩
  obtain ⟨z, ⟨hz, hzy⟩, hzmin⟩ := (measure A.deg).wf.has_min {i | ¬ Even (A.deg i) ∧ i ≠ y} (by
    by_cases h' : i₀ = y
    · exact ⟨i₁, h₁, fun h'' ↦ h (h'.trans h''.symm)⟩
    · exact ⟨i₀, h₀, h'⟩)
  have hS : {i | Even (A.deg i) ∧ A.deg i < A.deg z}.Finite :=
    (A.finite_le (A.deg z)).subset fun i hi ↦ hi.2.le
  let S := hS.toFinset
  let e := S.equivFin
  let g : Fin S.card → ℕ := fun k ↦ A.deg (e.symm k).1
  let σ := Tuple.sort g
  have hσ : Monotone (g ∘ σ) := Tuple.monotone_sort g
  let x : ℕ → A.ι := fun k ↦ if hk : k < S.card then (e.symm (σ ⟨k, hk⟩)).1 else y
  have hx : ∀ k (hk : k < S.card), x k = (e.symm (σ ⟨k, hk⟩)).1 := fun k hk ↦ dite_eq_left hk
  have hxS : ∀ k < S.card, Even (A.deg (x k)) ∧ A.deg (x k) < A.deg z := by
    intro k hk
    rw [hx k hk]
    exact hS.mem_toFinset.1 (e.symm (σ ⟨k, hk⟩)).2
  refine ⟨⟨y, z, hy, hz, fun h ↦ hzy h.symm, not_lt.1 (hymin z hz), S.card, x,
    fun k hk ↦ (hxS k hk).1, ?_, ?_, fun k hk ↦ (hxS k hk).2, ?_⟩⟩
  · intro k hk k' hk' hkk
    rw [hx k hk, hx k' hk'] at hkk
    simpa using σ.injective (e.symm.injective (Subtype.ext hkk))
  · intro k hk k' hk' hlt
    by_contra hcon
    have := hσ (show (⟨k', hk'⟩ : Fin S.card) ≤ ⟨k, hk⟩ from not_lt.1 hcon)
    rw [hx k hk, hx k' hk'] at hlt
    exact absurd hlt (not_lt.2 this)
  · intro i hi
    by_cases hev : Even (A.deg i)
    · right
      have hiS : i ∈ S := hS.mem_toFinset.2 ⟨hev, hi⟩
      refine ⟨(σ.symm (e ⟨i, hiS⟩)).1, (σ.symm (e ⟨i, hiS⟩)).2, ?_⟩
      rw [hx _ (σ.symm (e ⟨i, hiS⟩)).2]
      simp
    · left
      by_contra hne
      exact hzmin i ⟨hev, hne⟩ hi

namespace TwoOdd

variable {A} (B : TwoOdd A)

/-- The even generators which are killed after `n` steps. -/
def T (n : ℕ) : Set (A.ι ⊕ A.ι) := {i | ∃ k < n, k < B.r ∧ i = .inl (B.x k)}

theorem T_zero : B.T 0 = ∅ := by
  ext i
  simp [T]

theorem T_succ {n : ℕ} (hn : n < B.r) : B.T (n + 1) = insert (.inl (B.x n)) (B.T n) := by
  ext i
  constructor
  · rintro ⟨k, hk, hk', rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
    · exact .inr ⟨k, h, hk', rfl⟩
    · exact .inl rfl
  · rintro (rfl | ⟨k, hk, hk', rfl⟩)
    · exact ⟨n, n.lt_succ_self, hn, rfl⟩
    · exact ⟨k, by omega, hk', rfl⟩

theorem T_mono {n m : ℕ} (h : n ≤ m) : B.T n ⊆ B.T m := by
  rintro _ ⟨k, hk, hk', rfl⟩
  exact ⟨k, by omega, hk', rfl⟩

theorem not_mem_T {n : ℕ} (hn : n < B.r) : (.inl (B.x n) : A.ι ⊕ A.ι) ∉ B.T n := by
  rintro ⟨k, hk, hk', h⟩
  have := B.inj n hn k hk' (Sum.inl_injective h)
  omega

/-- The ideal generated by `x_0, …, x_{n-1}` in the free-loop algebra. -/
def K (n : ℕ) : Submodule ℚ (FreeGC A.loopDeg) := kill A.loopDeg (B.T n)

theorem x_even {n : ℕ} (hn : n < B.r) : Even (A.loopDeg (.inl (B.x n))) := B.even n hn

theorem x_mem_K {n k : ℕ} (hk : k < n) (hk' : k < B.r) : gen A.loopDeg (.inl (B.x k)) ∈ B.K n :=
  gen_mem_kill (B.x_even hk') ⟨k, hk, hk', rfl⟩

theorem K_mono {n m : ℕ} (h : n ≤ m) : B.K n ≤ B.K m := kill_mono (B.T_mono h)

/-- A decomposable word in generators of degree below `|z|` contains some `x_k` or is zero. -/
theorem word_cases {l : List A.ι} (hl : 2 ≤ l.length) (hlt : ∀ i ∈ l, A.deg i < A.deg B.z) :
    (∃ k < B.r, B.x k ∈ l) ∨ wprod A.deg l = 0 := by
  by_cases h : ∃ k < B.r, B.x k ∈ l
  · exact .inl h
  right
  have hall : ∀ i ∈ l, i = B.y := by
    intro i hi
    rcases B.small i (hlt i hi) with h' | ⟨k, hk, rfl⟩
    · exact h'
    · exact absurd ⟨k, hk, hi⟩ h
  match l, hl with
  | i :: i' :: l, _ =>
    rw [hall i (by simp), hall i' (by simp), wprod_cons, wprod_cons, ← mul_assoc, gen_sq B.hy,
      zero_mul]

/-- A word containing `x_k` with `k < n` lies in the ideal `K n`. -/
theorem incl_word_mem {l : List A.ι} {k n : ℕ} (hk : k < B.r) (hkn : k < n) (hl : B.x k ∈ l) :
    A.incl (wprod A.deg l) ∈ B.K n := by
  obtain ⟨l', h, -, -, -⟩ := wprod_extract (B.even k hk) hl
  rw [h, map_mul, A.incl_gen]
  exact mul_mem_kill_right _ (B.x_mem_K hkn hk)

/-- **Each `x_n` is closed at its step**: `D x_n` lies in the ideal of the earlier ones. -/
theorem D_x_mem {n : ℕ} (hn : n < B.r) : A.D (gen A.loopDeg (.inl (B.x n))) ∈ B.K n := by
  rw [A.D_inl]
  refine A.dgen_mem (N := (B.K n).comap A.incl.toLinearMap) (B.x n) fun l hl hw ↦ ?_
  change A.incl (wprod A.deg l) ∈ B.K n
  have hlt : ∀ i ∈ l, A.deg i < A.deg (B.x n) := fun i hi ↦ by
    have := letter_le A.two_le hl hi
    omega
  rcases B.word_cases hl fun i hi ↦ (hlt i hi).trans (B.lt n hn) with ⟨k, hk, hkl⟩ | h0
  · exact B.incl_word_mem hk (B.xmono k hk n hn (hlt _ hkl)) hkl
  · rw [h0, map_zero]; exact zero_mem _

/-- The ideals are generated by the `x_k`. -/
theorem K_le {N : Submodule ℚ (FreeGC A.loopDeg)} {n : ℕ} (hn : n ≤ B.r)
    (hN : ∀ k < n, ∀ b, gen A.loopDeg (.inl (B.x k)) * b ∈ N) : B.K n ≤ N := by
  induction n with
  | zero => rw [K, T_zero, kill_empty]; exact bot_le
  | succ n ih =>
    intro a ha
    rw [K, B.T_succ hn] at ha
    have h1 := ih (by omega) (fun k hk ↦ hN k (by omega)) (kill_split (B.x_even hn) ha)
    have := add_mem h1 (hN n n.lt_succ_self (divE (B.x_even hn) a))
    rwa [sub_add_cancel] at this

/-- `D` preserves the ideals. -/
theorem D_K {n : ℕ} (hn : n ≤ B.r) : ∀ a ∈ B.K n, A.D a ∈ B.K n := by
  refine B.K_le (N := (B.K n).comap A.D) hn fun k hk b ↦ ?_
  change A.D (gen _ _ * b) ∈ B.K n
  rw [A.D_isOddDer.leib, parity_gen]
  refine add_mem (mul_mem_kill_right _ (Submodule.smul_mem _ _ (B.x_mem_K hk (by omega))))
    (mul_mem_kill_right _ (B.K_mono hk.le (B.D_x_mem (by omega))))

/-! ### The stages -/

/-- The quotient of the free-loop algebra by `x_0, …, x_{n-1}`. -/
def stage (n : Fin (B.r + 1)) : GradedQComplex :=
  quotComplex A.one_le_loopDeg A.finite_loop_le A.D (fun _ _ ↦ A.D_raise) A.D_D (B.K n)
    (B.D_K (Nat.lt_succ_iff.1 n.2))

theorem mul_x_homog {n j : ℕ} {a : FreeGC A.loopDeg} (ha : a ∈ homog A.loopDeg j) :
    LinearMap.mulLeft ℚ (gen A.loopDeg (.inl (B.x n))) a ∈
      homog A.loopDeg (A.deg (B.x n) + j) :=
  mul_mem_homog (gen_mem_homog (deg := A.loopDeg) (.inl (B.x n))) ha

/-- Degree `j` of the quotient by `x_0, …, x_{n-1}`. -/
abbrev Qt (n j : ℕ) : Type := homog A.loopDeg j ⧸ (B.K n).comap (homog A.loopDeg j).subtype

/-- Multiplication by `x_n` on the quotient by the earlier ones. -/
def mulQ (n j : ℕ) : B.Qt n j →ₗ[ℚ] B.Qt n (A.deg (B.x n) + j) :=
  Submodule.mapQ _ _
    ((LinearMap.mulLeft ℚ (gen A.loopDeg (.inl (B.x n)))).restrict fun _ ↦ B.mul_x_homog (j := j))
    fun _ ha ↦ mul_mem_kill_left (deg := A.loopDeg) (T := B.T n) _ ha

/-- The projection to the next quotient. -/
def projQ (n j : ℕ) : B.Qt n j →ₗ[ℚ] B.Qt (n + 1) j :=
  Submodule.mapQ _ _ LinearMap.id fun _ ha ↦ B.K_mono (Nat.le_succ n) ha

theorem mk_eq_zero {n j : ℕ} {a : homog A.loopDeg j} :
    (Submodule.Quotient.mk a : B.Qt n j) = 0 ↔ a.1 ∈ kill A.loopDeg (B.T n) :=
  Submodule.Quotient.mk_eq_zero _

/-- `x_n` is a non-zero-divisor at its step. -/
theorem mulQ_inj {n : ℕ} (hn : n < B.r) (j : ℕ) : Function.Injective (B.mulQ n j) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  exact B.mk_eq_zero.2 (gen_mul_mem_kill (B.x_even hn) (B.not_mem_T hn) (B.mk_eq_zero.1 ha))

theorem projQ_surj (n j : ℕ) : Function.Surjective (B.projQ n j) := by
  intro a
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  exact ⟨Submodule.Quotient.mk a, rfl⟩

theorem projQ_ker_below {n : ℕ} (hn : n < B.r) {j : ℕ} (hj : j < A.deg (B.x n)) :
    LinearMap.ker (B.projQ n j) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun a ha ↦ ?_
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  have h : a.1 ∈ kill A.loopDeg (B.T (n + 1)) := B.mk_eq_zero.1 ha
  rw [B.T_succ hn] at h
  have h' := kill_split (B.x_even hn) h
  rw [divE_homog_lt (B.x_even hn) hj a.2, mul_zero, sub_zero] at h'
  exact B.mk_eq_zero.2 h'

theorem projQ_ker {n : ℕ} (hn : n < B.r) (j : ℕ) :
    LinearMap.ker (B.projQ n (A.deg (B.x n) + j)) = LinearMap.range (B.mulQ n j) := by
  ext a
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  constructor
  · intro ha
    have h : a.1 ∈ kill A.loopDeg (B.T (n + 1)) := B.mk_eq_zero.1 ha
    rw [B.T_succ hn] at h
    have h' := neg_mem (kill_split (B.x_even hn) h)
    rw [neg_sub] at h'
    exact ⟨Submodule.Quotient.mk ⟨_, divE_homog (B.x_even hn) a.2⟩,
      (Submodule.Quotient.eq _).2 h'⟩
  · rintro ⟨b, hb⟩
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [← hb]
    exact B.mk_eq_zero.2 (mul_mem_kill_right _ (B.x_mem_K n.lt_succ_self hn))

/-- The differential on the quotient. -/
def dQ (n j : ℕ) (hn : n ≤ B.r) : B.Qt n j →ₗ[ℚ] B.Qt n (j + 1) :=
  Submodule.mapQ _ _ (A.D.restrict fun _ ↦ A.D_raise) fun a ha ↦ B.D_K hn a.1 ha

/-- Multiplication by `x_n` commutes with the differential at its step. -/
theorem mulQ_dQ {n : ℕ} (hn : n < B.r) (j : ℕ) :
    (B.dQ n (A.deg (B.x n) + j) hn.le).comp (B.mulQ n j) =
      (B.mulQ n (j + 1)).comp (B.dQ n j hn.le) := by
  refine LinearMap.ext fun a ↦ ?_
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  refine (Submodule.Quotient.eq _).2 ?_
  change A.D (gen _ _ * a.1) - gen _ _ * A.D a.1 ∈ B.K n
  rw [A.D_isOddDer.leib, parity_gen, (B.x_even hn).neg_one_pow, one_smul, add_sub_cancel_left]
  exact mul_mem_kill_right _ (B.D_x_mem hn)

theorem projQ_dQ {n : ℕ} (hn : n < B.r) (j : ℕ) :
    (B.dQ (n + 1) j hn).comp (B.projQ n j) = (B.projQ n (j + 1)).comp (B.dQ n j hn.le) := by
  refine LinearMap.ext fun a ↦ ?_
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  rfl

/-- One step: `x_n` is a closed non-zero-divisor and the next stage is the quotient by it. -/
def step (n : Fin B.r) :
    ClosedNonZeroDivisorStep (B.stage n.castSucc) (B.stage n.succ) (A.deg (B.x n)) where
  hk := A.two_le _
  mulX := B.mulQ n
  proj := B.projQ n
  mulX_inj := B.mulQ_inj n.2
  proj_surj := B.projQ_surj n
  mulX_comm_d := B.mulQ_dQ n.2
  proj_comm_d := B.projQ_dQ n.2
  exact_below _ := B.projQ_ker_below n.2
  exact_above := B.projQ_ker n.2

/-! ### The cycles -/

/-- The letters `sx_0, …, sx_{n-1}`. -/
def sx (n : ℕ) : List (A.ι ⊕ A.ι) := (List.range n).map fun k ↦ .inr (B.x k)

/-- The product `(sx_0)⋯(sx_{n-1})`. -/
def P (n : ℕ) : FreeGC A.loopDeg := wprod A.loopDeg (B.sx n)

theorem P_succ (n : ℕ) : B.P (n + 1) = B.P n * gen A.loopDeg (.inr (B.x n)) := by
  rw [P, sx, List.range_succ, List.map_append, wprod_append]
  simp [P, sx]

theorem sx_odd {k : ℕ} (hk : k < B.r) : ¬ Even (A.loopDeg (.inr (B.x k))) := by
  have h1 := B.even k hk
  have h2 := A.two_le (B.x k)
  change ¬ Even (A.deg (B.x k) - 1)
  rw [Nat.even_sub (by omega)]
  simp [h1]

theorem even_pred {i : A.ι} (h : ¬ Even (A.deg i)) : Even (A.loopDeg (.inr i)) := by
  have h2 := A.two_le i
  change Even (A.deg i - 1)
  rw [Nat.even_sub (by omega)]
  simp [h]

/-- The key computation: `P_n · s(w)` lies in the ideal for a word `w` containing some `x_k`,
`k < n`. -/
theorem P_mul_s_word {n k : ℕ} (hk : k < B.r) (hkn : k < n) {l : List A.ι} (hl : B.x k ∈ l) :
    B.P n * A.s (A.incl (wprod A.deg l)) ∈ B.K B.r := by
  obtain ⟨l', h, -, -, -⟩ := wprod_extract (B.even k hk) hl
  rw [h, map_mul, A.incl_gen, A.s_isOddDer.leib, parity_gen, A.s_inl, mul_add, ← mul_assoc (B.P n)
    (gen _ (.inr _)), P, wprod_mul_odd (B.sx_odd hk), zero_mul, add_zero]
  · exact mul_mem_kill_left _ (mul_mem_kill_right _ (Submodule.smul_mem _ _ (B.x_mem_K hk hk)))
  · exact List.mem_map.2 ⟨k, List.mem_range.2 hkn, rfl⟩

theorem P_mul_D {n : ℕ} {i : A.ι} (hi : A.deg i ≤ A.deg B.z)
    (hn : ∀ k < B.r, A.deg (B.x k) < A.deg i → k < n) :
    B.P n * A.D (gen A.loopDeg (.inr i)) ∈ B.K B.r := by
  rw [A.D_inr, mul_neg]
  refine neg_mem ?_
  refine A.dgen_mem (N := (B.K B.r).comap
    ((LinearMap.mulLeft ℚ (B.P n)) ∘ₗ A.s ∘ₗ A.incl.toLinearMap)) i fun l hl hw ↦ ?_
  change B.P n * A.s (A.incl (wprod A.deg l)) ∈ B.K B.r
  have hlt : ∀ i' ∈ l, A.deg i' < A.deg i := fun i' hi' ↦ by
    have := letter_le A.two_le hl hi'
    omega
  rcases B.word_cases hl fun i' hi' ↦ (hlt i' hi').trans_le hi with ⟨k, hk, hkl⟩ | h0
  · exact B.P_mul_s_word hk (hn k hk (hlt _ hkl)) hkl
  · rw [h0, map_zero, map_zero, mul_zero]; exact zero_mem _

/-- `s(w)` lies in the ideal for a decomposable word `w` of even degree in generators of degree
below `|z|`: such a word is zero, or contains two of the `x_k`, or one `x_k` and `y` twice. -/
theorem s_word_mem {l : List A.ι} (hl : 2 ≤ l.length) (hlt : ∀ i ∈ l, A.deg i < A.deg B.z)
    (hev : Even (wdeg A.deg l)) : A.s (A.incl (wprod A.deg l)) ∈ B.K B.r := by
  rcases B.word_cases hl hlt with ⟨k, hk, hkl⟩ | h0
  · obtain ⟨l', h, hw, hlen, hsub⟩ := wprod_extract (B.even k hk) hkl
    rw [h, map_mul, A.incl_gen, A.s_isOddDer.leib, parity_gen, A.s_inl]
    refine add_mem (mul_mem_kill_right _ (Submodule.smul_mem _ _ (B.x_mem_K hk hk))) ?_
    by_cases hx : ∃ k' < B.r, B.x k' ∈ l'
    · obtain ⟨k', hk', hkl'⟩ := hx
      exact mul_mem_kill_left _ (B.incl_word_mem hk' hk' hkl')
    · have hev' : Even (wdeg A.deg l') := by
        rw [hw, Nat.even_add] at hev
        exact hev.1 (B.even k hk)
      have hl2 : 2 ≤ l'.length := by
        match l', hev', hlen, hsub, hx with
        | [], _, hlen, _, _ => simp at hlen; omega
        | [i], hev', _, hsub, hx =>
          exfalso
          rcases B.small i (hlt i (hsub i (by simp))) with rfl | ⟨k', hk', rfl⟩
          · exact B.hy (by simpa using hev')
          · exact hx ⟨k', hk', by simp⟩
        | _ :: _ :: _, _, _, _, _ => simp
      rcases B.word_cases hl2 fun i hi ↦ hlt i (hsub i hi) with h' | h'
      · exact absurd h' hx
      · rw [h', map_zero, mul_zero]; exact zero_mem _
  · rw [h0, map_zero, map_zero]; exact zero_mem _

/-- **`sy` and `sz` are closed** in the last quotient: this is the case of an odd generator `i` of
degree at most `|z|`. -/
theorem D_s_odd_mem {i : A.ι} (hi : A.deg i ≤ A.deg B.z) (hodd : ¬ Even (A.deg i)) :
    A.D (gen A.loopDeg (.inr i)) ∈ B.K B.r := by
  rw [A.D_inr]
  refine neg_mem (A.dgen_mem (N := (B.K B.r).comap (A.s ∘ₗ A.incl.toLinearMap)) i fun l hl hw ↦ ?_)
  refine B.s_word_mem hl (fun i' hi' ↦ ?_) ?_
  · have := letter_le A.two_le hl hi'
    omega
  · rw [hw, Nat.even_add_one]
    exact hodd

theorem D_sy_mem : A.D (gen A.loopDeg (.inr B.y)) ∈ B.K B.r := B.D_s_odd_mem B.hle B.hy
theorem D_sz_mem : A.D (gen A.loopDeg (.inr B.z)) ∈ B.K B.r := B.D_s_odd_mem le_rfl B.hz

/-- `(sx_0)⋯(sx_{n-1})` is a cycle in the last quotient. -/
theorem D_P {n : ℕ} (hn : n ≤ B.r) : A.D (B.P n) ∈ B.K B.r := by
  induction n with
  | zero => rw [show B.P 0 = 1 from rfl, A.D_isOddDer.map_one]; exact zero_mem _
  | succ n ih =>
    rw [P_succ, A.D_isOddDer.leib]
    refine add_mem ?_ (mul_mem_kill_right _ (ih (by omega)))
    rw [P, parity_homog (wprod_mem _), smul_mul_assoc]
    exact Submodule.smul_mem _ _ (B.P_mul_D (B.lt n hn).le fun k hk h ↦ B.xmono k hk n hn h)

/-- The product with a power of an even generator `g` for which `P · Dg` vanishes. -/
theorem P_mul_D_pow {i : A.ι ⊕ A.ι} (he : Even (A.loopDeg i)) {Q : FreeGC A.loopDeg}
    (h : Q * A.D (gen A.loopDeg i) ∈ B.K B.r) (a : ℕ) :
    Q * A.D (gen A.loopDeg i ^ a) ∈ B.K B.r := by
  induction a with
  | zero => rw [pow_zero, A.D_isOddDer.map_one, mul_zero]; exact zero_mem _
  | succ a ih =>
    have hc : ∀ (b : FreeGC A.loopDeg) (a : ℕ), Q * (gen A.loopDeg i ^ a * b) =
        gen A.loopDeg i ^ a * (Q * b) := by
      intro b a
      have h1 : Commute (gen A.loopDeg i ^ a) Q := Commute.pow_left (even_central he Q) a
      rw [← mul_assoc, ← h1.eq, mul_assoc]
    rw [pow_succ, A.D_isOddDer.leib, mul_add, map_pow, parity_gen, he.neg_one_pow, one_smul, hc,
      ← mul_assoc Q]
    exact add_mem (mul_mem_kill_left _ h) (mul_mem_kill_right _ ih)

/-- The elements `(sx_0)⋯(sx_{r-1})(sy)^a(sz)^b`. -/
def cyc (a b : ℕ) : FreeGC A.loopDeg :=
  B.P B.r * gen A.loopDeg (.inr B.y) ^ a * gen A.loopDeg (.inr B.z) ^ b

/-- **They are cycles** in the last quotient. -/
theorem D_cyc (a b : ℕ) : A.D (B.cyc a b) ∈ B.K B.r := by
  have hey := even_pred (A := A) B.hy
  have hez := even_pred (A := A) B.hz
  have h1 := B.P_mul_D_pow hey (mul_mem_kill_left (B.P B.r) B.D_sy_mem) a
  have h2 := B.P_mul_D_pow hez (mul_mem_kill_left (B.P B.r) B.D_sz_mem) b
  have hP : ∀ c, B.P B.r * gen A.loopDeg (.inr B.y) ^ a * c =
      gen A.loopDeg (.inr B.y) ^ a * (B.P B.r * c) := by
    intro c
    have h1 : Commute (gen A.loopDeg (.inr B.y) ^ a) (B.P B.r) :=
      Commute.pow_left (even_central hey _) a
    rw [← h1.eq, mul_assoc]
  rw [cyc, A.D_isOddDer.leib, map_mul, map_pow, parity_gen, hey.neg_one_pow, one_smul,
    A.D_isOddDer.leib]
  rw [P, parity_homog (wprod_mem _), smul_mul_assoc, smul_mul_assoc]
  rw [smul_mul_assoc]
  refine add_mem (Submodule.smul_mem _ _ ?_) (mul_mem_kill_right _
    (add_mem (Submodule.smul_mem _ _ h1) (mul_mem_kill_right _ (B.D_P le_rfl))))
  change B.P B.r * _ * _ ∈ _
  rw [hP]
  exact mul_mem_kill_left _ h2

theorem wdeg_sx (n : ℕ) : wdeg A.loopDeg (B.sx n) = ∑ k : Fin n, (A.deg (B.x k) - 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, sx, List.range_succ, List.map_append, wdeg_append, ← sx, ih]
    simp only [List.map_cons, List.map_nil, wdeg_cons, wdeg_nil, add_zero]
    rfl

theorem cyc_mem (a b : ℕ) : B.cyc a b ∈ homog A.loopDeg
    ((∑ k : Fin B.r, (A.deg (B.x k) - 1)) + a * (A.deg B.y - 1) + b * (A.deg B.z - 1)) := by
  rw [← wdeg_sx, mul_comm a, mul_comm b]
  exact mul_mem_homog (mul_mem_homog (wprod_mem _)
    (pow_mem_homog (gen_mem_homog (deg := A.loopDeg) (.inr B.y)) a))
    (pow_mem_homog (gen_mem_homog (deg := A.loopDeg) (.inr B.z)) b)

end TwoOdd

/-! ### The projection which kills all unsuspended generators -/

/-- The projection of `Λ(V ⊕ sV)` onto `Λ(sV)`, killing `V`. -/
def MinimalModel.proj : FreeGC A.loopDeg →ₐ[ℚ] FreeGC A.loopDeg :=
  lift (deg := A.loopDeg) (f := Sum.elim (fun _ ↦ 0) fun i ↦ gen A.loopDeg (.inr i))
    (gradedCommute_of_homog (by
      rintro (i | i)
      · exact zero_mem _
      · exact gen_mem_homog (deg := A.loopDeg) (.inr i)))

namespace MinimalModel

theorem proj_inl (i : A.ι) : A.proj (gen A.loopDeg (.inl i)) = 0 := lift_gen _ _
theorem proj_inr (i : A.ι) : A.proj (gen A.loopDeg (.inr i)) = gen A.loopDeg (.inr i) := lift_gen _ _

theorem proj_incl_word {l : List A.ι} (hl : 1 ≤ l.length) :
    A.proj (A.incl (wprod A.deg l)) = 0 := by
  cases l with
  | nil => simp at hl
  | cons i l => rw [wprod_cons, map_mul, map_mul, incl_gen, proj_inl, zero_mul]

/-- The projection is a map to an algebra with zero differential. -/
theorem proj_D (a : FreeGC A.loopDeg) : A.proj (A.D a) = 0 := by
  induction a using alg_induction with
  | hc c => rw [A.D_isOddDer.map_algebraMap, map_zero]
  | hg i =>
    rcases i with i | i
    · rw [D_inl]
      refine A.dgen_mem (N := LinearMap.ker (A.proj.toLinearMap ∘ₗ A.incl.toLinearMap)) i
        fun l hl _ ↦ ?_
      exact A.proj_incl_word (by omega)
    · rw [D_inr, map_neg, neg_eq_zero]
      refine A.dgen_mem (N := LinearMap.ker (A.proj.toLinearMap ∘ₗ A.s ∘ₗ A.incl.toLinearMap)) i
        fun l hl _ ↦ ?_
      change A.proj (A.s (A.incl (wprod A.deg l))) = 0
      cases l with
      | nil => simp at hl
      | cons k l =>
        rw [wprod_cons, map_mul, incl_gen, A.s_isOddDer.leib, map_add, map_mul, map_mul, parity_gen,
          map_smul, proj_inl, smul_zero, zero_mul, zero_add,
          A.proj_incl_word (by simp at hl; omega), mul_zero]
  | hadd a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | hmul a b ha hb => rw [A.D_isOddDer.leib, map_add, map_mul, map_mul, ha, hb, mul_zero, zero_mul,
      add_zero]

end MinimalModel

namespace TwoOdd

variable {A} (B : TwoOdd A)

theorem proj_K : B.K B.r ≤ LinearMap.ker A.proj.toLinearMap :=
  B.K_le le_rfl fun k _ b ↦ by
    change A.proj (gen _ _ * b) = 0
    rw [map_mul, A.proj_inl, zero_mul]

theorem proj_cyc (a b : ℕ) : A.proj (B.cyc a b) = B.cyc a b := by
  have h : ∀ n, A.proj (B.P n) = B.P n := by
    intro n
    induction n with
    | zero => exact map_one _
    | succ n ih => rw [P_succ, map_mul, ih, A.proj_inr]
  rw [cyc, map_mul, map_mul, map_pow, map_pow, h, A.proj_inr, A.proj_inr]

/-- The exponent of `(sy)^a(sz)^b`. -/
def expo (a b : ℕ) : EvenIx A.loopDeg →₀ ℕ :=
  Finsupp.single ⟨.inr B.y, even_pred B.hy⟩ a + Finsupp.single ⟨.inr B.z, even_pred B.hz⟩ b

theorem expo_y (a b : ℕ) : B.expo a b ⟨.inr B.y, even_pred B.hy⟩ = a := by
  rw [expo, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne, add_zero]
  intro h
  exact B.hyz (Sum.inr_injective (congrArg Subtype.val h))

/-- The cycles are monomials with a common nonzero exterior coefficient. -/
theorem cyc_eq_mono : ∃ q : OddPart A.loopDeg, q ≠ 0 ∧
    ∀ a b, B.cyc a b = mono A.loopDeg (B.expo a b) q := by
  obtain ⟨q, hq, h⟩ := wprod_odd (deg := A.loopDeg)
    (x := fun k : Fin B.r ↦ (.inr (B.x k) : A.ι ⊕ A.ι))
    (fun k k' h ↦ Fin.ext (B.inj k k.2 k' k'.2 (Sum.inr_injective h))) fun k ↦ B.sx_odd k.2
  refine ⟨q, hq, fun a b ↦ ?_⟩
  have hP : B.P B.r = mono A.loopDeg 0 q := by
    rw [← h, P, sx]
    congr 1
    exact List.ext_getElem (by simp) (by simp)
  rw [cyc, hP, gen_pow (even_pred B.hy), gen_pow (even_pred B.hz), mono_mul, mono_mul, mul_one,
    mul_one, zero_add, expo]

/-- The map of the last quotient to `Λ(sV)`. -/
def projLast (j : ℕ) : (B.stage (Fin.last B.r)).C j →ₗ[ℚ] FreeGC A.loopDeg :=
  Submodule.liftQ _ (A.proj.toLinearMap ∘ₗ (homog A.loopDeg j).subtype) fun _ ha ↦ B.proj_K ha

theorem projLast_cast {j j' : ℕ} (h : j = j') (c : (B.stage (Fin.last B.r)).C j) :
    B.projLast j' (cast (congrArg (B.stage (Fin.last B.r)).C h) c) = B.projLast j c := by
  subst h; rfl

/-- **The algebraic data of the counting argument**, for a minimal algebra with two odd
generators. -/
def sullivan : SullivanMultiGenData where
  r := B.r
  xDeg k := A.deg (B.x k)
  hxDeg_ge _ := A.two_le _
  yDeg := A.deg B.y
  zDeg := A.deg B.z
  hyDeg := by
    have := A.two_le B.y
    rcases this.eq_or_lt with h | h
    · exact absurd (h ▸ even_two) B.hy
    · exact h
  hzDeg := by
    have := A.two_le B.z
    rcases this.eq_or_lt with h | h
    · exact absurd (h ▸ even_two) B.hz
    · exact h
  stage := B.stage
  step := B.step
  target _ := FreeGC A.loopDeg
  targetAdd _ := inferInstance
  targetMod _ := inferInstance
  projZero := B.projLast
  projZero_comp_d j := by
    refine LinearMap.ext fun a ↦ ?_
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    exact A.proj_D a.1
  monomialCycle a b := Submodule.Quotient.mk ⟨B.cyc a b, B.cyc_mem a b⟩
  monomialCycle_closed a b := (Submodule.Quotient.mk_eq_zero _).2 (B.D_cyc a b)
  monomial_proj_indep t f := by
    intro l e h
    obtain ⟨q, hq, hc⟩ := B.cyc_eq_mono
    have hl : (A.deg B.y - 1) ∣ l := Nat.dvd_lcm_left _ _
    have h2y := A.two_le B.y
    have h2z := A.two_le B.z
    have hl0 : 0 < l := Nat.lcm_pos (by omega) (by omega)
    refine mono_indep (deg := A.loopDeg)
      (m := fun u : Fin (t + 1) ↦ B.expo (u.1 * l / (A.deg B.y - 1))
        ((t - u.1) * l / (A.deg B.z - 1))) ?_ hq (f := f) ?_
    · intro u v huv
      have h1 := congrArg (fun m ↦ m ⟨.inr B.y, even_pred B.hy⟩) huv
      dsimp only at h1
      rw [expo_y, expo_y] at h1
      have h3 : u.1 * l = v.1 * l := by
        rw [← Nat.div_mul_cancel (hl.mul_left u.1), ← Nat.div_mul_cancel (hl.mul_left v.1), h1]
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hl0 h3)
    · rw [← h]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← hc]
      exact congrArg (f u • ·) ((B.proj_cyc _ _).symm.trans (B.projLast_cast
        (monomialDeg_lcm_eq e (A.deg B.y) (A.deg B.z) t u.1 (Nat.le_of_lt_succ u.2))
        (Submodule.Quotient.mk ⟨_, B.cyc_mem _ _⟩)).symm)

/-- The first stage has the cohomology of the free-loop algebra. -/
theorem betti_stage_zero (j : ℕ) : (B.sullivan.stage 0).betti j = A.loopComplex.betti j := by
  refine (betti_congr (G := A.loopComplex) (G' := B.stage 0) (fun j ↦
    (Submodule.quotEquivOfEqBot _ ?_).symm) (fun j a ↦ rfl) j).symm
  refine (Submodule.eq_bot_iff _).2 fun a ha ↦ ?_
  have h : a.1 ∈ kill A.loopDeg (B.T 0) := ha
  rw [T_zero, kill_empty] at h
  exact Subtype.ext h

end TwoOdd

/-- **The algebraic form of Lemma 3.1.** For a minimal algebra with at least two odd generators,
at least `cX` degrees in `[X, 2X]` have free-loop Betti number at least `cX`. -/
theorem many_betti (A : MinimalModel) {i₀ i₁ : A.ι} (h₀ : ¬ Even (A.deg i₀))
    (h₁ : ¬ Even (A.deg i₁)) (h : i₀ ≠ i₁) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      c * X ≤ (((Finset.Icc (Nat.ceil X) (Nat.floor (2 * X))).filter
        (fun j : ℕ => c * X ≤ (A.loopComplex.betti j : ℝ))).card : ℝ) := by
  obtain ⟨B⟩ := exists_twoOdd A h₀ h₁ h
  obtain ⟨c, hc, X₀, hX⟩ := lemma_3_1_many_betti_proof B.sullivan
  refine ⟨c, hc, X₀, fun X hle ↦ ?_⟩
  have := hX X hle
  simp only [B.betti_stage_zero] at this
  exact this

end RecipLen.Lemma31
