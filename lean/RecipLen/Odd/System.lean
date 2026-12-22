-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Odd.Sign

/-!
The algebra of Section 4 on an abstract system of levels: finite generation over `k[u]`, the
inequality of Lemma 4.2, the good crossing of Lemma 4.3 and the comparison with the whole space.
-/

@[expose] public section

open scoped ENNReal

noncomputable section

namespace RecipLen.Odd

open GeodesicReciprocal

/-- The positive levels, with `∞` for the whole space. -/
abbrev Level : Type := {a : ℝ≥0∞ // 0 < a}

namespace Level

/-- The level of the whole space. -/
def top : Level := ⟨⊤, ENNReal.zero_lt_top⟩

theorem le_top (a : Level) : a ≤ top := (_root_.le_top : a.1 ≤ ⊤)

/-- The level `a / p`. -/
def div (a : Level) (p : ℕ) : Level :=
  ⟨a.1 / p, ENNReal.div_pos a.2.ne' (ENNReal.natCast_ne_top p)⟩

theorem div_mono {a b : Level} (h : a ≤ b) (p : ℕ) : a.div p ≤ b.div p :=
  ENNReal.div_le_div_right (show a.1 ≤ b.1 from h) _

theorem div_top (p : ℕ) : top.div p = top :=
  Subtype.ext (ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top p))

/-- The level of a positive real number. -/
def real (a : ℝ) (ha : 0 < a) : Level := ⟨ENNReal.ofReal a, ENNReal.ofReal_pos.2 ha⟩

theorem real_mono {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ b) : real a ha ≤ real b hb :=
  ENNReal.ofReal_le_ofReal h

theorem real_div {a : ℝ} (ha : 0 < a) {p : ℕ} (hp : 0 < p) :
    (real a ha).div p = real (a / p) (div_pos ha (Nat.cast_pos.2 hp)) :=
  Subtype.ext (by
    change ENNReal.ofReal a / p = ENNReal.ofReal (a / p)
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 hp), ENNReal.ofReal_natCast])

end Level

/-- The groups and maps of Section 4 on all levels, for one prime `p` and one field `k`:
`B a j = H^j(X_a, M; k)`, `A a j = H^j_T(X_a, M; k)`, `Y a b j = H^j_T(X_b, X_a; k)`, the
restrictions, the reversal, the Gysin sequence (4), the exact sequence of a triple, and the
restriction `ρ` to the fixed loops of `C_p`: `ρ a m j x` is the coefficient in `B (a/p) j` of the
power `u^i`, `m = j + 2 i`, of the image of `x`. -/
structure OddSystem (k : Type) [Field k] (p : ℕ) where
  B : Level → ℕ → Type
  A : Level → ℕ → Type
  Y : ∀ a b : Level, a ≤ b → ℕ → Type
  [gB : ∀ a j, AddCommGroup (B a j)]
  [mB : ∀ a j, Module k (B a j)]
  [gA : ∀ a j, AddCommGroup (A a j)]
  [mA : ∀ a j, Module k (A a j)]
  [gY : ∀ a b h j, AddCommGroup (Y a b h j)]
  [mY : ∀ a b h j, Module k (Y a b h j)]
  resB : ∀ {a b : Level} (_ : a ≤ b) (j : ℕ), B b j →ₗ[k] B a j
  resA : ∀ {a b : Level} (_ : a ≤ b) (j : ℕ), A b j →ₗ[k] A a j
  resB_comp : ∀ {a b c : Level} (h : a ≤ b) (h' : b ≤ c) (j : ℕ),
    (resB h j).comp (resB h' j) = resB (h.trans h') j
  RB : ∀ a j, B a j →ₗ[k] B a j
  RA : ∀ a j, A a j →ₗ[k] A a j
  RY : ∀ a b h j, Y a b h j →ₗ[k] Y a b h j
  RB_sq : ∀ a j, (RB a j).comp (RB a j) = LinearMap.id
  RA_sq : ∀ a j, (RA a j).comp (RA a j) = LinearMap.id
  RY_sq : ∀ a b h j, (RY a b h j).comp (RY a b h j) = LinearMap.id
  RB_resB : ∀ {a b : Level} (h : a ≤ b) (j : ℕ), (RB a j).comp (resB h j) = (resB h j).comp (RB b j)
  RA_resA : ∀ {a b : Level} (h : a ≤ b) (j : ℕ), (RA a j).comp (resA h j) = (resA h j).comp (RA b j)
  u : ∀ a j, A a j →ₗ[k] A a (j + 2)
  inn : ∀ a j, A a j →ₗ[k] B a j
  out : ∀ a j, B a (j + 1) →ₗ[k] A a j
  u_resA : ∀ {a b : Level} (h : a ≤ b) (j : ℕ),
    (u a j).comp (resA h j) = (resA h (j + 2)).comp (u b j)
  inn_resA : ∀ {a b : Level} (h : a ≤ b) (j : ℕ), (inn a j).comp (resA h j) = (resB h j).comp (inn b j)
  RA_u : ∀ a j, (RA a (j + 2)).comp (u a j) = -(u a j).comp (RA a j)
  RB_inn : ∀ a j, (RB a j).comp (inn a j) = (inn a j).comp (RA a j)
  RA_out : ∀ a j, (RA a j).comp (out a j) = -(out a j).comp (RB a (j + 1))
  ker_inn_zero : ∀ a, LinearMap.ker (inn a 0) = ⊥
  ker_inn_one : ∀ a, LinearMap.ker (inn a 1) = ⊥
  ker_inn_succ : ∀ a j, LinearMap.ker (inn a (j + 2)) = LinearMap.range (u a j)
  inn_zero_surjective : ∀ a, Function.Surjective (inn a 0)
  ker_out : ∀ a j, LinearMap.ker (out a j) = LinearMap.range (inn a (j + 1))
  range_out : ∀ a j, LinearMap.range (out a j) = LinearMap.ker (u a j)
  conn : ∀ {a b : Level} (h : a ≤ b) (j : ℕ), A a j →ₗ[k] Y a b h (j + 1)
  incl : ∀ {a b : Level} (h : a ≤ b) (j : ℕ), Y a b h j →ₗ[k] A b j
  RY_conn : ∀ {a b : Level} (h : a ≤ b) (j : ℕ),
    (RY a b h (j + 1)).comp (conn h j) = (conn h j).comp (RA a j)
  RA_incl : ∀ {a b : Level} (h : a ≤ b) (j : ℕ), (RA b j).comp (incl h j) = (incl h j).comp (RY a b h j)
  ker_incl_zero : ∀ {a b : Level} (h : a ≤ b), LinearMap.ker (incl h 0) = ⊥
  ker_conn : ∀ {a b : Level} (h : a ≤ b) (j : ℕ), LinearMap.ker (conn h j) = LinearMap.range (resA h j)
  ker_incl : ∀ {a b : Level} (h : a ≤ b) (j : ℕ),
    LinearMap.ker (incl h (j + 1)) = LinearMap.range (conn h j)
  ker_resA : ∀ {a b : Level} (h : a ≤ b) (j : ℕ), LinearMap.ker (resA h j) = LinearMap.range (incl h j)
  ρ : ∀ (a : Level) (m j : ℕ), A a m →ₗ[k] B (a.div p) j
  ρ_resA : ∀ {a b : Level} (h : a ≤ b) (m j : ℕ),
    (ρ a m j).comp (resA h m) = (resB (Level.div_mono h p) j).comp (ρ b m j)
  ρ_u : ∀ a m j, (ρ a (m + 2) j).comp (u a m) = ρ a m j
  ρ_support : ∀ a m j, (∀ i, m ≠ j + 2 * i) → ρ a m j = 0

attribute [instance] OddSystem.gB OddSystem.mB OddSystem.gA OddSystem.mA OddSystem.gY OddSystem.mY

/-- A linear map with finite kernel and finite target has a finite source. -/
theorem finite_of_ker {k V W : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] [Module.Finite k W] (f : V →ₗ[k] W) (h : Module.Finite k (LinearMap.ker f)) :
    Module.Finite k V := by
  have : Module.Finite k (V ⧸ LinearMap.ker f) :=
    Module.Finite.equiv f.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker f)

namespace OddSystem

variable {k : Type} [Field k] {p : ℕ} (Q : OddSystem k p)

/-! ### Finite generation and torsion -/

/-- The circle groups are finite in every degree. -/
theorem finite_A {a : Level} (h : ∀ j, Module.Finite k (Q.B a j)) : ∀ j, Module.Finite k (Q.A a j)
  | 0 => have := h 0; Module.Finite.of_injective (Q.inn a 0) (LinearMap.ker_eq_bot.1 (Q.ker_inn_zero a))
  | 1 => have := h 1; Module.Finite.of_injective (Q.inn a 1) (LinearMap.ker_eq_bot.1 (Q.ker_inn_one a))
  | j + 2 => by
    have := h (j + 2)
    have := finite_A h j
    refine finite_of_ker (Q.inn a (j + 2)) ?_
    rw [Q.ker_inn_succ]
    infer_instance

/-- Above the support of `B` the multiplication by `u` is bijective. -/
theorem u_bijective {a : Level} {j : ℕ} (h1 : Subsingleton (Q.B a (j + 1)))
    (h2 : Subsingleton (Q.B a (j + 2))) : Function.Bijective (Q.u a j) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, ← Q.range_out, LinearMap.range_eq_bot]
    exact LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero]
  · rw [← LinearMap.range_eq_top, ← Q.ker_inn_succ, LinearMap.ker_eq_top]
    exact LinearMap.ext fun x ↦ Subsingleton.elim _ _

/-- The powers of `u`. -/
abbrev pow (a : Level) (m j : ℕ) : Q.A a j →ₗ[k] Q.A a (j + 2 * m) := iterU (Q.A a) (Q.u a) m j

theorem pow_bijective {a : Level} {N : ℕ} (h : ∀ j, N ≤ j → Function.Bijective (Q.u a j)) (m : ℕ)
    {j : ℕ} (hj : N ≤ j) : Function.Bijective (Q.pow a m j) := by
  induction m with
  | zero => exact Function.bijective_id
  | succ m ih => exact (h (j + 2 * m) (by omega)).comp ih

theorem ρ_pow (a : Level) (m j i : ℕ) (x : Q.A a j) :
    Q.ρ a (j + 2 * m) i (Q.pow a m j x) = Q.ρ a j i x := by
  induction m with
  | zero => rfl
  | succ m ih => exact (LinearMap.congr_fun (Q.ρ_u a (j + 2 * m) i) _).trans ih

/-! ### Localization at one level -/

/-- **Localization (5)** at the level `a`, in the graded form: a class whose restriction to the
fixed loops vanishes is `u`-torsion, and every class `y` on the fixed loops is, after
multiplication by a power of `u`, the restriction of a class. -/
structure Localizes (a : Level) : Prop where
  torsion : ∀ m (x : Q.A a m), (∀ j, Q.ρ a m j x = 0) → ∃ i, Q.pow a i m x = 0
  onto : ∀ j (y : Q.B (a.div p) j), ∃ i, ∃ x : Q.A a (j + 2 * i),
    Q.ρ a (j + 2 * i) j x = y ∧ ∀ j' ≠ j, Q.ρ a (j + 2 * i) j' x = 0

variable {Q}

/-- In a high degree a class is determined by its restriction to the fixed loops. -/
theorem Localizes.eq_zero {a : Level} (h : Q.Localizes a) {N m : ℕ}
    (hu : ∀ j, N ≤ j → Function.Bijective (Q.u a j)) (hm : N ≤ m) (x : Q.A a m)
    (hx : ∀ j, Q.ρ a m j x = 0) : x = 0 := by
  obtain ⟨i, hi⟩ := h.torsion m x hx
  exact (Q.pow_bijective hu i hm).1 (hi.trans (map_zero _).symm)

/-- In a high degree every class on the fixed loops is a restriction. -/
theorem Localizes.exists_eq {a : Level} (h : Q.Localizes a) {N m j t : ℕ}
    (hu : ∀ j, N ≤ j → Function.Bijective (Q.u a j)) (hm : N ≤ m) (ht : m = j + 2 * t)
    (y : Q.B (a.div p) j) :
    ∃ x : Q.A a m, Q.ρ a m j x = y ∧ ∀ j' ≠ j, Q.ρ a m j' x = 0 := by
  obtain ⟨i, x, hx, hx'⟩ := h.onto j y
  have key : ∀ m' (_ : m' = m + 2 * i) (z : Q.A a m'),
      ∃ x' : Q.A a m, ∀ j', Q.ρ a m j' x' = Q.ρ a m' j' z := by
    rintro _ rfl z
    obtain ⟨x', rfl⟩ := (Q.pow_bijective hu i hm).2 z
    exact ⟨x', fun j' ↦ (Q.ρ_pow a i m j' x').symm⟩
  obtain ⟨x', hx''⟩ := key (j + 2 * i + 2 * t) (by omega) (Q.pow a t (j + 2 * i) x)
  refine ⟨x', by rw [hx'', Q.ρ_pow, hx], fun j' hj' ↦ by rw [hx'', Q.ρ_pow, hx' j' hj']⟩

variable (Q)

/-- The classes which extend to the whole space. -/
def ext (a : Level) (j : ℕ) : Submodule k (Q.B a j) := LinearMap.range (Q.resB a.le_top j)

/-- The degrees of the parity of `m` up to `m`. -/
def degrees (N ε : ℕ) : Finset ℕ := (Finset.range (2 * N + 2)).filter fun j ↦ j % 2 = ε % 2

theorem mem_degrees {N ε j : ℕ} : j ∈ degrees N ε ↔ j < 2 * N + 2 ∧ j % 2 = ε % 2 := by
  simp [degrees]

/-- The restriction to the fixed loops in the degree `2 N + ε`. -/
def fix (a : Level) (N ε : ℕ) :
    Q.A a (2 * N + ε % 2) →ₗ[k] ∀ j : degrees N ε, Q.B (a.div p) j.1 :=
  LinearMap.pi fun j ↦ Q.ρ a (2 * N + ε % 2) j.1

theorem fix_injective {a : Level} (h : Q.Localizes a) {N : ℕ} (ε : ℕ)
    (hu : ∀ j, 2 * N ≤ j → Function.Bijective (Q.u a j)) : Function.Injective (Q.fix a N ε) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  refine h.eq_zero hu (by omega) x fun j ↦ ?_
  by_cases hj : j ∈ degrees N ε
  · exact congrFun hx ⟨j, hj⟩
  · rw [Q.ρ_support, LinearMap.zero_apply]
    intro i hi
    exact hj (mem_degrees.2 ⟨by omega, by omega⟩)

theorem fix_surjective {a : Level} (h : Q.Localizes a) {N : ℕ} (ε : ℕ)
    (hu : ∀ j, 2 * N ≤ j → Function.Bijective (Q.u a j)) : Function.Surjective (Q.fix a N ε) := by
  classical
  rw [← LinearMap.range_eq_top, eq_top_iff]
  rintro y -
  rw [← Finset.univ_sum_single y]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  obtain ⟨hj1, hj2⟩ := mem_degrees.1 j.2
  obtain ⟨x, hx, hx'⟩ := h.exists_eq (m := 2 * N + ε % 2) (j := j.1)
    (t := (2 * N + ε % 2 - j.1) / 2) hu (by omega) (by omega) (y j)
  refine ⟨x, funext fun i ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; rw [Pi.single_eq_same]; exact hx
  · rw [Pi.single_eq_of_ne hij]; exact hx' _ fun h ↦ hij (Subtype.ext h)

theorem finrank_pi_degrees (a : Level) (N ε : ℕ) (V : ∀ j, Submodule k (Q.B a j))
    [∀ j, Module.Finite k (Q.B a j)] :
    Module.finrank k (∀ j : degrees N ε, V j.1) =
      ∑ j ∈ degrees N ε, Module.finrank k (V j) := by
  rw [Module.finrank_pi_fintype]
  exact Finset.sum_coe_sort (degrees N ε) fun j ↦ Module.finrank k (V j)

theorem resB_mem_ext {a c : Level} (h : a ≤ c) (hc : c = Level.top) (j : ℕ) (z : Q.B c j) :
    Q.resB h j z ∈ Q.ext a j := by
  subst hc
  exact ⟨z, rfl⟩

/-- The data of Lemma 4.2 at one level. -/
def cutData {a : Level} (N ε : ℕ) (hf : ∀ j, Module.Finite k (Q.B a j))
    (hf' : ∀ j, Module.Finite k (Q.B (a.div p) j)) (hz : ∀ j ≥ 2 * N, Subsingleton (Q.B a j))
    (hz' : ∀ j ≥ 2 * N, Subsingleton (Q.B (a.div p) j)) (hloc : Q.Localizes a)
    (lift : ∀ j, j % 2 = ε % 2 → Function.Surjective (Q.inn Level.top j)) : OddGysinCutData k ε :=
  have hu : ∀ j, 2 * N ≤ j → Function.Bijective (Q.u a j) := fun j hj ↦
    Q.u_bijective (hz _ (by omega)) (hz _ (by omega))
  { N_top := N
    B_a := Q.B a
    B_fixed := Q.B (a.div p)
    A_a := Q.A a
    B_a_add := inferInstance
    B_a_mod := inferInstance
    B_a_fin := hf
    B_fixed_add := inferInstance
    B_fixed_mod := inferInstance
    B_fixed_fin := hf'
    A_a_add := inferInstance
    A_a_mod := inferInstance
    A_a_fin := Q.finite_A hf
    u := Q.u a
    u_bij_high := hu
    B_a_zero_high := fun j hj ↦ hz j (by omega)
    B_fixed_zero_high := fun j hj ↦ hz' j (by omega)
    gysin_in := Q.inn a
    gysin_out := Q.out a
    gysin_in_ker_zero := Q.ker_inn_zero a
    gysin_in_ker_one := Q.ker_inn_one a
    gysin_in_ker_succ := Q.ker_inn_succ a
    gysin_in_surj_zero := Q.inn_zero_surjective a
    gysin_exact_mid := Q.ker_out a
    gysin_out_range := Q.range_out a
    V_a := Q.ext a
    V_fixed := Q.ext (a.div p)
    W := fun j ↦ LinearMap.range (Q.resA a.le_top j)
    u_preserves_W := by
      rintro j _ ⟨x, rfl⟩
      exact ⟨Q.u _ j x, (LinearMap.congr_fun (Q.u_resA a.le_top j) x).symm⟩
    global_lift_onto := by
      rintro j hj _ ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := lift j hj y
      exact ⟨_, ⟨x, rfl⟩, LinearMap.congr_fun (Q.inn_resA a.le_top j) x⟩
    loc_total := by
      rw [(LinearEquiv.ofBijective (Q.fix a N ε)
        ⟨Q.fix_injective hloc ε hu, Q.fix_surjective hloc ε hu⟩).finrank_eq]
      rw [Module.finrank_pi_fintype]
      exact Finset.sum_coe_sort (degrees N ε) fun j ↦ Module.finrank k (Q.B (a.div p) j)
    loc_W := by
      rw [← degrees, ← Q.finrank_pi_degrees (a.div p) N ε (Q.ext (a.div p))]
      have := Q.finite_A hf
      let f : LinearMap.range (Q.resA a.le_top (2 * N + ε % 2)) →ₗ[k]
          ∀ j : degrees N ε, Q.ext (a.div p) j.1 := LinearMap.pi fun j ↦
        ((Q.ρ a (2 * N + ε % 2) j.1).comp (Submodule.subtype _)).codRestrict _ (by
          rintro ⟨_, x, rfl⟩
          have := LinearMap.congr_fun (Q.ρ_resA a.le_top (2 * N + ε % 2) j.1) x
          simp only [LinearMap.comp_apply, Submodule.subtype_apply] at this ⊢
          rw [this]
          exact Q.resB_mem_ext _ (Level.div_top p) j.1 _)
      refine LinearMap.finrank_le_finrank_of_injective (f := f) ?_
      intro x y hxy
      refine Subtype.ext (Q.fix_injective hloc ε hu (funext fun j ↦ ?_))
      exact congrArg Subtype.val (congrFun hxy j) }

end OddSystem

end RecipLen.Odd
