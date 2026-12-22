-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Sphere3.Theory

/-!
The groups for the reversal, for the reversal with the half turn, and for O(2), with the
characteristic operators and the Gysin sequences, on an ordered family of invariant subsets.
First consequences: vanishing, dimensions, and multiplication by the characteristic classes.
-/

@[expose] public section

noncomputable section

namespace RecipLen

/-- The cohomology groups used in the reflection argument, on one ordered family `L` of invariant
subsets: ordinary cohomology `E`, Borel cohomology for the reversal `R`, for the reversal and the
half turn `K`, and for `G = O(2)`, the restrictions to subgroups, and the operation `D` which
takes a subset to its preimage under doubling of loops. -/
structure ReflectionGroups (L : Type) [Preorder L] where
  E : Coh (ZMod 2) L
  R : Coh (ZMod 2) L
  K : Coh (ZMod 2) L
  G : Coh (ZMod 2) L
  KR : ∀ {a b : L} (h : a ≤ b) (j : ℕ), K.H h j →ₗ[ZMod 2] R.H h j
  GK : ∀ {a b : L} (h : a ≤ b) (j : ℕ), G.H h j →ₗ[ZMod 2] K.H h j
  GK_res : ∀ {a b a' b' : L} (h : a ≤ b) (h' : a' ≤ b') (ha : a ≤ a') (hb : b ≤ b') (j : ℕ)
    (x : G.H h' j), GK h j (G.res h h' ha hb j x) = K.res h h' ha hb j (GK h' j x)
  KR_res : ∀ {a b a' b' : L} (h : a ≤ b) (h' : a' ≤ b') (ha : a ≤ a') (hb : b ≤ b') (j : ℕ)
    (x : K.H h' j), KR h j (K.res h h' ha hb j x) = R.res h h' ha hb j (KR h' j x)
  D : L → L
  mono : Monotone D
  /-- the subsets on which the half turn acts trivially -/
  fixed : L → Prop

/-- The restriction from `O(2)` to the reversal. -/
def ReflectionGroups.GR {L : Type} [Preorder L] (Q : ReflectionGroups L) {a b : L} (h : a ≤ b)
    (j : ℕ) : Q.G.H h j →ₗ[ZMod 2] Q.R.H h j := (Q.KR h j).comp (Q.GK h j)

/-- **The characteristic operators and their exact sequences.**
`w` is the character of the reversal, `v` the character of the half turn, `U` the second
Stiefel-Whitney class of the plane representation of `O(2)`, `η` the pullback of the generator of
`H³(M)` by evaluation at zero (written `h` in the text). The sequences are the Gysin sequences
(4.2) to (4.5) of [CROSS, pp. 34-35], valid for every invariant pair and natural (textbook:
Milnor-Stasheff, Characteristic Classes, Theorem 12.2 with its version modulo 2, and
Corollary 12.3). `ε h q l x` is the
coefficient of `v^(q-l)` in the restriction of `x` to the loops fixed by the half turn, where the
half turn acts trivially, so that the groups are those of the reversal with a free variable `v`
(textbook: Künneth theorem, Hatcher, Theorem 3.15 and 3.18, for the product with `ℝP^∞`); the fixed
loops are identified with all loops by doubling. -/
structure ReflectionCalculus {L : Type} [Preorder L] (Q : ReflectionGroups L) where
  w : ∀ {a b : L} (h : a ≤ b) (j : ℕ), Q.R.H h j →ₗ[ZMod 2] Q.R.H h (j + 1)
  w_res : ∀ {a b a' b' : L} (h : a ≤ b) (h' : a' ≤ b') (ha : a ≤ a') (hb : b ≤ b') (j : ℕ)
    (x : Q.R.H h' j), w h j (Q.R.res h h' ha hb j x) = Q.R.res h h' ha hb (j + 1) (w h' j x)
  w_δ : ∀ {a b c : L} (h : a ≤ b) (h' : b ≤ c) (j : ℕ) (x : Q.R.H h j),
    w h' (j + 1) (Q.R.δ h h' j x) = Q.R.δ h h' (j + 1) (w h j x)
  η : ∀ {a b : L} (h : a ≤ b) (j : ℕ), Q.R.H h j →ₗ[ZMod 2] Q.R.H h (j + 3)
  η_res : ∀ {a b a' b' : L} (h : a ≤ b) (h' : a' ≤ b') (ha : a ≤ a') (hb : b ≤ b') (j : ℕ)
    (x : Q.R.H h' j), η h j (Q.R.res h h' ha hb j x) = Q.R.res h h' ha hb (j + 3) (η h' j x)
  η_w : ∀ {a b : L} (h : a ≤ b) (j : ℕ) (x : Q.R.H h j),
    η h (j + 1) (w h j x) = w h (j + 3) (η h j x)
  v : ∀ {a b : L} (h : a ≤ b) (j : ℕ), Q.K.H h j →ₗ[ZMod 2] Q.K.H h (j + 1)
  wK : ∀ {a b : L} (h : a ≤ b) (j : ℕ), Q.K.H h j →ₗ[ZMod 2] Q.K.H h (j + 1)
  U : ∀ {a b : L} (h : a ≤ b) (j : ℕ), Q.G.H h j →ₗ[ZMod 2] Q.G.H h (j + 2)
  U_res : ∀ {a b a' b' : L} (h : a ≤ b) (h' : a' ≤ b') (ha : a ≤ a') (hb : b ≤ b') (j : ℕ)
    (x : Q.G.H h' j), U h j (Q.G.res h h' ha hb j x) = Q.G.res h h' ha hb (j + 2) (U h' j x)
  /-- (4.4): `H_R^(j-1) → H_R^j → H^j → H_R^j → H_R^(j+1)` -/
  toE : ∀ {a b : L} (h : a ≤ b) (j : ℕ), Q.R.H h j →ₗ[ZMod 2] Q.E.H h j
  fromE : ∀ {a b : L} (h : a ≤ b) (j : ℕ), Q.E.H h j →ₗ[ZMod 2] Q.R.H h j
  ker_toE_zero : ∀ {a b : L} (h : a ≤ b), LinearMap.ker (toE h 0) = ⊥
  ker_toE : ∀ {a b : L} (h : a ≤ b) (j : ℕ), LinearMap.ker (toE h (j + 1)) = LinearMap.range (w h j)
  ker_fromE : ∀ {a b : L} (h : a ≤ b) (j : ℕ), LinearMap.ker (fromE h j) = LinearMap.range (toE h j)
  ker_w : ∀ {a b : L} (h : a ≤ b) (j : ℕ), LinearMap.ker (w h j) = LinearMap.range (fromE h j)
  /-- (4.5): `H_K^(j-1) → H_K^j → H_R^j → H_K^j → H_K^(j+1)` -/
  RK : ∀ {a b : L} (h : a ≤ b) (j : ℕ), Q.R.H h j →ₗ[ZMod 2] Q.K.H h j
  ker_KR_zero : ∀ {a b : L} (h : a ≤ b), LinearMap.ker (Q.KR h 0) = ⊥
  ker_KR : ∀ {a b : L} (h : a ≤ b) (j : ℕ),
    LinearMap.ker (Q.KR h (j + 1)) = LinearMap.range (v h j)
  ker_RK : ∀ {a b : L} (h : a ≤ b) (j : ℕ), LinearMap.ker (RK h j) = LinearMap.range (Q.KR h j)
  ker_v : ∀ {a b : L} (h : a ≤ b) (j : ℕ), LinearMap.ker (v h j) = LinearMap.range (RK h j)
  /-- (4.3): `0 → H_G^j → H_K^j → H_G^(j-1) → 0` -/
  KG : ∀ {a b : L} (h : a ≤ b) (j : ℕ), Q.K.H h (j + 1) →ₗ[ZMod 2] Q.G.H h j
  KG_res : ∀ {a b a' b' : L} (h : a ≤ b) (h' : a' ≤ b') (ha : a ≤ a') (hb : b ≤ b') (j : ℕ)
    (x : Q.K.H h' (j + 1)),
    KG h j (Q.K.res h h' ha hb (j + 1) x) = Q.G.res h h' ha hb j (KG h' j x)
  ker_GK : ∀ {a b : L} (h : a ≤ b) (j : ℕ), LinearMap.ker (Q.GK h j) = ⊥
  ker_KG : ∀ {a b : L} (h : a ≤ b) (j : ℕ),
    LinearMap.ker (KG h j) = LinearMap.range (Q.GK h (j + 1))
  range_KG : ∀ {a b : L} (h : a ≤ b) (j : ℕ), LinearMap.range (KG h j) = ⊤
  /-- (4.2): `H_G^(j-2) → H_G^j → H_R^j → H_G^(j-1) → H_G^(j+1)` -/
  RG : ∀ {a b : L} (h : a ≤ b) (j : ℕ), Q.R.H h (j + 1) →ₗ[ZMod 2] Q.G.H h j
  ker_GR_zero : ∀ {a b : L} (h : a ≤ b), LinearMap.ker (Q.GR h 0) = ⊥
  ker_GR_one : ∀ {a b : L} (h : a ≤ b), LinearMap.ker (Q.GR h 1) = ⊥
  ker_GR : ∀ {a b : L} (h : a ≤ b) (j : ℕ),
    LinearMap.ker (Q.GR h (j + 2)) = LinearMap.range (U h j)
  range_GR_zero : ∀ {a b : L} (h : a ≤ b), LinearMap.range (Q.GR h 0) = ⊤
  ker_RG : ∀ {a b : L} (h : a ≤ b) (j : ℕ),
    LinearMap.ker (RG h j) = LinearMap.range (Q.GR h (j + 1))
  ker_U : ∀ {a b : L} (h : a ≤ b) (j : ℕ), LinearMap.ker (U h j) = LinearMap.range (RG h j)
  /-- the normalized restriction to the loops fixed by the half turn -/
  ε : ∀ {a b : L} (h : a ≤ b) (q l : ℕ), Q.K.H h q →ₗ[ZMod 2] Q.R.H (Q.mono h) l
  ε_res : ∀ {a b a' b' : L} (h : a ≤ b) (h' : a' ≤ b') (ha : a ≤ a') (hb : b ≤ b') (q l : ℕ)
    (x : Q.K.H h' q), ε h q l (Q.K.res h h' ha hb q x) =
      Q.R.res (Q.mono h) (Q.mono h') (Q.mono ha) (Q.mono hb) l (ε h' q l x)
  ε_δ_zero : ∀ {a b c : L} (h : a ≤ b) (h' : b ≤ c) (q : ℕ) (x : Q.K.H h q),
    ε h' (q + 1) 0 (Q.K.δ h h' q x) = 0
  ε_δ : ∀ {a b c : L} (h : a ≤ b) (h' : b ≤ c) (q l : ℕ) (x : Q.K.H h q),
    ε h' (q + 1) (l + 1) (Q.K.δ h h' q x) = Q.R.δ (Q.mono h) (Q.mono h') l (ε h q l x)
  ε_v : ∀ {a b : L} (h : a ≤ b) (q l : ℕ) (x : Q.K.H h q), ε h (q + 1) l (v h q x) = ε h q l x
  ε_wK_zero : ∀ {a b : L} (h : a ≤ b) (q : ℕ) (x : Q.K.H h q), ε h (q + 1) 0 (wK h q x) = 0
  ε_wK : ∀ {a b : L} (h : a ≤ b) (q l : ℕ) (x : Q.K.H h q),
    ε h (q + 1) (l + 1) (wK h q x) = w (Q.mono h) l (ε h q l x)
  /-- on subsets of the fixed loops the normalized restriction is the Künneth isomorphism -/
  ε_fixed : ∀ {a b : L} (h : a ≤ b), Q.fixed b → ∀ q,
    Function.Bijective fun (x : Q.K.H h q) (l : Fin (q + 1)) ↦ ε h q l x

/-! ### General facts on exact sequences of a triple -/

theorem finite_of_ker_range {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [Module.Finite k W] (f : V →ₗ[k] W)
    (h : Module.Finite k (LinearMap.ker f)) : Module.Finite k V := by
  have : Module.Finite k (V ⧸ LinearMap.ker f) := Module.Finite.equiv f.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker f)

theorem ker_eq_top_of_subsingleton {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [Subsingleton W] (f : V →ₗ[k] W) : LinearMap.ker f = ⊤ :=
  LinearMap.ker_eq_top.2 (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)

theorem range_eq_bot_of_subsingleton {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [Subsingleton V] (f : V →ₗ[k] W) : LinearMap.range f = ⊥ :=
  LinearMap.range_eq_bot.2 (LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero])

namespace Coh

variable {k : Type} [Field k] {L : Type} [Preorder L] (T : Coh k L)

/-- Groups of equal pairs. -/
theorem subsingleton_congr {a b a' b' : L} (h : a ≤ b) (h' : a' ≤ b') (ha : a = a') (hb : b = b')
    (j : ℕ) (H : Subsingleton (T.H h' j)) : Subsingleton (T.H h j) := by
  subst ha hb
  exact H

theorem finrank_congr {a b a' b' : L} (h : a ≤ b) (h' : a' ≤ b') (ha : a = a') (hb : b = b')
    (j : ℕ) : Module.finrank k (T.H h j) = Module.finrank k (T.H h' j) := by
  subst ha hb
  rfl

theorem finite_congr {a b a' b' : L} (h : a ≤ b) (h' : a' ≤ b') (ha : a = a') (hb : b = b')
    (j : ℕ) (H : Module.Finite k (T.H h' j)) : Module.Finite k (T.H h j) := by
  subst ha hb
  exact H

theorem res_bijective_congr {a b a' b' : L} (h : a ≤ b) (h' : a' ≤ b') (ha : a = a') (hb : b = b')
    (ha' : a ≤ a') (hb' : b ≤ b') (j : ℕ) : Function.Bijective (T.res h h' ha' hb' j) := by
  subst ha hb
  exact ⟨fun x y hxy ↦ by rwa [T.res_self, T.res_self] at hxy, fun x ↦ ⟨x, T.res_self _ _ _ _ _⟩⟩

variable {a b c : L} (h : a ≤ b) (h' : b ≤ c)

/-- `H(c, b) → H(c, a)` is bijective when `H(b, a) = 0`. -/
theorem incl_bijective (hz : ∀ j, Subsingleton (T.H h j)) (j : ℕ) :
    Function.Bijective (T.res (h.trans h') h' h le_rfl j) := by
  constructor
  · rw [← LinearMap.ker_eq_bot]
    cases j with
    | zero => exact T.ker_incl_zero h h'
    | succ j =>
      have := hz j
      rw [T.ker_incl]
      exact range_eq_bot_of_subsingleton _
  · have := hz j
    rw [← LinearMap.range_eq_top, ← T.ker_res]
    exact ker_eq_top_of_subsingleton _

/-- `H(c, a) → H(b, a)` is bijective in degree `j` when `H(c, b) = 0` in degrees `j`, `j + 1`. -/
theorem res_bijective (j : ℕ) (h0 : Subsingleton (T.H h' j)) (h1 : Subsingleton (T.H h' (j + 1))) :
    Function.Bijective (T.res h (h.trans h') le_rfl h' j) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, T.ker_res]
    exact range_eq_bot_of_subsingleton _
  · rw [← LinearMap.range_eq_top, ← T.ker_δ]
    exact ker_eq_top_of_subsingleton _

theorem subsingleton_total (j : ℕ) (h0 : Subsingleton (T.H h j)) (h1 : Subsingleton (T.H h' j)) :
    Subsingleton (T.H (h.trans h') j) := by
  have : LinearMap.ker (T.res h (h.trans h') le_rfl h' j) = ⊤ := ker_eq_top_of_subsingleton _
  rw [T.ker_res, range_eq_bot_of_subsingleton] at this
  exact (Submodule.subsingleton_iff k).1 (subsingleton_of_bot_eq_top this)

theorem finite_total (j : ℕ) (h0 : Module.Finite k (T.H h j)) (h1 : Module.Finite k (T.H h' j)) :
    Module.Finite k (T.H (h.trans h') j) := by
  refine finite_of_ker_range (T.res h (h.trans h') le_rfl h' j) ?_
  rw [T.ker_res]
  infer_instance

theorem finrank_total_le (j : ℕ) (h0 : Module.Finite k (T.H h j))
    (h1 : Module.Finite k (T.H h' j)) : Module.finrank k (T.H (h.trans h') j) ≤
      Module.finrank k (T.H h j) + Module.finrank k (T.H h' j) := by
  have := T.finite_total h h' j h0 h1
  have e := LinearMap.finrank_range_add_finrank_ker (T.res h (h.trans h') le_rfl h' j)
  have e1 := Submodule.finrank_le (LinearMap.range (T.res h (h.trans h') le_rfl h' j))
  have e2 := LinearMap.finrank_range_le (T.res (h.trans h') h' h le_rfl j)
  rw [T.ker_res] at e
  omega

/-- A class on the middle set that vanishes on the smaller one comes from the pair. -/
theorem exists_of_res_eq_zero (j : ℕ) {x : T.H (h.trans h') j}
    (hx : T.res h (h.trans h') le_rfl h' j x = 0) :
    ∃ y, T.res (h.trans h') h' h le_rfl j y = x := by
  have : x ∈ LinearMap.ker (T.res h (h.trans h') le_rfl h' j) := hx
  rw [T.ker_res] at this
  exact this

theorem res_incl (j : ℕ) (y : T.H h' j) :
    T.res h (h.trans h') le_rfl h' j (T.res (h.trans h') h' h le_rfl j y) = 0 := by
  have : T.res (h.trans h') h' h le_rfl j y ∈ LinearMap.ker (T.res h (h.trans h') le_rfl h' j) := by
    rw [T.ker_res]; exact ⟨y, rfl⟩
  exact this

theorem δ_res_self (j : ℕ) (y : T.H (h.trans h') j) :
    T.δ h h' j (T.res h (h.trans h') le_rfl h' j y) = 0 := by
  have : T.res h (h.trans h') le_rfl h' j y ∈ LinearMap.ker (T.δ h h' j) := by
    rw [T.ker_δ]; exact ⟨y, rfl⟩
  exact this

theorem exists_of_δ_eq_zero (j : ℕ) {x : T.H h j} (hx : T.δ h h' j x = 0) :
    ∃ y, T.res h (h.trans h') le_rfl h' j y = x := by
  have : x ∈ LinearMap.ker (T.δ h h' j) := hx
  rw [T.ker_δ] at this
  exact this

theorem incl_δ (j : ℕ) (y : T.H h j) :
    T.res (h.trans h') h' h le_rfl (j + 1) (T.δ h h' j y) = 0 := by
  have : T.δ h h' j y ∈ LinearMap.ker (T.res (h.trans h') h' h le_rfl (j + 1)) := by
    rw [T.ker_incl]; exact ⟨y, rfl⟩
  exact this

theorem exists_of_incl_eq_zero (j : ℕ) {x : T.H h' (j + 1)}
    (hx : T.res (h.trans h') h' h le_rfl (j + 1) x = 0) : ∃ y, T.δ h h' j y = x := by
  have : x ∈ LinearMap.ker (T.res (h.trans h') h' h le_rfl (j + 1)) := hx
  rw [T.ker_incl] at this
  exact this

theorem incl_zero_injective {x : T.H h' 0} (hx : T.res (h.trans h') h' h le_rfl 0 x = 0) :
    x = 0 := by
  have : x ∈ LinearMap.ker (T.res (h.trans h') h' h le_rfl 0) := hx
  rwa [T.ker_incl_zero, Submodule.mem_bot] at this

end Coh

/-! ### First consequences of the Gysin sequences -/

namespace ReflectionCalculus

variable {L : Type} [Preorder L] {Q : ReflectionGroups L} (C : ReflectionCalculus Q)
  {a b : L} (h : a ≤ b)
include C

theorem w_injective (j : ℕ) (hz : Subsingleton (Q.E.H h j)) : Function.Injective (C.w h j) := by
  rw [← LinearMap.ker_eq_bot, C.ker_w]
  exact range_eq_bot_of_subsingleton _

theorem w_surjective (j : ℕ) (hz : Subsingleton (Q.E.H h (j + 1))) :
    Function.Surjective (C.w h j) := by
  rw [← LinearMap.range_eq_top, ← C.ker_toE]
  exact ker_eq_top_of_subsingleton _

theorem v_injective (j : ℕ) (hz : Subsingleton (Q.R.H h j)) : Function.Injective (C.v h j) := by
  rw [← LinearMap.ker_eq_bot, C.ker_v]
  exact range_eq_bot_of_subsingleton _

theorem v_surjective (j : ℕ) (hz : Subsingleton (Q.R.H h (j + 1))) :
    Function.Surjective (C.v h j) := by
  rw [← LinearMap.range_eq_top, ← C.ker_KR]
  exact ker_eq_top_of_subsingleton _

theorem R_subsingleton (j : ℕ) (hz : ∀ i ≤ j, Subsingleton (Q.E.H h i)) :
    Subsingleton (Q.R.H h j) := by
  induction j with
  | zero =>
    have := hz 0 le_rfl
    exact (LinearMap.ker_eq_bot.1 (C.ker_toE_zero h)).subsingleton
  | succ j ih =>
    have := ih fun i hi ↦ hz i (by omega)
    exact (C.w_surjective h j (hz _ le_rfl)).subsingleton

theorem K_subsingleton (j : ℕ) (hz : ∀ i ≤ j, Subsingleton (Q.R.H h i)) :
    Subsingleton (Q.K.H h j) := by
  induction j with
  | zero =>
    have := hz 0 le_rfl
    exact (LinearMap.ker_eq_bot.1 (C.ker_KR_zero h)).subsingleton
  | succ j ih =>
    have := ih fun i hi ↦ hz i (by omega)
    exact (C.v_surjective h j (hz _ le_rfl)).subsingleton

theorem R_finite (j : ℕ) (hz : ∀ i ≤ j, Module.Finite (ZMod 2) (Q.E.H h i)) :
    Module.Finite (ZMod 2) (Q.R.H h j) := by
  induction j with
  | zero =>
    have := hz 0 le_rfl
    exact Module.Finite.of_injective _ (LinearMap.ker_eq_bot.1 (C.ker_toE_zero h))
  | succ j ih =>
    have := ih fun i hi ↦ hz i (by omega)
    have := hz _ le_rfl
    refine finite_of_ker_range (C.toE h (j + 1)) ?_
    rw [C.ker_toE]
    infer_instance

theorem K_finite (j : ℕ) (hz : ∀ i ≤ j, Module.Finite (ZMod 2) (Q.R.H h i)) :
    Module.Finite (ZMod 2) (Q.K.H h j) := by
  induction j with
  | zero =>
    have := hz 0 le_rfl
    exact Module.Finite.of_injective _ (LinearMap.ker_eq_bot.1 (C.ker_KR_zero h))
  | succ j ih =>
    have := ih fun i hi ↦ hz i (by omega)
    have := hz _ le_rfl
    refine finite_of_ker_range (Q.KR h (j + 1)) ?_
    rw [C.ker_KR]
    infer_instance

theorem G_finite (j : ℕ) (hz : Module.Finite (ZMod 2) (Q.K.H h j)) :
    Module.Finite (ZMod 2) (Q.G.H h j) :=
  Module.Finite.of_injective _ (LinearMap.ker_eq_bot.1 (C.ker_GK h j))

theorem finrank_R_succ_le (hz : ∀ i, Module.Finite (ZMod 2) (Q.E.H h i)) (j : ℕ) :
    Module.finrank (ZMod 2) (Q.R.H h (j + 1)) ≤
      Module.finrank (ZMod 2) (Q.R.H h j) + Module.finrank (ZMod 2) (Q.E.H h (j + 1)) := by
  have := C.R_finite h j fun i _ ↦ hz i
  have := C.R_finite h (j + 1) fun i _ ↦ hz i
  have := hz (j + 1)
  have e := LinearMap.finrank_range_add_finrank_ker (C.toE h (j + 1))
  have e1 := Submodule.finrank_le (LinearMap.range (C.toE h (j + 1)))
  have e2 := LinearMap.finrank_range_le (C.w h j)
  rw [C.ker_toE] at e
  omega

theorem finrank_R_zero_le (hz : Module.Finite (ZMod 2) (Q.E.H h 0)) :
    Module.finrank (ZMod 2) (Q.R.H h 0) ≤ Module.finrank (ZMod 2) (Q.E.H h 0) :=
  LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 (C.ker_toE_zero h))

/-- The rank for the group with the half turn is at most the total rank for the reversal. -/
theorem finrank_K_le (hz : ∀ i, Module.Finite (ZMod 2) (Q.R.H h i)) (j : ℕ) :
    Module.finrank (ZMod 2) (Q.K.H h j) ≤
      ∑ i ∈ Finset.range (j + 1), Module.finrank (ZMod 2) (Q.R.H h i) := by
  induction j with
  | zero =>
    have := hz 0
    simpa using LinearMap.finrank_le_finrank_of_injective
      (LinearMap.ker_eq_bot.1 (C.ker_KR_zero h))
  | succ j ih =>
    have := C.K_finite h j fun i _ ↦ hz i
    have := C.K_finite h (j + 1) fun i _ ↦ hz i
    have := hz (j + 1)
    have e := LinearMap.finrank_range_add_finrank_ker (Q.KR h (j + 1))
    have e1 := Submodule.finrank_le (LinearMap.range (Q.KR h (j + 1)))
    have e2 := LinearMap.finrank_range_le (C.v h j)
    rw [C.ker_KR] at e
    rw [Finset.sum_range_succ]
    omega

end ReflectionCalculus

end RecipLen
