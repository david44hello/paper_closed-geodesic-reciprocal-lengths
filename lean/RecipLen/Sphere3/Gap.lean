-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Sphere3.Doubling

/-!
Classes in a gap: multiplication by `w` is an isomorphism on the classes that do not extend, a
surviving class gives a long chain, and a long chain forces a large potential.
-/

@[expose] public section

noncomputable section

namespace RecipLen

namespace ReflectionCalculus

variable {L : Type} [Preorder L] {Q : ReflectionGroups L} (C : ReflectionCalculus Q)

/-! ### Powers of the operators -/

section Powers

variable {a b : L} (h : a ≤ b)

/-- `w^s` on the groups for the reversal. -/
def wPow (l : ℕ) : ∀ s, Q.R.H h l →ₗ[ZMod 2] Q.R.H h (l + s)
  | 0 => LinearMap.id
  | s + 1 => (C.w h (l + s)).comp (wPow l s)

/-- `w^s` on the groups for the reversal and the half turn. -/
def wKPow (q : ℕ) : ∀ s, Q.K.H h q →ₗ[ZMod 2] Q.K.H h (q + s)
  | 0 => LinearMap.id
  | s + 1 => (C.wK h (q + s)).comp (wKPow q s)

/-- `v^r` on the groups for the reversal and the half turn. -/
def vPow (q : ℕ) : ∀ r, Q.K.H h q →ₗ[ZMod 2] Q.K.H h (q + r)
  | 0 => LinearMap.id
  | r + 1 => (C.v h (q + r)).comp (vPow q r)

theorem ε_vPow (q l r : ℕ) (x : Q.K.H h q) : C.ε h (q + r) l (C.vPow h q r x) = C.ε h q l x := by
  induction r with
  | zero => rfl
  | succ r ih => exact (C.ε_v h (q + r) l _).trans ih

theorem ε_wKPow_lt (q s : ℕ) (x : Q.K.H h q) : ∀ l < s, C.ε h (q + s) l (C.wKPow h q s x) = 0 := by
  induction s with
  | zero => exact fun l hl ↦ absurd hl (Nat.not_lt_zero l)
  | succ s ih =>
    intro l hl
    cases l with
    | zero => exact C.ε_wK_zero h (q + s) _
    | succ l =>
      refine (C.ε_wK h (q + s) l _).trans ?_
      rw [ih l (by omega), map_zero]

theorem ε_wKPow (q l s : ℕ) (x : Q.K.H h q) :
    C.ε h (q + s) (l + s) (C.wKPow h q s x) = C.wPow (Q.mono h) l s (C.ε h q l x) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    refine (C.ε_wK h (q + s) (l + s) _).trans ?_
    rw [ih]
    rfl

theorem wPow_chain {l s : ℕ} {y : ∀ l, Q.R.H h l}
    (hy : ∀ i, l ≤ i → i < l + s → C.w h i (y i) = y (i + 1)) : C.wPow h l s (y l) = y (l + s) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    change C.w h (l + s) (C.wPow h l s (y l)) = _
    rw [ih fun i h1 h2 ↦ hy i h1 (by omega)]
    exact hy (l + s) (by omega) (by omega)

end Powers

/-! ### A long chain forces a large potential -/

section Chain

variable {a b : L} (h : a ≤ b)

theorem finrank_map_le_of_ker {k V W W' : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W'] [Module.Finite k V]
    (f : V →ₗ[k] W) (g : V →ₗ[k] W') (S : Submodule k V) (H : ∀ x ∈ S, g x = 0 → f x = 0) :
    Module.finrank k (S.map f) ≤ Module.finrank k (S.map g) := by
  have e1 := finrank_map_add_inf_ker f S
  have e2 := finrank_map_add_inf_ker g S
  have e3 : Module.finrank k (LinearMap.ker g ⊓ S : Submodule k V) ≤
      Module.finrank k (LinearMap.ker f ⊓ S : Submodule k V) :=
    Submodule.finrank_mono fun x hx ↦ ⟨H x hx.2 hx.1, hx.2⟩
  omega

/-- **A surviving class forces many kernels**. `y` is a chain of nonzero classes
`y (l + 1) = w (y l)` at the half cut, `m` of its members lie in degrees at most `k`, and
multiplication by `w^s` moves them above `k'`. Then the potential at `k'` is at least `m` minus the
potential at `k`. -/
theorem pot_of_chain [fb : ∀ l, Module.Finite (ZMod 2) (Q.R.H (Q.mono h) l)]
    [gb : ∀ l, Module.Finite (ZMod 2) (Q.K.H h l)]
    {k k' J₁ J₁' p m s : ℕ} (y : ∀ l, Q.R.H (Q.mono h) l)
    (hy : ∀ l, p ≤ l → l < p + m + s → C.w (Q.mono h) l (y l) = y (l + 1))
    (hne : ∀ l, p ≤ l → l < p + m + s → y l ≠ 0)
    (h1 : p + m ≤ k + 1) (h2 : k' < p + s) (h3 : J₁ + s ≤ J₁') :
    m - C.pot h k J₁ ≤ C.pot h k' J₁' := by
  classical
  let φ : (Fin m → ZMod 2) →ₗ[ZMod 2] Q.R.Low (Q.mono h) k := LinearMap.pi fun l ↦
    if hl : p ≤ (l : ℕ) ∧ (l : ℕ) < p + m then
      (LinearMap.toSpanSingleton (ZMod 2) _ (y l)).comp (LinearMap.proj ⟨l - p, by omega⟩) else 0
  have hφ : ∀ c (l : Fin (k + 1)), φ c l = if hl : p ≤ (l : ℕ) ∧ (l : ℕ) < p + m then
      c ⟨l - p, by omega⟩ • y l else 0 := by
    intro c l
    simp only [φ, LinearMap.pi_apply]
    split_ifs <;> rfl
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero _).2 fun c hc ↦ funext fun i ↦ ?_
    have e := congrFun hc ⟨p + i, by omega⟩
    rw [hφ, dite_eq_left (show p ≤ p + (i : ℕ) ∧ p + (i : ℕ) < p + m by omega)] at e
    have e2 := (smul_eq_zero.1 e).resolve_right (hne _ (by change p ≤ p + (i : ℕ); omega)
      (by change p + (i : ℕ) < _; omega))
    have e3 : (⟨p + (i : ℕ) - p, by omega⟩ : Fin m) = i := Fin.ext (by simp)
    rwa [e3] at e2
  have hrank : Module.finrank (ZMod 2) (LinearMap.range φ) = m := by
    rw [LinearMap.finrank_range_of_inj hinj]
    simp
  have key : ∀ J', (∃ r, J' = J₁ + 1 + s + r) →
      Module.finrank (ZMod 2)
        (LinearMap.range φ ⊓ LinearMap.range (C.εLow h (J₁ + 1) k) : Submodule _ _) ≤
          Module.finrank (ZMod 2) (LinearMap.ker (C.εLow h J' k')) := by
    rintro _ ⟨r, rfl⟩
    let Ψ := (C.vPow h (J₁ + 1 + s) r).comp (C.wKPow h (J₁ + 1) s)
    let Z := (LinearMap.range φ).comap (C.εLow h (J₁ + 1) k)
    have e1 : Z.map (C.εLow h (J₁ + 1) k) =
        LinearMap.range φ ⊓ LinearMap.range (C.εLow h (J₁ + 1) k) := by
      rw [Submodule.map_comap_eq, inf_comm]
    rw [← e1]
    refine (finrank_map_le_of_ker _ Ψ Z ?_).trans (Submodule.finrank_mono ?_)
    · rintro u ⟨c, hc⟩ hu
      refine funext fun l ↦ ?_
      have e2 : C.wPow (Q.mono h) l s (C.ε h (J₁ + 1) l u) = 0 := by
        rw [← C.ε_wKPow, ← C.ε_vPow h (J₁ + 1 + s) (l + s) r]
        exact (congrArg _ hu).trans (map_zero _)
      have e3 : C.ε h (J₁ + 1) l u = φ c l := (congrFun hc l).symm
      change C.ε h (J₁ + 1) l u = 0
      rw [e3, hφ] at e2 ⊢
      split_ifs at e2 ⊢ with hl
      · rw [map_smul, C.wPow_chain (Q.mono h) fun i hi hi' ↦ hy i (by omega) (by omega)] at e2
        rw [(smul_eq_zero.1 e2).resolve_right (hne _ (by omega) (by omega)), zero_smul]
      · rfl
    · rintro _ ⟨u, ⟨c, hc⟩, rfl⟩
      refine funext fun l ↦ ?_
      change C.ε h _ l (C.vPow h _ r (C.wKPow h _ s u)) = 0
      rw [C.ε_vPow]
      by_cases hl : (l : ℕ) < s
      · exact C.ε_wKPow_lt h _ s u l hl
      · obtain ⟨l₁, hl₁⟩ : ∃ l₁, (l : ℕ) = l₁ + s := ⟨l - s, by omega⟩
        rw [hl₁, C.ε_wKPow]
        have hlk : l₁ < k + 1 := by omega
        have e3 : C.ε h (J₁ + 1) l₁ u = φ c ⟨l₁, hlk⟩ := (congrFun hc ⟨l₁, hlk⟩).symm
        rw [e3, hφ, dite_eq_right (show ¬ (p ≤ l₁ ∧ l₁ < p + m) by omega), map_zero]
  have e1 := key (J₁' + 1) ⟨J₁' - (J₁ + s), by omega⟩
  have e2 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range φ)
    (LinearMap.range (C.εLow h (J₁ + 1) k))
  have e3 := Submodule.finrank_le
    (LinearMap.range φ ⊔ LinearMap.range (C.εLow h (J₁ + 1) k))
  rw [hrank] at e2
  unfold pot
  omega

end Chain

/-! ### Multiplication by `w` on the classes that do not extend -/

section Slides

variable {a b c : L} (h : a ≤ b) (h' : b ≤ c)

/-- Multiplication by `w` from degree `j` to degree `j + 1` is bijective on the classes at `b`
modulo those that extend to `c`. -/
def Slides (j : ℕ) : Prop :=
  (∀ y : Q.R.H h j, C.w h j y ∈ Q.R.ext h h' (j + 1) → y ∈ Q.R.ext h h' j) ∧
    ∀ y : Q.R.H h (j + 1), ∃ y', y - C.w h j y' ∈ Q.R.ext h h' (j + 1)

theorem w_mem_ext {j : ℕ} {y : Q.R.H h j} (hy : y ∈ Q.R.ext h h' j) :
    C.w h j y ∈ Q.R.ext h h' (j + 1) := by
  obtain ⟨x, rfl⟩ := hy
  exact ⟨C.w _ j x, (C.w_res _ _ _ _ _ _).symm⟩

variable (hw3 : ∀ (j : ℕ) (x : Q.R.H (h.trans h') j),
  C.w _ (j + 2) (C.w _ (j + 1) (C.w _ j x)) = 0)
include hw3

/-- In degrees where the ordinary groups of `(c, b)` vanish, the group for the reversal maps to
zero in the group of `(c, a)`, since `w³ = 0` there. -/
theorem incl_eq_zero {j : ℕ} (hz : ∀ i, j + 1 ≤ i → i ≤ j + 3 → Subsingleton (Q.E.H h' i))
    (x : Q.R.H h' (j + 3)) : Q.R.res (h.trans h') h' h le_rfl (j + 3) x = 0 := by
  obtain ⟨x, rfl⟩ := C.w_surjective h' (j + 2) (hz _ (by omega) (by omega)) x
  obtain ⟨x, rfl⟩ := C.w_surjective h' (j + 1) (hz _ (by omega) (by omega)) x
  obtain ⟨x, rfl⟩ := C.w_surjective h' j (hz _ (by omega) (by omega)) x
  rw [← C.w_res, ← C.w_res, ← C.w_res]
  exact hw3 _ _

/-- Below the resonance line the classes of `c` restrict injectively. -/
theorem res_injective_below {j : ℕ} (hj : 3 ≤ j)
    (hz : ∀ i, j ≤ i + 2 → i ≤ j → Subsingleton (Q.E.H h' i)) :
    Function.Injective (Q.R.res h (h.trans h') le_rfl h' j) := by
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 3 := ⟨j - 3, by omega⟩
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := Q.R.exists_of_res_eq_zero h h' _ hx
  exact C.incl_eq_zero h h' hw3 (fun i h1 h2 ↦ hz i (by omega) (by omega)) y

theorem slides_below {j : ℕ} (hj : 2 ≤ j)
    (hz : ∀ i, j ≤ i + 1 → i ≤ j + 2 → Subsingleton (Q.E.H h' i)) : C.Slides h h' j := by
  constructor
  · rintro y ⟨x, hx⟩
    have e1 : C.w h' (j + 1) (Q.R.δ h h' j y) = 0 := by
      rw [C.w_δ, ← hx]
      exact Q.R.δ_res_self h h' (j + 1) x
    have e2 := (injective_iff_map_eq_zero _).1
      (C.w_injective h' (j + 1) (hz _ (by omega) (by omega))) _ e1
    obtain ⟨u, hu⟩ := Q.R.exists_of_δ_eq_zero h h' j e2
    exact ⟨u, hu⟩
  · intro y
    obtain ⟨x, hx⟩ := C.w_surjective h' (j + 1) (hz _ (by omega) (by omega)) (Q.R.δ h h' (j + 1) y)
    have e1 : Q.R.res (h.trans h') h' h le_rfl (j + 1) x = 0 := by
      obtain ⟨j, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
      exact C.incl_eq_zero h h' hw3 (fun i h1 h2 ↦ hz i (by omega) (by omega)) x
    obtain ⟨y', rfl⟩ := Q.R.exists_of_incl_eq_zero h h' j e1
    refine ⟨y', ?_⟩
    obtain ⟨u, hu⟩ := Q.R.exists_of_δ_eq_zero h h' (j + 1) (x := y - C.w h j y') (by
      rw [map_sub, ← hx, C.w_δ, sub_self])
    exact ⟨u, hu⟩

/-- Above the resonance line no class of `c` is visible at `b`. -/
theorem ext_eq_bot_above {j : ℕ}
    (hz : ∀ i, j ≤ i → i ≤ j + 2 → Subsingleton (Q.E.H h i)) : Q.R.ext h h' j = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 ?_
  rintro _ ⟨x, rfl⟩
  have i0 := (injective_iff_map_eq_zero _).1 (C.w_injective h j (hz _ (by omega) (by omega)))
  have i1 := (injective_iff_map_eq_zero _).1 (C.w_injective h (j + 1) (hz _ (by omega) (by omega)))
  have i2 := (injective_iff_map_eq_zero _).1 (C.w_injective h (j + 2) (hz _ (by omega) (by omega)))
  refine i0 _ (i1 _ (i2 _ ?_))
  rw [C.w_res, C.w_res, C.w_res, hw3, map_zero]

theorem slides_above {j : ℕ}
    (hz : ∀ i, j ≤ i → i ≤ j + 3 → Subsingleton (Q.E.H h i)) : C.Slides h h' j := by
  constructor
  · intro y hy
    rw [C.ext_eq_bot_above h h' hw3 fun i h1 h2 ↦ hz i (by omega) (by omega),
      Submodule.mem_bot] at hy
    rw [(injective_iff_map_eq_zero _).1 (C.w_injective h j (hz _ (by omega) (by omega))) _ hy]
    exact zero_mem _
  · intro y
    obtain ⟨y', rfl⟩ := C.w_surjective h j (hz _ (by omega) (by omega)) y
    exact ⟨y', by rw [sub_self]; exact zero_mem _⟩

omit hw3 in
/-- The chain `y₀, w y₀, w² y₀, …` which starts in degree `g`. -/
def chain (g : ℕ) (y₀ : Q.R.H h g) : ∀ l, Q.R.H h l
  | 0 => if e : g = 0 then e ▸ y₀ else 0
  | l + 1 => if e : g = l + 1 then e ▸ y₀ else C.w h l (chain g y₀ l)

omit hw3 in
theorem chain_self (g : ℕ) (y₀ : Q.R.H h g) : C.chain h g y₀ g = y₀ := by
  cases g with
  | zero => simp [chain]
  | succ g => simp [chain]

omit hw3 in
theorem chain_succ (g : ℕ) (y₀ : Q.R.H h g) {l : ℕ} (hl : g ≤ l) :
    C.w h l (C.chain h g y₀ l) = C.chain h g y₀ (l + 1) := by
  change _ = if e : g = l + 1 then e ▸ y₀ else C.w h l (C.chain h g y₀ l)
  split_ifs with e
  · omega
  · rfl

omit hw3 in
/-- **A class that survives in a gap gives a chain through the whole gap.** -/
theorem exists_chain {g₀ g₁ l₀ : ℕ} (h0 : g₀ ≤ l₀) (h1 : l₀ ≤ g₁)
    (hs : ∀ j, g₀ ≤ j → j < g₁ → C.Slides h h' j) {y₀ : Q.R.H h l₀} (hy : y₀ ∉ Q.R.ext h h' l₀) :
    ∃ y : ∀ l, Q.R.H h l, (∀ l, g₀ ≤ l → C.w h l (y l) = y (l + 1)) ∧
      ∀ l, g₀ ≤ l → l ≤ g₁ → y l ∉ Q.R.ext h h' l := by
  -- go down to the beginning of the gap
  have down : ∀ d l, l = g₀ + d → l ≤ g₁ → (∃ y : Q.R.H h l, y ∉ Q.R.ext h h' l) →
      ∃ y : Q.R.H h g₀, y ∉ Q.R.ext h h' g₀ := by
    intro d
    induction d with
    | zero => rintro l rfl - H; exact H
    | succ d ih =>
      rintro l rfl hl ⟨y, hy⟩
      obtain ⟨y', hy'⟩ := (hs (g₀ + d) (by omega) (by omega)).2 y
      refine ih (g₀ + d) rfl (by omega) ⟨y', fun hmem ↦ hy ?_⟩
      have := add_mem hy' (C.w_mem_ext h h' hmem)
      rwa [sub_add_cancel] at this
  obtain ⟨y, hy⟩ := down (l₀ - g₀) l₀ (by omega) h1 ⟨y₀, hy⟩
  refine ⟨C.chain h g₀ y, fun l hl ↦ C.chain_succ h g₀ y hl, fun l hl ↦ ?_⟩
  induction l, hl using Nat.le_induction with
  | base => rw [C.chain_self]; exact fun _ ↦ hy
  | succ l hl ih =>
    intro hl1 hmem
    rw [← C.chain_succ h g₀ y hl] at hmem
    exact ih (by omega) ((hs l hl (by omega)).1 _ hmem)

end Slides

end ReflectionCalculus

end RecipLen
