-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Sphere3.Calculus
public import GeodesicReciprocal.Proofs.S3Reflection

/-!
The potential of Lemma 5.1 at one crossing: the restriction to the loops fixed by the half turn on
one label, the splitting over the labels, the crossing formulas and the bound at near events.
-/

@[expose] public section

open GeodesicReciprocal

noncomputable section

namespace RecipLen

namespace Coh

variable {k : Type} [Field k] {L : Type} [Preorder L] (T : Coh k L)

/-- The groups in degrees `0, …, j` together. -/
abbrev Low {a b : L} (h : a ≤ b) (j : ℕ) : Type := ∀ l : Fin (j + 1), T.H h l

/-- Restriction in degrees `0, …, j`. -/
def resLow {a b a' b' : L} (h : a ≤ b) (h' : a' ≤ b') (ha : a ≤ a') (hb : b ≤ b') (j : ℕ) :
    T.Low h' j →ₗ[k] T.Low h j :=
  LinearMap.pi fun l ↦ (T.res h h' ha hb l).comp (LinearMap.proj l)

theorem resLow_apply {a b a' b' : L} (h : a ≤ b) (h' : a' ≤ b') (ha : a ≤ a') (hb : b ≤ b') (j : ℕ)
    (x : T.Low h' j) (l : Fin (j + 1)) :
    T.resLow h h' ha hb j x l = T.res h h' ha hb l (x l) := rfl

variable {a b c : L} (h : a ≤ b) (h' : b ≤ c)

/-- The connecting map in degrees `0, …, j`, with the part of degree `j + 1` left out. -/
def δLow (j : ℕ) : T.Low h j →ₗ[k] T.Low h' j :=
  LinearMap.pi fun l ↦ Fin.cases (motive := fun l : Fin (j + 1) ↦ T.Low h j →ₗ[k] T.H h' l) 0
    (fun i ↦ (T.δ h h' i).comp (LinearMap.proj i.castSucc)) l

theorem δLow_zero (j : ℕ) (x : T.Low h j) : T.δLow h h' j x 0 = 0 := rfl

theorem δLow_succ (j : ℕ) (x : T.Low h j) (i : Fin j) :
    T.δLow h h' j x i.succ = T.δ h h' i (x i.castSucc) := rfl

theorem ker_resLow (j : ℕ) :
    LinearMap.ker (T.resLow h (h.trans h') le_rfl h' j) =
      LinearMap.range (T.resLow (h.trans h') h' h le_rfl j) := by
  ext x
  constructor
  · intro hx
    choose y hy using fun l : Fin (j + 1) ↦ T.exists_of_res_eq_zero h h' l (congrFun hx l)
    exact ⟨y, funext hy⟩
  · rintro ⟨y, rfl⟩
    exact funext fun l ↦ T.res_incl h h' l (y l)

theorem ker_δLow (j : ℕ) (hz : Subsingleton (T.H h' (j + 1))) :
    LinearMap.ker (T.δLow h h' j) = LinearMap.range (T.resLow h (h.trans h') le_rfl h' j) := by
  ext x
  constructor
  · intro hx
    have key : ∀ l : Fin (j + 1), T.δ h h' l (x l) = 0 := by
      intro l
      induction l using Fin.lastCases with
      | last => exact @Subsingleton.elim _ hz _ _
      | cast i => exact congrFun hx i.succ
    choose y hy using fun l : Fin (j + 1) ↦ T.exists_of_δ_eq_zero h h' l (key l)
    exact ⟨y, funext hy⟩
  · rintro ⟨y, rfl⟩
    refine funext fun l ↦ ?_
    induction l using Fin.cases with
    | zero => rfl
    | succ i => exact T.δ_res_self h h' i (y i.castSucc)

theorem ker_inclLow (j : ℕ) :
    LinearMap.ker (T.resLow (h.trans h') h' h le_rfl j) = LinearMap.range (T.δLow h h' j) := by
  ext x
  constructor
  · intro hx
    choose y hy using fun i : Fin j ↦ T.exists_of_incl_eq_zero h h' i (congrFun hx i.succ)
    refine ⟨fun l ↦ Fin.lastCases (motive := fun l : Fin (j + 1) ↦ T.H h l) 0 y l, ?_⟩
    refine funext fun l ↦ ?_
    induction l using Fin.cases with
    | zero => exact (T.incl_zero_injective h h' (congrFun hx 0)).symm
    | succ i =>
      rw [δLow_succ, Fin.lastCases_castSucc]
      exact hy i
  · rintro ⟨y, rfl⟩
    refine funext fun l ↦ ?_
    induction l using Fin.cases with
    | zero => exact (T.res (h.trans h') h' h le_rfl 0).map_zero
    | succ i => exact T.incl_δ h h' i (y i.castSucc)

end Coh

namespace ReflectionCalculus

variable {L : Type} [Preorder L] {Q : ReflectionGroups L} (C : ReflectionCalculus Q)

/-- The normalized restriction in the coefficient degrees `0, …, j`. -/
def εLow {a b : L} (h : a ≤ b) (q j : ℕ) : Q.K.H h q →ₗ[ZMod 2] Q.R.Low (Q.mono h) j :=
  LinearMap.pi fun l ↦ C.ε h q l

theorem εLow_apply {a b : L} (h : a ≤ b) (q j : ℕ) (x : Q.K.H h q) (l : Fin (j + 1)) :
    C.εLow h q j x l = C.ε h q l x := rfl

theorem εLow_res {a b a' b' : L} (h : a ≤ b) (h' : a' ≤ b') (ha : a ≤ a') (hb : b ≤ b') (q j : ℕ)
    (x : Q.K.H h' q) : C.εLow h q j (Q.K.res h h' ha hb q x) =
      Q.R.resLow (Q.mono h) (Q.mono h') (Q.mono ha) (Q.mono hb) j (C.εLow h' q j x) :=
  funext fun l ↦ C.ε_res h h' ha hb q l x

theorem εLow_δ {a b c : L} (h : a ≤ b) (h' : b ≤ c) (q j : ℕ) (x : Q.K.H h q) :
    C.εLow h' (q + 1) j (Q.K.δ h h' q x) = Q.R.δLow (Q.mono h) (Q.mono h') j (C.εLow h q j x) := by
  refine funext fun l ↦ ?_
  induction l using Fin.cases with
  | zero => exact C.ε_δ_zero h h' q x
  | succ i => exact C.ε_δ h h' q i x

/-! ### The restriction on one label -/

theorem εLow_bijective_of_le {a b : L} (h : a ≤ b) (q : ℕ) {j j' : ℕ} (hj : j ≤ j')
    (hz : ∀ l, j < l → l ≤ j' → Subsingleton (Q.R.H (Q.mono h) l))
    (H : Function.Bijective (C.εLow h q j')) : Function.Bijective (C.εLow h q j) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    refine (injective_iff_map_eq_zero _).1 H.1 x (funext fun l ↦ ?_)
    by_cases hl : (l : ℕ) ≤ j
    · exact congrFun hx ⟨l, by omega⟩
    · have := hz l (by omega) (by omega)
      exact Subsingleton.elim _ _
  · intro y
    obtain ⟨x, hx⟩ := H.2 fun l ↦ if hl : (l : ℕ) ≤ j then y ⟨l, by omega⟩ else 0
    refine ⟨x, funext fun l ↦ ?_⟩
    have := congrFun hx ⟨l, by omega⟩
    rw [εLow_apply] at this ⊢
    refine this.trans (dite_eq_left (show (l : ℕ) ≤ j by omega))

theorem εLow_bijective_down {a b : L} (h : a ≤ b) (N j q : ℕ)
    (hv : ∀ i, q ≤ i → Function.Bijective (C.v h i))
    (H : Function.Bijective (C.εLow h (q + N) j)) : Function.Bijective (C.εLow h q j) := by
  induction N generalizing q with
  | zero => exact H
  | succ N ih =>
    have h1 := ih (q + 1) (fun i hi ↦ hv i (by omega))
      (by rwa [show q + 1 + N = q + (N + 1) by omega])
    have h2 : ⇑(C.εLow h q j) = C.εLow h (q + 1) j ∘ C.v h q :=
      funext fun x ↦ funext fun l ↦ (C.ε_v h q l x).symm
    rw [h2]
    exact h1.comp (hv q le_rfl)

/-- **The restriction on one label**. The reversal group of the label is
supported in degrees `I, …, I + 6`, the one of its half in degrees `I', …, I' + 6` with
`|2 I' - I| ≤ 3`, and the restriction is bijective in high degrees. Then at a far degree the
restriction in degrees `2j - 1`, `2j`, `2j + 1` is bijective onto the coefficients of degree at
most `j`, and there is no coefficient of degree `j + 1`. -/
theorem εLow_bijective_label {a b : L} (h : a ≤ b) {I I' : ℕ}
    (hII : |(2 * I' : ℤ) - I| ≤ 6)
    (hR : ∀ i, ¬ (I ≤ i ∧ i ≤ I + 6) → Subsingleton (Q.R.H h i))
    (hR' : ∀ i, ¬ (I' ≤ i ∧ i ≤ I' + 6) → Subsingleton (Q.R.H (Q.mono h) i))
    (hhigh : ∃ N₀, ∀ q ≥ N₀, Function.Bijective (C.εLow h q q))
    {j : ℕ} (hj : 1 ≤ j) (hfar : 21 < |(2 * j : ℤ) - I|) :
    Subsingleton (Q.R.H (Q.mono h) (j + 1)) ∧
      ∀ q, 2 * j - 1 ≤ q → q ≤ 2 * j + 1 → Function.Bijective (C.εLow h q j) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hII
  rcases lt_abs.1 hfar with hlt | hlt
  · refine ⟨hR' _ (by omega), fun q hq _ ↦ ?_⟩
    obtain ⟨N₀, hN₀⟩ := hhigh
    refine C.εLow_bijective_of_le h q (j' := q + N₀) (by omega) (fun l hl _ ↦ hR' l (by omega)) ?_
    refine C.εLow_bijective_down h N₀ _ q (fun i hi ↦ ⟨?_, ?_⟩) (hN₀ _ (by omega))
    · exact C.v_injective h i (hR i (by omega))
    · exact C.v_surjective h i (hR _ (by omega))
  · refine ⟨hR' _ (by omega), fun q _ hq ↦ ?_⟩
    have h3 : Subsingleton (Q.K.H h q) := C.K_subsingleton h q fun i hi ↦ hR i (by omega)
    have h4 : ∀ l : Fin (j + 1), Subsingleton (Q.R.H (Q.mono h) l) := fun l ↦ hR' l (by omega)
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-! ### Splitting over the labels -/

section Pieces

variable {a b : L} (h : a ≤ b) {ι : Type} {P : ι → L} (hP : ∀ i, a ≤ P i) (hPb : ∀ i, P i ≤ b)

/-- The joint restriction to the pieces is bijective. -/
def _root_.RecipLen.Coh.SplitsOver {k : Type} [Field k] (T : Coh k L) (j : ℕ) : Prop :=
  Function.Bijective fun (x : T.H h j) (i : ι) ↦ T.res (hP i) h le_rfl (hPb i) j x

include hP hPb in
theorem εLow_bijective_of_pieces (q j : ℕ) (hK : Q.K.SplitsOver h hP hPb q)
    (hR : ∀ l ≤ j, Q.R.SplitsOver (Q.mono h) (fun i ↦ Q.mono (hP i)) (fun i ↦ Q.mono (hPb i)) l)
    (H : ∀ i, Function.Bijective (C.εLow (hP i) q j)) : Function.Bijective (C.εLow h q j) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ hK.1 (funext fun i ↦ ?_)
    refine (H i).1 ?_
    change C.εLow _ _ _ (Q.K.res _ _ _ _ _ x) = C.εLow _ _ _ (Q.K.res _ _ _ _ _ 0)
    rw [C.εLow_res, C.εLow_res, hx, map_zero (C.εLow h q j)]
  · intro y
    choose z hz using fun i ↦ (H i).2 (Q.R.resLow _ _ le_rfl (Q.mono (hPb i)) j y)
    obtain ⟨x, hx⟩ := hK.2 z
    refine ⟨x, funext fun l ↦ (hR l (by omega)).1 (funext fun i ↦ ?_)⟩
    have e1 := congrFun (C.εLow_res (hP i) h le_rfl (hPb i) q j x) l
    have e2 : Q.K.res (hP i) h le_rfl (hPb i) q x = z i := congrFun hx i
    rw [e2, hz i] at e1
    exact e1.symm

include hP hPb in
theorem εLow_bijective_piece (q j : ℕ) (hK : Q.K.SplitsOver h hP hPb q)
    (hR : ∀ l ≤ j, Q.R.SplitsOver (Q.mono h) (fun i ↦ Q.mono (hP i)) (fun i ↦ Q.mono (hPb i)) l)
    (H : Function.Bijective (C.εLow h q j)) (i : ι) : Function.Bijective (C.εLow (hP i) q j) := by
  classical
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨x', hx'⟩ := hK.2 (Function.update (0 : ∀ i, Q.K.H (hP i) q) i x)
    have h0 : C.εLow h q j x' = 0 := by
      refine funext fun l ↦ (hR l (by omega)).1 (funext fun i' ↦ ?_)
      have e1 := congrFun (C.εLow_res (hP i') h le_rfl (hPb i') q j x') l
      have e2 : Q.K.res (hP i') h le_rfl (hPb i') q x' =
          Function.update (0 : ∀ i, Q.K.H (hP i) q) i x i' :=
        congrFun hx' i'
      rw [e2] at e1
      refine e1.symm.trans (Eq.trans ?_ (map_zero _).symm)
      by_cases hi : i' = i
      · subst hi
        rw [Function.update_self, hx]
        rfl
      · rw [Function.update_of_ne hi]
        exact congrFun (map_zero (C.εLow (hP i') q j)) l
    have h1 := (injective_iff_map_eq_zero _).1 H.1 x' h0
    have e3 := congrFun hx' i
    rw [h1, Function.update_self] at e3
    exact e3.symm.trans (map_zero _)
  · intro y
    choose z hz using fun l : Fin (j + 1) ↦ (hR l (by omega)).2
      (Function.update (0 : ∀ i, Q.R.H (Q.mono (hP i)) l) i (y l))
    obtain ⟨x, hx⟩ := H.2 z
    refine ⟨Q.K.res (hP i) h le_rfl (hPb i) q x, ?_⟩
    rw [C.εLow_res, hx]
    refine funext fun l ↦ ?_
    have := congrFun (hz l) i
    rw [Function.update_self] at this
    exact this

theorem _root_.RecipLen.Coh.SplitsOver.eq_zero {k : Type} [Field k] {T : Coh k L} {h : a ≤ b}
    {hP : ∀ i, a ≤ P i} {hPb : ∀ i, P i ≤ b} {j : ℕ} (H : T.SplitsOver h hP hPb j) {x : T.H h j}
    (hx : ∀ i, T.res (hP i) h le_rfl (hPb i) j x = 0) : x = 0 :=
  H.1 (funext fun i ↦ (hx i).trans (map_zero _).symm)

theorem _root_.RecipLen.Coh.SplitsOver.exists_of {k : Type} [Field k] {T : Coh k L} {h : a ≤ b}
    {hP : ∀ i, a ≤ P i} {hPb : ∀ i, P i ≤ b} {j : ℕ} (H : T.SplitsOver h hP hPb j)
    (y : ∀ i, T.H (hP i) j) : ∃ x, ∀ i, T.res (hP i) h le_rfl (hPb i) j x = y i := by
  obtain ⟨x, hx⟩ := H.2 y
  exact ⟨x, fun i ↦ congrFun hx i⟩

theorem _root_.RecipLen.Coh.SplitsOver.of {k : Type} [Field k] {T : Coh k L} {h : a ≤ b}
    {hP : ∀ i, a ≤ P i} {hPb : ∀ i, P i ≤ b} {j : ℕ}
    (H1 : ∀ x : T.H h j, (∀ i, T.res (hP i) h le_rfl (hPb i) j x = 0) → x = 0)
    (H2 : ∀ y : ∀ i, T.H (hP i) j, ∃ x, ∀ i, T.res (hP i) h le_rfl (hPb i) j x = y i) :
    T.SplitsOver h hP hPb j := by
  refine ⟨fun x x' hx ↦ sub_eq_zero.1 (H1 _ fun i ↦ ?_), fun y ↦ ?_⟩
  · rw [map_sub, sub_eq_zero]
    exact congrFun hx i
  · obtain ⟨x, hx⟩ := H2 y
    exact ⟨x, funext hx⟩

theorem _root_.RecipLen.Coh.SplitsOver.subsingleton {k : Type} [Field k] {T : Coh k L} {h : a ≤ b}
    {hP : ∀ i, a ≤ P i} {hPb : ∀ i, P i ≤ b} {j : ℕ} (H : T.SplitsOver h hP hPb j)
    (hz : ∀ i, Subsingleton (T.H (hP i) j)) : Subsingleton (T.H h j) := H.1.subsingleton

theorem _root_.RecipLen.Coh.SplitsOver.finite {k : Type} [Field k] {T : Coh k L} {h : a ≤ b}
    {hP : ∀ i, a ≤ P i} {hPb : ∀ i, P i ≤ b} {j : ℕ} [Finite ι] (H : T.SplitsOver h hP hPb j)
    (hz : ∀ i, Module.Finite k (T.H (hP i) j)) : Module.Finite k (T.H h j) :=
  Module.Finite.of_injective
    (LinearMap.pi fun i ↦ T.res (hP i) h le_rfl (hPb i) j) H.1

theorem _root_.RecipLen.Coh.SplitsOver.finrank_le {k : Type} [Field k] {T : Coh k L} {h : a ≤ b}
    {hP : ∀ i, a ≤ P i} {hPb : ∀ i, P i ≤ b} {j : ℕ} [Fintype ι] (H : T.SplitsOver h hP hPb j)
    (hz : ∀ i, Module.Finite k (T.H (hP i) j)) :
    Module.finrank k (T.H h j) ≤ ∑ i, Module.finrank k (T.H (hP i) j) := by
  rw [← Module.finrank_pi_fintype]
  exact LinearMap.finrank_le_finrank_of_injective
    (f := LinearMap.pi fun i ↦ T.res (hP i) h le_rfl (hPb i) j) H.1

end Pieces

/-! ### High degrees of a pair -/

theorem εLow_bijective_congr {a b a' b' : L} (h : a ≤ b) (h' : a' ≤ b') (ha : a ≤ a') (hb : b ≤ b')
    (q j : ℕ) (hK : Function.Bijective (Q.K.res h h' ha hb q))
    (hR : ∀ l ≤ j, Function.Bijective (Q.R.res (Q.mono h) (Q.mono h') (Q.mono ha) (Q.mono hb) l)) :
    Function.Bijective (C.εLow h q j) ↔ Function.Bijective (C.εLow h' q j) := by
  have hR' : Function.Bijective (Q.R.resLow (Q.mono h) (Q.mono h') (Q.mono ha) (Q.mono hb) j) := by
    constructor
    · exact fun x y hxy ↦ funext fun l ↦ (hR l (by omega)).1 (congrFun hxy l)
    · intro y
      choose x hx using fun l : Fin (j + 1) ↦ (hR l (by omega)).2 (y l)
      exact ⟨x, funext hx⟩
  have key : ⇑(C.εLow h q j) ∘ Q.K.res h h' ha hb q =
      Q.R.resLow (Q.mono h) (Q.mono h') (Q.mono ha) (Q.mono hb) j ∘ C.εLow h' q j :=
    funext fun x ↦ C.εLow_res h h' ha hb q j x
  rw [← Function.Bijective.of_comp_iff _ hK, key, Function.Bijective.of_comp_iff' hR']

/-- The restriction of a pair is bijective in high degrees when it is so for the two sets. -/
theorem εLow_bijective_pair {a b c : L} (h : a ≤ b) (h' : b ≤ c)
    (h1 : ∃ N, ∀ q ≥ N, Function.Bijective (C.εLow h q q))
    (h2 : ∃ N, ∀ q ≥ N, Function.Bijective (C.εLow (h.trans h') q q)) :
    ∃ N, ∀ q ≥ N, Function.Bijective (C.εLow h' q q) := by
  obtain ⟨N₁, h1⟩ := h1
  obtain ⟨N₂, h2⟩ := h2
  refine ⟨max N₁ N₂ + 1, fun q hq ↦ ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have a1 := h1 q (by omega)
  have a2 := h2 q (by omega)
  have b1 := h1 (q + 1) (by omega)
  have b2 := h2 (q + 1) (by omega)
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    have e1 : Q.K.res (h.trans h') h' h le_rfl (q + 1) x = 0 := by
      refine (injective_iff_map_eq_zero _).1 b2.1 _ ?_
      rw [C.εLow_res, hx, map_zero]
    obtain ⟨y, rfl⟩ := Q.K.exists_of_incl_eq_zero h h' q e1
    have e2 : ∀ l : Fin (q + 1), Q.R.δ (Q.mono h) (Q.mono h') l (C.ε h q l y) = 0 := fun l ↦ by
      rw [← C.ε_δ]
      exact congrFun hx l.succ
    choose z hz using fun l ↦ Q.R.exists_of_δ_eq_zero (Q.mono h) (Q.mono h') _ (e2 l)
    obtain ⟨u, hu⟩ := a2.2 z
    have e3 : Q.K.res h (h.trans h') le_rfl h' q u = y := by
      refine a1.1 (funext fun l ↦ ?_)
      rw [C.εLow_res, hu]
      exact hz l
    rw [← e3]
    exact Q.K.δ_res_self h h' q u
  · intro t
    obtain ⟨u, hu⟩ := b2.2 (Q.R.resLow (Q.mono (h.trans h')) (Q.mono h') (Q.mono h) le_rfl _ t)
    have e1 : Q.K.res h (h.trans h') le_rfl h' (q + 1) u = 0 := by
      refine (injective_iff_map_eq_zero _).1 b1.1 _ ?_
      rw [C.εLow_res, hu]
      exact funext fun l ↦ Q.R.res_incl (Q.mono h) (Q.mono h') _ _
    obtain ⟨x, rfl⟩ := Q.K.exists_of_res_eq_zero h h' (q + 1) e1
    have e2 : ∀ l : Fin (q + 2), Q.R.res (Q.mono (h.trans h')) (Q.mono h') (Q.mono h) le_rfl l
        (t l - C.ε h' (q + 1) l x) = 0 := fun l ↦ by
      have := congrFun hu l
      rw [C.εLow_res] at this
      rw [map_sub, sub_eq_zero]
      exact this.symm
    choose s hs using fun l : Fin (q + 1) ↦
      Q.R.exists_of_incl_eq_zero (Q.mono h) (Q.mono h') l (e2 l.succ)
    obtain ⟨y, hy⟩ := a1.2 s
    refine ⟨x + Q.K.δ h h' q y, funext fun l ↦ ?_⟩
    rw [map_add, Pi.add_apply, C.εLow_δ]
    induction l using Fin.cases with
    | zero =>
      have := sub_eq_zero.1 (Q.R.incl_zero_injective (Q.mono h) (Q.mono h') (e2 0))
      rw [Coh.δLow_zero, add_zero]
      exact this.symm
    | succ i =>
      rw [Coh.δLow_succ]
      have e4 : C.εLow h q (q + 1) y i.castSucc = s i := congrFun hy i
      rw [e4, hs i]
      exact add_sub_cancel _ _

/-! ### The potential -/

/-- The potential `Φ_j` of [CROSS, (6.14)] at the cut `b`, relative to `a`, with `J = J₁ + 1`. -/
def pot {a b : L} (h : a ≤ b) (j J₁ : ℕ) : ℕ :=
  (Module.finrank (ZMod 2) (Q.R.Low (Q.mono h) j) -
    Module.finrank (ZMod 2) (LinearMap.range (C.εLow h (J₁ + 1) j))) +
  (Module.finrank (ZMod 2) (Q.R.Low (Q.mono h) j) -
    Module.finrank (ZMod 2) (LinearMap.range (C.εLow h J₁ j))) +
  Module.finrank (ZMod 2) (LinearMap.ker (C.εLow h (J₁ + 1) j))

section Crossing

variable {a b c : L} (h : a ≤ b) (h' : b ≤ c) (j J₁ : ℕ)
  [fb : ∀ l, Module.Finite (ZMod 2) (Q.R.H (Q.mono h) l)]
  [fc : ∀ l, Module.Finite (ZMod 2) (Q.R.H (Q.mono h') l)]
  [gb : ∀ l, Module.Finite (ZMod 2) (Q.K.H h l)]
  [gc : ∀ l, Module.Finite (ZMod 2) (Q.K.H h' l)]

include fb fc gb gc in
/-- **The potential does not increase at a far crossing**. -/
theorem pot_le_of_far (hz : Subsingleton (Q.R.H (Q.mono h') (j + 1)))
    (H : ∀ q, J₁ ≤ q → q ≤ J₁ + 2 → Function.Bijective (C.εLow h' q j)) :
    C.pot (h.trans h') j J₁ ≤ C.pot h j J₁ := by
  have ft : ∀ l, Module.Finite (ZMod 2) (Q.R.H (Q.mono (h.trans h')) l) := fun l ↦
    Q.R.finite_total (Q.mono h) (Q.mono h') l (fb l) (fc l)
  have gt : ∀ l, Module.Finite (ZMod 2) (Q.K.H (h.trans h') l) := fun l ↦
    Q.K.finite_total h h' l (gb l) (gc l)
  let e := LinearEquiv.ofBijective _ (H (J₁ + 1) (by omega) (by omega))
  have he : ∀ x, C.εLow h' (J₁ + 1) j (e.symm x) = x := e.apply_symm_apply
  have proj : ∀ q, J₁ ≤ q → q ≤ J₁ + 1 →
      (LinearMap.range (C.εLow (h.trans h') q j)).map
        (Q.R.resLow (Q.mono h) (Q.mono (h.trans h')) le_rfl (Q.mono h') j) =
      LinearMap.range (C.εLow h q j) ⊓ LinearMap.ker (Q.R.δLow (Q.mono h) (Q.mono h') j) := by
    intro q hq hq'
    ext x
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      refine ⟨⟨Q.K.res h (h.trans h') le_rfl h' q y, C.εLow_res _ _ _ _ _ _ _⟩, ?_⟩
      change _ ∈ LinearMap.ker (Q.R.δLow (Q.mono h) (Q.mono h') j)
      rw [Q.R.ker_δLow _ _ _ hz]
      exact ⟨_, rfl⟩
    · rintro ⟨⟨y, rfl⟩, hy⟩
      have h1 : Q.K.δ h h' q y = 0 := by
        refine (injective_iff_map_eq_zero _).1 (H (q + 1) (by omega) (by omega)).1 _ ?_
        rw [C.εLow_δ]
        exact hy
      obtain ⟨u, rfl⟩ := Q.K.exists_of_δ_eq_zero h h' q h1
      exact ⟨_, ⟨u, rfl⟩, (C.εLow_res _ _ _ _ _ _ _).symm⟩
  have lift : ∀ q, J₁ ≤ q → q ≤ J₁ + 1 →
      LinearMap.range (Q.R.resLow (Q.mono (h.trans h')) (Q.mono h') (Q.mono h) le_rfl j) ≤
        LinearMap.range (C.εLow (h.trans h') q j) := by
    rintro q hq hq' _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := (H q hq (by omega)).2 y
    exact ⟨_, C.εLow_res (h.trans h') h' h le_rfl q j x⟩
  exact lemma_5_1_far_crossing_mono_proof
    { L_minus := Q.R.Low (Q.mono h) j
      L_plus := Q.R.Low (Q.mono (h.trans h')) j
      A_minus_J1 := Q.K.H h J₁
      A_plus_J1 := Q.K.H (h.trans h') J₁
      A_minus_J := Q.K.H h (J₁ + 1)
      A_plus_J := Q.K.H (h.trans h') (J₁ + 1)
      Cf := Q.R.Low (Q.mono h') j
      L_minus_add := inferInstance
      L_minus_mod := inferInstance
      L_minus_fin := inferInstance
      L_plus_add := inferInstance
      L_plus_mod := inferInstance
      L_plus_fin := inferInstance
      A_minus_J1_add := inferInstance
      A_minus_J1_mod := inferInstance
      A_minus_J1_fin := inferInstance
      A_plus_J1_add := inferInstance
      A_plus_J1_mod := inferInstance
      A_plus_J1_fin := inferInstance
      A_minus_J_add := inferInstance
      A_minus_J_mod := inferInstance
      A_minus_J_fin := inferInstance
      A_plus_J_add := inferInstance
      A_plus_J_mod := inferInstance
      A_plus_J_fin := inferInstance
      Cf_add := inferInstance
      Cf_mod := inferInstance
      Cf_fin := inferInstance
      pi_m_J1 := C.εLow h J₁ j
      pi_p_J1 := C.εLow (h.trans h') J₁ j
      pi_m_J := C.εLow h (J₁ + 1) j
      pi_p_J := C.εLow (h.trans h') (J₁ + 1) j
      ιL := Q.R.resLow (Q.mono (h.trans h')) (Q.mono h') (Q.mono h) le_rfl j
      ρL := Q.R.resLow (Q.mono h) (Q.mono (h.trans h')) le_rfl (Q.mono h') j
      dL := Q.R.δLow (Q.mono h) (Q.mono h') j
      exact_L_plus := Q.R.ker_resLow _ _ _
      exact_L_minus := Q.R.ker_δLow _ _ _ hz
      exact_Cf := Q.R.ker_inclLow _ _ _
      ιA_J := (Q.K.res (h.trans h') h' h le_rfl (J₁ + 1)).comp e.symm.toLinearMap
      ρA_J := Q.K.res h (h.trans h') le_rfl h' (J₁ + 1)
      exact_Ap_J := by
        rw [Q.K.ker_res, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
      exact_Am_J := by
        rw [← Q.K.ker_δ]
        ext x
        constructor
        · intro hx
          refine (injective_iff_map_eq_zero _).1 (H (J₁ + 1 + 1) (by omega) (by omega)).1 _ ?_
          rw [C.εLow_δ]
          exact hx
        · intro hx
          change Q.R.δLow _ _ _ (C.εLow _ _ _ x) = 0
          rw [← C.εLow_δ, show Q.K.δ h h' (J₁ + 1) x = 0 from hx, map_zero]
      exact_Cf_J := by
        ext x
        constructor
        · intro hx
          obtain ⟨y, hy⟩ := Q.K.exists_of_incl_eq_zero h h' J₁ (x := e.symm x) hx
          refine ⟨y, ?_⟩
          change Q.R.δLow _ _ _ (C.εLow _ _ _ y) = x
          rw [← C.εLow_δ h h', hy, he]
        · rintro ⟨y, rfl⟩
          have : e.symm (Q.R.δLow (Q.mono h) (Q.mono h') j (C.εLow h J₁ j y)) = Q.K.δ h h' J₁ y := by
            rw [LinearEquiv.symm_apply_eq, ← C.εLow_δ]
            rfl
          change Q.K.res _ _ _ _ _ (e.symm (Q.R.δLow (Q.mono h) (Q.mono h') j (C.εLow h J₁ j y))) = 0
          rw [this]
          exact Q.K.incl_δ h h' J₁ y
      proj_img_J1 := proj J₁ le_rfl (by omega)
      proj_img_J := proj (J₁ + 1) (by omega) le_rfl
      lift_Cf_J1 := lift J₁ le_rfl (by omega)
      lift_Cf_J := lift (J₁ + 1) (by omega) le_rfl }

include fb fc gb gc in
/-- **The potential at any crossing**: the increase is bounded by the ranks of
the crossing groups. -/
theorem pot_le_add : C.pot (h.trans h') j J₁ ≤ C.pot h j J₁ +
    (2 * Module.finrank (ZMod 2) (Q.R.Low (Q.mono h') j) +
      2 * Module.finrank (ZMod 2) (Q.K.H h' (J₁ + 1)) +
      2 * Module.finrank (ZMod 2) (Q.K.H h' (J₁ + 2))) := by
  have ft : ∀ l, Module.Finite (ZMod 2) (Q.R.H (Q.mono (h.trans h')) l) := fun l ↦
    Q.R.finite_total (Q.mono h) (Q.mono h') l (fb l) (fc l)
  have gt : ∀ l, Module.Finite (ZMod 2) (Q.K.H (h.trans h') l) := fun l ↦
    Q.K.finite_total h h' l (gb l) (gc l)
  -- the ranks of the low groups
  have hL : Module.finrank (ZMod 2) (Q.R.Low (Q.mono (h.trans h')) j) ≤
      Module.finrank (ZMod 2) (Q.R.Low (Q.mono h) j) +
        Module.finrank (ZMod 2) (Q.R.Low (Q.mono h') j) := by
    simp only [Module.finrank_pi_fintype, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun l _ ↦ Q.R.finrank_total_le (Q.mono h) (Q.mono h') l (fb l) (fc l)
  have hA := Q.K.finrank_total_le h h' (J₁ + 1) (gb _) (gc _)
  -- the ranks of the images
  have hE : ∀ q, Module.finrank (ZMod 2) (LinearMap.range (C.εLow h q j)) ≤
      Module.finrank (ZMod 2) (LinearMap.range (C.εLow (h.trans h') q j)) +
        Module.finrank (ZMod 2) (Q.K.H h' (q + 1)) := by
    intro q
    set V := LinearMap.range (Q.K.res h (h.trans h') le_rfl h' q) with hV
    have e1 := LinearMap.finrank_range_add_finrank_ker (Q.K.δ h h' q)
    rw [Q.K.ker_δ, ← hV] at e1
    have e2 := Submodule.finrank_le (LinearMap.range (Q.K.δ h h' q))
    -- the image of `V` lies in the restriction of the new image
    have e3 : Module.finrank (ZMod 2) (V.map (C.εLow h q j)) ≤
        Module.finrank (ZMod 2) (LinearMap.range (C.εLow (h.trans h') q j)) := by
      have : V.map (C.εLow h q j) ≤ (LinearMap.range (C.εLow (h.trans h') q j)).map
          (Q.R.resLow (Q.mono h) (Q.mono (h.trans h')) le_rfl (Q.mono h') j) := by
        rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
        exact ⟨_, ⟨y, rfl⟩, (C.εLow_res _ _ _ _ _ _ _).symm⟩
      exact (Submodule.finrank_mono this).trans (Submodule.finrank_map_le _ _)
    -- rank and nullity on `V` and on the whole group
    have e4 := LinearMap.finrank_range_add_finrank_ker (C.εLow h q j)
    have e5 := LinearMap.finrank_range_add_finrank_ker ((C.εLow h q j).domRestrict V)
    have e6 : LinearMap.range ((C.εLow h q j).domRestrict V) = V.map (C.εLow h q j) := by
      rw [LinearMap.range_domRestrict]
    have e7 : Module.finrank (ZMod 2) (LinearMap.ker ((C.εLow h q j).domRestrict V)) ≤
        Module.finrank (ZMod 2) (LinearMap.ker (C.εLow h q j)) := by
      rw [← Submodule.finrank_map_subtype_eq]
      refine Submodule.finrank_mono ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hx
    rw [e6] at e5
    omega
  have h1 := hE J₁
  have h2 := hE (J₁ + 1)
  have r1 := LinearMap.finrank_range_add_finrank_ker (C.εLow h (J₁ + 1) j)
  have r2 := LinearMap.finrank_range_add_finrank_ker (C.εLow (h.trans h') (J₁ + 1) j)
  have s1 := Submodule.finrank_le (LinearMap.range (C.εLow h (J₁ + 1) j))
  have s2 := Submodule.finrank_le (LinearMap.range (C.εLow h J₁ j))
  have s3 := Submodule.finrank_le (LinearMap.range (C.εLow (h.trans h') (J₁ + 1) j))
  have s4 := Submodule.finrank_le (LinearMap.range (C.εLow (h.trans h') J₁ j))
  have h2' : Module.finrank (ZMod 2) (LinearMap.range (C.εLow h (J₁ + 1) j)) ≤
      Module.finrank (ZMod 2) (LinearMap.range (C.εLow (h.trans h') (J₁ + 1) j)) +
        Module.finrank (ZMod 2) (Q.K.H h' (J₁ + 2)) := h2
  unfold pot
  omega

end Crossing

/-- The potential of an empty pair is zero. -/
theorem pot_eq_zero {a b : L} (h : a ≤ b) (j J₁ : ℕ) (hR : ∀ l, Subsingleton (Q.R.H (Q.mono h) l))
    (hK : ∀ l, Subsingleton (Q.K.H h l)) : C.pot h j J₁ = 0 := by
  have h1 : Module.finrank (ZMod 2) (Q.R.Low (Q.mono h) j) = 0 :=
    Module.finrank_zero_of_subsingleton
  have h2 : Module.finrank (ZMod 2) (LinearMap.ker (C.εLow h (J₁ + 1) j)) = 0 :=
    Module.finrank_zero_of_subsingleton
  unfold pot
  rw [h1, h2, Nat.zero_sub, Nat.zero_sub]

/-- The potential does not change when the groups do not change. -/
theorem pot_congr {a b a' b' : L} (h : a ≤ b) (h' : a' ≤ b') (ha : a ≤ a') (hb : b ≤ b')
    (j J₁ : ℕ) (hK : ∀ q, Function.Bijective (Q.K.res h h' ha hb q))
    (hR : ∀ l, Function.Bijective (Q.R.res (Q.mono h) (Q.mono h') (Q.mono ha) (Q.mono hb) l)) :
    C.pot h j J₁ = C.pot h' j J₁ := by
  let eR := LinearEquiv.piCongrRight fun l : Fin (j + 1) ↦ LinearEquiv.ofBijective _ (hR l)
  let eK := fun q ↦ LinearEquiv.ofBijective _ (hK q)
  have key : ∀ q x, C.εLow h q j (eK q x) = eR (C.εLow h' q j x) := fun q x ↦
    C.εLow_res h h' ha hb q j x
  have h1 : Module.finrank (ZMod 2) (Q.R.Low (Q.mono h) j) =
      Module.finrank (ZMod 2) (Q.R.Low (Q.mono h') j) := eR.finrank_eq.symm
  have h2 : ∀ q, Module.finrank (ZMod 2) (LinearMap.range (C.εLow h q j)) =
      Module.finrank (ZMod 2) (LinearMap.range (C.εLow h' q j)) := by
    intro q
    have : LinearMap.range (C.εLow h q j) =
        (LinearMap.range (C.εLow h' q j)).map (eR : _ →ₗ[ZMod 2] _) := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        obtain ⟨x, rfl⟩ := (eK q).surjective x
        exact ⟨_, ⟨x, rfl⟩, (key q x).symm⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨eK q x, key q x⟩
    rw [this]
    exact (eR.submoduleMap _).finrank_eq.symm
  have h3 : ∀ q, Module.finrank (ZMod 2) (LinearMap.ker (C.εLow h q j)) =
      Module.finrank (ZMod 2) (LinearMap.ker (C.εLow h' q j)) := by
    intro q
    have : LinearMap.ker (C.εLow h q j) =
        (LinearMap.ker (C.εLow h' q j)).map (eK q : _ →ₗ[ZMod 2] _) := by
      ext y
      obtain ⟨x, rfl⟩ := (eK q).surjective y
      constructor
      · intro hx
        refine ⟨x, eR.injective ?_, rfl⟩
        rw [← key, map_zero]
        exact hx
      · rintro ⟨x', hx', e⟩
        obtain rfl := (eK q).injective e
        change C.εLow h q j (eK q x') = 0
        rw [key, show C.εLow h' q j x' = 0 from hx', map_zero]
    rw [this]
    exact ((eK q).submoduleMap _).finrank_eq.symm
  unfold pot
  rw [h1, h2, h2, h3]

end ReflectionCalculus

end RecipLen
