-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Cuts.Inputs2

/-!
The augmentation of the right cut is not zero (in the proof of Lemma 4.1), from the
path space of the paths which end at `o`.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace RecipLen.Cuts

variable {k : Type} [Field k]

/-! ### Constant maps, relative homotopies -/

section Tools

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A constant map kills cycles of positive degree in homology. -/
theorem push_const_bds {p : ℕ} (b : Y) {x : Chain k X (p + 1)} (hx : bdryFrom k X (p + 1) x = 0) :
    push k (ContinuousMap.const X b) (p + 1) x ∈ bds k Set.univ (p + 1) := by
  let κ : ∀ q, C(TopSimplex q, Y) := fun q ↦ ContinuousMap.const _ b
  have h1 : ∀ q (x : Chain k X q), push k (ContinuousMap.const X b) q x =
      Finsupp.single (κ q) (x.sum fun _ a ↦ a) := by
    intro q x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add z w hz hw =>
      rw [map_add, hz, hw, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.single_add]
    | single σ a =>
      rw [push_single, Finsupp.sum_single_index rfl]; rfl
  have h2 : ∀ q (a : k), bdry k Y q (Finsupp.single (κ (q + 1)) a) =
      (∑ i : Fin (q + 2), (-1 : k) ^ (i : ℕ)) • Finsupp.single (κ q) a := by
    intro q a
    rw [bdry_single, Finset.sum_smul]
    rfl
  have h3 : ∀ q, (∑ i : Fin (q + 2), (-1 : k) ^ (i : ℕ)) = if Even q then 0 else 1 := by
    intro q
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ (-1 : k) ^ i), neg_one_geom_sum]
    by_cases h : Even q <;> simp [h, Nat.even_add]
  rw [h1]
  by_cases hp : Even p
  swap
  · have h0 : bdry k Y p (push k (ContinuousMap.const X b) (p + 1) x) = 0 := by
      have h' : bdry k X p x = 0 := hx
      rw [bdry_push, h', map_zero]
    rw [h1, h2, h3, if_neg hp, one_smul, Finsupp.single_eq_zero] at h0
    rw [h0, Finsupp.single_zero]
    exact zero_mem _
  · refine ⟨Finsupp.single (κ (p + 1 + 1)) (x.sum fun _ a ↦ a), by simp, ?_⟩
    rw [h2, h3, if_neg (by rw [Nat.even_add_one, not_not]; exact hp), one_smul]

variable (cp : CrossProduct k)

include cp in
/-- A homotopy of pairs moves a relative cycle within its relative class. -/
theorem homotopy_nul (Φ : C(X × Iv, Y)) {W : Set X} {W' : Set Y}
    (hW : ∀ x ∈ W, ∀ s, Φ (x, s) ∈ W') {p : ℕ} {x : Chain k X (p + 1)}
    (hx : bdry k X p x ∈ chainsIn k W p) :
    push k (Φ.comp (endMap 1)) (p + 1) x - push k (Φ.comp (endMap 0)) (p + 1) x ∈
      nul k W' (p + 1) := by
  have e := cp.bdry_succ (show p + (0 + 1) = p + 1 by omega) (show (p + 1) + 0 = p + 1 by omega)
    x (iota k)
  rw [bdry_iota, map_sub, cp.pt_right, cp.pt_right] at e
  have e1 := congrArg (push k Φ (p + 1)) e
  rw [map_add, map_smul, map_sub, push_push, push_push, ← bdry_push] at e1
  have e2 := congrArg (fun z ↦ (-1 : k) ^ (p + 1) • z) (eq_sub_of_add_eq' e1.symm)
  simp only [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul] at e2
  have e3 : push k (Φ.comp (endMap 1)) (p + 1) x - push k (Φ.comp (endMap 0)) (p + 1) x = _ := e2
  rw [e3]
  refine Submodule.smul_mem _ _ (sub_mem (bdry_mem_nul _) (chainsIn_le_nul _ _ ?_))
  exact push_mem_chainsIn (f := Φ) (A := W ×ˢ (Set.univ : Set Iv)) (fun z hz ↦ hW z.1 hz.1 z.2)
    (cross_mem cp _ hx (by simp))

theorem aug_push (f : C(X, Y)) (x : Chain k X 0) : aug k Y (push k f 0 x) = aug k X x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | single σ a => rw [push_single, aug_single, aug_single]

theorem aug_bds {A : Set X} {x : Chain k X 0} (hx : x ∈ bds k A 0) : aug k X x = 0 := by
  obtain ⟨w, -, rfl⟩ := hx
  exact aug_bdry w

theorem eval_bds {m : ℕ} {c : Cochain k X m} (hc : coboundary c = 0) {A : Set X} {x : Chain k X m}
    (hx : x ∈ bds k A m) : evalCochain c x = 0 := by
  obtain ⟨w, -, rfl⟩ := hx
  rw [← evalCochain_coboundary, hc, map_zero, LinearMap.zero_apply]

theorem eval_pull (f : C(X, Y)) {m : ℕ} (c : Cochain k Y m) (x : Chain k X m) :
    evalCochain (pullCochain k f m c) x = evalCochain c (push k f m x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | single σ a => rw [push_single, evalCochain_single, evalCochain_single]; rfl

/-- The projection of the product with a `0`-chain. -/
theorem push_snd_cross {q : ℕ} (u : Chain k X 0) (y : Chain k Y q) :
    push k (ContinuousMap.snd : C(X × Y, Y)) q (cp.cross (Nat.zero_add q) u y) = aug k X u • y := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw, add_smul]
  | single σ a =>
    have hσ : Finsupp.single σ a = a • pt k (σ (Convexity.StdSimplex.single 0)) := by
      rw [pt, Finsupp.smul_single, smul_eq_mul, mul_one]
      congr 1
      ext t
      haveI : Subsingleton (TopSimplex 0) :=
        inferInstanceAs (Subsingleton (Convexity.StdSimplex ℝ (Fin 1)))
      exact congrArg σ (Subsingleton.elim _ _)
    rw [aug_single, hσ, map_smul, LinearMap.smul_apply, map_smul, cp.pt_left, push_push]
    congr 1
    exact push_id q y

end Tools

/-! ### The path space -/

variable {M G : Type} [TopologicalSpace M] [TopologicalSpace G] {ℓ : G → ℝ} {o : M}
  {V₀ : Set (M × M)} {δ : ℝ}

/-- The paths which end at `o`, with the initial point `π`: the loops `G` are the fibre over `o`,
`F (η, h) = η|[h,1]`, and over the points close to `o` the short geodesics from `o` give a fibre
homotopy trivialization `T ξ = [o, π ξ] # ξ` with homotopy inverse `(w, g) ↦ [w, o] # g`. -/
structure PathGeometry (C : CutGeometry M G ℓ o V₀ δ) (one : G) where
  P : Type
  [top : TopologicalSpace P]
  π : C(P, M)
  fib : HasWeakLifting π
  j : C(G, P)
  π_j : ∀ g, π (j g) = o
  jinv : C((π ⁻¹' {o} : Set P), G)
  j_jinv : ∀ x, j (jinv x) = x.1
  jinv_j : ∀ g, jinv ⟨j g, π_j g⟩ = g
  F : C(G × Iv, P)
  π_F : ∀ x, π (F x) = C.ev x
  F_zero : ∀ g, F (g, 0) = j g
  F_one : ∀ g, F (g, 1) = j one
  T : C({ξ : P | (o, π ξ) ∈ V₀}, G)
  T_F : ∀ (x : C.R.E) (h : (o, π (F x.1)) ∈ V₀), C.R.A x = T ⟨F x.1, h⟩
  T' : C({w : M | (o, w) ∈ V₀} × G, P)
  π_T' : ∀ x, π (T' x) = x.1.1
  Λ : C({ξ : P | (o, π ξ) ∈ V₀} × Iv, P)
  Λ_zero : ∀ ξ, Λ (ξ, 0) = T' (⟨π ξ.1, ξ.2⟩, T ξ)
  Λ_one : ∀ ξ, Λ (ξ, 1) = ξ.1
  π_Λ : ∀ ξ s, π (Λ (ξ, s)) = π ξ.1

attribute [instance] PathGeometry.top

variable {C : CutGeometry M G ℓ o V₀ δ} {one : G}

namespace PathGeometry

variable (Q : PathGeometry C one)

/-- The data of the right cut on the path space. -/
def datum : Datum V₀ G Q.P where
  e := ⟨fun ξ ↦ (o, Q.π ξ), by fun_prop⟩
  A := Q.T
  B := Q.T

/-- The trivialization over the slice. -/
def triv : C(Q.datum.E, {w : M | (o, w) ∈ V₀} × G) :=
  ⟨fun ξ ↦ (⟨Q.π ξ.1, ξ.2⟩, Q.T ξ),
    ((Q.π.continuous.comp continuous_subtype_val).subtype_mk _).prodMk Q.T.continuous⟩

variable {W₀ : Set (M × M)} {n m : ℕ} {Υ : Cochain k (M × M) n} {Θ : Cochain k G m} {N : ℕ}

/-- The augmentation of the right cut, computed on the path space. -/
theorem aug_op_R (hnm : n + m = N) (z : Chain k (G × Iv) N) :
    aug k G (C.R.op hnm (Nat.add_zero m) Υ Θ z) =
      aug k _ (dcap Q.datum.E hnm (Nat.add_zero m) (Q.datum.c₁ Υ) (Q.datum.c₂ Θ)
        (push k Q.F N z)) := by
  have hE : ∀ x, x ∈ C.R.E ↔ Q.F x ∈ Q.datum.E := fun x ↦ by
    change C.R.e x ∈ V₀ ↔ (o, Q.π (Q.F x)) ∈ V₀
    rw [C.R_e, Q.π_F]
  let g : C(C.R.E, Q.datum.E) := ⟨fun x ↦ ⟨Q.F x.1, (hE _).1 x.2⟩, by fun_prop⟩
  rw [dcap_natural Q.F hE g (fun _ ↦ rfl), aug_push, Datum.op_apply, aug_push]
  have e1 : pullCochain k g n (Q.datum.c₁ Υ) = C.R.c₁ Υ := by
    funext σ
    change Υ _ = Υ _
    congr 1
    ext t
    · change o = (C.R.e (σ t).1).1
      rw [C.R_e]
    · change Q.π (Q.F (σ t).1) = (C.R.e (σ t).1).2
      rw [C.R_e, Q.π_F]
  have e2 : pullCochain k g m (Q.datum.c₂ Θ) = C.R.c₂ Θ := by
    funext σ
    change Θ _ = Θ _
    congr 1
    ext t
    exact (Q.T_F (σ t) _).symm
  rw [e1, e2]

variable (cp : CrossProduct k) (hK : Kunneth k cp) {U : Set (M × M)}

/-- The inclusion of the slice. -/
def slice (o : M) (V₀ : Set (M × M)) : C({w : M | (o, w) ∈ V₀}, M × M) :=
  ⟨fun w ↦ (o, (w : M)), by fun_prop⟩

/-- On the product of the slice with the loops: a relative class of degree `n + m` is a multiple of
`a₀ × w`, and the multiple is seen by the two cocycles. -/
theorem slice_class (D : ThomData k n o U) (hnm : n + m = N) {Θ : Cochain k G m}
    (hΘ : coboundary Θ = 0) {w : Chain k G m} (hw : bdryFrom k G m w = 0)
    (hΘw : evalCochain Θ w ≠ 0)
    (hspan : ∀ y ∈ cyc k (Set.univ : Set G) m, ∃ c : k, y - c • w ∈ bds k Set.univ m)
    (hK : Kunneth k cp) {x : Chain k ({w : M | (o, w) ∈ D.V₀} × G) N}
    (hx : bdryFrom k _ N x ∈ chainsIn k ((rim o D.V₀ D.W₀) ×ˢ (Set.univ : Set G)) (N - 1))
    (h0 : evalCochain (pullCochain k (ContinuousMap.snd : C({w : M | (o, w) ∈ D.V₀} × G, G)) m Θ)
      (cap hnm (pullCochain k (ContinuousMap.fst : C({w : M | (o, w) ∈ D.V₀} × G, _)) n
        (pullCochain k (slice o D.V₀) n D.Υ)) x) = 0) :
    x ∈ nul k ((rim o D.V₀ D.W₀) ×ˢ (Set.univ : Set G)) N := by
  set A : Set {w : M | (o, w) ∈ D.V₀} := (rim o D.V₀ D.W₀) with hA
  set υ := pullCochain k (slice o D.V₀) n D.Υ with hυ
  have hυ' : υ ∈ relCocycles k A n := pull_rel (slice o D.V₀) (fun _ h ↦ h) D.Υ_mem
  have hυf := pull_rel (ContinuousMap.fst : C({w : M | (o, w) ∈ D.V₀} × G, _))
    (B := A ×ˢ (Set.univ : Set G)) (fun _ h ↦ h.1) hυ'
  have hΘs : coboundary (pullCochain k (ContinuousMap.snd : C({w : M | (o, w) ∈ D.V₀} × G, G)) m Θ)
      = 0 := by rw [← pullCochain_coboundary, hΘ, map_zero]
  -- every class is a multiple of `a₀ × w`
  have key : ∃ c : k, x - c • cp.cross hnm D.a₀ w ∈ nul k (A ×ˢ (Set.univ : Set G)) N := by
    have h1 := hK _ _ A N x hx
    have h2 : nul k (A ×ˢ (Set.univ : Set G)) N ⊔ Submodule.span k
        {v | ∃ (p q : ℕ) (h : p + q = N) (x : Chain k {w : M | (o, w) ∈ D.V₀} p) (y : Chain k G q),
          bdryFrom k _ p x ∈ chainsIn k A (p - 1) ∧ bdryFrom k G q y = 0 ∧ v = cp.cross h x y} ≤
        nul k (A ×ˢ (Set.univ : Set G)) N ⊔ Submodule.span k {cp.cross hnm D.a₀ w} := by
      refine sup_le le_sup_left (Submodule.span_le.2 ?_)
      rintro _ ⟨p, q, h, x, y, hx, hy, rfl⟩
      by_cases hp : p = n
      · subst hp
        obtain rfl : q = m := by omega
        obtain ⟨c, hc⟩ := D.slice_top x hx
        obtain ⟨c', hc'⟩ := hspan y ⟨by simp, hy⟩
        have a1 := cross_nul_left cp h hc hy
        have a2 : cp.cross h D.a₀ (y - c' • w) ∈ nul k (A ×ˢ (Set.univ : Set G)) N := by
          obtain ⟨v, -, hv⟩ := hc'
          rw [← hv]
          rcases Nat.eq_zero_or_pos p with rfl | hp
          · rw [← cp.bdry_zero_left h]; exact bdry_mem_nul _
          obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
          have e := cp.bdry_succ (show p + (q + 1) = N by omega) h D.a₀ v
          have e2 := congrArg (fun z ↦ (-1 : k) ^ (p + 1) • z) (eq_sub_of_add_eq' e.symm)
          simp only [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul] at e2
          rw [e2]
          exact Submodule.smul_mem _ _ (sub_mem (bdry_mem_nul _) (chainsIn_le_nul _ _
            (cross_mem cp _ D.a₀_rel (by simp))))
        refine Submodule.mem_sup.2 ⟨_, add_mem a1 (Submodule.smul_mem _ c a2), (c * c') •
          cp.cross h D.a₀ w, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
        module
      · exact Submodule.mem_sup_left (cross_nul_left cp h (D.slice_other p hp x hx) hy)
    obtain ⟨u, hu, v, hv, e⟩ := Submodule.mem_sup.1 (h2 h1)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    exact ⟨c, by rw [← e, add_sub_cancel_right]; exact hu⟩
  obtain ⟨c, hc⟩ := key
  -- the value of the two cocycles
  have v1 := eval_bds hΘs (cap_rel_bds hnm hυf hc)
  have v2 : evalCochain (pullCochain k (ContinuousMap.snd : C({w : M | (o, w) ∈ D.V₀} × G, G)) m Θ)
      (cap hnm (pullCochain k (ContinuousMap.fst : C({w : M | (o, w) ∈ D.V₀} × G, _)) n υ)
        (cp.cross hnm D.a₀ w)) = evalCochain Θ w := by
    have b1 := boundariesMod_empty (by simp) (cp.cap_left (T := ∅) (Nat.add_zero n) hnm
      (Nat.zero_add m) hnm υ hυ' D.a₀ (Submodule.mem_sup_left D.a₀_rel) w hw)
    have b2 := eval_bds hΘs b1
    rw [map_sub, sub_eq_zero] at b2
    have b3 : evalCochain υ D.a₀ = 1 := D.a₀_eval
    rw [b2, eval_pull, push_snd_cross, aug_cap, b3, one_smul]
  rw [map_sub, map_sub, h0, map_smul, map_smul, v2, zero_sub, neg_eq_zero, smul_eq_mul,
    mul_eq_zero, or_iff_left hΘw] at v1
  rwa [v1, zero_smul, sub_zero] at hc

variable (hsm : SmallSimplices k) (hS : SerreVanishing k) (hℓ : Continuous ℓ)

include hsm hS hℓ hK in
/-- If the right cut of a cycle has augmentation zero, then the cycle bounds. -/
theorem bds_of_aug (D : ThomData k n o U) {C : CutGeometry M G ℓ o D.V₀ δ}
    (Q : PathGeometry C one) {l : ℕ} (hl1 : 1 ≤ l) (hnm : n + m = l + 1) {t : ℝ}
    {Θ : Cochain k G m} (hΘ : Θ ∈ relCocycles k (lev ℓ t) m) {w₀ : Chain k G m}
    (hw₀ : bdryFrom k G m w₀ = 0) (hΘw : evalCochain Θ w₀ ≠ 0)
    (hspan : ∀ y ∈ cyc k (Set.univ : Set G) m, ∃ c : k, y - c • w₀ ∈ bds k Set.univ m)
    (hother : ∀ i, i ≤ l + 1 → 1 < i → i < n →
      cyc k (Set.univ : Set G) (l + 1 - i) ≤ bds k Set.univ (l + 1 - i))
    {Y : Chain k G l} (hY : Y ∈ cyc k (Set.univ : Set G) l) {z : Chain k (G × Iv) (l + 1)}
    (hz : z ∈ small3 k (C.R.S ℓ t) (C.R.e ⁻¹' D.W₀) (C.R.T ℓ t) (l + 1))
    (hzY : cp.cross rfl Y (iota k) - z ∈ nul k (C.R.e ⁻¹' D.W₀) (l + 1))
    (hzero : aug k G (C.R.op hnm (Nat.add_zero _) D.Υ Θ z) = 0) :
    Y ∈ bds k (Set.univ : Set G) l := by
  set E := Q.datum.E with hE
  set W := Q.datum.e ⁻¹' D.W₀ with hW
  have hWo : IsOpen W := D.openW.preimage Q.datum.e.continuous
  have hEo : IsOpen E := D.openV.preimage Q.datum.e.continuous
  -- the class of `Y × I` in the path space
  set ζ := push k Q.F (l + 1) (cp.cross rfl Y (iota k)) with hζ
  have hζb : bdry k Q.P l ζ = (-1 : k) ^ l • (push k (ContinuousMap.const G (Q.j one)) l Y -
      push k Q.j l Y) := by
    rw [hζ, bdry_push, bdry_cross_iota cp hY.2, map_smul, map_sub, push_push, push_push]
    congr 3
    · congr 1; ext g; exact Q.F_one g
    · congr 1; ext g; exact Q.F_zero g
  have hfibW : Q.π ⁻¹' {o} ⊆ W := fun ξ hξ ↦ by
    change (o, Q.π ξ) ∈ D.W₀
    rw [show Q.π ξ = o from hξ]; exact D.base
  have hζf : bdry k Q.P l ζ ∈ chainsIn k (Q.π ⁻¹' {o}) l := by
    rw [hζb]
    exact Submodule.smul_mem _ _ (sub_mem
      (push_mem_chainsIn (A := Set.univ) (fun g _ ↦ Q.π_j one) (by simp))
      (push_mem_chainsIn (A := Set.univ) (fun g _ ↦ Q.π_j g) (by simp)))
  -- a representative which is small for both covers
  have hcovE : E ∪ W ∪ ∅ = Set.univ := by
    rw [Set.union_empty]
    refine Set.eq_univ_of_forall fun ξ ↦ ?_
    have : Q.datum.e ξ ∈ D.V₀ ∪ D.W₀ := D.cover ▸ Set.mem_univ _
    exact this
  obtain ⟨z', v, hv, hz', hz''⟩ := exists_small hsm (Q.datum.isOpen_S hℓ D.openV (t := t)) hWo
    (Q.datum.isOpen_T hℓ D.openV (t := t)) hEo isOpen_empty (Q.datum.cover D.cover) hcovE ζ
    (chainsIn_mono hfibW _ hζf)
  have hc1 := Q.datum.c₁_mem D.Υ_mem
  have hc2 := Q.datum.c₂_mem hΘ
  -- its value
  have hval : aug k _ (dcap E hnm (Nat.add_zero _) (Q.datum.c₁ D.Υ) (Q.datum.c₂ Θ) z') = 0 := by
    rw [Q.aug_op_R] at hzero
    have hsz : push k Q.F (l + 1) z ∈ small3 k (Q.datum.S ℓ t) W (Q.datum.T ℓ t) (l + 1) := by
      obtain ⟨s, hs, w, hw, t', ht, rfl⟩ := mem_small3.1 hz
      have hEF : ∀ x : C.R.E, (o, Q.π (Q.F x.1)) ∈ D.V₀ := fun x ↦ by
        have h := x.2; rw [Q.π_F, ← C.R_e]; exact h
      refine mem_small3.2 ⟨_, push_mem_chainsIn ?_ hs, _, push_mem_chainsIn ?_ hw, _,
        push_mem_chainsIn ?_ ht, by rw [map_add, map_add]⟩
      · rintro _ ⟨x, hx, rfl⟩
        refine ⟨⟨Q.F x.1, hEF x⟩, ?_, rfl⟩
        have h1 : t - 1 < ℓ (C.R.A x) := hx
        rw [Q.T_F x (hEF x)] at h1; exact h1
      · intro x hx
        change (o, Q.π (Q.F x)) ∈ D.W₀
        rw [Q.π_F, ← C.R_e]; exact hx
      · rintro _ ⟨x, hx, rfl⟩
        refine ⟨⟨Q.F x.1, hEF x⟩, ?_, rfl⟩
        have h1 : ℓ (C.R.A x) < t := hx
        rw [Q.T_F x (hEF x)] at h1; exact h1
    have hdiff : push k Q.F (l + 1) z - z' ∈ nul k W (l + 1) := by
      have a1 := push_nul Q.F (W' := W) (fun x hx ↦ by
        change (o, Q.π (Q.F x)) ∈ D.W₀
        rw [Q.π_F, ← C.R_e]; exact hx) hzY
      have a2 : ζ - z' ∈ nul k W (l + 1) := by rw [hv]; exact bdry_mem_nul v
      rw [map_sub] at a1
      have := sub_mem a2 a1
      rwa [sub_sub_sub_cancel_left] at this
    obtain ⟨s, hs, u, hu⟩ := mem_nul.1 hdiff
    have := aug_bds (dcap_wd hnm (Nat.add_zero _) Q.datum.S_sub hc1 hc2 hsm
      (Q.datum.isOpen_S hℓ D.openV) hWo (Q.datum.isOpen_T hℓ D.openV) (Q.datum.cover D.cover)
      (sub_mem hsz hz') hs hu)
    rw [map_sub, map_sub, hzero, zero_sub, neg_eq_zero] at this
    exact this
  -- the part over the tube
  have hz'b : bdry k Q.P l z' = bdry k Q.P l ζ := by
    rw [eq_comm, ← sub_eq_zero, ← map_sub, hv, bdry_bdry]
  obtain ⟨x, w, t', hw, ht, hxz, hx⟩ := small_part hz'' (show bdryFrom k _ (l + 1) z' ∈ _ from by
    change bdry k Q.P l z' ∈ chainsIn k W l
    rw [hz'b]; exact chainsIn_mono hfibW _ hζf)
  rw [chainsIn_empty] at ht
  obtain rfl : t' = 0 := ht
  rw [add_zero] at hxz
  have hx' : bdryFrom k E (l + 1) x ∈ chainsIn k (Subtype.val ⁻¹' W : Set E) (l + 1 - 1) := by
    rw [Set.preimage_empty, chainsIn_empty, sup_bot_eq] at hx
    exact hx
  have hval' : aug k _ (cap (Nat.add_zero _) (Q.datum.c₂ Θ) (cap hnm (Q.datum.c₁ D.Υ) x)) = 0 := by
    rw [← hxz, map_add, dcap_kill₁ hnm (Nat.add_zero _) hc1.1 hw, add_zero, dcap_apply,
      rho_push] at hval
    exact hval
  rw [aug_cap] at hval'
  -- it is zero in the product of the slice with the loops
  set A : Set {w : M | (o, w) ∈ D.V₀} := (rim o D.V₀ D.W₀) with hA
  have hxt : push k Q.triv (l + 1) x ∈ nul k (A ×ˢ (Set.univ : Set G)) (l + 1) := by
    refine slice_class cp D hnm hΘ.2 hw₀ hΘw hspan hK ?_ ?_
    · rw [bdryFrom_push]
      exact push_mem_chainsIn (f := Q.triv) (fun ξ hξ ↦ Set.mk_mem_prod hξ (Set.mem_univ _)) hx'
    · rw [← push_cap, ← eval_pull]
      exact hval'
  -- hence `ζ` is zero relative to `W`
  have hxn : push k (inc E) (l + 1) x ∈ nul k W (l + 1) := by
    have h1 := homotopy_nul (p := l) cp (Q.Λ : C(E × Iv, Q.P)) (W := (Subtype.val ⁻¹' W : Set E)) (W' := W) (fun ξ hξ s ↦ by
      change (o, Q.π (Q.Λ (ξ, s))) ∈ D.W₀
      rw [Q.π_Λ]; exact hξ) hx'
    have e1 : (Q.Λ : C(E × Iv, Q.P)).comp (endMap 1) = inc E := by ext ξ; exact Q.Λ_one ξ
    have e0 : (Q.Λ : C(E × Iv, Q.P)).comp (endMap 0) = Q.T'.comp Q.triv := by ext ξ; exact Q.Λ_zero ξ
    have e2 : push k (Q.T'.comp Q.triv) (l + 1) x = push k Q.T' (l + 1) (push k Q.triv (l + 1) x) :=
      (push_push Q.triv Q.T' (l + 1) x).symm
    rw [e1, e0] at h1
    have h1' : push k (inc E) (l + 1) x - push k Q.T' (l + 1) (push k Q.triv (l + 1) x) ∈
        nul k W (l + 1) := by rw [← e2]; exact h1
    have h2 := push_nul Q.T' (W' := W) (fun y hy ↦ by
      change (o, Q.π (Q.T' y)) ∈ D.W₀
      rw [Q.π_T']; exact hy.1) hxt
    have := add_mem h1' h2
    rwa [sub_add_cancel] at this
  have hζn : ζ ∈ nul k W (l + 1) := by
    have h1 : ζ - z' ∈ nul k W (l + 1) := by rw [hv]; exact bdry_mem_nul v
    have h2 := add_mem h1 (add_mem hxn (chainsIn_le_nul _ _ hw))
    rwa [hxz, sub_add_cancel] at h2
  obtain ⟨s, hs, u, hu⟩ := mem_nul.1 hζn
  -- the Serre spectral sequence over the complement of the disk
  have hsb : bdry k Q.P l s = bdry k Q.P l ζ := by rw [hu, map_add, bdry_bdry, add_zero]
  have hserre : ∃ s' ∈ chainsIn k (Q.π ⁻¹' {o}) (l + 1), ∃ v', s = s' + bdry k Q.P (l + 1) v' := by
    haveI := D.simply
    let B' := {w : M | (o, w) ∈ D.W₀}
    let π' : C(W, B') := ⟨fun ξ ↦ ⟨Q.π ξ.1, ξ.2⟩, by fun_prop⟩
    let b' : B' := ⟨o, D.base⟩
    have hfib' : HasWeakLifting π' := by
      intro d f H hH
      obtain ⟨H', h1, h2⟩ := Q.fib d ((inc W).comp f) ((inc B').comp H)
        (fun x s hs ↦ congrArg Subtype.val (hH x s hs))
      have hH' : ∀ y, H' y ∈ W := fun y ↦ by
        change (o, Q.π (H' y)) ∈ D.W₀
        rw [h2]; exact (H y).2
      exact ⟨⟨fun y ↦ ⟨H' y, hH' y⟩, H'.continuous.subtype_mk _⟩, fun x ↦ Subtype.ext (h1 x),
        fun y ↦ Subtype.ext (h2 y)⟩
    let i' : C((π' ⁻¹' {b'} : Set W), G) := Q.jinv.comp
      ⟨fun ξ ↦ ⟨ξ.1.1, congrArg Subtype.val ξ.2⟩, by fun_prop⟩
    let j' : C(G, (π' ⁻¹' {b'} : Set W)) :=
      ⟨fun g ↦ ⟨⟨Q.j g, hfibW (Q.π_j g)⟩, Subtype.ext (Q.π_j g)⟩, by fun_prop⟩
    have hji : j'.comp i' = ContinuousMap.id _ := by
      ext ξ; exact Q.j_jinv _
    have hfibre : ∀ p, cyc k (Set.univ : Set G) p ≤ bds k Set.univ p →
        cyc k (Set.univ : Set (π' ⁻¹' {b'} : Set W)) p ≤ bds k Set.univ p := by
      intro p hp c hc
      have h1 : push k i' p c ∈ cyc k (Set.univ : Set G) p := by
        refine ⟨by simp, ?_⟩
        have h0 : bdryFrom k _ p c = 0 := hc.2
        change bdryFrom k G p _ = 0
        rw [bdryFrom_push, h0, map_zero]
      have h2 := push_mem_bds (f := j') (A' := Set.univ) (fun _ _ ↦ trivial) (hp h1)
      rwa [push_push, hji, push_id] at h2
    have hvan := hS W B' π' hfib' b' (l + 1) (by
      intro i hi
      by_cases h1 : i = 0 ∨ i = 1 ∨ n ≤ i
      · exact .inl (D.compl i h1)
      · push_neg at h1
        obtain ⟨h2, h3, h4⟩ := h1
        exact .inr (hfibre _ (hother i hi (by omega) h4)))
    have hsW : push k (inc W) (l + 1) (rho W (l + 1) s) = s := push_rho hs
    have h1 := hvan (rho W (l + 1) s) (by
      change bdry k W l _ ∈ chainsIn k (π' ⁻¹' {b'}) l
      have e : bdry k W l (rho W (l + 1) s) = rho W l (bdry k Q.P l s) := by
        conv_rhs => rw [← hsW, bdry_push, rho_push]
      rw [e, hsb]
      exact chainsIn_mono (fun ξ hξ ↦ Subtype.ext hξ) _ (rho_mem hζf))
    have h2 := push_nul (inc W) (W' := Q.π ⁻¹' {o}) (fun ξ hξ ↦
      (congrArg Subtype.val (show π' ξ = b' from hξ) : Q.π ξ.1 = o)) h1
    rw [hsW] at h2
    exact mem_nul.1 h2
  obtain ⟨s', hs', v', hv'⟩ := hserre
  -- the boundary in the fibre
  let J : C(G, (Q.π ⁻¹' {o} : Set Q.P)) := ⟨fun g ↦ ⟨Q.j g, Q.π_j g⟩, by fun_prop⟩
  set s₀ := push k Q.jinv (l + 1) (rho (Q.π ⁻¹' {o}) (l + 1) s') with hs₀
  have hs₀b : bdry k G l s₀ = (-1 : k) ^ l • (push k (ContinuousMap.const G one) l Y - Y) := by
    have e1 : bdry k Q.P l s' = bdry k Q.P l ζ := by
      rw [← hsb, hv', map_add, bdry_bdry, add_zero]
    have e2 : bdry k _ l (rho (Q.π ⁻¹' {o}) (l + 1) s') = rho (Q.π ⁻¹' {o}) l (bdry k Q.P l s') := by
      conv_rhs => rw [← push_rho hs', bdry_push, rho_push]
    have e3 : push k Q.j l Y = push k (inc (Q.π ⁻¹' {o})) l (push k J l Y) := by
      rw [push_push]; rfl
    have e4 : push k (ContinuousMap.const G (Q.j one)) l Y =
        push k (inc (Q.π ⁻¹' {o})) l (push k (J.comp (ContinuousMap.const G one)) l Y) := by
      rw [push_push]; rfl
    have e5 : Q.jinv.comp J = ContinuousMap.id G := by ext g; exact Q.jinv_j g
    rw [hs₀, bdry_push, e2, e1, hζb, e3, e4]
    simp only [map_smul, map_sub, rho_push]
    rw [push_push, push_push, ← ContinuousMap.comp_assoc, e5, ContinuousMap.id_comp, push_id]
  have hconst : push k (ContinuousMap.const G one) l Y ∈ bds k (Set.univ : Set G) l := by
    obtain ⟨p, hp⟩ : ∃ p, l = p + 1 := ⟨l - 1, by omega⟩
    have hY0 : bdryFrom k G l Y = 0 := hY.2
    subst hp
    exact push_const_bds one hY0
  have h1 : (-1 : k) ^ l • bdry k G l s₀ ∈ bds k (Set.univ : Set G) l :=
    Submodule.smul_mem _ _ ⟨s₀, by simp, rfl⟩
  rw [hs₀b, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul] at h1
  have := sub_mem hconst h1
  rwa [sub_sub_cancel] at this

include hsm hS hℓ hK in
/-- **The augmentation of the right cut is not zero** [CDZ, Lemma 6.2]. -/
theorem augNonzero (D : ThomData k n o U) {C : CutGeometry M G ℓ o D.V₀ δ}
    (Q : PathGeometry C one) {mm : LoopMul k ℓ one} (L : LoopAlgebra mm n) :
    C.AugNonzero D.W₀ D.Υ cp L := by
  intro q hnm hq t Θ hΘ hΘw Y hY hYy z hz hzY hzero
  have hlam := L.lam_pos
  have hdeg := L.deg
  have hdv := L.dv_lt
  apply L.y_ne (q + 1)
  have hYb := bds_of_aug (l := L.lam * (q + 1)) cp hK hsm hS hℓ D Q (Nat.mul_pos hlam (Nat.succ_pos q)) hnm hΘ
    (L.w_cyc q).2 hΘw (L.w_span q) (fun i hi h1 h2 ↦ L.other _ (fun r hr ↦ ?_) (fun r hr ↦ ?_))
    hY hz hzY hzero
  · have := sub_mem hYb hYy
    rwa [sub_sub_cancel] at this
  · rcases Nat.lt_or_ge r (q + 1) with h | h
    · have := Nat.mul_le_mul_left L.lam (Nat.le_of_lt_succ h)
      rw [Nat.mul_succ] at hr hi
      omega
    · have := Nat.mul_le_mul_left L.lam h
      omega
  · rcases Nat.lt_or_ge r q with h | h
    · have := Nat.mul_le_mul_left L.lam (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at this
      rw [Nat.mul_succ] at hr hi
      omega
    · rcases Nat.lt_or_ge q r with h' | h'
      · have := Nat.mul_le_mul_left L.lam (show q + 1 ≤ r from h')
        omega
      · obtain rfl : r = q := le_antisymm h' h
        rw [Nat.mul_succ] at hr hi
        omega

end PathGeometry

end RecipLen.Cuts
