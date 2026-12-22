-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Cuts.FacesRight
public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex

/-!
Relative homology on chains: compatibility of products and maps, the fundamental chain of the
interval, and the two vanishing sides of the cut square.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace RecipLen.Cuts

variable {k : Type} [Field k]

variable (k) in
/-- The chains which are zero in homology relative to `W`. -/
abbrev nul {X : Type} [TopologicalSpace X] (W : Set X) (q : ℕ) : Submodule k (Chain k X q) :=
  boundariesMod (chainsIn k W) (chainsIn k Set.univ) q

section Basic

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem mem_nul {W : Set X} {q : ℕ} {z : Chain k X q} : z ∈ nul k W q ↔
    ∃ s ∈ chainsIn k W q, ∃ w, z = s + bdry k X q w := by
  rw [mem_boundariesMod]
  exact ⟨fun ⟨s, hs, w, _, h⟩ ↦ ⟨s, hs, w, h.symm⟩, fun ⟨s, hs, w, h⟩ ↦ ⟨s, hs, w, by simp, h.symm⟩⟩

theorem bdry_mem_nul {W : Set X} {q : ℕ} (w : Chain k X (q + 1)) : bdry k X q w ∈ nul k W q :=
  mem_nul.2 ⟨0, zero_mem _, w, by simp⟩

theorem chainsIn_le_nul (W : Set X) (q : ℕ) : chainsIn k W q ≤ nul k W q := le_sup_left

theorem bds_le_nul (W A : Set X) (q : ℕ) : bds k A q ≤ nul k W q := by
  rintro _ ⟨w, -, rfl⟩
  exact bdry_mem_nul w

theorem push_nul (f : C(X, Y)) {W : Set X} {W' : Set Y} (h : ∀ x ∈ W, f x ∈ W') {q : ℕ}
    {z : Chain k X q} (hz : z ∈ nul k W q) : push k f q z ∈ nul k W' q := by
  obtain ⟨s, hs, w, rfl⟩ := mem_nul.1 hz
  exact mem_nul.2 ⟨_, push_mem_chainsIn h hs, push k f _ w, by rw [map_add, bdry_push]⟩

variable (cp : CrossProduct k)

theorem bdry_cross_left {p q n : ℕ} (h : p + q = n) (x : Chain k X (p + 1)) {y : Chain k Y q}
    (hy : bdryFrom k Y q y = 0) :
    bdry k (X × Y) n (cp.cross (show (p + 1) + q = n + 1 by omega) x y) =
      cp.cross h (bdry k X p x) y := by
  cases q with
  | zero => exact cp.bdry_zero_right h x y
  | succ q =>
    have hy' : bdry k Y q y = 0 := hy
    have := cp.bdry_succ h (show (p + 1) + q = n by omega) x y
    rw [hy', map_zero, smul_zero, add_zero] at this
    exact this

theorem bdry_cross_right {p q n : ℕ} (h : p + q = n) {x : Chain k X p} (y : Chain k Y (q + 1))
    (hx : bdryFrom k X p x = 0) :
    bdry k (X × Y) n (cp.cross (show p + (q + 1) = n + 1 by omega) x y) =
      (-1 : k) ^ p • cp.cross h x (bdry k Y q y) := by
  cases p with
  | zero => rw [pow_zero, one_smul]; exact cp.bdry_zero_left h x y
  | succ p =>
    have hx' : bdry k X p x = 0 := hx
    have := cp.bdry_succ (show p + (q + 1) = n by omega) h x y
    rw [hx', map_zero, LinearMap.zero_apply, zero_add] at this
    exact this

theorem cross_cyc {p q n : ℕ} (h : p + q = n) {x : Chain k X p} {y : Chain k Y q}
    (hx : bdryFrom k X p x = 0) (hy : bdryFrom k Y q y = 0) :
    bdryFrom k (X × Y) n (cp.cross h x y) = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    cases p with
    | zero =>
      obtain rfl : q = n + 1 := by omega
      have hy' : bdry k Y n y = 0 := hy
      have := bdry_cross_right cp (Nat.zero_add n) y hx
      rw [hy', map_zero, smul_zero] at this
      exact this
    | succ p =>
      have hx' : bdry k X p x = 0 := hx
      have := bdry_cross_left cp (show p + q = n by omega) x hy
      rw [hx', map_zero, LinearMap.zero_apply] at this
      exact this

theorem cross_nul_left {p q n : ℕ} (h : p + q = n) {W : Set X} {x : Chain k X p} {y : Chain k Y q}
    (hx : x ∈ nul k W p) (hy : bdryFrom k Y q y = 0) :
    cp.cross h x y ∈ nul k (W ×ˢ (Set.univ : Set Y)) n := by
  obtain ⟨s, hs, w, rfl⟩ := mem_nul.1 hx
  rw [map_add, LinearMap.add_apply, ← bdry_cross_left cp h w hy]
  exact add_mem (chainsIn_le_nul _ _ (cross_mem cp h hs (by simp))) (bdry_mem_nul _)

theorem cross_nul_right {p q n : ℕ} (h : p + q = n) {W : Set Y} {x : Chain k X p} {y : Chain k Y q}
    (hx : bdryFrom k X p x = 0) (hy : y ∈ nul k W q) :
    cp.cross h x y ∈ nul k ((Set.univ : Set X) ×ˢ W) n := by
  obtain ⟨s, hs, w, rfl⟩ := mem_nul.1 hy
  have e := congrArg (fun z ↦ (-1 : k) ^ p • z) (bdry_cross_right cp h w hx)
  simp only [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul] at e
  rw [map_add, ← e, ← map_smul]
  exact add_mem (chainsIn_le_nul _ _ (cross_mem cp h (by simp) hs)) (bdry_mem_nul _)

end Basic

/-! ### The interval -/

/-- The parameter interval. -/
abbrev Iv : Type := unitInterval

variable (k) in
/-- The fundamental chain of the interval. -/
def iota : Chain k Iv 1 :=
  Finsupp.single (Convexity.StdSimplex.homeomorphI : C(TopSimplex 1, Iv)) 1

theorem bdry_iota : bdry k Iv 0 (iota k) = pt k (1 : Iv) - pt k (0 : Iv) := by
  have h : ∀ i : Fin 2, ((Convexity.StdSimplex.homeomorphI : C(TopSimplex 1, Iv)).comp
      (simplexMap (Fin.succAbove i))) = ContinuousMap.const _ (if i = 0 then (1 : Iv) else 0) := by
    intro i
    ext t
    haveI : Subsingleton (TopSimplex 0) :=
      inferInstanceAs (Subsingleton (Convexity.StdSimplex ℝ (Fin 1)))
    have ht : t = Convexity.StdSimplex.single 0 := Subsingleton.elim _ _
    subst ht
    change ((Convexity.StdSimplex.homeomorphI (Convexity.StdSimplex.map (Fin.succAbove i)
      (Convexity.StdSimplex.single 0)) : Iv) : ℝ) = _
    rw [Convexity.StdSimplex.map_single]
    fin_cases i
    · simp
    · simp
  rw [iota, bdry_single, Fin.sum_univ_two, h, h, pt, pt]
  simp [sub_eq_add_neg]

section Ends

variable (cp : CrossProduct k) {Z : Type} [TopologicalSpace Z]

/-- The end `Z × {b}`. -/
def endMap (b : Iv) : C(Z, Z × Iv) := (ContinuousMap.id Z).prodMk (ContinuousMap.const Z b)

theorem bdry_cross_iota {p : ℕ} {x : Chain k Z p} (hx : bdryFrom k Z p x = 0) :
    bdry k (Z × Iv) p (cp.cross rfl x (iota k)) =
      (-1 : k) ^ p • (push k (endMap 1) p x - push k (endMap 0) p x) := by
  rw [bdry_cross_right cp (Nat.add_zero p) (iota k) hx, bdry_iota, map_sub, cp.pt_right,
    cp.pt_right]
  rfl

theorem bdry_cross_iota_mem {p : ℕ} {x : Chain k Z p} (hx : bdryFrom k Z p x = 0)
    {W : Set (Z × Iv)} (h0 : ∀ z, (z, 0) ∈ W) (h1 : ∀ z, (z, 1) ∈ W) :
    bdry k (Z × Iv) p (cp.cross rfl x (iota k)) ∈ chainsIn k W p := by
  rw [bdry_cross_iota cp hx]
  exact Submodule.smul_mem _ _ (sub_mem
    (push_mem_chainsIn (A := Set.univ) (fun z _ ↦ h1 z) (by simp))
    (push_mem_chainsIn (A := Set.univ) (fun z _ ↦ h0 z) (by simp)))

/-- The product of a boundary with the interval is zero relative to the ends. -/
theorem bds_cross_iota {p : ℕ} {x : Chain k Z p} (hx : x ∈ bds k Set.univ p) {W : Set (Z × Iv)}
    (h0 : ∀ z, (z, 0) ∈ W) (h1 : ∀ z, (z, 1) ∈ W) :
    cp.cross rfl x (iota k) ∈ nul k W (p + 1) := by
  obtain ⟨v, -, rfl⟩ := hx
  have e := cp.bdry_succ (show p + (0 + 1) = p + 1 by omega) (show (p + 1) + 0 = p + 1 by omega)
    v (iota k)
  rw [bdry_iota, map_sub, cp.pt_right, cp.pt_right] at e
  have e' := eq_sub_of_add_eq e.symm
  rw [e']
  exact sub_mem (bdry_mem_nul _) (Submodule.smul_mem _ _ (chainsIn_le_nul _ _ (sub_mem
    (push_mem_chainsIn (A := Set.univ) (fun z _ ↦ h1 z) (by simp))
    (push_mem_chainsIn (A := Set.univ) (fun z _ ↦ h0 z) (by simp)))))

include cp in
/-- A homotopy moves a cycle inside the set in which it takes place. -/
theorem homotopy_bds {Z' : Type} [TopologicalSpace Z'] (Φ : C(Z × Iv, Z')) {A : Set Z}
    {A' : Set Z'} (hA : ∀ z ∈ A, ∀ s, Φ (z, s) ∈ A') {p : ℕ} {x : Chain k Z p}
    (hx : x ∈ cyc k A p) :
    push k (Φ.comp (endMap 1)) p x - push k (Φ.comp (endMap 0)) p x ∈ bds k A' p := by
  have e := bdry_cross_iota cp hx.2
  refine ⟨(-1 : k) ^ p • push k Φ (p + 1) (cp.cross rfl x (iota k)), Submodule.smul_mem _ _
    (push_mem_chainsIn (fun z hz ↦ hA z.1 hz.1 z.2) (cross_mem cp rfl hx.1
      (show iota k ∈ chainsIn k Set.univ 1 by simp))), ?_⟩
  rw [map_smul, bdry_push, e, map_smul, smul_smul, ← mul_pow, map_sub, push_push, push_push]
  simp

end Ends

/-! ### The two vanishing sides -/

section Vanish

variable (cp : CrossProduct k) (hsm : SmallSimplices k)
  {M' G : Type} [TopologicalSpace M'] [TopologicalSpace G]
  {R Y : Type} [TopologicalSpace R] [TopologicalSpace Y] {V₀ W₀ : Set M'}
  (hV : IsOpen V₀) (hW : IsOpen W₀) (hVW : V₀ ∪ W₀ = Set.univ)
  {ℓ : G → ℝ} (hℓ : Continuous ℓ) {t K : ℝ}
  {n m N r q j N' r' : ℕ} {Υ : Cochain k M' n} {Θ : Cochain k G m}
  (hΥ : Υ ∈ relCocycles k W₀ n) (hΘ : Θ ∈ relCocycles k (lev ℓ t) m)

/-- The points of an open set where a function is below `c`. -/
def subLt (E : Set R) (f : E → ℝ) (c : ℝ) : Set R := Subtype.val '' {x : E | f x < c}

theorem subLt_open {E : Set R} (hE : IsOpen E) {f : E → ℝ} (hf : Continuous f) (c : ℝ) :
    IsOpen (subLt E f c) :=
  hE.isOpenEmbedding_subtypeVal.isOpenMap _ (isOpen_lt hf continuous_const)

theorem subLt_sub {E : Set R} {f : E → ℝ} {c : ℝ} : subLt E f c ⊆ E := by
  rintro _ ⟨x, -, rfl⟩; exact x.2

theorem mem_subLt {E : Set R} {f : E → ℝ} {c : ℝ} (x : E) : (x : R) ∈ subLt E f c ↔ f x < c := by
  constructor
  · rintro ⟨y, hy, e⟩; rwa [Subtype.ext e] at hy
  · exact fun h ↦ ⟨x, h, rfl⟩

include hV hW hVW hℓ hΥ hΘ hsm in
/-- The side `s = 1`: a small representative of the product whose cut bounds below the level. -/
theorem vanish_face_left (h1 : n + r = N + 1) (hj : N + 1 + j = N' + 1) (h1' : n + r' = N' + 1)
    (h2' : m + q = r') (hmj : m < j) (D : Datum V₀ G (R × Y)) (e : C(R, M'))
    (he : ∀ x, D.e x = e x.1) (B₁ : C((e ⁻¹' V₀ : Set R), G))
    (hB : ∀ x (h : x.1.1 ∈ e ⁻¹' V₀), D.B x = B₁ ⟨x.1.1, h⟩)
    (hK : ∀ x, ℓ (D.A x) + ℓ (D.B x) < K) {z₀ : Chain k R (N + 1)}
    (hz₀ : bdry k R N z₀ ∈ chainsIn k (e ⁻¹' W₀) N) {y : Chain k Y j} (hy : bdryFrom k Y j y = 0) :
    ∃ z ∈ small3 k (D.S ℓ t) (D.e ⁻¹' W₀) (D.T ℓ t) (N' + 1),
      cp.cross hj z₀ y - z ∈ nul k (D.e ⁻¹' W₀) (N' + 1) ∧
        D.op h1' h2' Υ Θ z ∈ bds k (lev ℓ (K - t + 1)) q := by
  set f : (e ⁻¹' V₀ : Set R) → ℝ := fun x ↦ ℓ (B₁ x) with hf
  have hfc : Continuous f := hℓ.comp B₁.continuous
  have hE : IsOpen (e ⁻¹' V₀) := hV.preimage e.continuous
  set S' := subLt (e ⁻¹' V₀) f (K - t + 1) with hS'
  set T' := subLt (e ⁻¹' V₀) (fun x ↦ -f x) (-(K - t)) with hT'
  have oS : IsOpen S' := subLt_open hE hfc _
  have oT : IsOpen T' := subLt_open hE hfc.neg _
  have hcov : S' ∪ e ⁻¹' W₀ ∪ T' = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    have hx : e x ∈ V₀ ∪ W₀ := hVW ▸ Set.mem_univ _
    rcases hx with hx | hx
    · rcases lt_or_ge (f ⟨x, hx⟩) (K - t + 1) with h | h
      · exact .inl (.inl ⟨⟨x, hx⟩, h, rfl⟩)
      · refine .inr ⟨⟨x, hx⟩, ?_, rfl⟩
        change -f ⟨x, hx⟩ < -(K - t)
        linarith
    · exact .inl (.inr hx)
  have hWe : D.e ⁻¹' W₀ = (e ⁻¹' W₀) ×ˢ (Set.univ : Set Y) := by
    ext x; simp [he]
  have hcov' : S' ×ˢ (Set.univ : Set Y) ∪ D.e ⁻¹' W₀ ∪ T' ×ˢ (Set.univ : Set Y) = Set.univ := by
    rw [hWe, ← Set.union_prod, ← Set.union_prod, hcov, Set.univ_prod_univ]
  have hSE : S' ×ˢ (Set.univ : Set Y) ⊆ D.E := fun x hx ↦ by
    have h3 : x.1 ∈ e ⁻¹' V₀ := subLt_sub hx.1
    change D.e x ∈ V₀; rw [he]; exact h3
  have hc : D.c₂ Θ ∈ relCocycles k (Subtype.val ⁻¹' (T' ×ˢ (Set.univ : Set Y)) : Set D.E) m := by
    refine pull_rel D.A (fun x hx ↦ ?_) hΘ
    have h3 : x.1.1 ∈ e ⁻¹' V₀ := subLt_sub hx.1
    have h4 := (mem_subLt ⟨x.1.1, h3⟩).1 hx.1
    have h5 := hK x
    rw [hB x h3] at h5
    change ℓ (D.A x) < t
    simp only [hf] at h4
    linarith
  -- a small representative of the first factor, and one of the product
  obtain ⟨z₁, w₁, e₁, hz₁, -⟩ := exists_small hsm oS (hW.preimage e.continuous) oT oS oT hcov hcov
    z₀ hz₀
  have hb : bdry k (R × Y) N' (cp.cross hj z₀ y) ∈ chainsIn k (D.e ⁻¹' W₀) N' := by
    rw [bdry_cross_left cp (show N + j = N' by omega) z₀ hy, hWe]
    exact cross_mem cp _ hz₀ (by simp)
  obtain ⟨z, w, e₂, hz, hz'⟩ := exists_small hsm (D.isOpen_S hℓ hV (t := t))
    (hW.preimage D.e.continuous) (D.isOpen_T hℓ hV (t := t)) (oS.prod isOpen_univ)
    (oT.prod isOpen_univ) (D.cover hVW) hcov' _ hb
  refine ⟨z, hz, by rw [e₂]; exact bdry_mem_nul w, ?_⟩
  have hz₁' : cp.cross hj z₁ y ∈ small3 k (S' ×ˢ (Set.univ : Set Y)) (D.e ⁻¹' W₀)
      (T' ×ˢ (Set.univ : Set Y)) (N' + 1) := by
    rw [hWe]; exact cross_small_left cp hj y hz₁
  have hdiff : z - cp.cross hj z₁ y ∈ nul k (D.e ⁻¹' W₀) (N' + 1) := by
    have a1 : z₀ - z₁ ∈ nul k (e ⁻¹' W₀) (N + 1) := by rw [e₁]; exact bdry_mem_nul w₁
    have a2 := cross_nul_left cp hj a1 hy
    rw [← hWe, map_sub, LinearMap.sub_apply] at a2
    have a3 : cp.cross hj z₀ y - z ∈ nul k (D.e ⁻¹' W₀) (N' + 1) := by
      rw [e₂]; exact bdry_mem_nul w
    have := sub_mem a2 a3
    rwa [sub_sub_sub_cancel_left] at this
  obtain ⟨s, hs, v, hv⟩ := mem_nul.1 hdiff
  have hBS : Set.MapsTo D.B (Subtype.val ⁻¹' (S' ×ˢ (Set.univ : Set Y)) : Set D.E)
      (lev ℓ (K - t + 1)) := fun x hx ↦ by
    have h3 : x.1.1 ∈ e ⁻¹' V₀ := subLt_sub hx.1
    rw [hB x h3]
    exact (mem_subLt ⟨x.1.1, h3⟩).1 hx.1
  have b1 := D.op_wd h1' h2' hℓ hV hW hVW hΥ hsm hSE (oS.prod isOpen_univ) (oT.prod isOpen_univ)
    hcov' hc hBS (sub_mem hz' hz₁') hs hv
  have hb₁ : bdryFrom k R (N + 1) z₁ ∈ chainsIn k (e ⁻¹' W₀) (N + 1 - 1) := by
    change bdry k R N z₁ ∈ chainsIn k (e ⁻¹' W₀) N
    have : bdry k R N z₁ = bdry k R N z₀ := by
      rw [← sub_eq_zero, ← map_sub, ← neg_sub, e₁, map_neg, bdry_bdry, neg_zero]
    rw [this]; exact hz₀
  have b2 := vanish_left cp h1 hΥ hj h1' h2' e D he subLt_sub hmj B₁ hB hc
    (A' := lev ℓ (K - t + 1)) (fun x hx ↦ (mem_subLt x).1 hx) hz₁ hb₁ hy
  have := add_mem b1 b2
  rwa [map_sub, sub_add_cancel] at this

include hV hW hVW hℓ hΥ hΘ hsm in
/-- The side `h = 0`. -/
theorem vanish_face_right (h1 : n + r = N + 1) (hj : j + (N + 1) = N' + 1) (h1' : n + r' = N' + 1)
    (h2' : m + q = r') (hmj : m < j) (D : Datum V₀ G (Y × R)) (e : C(R, M'))
    (he : ∀ x, D.e x = e x.2) (B₁ : C((e ⁻¹' V₀ : Set R), G))
    (hB : ∀ x (h : x.1.2 ∈ e ⁻¹' V₀), D.B x = B₁ ⟨x.1.2, h⟩)
    (hK : ∀ x, ℓ (D.A x) + ℓ (D.B x) < K) {z₀ : Chain k R (N + 1)}
    (hz₀ : bdry k R N z₀ ∈ chainsIn k (e ⁻¹' W₀) N) {y : Chain k Y j} (hy : bdryFrom k Y j y = 0) :
    ∃ z ∈ small3 k (D.S ℓ t) (D.e ⁻¹' W₀) (D.T ℓ t) (N' + 1),
      cp.cross hj y z₀ - z ∈ nul k (D.e ⁻¹' W₀) (N' + 1) ∧
        D.op h1' h2' Υ Θ z ∈ bds k (lev ℓ (K - t + 1)) q := by
  set f : (e ⁻¹' V₀ : Set R) → ℝ := fun x ↦ ℓ (B₁ x) with hf
  have hfc : Continuous f := hℓ.comp B₁.continuous
  have hE : IsOpen (e ⁻¹' V₀) := hV.preimage e.continuous
  set S' := subLt (e ⁻¹' V₀) f (K - t + 1) with hS'
  set T' := subLt (e ⁻¹' V₀) (fun x ↦ -f x) (-(K - t)) with hT'
  have oS : IsOpen S' := subLt_open hE hfc _
  have oT : IsOpen T' := subLt_open hE hfc.neg _
  have hcov : S' ∪ e ⁻¹' W₀ ∪ T' = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    have hx : e x ∈ V₀ ∪ W₀ := hVW ▸ Set.mem_univ _
    rcases hx with hx | hx
    · rcases lt_or_ge (f ⟨x, hx⟩) (K - t + 1) with h | h
      · exact .inl (.inl ⟨⟨x, hx⟩, h, rfl⟩)
      · refine .inr ⟨⟨x, hx⟩, ?_, rfl⟩
        change -f ⟨x, hx⟩ < -(K - t)
        linarith
    · exact .inl (.inr hx)
  have hWe : D.e ⁻¹' W₀ = (Set.univ : Set Y) ×ˢ (e ⁻¹' W₀) := by
    ext x; simp [he]
  have hcov' : (Set.univ : Set Y) ×ˢ S' ∪ D.e ⁻¹' W₀ ∪ (Set.univ : Set Y) ×ˢ T' = Set.univ := by
    rw [hWe, ← Set.prod_union, ← Set.prod_union, hcov, Set.univ_prod_univ]
  have hSE : (Set.univ : Set Y) ×ˢ S' ⊆ D.E := fun x hx ↦ by
    have h3 : x.2 ∈ e ⁻¹' V₀ := subLt_sub hx.2
    change D.e x ∈ V₀; rw [he]; exact h3
  have hc : D.c₂ Θ ∈ relCocycles k (Subtype.val ⁻¹' ((Set.univ : Set Y) ×ˢ T') : Set D.E) m := by
    refine pull_rel D.A (fun x hx ↦ ?_) hΘ
    have h3 : x.1.2 ∈ e ⁻¹' V₀ := subLt_sub hx.2
    have h4 := (mem_subLt ⟨x.1.2, h3⟩).1 hx.2
    have h5 := hK x
    rw [hB x h3] at h5
    change ℓ (D.A x) < t
    simp only [hf] at h4
    linarith
  obtain ⟨z₁, w₁, e₁, hz₁, -⟩ := exists_small hsm oS (hW.preimage e.continuous) oT oS oT hcov hcov
    z₀ hz₀
  have hb : bdry k (Y × R) N' (cp.cross hj y z₀) ∈ chainsIn k (D.e ⁻¹' W₀) N' := by
    rw [bdry_cross_right cp (show j + N = N' by omega) z₀ hy, hWe]
    exact Submodule.smul_mem _ _ (cross_mem cp _ (by simp) hz₀)
  obtain ⟨z, w, e₂, hz, hz'⟩ := exists_small hsm (D.isOpen_S hℓ hV (t := t))
    (hW.preimage D.e.continuous) (D.isOpen_T hℓ hV (t := t)) (isOpen_univ.prod oS)
    (isOpen_univ.prod oT) (D.cover hVW) hcov' _ hb
  refine ⟨z, hz, by rw [e₂]; exact bdry_mem_nul w, ?_⟩
  have hz₁' : cp.cross hj y z₁ ∈ small3 k ((Set.univ : Set Y) ×ˢ S') (D.e ⁻¹' W₀)
      ((Set.univ : Set Y) ×ˢ T') (N' + 1) := by
    rw [hWe]; exact cross_small_right cp hj y hz₁
  have hdiff : z - cp.cross hj y z₁ ∈ nul k (D.e ⁻¹' W₀) (N' + 1) := by
    have a1 : z₀ - z₁ ∈ nul k (e ⁻¹' W₀) (N + 1) := by rw [e₁]; exact bdry_mem_nul w₁
    have a2 := cross_nul_right cp hj hy a1
    rw [← hWe, map_sub] at a2
    have a3 : cp.cross hj y z₀ - z ∈ nul k (D.e ⁻¹' W₀) (N' + 1) := by
      rw [e₂]; exact bdry_mem_nul w
    have := sub_mem a2 a3
    rwa [sub_sub_sub_cancel_left] at this
  obtain ⟨s, hs, v, hv⟩ := mem_nul.1 hdiff
  have hBS : Set.MapsTo D.B (Subtype.val ⁻¹' ((Set.univ : Set Y) ×ˢ S') : Set D.E)
      (lev ℓ (K - t + 1)) := fun x hx ↦ by
    have h3 : x.1.2 ∈ e ⁻¹' V₀ := subLt_sub hx.2
    rw [hB x h3]
    exact (mem_subLt ⟨x.1.2, h3⟩).1 hx.2
  have b1 := D.op_wd h1' h2' hℓ hV hW hVW hΥ hsm hSE (isOpen_univ.prod oS) (isOpen_univ.prod oT)
    hcov' hc hBS (sub_mem hz' hz₁') hs hv
  have hb₁ : bdryFrom k R (N + 1) z₁ ∈ chainsIn k (e ⁻¹' W₀) (N + 1 - 1) := by
    change bdry k R N z₁ ∈ chainsIn k (e ⁻¹' W₀) N
    have : bdry k R N z₁ = bdry k R N z₀ := by
      rw [← sub_eq_zero, ← map_sub, ← neg_sub, e₁, map_neg, bdry_bdry, neg_zero]
    rw [this]; exact hz₀
  have b2 := vanish_right cp h1 hΥ hj h1' h2' e D he subLt_sub hmj B₁ hB hc
    (A' := lev ℓ (K - t + 1)) (fun x hx ↦ (mem_subLt x).1 hx) hz₁ hb₁ hy
  have := add_mem b1 b2
  rwa [map_sub, sub_add_cancel] at this

end Vanish

end RecipLen.Cuts
