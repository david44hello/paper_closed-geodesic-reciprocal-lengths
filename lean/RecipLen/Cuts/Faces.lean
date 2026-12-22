-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Cuts.Localize

/-!
The data of a cut on a space `P`: a map `e` to a space `M'` with a relative cocycle `Υ`, and two
maps `A` (tested) and `B` (retained) defined over an open set `V₀` of `M'`. The operator of a cut, its
well-definedness with control of levels, its naturality, and its values on products.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace RecipLen.Cuts

variable {k : Type} [Field k] {M' G : Type} [TopologicalSpace M'] [TopologicalSpace G]

/-- The data of a cut on `P`. -/
structure Datum (V₀ : Set M') (G P : Type) [TopologicalSpace G] [TopologicalSpace P] where
  e : C(P, M')
  A : C((e ⁻¹' V₀ : Set P), G)
  B : C((e ⁻¹' V₀ : Set P), G)

namespace Datum

variable {V₀ W₀ : Set M'} {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']

/-- Where the cut is defined. -/
abbrev E (D : Datum V₀ G P) : Set P := D.e ⁻¹' V₀

/-- The pullback of the data. -/
def comp (D : Datum V₀ G P) (f : C(P', P)) : Datum V₀ G P' where
  e := D.e.comp f
  A := D.A.comp ⟨fun x ↦ ⟨f x.1, x.2⟩, by fun_prop⟩
  B := D.B.comp ⟨fun x ↦ ⟨f x.1, x.2⟩, by fun_prop⟩

variable (D : Datum V₀ G P)

/-- Where the tested loop is longer than `t - 1`. -/
def S (ℓ : G → ℝ) (t : ℝ) : Set P := Subtype.val '' {x : D.E | t - 1 < ℓ (D.A x)}

/-- Where the tested loop is shorter than `t`. -/
def T (ℓ : G → ℝ) (t : ℝ) : Set P := Subtype.val '' {x : D.E | ℓ (D.A x) < t}

variable {n m N r q : ℕ} (h1 : n + r = N) (h2 : m + q = r) (Υ : Cochain k M' n)
  (Θ : Cochain k G m)

/-- The first cocycle on the domain of the cut. -/
abbrev c₁ : Cochain k D.E n := pullCochain k (D.e.comp (inc D.E)) n Υ

/-- The second cocycle on the domain of the cut. -/
abbrev c₂ : Cochain k D.E m := pullCochain k D.A m Θ

/-- The operator of the cut. -/
def op : Chain k P N →ₗ[k] Chain k G q :=
  (push k D.B q).comp (dcap D.E h1 h2 (D.c₁ Υ) (D.c₂ Θ))

theorem op_apply (z : Chain k P N) :
    D.op h1 h2 Υ Θ z = push k D.B q (dcap D.E h1 h2 (D.c₁ Υ) (D.c₂ Θ) z) := rfl

theorem op_comp (f : C(P', P)) (z : Chain k P' N) :
    D.op h1 h2 Υ Θ (push k f N z) = (D.comp f).op h1 h2 Υ Θ z := by
  rw [op_apply, dcap_natural f (E' := (D.comp f).E) (fun _ ↦ Iff.rfl)
    ⟨fun x ↦ ⟨f x.1, x.2⟩, by fun_prop⟩ (fun _ ↦ rfl), push_push]
  rfl

variable {ℓ : G → ℝ} {t : ℝ} (hℓ : Continuous ℓ) (hV : IsOpen V₀) (hW : IsOpen W₀)
  (hVW : V₀ ∪ W₀ = Set.univ)

theorem S_sub : D.S ℓ t ⊆ D.E := by
  rintro _ ⟨x, -, rfl⟩; exact x.2

theorem T_sub : D.T ℓ t ⊆ D.E := by
  rintro _ ⟨x, -, rfl⟩; exact x.2

include hℓ hV in
theorem isOpen_S : IsOpen (D.S ℓ t) :=
  (hV.preimage D.e.continuous).isOpenEmbedding_subtypeVal.isOpenMap _
    (isOpen_lt continuous_const (hℓ.comp D.A.continuous))

include hℓ hV in
theorem isOpen_T : IsOpen (D.T ℓ t) :=
  (hV.preimage D.e.continuous).isOpenEmbedding_subtypeVal.isOpenMap _
    (isOpen_lt (hℓ.comp D.A.continuous) continuous_const)

include hVW in
theorem cover : D.S ℓ t ∪ D.e ⁻¹' W₀ ∪ D.T ℓ t = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  have hx : D.e x ∈ V₀ ∪ W₀ := hVW ▸ Set.mem_univ _
  rcases hx with hx | hx
  · rcases lt_or_ge (ℓ (D.A ⟨x, hx⟩)) t with h | h
    · exact .inr ⟨⟨x, hx⟩, h, rfl⟩
    · exact .inl (.inl ⟨⟨x, hx⟩, by change t - 1 < _; linarith, rfl⟩)
  · exact .inl (.inr hx)

variable {Υ Θ} (hΥ : Υ ∈ relCocycles k W₀ n) (hΘ : Θ ∈ relCocycles k (lev ℓ t) m)

include hΥ in
theorem c₁_mem : D.c₁ Υ ∈ relCocycles k (Subtype.val ⁻¹' (D.e ⁻¹' W₀) : Set D.E) n :=
  pull_rel (D.e.comp (inc D.E)) (B := Subtype.val ⁻¹' (D.e ⁻¹' W₀)) (fun _ hx ↦ hx) hΥ

include hΘ in
theorem c₂_mem : D.c₂ Θ ∈ relCocycles k (Subtype.val ⁻¹' (D.T ℓ t) : Set D.E) m := by
  refine pull_rel D.A (fun x hx ↦ ?_) hΘ
  obtain ⟨y, hy, e⟩ := hx
  rwa [Subtype.ext e] at hy

theorem small_push (f : C(P', P)) {z : Chain k P' N}
    (hz : z ∈ small3 k ((D.comp f).S ℓ t) ((D.comp f).e ⁻¹' W₀) ((D.comp f).T ℓ t) N) :
    push k f N z ∈ small3 k (D.S ℓ t) (D.e ⁻¹' W₀) (D.T ℓ t) N := by
  obtain ⟨s, hs, w, hw, t', ht, rfl⟩ := mem_small3.1 hz
  refine mem_small3.2 ⟨_, push_mem_chainsIn ?_ hs, _, push_mem_chainsIn ?_ hw, _,
    push_mem_chainsIn ?_ ht, by rw [map_add, map_add]⟩
  · rintro _ ⟨x, hx, rfl⟩; exact ⟨⟨f x.1, x.2⟩, hx, rfl⟩
  · exact fun x hx ↦ hx
  · rintro _ ⟨x, hx, rfl⟩; exact ⟨⟨f x.1, x.2⟩, hx, rfl⟩

/-- Control of the level of the retained loop. -/
theorem mapsTo_lev {K : ℝ} (hK : ∀ x, ℓ (D.A x) + ℓ (D.B x) < K) :
    Set.MapsTo D.B (Subtype.val ⁻¹' (D.S ℓ t) : Set D.E) (lev ℓ (K - t + 1)) := by
  rintro x ⟨y, hy, e⟩
  rw [Subtype.ext e] at hy
  have h1 := hK x
  have h2 : t - 1 < ℓ (D.A x) := hy
  change ℓ (D.B x) < K - t + 1
  linarith

variable (hsm : SmallSimplices k)

include hsm hV hW hVW hΥ hℓ in
/-- **The operator of a cut is well defined**, for any cover on which the cocycles vanish. -/
theorem op_wd {S T : Set P} (hSE : S ⊆ D.E) (hS : IsOpen S) (hT : IsOpen T)
    (hcov : S ∪ D.e ⁻¹' W₀ ∪ T = Set.univ)
    (hc : D.c₂ Θ ∈ relCocycles k (Subtype.val ⁻¹' T : Set D.E) m) {A' : Set G}
    (hB : Set.MapsTo D.B (Subtype.val ⁻¹' S : Set D.E) A') {z s : Chain k P N}
    {w : Chain k P (N + 1)} (hz : z ∈ small3 k S (D.e ⁻¹' W₀) T N)
    (hs : s ∈ chainsIn k (D.e ⁻¹' W₀) N) (h : z = s + bdry k P N w) :
    D.op h1 h2 Υ Θ z ∈ bds k A' q :=
  push_mem_bds hB (dcap_wd h1 h2 hSE (D.c₁_mem hΥ) hc hsm hS (hW.preimage D.e.continuous) hT hcov
    hz hs h)

include hΥ in
theorem op_cyc {S T : Set P} (hSE : S ⊆ D.E)
    (hc : D.c₂ Θ ∈ relCocycles k (Subtype.val ⁻¹' T : Set D.E) m) {A' : Set G}
    (hB : Set.MapsTo D.B (Subtype.val ⁻¹' S : Set D.E) A') {z : Chain k P N}
    (hz : z ∈ small3 k S (D.e ⁻¹' W₀) T N)
    (hb : bdryFrom k P N z ∈ chainsIn k (D.e ⁻¹' W₀) (N - 1)) :
    D.op h1 h2 Υ Θ z ∈ cyc k A' q := by
  have := dcap_cyc h1 h2 hSE (D.c₁_mem hΥ) hc hz hb
  refine ⟨push_mem_chainsIn hB this.1, ?_⟩
  change bdryFrom k G q (push k D.B q _) = 0
  have h0 : bdryFrom k D.E q (dcap D.E h1 h2 (D.c₁ Υ) (D.c₂ Θ) z) = 0 := this.2
  rw [bdryFrom_push, h0, map_zero]

end Datum

/-! ### Products -/

section Product

variable (cp : CrossProduct k) {R Y : Type} [TopologicalSpace R] [TopologicalSpace Y]
  {V₀ W₀ : Set M'}

theorem cross_mem {p q n : ℕ} (h : p + q = n) {A : Set R} {B : Set Y} {x : Chain k R p}
    {y : Chain k Y q} (hx : x ∈ chainsIn k A p) (hy : y ∈ chainsIn k B q) :
    cp.cross h x y ∈ chainsIn k (A ×ˢ B) n := by
  rw [← push_rho hx, ← push_rho hy, ← cp.natural]
  exact push_mem_chainsIn (A := Set.univ) (fun z _ ↦ Set.mk_mem_prod z.1.2 z.2.2) (by simp)

theorem cross_small_left {p q n : ℕ} (h : p + q = n) {S W T : Set R} {x : Chain k R p}
    (y : Chain k Y q) (hx : x ∈ small3 k S W T p) :
    cp.cross h x y ∈ small3 k (S ×ˢ (Set.univ : Set Y)) (W ×ˢ Set.univ) (T ×ˢ Set.univ) n := by
  obtain ⟨s, hs, w, hw, t, ht, rfl⟩ := mem_small3.1 hx
  have hy : y ∈ chainsIn k Set.univ q := by simp
  exact mem_small3.2 ⟨_, cross_mem cp h hs hy, _, cross_mem cp h hw hy, _, cross_mem cp h ht hy,
    by simp⟩

theorem cross_small_right {p q n : ℕ} (h : q + p = n) {S W T : Set R} {x : Chain k R p}
    (y : Chain k Y q) (hx : x ∈ small3 k S W T p) :
    cp.cross h y x ∈ small3 k ((Set.univ : Set Y) ×ˢ S) (Set.univ ×ˢ W) (Set.univ ×ˢ T) n := by
  obtain ⟨s, hs, w, hw, t, ht, rfl⟩ := mem_small3.1 hx
  have hy : y ∈ chainsIn k Set.univ q := by simp
  exact mem_small3.2 ⟨_, cross_mem cp h hy hs, _, cross_mem cp h hy hw, _, cross_mem cp h hy ht,
    by simp⟩

theorem boundariesMod_empty {X : Type} [TopologicalSpace X] {A : Set X} (hA : A = ∅) {q : ℕ}
    {z : Chain k X q} (hz : z ∈ boundariesMod (chainsIn k A) (chainsIn k Set.univ) q) :
    z ∈ bds k Set.univ q := by
  subst hA
  obtain ⟨s, hs, w, hw, rfl⟩ := mem_boundariesMod.1 hz
  rw [chainsIn_empty] at hs
  obtain rfl : s = 0 := hs
  rw [zero_add]
  exact ⟨w, hw, rfl⟩

theorem cap_rel_bds {X : Type} [TopologicalSpace X] {T : Set X} {m q n : ℕ} (h : m + q = n)
    {c : Cochain k X m} (hc : c ∈ relCocycles k T m) {z : Chain k X n}
    (hz : z ∈ boundariesMod (chainsIn k T) (chainsIn k Set.univ) n) :
    cap h c z ∈ bds k Set.univ q := by
  obtain ⟨s, hs, w, hw, rfl⟩ := mem_boundariesMod.1 hz
  rw [map_add, cap_eq_zero h hc.1 hs, zero_add]
  exact cap_bds h c hc.2 ⟨w, hw, rfl⟩

/-- The part of a small chain in `S`, as a chain of the space `S`. Its boundary lies in the two
other sets. -/
theorem small_part {S W T : Set R} {N : ℕ} {z : Chain k R N} (hz : z ∈ small3 k S W T N)
    (hb : bdryFrom k R N z ∈ chainsIn k W (N - 1)) :
    ∃ (x : Chain k S N) (w : Chain k R N) (t : Chain k R N), w ∈ chainsIn k W N ∧
      t ∈ chainsIn k T N ∧ push k (inc S) N x + w + t = z ∧
      bdryFrom k S N x ∈ chainsIn k (Subtype.val ⁻¹' W : Set S) (N - 1) ⊔
        chainsIn k (Subtype.val ⁻¹' T : Set S) (N - 1) := by
  obtain ⟨s, hs, w, hw, t, ht, rfl⟩ := mem_small3.1 hz
  refine ⟨rho S N s, w, t, hw, ht, by rw [push_rho hs], ?_⟩
  have hin : ∀ {A : Set R} {v : Chain k R N}, v ∈ chainsIn k A N →
      bdryFrom k R N v ∈ chainsIn k A (N - 1) := by
    intro A v hv
    cases N with
    | zero => exact zero_mem _
    | succ N => exact bdry_mem_chainsIn hv
  have e1 : bdryFrom k S N (rho S N s) = rho S (N - 1) (bdryFrom k R N s) := by
    conv_rhs => rw [← push_rho hs, bdryFrom_push, rho_push]
  have e2 : bdryFrom k R N s = (bdryFrom k R N (s + w + t) - bdryFrom k R N w) -
      bdryFrom k R N t := by
    simp only [map_add]; abel
  rw [e1, e2, map_sub]
  exact sub_mem (Submodule.mem_sup_left (rho_mem (sub_mem hb (hin hw))))
    (Submodule.mem_sup_right (rho_mem (hin ht)))

variable {n m N r q j N' r' q' : ℕ} (h1 : n + r = N) (h2 : m + q = r) {Υ : Cochain k M' n}
  {Θ : Cochain k G m} (hΥ : Υ ∈ relCocycles k W₀ n)

section Left

variable (hj : N + j = N') (h1' : n + r' = N') (h2' : m + q' = r') (hq : q + j = q')
  (e : C(R, M')) (D : Datum V₀ G (R × Y)) (he : ∀ x, D.e x = e x.1) {S T : Set R}
  (hS : S ⊆ e ⁻¹' V₀)

/-- The inclusion of `S × Y` in the domain of the cut. -/
def jL : C(S × Y, D.E) :=
  ⟨fun x ↦ ⟨(x.1.1, x.2), by change D.e _ ∈ V₀; rw [he]; exact hS x.1.2⟩, by fun_prop⟩

include hΥ in
/-- The value of a cut on a product, for data `e` on the first factor. -/
theorem op_cross_left
    (hc : D.c₂ Θ ∈ relCocycles k (Subtype.val ⁻¹' (T ×ˢ (Set.univ : Set Y)) : Set D.E) m)
    {x : Chain k S N} {w t : Chain k R N} (hw : w ∈ chainsIn k (e ⁻¹' W₀) N)
    (ht : t ∈ chainsIn k T N) (y : Chain k Y j) :
    D.op h1' h2' Υ Θ (cp.cross hj (push k (inc S) N x + w + t) y) =
      push k (D.B.comp (jL e D he hS)) q'
        (cap h2' (pullCochain k (D.A.comp (jL e D he hS)) m Θ)
          (cap h1' (pullCochain k (ContinuousMap.fst : C(S × Y, S)) n
            (pullCochain k (e.comp (inc S)) n Υ)) (cp.cross hj x y))) := by
  have hy : y ∈ chainsIn k Set.univ j := by simp
  have k1 : dcap D.E h1' h2' (D.c₁ Υ) (D.c₂ Θ) (cp.cross hj w y) = 0 :=
    dcap_kill₁ h1' h2' (D.c₁_mem hΥ).1 (chainsIn_mono (fun x hx ↦ by
      change D.e x ∈ W₀; rw [he]; exact hx.1) _ (cross_mem cp hj hw hy))
  have k2 : dcap D.E h1' h2' (D.c₁ Υ) (D.c₂ Θ) (cp.cross hj t y) = 0 :=
    dcap_kill₂ h1' h2' hc.1 (cross_mem cp hj ht hy)
  have e0 : cp.cross hj (push k (inc S) N x) y =
      push k (inc D.E) N' (push k (jL e D he hS) N' (cp.cross hj x y)) := by
    conv_lhs => rw [← push_id j y, ← cp.natural]
    rw [push_push]
    rfl
  rw [Datum.op_apply]
  simp only [map_add, LinearMap.add_apply, k1, k2, add_zero]
  rw [e0, dcap_apply, rho_push, ← push_cap, ← push_cap, push_push]
  have e1 : pullCochain k (jL e D he hS) n (D.c₁ Υ) =
      pullCochain k (ContinuousMap.fst : C(S × Y, S)) n (pullCochain k (e.comp (inc S)) n Υ) := by
    funext σ
    change Υ _ = Υ _
    congr 1
    ext t
    exact he _
  rw [e1]
  rfl

include hΥ in
theorem cap_fst_cross {x : Chain k S N}
    (hx : bdryFrom k S N x ∈ chainsIn k (Subtype.val ⁻¹' (e ⁻¹' W₀) : Set S) (N - 1) ⊔
      chainsIn k (Subtype.val ⁻¹' T : Set S) (N - 1)) {y : Chain k Y j} (hy : bdryFrom k Y j y = 0)
    (hrj : r + j = r') :
    cap h1' (pullCochain k (ContinuousMap.fst : C(S × Y, S)) n (pullCochain k (e.comp (inc S)) n Υ))
        (cp.cross hj x y) -
      cp.cross hrj (cap h1 (pullCochain k (e.comp (inc S)) n Υ) x) y ∈
      boundariesMod (chainsIn k ((Subtype.val ⁻¹' T : Set S) ×ˢ (Set.univ : Set Y)))
        (chainsIn k Set.univ) r' :=
  cp.cap_left h1 hj hrj h1' _ (pull_rel (e.comp (inc S))
    (B := Subtype.val ⁻¹' (e ⁻¹' W₀)) (fun _ hx ↦ hx) hΥ) x hx y hy

include hΥ in
theorem bdry_cap_part {x : Chain k S N}
    (hx : bdryFrom k S N x ∈ chainsIn k (Subtype.val ⁻¹' (e ⁻¹' W₀) : Set S) (N - 1) ⊔
      chainsIn k (Subtype.val ⁻¹' T : Set S) (N - 1)) :
    bdryFrom k S r (cap h1 (pullCochain k (e.comp (inc S)) n Υ) x) ∈
      chainsIn k (Subtype.val ⁻¹' T : Set S) (r - 1) := by
  have hc : pullCochain k (e.comp (inc S)) n Υ ∈
      relCocycles k (Subtype.val ⁻¹' (e ⁻¹' W₀) : Set S) n :=
    pull_rel (e.comp (inc S)) (B := Subtype.val ⁻¹' (e ⁻¹' W₀)) (fun _ hx ↦ hx) hΥ
  cases r with
  | zero => exact zero_mem _
  | succ r =>
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨n + r, by omega⟩
    change bdry k S r _ ∈ _
    rw [bdry_cap_of_cocycle (by omega) _ hc.2]
    refine Submodule.smul_mem _ _ (cap_mem_of_mem_sup _ hc.1 ?_)
    rw [sup_comm]
    exact hx

include hΥ in
/-- **A side of the square on which the second factor is a spectator**: the cut is the product of
the cut of the first factor with the second. -/
theorem face_left (D₁ : Datum V₀ G R) (he : ∀ x, D.e x = D₁.e x.1)
    (hA : ∀ x (h : x.1.1 ∈ D₁.E), D.A x = D₁.A ⟨x.1.1, h⟩) (μ : C(G × G, G)) (g : C(Y, G))
    (hB : ∀ x (h : x.1.1 ∈ D₁.E), D.B x = μ (D₁.B ⟨x.1.1, h⟩, g x.1.2)) {ℓ : G → ℝ} {t : ℝ}
    (hΘ : Θ ∈ relCocycles k (lev ℓ t) m) {A' : Set G}
    (hA' : ∀ x ∈ (Subtype.val ⁻¹' D₁.S ℓ t : Set D₁.E), ∀ y, μ (D₁.B x, g y) ∈ A')
    {z : Chain k R N} (hz : z ∈ small3 k (D₁.S ℓ t) (D₁.e ⁻¹' W₀) (D₁.T ℓ t) N)
    (hb : bdryFrom k R N z ∈ chainsIn k (D₁.e ⁻¹' W₀) (N - 1)) {y : Chain k Y j}
    (hy : bdryFrom k Y j y = 0) :
    D.op h1' h2' Υ Θ (cp.cross hj z y) -
      push k μ q' (cp.cross hq (D₁.op h1 h2 Υ Θ z) (push k g j y)) ∈ bds k A' q' := by
  obtain ⟨x, w, t', hw, ht, rfl, hx⟩ := small_part hz hb
  have hSE := D₁.S_sub (ℓ := ℓ) (t := t)
  have hTE := D₁.T_sub (ℓ := ℓ) (t := t)
  have hc : D.c₂ Θ ∈ relCocycles k (Subtype.val ⁻¹' (D₁.T ℓ t ×ˢ (Set.univ : Set Y)) : Set D.E) m := by
    refine pull_rel D.A (fun x hx ↦ ?_) hΘ
    obtain ⟨⟨u, hu, e⟩, -⟩ := hx
    have hxE : x.1.1 ∈ D₁.E := e ▸ u.2
    change ℓ (D.A x) < t
    rw [hA x hxE, show (⟨x.1.1, hxE⟩ : D₁.E) = u from Subtype.ext e.symm]
    exact hu
  rw [op_cross_left cp hΥ hj h1' h2' D₁.e D he hSE hc hw ht y]
  set j' := jL D₁.e D he hSE with hj'
  let i : C(D₁.S ℓ t, D₁.E) := ⟨fun x ↦ ⟨x.1, hSE x.2⟩, by fun_prop⟩
  set γ₁ := pullCochain k (D₁.e.comp (inc (D₁.S ℓ t))) n Υ with hγ₁
  set γ₂ := pullCochain k (D₁.A.comp i) m Θ with hγ₂
  have e2 : pullCochain k (D.A.comp j') m Θ =
      pullCochain k (ContinuousMap.fst : C(D₁.S ℓ t × Y, D₁.S ℓ t)) m γ₂ := by
    funext σ
    change Θ _ = Θ _
    congr 1
    ext s
    exact hA _ (hSE (σ s).1.2)
  -- the cut of the first factor
  have e3 : D₁.op h1 h2 Υ Θ (push k (inc (D₁.S ℓ t)) N x + w + t') =
      push k (D₁.B.comp i) q (cap h2 γ₂ (cap h1 γ₁ x)) := by
    rw [Datum.op_apply]
    simp only [map_add, dcap_kill₁ h1 h2 (D₁.c₁_mem hΥ).1 hw,
      dcap_kill₂ h1 h2 (D₁.c₂_mem hΘ).1 ht, add_zero]
    rw [dcap_apply,
      show push k (inc (D₁.S ℓ t)) N x = push k (inc D₁.E) N (push k i N x) from
        (push_push i (inc D₁.E) N x).symm, rho_push, ← push_cap, ← push_cap, push_push]
    rfl
  have e4 : push k μ q' (cp.cross hq (push k (D₁.B.comp i) q (cap h2 γ₂ (cap h1 γ₁ x)))
      (push k g j y)) = push k (D.B.comp j') q' (cp.cross hq (cap h2 γ₂ (cap h1 γ₁ x)) y) := by
    rw [← cp.natural, push_push]
    congr 2
    ext s
    exact (hB (j' s) (hSE s.1.2)).symm
  rw [e3, e4, ← map_sub, e2]
  refine push_mem_bds (A := Set.univ) (fun s _ ↦ ?_) ?_
  · have := hA' (i s.1) s.1.2 s.2
    rwa [show D.B.comp j' s = μ (D₁.B (i s.1), g s.2) from hB (j' s) (hSE s.1.2)]
  -- two applications of the product rule
  have hγ₂' : γ₂ ∈ relCocycles k (Subtype.val ⁻¹' (D₁.T ℓ t) : Set (D₁.S ℓ t)) m := by
    refine pull_rel (D₁.A.comp i) (fun x hx ↦ ?_) hΘ
    obtain ⟨u, hu, e⟩ := hx
    change ℓ (D₁.A (i x)) < t
    rw [show i x = u from Subtype.ext e.symm]
    exact hu
  have hrj : r + j = r' := by omega
  have p1 := cap_fst_cross cp h1 hΥ hj h1' D₁.e hx hy hrj
  have p2 := cap_rel_bds h2' (pull_rel (ContinuousMap.fst : C(D₁.S ℓ t × Y, D₁.S ℓ t))
    (B := (Subtype.val ⁻¹' (D₁.T ℓ t) : Set (D₁.S ℓ t)) ×ˢ (Set.univ : Set Y))
    (fun _ hx ↦ hx.1) hγ₂') p1
  have p3 := boundariesMod_empty (by simp) (cp.cap_left (T := ∅) h2 hrj hq h2' γ₂ hγ₂'
    (cap h1 γ₁ x) (Submodule.mem_sup_left (bdry_cap_part h1 hΥ D₁.e hx)) y hy)
  have := add_mem p2 p3
  rwa [map_sub, sub_add_sub_cancel] at this

include hΥ he hS h1 in
/-- **A side of the square on which the retained loop forgets the second factor**: the cut
vanishes, because the degree of the second factor is larger than that of the tested cocycle. -/
theorem vanish_left (hmj : m < j) (B₁ : C((e ⁻¹' V₀ : Set R), G))
    (hB : ∀ x (h : x.1.1 ∈ e ⁻¹' V₀), D.B x = B₁ ⟨x.1.1, h⟩)
    (hc : D.c₂ Θ ∈ relCocycles k (Subtype.val ⁻¹' (T ×ˢ (Set.univ : Set Y)) : Set D.E) m)
    {A' : Set G} (hA' : ∀ x, x.1 ∈ S → B₁ x ∈ A')
    {z : Chain k R N} (hz : z ∈ small3 k S (e ⁻¹' W₀) T N)
    (hb : bdryFrom k R N z ∈ chainsIn k (e ⁻¹' W₀) (N - 1)) {y : Chain k Y j}
    (hy : bdryFrom k Y j y = 0) :
    D.op h1' h2' Υ Θ (cp.cross hj z y) ∈ bds k A' q' := by
  obtain ⟨x, w, t', hw, ht, rfl, hx⟩ := small_part hz hb
  rw [op_cross_left cp hΥ hj h1' h2' e D he hS hc hw ht y]
  let i : C(S, (e ⁻¹' V₀ : Set R)) := ⟨fun x ↦ ⟨x.1, hS x.2⟩, by fun_prop⟩
  have e1 : D.B.comp (jL e D he hS) = (B₁.comp i).comp ContinuousMap.fst := by
    ext s
    exact hB (jL e D he hS s) (hS s.1.2)
  rw [e1, ← push_push]
  refine push_mem_bds (A := Set.univ) (fun s _ ↦ hA' (i s) s.2) ?_
  have hα : pullCochain k (D.A.comp (jL e D he hS)) m Θ ∈
      relCocycles k ((Subtype.val ⁻¹' T : Set S) ×ˢ (Set.univ : Set Y)) m :=
    pull_rel (jL e D he hS) (B := (Subtype.val ⁻¹' T : Set S) ×ˢ (Set.univ : Set Y))
      (fun x hx ↦ Set.mk_mem_prod hx.1 (Set.mem_univ _)) hc
  have hrj : r + j = r' := by omega
  have p1 := cap_rel_bds h2' hα (cap_fst_cross cp h1 hΥ hj h1' e hx hy hrj)
  have p2 := push_mem_bds (f := (ContinuousMap.fst : C(S × Y, S))) (A' := Set.univ)
    (fun _ _ ↦ trivial) p1
  have p3 := cp.slant_left hrj h2' hmj _ hα _ (bdry_cap_part h1 hΥ e hx) y hy
  have := add_mem p2 p3
  rwa [map_sub, map_sub, sub_add_cancel] at this

end Left

end Product

end RecipLen.Cuts
