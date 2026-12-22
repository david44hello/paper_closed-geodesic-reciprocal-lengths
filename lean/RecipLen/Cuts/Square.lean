-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Cuts.Relative

/-!
The cut square in the proof of Lemma 4.1, for loops with an abstract calculus of
cutting: from the geometric data of the two cuts to the property used in the final step.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace RecipLen.Cuts

variable {k : Type} [Field k]

/-- The geometric data of the two cuts for a space `G` of loops at `o` in `M`, with length `ℓ`:
evaluation, concatenation `μ`, and over the set `V₀` of pairs of close points the loops
`A = γ|[0,s] # [γ(s), η(h)] # η|[h,1]` and `B = η|[0,h] # [η(h), γ(s)] # γ|[s,1]`, as functions of
`((η, h), (γ, s))`. On the four sides of the square they are given by the data `R` of the right cut,
the data `L` of the left cut, and by loops which forget one of the two factors. -/
structure CutGeometry (M G : Type) [TopologicalSpace M] [TopologicalSpace G] (ℓ : G → ℝ) (o : M)
    (V₀ : Set (M × M)) (δ : ℝ) where
  ev : C(G × Iv, M)
  ev_zero : ∀ g, ev (g, 0) = o
  ev_one : ∀ g, ev (g, 1) = o
  μ : C(G × G, G)
  len_μ : ∀ p, ℓ (μ p) = ℓ p.1 + ℓ p.2
  D : Datum V₀ G ((G × Iv) × (G × Iv))
  D_e : ∀ x, D.e x = (ev x.2, ev x.1)
  len : ∀ x, ℓ (D.A x) + ℓ (D.B x) ≤ ℓ x.1.1.1 + ℓ x.1.2.1 + 2 * δ
  R : Datum V₀ G (G × Iv)
  R_e : ∀ x, R.e x = (o, ev x)
  L : Datum V₀ G (G × Iv)
  L_e : ∀ x, L.e x = (ev x, o)
  A_s0 : ∀ r g (h : (r, (g, 0)) ∈ D.E) (h' : r ∈ R.E), D.A ⟨(r, (g, 0)), h⟩ = R.A ⟨r, h'⟩
  B_s0 : ∀ r g (h : (r, (g, 0)) ∈ D.E) (h' : r ∈ R.E), D.B ⟨(r, (g, 0)), h⟩ = μ (R.B ⟨r, h'⟩, g)
  A_h1 : ∀ g s (h : ((g, 1), s) ∈ D.E) (h' : s ∈ L.E), D.A ⟨((g, 1), s), h⟩ = L.A ⟨s, h'⟩
  B_h1 : ∀ g s (h : ((g, 1), s) ∈ D.E) (h' : s ∈ L.E), D.B ⟨((g, 1), s), h⟩ = μ (g, L.B ⟨s, h'⟩)
  B₁ : C(R.E, G)
  B_s1 : ∀ r g (h : (r, (g, 1)) ∈ D.E) (h' : r ∈ R.E), D.B ⟨(r, (g, 1)), h⟩ = B₁ ⟨r, h'⟩
  B₀ : C(L.E, G)
  B_h0 : ∀ g s (h : ((g, 0), s) ∈ D.E) (h' : s ∈ L.E), D.B ⟨((g, 0), s), h⟩ = B₀ ⟨s, h'⟩

/-- The product of chains given by a map `μ : G × G → G`. -/
def prodChain {G : Type} [TopologicalSpace G] (cp : CrossProduct k) (μ : C(G × G, G)) {p q n : ℕ}
    (h : p + q = n) : Chain k G p →ₗ[k] Chain k G q →ₗ[k] Chain k G n :=
  (cp.cross h).compr₂ (push k μ n)

namespace CutGeometry

variable {M G : Type} [TopologicalSpace M] [TopologicalSpace G] {ℓ : G → ℝ} {o : M}
  {V₀ W₀ : Set (M × M)} {δ : ℝ} (C : CutGeometry M G ℓ o V₀ δ)

include C in
theorem len_R (x : C.R.E) : ℓ (C.R.A x) + ℓ (C.R.B x) ≤ ℓ x.1.1 + 2 * δ := by
  have hx : (o, C.ev x.1) ∈ V₀ := by have := x.2; rwa [Set.mem_preimage, C.R_e] at this
  have h : (x.1, (x.1.1, (0 : Iv))) ∈ C.D.E := by
    change C.D.e _ ∈ V₀; rw [C.D_e]; change (C.ev (x.1.1, 0), C.ev x.1) ∈ V₀; rwa [C.ev_zero]
  have h1 := C.len ⟨_, h⟩
  rw [C.A_s0 x.1 _ h x.2, C.B_s0 x.1 _ h x.2, C.len_μ] at h1
  have e : ℓ (C.R.A ⟨x.1, x.2⟩) + (ℓ (C.R.B ⟨x.1, x.2⟩) + ℓ x.1.1) ≤
    ℓ x.1.1 + ℓ x.1.1 + 2 * δ := h1
  have e' : (⟨x.1, x.2⟩ : C.R.E) = x := rfl
  rw [e'] at e
  linarith

include C in
theorem len_L (x : C.L.E) : ℓ (C.L.A x) + ℓ (C.L.B x) ≤ ℓ x.1.1 + 2 * δ := by
  have hx : (C.ev x.1, o) ∈ V₀ := by have := x.2; rwa [Set.mem_preimage, C.L_e] at this
  have h : ((x.1.1, (1 : Iv)), x.1) ∈ C.D.E := by
    change C.D.e _ ∈ V₀; rw [C.D_e]; change (C.ev x.1, C.ev (x.1.1, 1)) ∈ V₀; rwa [C.ev_one]
  have h1 := C.len ⟨_, h⟩
  rw [C.A_h1 _ x.1 h x.2, C.B_h1 _ x.1 h x.2, C.len_μ] at h1
  have e : ℓ (C.L.A ⟨x.1, x.2⟩) + (ℓ x.1.1 + ℓ (C.L.B ⟨x.1, x.2⟩)) ≤
    ℓ x.1.1 + ℓ x.1.1 + 2 * δ := h1
  have e' : (⟨x.1, x.2⟩ : C.L.E) = x := rfl
  rw [e'] at e
  linarith

/-- The loops below a level times the interval, inside all loops times the interval. -/
def lift (A : Set G) : C(A × Iv, G × Iv) := (inc A).prodMap (ContinuousMap.id Iv)

variable (cp : CrossProduct k)

/-- The product of chains of loops: cross product followed by concatenation. -/
abbrev mulC {p q n : ℕ} (h : p + q = n) : Chain k G p →ₗ[k] Chain k G q →ₗ[k] Chain k G n :=
  prodChain cp C.μ h

theorem mulC_apply {p q n : ℕ} (h : p + q = n) (x : Chain k G p) (y : Chain k G q) :
    C.mulC cp h x y = push k C.μ n (cp.cross h x y) := rfl

variable {cp} (hsm : SmallSimplices k) (hV : IsOpen V₀) (hW : IsOpen W₀)
  (hVW : V₀ ∪ W₀ = Set.univ) (hoo : (o, o) ∈ W₀) (hℓ : Continuous ℓ) {t : ℝ}
  {n m l : ℕ} {Υ : Cochain k (M × M) n} {Θ : Cochain k G m}
  (hΥ : Υ ∈ relCocycles k W₀ n) (hΘ : Θ ∈ relCocycles k (lev ℓ t) m) (hnm : n + m = l + 1)

include hoo in
theorem ends_R (A : Set G) {p : ℕ} {x : Chain k A p} (hx : bdryFrom k A p x = 0) :
    bdry k (A × Iv) p (cp.cross rfl x (iota k)) ∈
      chainsIn k ((C.R.comp (lift A)).e ⁻¹' W₀) p := by
  refine bdry_cross_iota_mem cp hx (fun z ↦ ?_) (fun z ↦ ?_)
  · change C.R.e (z.1, 0) ∈ W₀; rw [C.R_e, C.ev_zero]; exact hoo
  · change C.R.e (z.1, 1) ∈ W₀; rw [C.R_e, C.ev_one]; exact hoo

include hoo in
theorem ends_L (A : Set G) {p : ℕ} {x : Chain k A p} (hx : bdryFrom k A p x = 0) :
    bdry k (A × Iv) p (cp.cross rfl x (iota k)) ∈
      chainsIn k ((C.L.comp (lift A)).e ⁻¹' W₀) p := by
  refine bdry_cross_iota_mem cp hx (fun z ↦ ?_) (fun z ↦ ?_)
  · change C.L.e (z.1, 0) ∈ W₀; rw [C.L_e, C.ev_zero]; exact hoo
  · change C.L.e (z.1, 1) ∈ W₀; rw [C.L_e, C.ev_one]; exact hoo

/-- `Y × X` as a subset of pairs of loops with parameters. -/
def liftD (A A' : Set G) : C((A × Iv) × (A' × Iv), (G × Iv) × (G × Iv)) :=
  (lift A).prodMap (lift A')

include hsm hV hW hVW hoo hℓ hΥ hΘ in
/-- **The cut square** [CDZ, Lemma 6.1]: for cycles `Y` below `b` and `X` below `a` with small
representatives `z₁`, `z₂` of `Y × I` and `X × I`, the product `(C_R Y) X` is homologous to a
nonzero multiple of `Y (C_L X)` below `a + b - t + 2 δ + 1`. -/
theorem square {a b : ℝ} {i j : ℕ} (hlij : l + i = j) (hml : m < l) (hmj : m < j)
    {Y : Chain k (lev ℓ b) l} (hY : bdryFrom k _ l Y = 0)
    {X : Chain k (lev ℓ a) j} (hX : bdryFrom k _ j X = 0)
    {z₁ : Chain k (lev ℓ b × Iv) (l + 1)} {z₂ : Chain k (lev ℓ a × Iv) (j + 1)}
    (hz₁ : z₁ ∈ small3 k ((C.R.comp (lift (lev ℓ b))).S ℓ t)
      ((C.R.comp (lift (lev ℓ b))).e ⁻¹' W₀) ((C.R.comp (lift (lev ℓ b))).T ℓ t) (l + 1))
    (hz₂ : z₂ ∈ small3 k ((C.L.comp (lift (lev ℓ a))).S ℓ t)
      ((C.L.comp (lift (lev ℓ a))).e ⁻¹' W₀) ((C.L.comp (lift (lev ℓ a))).T ℓ t) (j + 1))
    (e₁ : ∃ w, cp.cross rfl Y (iota k) - z₁ = bdry k _ _ w)
    (e₂ : ∃ w, cp.cross rfl X (iota k) - z₂ = bdry k _ _ w) :
    ∃ s : k, s ≠ 0 ∧ C.mulC cp (Nat.zero_add j)
        ((C.R.comp (lift (lev ℓ b))).op hnm (Nat.add_zero m) Υ Θ z₁) (push k (inc _) j X) -
      s • C.mulC cp hlij (push k (inc _) l Y)
        ((C.L.comp (lift (lev ℓ a))).op (show n + (m + i) = j + 1 by omega) rfl Υ Θ z₂) ∈
      bds k (lev ℓ (a + b - t + (2 * δ + 1))) j := by
  set Rb := C.R.comp (lift (lev ℓ b)) with hRb
  set La := C.L.comp (lift (lev ℓ a)) with hLa
  set D := C.D.comp (liftD (lev ℓ b) (lev ℓ a)) with hD
  set K := a + b + 2 * δ with hK
  have hKlev : lev ℓ (K - t + 1) = lev ℓ (a + b - t + (2 * δ + 1)) := by
    congr 1; rw [hK]; ring
  have hlen : ∀ x, ℓ (D.A x) + ℓ (D.B x) < K := fun x ↦ by
    have h := C.len ⟨liftD (lev ℓ b) (lev ℓ a) x.1, x.2⟩
    have hb : ℓ (x.1.1.1 : G) < b := x.1.1.1.2
    have ha : ℓ (x.1.2.1 : G) < a := x.1.2.1.2
    have h' : ℓ (D.A x) + ℓ (D.B x) ≤ ℓ (x.1.1.1 : G) + ℓ (x.1.2.1 : G) + 2 * δ := h
    linarith
  have hb₁ := C.ends_R (cp := cp) hoo (lev ℓ b) hY
  have hb₂ := C.ends_L (cp := cp) hoo (lev ℓ a) hX
  obtain ⟨w₁, hw₁⟩ := e₁
  obtain ⟨w₂, hw₂⟩ := e₂
  have hb₁' : bdryFrom k _ (l + 1) z₁ ∈ chainsIn k (Rb.e ⁻¹' W₀) (l + 1 - 1) := by
    change bdry k _ l z₁ ∈ chainsIn k _ l
    have : bdry k _ l z₁ = bdry k _ l (cp.cross rfl Y (iota k)) := by
      rw [← sub_eq_zero, ← map_sub, ← neg_sub, hw₁, map_neg, bdry_bdry, neg_zero]
    rw [this]; exact hb₁
  have hb₂' : bdryFrom k _ (j + 1) z₂ ∈ chainsIn k (La.e ⁻¹' W₀) (j + 1 - 1) := by
    change bdry k _ j z₂ ∈ chainsIn k _ j
    have : bdry k _ j z₂ = bdry k _ j (cp.cross rfl X (iota k)) := by
      rw [← sub_eq_zero, ← map_sub, ← neg_sub, hw₂, map_neg, bdry_bdry, neg_zero]
    rw [this]; exact hb₂
  -- the four sides
  let fs : Iv → C((lev ℓ b × Iv) × lev ℓ a, (lev ℓ b × Iv) × (lev ℓ a × Iv)) := fun s ↦
    (ContinuousMap.id _).prodMap (endMap s)
  let fh : Iv → C(lev ℓ b × (lev ℓ a × Iv), (lev ℓ b × Iv) × (lev ℓ a × Iv)) := fun h ↦
    (endMap h).prodMap (ContinuousMap.id _)
  have hsE : ∀ s, (s = 0 ∨ s = 1) → ∀ x, (D.comp (fs s)).e x = Rb.e x.1 := by
    rintro s hs x
    change C.D.e _ = C.R.e _
    rw [C.D_e, C.R_e]
    refine Prod.ext ?_ rfl
    rcases hs with rfl | rfl
    · exact C.ev_zero _
    · exact C.ev_one _
  have hhE : ∀ s, (s = 0 ∨ s = 1) → ∀ x, (D.comp (fh s)).e x = La.e x.2 := by
    rintro s hs x
    change C.D.e _ = C.L.e _
    rw [C.D_e, C.L_e]
    refine Prod.ext rfl ?_
    rcases hs with rfl | rfl
    · exact C.ev_zero _
    · exact C.ev_one _
  have d1 : n + (m + j) = l + 1 + j := by omega
  have d2 : l + (j + 1) = l + 1 + j := by omega
  have hN : l + 1 + j = l + j + 1 := by omega
  -- the side `s = 1`
  obtain ⟨zs1, hzs1, rs1, os1⟩ := vanish_face_left cp hsm hV hW hVW hℓ hΥ hΘ (t := t) (K := K)
    (N := l) (N' := l + j) (q := j) hnm (show l + 1 + j = l + j + 1 by omega)
    (show n + (m + j) = l + j + 1 by omega) rfl hmj (D.comp (fs 1)) Rb.e (hsE 1 (.inr rfl))
    (C.B₁.comp ⟨fun x ↦ ⟨lift _ x.1, x.2⟩, by fun_prop⟩)
    (fun x h ↦ C.B_s1 (lift _ x.1.1) x.1.2 _ h) (fun x ↦ hlen _) hb₁ hX
  -- the side `h = 0`
  obtain ⟨zh0, hzh0, rh0, oh0⟩ := vanish_face_right cp hsm hV hW hVW hℓ hΥ hΘ (t := t) (K := K)
    (N := j) (N' := l + j) (r := m + i) (q := j) (by omega) (show l + (j + 1) = l + j + 1 by omega)
    (show n + (m + j) = l + j + 1 by omega) rfl hml (D.comp (fh 0)) La.e (hhE 0 (.inl rfl))
    (C.B₀.comp ⟨fun x ↦ ⟨lift _ x.1, x.2⟩, by fun_prop⟩)
    (fun x h ↦ C.B_h0 x.1.1 (lift _ x.1.2) _ h) (fun x ↦ hlen _) hb₂ hY
  -- the side `s = 0`
  have os0 := face_left cp hnm (Nat.add_zero m) hΥ (show l + 1 + j = l + j + 1 by omega)
    (show n + (m + j) = l + j + 1 by omega) rfl (Nat.zero_add j) (D.comp (fs 0)) Rb
    (hsE 0 (.inl rfl)) (fun x h ↦ C.A_s0 (lift _ x.1.1) x.1.2 _ h) C.μ (inc _)
    (fun x h ↦ C.B_s0 (lift _ x.1.1) x.1.2 _ h) hΘ (A' := lev ℓ (K - t + 1))
    (by
      intro x hx y
      have h1 := Rb.mapsTo_lev (ℓ := ℓ) (t := t) (K := b + 2 * δ) (fun x ↦ by
        have h2 := C.len_R ⟨lift _ x.1, x.2⟩
        have hb : ℓ (x.1.1 : G) < b := x.1.1.2
        have h2' : ℓ (Rb.A x) + ℓ (Rb.B x) ≤ ℓ (x.1.1 : G) + 2 * δ := h2
        linarith) hx
      have h3 : ℓ (Rb.B x) < b + 2 * δ - t + 1 := h1
      have h4 : ℓ (y : G) < a := y.2
      change ℓ (C.μ (Rb.B x, (y : G))) < K - t + 1
      rw [C.len_μ]
      change ℓ (Rb.B x) + ℓ (y : G) < _
      rw [hK]; linarith) hz₁ hb₁' hX
  -- the side `h = 1`
  have oh1 := face_right cp (show n + (m + i) = j + 1 by omega) (q := i) rfl hΥ
    (show l + (j + 1) = l + j + 1 by omega)
    (show n + (m + j) = l + j + 1 by omega) rfl hlij (D.comp (fh 1)) La
    (hhE 1 (.inr rfl)) (fun x h ↦ C.A_h1 x.1.1 (lift _ x.1.2) _ h) C.μ (inc _)
    (fun x h ↦ C.B_h1 x.1.1 (lift _ x.1.2) _ h) hΘ (A' := lev ℓ (K - t + 1))
    (by
      intro x hx y
      have h1 := La.mapsTo_lev (ℓ := ℓ) (t := t) (K := a + 2 * δ) (fun x ↦ by
        have h2 := C.len_L ⟨lift _ x.1, x.2⟩
        have hb : ℓ (x.1.1 : G) < a := x.1.1.2
        have h2' : ℓ (La.A x) + ℓ (La.B x) ≤ ℓ (x.1.1 : G) + 2 * δ := h2
        linarith) hx
      have h3 : ℓ (La.B x) < a + 2 * δ - t + 1 := h1
      have h4 : ℓ (y : G) < b := y.2
      change ℓ (C.μ ((y : G), La.B x)) < K - t + 1
      rw [C.len_μ]
      change ℓ (y : G) + ℓ (La.B x) < _
      rw [hK]; linarith) hz₂ hb₂' hY
  -- the two other small representatives
  set zs0 := cp.cross (show l + 1 + j = l + j + 1 by omega) z₁ X with hzs0
  set zh1 := cp.cross (show l + (j + 1) = l + j + 1 by omega) Y z₂ with hzh1
  have hzs0' : zs0 ∈ small3 k ((D.comp (fs 0)).S ℓ t) ((D.comp (fs 0)).e ⁻¹' W₀)
      ((D.comp (fs 0)).T ℓ t) (l + j + 1) := by
    obtain ⟨s, hs, w, hw, t', ht, e⟩ := mem_small3.1 (cross_small_left cp
      (show l + 1 + j = l + j + 1 by omega) X hz₁)
    refine mem_small3.2 ⟨s, chainsIn_mono ?_ _ hs, w, chainsIn_mono ?_ _ hw, t',
      chainsIn_mono ?_ _ ht, e⟩
    · rintro x ⟨⟨u, hu, eu⟩, -⟩
      have hxE : (D.comp (fs 0)).e x ∈ V₀ := by
        rw [hsE 0 (.inl rfl), ← eu]; exact u.2
      refine ⟨⟨x, hxE⟩, ?_, rfl⟩
      have hx1 : x.1 ∈ Rb.E := eu ▸ u.2
      have : (D.comp (fs 0)).A ⟨x, hxE⟩ = Rb.A u := by
        rw [show u = ⟨x.1, hx1⟩ from Subtype.ext eu]
        exact C.A_s0 (lift _ x.1) x.2 _ hx1
      change t - 1 < ℓ _
      rw [this]; exact hu
    · intro x hx
      change (D.comp (fs 0)).e x ∈ W₀
      rw [hsE 0 (.inl rfl)]; exact hx.1
    · rintro x ⟨⟨u, hu, eu⟩, -⟩
      have hxE : (D.comp (fs 0)).e x ∈ V₀ := by
        rw [hsE 0 (.inl rfl), ← eu]; exact u.2
      refine ⟨⟨x, hxE⟩, ?_, rfl⟩
      have hx1 : x.1 ∈ Rb.E := eu ▸ u.2
      have : (D.comp (fs 0)).A ⟨x, hxE⟩ = Rb.A u := by
        rw [show u = ⟨x.1, hx1⟩ from Subtype.ext eu]
        exact C.A_s0 (lift _ x.1) x.2 _ hx1
      change ℓ _ < t
      rw [this]; exact hu
  have hzh1' : zh1 ∈ small3 k ((D.comp (fh 1)).S ℓ t) ((D.comp (fh 1)).e ⁻¹' W₀)
      ((D.comp (fh 1)).T ℓ t) (l + j + 1) := by
    obtain ⟨s, hs, w, hw, t', ht, e⟩ := mem_small3.1 (cross_small_right cp
      (show l + (j + 1) = l + j + 1 by omega) Y hz₂)
    refine mem_small3.2 ⟨s, chainsIn_mono ?_ _ hs, w, chainsIn_mono ?_ _ hw, t',
      chainsIn_mono ?_ _ ht, e⟩
    · rintro x ⟨-, ⟨u, hu, eu⟩⟩
      have hxE : (D.comp (fh 1)).e x ∈ V₀ := by
        rw [hhE 1 (.inr rfl), ← eu]; exact u.2
      refine ⟨⟨x, hxE⟩, ?_, rfl⟩
      have hx1 : x.2 ∈ La.E := eu ▸ u.2
      have : (D.comp (fh 1)).A ⟨x, hxE⟩ = La.A u := by
        rw [show u = ⟨x.2, hx1⟩ from Subtype.ext eu]
        exact C.A_h1 x.1 (lift _ x.2) _ hx1
      change t - 1 < ℓ _
      rw [this]; exact hu
    · intro x hx
      change (D.comp (fh 1)).e x ∈ W₀
      rw [hhE 1 (.inr rfl)]; exact hx.2
    · rintro x ⟨-, ⟨u, hu, eu⟩⟩
      have hxE : (D.comp (fh 1)).e x ∈ V₀ := by
        rw [hhE 1 (.inr rfl), ← eu]; exact u.2
      refine ⟨⟨x, hxE⟩, ?_, rfl⟩
      have hx1 : x.2 ∈ La.E := eu ▸ u.2
      have : (D.comp (fh 1)).A ⟨x, hxE⟩ = La.A u := by
        rw [show u = ⟨x.2, hx1⟩ from Subtype.ext eu]
        exact C.A_h1 x.1 (lift _ x.2) _ hx1
      change ℓ _ < t
      rw [this]; exact hu
  have rs0 : cp.cross (show l + 1 + j = l + j + 1 by omega) (cp.cross rfl Y (iota k)) X - zs0 ∈
      nul k ((D.comp (fs 0)).e ⁻¹' W₀) (l + j + 1) := by
    have e : cp.cross (show l + 1 + j = l + j + 1 by omega) (cp.cross rfl Y (iota k)) X - zs0 =
        cp.cross (show l + 1 + j = l + j + 1 by omega) (cp.cross rfl Y (iota k) - z₁) X := by
      rw [hzs0, map_sub, LinearMap.sub_apply]
    rw [e, hw₁, ← bdry_cross_left cp (show l + 1 + j = l + j + 1 by omega) w₁ hX]
    exact bdry_mem_nul _
  have rh1 : cp.cross (show l + (j + 1) = l + j + 1 by omega) Y (cp.cross rfl X (iota k)) - zh1 ∈
      nul k ((D.comp (fh 1)).e ⁻¹' W₀) (l + j + 1) := by
    have e := bdry_cross_right cp (show l + (j + 1) = l + j + 1 by omega) w₂ hY
    rw [hzh1, ← map_sub, hw₂]
    have e' := congrArg (fun z ↦ (-1 : k) ^ l • z) e
    simp only [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul] at e'
    rw [← e', ← map_smul]
    exact bdry_mem_nul _
  -- the boundary of the square
  have hF : ∃ w : Chain k _ (l + j + 1 + 1), bdry k _ (l + j + 1) w =
      (-1 : k) ^ l • (push k (fh 1) _ (cp.cross (by omega) Y (cp.cross rfl X (iota k))) -
        push k (fh 0) _ (cp.cross (by omega) Y (cp.cross rfl X (iota k)))) +
      (-1 : k) ^ (l + 1) • (-1 : k) ^ j •
        (push k (fs 1) _ (cp.cross (by omega) (cp.cross rfl Y (iota k)) X) -
          push k (fs 0) _ (cp.cross (by omega) (cp.cross rfl Y (iota k)) X)) := by
    refine ⟨cp.cross (show l + 1 + (j + 1) = l + j + 1 + 1 by omega) (cp.cross rfl Y (iota k))
      (cp.cross rfl X (iota k)), ?_⟩
    rw [cp.bdry_succ (show l + (j + 1) = l + j + 1 by omega) (show (l + 1) + j = l + j + 1 by omega),
      bdry_cross_iota cp hY, bdry_cross_iota cp hX]
    have p1 : ∀ s, push k (fh s) _ (cp.cross (show l + (j + 1) = l + j + 1 by omega) Y
        (cp.cross rfl X (iota k))) = cp.cross (show l + (j + 1) = l + j + 1 by omega)
          (push k (endMap s) l Y) (cp.cross rfl X (iota k)) := fun s ↦ by
      rw [cp.natural, push_id]
    have p2 : ∀ s, push k (fs s) _ (cp.cross (show (l + 1) + j = l + j + 1 by omega)
        (cp.cross rfl Y (iota k)) X) = cp.cross (show (l + 1) + j = l + j + 1 by omega)
          (cp.cross rfl Y (iota k)) (push k (endMap s) j X) := fun s ↦ by
      rw [cp.natural, push_id]
    simp only [p1, p2, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
  obtain ⟨w, hw⟩ := hF
  -- the small representative of the boundary
  set F' := (-1 : k) ^ l • (push k (fh 1) _ zh1 - push k (fh 0) _ zh0) +
      (-1 : k) ^ (l + 1) • (-1 : k) ^ j • (push k (fs 1) _ zs1 - push k (fs 0) _ zs0) with hF'
  have hF's : F' ∈ small3 k (D.S ℓ t) (D.e ⁻¹' W₀) (D.T ℓ t) (l + j + 1) :=
    add_mem (Submodule.smul_mem _ _ (sub_mem (D.small_push _ hzh1') (D.small_push _ hzh0)))
      (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (sub_mem (D.small_push _ hzs1)
        (D.small_push _ hzs0'))))
  have hF'n : F' ∈ nul k (D.e ⁻¹' W₀) (l + j + 1) := by
    have q1 := push_nul (fh 1) (W' := D.e ⁻¹' W₀) (fun _ h ↦ h) rh1
    have q2 := push_nul (fh 0) (W' := D.e ⁻¹' W₀) (fun _ h ↦ h) rh0
    have q3 := push_nul (fs 1) (W' := D.e ⁻¹' W₀) (fun _ h ↦ h) rs1
    have q4 := push_nul (fs 0) (W' := D.e ⁻¹' W₀) (fun _ h ↦ h) rs0
    have q5 : bdry k _ (l + j + 1) w ∈ nul k (D.e ⁻¹' W₀) (l + j + 1) := bdry_mem_nul w
    rw [hw] at q5
    have := sub_mem q5 (add_mem (Submodule.smul_mem _ ((-1 : k) ^ l) (sub_mem q1 q2))
      (Submodule.smul_mem _ ((-1 : k) ^ (l + 1)) (Submodule.smul_mem _ ((-1 : k) ^ j)
        (sub_mem q3 q4))))
    convert this using 1
    simp only [hF', map_sub]
    module
  obtain ⟨s, hs, v, hv⟩ := mem_nul.1 hF'n
  have hfin := D.op_wd (show n + (m + j) = l + j + 1 by omega) (rfl : m + j = m + j) hℓ hV hW hVW
    hΥ hsm D.S_sub (D.isOpen_S hℓ hV) (D.isOpen_T hℓ hV) (D.cover hVW) (D.c₂_mem hΘ)
    (D.mapsTo_lev hlen) hF's hs hv
  rw [hF'] at hfin
  simp only [map_add, map_sub, map_smul, D.op_comp] at hfin
  -- put the four sides together
  rw [← hKlev]
  set P1 := C.mulC cp (Nat.zero_add j) (Rb.op hnm (Nat.add_zero m) Υ Θ z₁) (push k (inc _) j X)
  set P2 := C.mulC cp hlij (push k (inc _) l Y)
    (La.op (show n + (m + i) = j + 1 by omega) rfl Υ Θ z₂)
  have os0' : (D.comp (fs 0)).op (show n + (m + j) = l + j + 1 by omega) rfl Υ Θ zs0 - P1 ∈
      bds k (lev ℓ (K - t + 1)) j := os0
  set σ : k := (-1 : k) ^ (n * l) * (-1 : k) ^ (m * l) with hσ
  have oh1' : (D.comp (fh 1)).op (show n + (m + j) = l + j + 1 by omega) rfl Υ Θ zh1 - σ • P2 ∈
      bds k (lev ℓ (K - t + 1)) j := oh1
  have hσ0 : σ ≠ 0 := by rw [hσ]; exact mul_ne_zero (by simp) (by simp)
  have hε : ∀ c : ℕ, (-1 : k) ^ c * (-1 : k) ^ c = 1 := fun c ↦ by rw [← mul_pow]; simp
  refine ⟨-((-1 : k) ^ j * σ), neg_ne_zero.2 (mul_ne_zero (by simp) hσ0), ?_⟩
  have r1 := Submodule.smul_mem _ ((-1 : k) ^ l * (-1 : k) ^ j) hfin
  have r2 := Submodule.smul_mem _ ((-1 : k) ^ j) oh1'
  have r3 := Submodule.smul_mem _ ((-1 : k) ^ j) oh0
  have := sub_mem (add_mem (add_mem (sub_mem r1 r2) r3) os1) os0'
  convert this using 1
  have h1 : (-1 : k) ^ (l + 1) = -(-1 : k) ^ l := by rw [pow_succ]; ring
  rw [h1]
  simp only [smul_add, smul_sub, smul_smul]
  have k1 : (-1 : k) ^ l * (-1 : k) ^ j * (-1 : k) ^ l = (-1 : k) ^ j := by
    rw [mul_right_comm, hε, one_mul]
  have k2 : (-1 : k) ^ l * (-1 : k) ^ j * (-(-1 : k) ^ l * (-1 : k) ^ j) = -1 := by
    have := hε l; have := hε j
    calc _ = -(((-1 : k) ^ l * (-1 : k) ^ l) * ((-1 : k) ^ j * (-1 : k) ^ j)) := by ring
      _ = -1 := by rw [hε, hε, one_mul]
  rw [k1, k2]
  module

end CutGeometry

end RecipLen.Cuts
