-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Cuts.Square

/-!
From the geometric data to the product of loops, the cocycle which vanishes below a level,
and the cut property with the exception of the augmentation of the right cut.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace RecipLen.Cuts

variable {k : Type} [Field k] {G : Type} [TopologicalSpace G]

/-- If every cycle below `t` bounds, then a class which does not bound is detected by a
cocycle which vanishes on all simplices below `t`. -/
theorem exists_theta {A : Set G} {m : ℕ} {w : Chain k G m} (hw : w ∈ cyc k Set.univ m)
    (hw' : w ∉ bds k Set.univ m) (hdead : cyc k A m ≤ bds k Set.univ m) :
    ∃ Θ ∈ relCocycles k A m, evalCochain Θ w ≠ 0 := by
  have hmem : w ∉ bds k (Set.univ : Set G) m ⊔ chainsIn k A m := by
    intro h
    obtain ⟨v, hv, c, hc, e⟩ := Submodule.mem_sup.1 h
    have hv0 := (bds_le_cyc _ _ hv).2
    have hc0 : bdryFrom k G m c = 0 := by
      have h1 : bdryFrom k G m v = 0 := hv0
      have h2 : bdryFrom k G m w = 0 := hw.2
      rwa [← e, map_add, h1, zero_add] at h2
    exact hw' (e ▸ add_mem hv (hdead ⟨hc, hc0⟩))
  obtain ⟨f, hf, hf'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hmem inferInstance
  have hker : ∀ z ∈ bds k (Set.univ : Set G) m ⊔ chainsIn k A m, f z = 0 := fun z hz ↦ by
    have : f z ∈ (bds k (Set.univ : Set G) m ⊔ chainsIn k A m).map f := ⟨z, hz, rfl⟩
    rwa [hf', Submodule.mem_bot] at this
  let Θ : Cochain k G m := fun σ ↦ f (Finsupp.single σ 1)
  have hev : ∀ z, evalCochain Θ z = f z := fun z ↦ by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | single σ a =>
      rw [evalCochain_single]
      change f (Finsupp.single σ 1) * a = _
      rw [mul_comm, ← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  refine ⟨Θ, ⟨fun σ hσ ↦ hker _ (Submodule.mem_sup_right (single_mem_chainsIn hσ 1)), ?_⟩,
    by rw [hev]; exact hf⟩
  change coboundary Θ = 0
  funext σ
  have h1 := evalCochain_coboundary Θ (Finsupp.single σ (1 : k))
  rw [evalCochain_single, mul_one, hev, hker _ (Submodule.mem_sup_left ⟨_, by simp, rfl⟩)] at h1
  exact h1

/-- The product of chains of loops, with its unit up to homology. `Φ` is the homotopy which removes
the constant initial piece of `one # γ`. -/
def loopMul (cp : CrossProduct k) {ℓ : G → ℝ} (μ : C(G × G, G))
    (len_μ : ∀ p, ℓ (μ p) = ℓ p.1 + ℓ p.2) (one : G) (Φ : C(G × Iv, G)) (h0 : ∀ g, Φ (g, 0) = μ (one, g))
    (h1 : ∀ g, Φ (g, 1) = g) (hΦ : ∀ g s, ℓ (Φ (g, s)) ≤ ℓ g) : LoopMul k ℓ one where
  mul := prodChain cp μ
  mul_cyc := by
    intro p q n h a b x y hx hy
    refine ⟨push_mem_chainsIn (A := lev ℓ a ×ˢ lev ℓ b) (fun z hz ↦ ?_)
      (cross_mem cp h hx.1 hy.1), ?_⟩
    · have h1 : ℓ z.1 < a := hz.1
      have h2 : ℓ z.2 < b := hz.2
      change ℓ (μ z) < a + b
      rw [len_μ]; linarith
    · change bdryFrom k G n (push k μ n (cp.cross h x y)) = 0
      rw [bdryFrom_push, cross_cyc cp h hx.2 hy.2, map_zero]
  mul_bds_left := by
    intro p q n h a b x y hx hy
    obtain ⟨w, hw, rfl⟩ := hx
    refine ⟨push k μ (n + 1) (cp.cross (show (p + 1) + q = n + 1 by omega) w y),
      push_mem_chainsIn (A := lev ℓ a ×ˢ lev ℓ b) (fun z hz ↦ ?_) (cross_mem cp _ hw hy.1), ?_⟩
    · have h1 : ℓ z.1 < a := hz.1
      have h2 : ℓ z.2 < b := hz.2
      change ℓ (μ z) < a + b
      rw [len_μ]; linarith
    · rw [bdry_push, bdry_cross_left cp h w hy.2]; rfl
  mul_bds_right := by
    intro p q n h a b x y hx hy
    obtain ⟨w, hw, rfl⟩ := hy
    refine ⟨(-1 : k) ^ p • push k μ (n + 1) (cp.cross (show p + (q + 1) = n + 1 by omega) x w),
      Submodule.smul_mem _ _ (push_mem_chainsIn (A := lev ℓ a ×ˢ lev ℓ b) (fun z hz ↦ ?_)
        (cross_mem cp _ hx.1 hw)), ?_⟩
    · have h1 : ℓ z.1 < a := hz.1
      have h2 : ℓ z.2 < b := hz.2
      change ℓ (μ z) < a + b
      rw [len_μ]; linarith
    · rw [map_smul, bdry_push, bdry_cross_right cp h w hx.2, map_smul, smul_smul, ← mul_pow]
      simp [prodChain]
  one_mul := by
    intro q a y hy
    have h := homotopy_bds cp Φ (A := lev ℓ a) (A' := lev ℓ a)
      (fun z hz s ↦ lt_of_le_of_lt (hΦ z s) hz) hy
    have e1 : Φ.comp (endMap 1) = ContinuousMap.id G := by ext g; exact h1 g
    have e0 : Φ.comp (endMap 0) = μ.comp ((ContinuousMap.const G one).prodMk (.id G)) := by
      ext g; exact h0 g
    rw [e1, push_id, e0, ← push_push, ← cp.pt_left] at h
    have := Submodule.neg_mem _ h
    rwa [neg_sub] at this

namespace CutGeometry

variable {M : Type} [TopologicalSpace M] {ℓ : G → ℝ} {o : M}
  {V₀ W₀ : Set (M × M)} {δ : ℝ} (C : CutGeometry M G ℓ o V₀ δ) (cp : CrossProduct k)

variable {cp} {n : ℕ} {Υ : Cochain k (M × M) n}

variable (W₀ Υ) in
/-- Part 6: the augmentation of the right cut of a cycle representing `y^(q+1)` is not zero. -/
def AugNonzero {one : G} {m : LoopMul k ℓ one} (cp : CrossProduct k) (L : LoopAlgebra m n) : Prop :=
  ∀ (q : ℕ) (hnm : n + (L.dv + L.lam * q) = L.lam * (q + 1) + 1), 1 ≤ q → ∀ (t : ℝ)
    (Θ : Cochain k G (L.dv + L.lam * q)), Θ ∈ relCocycles k (lev ℓ t) (L.dv + L.lam * q) →
    evalCochain Θ (L.w q) ≠ 0 → ∀ Y ∈ cyc k (Set.univ : Set G) (L.lam * (q + 1)),
    Y - L.y (q + 1) ∈ bds k Set.univ _ →
    ∀ z ∈ small3 k (C.R.S ℓ t) (C.R.e ⁻¹' W₀) (C.R.T ℓ t) (L.lam * (q + 1) + 1),
      cp.cross rfl Y (iota k) - z ∈ nul k (C.R.e ⁻¹' W₀) (L.lam * (q + 1) + 1) →
      aug k G (C.R.op hnm (Nat.add_zero _) Υ Θ z) ≠ 0

variable (hsm : SmallSimplices k) (hV : IsOpen V₀) (hW : IsOpen W₀)
  (hVW : V₀ ∪ W₀ = Set.univ) (hoo : (o, o) ∈ W₀) (hℓ : Continuous ℓ)
  (hΥ : Υ ∈ relCocycles k W₀ n) (one : G) (Φ : C(G × Iv, G)) (h0 : ∀ g, Φ (g, 0) = C.μ (one, g))
  (h1 : ∀ g, Φ (g, 1) = g) (hΦ : ∀ g s, ℓ (Φ (g, s)) ≤ ℓ g)

theorem rho_cyc {A : Set G} {q : ℕ} {z : Chain k G q} (hz : z ∈ cyc k A q) :
    bdryFrom k A q (rho A q z) = 0 := by
  have h := hz.2
  have h' : bdryFrom k G q z = 0 := h
  have e : bdryFrom k A q (rho A q z) = rho A (q - 1) (bdryFrom k G q z) := by
    conv_rhs => rw [← push_rho hz.1, bdryFrom_push, rho_push]
  rw [e, h', map_zero]

include hsm hV hW hVW hoo hℓ hΥ in
/-- The two cuts have the property used in the last step. -/
theorem cutProperty (L : LoopAlgebra (loopMul cp C.μ C.len_μ one Φ h0 h1 hΦ) n)
    (haug : C.AugNonzero W₀ Υ cp L) : CutProperty k L (2 * δ + 1) := by
  intro q t hq hdead b Y hY hYy
  have hdeg := L.deg
  have hdv := L.dv_lt
  have hnm : n + (L.dv + L.lam * q) = L.lam * (q + 1) + 1 := by rw [Nat.mul_succ]; omega
  have hml : L.dv + L.lam * q < L.lam * (q + 1) := by rw [Nat.mul_succ]; omega
  obtain ⟨Θ, hΘ, hΘw⟩ := exists_theta (L.w_cyc q) (L.w_ne q) hdead
  set Y₀ := rho (lev ℓ b) _ Y with hY₀
  have hY₀c := rho_cyc hY
  have hpY : push k (inc (lev ℓ b)) _ Y₀ = Y := push_rho hY.1
  set Rb := C.R.comp (lift (lev ℓ b)) with hRb
  obtain ⟨z₁, w₁, hw₁, hz₁, -⟩ := exists_small hsm (Rb.isOpen_S hℓ hV (t := t))
    (hW.preimage Rb.e.continuous) (Rb.isOpen_T hℓ hV (t := t)) (Rb.isOpen_S hℓ hV (t := t))
    (Rb.isOpen_T hℓ hV (t := t)) (Rb.cover hVW) (Rb.cover hVW) _
    (C.ends_R (cp := cp) hoo (lev ℓ b) hY₀c)
  have hlift : ∀ (A : Set G) {p : ℕ} (x : Chain k A p), push k (lift A) (p + 1)
      (cp.cross rfl x (iota k)) = cp.cross rfl (push k (inc A) p x) (iota k) := fun A p x ↦ by
    rw [lift, cp.natural, push_id]
  refine ⟨Rb.op hnm (Nat.add_zero _) Υ Θ z₁, ?_, ?_, ?_⟩
  · have hb₁ : bdryFrom k _ (L.lam * (q + 1) + 1) z₁ ∈
        chainsIn k (Rb.e ⁻¹' W₀) (L.lam * (q + 1) + 1 - 1) := by
      change bdry k _ (L.lam * (q + 1)) z₁ ∈ chainsIn k _ _
      have : bdry k _ (L.lam * (q + 1)) z₁ =
          bdry k _ (L.lam * (q + 1)) (cp.cross rfl Y₀ (iota k)) := by
        rw [← sub_eq_zero, ← map_sub, ← neg_sub, hw₁, map_neg, bdry_bdry, neg_zero]
      rw [this]; exact C.ends_R (cp := cp) hoo (lev ℓ b) hY₀c
    have := Rb.op_cyc hnm (Nat.add_zero _) hΥ Rb.S_sub (Rb.c₂_mem hΘ)
      (Rb.mapsTo_lev (ℓ := ℓ) (t := t) (K := b + 2 * δ) (fun x ↦ by
        have h2 := C.len_R ⟨lift _ x.1, x.2⟩
        have hb : ℓ (x.1.1 : G) < b := x.1.1.2
        have h2' : ℓ (Rb.A x) + ℓ (Rb.B x) ≤ ℓ (x.1.1 : G) + 2 * δ := h2
        linarith)) hz₁ hb₁
    refine chainsIn_mono (lev_mono (by linarith)) _ this.1
  · have := haug q hnm hq t Θ hΘ hΘw Y (cyc_mono (Set.subset_univ _) _ hY) hYy
      (push k (lift (lev ℓ b)) _ z₁) (C.R.small_push _ hz₁) (by
        rw [← hpY, ← hlift, ← map_sub, hw₁]
        exact push_nul (lift (lev ℓ b)) (W := (C.R.comp (lift (lev ℓ b))).e ⁻¹' W₀)
          (fun _ h ↦ h) (bdry_mem_nul w₁))
    rwa [C.R.op_comp] at this
  intro a i j hij X hX
  set X₀ := rho (lev ℓ a) _ X with hX₀
  have hX₀c := rho_cyc hX
  have hpX : push k (inc (lev ℓ a)) _ X₀ = X := push_rho hX.1
  set La := C.L.comp (lift (lev ℓ a)) with hLa
  obtain ⟨z₂, w₂, hw₂, hz₂, -⟩ := exists_small hsm (La.isOpen_S hℓ hV (t := t))
    (hW.preimage La.e.continuous) (La.isOpen_T hℓ hV (t := t)) (La.isOpen_S hℓ hV (t := t))
    (La.isOpen_T hℓ hV (t := t)) (La.cover hVW) (La.cover hVW) _
    (C.ends_L (cp := cp) hoo (lev ℓ a) hX₀c)
  have hL : n + (L.dv + L.lam * q + i) = j + 1 := by omega
  refine ⟨La.op hL rfl Υ Θ z₂, ?_, ?_, ?_⟩
  · have hb₂ : bdryFrom k _ (j + 1) z₂ ∈ chainsIn k (La.e ⁻¹' W₀) (j + 1 - 1) := by
      change bdry k _ j z₂ ∈ chainsIn k _ _
      have : bdry k _ j z₂ = bdry k _ j (cp.cross rfl X₀ (iota k)) := by
        rw [← sub_eq_zero, ← map_sub, ← neg_sub, hw₂, map_neg, bdry_bdry, neg_zero]
      rw [this]; exact C.ends_L (cp := cp) hoo (lev ℓ a) hX₀c
    have := La.op_cyc hL rfl hΥ La.S_sub (La.c₂_mem hΘ)
      (La.mapsTo_lev (ℓ := ℓ) (t := t) (K := a + 2 * δ) (fun x ↦ by
        have h2 := C.len_L ⟨lift _ x.1, x.2⟩
        have hb : ℓ (x.1.1 : G) < a := x.1.1.2
        have h2' : ℓ (La.A x) + ℓ (La.B x) ≤ ℓ (x.1.1 : G) + 2 * δ := h2
        linarith)) hz₂ hb₂
    exact cyc_mono (lev_mono (by linarith)) _ this
  · intro hXb
    rw [hLa, ← C.L.op_comp]
    have hn1 : cp.cross rfl X (iota k) ∈ nul k (C.L.e ⁻¹' W₀) (j + 1) :=
      bds_cross_iota cp hXb
        (fun z ↦ by change C.L.e (z, 0) ∈ W₀; rw [C.L_e, C.ev_zero]; exact hoo)
        (fun z ↦ by change C.L.e (z, 1) ∈ W₀; rw [C.L_e, C.ev_one]; exact hoo)
    have hn2 : push k (lift (lev ℓ a)) _ (cp.cross rfl X₀ (iota k) - z₂) ∈
        nul k (C.L.e ⁻¹' W₀) (j + 1) := by
      rw [hw₂]
      exact push_nul (lift (lev ℓ a)) (W := (C.L.comp (lift (lev ℓ a))).e ⁻¹' W₀)
        (fun _ h ↦ h) (bdry_mem_nul w₂)
    rw [map_sub, hlift, hpX] at hn2
    have hn3 := sub_mem hn1 hn2
    rw [sub_sub_cancel] at hn3
    obtain ⟨s, hs, v, hv⟩ := mem_nul.1 hn3
    exact C.L.op_wd hL rfl hℓ hV hW hVW hΥ hsm C.L.S_sub (C.L.isOpen_S hℓ hV)
      (C.L.isOpen_T hℓ hV) (C.L.cover hVW) (C.L.c₂_mem hΘ) (fun _ _ ↦ Set.mem_univ _)
      (C.L.small_push _ hz₂) hs hv
  · have := C.square hsm hV hW hVW hoo hℓ hΥ hΘ hnm hij hml (by omega) hY₀c hX₀c hz₁ hz₂
      ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩
    rw [hpY, hpX] at this
    exact this

end CutGeometry

end RecipLen.Cuts
