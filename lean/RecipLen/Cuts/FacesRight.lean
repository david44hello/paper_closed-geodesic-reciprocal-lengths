-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Cuts.Faces

/-!
The values of a cut on products, when the data of the cut live on the second factor.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace RecipLen.Cuts

variable {k : Type} [Field k] {M' G : Type} [TopologicalSpace M'] [TopologicalSpace G]
  (cp : CrossProduct k) {R Y : Type} [TopologicalSpace R] [TopologicalSpace Y] {V₀ W₀ : Set M'}
  {n m N r q j N' r' q' : ℕ} (h1 : n + r = N) (h2 : m + q = r) {Υ : Cochain k M' n}
  {Θ : Cochain k G m} (hΥ : Υ ∈ relCocycles k W₀ n)
  (hj : j + N = N') (h1' : n + r' = N') (h2' : m + q' = r') (hq : j + q = q')
  (e : C(R, M')) (D : Datum V₀ G (Y × R)) (he : ∀ x, D.e x = e x.2) {S T : Set R}
  (hS : S ⊆ e ⁻¹' V₀)

/-- The inclusion of `Y × S` in the domain of the cut. -/
def jR : C(Y × S, D.E) :=
  ⟨fun x ↦ ⟨(x.1, x.2.1), by change D.e _ ∈ V₀; rw [he]; exact hS x.2.2⟩, by fun_prop⟩

include hΥ in
/-- The value of a cut on a product, for data `e` on the second factor. -/
theorem op_cross_right
    (hc : D.c₂ Θ ∈ relCocycles k (Subtype.val ⁻¹' ((Set.univ : Set Y) ×ˢ T) : Set D.E) m)
    {x : Chain k S N} {w t : Chain k R N} (hw : w ∈ chainsIn k (e ⁻¹' W₀) N)
    (ht : t ∈ chainsIn k T N) (y : Chain k Y j) :
    D.op h1' h2' Υ Θ (cp.cross hj y (push k (inc S) N x + w + t)) =
      push k (D.B.comp (jR e D he hS)) q'
        (cap h2' (pullCochain k (D.A.comp (jR e D he hS)) m Θ)
          (cap h1' (pullCochain k (ContinuousMap.snd : C(Y × S, S)) n
            (pullCochain k (e.comp (inc S)) n Υ)) (cp.cross hj y x))) := by
  have hy : y ∈ chainsIn k Set.univ j := by simp
  have k1 : dcap D.E h1' h2' (D.c₁ Υ) (D.c₂ Θ) (cp.cross hj y w) = 0 :=
    dcap_kill₁ h1' h2' (D.c₁_mem hΥ).1 (chainsIn_mono (fun x hx ↦ by
      change D.e x ∈ W₀; rw [he]; exact hx.2) _ (cross_mem cp hj hy hw))
  have k2 : dcap D.E h1' h2' (D.c₁ Υ) (D.c₂ Θ) (cp.cross hj y t) = 0 :=
    dcap_kill₂ h1' h2' hc.1 (cross_mem cp hj hy ht)
  have e0 : cp.cross hj y (push k (inc S) N x) =
      push k (inc D.E) N' (push k (jR e D he hS) N' (cp.cross hj y x)) := by
    conv_lhs => rw [← push_id j y, ← cp.natural]
    rw [push_push]
    rfl
  rw [Datum.op_apply]
  simp only [map_add, k1, k2, add_zero]
  rw [e0, dcap_apply, rho_push, ← push_cap, ← push_cap, push_push]
  have e1 : pullCochain k (jR e D he hS) n (D.c₁ Υ) =
      pullCochain k (ContinuousMap.snd : C(Y × S, S)) n (pullCochain k (e.comp (inc S)) n Υ) := by
    funext σ
    change Υ _ = Υ _
    congr 1
    ext t
    exact he _
  rw [e1]
  rfl

include hΥ in
theorem cap_snd_cross {x : Chain k S N}
    (hx : bdryFrom k S N x ∈ chainsIn k (Subtype.val ⁻¹' (e ⁻¹' W₀) : Set S) (N - 1) ⊔
      chainsIn k (Subtype.val ⁻¹' T : Set S) (N - 1)) {y : Chain k Y j} (hy : bdryFrom k Y j y = 0)
    (hrj : j + r = r') :
    cap h1' (pullCochain k (ContinuousMap.snd : C(Y × S, S)) n (pullCochain k (e.comp (inc S)) n Υ))
        (cp.cross hj y x) -
      (-1 : k) ^ (n * j) • cp.cross hrj y (cap h1 (pullCochain k (e.comp (inc S)) n Υ) x) ∈
      boundariesMod (chainsIn k ((Set.univ : Set Y) ×ˢ (Subtype.val ⁻¹' T : Set S)))
        (chainsIn k Set.univ) r' :=
  cp.cap_right h1 hj hrj h1' _ (pull_rel (e.comp (inc S))
    (B := Subtype.val ⁻¹' (e ⁻¹' W₀)) (fun _ hx ↦ hx) hΥ) x hx y hy

include hΥ in
/-- **A side of the square on which the first factor is a spectator**. -/
theorem face_right (D₁ : Datum V₀ G R) (he : ∀ x, D.e x = D₁.e x.2)
    (hA : ∀ x (h : x.1.2 ∈ D₁.E), D.A x = D₁.A ⟨x.1.2, h⟩) (μ : C(G × G, G)) (g : C(Y, G))
    (hB : ∀ x (h : x.1.2 ∈ D₁.E), D.B x = μ (g x.1.1, D₁.B ⟨x.1.2, h⟩)) {ℓ : G → ℝ} {t : ℝ}
    (hΘ : Θ ∈ relCocycles k (lev ℓ t) m) {A' : Set G}
    (hA' : ∀ x ∈ (Subtype.val ⁻¹' D₁.S ℓ t : Set D₁.E), ∀ y, μ (g y, D₁.B x) ∈ A')
    {z : Chain k R N} (hz : z ∈ small3 k (D₁.S ℓ t) (D₁.e ⁻¹' W₀) (D₁.T ℓ t) N)
    (hb : bdryFrom k R N z ∈ chainsIn k (D₁.e ⁻¹' W₀) (N - 1)) {y : Chain k Y j}
    (hy : bdryFrom k Y j y = 0) :
    D.op h1' h2' Υ Θ (cp.cross hj y z) - ((-1 : k) ^ (n * j) * (-1 : k) ^ (m * j)) •
      push k μ q' (cp.cross hq (push k g j y) (D₁.op h1 h2 Υ Θ z)) ∈ bds k A' q' := by
  obtain ⟨x, w, t', hw, ht, rfl, hx⟩ := small_part hz hb
  have hSE := D₁.S_sub (ℓ := ℓ) (t := t)
  have hc : D.c₂ Θ ∈ relCocycles k (Subtype.val ⁻¹' ((Set.univ : Set Y) ×ˢ D₁.T ℓ t) : Set D.E) m := by
    refine pull_rel D.A (fun x hx ↦ ?_) hΘ
    obtain ⟨-, ⟨u, hu, e⟩⟩ := hx
    have hxE : x.1.2 ∈ D₁.E := e ▸ u.2
    change ℓ (D.A x) < t
    rw [hA x hxE, show (⟨x.1.2, hxE⟩ : D₁.E) = u from Subtype.ext e.symm]
    exact hu
  rw [op_cross_right cp hΥ hj h1' h2' D₁.e D he hSE hc hw ht y]
  set j' := jR D₁.e D he hSE with hj'
  let i : C(D₁.S ℓ t, D₁.E) := ⟨fun x ↦ ⟨x.1, hSE x.2⟩, by fun_prop⟩
  set γ₁ := pullCochain k (D₁.e.comp (inc (D₁.S ℓ t))) n Υ with hγ₁
  set γ₂ := pullCochain k (D₁.A.comp i) m Θ with hγ₂
  have e2 : pullCochain k (D.A.comp j') m Θ =
      pullCochain k (ContinuousMap.snd : C(Y × D₁.S ℓ t, D₁.S ℓ t)) m γ₂ := by
    funext σ
    change Θ _ = Θ _
    congr 1
    ext s
    exact hA _ (hSE (σ s).2.2)
  have e3 : D₁.op h1 h2 Υ Θ (push k (inc (D₁.S ℓ t)) N x + w + t') =
      push k (D₁.B.comp i) q (cap h2 γ₂ (cap h1 γ₁ x)) := by
    rw [Datum.op_apply]
    simp only [map_add, dcap_kill₁ h1 h2 (D₁.c₁_mem hΥ).1 hw,
      dcap_kill₂ h1 h2 (D₁.c₂_mem hΘ).1 ht, add_zero]
    rw [dcap_apply,
      show push k (inc (D₁.S ℓ t)) N x = push k (inc D₁.E) N (push k i N x) from
        (push_push i (inc D₁.E) N x).symm, rho_push, ← push_cap, ← push_cap, push_push]
    rfl
  have e4 : push k μ q' (cp.cross hq (push k g j y)
      (push k (D₁.B.comp i) q (cap h2 γ₂ (cap h1 γ₁ x)))) =
      push k (D.B.comp j') q' (cp.cross hq y (cap h2 γ₂ (cap h1 γ₁ x))) := by
    rw [← cp.natural, push_push]
    congr 2
    ext s
    exact (hB (j' s) (hSE s.2.2)).symm
  rw [e3, e4, ← map_smul, ← map_sub, e2]
  refine push_mem_bds (A := Set.univ) (fun s _ ↦ ?_) ?_
  · have := hA' (i s.2) s.2.2 s.1
    rwa [show D.B.comp j' s = μ (g s.1, D₁.B (i s.2)) from hB (j' s) (hSE s.2.2)]
  have hγ₂' : γ₂ ∈ relCocycles k (Subtype.val ⁻¹' (D₁.T ℓ t) : Set (D₁.S ℓ t)) m := by
    refine pull_rel (D₁.A.comp i) (fun x hx ↦ ?_) hΘ
    obtain ⟨u, hu, e⟩ := hx
    change ℓ (D₁.A (i x)) < t
    rw [show i x = u from Subtype.ext e.symm]
    exact hu
  have hrj : j + r = r' := by omega
  have p1 := cap_snd_cross cp h1 hΥ hj h1' D₁.e hx hy hrj
  have p2 := cap_rel_bds h2' (pull_rel (ContinuousMap.snd : C(Y × D₁.S ℓ t, D₁.S ℓ t))
    (B := (Set.univ : Set Y) ×ˢ (Subtype.val ⁻¹' (D₁.T ℓ t) : Set (D₁.S ℓ t)))
    (fun _ hx ↦ hx.2) hγ₂') p1
  have p3 := Submodule.smul_mem _ ((-1 : k) ^ (n * j)) (boundariesMod_empty (by simp)
    (cp.cap_right (T := ∅) h2 hrj hq h2' γ₂ hγ₂'
    (cap h1 γ₁ x) (Submodule.mem_sup_left (bdry_cap_part h1 hΥ D₁.e hx)) y hy))
  have := add_mem p2 p3
  rwa [map_sub, map_smul, smul_sub, smul_smul, sub_add_sub_cancel] at this

include hΥ he hS h1 in
/-- **A side of the square on which the retained loop forgets the first factor**. -/
theorem vanish_right (hmj : m < j) (B₁ : C((e ⁻¹' V₀ : Set R), G))
    (hB : ∀ x (h : x.1.2 ∈ e ⁻¹' V₀), D.B x = B₁ ⟨x.1.2, h⟩)
    (hc : D.c₂ Θ ∈ relCocycles k (Subtype.val ⁻¹' ((Set.univ : Set Y) ×ˢ T) : Set D.E) m)
    {A' : Set G} (hA' : ∀ x, x.1 ∈ S → B₁ x ∈ A')
    {z : Chain k R N} (hz : z ∈ small3 k S (e ⁻¹' W₀) T N)
    (hb : bdryFrom k R N z ∈ chainsIn k (e ⁻¹' W₀) (N - 1)) {y : Chain k Y j}
    (hy : bdryFrom k Y j y = 0) :
    D.op h1' h2' Υ Θ (cp.cross hj y z) ∈ bds k A' q' := by
  obtain ⟨x, w, t', hw, ht, rfl, hx⟩ := small_part hz hb
  rw [op_cross_right cp hΥ hj h1' h2' e D he hS hc hw ht y]
  let i : C(S, (e ⁻¹' V₀ : Set R)) := ⟨fun x ↦ ⟨x.1, hS x.2⟩, by fun_prop⟩
  have e1 : D.B.comp (jR e D he hS) = (B₁.comp i).comp ContinuousMap.snd := by
    ext s
    exact hB (jR e D he hS s) (hS s.2.2)
  rw [e1, ← push_push]
  refine push_mem_bds (A := Set.univ) (fun s _ ↦ hA' (i s) s.2) ?_
  have hα : pullCochain k (D.A.comp (jR e D he hS)) m Θ ∈
      relCocycles k ((Set.univ : Set Y) ×ˢ (Subtype.val ⁻¹' T : Set S)) m :=
    pull_rel (jR e D he hS) (B := (Set.univ : Set Y) ×ˢ (Subtype.val ⁻¹' T : Set S))
      (fun x hx ↦ Set.mk_mem_prod (Set.mem_univ _) hx.2) hc
  have hrj : j + r = r' := by omega
  have p1 := cap_rel_bds h2' hα (cap_snd_cross cp h1 hΥ hj h1' e hx hy hrj)
  have p2 := push_mem_bds (f := (ContinuousMap.snd : C(Y × S, S))) (A' := Set.univ)
    (fun _ _ ↦ trivial) p1
  have p3 := Submodule.smul_mem _ ((-1 : k) ^ (n * j))
    (cp.slant_right hrj h2' hmj _ hα _ (bdry_cap_part h1 hΥ e hx) y hy)
  have := add_mem p2 p3
  rwa [map_sub, map_sub, map_smul, map_smul, sub_add_cancel] at this

end RecipLen.Cuts
