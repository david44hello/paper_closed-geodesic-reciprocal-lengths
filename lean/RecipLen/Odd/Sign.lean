-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Odd.Core

/-!
The signed count `dim ker (R - 1) - dim ker (R + 1)` of an involution.
-/

@[expose] public section

noncomputable section

namespace RecipLen.Odd

open GeodesicReciprocal

section Sign

variable {k : Type} [Field k] {E E' : Type} [AddCommGroup E] [Module k E] [AddCommGroup E']
  [Module k E']

/-- `σ(R) = dim ker (R - 1) - dim ker (R + 1)`. -/
def sig (R : E →ₗ[k] E) : ℤ :=
  (Module.finrank k (LinearMap.ker (R - LinearMap.id)) : ℤ) -
    (Module.finrank k (LinearMap.ker (R + LinearMap.id)) : ℤ)

theorem invTrace_eq_sig [Module.Finite k E] (R : E →ₗ[k] E) : invTrace R = sig R := rfl

theorem sig_of_subsingleton [Subsingleton E] (R : E →ₗ[k] E) : sig R = 0 := by
  unfold sig
  rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton, sub_self]

/-- Conjugate involutions have the same signed count. -/
theorem sig_congr (e : E ≃ₗ[k] E') {R : E →ₗ[k] E} {R' : E' →ₗ[k] E'}
    (h : ∀ x, e (R x) = R' (e x)) : sig R = sig R' := by
  have h1 : (LinearMap.ker (R - LinearMap.id)).map (e : E →ₗ[k] E') =
      LinearMap.ker (R' - LinearMap.id) := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    simp [sub_eq_zero, ← h]
  have h2 : (LinearMap.ker (R + LinearMap.id)).map (e : E →ₗ[k] E') =
      LinearMap.ker (R' + LinearMap.id) := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    simp [← h, ← map_add]
  unfold sig
  rw [← h1, ← h2, (e.submoduleMap (LinearMap.ker (R - LinearMap.id))).finrank_eq,
    (e.submoduleMap (LinearMap.ker (R + LinearMap.id))).finrank_eq]

theorem sig_congr_of_bijective (f : E →ₗ[k] E') (hf : Function.Bijective f) {R : E →ₗ[k] E}
    {R' : E' →ₗ[k] E'} (h : R'.comp f = f.comp R) : sig R = sig R' :=
  sig_congr (LinearEquiv.ofBijective f hf) fun x ↦ (LinearMap.congr_fun h x).symm

theorem sig_neg (R : E →ₗ[k] E) : sig (-R) = -sig R := by
  have h1 : LinearMap.ker (-R - LinearMap.id) = LinearMap.ker (R + LinearMap.id) := by
    ext x
    have : (-R - LinearMap.id : E →ₗ[k] E) x = -((R + LinearMap.id : E →ₗ[k] E) x) := by
      simp; abel
    rw [LinearMap.mem_ker, LinearMap.mem_ker, this, neg_eq_zero]
  have h2 : LinearMap.ker (-R + LinearMap.id) = LinearMap.ker (R - LinearMap.id) := by
    ext x
    have : (-R + LinearMap.id : E →ₗ[k] E) x = -((R - LinearMap.id : E →ₗ[k] E) x) := by
      simp; abel
    rw [LinearMap.mem_ker, LinearMap.mem_ker, this, neg_eq_zero]
  unfold sig
  rw [h1, h2, neg_sub]

theorem finrank_submodule_prod [Module.Finite k E] [Module.Finite k E'] (V : Submodule k E)
    (V' : Submodule k E') :
    Module.finrank k (V.prod V') = Module.finrank k V + Module.finrank k V' := by
  let e : V.prod V' ≃ₗ[k] V × V' :=
    { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun x ↦ ⟨(x.1.1, x.2.1), x.1.2, x.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_prod]

/-- The signed count of a direct sum of two involutions. -/
theorem sig_prodMap [Module.Finite k E] [Module.Finite k E'] (R : E →ₗ[k] E) (R' : E' →ₗ[k] E') :
    sig (R.prodMap R') = sig R + sig R' := by
  have h1 : LinearMap.ker (R.prodMap R' - LinearMap.id) =
      (LinearMap.ker (R - LinearMap.id)).prod (LinearMap.ker (R' - LinearMap.id)) := by
    ext x; simp [Prod.ext_iff]
  have h2 : LinearMap.ker (R.prodMap R' + LinearMap.id) =
      (LinearMap.ker (R + LinearMap.id)).prod (LinearMap.ker (R' + LinearMap.id)) := by
    ext x; simp [Prod.ext_iff]
  unfold sig
  rw [h1, h2, finrank_submodule_prod, finrank_submodule_prod]
  push_cast
  ring

/-- An involution which exchanges two complementary subspaces has signed count zero. -/
theorem sig_eq_zero_of_swap {R : E →ₗ[k] E} (hR : R.comp R = LinearMap.id) (W : Submodule k E)
    (hW : IsCompl W (W.map R)) : sig R = 0 := by
  have hRR : ∀ x, R (R x) = x := LinearMap.congr_fun hR
  have h0 : ∀ w ∈ W, w + R w = 0 → w = 0 := fun w hw h ↦ by
    refine Submodule.disjoint_def.1 hW.disjoint w hw ?_
    rw [eq_neg_of_add_eq_zero_left h]
    exact Submodule.neg_mem _ ⟨w, hw, rfl⟩
  have h0' : ∀ w ∈ W, w - R w = 0 → w = 0 := fun w hw h ↦ by
    refine Submodule.disjoint_def.1 hW.disjoint w hw ?_
    rw [sub_eq_zero.1 h]
    exact ⟨w, hw, rfl⟩
  have hdec : ∀ x, ∃ a ∈ W, ∃ b ∈ W, x = a + R b := fun x ↦ by
    obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, h⟩ := Submodule.mem_sup.1
      (hW.codisjoint.eq_top ▸ Submodule.mem_top : x ∈ W ⊔ W.map R)
    exact ⟨a, ha, b, hb, h.symm⟩
  let f : W →ₗ[k] LinearMap.ker (R - LinearMap.id) :=
    ((LinearMap.id + R).comp W.subtype).codRestrict _ fun w ↦ by
      simp [hRR, add_comm]
  let g : W →ₗ[k] LinearMap.ker (R + LinearMap.id) :=
    ((LinearMap.id - R).comp W.subtype).codRestrict _ fun w ↦ by
      simp [hRR]
  have hf : Function.Bijective f := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      exact fun w hw ↦ Subtype.ext (h0 w w.2 (congrArg Subtype.val hw))
    · rintro ⟨x, hx⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := hdec x
      have hx' : R (a + R b) = a + R b := by simpa [sub_eq_zero] using hx
      rw [map_add, hRR] at hx'
      have : a - b = 0 := h0' _ (W.sub_mem ha hb) (by
        rw [map_sub, sub_sub_sub_comm, sub_eq_zero, sub_eq_iff_eq_add, sub_add_eq_add_sub,
          eq_sub_iff_add_eq, ← hx', add_comm])
      obtain rfl := sub_eq_zero.1 this
      exact ⟨⟨a, ha⟩, Subtype.ext rfl⟩
  have hg : Function.Bijective g := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      exact fun w hw ↦ Subtype.ext (h0' w w.2 (congrArg Subtype.val hw))
    · rintro ⟨x, hx⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := hdec x
      have hx' : R (a + R b) + (a + R b) = 0 := by simpa using hx
      rw [map_add, hRR] at hx'
      have : a + b = 0 := h0 _ (W.add_mem ha hb) (by
        rw [map_add, ← hx']; abel)
      obtain rfl := eq_neg_of_add_eq_zero_right this
      exact ⟨⟨a, ha⟩, Subtype.ext (by simp [g, sub_eq_add_neg])⟩
  unfold sig
  rw [← (LinearEquiv.ofBijective f hf).finrank_eq, ← (LinearEquiv.ofBijective g hg).finrank_eq,
    sub_self]

end Sign

end RecipLen.Odd
