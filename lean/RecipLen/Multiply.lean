-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Cap
public import RecipLen.Borel
public import RecipLen.Textbook

/-!
Multiplication by a class of `H^m(X)` on the relative groups of all pairs of subsets of `X`:
definition by the cap product of chains, naturality for inclusions and for continuous maps, and
vanishing on pairs inside a set on which the class restricts to zero. A class of positive degree
restricts to zero on every contractible set.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace RecipLen

variable {k : Type} [Field k] {X : Type} [TopologicalSpace X]

/-! ### The cap product with a cocycle on a pair `(B, A)` -/

section CapPair

variable {A B : Set X} {m q n : ℕ} (h : m + q = n)

theorem cap_mem_pairCycles {c : Cochain k X m} (hc : coboundary c = 0) {z : Chain k X n}
    (hz : z ∈ cyclesMod (chainsIn k A) (chainsIn k B) n) :
    cap h c z ∈ cyclesMod (chainsIn k A) (chainsIn k B) q := by
  cases q with
  | zero => exact mem_cyclesMod_zero.2 (cap_mem_chainsIn h c hz.1)
  | succ q =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨m + q, by omega⟩
    refine mem_cyclesMod_succ.2 ⟨cap_mem_chainsIn h c hz.1, ?_⟩
    rw [bdry_cap_of_cocycle (by omega) c hc]
    exact Submodule.smul_mem _ _ (cap_mem_chainsIn _ c (mem_cyclesMod_succ.1 hz).2)

theorem cap_mem_pairBoundaries {c : Cochain k X m} (hc : coboundary c = 0) {z : Chain k X n}
    (hz : z ∈ boundariesMod (chainsIn k A) (chainsIn k B) n) :
    cap h c z ∈ boundariesMod (chainsIn k A) (chainsIn k B) q := by
  obtain ⟨s, hs, w, hw, rfl⟩ := mem_boundariesMod.1 hz
  refine mem_boundariesMod.2 ⟨_, cap_mem_chainsIn h c hs,
    (-1 : k) ^ m • cap (show m + (q + 1) = n + 1 by omega) c w,
    Submodule.smul_mem _ _ (cap_mem_chainsIn _ c hw), ?_⟩
  rw [map_smul, bdry_cap_of_cocycle h c hc, smul_smul, ← mul_pow, map_add]
  simp

/-- The cocycle `c` agrees with a coboundary on the simplices inside `W`: its class restricts to
zero on `W`. -/
def RestrictsToZero {p : ℕ} (c : Cochain k X (p + 1)) (W : Set X) : Prop :=
  ∃ b : Cochain k X p, ∀ σ : C(TopSimplex (p + 1), X), (∀ t, σ t ∈ W) → c σ = coboundary b σ

theorem RestrictsToZero.mono {p : ℕ} {c : Cochain k X (p + 1)} {W W' : Set X}
    (hW : RestrictsToZero c W) (h : W' ⊆ W) : RestrictsToZero c W' :=
  hW.imp fun _ hb σ hσ ↦ hb σ fun t ↦ h (hσ t)

/-- The cap product of a cycle inside `W` with a class which is zero on `W` is a boundary. -/
theorem RestrictsToZero.cap_mem {p : ℕ} {c : Cochain k X (p + 1)} {W : Set X}
    (hW : RestrictsToZero c W) (h : p + 1 + q = n) (hB : B ⊆ W) {z : Chain k X n}
    (hz : z ∈ cyclesMod (chainsIn k A) (chainsIn k B) n) :
    cap h c z ∈ boundariesMod (chainsIn k A) (chainsIn k B) q := by
  obtain ⟨b, hb⟩ := hW
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨p + q, by omega⟩
  have h' : p + q = n := by omega
  have e : cap h c z = cap h (coboundary b) z := by
    have : cap h (c - coboundary b) z = 0 := by
      refine (Submodule.mem_bot k).1 (map_mem_of_chainsIn _ _ (fun σ hσ ↦ ?_) hz.1)
      rw [cap_single, Pi.sub_apply,
        hb (σ.comp (simplexMap (frontMap h))) (fun t ↦ hB (hσ _)), sub_self, zero_smul]
      exact zero_mem _
    rwa [map_sub, LinearMap.sub_apply, sub_eq_zero] at this
  rw [e]
  refine mem_boundariesMod.2 ⟨_, cap_mem_chainsIn h' b (mem_cyclesMod_succ.1 hz).2,
    -((-1 : k) ^ p • cap (show p + (q + 1) = n + 1 by omega) b z),
    Submodule.neg_mem _ (Submodule.smul_mem _ _ (cap_mem_chainsIn _ b hz.1)), ?_⟩
  rw [map_neg, map_smul, bdry_cap h', smul_smul, ← mul_pow]
  simp

variable (k) in
/-- The absolute cocycles of degree `m`. -/
abbrev Cocycles (X : Type) [TopologicalSpace X] (m : ℕ) : Submodule k (Cochain k X m) :=
  relCocycles k (∅ : Set X) m

/-- The cap product with a cocycle on the homology of a pair. -/
def capCocycle (c : Cocycles k X m) :
    ExplicitRelHomology k A B n →ₗ[k] ExplicitRelHomology k A B q :=
  HomologyMod.map (cap h c.1) (fun _ hz ↦ cap_mem_pairCycles h c.2.2 hz)
    (fun _ hz ↦ cap_mem_pairBoundaries h c.2.2 hz)

/-- **The cap product** `H^m(X) × H_n(B, A) → H_q(B, A)` for `m + q = n` and `A ⊆ B ⊆ X`. -/
def capClass : CochainCohomology k (∅ : Set X) m →ₗ[k]
    ExplicitRelHomology k A B n →ₗ[k] ExplicitRelHomology k A B q :=
  Submodule.liftQ _
    { toFun := capCocycle h
      map_add' := fun c c' ↦ by
        refine LinearMap.ext fun y ↦ ?_
        obtain ⟨z, rfl⟩ := HomologyMod.mk_surjective y
        rw [LinearMap.add_apply]
        simp only [capCocycle, HomologyMod.map_mk]
        rw [← map_add]
        exact congrArg HomologyMod.mk (Subtype.ext (by simp))
      map_smul' := fun r c ↦ by
        refine LinearMap.ext fun y ↦ ?_
        obtain ⟨z, rfl⟩ := HomologyMod.mk_surjective y
        rw [LinearMap.smul_apply]
        simp only [capCocycle, HomologyMod.map_mk, RingHom.id_apply]
        rw [← map_smul]
        exact congrArg HomologyMod.mk (Subtype.ext (by simp)) }
    (by
      intro c hc
      rw [LinearMap.mem_ker]
      refine LinearMap.ext fun y ↦ ?_
      obtain ⟨z, rfl⟩ := HomologyMod.mk_surjective y
      cases m with
      | zero =>
        have hc0 : c.1 = 0 := hc
        refine HomologyMod.mk_eq_zero.2 ?_
        change cap h c.1 z.1 ∈ _
        rw [hc0, map_zero]
        exact zero_mem _
      | succ p =>
        obtain ⟨b, -, hb⟩ := (show c.1 ∈ relCoboundaries k ∅ (p + 1) from hc)
        have hW : RestrictsToZero c.1 (Set.univ : Set X) := ⟨b, fun σ _ ↦ by rw [← hb]; rfl⟩
        exact HomologyMod.mk_eq_zero.2 (hW.cap_mem h (Set.subset_univ B) z.2))

theorem capClass_mk (c : Cocycles k X m) (z : cyclesMod (chainsIn k A) (chainsIn k B) n) :
    capClass h (CochainCohomology.mk c) (HomologyMod.mk z) =
      HomologyMod.mk ⟨cap h c.1 z.1, cap_mem_pairCycles h c.2.2 z.2⟩ := rfl

/-- A class which is zero on `W` acts as zero on the pairs inside `W`. -/
theorem capClass_eq_zero {p : ℕ} (h : p + 1 + q = n) (c : Cocycles k X (p + 1)) {W : Set X}
    (hW : RestrictsToZero c.1 W) (hB : B ⊆ W) (y : ExplicitRelHomology k A B n) :
    capClass h (CochainCohomology.mk c) y = 0 := by
  obtain ⟨z, rfl⟩ := HomologyMod.mk_surjective y
  exact HomologyMod.mk_eq_zero.2 (hW.cap_mem h hB z.2)

end CapPair

/-! ### Naturality -/

section Natural

variable {Y : Type} [TopologicalSpace Y] {f : C(X, Y)} {A B : Set X} {A' B' : Set Y}

/-- `f_*(f^*x ⌢ y) = x ⌢ f_* y`. -/
theorem capClass_natural (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') {m q n : ℕ}
    (h : m + q = n) (x : CochainCohomology k (∅ : Set Y) m) (y : ExplicitRelHomology k A B n) :
    ExplicitRelHomology.push k f hA hB q
        (capClass h (CochainCohomology.pull k (Set.mapsTo_empty f ∅) m x) y) =
      capClass h x (ExplicitRelHomology.push k f hA hB n y) := by
  obtain ⟨c, rfl⟩ := CochainCohomology.mk_surjective x
  obtain ⟨z, rfl⟩ := HomologyMod.mk_surjective y
  exact congrArg HomologyMod.mk (Subtype.ext (push_cap f h c.1 z.1))

theorem pull_id {m : ℕ} (x : CochainCohomology k (∅ : Set X) m) :
    CochainCohomology.pull k (Set.mapsTo_empty (ContinuousMap.id X) ∅) m x = x := by
  obtain ⟨c, rfl⟩ := CochainCohomology.mk_surjective x
  rfl

end Natural

/-! ### The operators on relative homology and cohomology -/

section Operators

variable {A B : Set X} {m : ℕ}

/-- The cap product with `x` on `H_*(B, A)`: it lowers the degree by `m`. -/
def capHom (x : CochainCohomology k (∅ : Set X) m) (h : A ⊆ B) (j : ℕ) :
    relHomology k h (j + m) →ₗ[k] relHomology k h j :=
  (relHomologyEquiv k h j).symm.toLinearMap ∘ₗ capClass (add_comm m j) x ∘ₗ
    (relHomologyEquiv k h (j + m)).toLinearMap

/-- **Multiplication by `x`** on `H^*(B, A)`: it raises the degree by `m`. -/
def mulClass (x : CochainCohomology k (∅ : Set X) m) (h : A ⊆ B) (j : ℕ) :
    relCohomology k h j →ₗ[k] relCohomology k h (j + m) := (capHom x h j).dualMap

theorem mulClass_apply (x : CochainCohomology k (∅ : Set X) m) (h : A ⊆ B) (j : ℕ)
    (u : relCohomology k h j) (y : relHomology k h (j + m)) :
    mulClass x h j u y = u (capHom x h j y) := rfl

variable {Y : Type} [TopologicalSpace Y] {A' B' : Set Y}

/-- The cap product is natural for continuous maps of pairs. -/
theorem capHom_natural (f : C(X, Y)) (h : A ⊆ B) (h' : A' ⊆ B') (hA : Set.MapsTo f A A')
    (hB : Set.MapsTo f B B') (x : CochainCohomology k (∅ : Set Y) m) (j : ℕ)
    (y : relHomology k h (j + m)) :
    relHomologyMapOf k f h h' hA hB j
        (capHom (CochainCohomology.pull k (Set.mapsTo_empty f ∅) m x) h j y) =
      capHom x h' j (relHomologyMapOf k f h h' hA hB (j + m) y) := by
  apply (relHomologyEquiv k h' j).injective
  have e : ∀ (i : ℕ) (y : relHomology k h i), relHomologyEquiv k h' i
      (relHomologyMapOf k f h h' hA hB i y) =
      ExplicitRelHomology.push k f hA hB i (relHomologyEquiv k h i y) :=
    fun i y ↦ relHomologyEquiv_relHomologyPush k f h h' hA hB i y
  rw [e]
  simp only [capHom, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [capClass_natural, e]

/-- The cap product is natural for inclusions of pairs. -/
theorem capHom_map {A' B' : Set X} (h : A ⊆ B) (h' : A' ⊆ B') (hA : A ⊆ A') (hB : B ⊆ B')
    (x : CochainCohomology k (∅ : Set X) m) (j : ℕ) (y : relHomology k h (j + m)) :
    relHomologyMap k h h' hA hB j (capHom x h j y) =
      capHom x h' j (relHomologyMap k h h' hA hB (j + m) y) := by
  have := capHom_natural (ContinuousMap.id X) h h' hA hB x j y
  rwa [pull_id] at this

/-- Multiplication is natural for continuous maps of pairs. -/
theorem mulClass_natural (f : C(X, Y)) (h : A ⊆ B) (h' : A' ⊆ B') (hA : Set.MapsTo f A A')
    (hB : Set.MapsTo f B B') (x : CochainCohomology k (∅ : Set Y) m) (j : ℕ)
    (u : relCohomology k h' j) :
    mulClass (CochainCohomology.pull k (Set.mapsTo_empty f ∅) m x) h j
        (relCohomologyMapOf k f h h' hA hB j u) =
      relCohomologyMapOf k f h h' hA hB (j + m) (mulClass x h' j u) := by
  rw [relCohomologyMapOf_eq, relCohomologyMapOf_eq]
  exact LinearMap.ext fun y ↦ congrArg u (capHom_natural f h h' hA hB x j y)

/-- Multiplication is natural for restrictions to smaller pairs. -/
theorem mulClass_res {A' B' : Set X} (h : A ⊆ B) (h' : A' ⊆ B') (hA : A ⊆ A') (hB : B ⊆ B')
    (x : CochainCohomology k (∅ : Set X) m) (j : ℕ) (u : relCohomology k h' j) :
    mulClass x h j (relCohomologyMap k h h' hA hB j u) =
      relCohomologyMap k h h' hA hB (j + m) (mulClass x h' j u) :=
  LinearMap.ext fun y ↦ congrArg u (capHom_map h h' hA hB x j y)

/-- A class which is zero on `W` acts as zero on the pairs inside `W`. -/
theorem capHom_eq_zero {p : ℕ} (c : Cocycles k X (p + 1)) {W : Set X}
    (hW : RestrictsToZero c.1 W) (h : A ⊆ B) (hB : B ⊆ W) (j : ℕ)
    (y : relHomology k h (j + (p + 1))) : capHom (CochainCohomology.mk c) h j y = 0 := by
  simp only [capHom, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [capClass_eq_zero _ c hW hB, map_zero]

end Operators

/-! ### Classes of positive degree on contractible sets -/

section Contractible

/-- On a contractible space every cycle of positive degree is a boundary. -/
theorem exists_bdry_of_contractible (hom : HomotopyInvariance k) {W : Type} [TopologicalSpace W]
    (x₀ : W) (H : C(unitInterval × W, W)) (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, H (1, x) = x₀) (p : ℕ)
    (z : Chain k W (p + 1)) (hz : bdry k W p z = 0) :
    ∃ w : Chain k W (p + 2), bdry k W (p + 1) w = z := by
  let g : C(W, W) := ContinuousMap.const W x₀
  have hE : (∅ : Set W) ⊆ Set.univ := Set.empty_subset _
  have key := hom W W (ContinuousMap.id W) g H h0 h1 hE hE (fun _ _ hx ↦ hx.elim)
    (fun _ _ _ ↦ trivial) (Set.mapsTo_empty _ _) (Set.mapsTo_univ _ _) (Set.mapsTo_empty _ _)
    (Set.mapsTo_univ _ _) (p + 1)
  have hz' : z ∈ cyclesMod (chainsIn k (∅ : Set W)) (chainsIn k Set.univ) (p + 1) :=
    mem_cyclesMod_succ.2 ⟨by simp, by rw [hz]; exact zero_mem _⟩
  have hb : ∀ {q : ℕ} {u : Chain k W q}, u ∈ boundariesMod (chainsIn k (∅ : Set W))
      (chainsIn k Set.univ) q → ∃ w : Chain k W (q + 1), bdry k W q w = u := by
    intro q u hu
    obtain ⟨s, hs, w, -, hw⟩ := mem_boundariesMod.1 hu
    rw [chainsIn_empty] at hs
    obtain rfl : s = 0 := hs
    exact ⟨w, by rw [← hw, zero_add]⟩
  -- the constant simplices
  let s : ∀ q, Chain k W q := fun q ↦ Finsupp.single (ContinuousMap.const _ x₀) 1
  have hs : ∀ q, bdry k W q (s (q + 1)) = if Even (q + 2) then 0 else s q := by
    intro q
    have : bdry k W q (s (q + 1)) = (∑ i : Fin (q + 2), (-1 : k) ^ (i : ℕ)) • s q := by
      rw [Finset.sum_smul]
      exact bdry_single _ _
    rw [this, Fin.sum_neg_one_pow]
    split_ifs <;> simp
  have hpush : ∀ (q : ℕ) (u : Chain k W q), ∃ a : k, push k g q u = a • s q := by
    intro q u
    induction u using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add u v hu hv =>
      obtain ⟨a, ha⟩ := hu
      obtain ⟨b, hb⟩ := hv
      exact ⟨a + b, by rw [map_add, ha, hb, add_smul]⟩
    | single σ a =>
      refine ⟨a, ?_⟩
      rw [push_single, Finsupp.smul_single, smul_eq_mul, mul_one]
      rfl
  obtain ⟨a, ha⟩ := hpush (p + 1) z
  have hpz : ∃ w : Chain k W (p + 2), bdry k W (p + 1) w = push k g (p + 1) z := by
    rcases Nat.even_or_odd p with hp | hp
    · refine ⟨a • s (p + 2), ?_⟩
      rw [map_smul, hs, ite_eq_right (by rw [Nat.not_even_iff_odd]; exact (hp.add_one).add_even even_two),
        ha]
    · have h2 : bdry k W p (push k g (p + 1) z) = a • s p := by
        rw [ha, map_smul, hs, ite_eq_right (by rw [Nat.not_even_iff_odd]; exact hp.add_even even_two)]
      rw [bdry_push, hz, map_zero] at h2
      have ha0 : a = 0 := by
        have := DFunLike.congr_fun h2 (ContinuousMap.const (TopSimplex p) x₀)
        simpa [s] using this.symm
      exact ⟨0, by rw [ha, ha0, map_zero, zero_smul]⟩
  -- compare the two maps on the class of `z`
  let y : relHomology k hE (p + 1) := (relHomologyEquiv k hE (p + 1)).symm (HomologyMod.mk ⟨z, hz'⟩)
  have e : ∀ (f : C(W, W)) (hA : Set.MapsTo f (∅ : Set W) ∅)
      (hB : Set.MapsTo f (Set.univ : Set W) Set.univ),
      relHomologyEquiv k hE (p + 1) (relHomologyMapOf k f hE hE hA hB (p + 1) y) =
      ExplicitRelHomology.push k f hA hB (p + 1) (HomologyMod.mk ⟨z, hz'⟩) := by
    intro f hA hB
    refine (relHomologyEquiv_relHomologyPush k f hE hE hA hB (p + 1) y).trans ?_
    rw [LinearEquiv.apply_symm_apply]
  have h3 := (e (ContinuousMap.id W) (Set.mapsTo_empty _ _) (Set.mapsTo_univ _ _)).symm.trans
    ((congrArg (relHomologyEquiv k hE (p + 1)) (LinearMap.congr_fun key y)).trans
      (e g (Set.mapsTo_empty _ _) (Set.mapsTo_univ _ _)))
  have h4 := (Submodule.Quotient.eq _).1 h3
  obtain ⟨w, hw⟩ := hb (show push k (ContinuousMap.id W) (p + 1) z - push k g (p + 1) z ∈
    boundariesMod (chainsIn k (∅ : Set W)) (chainsIn k Set.univ) (p + 1) from h4)
  obtain ⟨w', hw'⟩ := hpz
  refine ⟨w + w', ?_⟩
  rw [map_add, hw, hw', push_id, sub_add_cancel]

/-- **A class of positive degree restricts to zero on a contractible set.** -/
theorem restrictsToZero_of_contractible (hom : HomotopyInvariance k) {W : Set X} (x₀ : W)
    (H : C(unitInterval × W, W)) (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, H (1, x) = x₀) {p : ℕ}
    (c : Cochain k X (p + 1)) (hc : coboundary c = 0) : RestrictsToZero c W := by
  classical
  let ι : C(W, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let c' : Cochain k W (p + 1) := pullCochain k ι (p + 1) c
  have hc' : coboundary c' = 0 := by
    change coboundary (pullCochain k ι (p + 1) c) = 0
    rw [← pullCochain_coboundary, hc, map_zero]
  have hker : evalCochain c' ∈ (LinearMap.ker (bdry k W p)).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro z hz
    obtain ⟨w, rfl⟩ := exists_bdry_of_contractible hom x₀ H h0 h1 p z hz
    rw [← evalCochain_coboundary, hc', map_zero, LinearMap.zero_apply]
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hker
  obtain ⟨b, hb⟩ := hker
  let b' : Cochain k W p := fun σ ↦ b (Finsupp.single σ 1)
  have hbb : evalCochain b' = b := by
    refine Finsupp.lhom_ext fun σ a ↦ ?_
    rw [evalCochain_single, mul_comm, ← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul,
      mul_one]
  have hcb : ∀ σ : C(TopSimplex (p + 1), W), c' σ = coboundary b' σ := by
    intro σ
    have h5 := evalCochain_coboundary b' (Finsupp.single σ 1)
    rw [evalCochain_single, mul_one, hbb] at h5
    have h6 := LinearMap.congr_fun hb (Finsupp.single σ 1)
    rw [evalCochain_single, mul_one] at h6
    exact h6.symm.trans h5.symm
  refine ⟨fun σ ↦ if h : ∀ t, σ t ∈ W then b' ⟨fun t ↦ ⟨σ t, h t⟩, by fun_prop⟩ else 0,
    fun σ hσ ↦ ?_⟩
  have h7 := hcb ⟨fun t ↦ ⟨σ t, hσ t⟩, by fun_prop⟩
  refine h7.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  beta_reduce
  have h8 : ∀ t, (σ.comp (simplexMap (Fin.succAbove i))) t ∈ W := fun t ↦ hσ _
  rw [dite_eq_left h8]
  rfl

end Contractible

end RecipLen
