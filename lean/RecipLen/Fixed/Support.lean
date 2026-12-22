-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Fixed.Algebra
public import RecipLen.Chains
public import RecipLen.Textbook

/-!
Compact supports of singular homology seen on the levels of a continuous function, and the map in
homology given by a continuous map between subsets of two spaces.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped unitInterval Simplicial

noncomputable section

namespace RecipLen

namespace Fixed

variable {k : Type} [Field k] {X : Type} [TopologicalSpace X] {len : X → ℝ}

/-- A singular chain meets only bounded levels. -/
theorem chain_level (hlen : ∀ a : ℝ, IsOpen {x | len x < a}) {Y : Set X} {q : ℕ} {z : Chain k X q}
    (hz : z ∈ chainsIn k Y q) : ∃ c : ℝ, 0 ≤ c ∧ ∀ b, c ≤ b → z ∈ chainsIn k (below len Y b) q := by
  classical
  have hτ : ∀ τ : C(TopSimplex q, X), ∃ c : ℝ, 0 ≤ c ∧ ∀ t, len (τ t) < c := by
    intro τ
    have hc : IsCompact (Set.range τ) := isCompact_range τ.continuous
    obtain ⟨m, hm⟩ := hc.elim_directed_cover (fun m : ℕ ↦ {x | len x < m}) (fun m ↦ hlen m)
      (fun x _ ↦ Set.mem_iUnion.2 (exists_nat_gt (len x)))
      (directed_of_isDirected_le fun a b hab x (hx : len x < a) ↦
        lt_of_lt_of_le hx (by exact_mod_cast hab))
    exact ⟨m, Nat.cast_nonneg m, fun t ↦ hm ⟨t, rfl⟩⟩
  choose c hc hc' using hτ
  refine ⟨∑ τ ∈ z.support, c τ, Finset.sum_nonneg fun τ _ ↦ hc τ, fun b hb ↦ ?_⟩
  have h1 : z = ∑ τ ∈ z.support, Finsupp.single τ (z τ) := (Finsupp.sum_single z).symm
  have h2 : ∀ τ ∈ z.support, ∀ t, τ t ∈ Y := by
    intro τ hτ
    exact (Finsupp.mem_supported k z).1 hz hτ
  rw [h1]
  refine Submodule.sum_mem _ fun τ hτ ↦ ?_
  have h3 : ∀ t, τ t ∈ below len Y b := fun t ↦
    ⟨h2 τ hτ t, lt_of_lt_of_le (hc' τ t) ((Finset.single_le_sum (f := c) (fun τ _ ↦ hc τ) hτ).trans hb)⟩
  exact single_mem_chainsIn h3 _

attribute [local semireducible] setHomology setHomologyMap in
theorem levelSupport (hlen : ∀ a : ℝ, IsOpen {x | len x < a}) : LevelSupport k len := by
  refine ⟨fun Y j z ↦ ?_, fun Y j a z hz ↦ ?_⟩
  · unfold setHomologyMap
    unfold setHomology at z ⊢
    obtain ⟨u, hu⟩ := HomologyMod.mk_surjective (relHomologyEquiv k (Set.empty_subset Y) j z)
    obtain ⟨c, hc, h⟩ := chain_level hlen u.2.1
    let u' : cyclesMod (chainsIn k (∅ : Set X)) (chainsIn k (below len Y c)) j :=
      ⟨u.1, h c le_rfl, u.2.2⟩
    refine ⟨c, hc, (relHomologyEquiv k (Set.empty_subset _) j).symm (HomologyMod.mk u'), ?_⟩
    apply (relHomologyEquiv k (Set.empty_subset Y) j).injective
    rw [relHomologyEquiv_relHomologyMap, LinearEquiv.apply_symm_apply, ← hu]
    exact congrArg HomologyMod.mk (Subtype.ext (push_id j u.1))
  · have hz' : relHomologyMap k (Set.empty_subset _) (Set.empty_subset Y) subset_rfl
        (below_sub len Y a) j z = 0 := hz
    clear hz
    obtain ⟨u, hu⟩ := HomologyMod.mk_surjective (relHomologyEquiv k (Set.empty_subset _) j z)
    have h1 := (relHomologyEquiv_relHomologyMap k (Set.empty_subset _) (Set.empty_subset Y)
      subset_rfl (below_sub len Y a) j z).symm.trans
      ((congrArg (relHomologyEquiv k (Set.empty_subset Y) j) hz').trans (map_zero _))
    rw [← hu] at h1
    have h2 : (push k (ContinuousMap.id X) j u.1) ∈
        boundariesMod (chainsIn k (∅ : Set X)) (chainsIn k Y) j := HomologyMod.mk_eq_zero.1 h1
    rw [push_id] at h2
    obtain ⟨s, hs, w, hw, e⟩ := mem_boundariesMod.1 h2
    obtain ⟨c, hc, h⟩ := chain_level hlen hw
    refine ⟨max a c, le_max_of_le_right hc, le_max_left _ _, fun hsub ↦ ?_⟩
    apply (relHomologyEquiv k (Set.empty_subset _) j).injective
    refine (relHomologyEquiv_relHomologyMap k (Set.empty_subset _) (Set.empty_subset _)
      subset_rfl hsub j z).trans ?_
    refine Eq.trans ?_ (map_zero (relHomologyEquiv k (Set.empty_subset _) j)).symm
    rw [← hu]
    refine HomologyMod.mk_eq_zero.2 ?_
    change push k (ContinuousMap.id X) j u.1 ∈ _
    rw [push_id]
    exact mem_boundariesMod.2 ⟨s, hs, w, h _ (le_max_right _ _), e⟩

/-! ### Maps between subsets -/

section Maps

attribute [local semireducible] setHomology setHomologyMap

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

/-- The map of pairs given by a continuous map between subsets. -/
def spair {A : Set X} {B : Set Y} (f : C(A, B)) :
    subsetPair (Set.empty_subset A) ⟶ subsetPair (Set.empty_subset B) :=
  SSetPair.homMk
    (TopCat.toSSet.map (TopCat.ofHom ⟨fun x : (∅ : Set X) ↦ (x.2.elim : (∅ : Set Y)),
      continuous_of_discreteTopology⟩ : TopCat.of (∅ : Set X) ⟶ TopCat.of (∅ : Set Y)))
    (TopCat.toSSet.map (TopCat.ofHom f : TopCat.of A ⟶ TopCat.of B))
    (by
      change TopCat.toSSet.map _ ≫ TopCat.toSSet.map (subsetIncl _) =
        TopCat.toSSet.map (subsetIncl _) ≫ TopCat.toSSet.map _
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1
      ext x
      exact x.2.elim)

variable (k) in
/-- The map in homology given by a continuous map between subsets. -/
def hmap {A : Set X} {B : Set Y} (f : C(A, B)) (j : ℕ) :
    setHomology k A j →ₗ[k] setHomology k B j :=
  (SSetPair.homologyMap (spair f) (ModuleCat.of k k) j).hom

theorem empty_hom_ext {A : Set X} {B : Set Y} (f g : TopCat.of (∅ : Set X) ⟶ TopCat.of (∅ : Set Y)) :
    f = g := by
  ext x
  exact x.2.elim

theorem hmap_comp {A : Set X} {B : Set Y} {C : Set Z} (g : C(B, C)) (f : C(A, B)) (j : ℕ)
    (z : setHomology k A j) : hmap k g j (hmap k f j z) = hmap k (g.comp f) j z := by
  have e : spair (g.comp f) = spair f ≫ spair g := by
    unfold spair
    ext1
    · change TopCat.toSSet.map _ = TopCat.toSSet.map _ ≫ TopCat.toSSet.map _
      rw [← Functor.map_comp]
      exact congrArg _ (by ext x; exact x.2.elim)
    · exact TopCat.toSSet.map_comp _ _
  unfold hmap
  rw [e, SSetPair.homologyMap_comp]
  rfl

theorem hmap_incl {A B : Set X} (h : A ⊆ B) (j : ℕ) (z : setHomology k A j) :
    hmap k ⟨Set.inclusion h, continuous_inclusion h⟩ j z = setHomologyMap k h j z := by
  have e : spair ⟨Set.inclusion h, continuous_inclusion h⟩ =
      subsetPairMap (Set.empty_subset A) (Set.empty_subset B) subset_rfl h := by
    unfold spair subsetPairMap
    ext1
    · exact congrArg (fun f ↦ TopCat.toSSet.map f) (by ext x; exact x.2.elim)
    · rfl
  unfold hmap setHomologyMap relHomologyMap
  rw [e]

/-- Homotopic maps between subsets agree in homology. -/
theorem hmap_homotopy (hom : HomotopyInvariance k) {A : Set X} {B : Set Y} (f g : C(A, B))
    (Φ : C(I × A, B)) (h0 : ∀ x, Φ (0, x) = f x) (h1 : ∀ x, Φ (1, x) = g x) (j : ℕ)
    (z : setHomology k A j) : hmap k f j z = hmap k g j z := by
  let iA : C(A, (Set.univ : Set A)) := ⟨fun x ↦ ⟨x, trivial⟩, by fun_prop⟩
  let pB : C((Set.univ : Set B), B) := ⟨fun x ↦ x.1, by fun_prop⟩
  let up : C(A, B) → C((Set.univ : Set A), (Set.univ : Set B)) := fun f ↦
    ⟨fun x ↦ ⟨f x.1, trivial⟩, by fun_prop⟩
  have key : ∀ f : C(A, B), hmap k f j z = hmap k pB j (hmap k (up f) j (hmap k iA j z)) := by
    intro f
    rw [hmap_comp, hmap_comp]
    rfl
  have hup : ∀ f : C(A, B), hmap k (up f) j = relHomologyMapOf k f (Set.empty_subset Set.univ)
      (Set.empty_subset Set.univ) (fun x hx ↦ hx.elim) (fun x _ ↦ Set.mem_univ _) j := by
    intro f
    have e : spair (up f) = SSetPair.homMk
      (TopCat.toSSet.map (TopCat.ofHom ⟨Set.MapsTo.restrict f (∅ : Set A) (∅ : Set B)
        (fun x hx ↦ hx.elim), f.continuous.restrict (fun x hx ↦ hx.elim)⟩ :
        TopCat.of (∅ : Set A) ⟶ TopCat.of (∅ : Set B)))
      (TopCat.toSSet.map (TopCat.ofHom ⟨Set.MapsTo.restrict f Set.univ Set.univ
        (Set.mapsTo_univ _ _), f.continuous.restrict (Set.mapsTo_univ _ _)⟩ :
        TopCat.of (Set.univ : Set A) ⟶ TopCat.of (Set.univ : Set B)))
      (by
        change TopCat.toSSet.map _ ≫ TopCat.toSSet.map (subsetIncl _) =
          TopCat.toSSet.map (subsetIncl _) ≫ TopCat.toSSet.map _
        rw [← Functor.map_comp, ← Functor.map_comp]
        rfl) := by
      unfold spair
      ext1
      · exact congrArg (fun f ↦ TopCat.toSSet.map f) (by ext x; exact x.2.elim)
      · rfl
    unfold hmap relHomologyMapOf
    rw [e]
  rw [key f, key g, hup f, hup g]
  rw [hom A B f g Φ h0 h1 (Set.empty_subset Set.univ) (Set.empty_subset Set.univ)
    (fun _ x hx ↦ hx.elim) (fun _ x _ ↦ Set.mem_univ _) (fun x hx ↦ hx.elim)
    (fun x _ ↦ Set.mem_univ _) (fun x hx ↦ hx.elim) (fun x _ ↦ Set.mem_univ _) j]

end Maps

/-! ### Total functions which are continuous on a subset -/

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

/-- `f` is continuous on `D` and maps `D` into `R`. -/
def Ok (f : X → Y) (D : Set X) (R : Set Y) : Prop := ContinuousOn f D ∧ Set.MapsTo f D R

variable (k) in
/-- The map in homology given by a function which is continuous on `D` and maps `D` into `R`. -/
def hm (f : X → Y) {D : Set X} {R : Set Y} (h : Ok f D R) (j : ℕ) :
    setHomology k D j →ₗ[k] setHomology k R j :=
  hmap k ⟨h.2.restrict f D R, h.1.mapsToRestrict h.2⟩ j

theorem Ok.comp {g : Y → Z} {f : X → Y} {D : Set X} {R : Set Y} {S : Set Z} (hg : Ok g R S)
    (hf : Ok f D R) : Ok (fun x ↦ g (f x)) D S :=
  ⟨hg.1.comp hf.1 hf.2, fun _ hx ↦ hg.2 (hf.2 hx)⟩

theorem hm_comp {g : Y → Z} {f : X → Y} {D : Set X} {R : Set Y} {S : Set Z} (hg : Ok g R S)
    (hf : Ok f D R) (j : ℕ) (z : setHomology k D j) :
    hm k g hg j (hm k f hf j z) = hm k _ (hg.comp hf) j z := hmap_comp _ _ j z

theorem ok_incl {D R : Set X} (h : D ⊆ R) : Ok (fun x ↦ x) D R := ⟨continuousOn_id, h⟩

theorem hm_incl {D R : Set X} (h : D ⊆ R) (h' : Ok (fun x ↦ x) D R) (j : ℕ)
    (z : setHomology k D j) : hm k _ h' j z = setHomologyMap k h j z := hmap_incl h j z

theorem Ok.mono {f : X → Y} {D D' : Set X} {R R' : Set Y} (h : Ok f D' R) (hD : D ⊆ D')
    (hR : R ⊆ R') : Ok f D R' := ⟨h.1.mono hD, fun _ hx ↦ hR (h.2 (hD hx))⟩

theorem hm_left {f : X → Y} {D D' : Set X} {R : Set Y} (h : Ok f D' R) (hD : D ⊆ D')
    (h' : Ok f D R) (j : ℕ) (z : setHomology k D j) :
    hm k f h j (setHomologyMap k hD j z) = hm k f h' j z := by
  rw [← hm_incl hD (ok_incl hD), hm_comp]

theorem hm_right {f : X → Y} {D : Set X} {R R' : Set Y} (h : Ok f D R) (hR : R ⊆ R')
    (h' : Ok f D R') (j : ℕ) (z : setHomology k D j) :
    setHomologyMap k hR j (hm k f h j z) = hm k f h' j z := by
  rw [← hm_incl hR (ok_incl hR), hm_comp]

theorem hm_congr {f g : X → Y} {D : Set X} {R : Set Y} (hf : Ok f D R) (hg : Ok g D R)
    (h : ∀ x ∈ D, f x = g x) (j : ℕ) (z : setHomology k D j) : hm k f hf j z = hm k g hg j z := by
  unfold hm
  congr 2
  ext x
  exact congrArg _ (Subtype.ext (h x x.2))

variable (k) in
/-- `f` and `g` give the same map from the homology of `D` to the homology of `R`. -/
def HomEq (f g : X → Y) (D : Set X) (R : Set Y) : Prop :=
  ∃ (hf : Ok f D R) (hg : Ok g D R), ∀ (j : ℕ) (z : setHomology k D j), hm k f hf j z = hm k g hg j z

theorem HomEq.trans {f g h : X → Y} {D : Set X} {R : Set Y} (h1 : HomEq k f g D R)
    (h2 : HomEq k g h D R) : HomEq k f h D R := by
  obtain ⟨hf, hg, e⟩ := h1
  obtain ⟨hg', hh, e'⟩ := h2
  exact ⟨hf, hh, fun j z ↦ (e j z).trans (e' j z)⟩

theorem HomEq.symm {f g : X → Y} {D : Set X} {R : Set Y} (h1 : HomEq k f g D R) :
    HomEq k g f D R := by
  obtain ⟨hf, hg, e⟩ := h1
  exact ⟨hg, hf, fun j z ↦ (e j z).symm⟩

theorem HomEq.of_eq {f g : X → Y} {D : Set X} {R : Set Y} (hf : Ok f D R)
    (h : ∀ x ∈ D, f x = g x) : HomEq k f g D R := by
  have hg : Ok g D R := ⟨hf.1.congr fun x hx ↦ (h x hx).symm, fun x hx ↦ h x hx ▸ hf.2 hx⟩
  exact ⟨hf, hg, hm_congr hf hg h⟩

/-- A homotopy on `D` with values in `R`. -/
theorem HomEq.of_homotopy (hom : HomotopyInvariance k) {D : Set X} {R : Set Y} (Φ : I → X → Y)
    (hc : ContinuousOn (fun p : I × X ↦ Φ p.1 p.2) (Set.univ ×ˢ D))
    (hR : ∀ s, ∀ x ∈ D, Φ s x ∈ R) : HomEq k (Φ 0) (Φ 1) D R := by
  have hs : ∀ s, Ok (Φ s) D R := fun s ↦
    ⟨hc.comp (f := fun x ↦ (s, x)) (by fun_prop) fun x hx ↦ ⟨trivial, hx⟩, hR s⟩
  refine ⟨hs 0, hs 1, fun j z ↦ hmap_homotopy hom _ _ ⟨fun p ↦ ⟨Φ p.1 p.2.1, hR _ _ p.2.2⟩, ?_⟩
    (fun _ ↦ rfl) (fun _ ↦ rfl) j z⟩
  refine Continuous.subtype_mk ?_ _
  exact hc.comp_continuous (f := fun p : I × D ↦ (p.1, p.2.1)) (by fun_prop)
    fun p ↦ ⟨trivial, p.2.2⟩

end Fixed

end RecipLen
