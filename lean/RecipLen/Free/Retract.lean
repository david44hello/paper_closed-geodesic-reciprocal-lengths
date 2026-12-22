-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Textbook
public import RecipLen.FromBased

/-!
Transfer of the filling and resonance properties to a retract up to a homotopy which changes the
length by a bounded amount.
-/

@[expose] public section

open CategoryTheory
open scoped unitInterval

noncomputable section

namespace RecipLen

/-! ### Maps between subsets -/

section SetMap

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A map between subsets as a map of pairs `(S, ∅) → (T, ∅)`. -/
def setPairMap {S : Set X} {T : Set Y} (φ : C(S, T)) :
    subsetPair (Set.empty_subset S) ⟶ subsetPair (Set.empty_subset T) :=
  SSetPair.homMk
    (TopCat.toSSet.map (TopCat.ofHom ⟨fun x ↦ x.2.elim, continuous_of_const fun x ↦ x.2.elim⟩ :
      TopCat.of (∅ : Set X) ⟶ TopCat.of (∅ : Set Y)))
    (TopCat.toSSet.map (TopCat.ofHom φ : TopCat.of S ⟶ TopCat.of T))
    (by
      change TopCat.toSSet.map _ ≫ TopCat.toSSet.map (subsetIncl _) =
        TopCat.toSSet.map (subsetIncl _) ≫ TopCat.toSSet.map _
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1
      ext x
      exact x.2.elim)

theorem setPairMap_comp {S : Set X} {T : Set Y} {U : Set Z} (φ : C(S, T)) (ψ : C(T, U)) :
    setPairMap φ ≫ setPairMap ψ = setPairMap (ψ.comp φ) := by
  unfold setPairMap
  ext1
  · refine (TopCat.toSSet.map_comp _ _).symm.trans ?_
    change TopCat.toSSet.map _ = TopCat.toSSet.map _
    congr 1
  · exact (TopCat.toSSet.map_comp _ _).symm

variable (k : Type) [Field k]

/-- The map in homology of a map between subsets. -/
def setMap {S : Set X} {T : Set Y} (φ : C(S, T)) (j : ℕ) :
    relHomology k (Set.empty_subset S) j →ₗ[k] relHomology k (Set.empty_subset T) j :=
  (SSetPair.homologyMap (setPairMap φ) (ModuleCat.of k k) j).hom

theorem setMap_setMap {S : Set X} {T : Set Y} {U : Set Z} (φ : C(S, T)) (ψ : C(T, U)) (j : ℕ)
    (x : relHomology k (Set.empty_subset S) j) :
    setMap k ψ j (setMap k φ j x) = setMap k (ψ.comp φ) j x := by
  change ((SSetPair.homologyMap (setPairMap φ) (ModuleCat.of k k) j ≫
    SSetPair.homologyMap (setPairMap ψ) (ModuleCat.of k k) j).hom x) = _
  rw [← SSetPair.homologyMap_comp, setPairMap_comp]
  rfl

/-- The inclusion of subsets as a continuous map. -/
def incl {S T : Set X} (h : S ⊆ T) : C(S, T) := ⟨Set.inclusion h, continuous_inclusion h⟩

theorem relHomologyMap_eq_setMap {S T : Set X} (h : S ⊆ T) (j : ℕ) :
    relHomologyMap k (Set.empty_subset S) (Set.empty_subset T) subset_rfl h j =
      setMap k (incl h) j := by
  have e : subsetPairMap (Set.empty_subset S) (Set.empty_subset T) subset_rfl h =
      setPairMap (incl h) := by
    unfold subsetPairMap setPairMap
    ext1
    · change TopCat.toSSet.map _ = TopCat.toSSet.map _
      congr 1
      ext x
      exact x.2.elim
    · rfl
  unfold relHomologyMap setMap
  rw [e]

/-- Homotopic maps between subsets induce the same map. -/
theorem setMap_congr (hom : HomotopyInvariance k) {S : Set X} {T : Set Y} (φ ψ : C(S, T))
    (H : C(I × S, T)) (h0 : ∀ x, H (0, x) = φ x) (h1 : ∀ x, H (1, x) = ψ x) (j : ℕ) :
    setMap k φ j = setMap k ψ j := by
  let iS : C(S, (Set.univ : Set S)) := ⟨fun x ↦ ⟨x, trivial⟩, by fun_prop⟩
  let pT : C((Set.univ : Set T), T) := ⟨fun x ↦ x.1, by fun_prop⟩
  have key : ∀ χ : C(S, T), setMap k χ j = (setMap k pT j) ∘ₗ
      (relHomologyMapOf k χ (Set.empty_subset Set.univ) (Set.empty_subset Set.univ)
        (Set.mapsTo_empty _ _) (Set.mapsTo_univ _ _) j) ∘ₗ (setMap k iS j) := by
    intro χ
    have e : relHomologyMapOf k χ (Set.empty_subset Set.univ) (Set.empty_subset Set.univ)
        (Set.mapsTo_empty _ _) (Set.mapsTo_univ _ _) j =
        setMap k (⟨fun x ↦ ⟨χ x.1, trivial⟩, by fun_prop⟩ :
          C((Set.univ : Set S), (Set.univ : Set T))) j := by
      have e' : pairMapOf χ (Set.empty_subset Set.univ) (Set.empty_subset Set.univ)
          (Set.mapsTo_empty _ _) (Set.mapsTo_univ _ _) =
          setPairMap (⟨fun x ↦ ⟨χ x.1, trivial⟩, by fun_prop⟩ :
            C((Set.univ : Set S), (Set.univ : Set T))) := by
        unfold pairMapOf setPairMap
        ext1
        · change TopCat.toSSet.map _ = TopCat.toSSet.map _
          congr 1
          ext x
          exact x.2.elim
        · rfl
      unfold setMap
      rw [← e']
      rfl
    rw [e]
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, setMap_setMap]
    rfl
  rw [key φ, key ψ, hom S T φ ψ H h0 h1 (Set.empty_subset Set.univ) (Set.empty_subset Set.univ)
    (fun _ _ h ↦ h.elim) (fun _ _ _ ↦ trivial)]

end SetMap

/-! ### The transfer -/

section Transfer

variable {k : Type} [Field k] {X : Type} [TopologicalSpace X] {len : X → ℝ}

unseal setHomology setHomologyMap in
theorem filling_iff {Y : Set X} {D : ℝ} : FillingProperty k len Y D ↔
    ∀ (j : ℕ) (a : ℝ) (z : relHomology k (Set.empty_subset (below len Y a)) j),
      setMap k (incl (below_sub len Y a)) j z = 0 →
        ∀ h : below len Y a ⊆ below len Y (a + D), setMap k (incl h) j z = 0 := by
  simp only [← relHomologyMap_eq_setMap]
  exact Iff.rfl

unseal setHomology setHomologyMap in
theorem resonance_iff {Y : Set X} {χ E : ℝ} : ResonanceProperty k len Y χ E ↔
    ∀ (j : ℕ) (a : ℝ), (a < χ * j - E → setMap k (incl (below_sub len Y a)) j = 0) ∧
      (χ * j + E < a → Function.Surjective (setMap k (incl (below_sub len Y a)) j)) := by
  simp only [← relHomologyMap_eq_setMap]
  exact Iff.rfl

/-- The restriction of a map between subsets to the parts below two levels. -/
def restrictBelow {A B : Set X} (f : C(B, A)) {K : ℝ} (hf : ∀ b, len (f b) ≤ len b + K)
    {a a' : ℝ} (h : a + K ≤ a') : C(below len B a, below len A a') where
  toFun x := ⟨f ⟨x.1, x.2.1⟩, (f ⟨x.1, x.2.1⟩).2,
    ((hf ⟨x.1, x.2.1⟩).trans_lt (add_lt_add_left (show len x.1 < a from x.2.2) K)).trans_le h⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_subtype_val.comp (f.continuous.comp ?_)) _
    exact Continuous.subtype_mk continuous_subtype_val _

/-- Let `B` be a retract of `A` up to a homotopy inside `B`, and let the maps and the homotopy
raise the length by at most `K`. Then the filling and resonance properties pass from `A` to `B`
with the same slope. -/
theorem transfer (hom : HomotopyInvariance k) {A B : Set X} {K : ℝ} (hK : 0 ≤ K)
    (f : C(B, A)) (g : C(A, B)) (H : C(I × B, B)) (H0 : ∀ b, H (0, b) = g (f b))
    (H1 : ∀ b, H (1, b) = b) (hf : ∀ b, len (f b) ≤ len b + K) (hg : ∀ a, len (g a) ≤ len a + K)
    (hH : ∀ s b, len (H (s, b)) ≤ len b + K) {D χ E : ℝ} (hD : 0 ≤ D)
    (h1 : FillingProperty k len A D) (h2 : ResonanceProperty k len A χ E) :
    FillingProperty k len B (D + 2 * K) ∧ ResonanceProperty k len B χ (E + K) := by
  -- `g ∘ f` is homotopic to the identity, on `B` and between levels
  have hgf : ∀ j, setMap k (g.comp f) j = setMap k (ContinuousMap.id B) j := fun j ↦
    setMap_congr k hom _ _ H H0 H1 j
  have hlev : ∀ (j : ℕ) {a a' : ℝ} (h : a + 2 * K ≤ a') (h' : below len B a ⊆ below len B a'),
      setMap k ((restrictBelow g hg (by linarith : (a + K) + K ≤ a')).comp
        (restrictBelow f hf le_rfl)) j = setMap k (incl h') j := by
    intro j a a' h h'
    let H' : C(I × below len B a, below len B a') :=
      { toFun := fun p ↦ ⟨H (p.1, ⟨p.2.1, p.2.2.1⟩), (H (p.1, ⟨p.2.1, p.2.2.1⟩)).2,
          (hH p.1 ⟨p.2.1, p.2.2.1⟩).trans_lt (by
            have : len p.2.1 < a := p.2.2.2
            change len p.2.1 + K < a'
            linarith)⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (continuous_subtype_val.comp (H.continuous.comp ?_)) _
          exact continuous_fst.prodMk
            (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _) }
    exact setMap_congr k hom _ _ H' (fun x ↦ Subtype.ext (by
        have e := congrArg Subtype.val (H0 ⟨x.1, x.2.1⟩)
        exact e)) (fun x ↦ Subtype.ext (by
        have e := congrArg Subtype.val (H1 ⟨x.1, x.2.1⟩)
        exact e)) j
  rw [filling_iff] at h1 ⊢
  rw [resonance_iff] at h2 ⊢
  refine ⟨fun j a z hz h ↦ ?_, fun j a ↦ ⟨fun ha ↦ ?_, fun ha ξ ↦ ?_⟩⟩
  · have e1 : setMap k (incl (below_sub len A (a + K))) j
        (setMap k (restrictBelow f hf le_rfl) j z) = 0 := by
      have e := congrArg (setMap k f j) hz
      rw [map_zero, setMap_setMap] at e
      rw [setMap_setMap]
      exact e
    have e2 := h1 j (a + K) _ e1 (below_mono len subset_rfl (by linarith))
    have e3 := congrArg (setMap k (restrictBelow g hg
      (by linarith : (a + K + D) + K ≤ a + (D + 2 * K))) j) e2
    rw [map_zero, setMap_setMap, setMap_setMap] at e3
    rw [← hlev j (by linarith) h]
    exact e3
  · refine LinearMap.ext fun z ↦ ?_
    have e1 := LinearMap.congr_fun ((h2 j (a + K)).1 (by linarith))
      (setMap k (restrictBelow f hf le_rfl) j z)
    have e2 := congrArg (setMap k g j) e1
    rw [LinearMap.zero_apply, map_zero, setMap_setMap, setMap_setMap] at e2
    have e3 := LinearMap.congr_fun (hgf j) (setMap k (incl (below_sub len B a)) j z)
    rw [setMap_setMap, setMap_setMap] at e3
    exact e3.symm.trans e2
  · obtain ⟨η, hη⟩ := (h2 j (a - K)).2 (by linarith) (setMap k f j ξ)
    refine ⟨setMap k (restrictBelow g hg (by linarith : a - K + K ≤ a)) j η, ?_⟩
    have e1 := congrArg (setMap k g j) hη
    rw [setMap_setMap, setMap_setMap] at e1
    rw [setMap_setMap]
    refine Eq.trans e1 ((LinearMap.congr_fun (hgf j) ξ).trans ?_)
    have e4 := LinearMap.congr_fun (relHomologyMap_eq_setMap k (subset_refl B) j) ξ
    rw [relHomologyMap_self] at e4
    exact e4.symm

end Transfer

end RecipLen
