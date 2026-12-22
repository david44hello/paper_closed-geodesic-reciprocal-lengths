-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.LoopCross.Inputs

/-!
Inclusions of pairs which induce bijections: two out of three, direct sums, and pairs of a set and
its fixed part.
-/

@[expose] public section

open CategoryTheory

noncomputable section

namespace RecipLen

variable {k : Type} [Field k] {X : Type} [TopologicalSpace X]

/-! ### Two out of three -/

section TwoOfThree

variable {A B A' B' A'' B'' : Set X} (h : A ⊆ B) (h' : A' ⊆ B') (h'' : A'' ⊆ B'') (hA : A ⊆ A')
  (hB : B ⊆ B') (hA' : A' ⊆ A'') (hB' : B' ⊆ B'') {j : ℕ}

theorem relHomologyMap_comp_eq : (relHomologyMap k h' h'' hA' hB' j) ∘ (relHomologyMap k h h' hA hB j)
    = relHomologyMap k h h'' (hA.trans hA') (hB.trans hB') j :=
  funext fun x ↦ relHomologyMap_trans k h h' h'' hA hB hA' hB' j x

theorem bij_trans (h1 : Function.Bijective (relHomologyMap k h h' hA hB j))
    (h2 : Function.Bijective (relHomologyMap k h' h'' hA' hB' j)) :
    Function.Bijective (relHomologyMap k h h'' (hA.trans hA') (hB.trans hB') j) := by
  rw [← relHomologyMap_comp_eq h h' h'' hA hB hA' hB']; exact h2.comp h1

theorem bij_left (h2 : Function.Bijective (relHomologyMap k h' h'' hA' hB' j))
    (h3 : Function.Bijective (relHomologyMap k h h'' (hA.trans hA') (hB.trans hB') j)) :
    Function.Bijective (relHomologyMap k h h' hA hB j) := by
  rw [← relHomologyMap_comp_eq h h' h'' hA hB hA' hB'] at h3
  exact (Function.Bijective.of_comp_iff' h2 _).1 h3

theorem bij_right (h1 : Function.Bijective (relHomologyMap k h h' hA hB j))
    (h3 : Function.Bijective (relHomologyMap k h h'' (hA.trans hA') (hB.trans hB') j)) :
    Function.Bijective (relHomologyMap k h' h'' hA' hB' j) := by
  rw [← relHomologyMap_comp_eq h h' h'' hA hB hA' hB'] at h3
  exact (Function.Bijective.of_comp_iff _ h1).1 h3

/-- A commutative square of inclusions: if three sides are bijective, so is the fourth. -/
theorem bij_square {A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ : Set X} (h₁ : A₁ ⊆ B₁) (h₂ : A₂ ⊆ B₂) (h₃ : A₃ ⊆ B₃)
    (h₄ : A₄ ⊆ B₄) (a12 : A₁ ⊆ A₂) (b12 : B₁ ⊆ B₂) (a24 : A₂ ⊆ A₄) (b24 : B₂ ⊆ B₄) (a13 : A₁ ⊆ A₃)
    (b13 : B₁ ⊆ B₃) (a34 : A₃ ⊆ A₄) (b34 : B₃ ⊆ B₄)
    (e12 : Function.Bijective (relHomologyMap k h₁ h₂ a12 b12 j))
    (e24 : Function.Bijective (relHomologyMap k h₂ h₄ a24 b24 j))
    (e13 : Function.Bijective (relHomologyMap k h₁ h₃ a13 b13 j)) :
    Function.Bijective (relHomologyMap k h₃ h₄ a34 b34 j) :=
  bij_right h₁ h₃ h₄ a13 b13 a34 b34 e13 (bij_trans h₁ h₂ h₄ a12 b12 a24 b24 e12 e24)

end TwoOfThree

/-! ### Direct sums -/

section Sums

variable {ι : Type} [Fintype ι] {A C A' C' : Set X} {P P' : ι → Set X} {hAP : ∀ i, A ⊆ P i}
  {hAC : A ⊆ C} {hPC : ∀ i, P i ⊆ C} {hAP' : ∀ i, A' ⊆ P' i} {hAC' : A' ⊆ C'} {hPC' : ∀ i, P' i ⊆ C'}
  {j : ℕ}

theorem SplitsOver.map_sum (hA : A' ⊆ A) (hP : ∀ i, P' i ⊆ P i) (hC : C' ⊆ C)
    (v : ∀ i, relHomology k (hAP' i) j) :
    relHomologyMap k hAC' hAC hA hC j
        (∑ i, relHomologyMap k (hAP' i) hAC' subset_rfl (hPC' i) j (v i)) =
      ∑ i, relHomologyMap k (hAP i) hAC subset_rfl (hPC i) j
        (relHomologyMap k (hAP' i) (hAP i) hA (hP i) j (v i)) := by
  rw [_root_.map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (relHomologyMap_trans k (hAP' i) hAC' hAC subset_rfl (hPC' i) hA hC j _).trans
    (relHomologyMap_trans k (hAP' i) (hAP i) hAC hA (hP i) subset_rfl (hPC i) j _).symm

theorem SplitsOver.ext (h : SplitsOver k P hAP hAC hPC j) {v w : ∀ i, relHomology k (hAP i) j}
    (e : ∑ i, relHomologyMap k (hAP i) hAC subset_rfl (hPC i) j (v i) =
      ∑ i, relHomologyMap k (hAP i) hAC subset_rfl (hPC i) j (w i)) : v = w := by
  funext i
  have := h.1 (fun i ↦ v i - w i) (by simp only [map_sub, Finset.sum_sub_distrib, e, sub_self]) i
  exact sub_eq_zero.1 this

/-- An inclusion of split pairs which is bijective is bijective on every summand. -/
theorem SplitsOver.bijective_piece (h' : SplitsOver k P' hAP' hAC' hPC' j)
    (h : SplitsOver k P hAP hAC hPC j) (hA : A' ⊆ A) (hP : ∀ i, P' i ⊆ P i) (hC : C' ⊆ C)
    (hb : Function.Bijective (relHomologyMap k hAC' hAC hA hC j)) (i : ι) :
    Function.Bijective (relHomologyMap k (hAP' i) (hAP i) hA (hP i) j) := by
  classical
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    have h0 := h'.1 (Pi.single i x) (by
      apply hb.1
      rw [SplitsOver.map_sum (hAP := hAP) (hPC := hPC) hA hP hC, map_zero]
      refine Finset.sum_eq_zero fun i' _ ↦ ?_
      rcases eq_or_ne i' i with rfl | hne
      · rw [Pi.single_eq_same, hx, map_zero]
      · rw [Pi.single_eq_of_ne hne, map_zero, map_zero]) i
    rwa [Pi.single_eq_same] at h0
  · intro y
    obtain ⟨z, hz⟩ := hb.2 (relHomologyMap k (hAP i) hAC subset_rfl (hPC i) j y)
    obtain ⟨v, rfl⟩ := h'.2 z
    rw [SplitsOver.map_sum (hAP := hAP) (hPC := hPC) hA hP hC] at hz
    have e := h.ext (v := fun i ↦ relHomologyMap k (hAP' i) (hAP i) hA (hP i) j (v i))
      (w := Pi.single i y) (by
        rw [hz, Finset.sum_eq_single i]
        · rw [Pi.single_eq_same]
        · intro i' _ hne
          rw [Pi.single_eq_of_ne hne, map_zero]
        · exact fun hi ↦ absurd (Finset.mem_univ i) hi)
    refine ⟨v i, ?_⟩
    have := congrFun e i
    rwa [Pi.single_eq_same] at this

/-- An inclusion of split pairs which is bijective on every summand is bijective. -/
theorem SplitsOver.bijective_of_pieces (h' : SplitsOver k P' hAP' hAC' hPC' j)
    (h : SplitsOver k P hAP hAC hPC j) (hA : A' ⊆ A) (hP : ∀ i, P' i ⊆ P i) (hC : C' ⊆ C)
    (hb : ∀ i, Function.Bijective (relHomologyMap k (hAP' i) (hAP i) hA (hP i) j)) :
    Function.Bijective (relHomologyMap k hAC' hAC hA hC j) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
    obtain ⟨v, rfl⟩ := h'.2 z
    rw [SplitsOver.map_sum (hAP := hAP) (hPC := hPC) hA hP hC] at hz
    have h0 := h.1 _ hz
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [(injective_iff_map_eq_zero _).1 (hb i).1 _ (h0 i), map_zero]
  · intro y
    obtain ⟨v, rfl⟩ := h.2 y
    choose w hw using fun i ↦ (hb i).2 (v i)
    refine ⟨∑ i, relHomologyMap k (hAP' i) hAC' subset_rfl (hPC' i) j (w i), ?_⟩
    rw [SplitsOver.map_sum (hAP := hAP) (hPC := hPC) hA hP hC]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hw]

end Sums

/-! ### A set and its fixed part -/

section Four

/-- `H_{q+1}(C, A) → H_{q+1}(C, B)` is bijective when `H_{q+1}(B, A) = 0 = H_q(B, A)`. -/
theorem bijective_of_bot_degree {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C) (q : ℕ)
    (h1 : Subsingleton (relHomology k hAB (q + 1))) (h2 : Subsingleton (relHomology k hAB q)) :
    Function.Bijective (relHomologyMap k (hAB.trans hBC) hBC hAB subset_rfl (q + 1)) := by
  refine ⟨relHomologyMap_injective_of_subsingleton k hAB hBC (q + 1), ?_⟩
  obtain ⟨w, hw⟩ := triple_shortExact k hAB hBC
  have hex := hw.homology_exact₃ (q + 1) q rfl
  have hz : Limits.IsZero (relHomology k hAB q) := ModuleCat.isZero_of_subsingleton _
  have hm := hex.epi_f (hz.eq_of_tgt _ _)
  exact (ModuleCat.epi_iff_surjective _).1 hm

variable {A B A' B' : Set X} (hAB : A ⊆ B) (hAB' : A' ⊆ B') (hA : A' ⊆ A) (hB : B' ⊆ B)

/-- If the groups of `(A, A')` and `(B, B')` vanish near a degree, then `(B', A') → (B, A)` is a
bijection there. -/
theorem bijective_of_vanishing (q : ℕ) (a0 : Subsingleton (relHomology k hA q))
    (a1 : Subsingleton (relHomology k hA (q + 1))) (b1 : Subsingleton (relHomology k hB (q + 1)))
    (b2 : Subsingleton (relHomology k hB (q + 2))) :
    Function.Bijective (relHomologyMap k hAB' hAB hA hB (q + 1)) :=
  bij_trans hAB' (hAB'.trans hB) hAB subset_rfl hB hA subset_rfl
    (bijective_of_top hAB' hB (q + 1) b1 b2) (bijective_of_bot_degree hA hAB q a1 a0)

/-- Conversely, the vanishing for `(A, A')` and the bijection give the vanishing for `(B, B')`. -/
theorem vanishing_of_bijective (q : ℕ) (a1 : Subsingleton (relHomology k hA (q + 1)))
    (b0 : Function.Bijective (relHomologyMap k hAB' hAB hA hB q))
    (b1 : Function.Bijective (relHomologyMap k hAB' hAB hA hB (q + 1))) :
    Subsingleton (relHomology k hB (q + 1)) := by
  have c0 : Function.Injective (relHomologyMap k hAB' (hAB'.trans hB) subset_rfl hB q) := by
    have h := b0.1
    rw [← relHomologyMap_comp_eq hAB' (hAB'.trans hB) hAB subset_rfl hB hA subset_rfl] at h
    exact h.of_comp
  have c1 : Function.Surjective (relHomologyMap k hAB' (hAB'.trans hB) subset_rfl hB (q + 1)) := by
    have h := b1.2
    rw [← relHomologyMap_comp_eq hAB' (hAB'.trans hB) hAB subset_rfl hB hA subset_rfl] at h
    intro y
    obtain ⟨x, hx⟩ := h (relHomologyMap k (hAB'.trans hB) hAB hA subset_rfl (q + 1) y)
    exact ⟨x, relHomologyMap_injective_of_subsingleton k hA hAB (q + 1) hx⟩
  obtain ⟨w, hw⟩ := triple_shortExact k hAB' hB
  have hex1 := (ShortComplex.moduleCat_exact_iff _).1 (hw.homology_exact₁ (q + 1) q rfl)
  have hex3 := (ShortComplex.moduleCat_exact_iff _).1 (hw.homology_exact₃ (q + 1) q rfl)
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  have hd : ((hw.δ (q + 1) q rfl).hom x) = 0 := by
    apply c0
    rw [map_zero]
    have := hw.δ_comp (q + 1) q rfl
    exact congrArg (fun f ↦ f.hom x) this
  obtain ⟨y, hy⟩ := hex3 x hd
  obtain ⟨u, rfl⟩ := c1 y
  rw [← hy]
  exact LinearMap.mem_ker.1 ((relHomology_triple_exact k hAB' hB (q + 1)).le ⟨u, rfl⟩)

end Four

end RecipLen
