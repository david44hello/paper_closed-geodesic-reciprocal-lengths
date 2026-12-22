-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Cuts.Inputs

/-!
The localized double cap product: a chain is restricted to an open set, capped with two cocycles
there, and pushed forward. Well defined on small chains.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace RecipLen.Cuts

variable {k : Type} [Field k] {P : Type} [TopologicalSpace P]

/-- The inclusion of a subset. -/
def inc (E : Set P) : C(E, P) := ⟨Subtype.val, continuous_subtype_val⟩

/-- A simplex inside `E` as a simplex of `E`. -/
def codR (E : Set P) {q : ℕ} (σ : C(TopSimplex q, P)) (h : ∀ t, σ t ∈ E) : C(TopSimplex q, E) :=
  ⟨fun t ↦ ⟨σ t, h t⟩, by fun_prop⟩

open Classical in
/-- The part of a chain which lies in `E`. -/
def rho (E : Set P) (q : ℕ) : Chain k P q →ₗ[k] Chain k E q :=
  Finsupp.lsum k fun σ ↦ if h : ∀ t, σ t ∈ E then Finsupp.lsingle (codR E σ h) else 0

theorem rho_single {E : Set P} {q : ℕ} {σ : C(TopSimplex q, P)} (h : ∀ t, σ t ∈ E) (a : k) :
    rho E q (Finsupp.single σ a) = Finsupp.single (codR E σ h) a := by
  simp [rho, h]

theorem rho_single_not {E : Set P} {q : ℕ} {σ : C(TopSimplex q, P)} (h : ¬ ∀ t, σ t ∈ E) (a : k) :
    rho E q (Finsupp.single σ a) = 0 := by
  rw [rho, Finsupp.lsum_single, dif_neg h, LinearMap.zero_apply]

theorem rho_push {E : Set P} {q : ℕ} (x : Chain k E q) : rho E q (push k (inc E) q x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | single σ a =>
    rw [push_single, rho_single (fun t ↦ (σ t).2)]
    rfl

theorem push_rho {E : Set P} {q : ℕ} {z : Chain k P q} (hz : z ∈ chainsIn k E q) :
    push k (inc E) q (rho E q z) = z := by
  have := map_mem_of_chainsIn ((push k (inc E) q).comp (rho E q) - LinearMap.id) ⊥
    (fun σ hσ ↦ by
      rw [Submodule.mem_bot, LinearMap.sub_apply, LinearMap.comp_apply, rho_single hσ, push_single,
        LinearMap.id_apply]
      exact sub_self _) hz
  exact sub_eq_zero.1 this

theorem rho_mem {E S : Set P} {q : ℕ} {z : Chain k P q} (hz : z ∈ chainsIn k S q) :
    rho E q z ∈ chainsIn k (Subtype.val ⁻¹' S : Set E) q := by
  refine map_mem_of_chainsIn _ _ (fun σ hσ ↦ ?_) hz
  by_cases h : ∀ t, σ t ∈ E
  · rw [rho_single h]
    exact single_mem_chainsIn (σ := codR E σ h) (A := (Subtype.val ⁻¹' S : Set E))
      (fun t ↦ hσ t) 1
  · rw [rho_single_not h]
    exact zero_mem _

theorem push_push {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (q : ℕ) (x : Chain k X q) :
    push k g q (push k f q x) = push k (g.comp f) q x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | single σ a => simp only [push_single]; rfl

theorem push_mem_bds {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}
    {A : Set X} {A' : Set Y} (h : Set.MapsTo f A A') {q : ℕ} {x : Chain k X q}
    (hx : x ∈ bds k A q) : push k f q x ∈ bds k A' q := by
  obtain ⟨w, hw, rfl⟩ := hx
  exact ⟨push k f (q + 1) w, push_mem_chainsIn h hw, bdry_push f q w⟩

theorem bdryFrom_push {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (q : ℕ) (x : Chain k X q) : bdryFrom k Y q (push k f q x) = push k f (q - 1) (bdryFrom k X q x) := by
  cases q with
  | zero => simp [bdryFrom]
  | succ q => exact bdry_push f q x

theorem pull_rel {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {B : Set X}
    {B' : Set Y} (hB : ∀ x ∈ B, f x ∈ B') {m : ℕ} {c : Cochain k Y m}
    (hc : c ∈ relCocycles k B' m) : pullCochain k f m c ∈ relCocycles k B m :=
  pullCochain_mem_relCocycles (f := f) (B := B) (B' := B') hB hc

/-! ### The double cap -/

section Dcap

variable (E : Set P) {n m N r q : ℕ}

/-- Restrict to `E`, cap with `c₁`, then with `c₂`. -/
def dcap (h1 : n + r = N) (h2 : m + q = r) (c₁ : Cochain k E n) (c₂ : Cochain k E m) :
    Chain k P N →ₗ[k] Chain k E q :=
  ((cap h2 c₂).comp (cap h1 c₁)).comp (rho E N)

variable {E} (h1 : n + r = N) (h2 : m + q = r) {c₁ : Cochain k E n} {c₂ : Cochain k E m}

theorem dcap_apply (z : Chain k P N) :
    dcap E h1 h2 c₁ c₂ z = cap h2 c₂ (cap h1 c₁ (rho E N z)) := rfl

theorem dcap_kill₁ {W : Set P} (hc : c₁ ∈ vanishingOn k (Subtype.val ⁻¹' W : Set E) n)
    {z : Chain k P N} (hz : z ∈ chainsIn k W N) : dcap E h1 h2 c₁ c₂ z = 0 := by
  rw [dcap_apply, cap_eq_zero h1 hc (rho_mem hz), map_zero]

theorem dcap_kill₂ {T : Set P} (hc : c₂ ∈ vanishingOn k (Subtype.val ⁻¹' T : Set E) m)
    {z : Chain k P N} (hz : z ∈ chainsIn k T N) : dcap E h1 h2 c₁ c₂ z = 0 := by
  rw [dcap_apply, cap_eq_zero h2 hc (cap_mem_chainsIn h1 c₁ (rho_mem hz))]

variable (k) in
/-- The sums of chains in three sets. -/
def small3 (S W T : Set P) (q : ℕ) : Submodule k (Chain k P q) :=
  chainsIn k S q ⊔ chainsIn k W q ⊔ chainsIn k T q

theorem mem_small3 {S W T : Set P} {q : ℕ} {z : Chain k P q} : z ∈ small3 k S W T q ↔
    ∃ s ∈ chainsIn k S q, ∃ w ∈ chainsIn k W q, ∃ t ∈ chainsIn k T q, s + w + t = z := by
  simp only [small3, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨s, hs, w, hw, rfl⟩, t, ht, rfl⟩
    exact ⟨s, hs, w, hw, t, ht, rfl⟩
  · rintro ⟨s, hs, w, hw, t, ht, rfl⟩
    exact ⟨_, ⟨s, hs, w, hw, rfl⟩, t, ht, rfl⟩

variable {S W T : Set P} (hSE : S ⊆ E)
  (hc₁ : c₁ ∈ relCocycles k (Subtype.val ⁻¹' W : Set E) n)
  (hc₂ : c₂ ∈ relCocycles k (Subtype.val ⁻¹' T : Set E) m)

include hc₁ hc₂ hSE in
theorem dcap_mem {z : Chain k P N} (hz : z ∈ small3 k S W T N) :
    dcap E h1 h2 c₁ c₂ z ∈ chainsIn k (Subtype.val ⁻¹' S : Set E) q := by
  obtain ⟨s, hs, w, hw, t, ht, rfl⟩ := mem_small3.1 hz
  rw [map_add, map_add, dcap_kill₁ h1 h2 hc₁.1 hw, dcap_kill₂ h1 h2 hc₂.1 ht, add_zero, add_zero]
  exact cap_mem_chainsIn _ _ (cap_mem_chainsIn _ _ (rho_mem hs))

include hc₁ hc₂ hSE in
theorem bdry_dcap {z : Chain k P (N + 1)} (hz : z ∈ small3 k S W T (N + 1)) :
    bdry k E q (dcap E (show n + (r + 1) = N + 1 by omega) (show m + (q + 1) = r + 1 by omega)
      c₁ c₂ z) = (-1 : k) ^ (m + n) • dcap E h1 h2 c₁ c₂ (bdry k P N z) := by
  obtain ⟨s, hs, w, hw, t, ht, rfl⟩ := mem_small3.1 hz
  have hsE := chainsIn_mono (k := k) hSE _ hs
  simp only [map_add, dcap_kill₁ _ _ hc₁.1 hw, dcap_kill₂ _ _ hc₂.1 ht,
    dcap_kill₁ h1 h2 hc₁.1 (bdry_mem_chainsIn hw), dcap_kill₂ h1 h2 hc₂.1 (bdry_mem_chainsIn ht),
    add_zero]
  conv_rhs => rw [← push_rho hsE, bdry_push, dcap_apply, rho_push]
  rw [dcap_apply, bdry_cap_of_cocycle h2 c₂ hc₂.2, bdry_cap_of_cocycle h1 c₁ hc₁.2, map_smul,
    smul_smul, pow_add]

theorem small3_of_small {𝒰 : Set (Set P)} {q : ℕ}
    (h : ∀ U ∈ 𝒰, U ⊆ S ∨ U ⊆ W ∨ U ⊆ T) {z : Chain k P q} (hz : z ∈ smallChains k 𝒰 q) :
    z ∈ small3 k S W T q := by
  have : smallChains k 𝒰 q ≤ small3 k S W T q := by
    rw [smallChains, Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨σ, ⟨U, hU, hσ⟩, rfl⟩
    change Finsupp.single σ (1 : k) ∈ small3 k S W T q
    rcases h U hU with h | h | h
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left
        (single_mem_chainsIn (fun t ↦ h (hσ t)) 1))
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right
        (single_mem_chainsIn (fun t ↦ h (hσ t)) 1))
    · exact Submodule.mem_sup_right (single_mem_chainsIn (fun t ↦ h (hσ t)) 1)
  exact this hz

theorem small_of_chainsIn {𝒰 : Set (Set P)} {q : ℕ} {U : Set P} (hU : U ∈ 𝒰) {z : Chain k P q}
    (hz : z ∈ chainsIn k U q) : z ∈ smallChains k 𝒰 q := by
  have h : {σ : C(TopSimplex q, P) | ∀ t, σ t ∈ U} ⊆ {σ | ∃ U ∈ 𝒰, ∀ t, σ t ∈ U} :=
    fun _ hσ ↦ ⟨U, hU, hσ⟩
  exact Finsupp.supported_mono h hz

theorem small_of_small3 {q : ℕ} {z : Chain k P q} (hz : z ∈ small3 k S W T q) :
    z ∈ smallChains k {S, W, T} q := by
  obtain ⟨s, hs, w, hw, t, ht, rfl⟩ := mem_small3.1 hz
  exact add_mem (add_mem (small_of_chainsIn (by simp) hs) (small_of_chainsIn (by simp) hw))
    (small_of_chainsIn (by simp) ht)

variable (hsm : SmallSimplices k)

include hsm in
/-- A chain with boundary in `W` has a small representative relative to `W`; it can be chosen small
for two covers with the same `W`. -/
theorem exists_small {S W T S' T' : Set P} (hS : IsOpen S) (hW : IsOpen W) (hT : IsOpen T)
    (hS' : IsOpen S') (hT' : IsOpen T') (hcov : S ∪ W ∪ T = Set.univ)
    (hcov' : S' ∪ W ∪ T' = Set.univ) {N : ℕ} (z : Chain k P (N + 1))
    (hz : bdry k P N z ∈ chainsIn k W N) :
    ∃ z' w, z - z' = bdry k P (N + 1) w ∧ z' ∈ small3 k S W T (N + 1) ∧
      z' ∈ small3 k S' W T' (N + 1) := by
  obtain ⟨w, hw⟩ := hsm P {S ∩ S', S ∩ T', W, T ∩ S', T ∩ T'} (by
      rintro U (rfl | rfl | rfl | rfl | rfl)
      exacts [hS.inter hS', hS.inter hT', hW, hT.inter hS', hT.inter hT']) (by
      refine Set.eq_univ_of_forall fun x ↦ ?_
      have h1 : x ∈ S ∪ W ∪ T := hcov ▸ Set.mem_univ x
      have h2 : x ∈ S' ∪ W ∪ T' := hcov' ▸ Set.mem_univ x
      rcases h1 with (h1 | h1) | h1 <;> rcases h2 with (h2 | h2) | h2
      · exact ⟨S ∩ S', by simp, h1, h2⟩
      · exact ⟨W, by simp, h2⟩
      · exact ⟨S ∩ T', by simp, h1, h2⟩
      · exact ⟨W, by simp, h1⟩
      · exact ⟨W, by simp, h1⟩
      · exact ⟨W, by simp, h1⟩
      · exact ⟨T ∩ S', by simp, h1, h2⟩
      · exact ⟨W, by simp, h2⟩
      · exact ⟨T ∩ T', by simp, h1, h2⟩) N z (small_of_chainsIn (by simp) hz)
  refine ⟨_, w, sub_sub_cancel _ _, small3_of_small ?_ hw, small3_of_small ?_ hw⟩
  · rintro U (rfl | rfl | rfl | rfl | rfl)
    exacts [.inl Set.inter_subset_left, .inl Set.inter_subset_left, .inr (.inl subset_rfl),
      .inr (.inr Set.inter_subset_left), .inr (.inr Set.inter_subset_left)]
  · rintro U (rfl | rfl | rfl | rfl | rfl)
    exacts [.inl Set.inter_subset_right, .inr (.inr Set.inter_subset_right), .inr (.inl subset_rfl),
      .inl Set.inter_subset_right, .inr (.inr Set.inter_subset_right)]

include hsm hSE hc₁ hc₂ in
/-- **The double cap is well defined**: a small chain which is zero in homology relative to `W` has
a double cap which bounds inside `S`. -/
theorem dcap_wd (hS : IsOpen S) (hW : IsOpen W) (hT : IsOpen T) (hcov : S ∪ W ∪ T = Set.univ)
    {z s : Chain k P N} {w : Chain k P (N + 1)} (hz : z ∈ small3 k S W T N)
    (hs : s ∈ chainsIn k W N) (h : z = s + bdry k P N w) :
    dcap E h1 h2 c₁ c₂ z ∈ bds k (Subtype.val ⁻¹' S : Set E) q := by
  have hb : bdry k P N w ∈ smallChains k {S, W, T} N := by
    have : bdry k P N w = z - s := by rw [h, add_sub_cancel_left]
    rw [this]
    exact sub_mem (small_of_small3 hz) (small_of_chainsIn (by simp) hs)
  obtain ⟨v, hv⟩ := hsm P {S, W, T} (by rintro U (rfl | rfl | rfl) <;> assumption) (by
    rw [← hcov]; ext x; simp [or_assoc]) N w hb
  have hv' := small3_of_small (k := k) (S := S) (W := W) (T := T)
    (by rintro U (rfl | rfl | rfl) <;> simp) hv
  set w' := w - bdry k P (N + 1) v with hw'
  have e1 : bdry k P N w' = bdry k P N w := by rw [hw', map_sub, bdry_bdry, sub_zero]
  have e2 := bdry_dcap h1 h2 hSE hc₁ hc₂ hv'
  rw [h, map_add, dcap_kill₁ h1 h2 hc₁.1 hs, zero_add, ← e1]
  refine ⟨(-1 : k) ^ (m + n) • dcap E (show n + (r + 1) = N + 1 by omega)
    (show m + (q + 1) = r + 1 by omega) c₁ c₂ w',
    Submodule.smul_mem _ _ (dcap_mem _ _ hSE hc₁ hc₂ hv'), ?_⟩
  rw [map_smul, e2, smul_smul, ← mul_pow]
  simp

include hSE hc₁ hc₂ in
/-- The double cap of a small chain with boundary in `W` is a cycle. -/
theorem dcap_cyc {z : Chain k P N} (hz : z ∈ small3 k S W T N)
    (hb : bdryFrom k P N z ∈ chainsIn k W (N - 1)) :
    dcap E h1 h2 c₁ c₂ z ∈ cyc k (Subtype.val ⁻¹' S : Set E) q := by
  refine ⟨dcap_mem _ _ hSE hc₁ hc₂ hz, ?_⟩
  cases q with
  | zero => rfl
  | succ q =>
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨m + q, by omega⟩
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨n + r, by omega⟩
    have e := bdry_dcap (show n + r = N by omega) (show m + q = r by omega) hSE hc₁ hc₂ hz
    change bdry k E q _ = 0
    have hb' : bdry k P N z ∈ chainsIn k W N := hb
    rw [e, dcap_kill₁ _ _ hc₁.1 hb', smul_zero]

end Dcap

/-- Naturality of the double cap. -/
theorem dcap_natural {P' : Type} [TopologicalSpace P'] (f : C(P', P)) {E : Set P} {E' : Set P'}
    (hE : ∀ x, x ∈ E' ↔ f x ∈ E) (g : C(E', E)) (hg : ∀ x, (g x : P) = f x) {n m N r q : ℕ}
    (h1 : n + r = N) (h2 : m + q = r) (c₁ : Cochain k E n) (c₂ : Cochain k E m)
    (z : Chain k P' N) :
    dcap E h1 h2 c₁ c₂ (push k f N z) =
      push k g q (dcap E' h1 h2 (pullCochain k g n c₁) (pullCochain k g m c₂) z) := by
  have : rho E N (push k f N z) = push k g N (rho E' N z) := by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | single σ a =>
      rw [push_single]
      by_cases h : ∀ t, σ t ∈ E'
      · rw [rho_single h, rho_single (σ := f.comp σ) (fun t ↦ (hE _).1 (h t)), push_single]
        congr 1
        ext t
        exact (hg (codR E' σ h t)).symm
      · rw [rho_single_not h, rho_single_not (σ := f.comp σ)
          (fun h' ↦ h fun t ↦ (hE _).2 (h' t)), map_zero]
  rw [dcap_apply, dcap_apply, this, push_cap, push_cap]

end RecipLen.Cuts
