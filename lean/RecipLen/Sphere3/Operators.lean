-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Sphere3.Inputs
public import RecipLen.MultiplyConn
public import RecipLen.Evaluate
public import RecipLen.LoopCross.Base

/-!
The reflection calculus of the real free loop space: the characteristic classes and their exact
sequences as textbook inputs for all spaces with an action of O(2), and the construction of the
operators, of the connecting maps and of the normalized restriction from them.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RecipLen

/-! ### The connecting map of a triple and continuous maps -/

/-- **The connecting map is natural for continuous maps of triples.** -/
theorem tripleConn_mapOf {k : Type} [Field k] {X X' : Type} [TopologicalSpace X]
    [TopologicalSpace X'] (f : C(X, X')) {A B C : Set X} {A' B' C' : Set X'} (hAB : A ⊆ B)
    (hBC : B ⊆ C) (hAB' : A' ⊆ B') (hBC' : B' ⊆ C') (hA : Set.MapsTo f A A')
    (hB : Set.MapsTo f B B') (hC : Set.MapsTo f C C') (j : ℕ) (x : relHomology k hBC (j + 1)) :
    relHomologyMapOf k f hAB hAB' hA hB j (tripleConn k hAB hBC j x) =
      tripleConn k hAB' hBC' j (relHomologyMapOf k f hBC hBC' hB hC (j + 1) x) := by
  obtain ⟨u, rfl⟩ := (relHomologyEquiv k hBC (j + 1)).symm.surjective x
  obtain ⟨z, rfl⟩ := HomologyMod.mk_surjective u
  apply (relHomologyEquiv k hAB' j).injective
  have e : ∀ {A B : Set X} {A' B' : Set X'} (h : A ⊆ B) (h' : A' ⊆ B') (hA : Set.MapsTo f A A')
      (hB : Set.MapsTo f B B') (i : ℕ) (y : relHomology k h i),
      relHomologyEquiv k h' i (relHomologyMapOf k f h h' hA hB i y) =
        ExplicitRelHomology.push k f hA hB i (relHomologyEquiv k h i y) :=
    fun h h' hA hB i y ↦ relHomologyEquiv_relHomologyPush k f h h' hA hB i y
  have hz : push k f (j + 1) z.1 ∈ cyclesMod (chainsIn k B') (chainsIn k C') (j + 1) :=
    mem_cyclesMod_succ.2 ⟨push_mem_chainsIn hC z.2.1, by
      rw [bdry_push]; exact push_mem_chainsIn hB (mem_cyclesMod_succ.1 z.2).2⟩
  have e1 : relHomologyMapOf k f hBC hBC' hB hC (j + 1)
      ((relHomologyEquiv k hBC (j + 1)).symm (HomologyMod.mk z)) =
      (relHomologyEquiv k hBC' (j + 1)).symm (HomologyMod.mk ⟨push k f (j + 1) z.1, hz⟩) := by
    rw [LinearEquiv.eq_symm_apply, e, LinearEquiv.apply_symm_apply]
    rfl
  rw [e, relHomologyEquiv_tripleConn, e1, relHomologyEquiv_tripleConn]
  exact congrArg HomologyMod.mk (Subtype.ext (bdry_push f j z.1).symm)

/-! ### Two multiplications commute -/

/-- The product of cochains, front face times back face, in any degree `n = p + q`. -/
def cupTo {k : Type} [Field k] {X : Type} [TopologicalSpace X] {p q n : ℕ} (h : p + q = n)
    (c : Cochain k X p) (c' : Cochain k X q) : Cochain k X n :=
  fun σ ↦ c (σ.comp (simplexMap (frontMap h))) * c' (σ.comp (simplexMap (backMap h)))

/-- Textbook input [Hatcher, Algebraic Topology, Theorem 3.11 in the numbering of the 2015 reprint and
of the online version]: the cup product is graded commutative. On cocycles `c`, `c'` of degrees
`p`, `q`: the cocycles `c ⌣ c'` and
`(-1)^(p q) c' ⌣ c` differ by a coboundary. For every space. -/
def CupCommutes (k : Type) [Field k] : Prop :=
  ∀ (X : Type) [TopologicalSpace X] {p q n : ℕ} (h : p + q = n + 1) (c : Cochain k X p)
    (c' : Cochain k X q), coboundary c = 0 → coboundary c' = 0 → ∃ b : Cochain k X n,
      cupTo h c c' = (-1 : k) ^ (p * q) • cupTo (show q + p = n + 1 by omega) c' c + coboundary b

theorem cap_cap_to {k : Type} [Field k] {X : Type} [TopologicalSpace X] {p q r s n N : ℕ}
    (h' : p + r = n) (h : q + s = r) (hN : p + q = N) (h'' : N + s = n) (c' : Cochain k X p)
    (c : Cochain k X q) (z : Chain k X n) :
    cap h c (cap h' c' z) = cap h'' (cupTo hN c' c) z := by
  subst hN
  exact cap_cap h' h c' c z

/-- Classes of degree one and three commute on the explicit homology of a pair, over `𝔽₂`. -/
theorem capClass_comm (comm : CupCommutes (ZMod 2)) {X : Type} [TopologicalSpace X] {A B : Set X}
    (x : CochainCohomology (ZMod 2) (∅ : Set X) 1) (y : CochainCohomology (ZMod 2) (∅ : Set X) 3)
    {j i i' n : ℕ} (h1 : 1 + i = n) (h2 : 3 + j = i) (h3 : 3 + i' = n) (h4 : 1 + j = i')
    (u : ExplicitRelHomology (ZMod 2) A B n) :
    capClass h2 y (capClass h1 x u) = capClass h4 x (capClass h3 y u) := by
  obtain ⟨c, rfl⟩ := CochainCohomology.mk_surjective x
  obtain ⟨c', rfl⟩ := CochainCohomology.mk_surjective y
  obtain ⟨z, rfl⟩ := HomologyMod.mk_surjective u
  rw [capClass_mk, capClass_mk, capClass_mk, capClass_mk]
  refine (Submodule.Quotient.eq _).2 ?_
  change cap h2 c'.1 (cap h1 c.1 z.1) - cap h4 c.1 (cap h3 c'.1 z.1) ∈
    boundariesMod (chainsIn (ZMod 2) A) (chainsIn (ZMod 2) B) j
  obtain ⟨b, hb⟩ := comm X (p := 1) (q := 3) (n := 3) rfl c.1 c'.1 c.2.2 c'.2.2
  have h5 : 3 + 1 + j = n := by omega
  rw [cap_cap_to (N := 3 + 1) h1 h2 rfl h5, cap_cap_to (N := 3 + 1) h3 h4 rfl h5, hb,
    show ((-1 : ZMod 2) ^ (1 * 3)) = 1 by decide, one_smul, map_add, LinearMap.add_apply,
    add_sub_cancel_left]
  exact RestrictsToZero.cap_mem (W := Set.univ) ⟨b, fun _ _ ↦ rfl⟩ h5 (Set.subset_univ B) z.2

set_option maxRecDepth 8000 in
/-- Multiplications by classes of degree one and three commute, over `𝔽₂`. -/
theorem mulClass_comm (comm : CupCommutes (ZMod 2)) {X : Type} [TopologicalSpace X] {A B : Set X}
    (x : CochainCohomology (ZMod 2) (∅ : Set X) 1) (y : CochainCohomology (ZMod 2) (∅ : Set X) 3)
    (h : A ⊆ B) (j : ℕ) (u : relCohomology (ZMod 2) h j) :
    mulClass y h (j + 1) (mulClass x h j u) = mulClass x h (j + 3) (mulClass y h j u) := by
  have key : ∀ (n : ℕ) (e1 : j + 1 + 3 = n) (e2 : j + 3 + 1 = n) (z : relHomology (ZMod 2) h n),
      mulClass y h (j + 1) (mulClass x h j u) (e1 ▸ z) =
        mulClass x h (j + 3) (mulClass y h j u) (e2 ▸ z) := by
    intro n e1 e2 z
    rw [mulClass_apply, mulClass_apply, mulClass_apply, mulClass_apply]
    refine congrArg u ((relHomologyEquiv (ZMod 2) h j).injective ?_)
    simp only [capHom, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    have t' : ∀ (m r i : ℕ) (e : i = n) (hm : m + r = i) (hm' : m + r = n)
        (c : CochainCohomology (ZMod 2) (∅ : Set X) m),
        capClass hm c (relHomologyEquiv (ZMod 2) h i (e ▸ z)) =
          capClass hm' c (relHomologyEquiv (ZMod 2) h n z) := by rintro m r i rfl hm hm' c; rfl
    rw [t' 3 (j + 1) _ e1 _ (by omega), t' 1 (j + 3) _ e2 _ (by omega)]
    exact (capClass_comm comm x y _ _ _ _ _).symm
  exact LinearMap.ext fun z ↦ key (j + 1 + 3) rfl rfl z

/-! ### The operators of a class of the classifying space -/

section Operators

variable {Y Z : Type} [TopologicalSpace Y] [MulAction circleIsometries Y] [TopologicalSpace Z]
  [MulAction circleIsometries Z]

/-- The classes of degree `m` of the classifying space `BH = (pt)_H`, with coefficients `𝔽₂`. -/
abbrev PointClass (H : Subgroup circleIsometries) (m : ℕ) : Type :=
  CochainCohomology (ZMod 2) (∅ : Set (Borel H PUnit)) m

/-- The map `Y_H → (pt)_H`. -/
def toPoint (H : Subgroup circleIsometries) (Y : Type) [TopologicalSpace Y]
    [MulAction circleIsometries Y] : C(Borel H Y, Borel H PUnit) :=
  Borel.map H (ContinuousMap.const Y PUnit.unit) fun _ _ _ ↦ rfl

/-- The pullback of a class of `BH` to `Y_H`. -/
def charClass (H : Subgroup circleIsometries) (Y : Type) [TopologicalSpace Y]
    [MulAction circleIsometries Y] {m : ℕ} (x : PointClass H m) :
    CochainCohomology (ZMod 2) (∅ : Set (Borel H Y)) m :=
  CochainCohomology.pull (ZMod 2) (Set.mapsTo_empty (toPoint H Y) ∅) m x

/-- Multiplication by a class of `BH` on the Borel groups of the pairs of invariant subsets. -/
def charMul (H : Subgroup circleIsometries) {m : ℕ} (x : PointClass H m) {a b : InvSet Y}
    (h : a ≤ b) (j : ℕ) :
    (borelCoh (ZMod 2) Y H).H h j →ₗ[ZMod 2] (borelCoh (ZMod 2) Y H).H h (j + m) :=
  mulClass (charClass H Y x) (Borel.above_mono H h) j

/-- Restriction to a subgroup. -/
def groupRes {H H' : Subgroup circleIsometries} (hH : H ≤ H') {a b : InvSet Y} (h : a ≤ b)
    (j : ℕ) : (borelCoh (ZMod 2) Y H').H h j →ₗ[ZMod 2] (borelCoh (ZMod 2) Y H).H h j :=
  borelRestrict (ZMod 2) h hH j

theorem charMul_res (H : Subgroup circleIsometries) {m : ℕ} (x : PointClass H m)
    {a b a' b' : InvSet Y} (h : a ≤ b) (h' : a' ≤ b') (ha : a ≤ a') (hb : b ≤ b') (j : ℕ)
    (u : (borelCoh (ZMod 2) Y H).H h' j) :
    charMul H x h j ((borelCoh (ZMod 2) Y H).res h h' ha hb j u) =
      (borelCoh (ZMod 2) Y H).res h h' ha hb (j + m) (charMul H x h' j u) :=
  mulClass_res _ _ _ _ _ _ _

/-- Over `𝔽₂` the multiplication by a class of degree one commutes with the connecting maps. -/
theorem charMul_δ (H : Subgroup circleIsometries) (x : PointClass H 1) {a b c : InvSet Y}
    (h : a ≤ b) (h' : b ≤ c) (j : ℕ) (u : (borelCoh (ZMod 2) Y H).H h j) :
    charMul H x h' (j + 1) ((borelCoh (ZMod 2) Y H).δ h h' j u) =
      (borelCoh (ZMod 2) Y H).δ h h' (j + 1) (charMul H x h j u) := by
  refine LinearMap.ext fun y ↦ ?_
  let u' : relCohomology (ZMod 2) (Borel.above_mono H h) j := u
  have e := congrArg u' (tripleConn_capHom_one (Borel.above_mono H h) (Borel.above_mono H h') j
    (charClass H Y x) y)
  refine e.trans ?_
  rw [map_neg, ZMod.neg_eq_self_mod_two]
  rfl

theorem groupRes_res {H H' : Subgroup circleIsometries} (hH : H ≤ H')
    {a b a' b' : InvSet Y} (h : a ≤ b) (h' : a' ≤ b') (ha : a ≤ a') (hb : b ≤ b') (j : ℕ)
    (x : (borelCoh (ZMod 2) Y H').H h' j) :
    groupRes hH h j ((borelCoh (ZMod 2) Y H').res h h' ha hb j x) =
      (borelCoh (ZMod 2) Y H).res h h' ha hb j (groupRes hH h' j x) :=
  borelRestrict_res hH h h' ha hb j x

end Operators

/-! ### The textbook inputs -/

/-- The rotations act continuously, in the parameter and the point together. Together with
`ContinuousConstSMul` for the reversal this says that `O(2)` acts continuously on `Y`. -/
def ContinuousRotation (Y : Type) [TopologicalSpace Y] [MulAction circleIsometries Y] : Prop :=
  Continuous fun p : ParamCircle × Y ↦ rot p.1 • p.2

/-- Textbook input [Milnor-Stasheff, Characteristic Classes, Corollary 12.3], in the notation of
[CROSS, (4.4), (4.5)]: **the Gysin sequence of a double covering**. For `H` of index two in `H'` the
projection `Y_H → Y_{H'}` is a double covering, with the class `x`, the character of `H'` with
kernel `H`. The sequence
`0 → H_{H'}^0 → H_H^0 → H_{H'}^0 → ⋯ → H_{H'}^j → H_{H'}^(j+1) → H_H^(j+1) → H_{H'}^(j+1) → ⋯`
of multiplication by `x`, restriction, and transfer `t` is exact, for every space with an action by
homeomorphisms and every pair of invariant subsets. The book states it for the total space; for
pairs it is the long exact sequence of the transfer sequence
`0 → C_*(Y_{H'}) → C_*(Y_H) → C_*(Y_{H'}) → 0`, which restricts to the parts over `a` and `b`. -/
def DoubleCoverSequence {H H' : Subgroup circleIsometries} (hH : H ≤ H') (x : PointClass H' 1) :
    Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [MulAction circleIsometries Y]
    [ContinuousConstSMul circleIsometries Y] {a b : InvSet Y} (h : a ≤ b),
    LinearMap.ker (groupRes hH h 0) = ⊥ ∧
    ∃ t : ∀ j, (borelCoh (ZMod 2) Y H).H h j →ₗ[ZMod 2] (borelCoh (ZMod 2) Y H').H h j, ∀ j,
      LinearMap.ker (groupRes hH h (j + 1)) = LinearMap.range (charMul H' x h j) ∧
      LinearMap.ker (t j) = LinearMap.range (groupRes hH h j) ∧
      LinearMap.ker (charMul H' x h j) = LinearMap.range (t j)

/-- Textbook input [Milnor-Stasheff, Characteristic Classes, Theorem 12.2 and the version modulo 2 after
its proof, p. 144; Hatcher, Algebraic Topology, Section 4.D], in the notation of
[CROSS, (4.2)]: **the Gysin sequence of the circle bundle** `Y_R → Y_{O(2)}`, the unit circles of the
plane bundle of the standard representation, with the second Stiefel-Whitney class `u`:
`⋯ → H_G^j → H_G^(j+2) → H_R^(j+2) → H_G^(j+1) → H_G^(j+3) → ⋯`, with the beginning
`H_G^0 = H_R^0`, `0 → H_G^1 → H_R^1 → H_G^0 → H_G^2`. The rotations have to act continuously in both
variables: for the set `O(2)` with the discrete topology and the action by multiplication,
`Y_{O(2)}` is contractible and `Y_R` has uncountably many components. -/
def CircleBundleSequence (u : PointClass ⊤ 2) : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [MulAction circleIsometries Y]
    [ContinuousConstSMul circleIsometries Y], ContinuousRotation Y →
    ∀ {a b : InvSet Y} (h : a ≤ b),
    LinearMap.ker (groupRes (le_top : revGroup ≤ ⊤) h 0) = ⊥ ∧
    LinearMap.range (groupRes (le_top : revGroup ≤ ⊤) h 0) = ⊤ ∧
    LinearMap.ker (groupRes (le_top : revGroup ≤ ⊤) h 1) = ⊥ ∧
    ∃ t : ∀ j, (borelCoh (ZMod 2) Y revGroup).H h (j + 1) →ₗ[ZMod 2]
        (borelCoh (ZMod 2) Y ⊤).H h j, ∀ j,
      LinearMap.ker (groupRes (le_top : revGroup ≤ ⊤) h (j + 2)) =
        LinearMap.range (charMul ⊤ u h j) ∧
      LinearMap.ker (t j) = LinearMap.range (groupRes (le_top : revGroup ≤ ⊤) h (j + 1)) ∧
      LinearMap.ker (charMul ⊤ u h j) = LinearMap.range (t j)

/-- The map `(a, b) ↦ res a + x · res b` from two groups for `O(2)` to a group for `K`. -/
def projectiveMap (x : PointClass kleinGroup 1) {Y : Type} [TopologicalSpace Y]
    [MulAction circleIsometries Y] {a b : InvSet Y} (h : a ≤ b) (j : ℕ) :
    ((borelCoh (ZMod 2) Y ⊤).H h (j + 1) × (borelCoh (ZMod 2) Y ⊤).H h j) →ₗ[ZMod 2]
      (borelCoh (ZMod 2) Y kleinGroup).H h (j + 1) :=
  (groupRes le_top h (j + 1)).coprod ((charMul kleinGroup x h j).comp (groupRes le_top h j))

/-- Textbook input [Hatcher, Algebraic Topology, Theorem 4D.1 (Leray-Hirsch)], in the notation of
[CROSS, (4.3)]: **the projective bundle**. `Y_K → Y_{O(2)}` is the bundle of the lines in the plane
bundle of the standard representation, with fibre `O(2)/K = ℝP¹`, and `x`, the character of `K` with
kernel `R`, is the class of the tautological line bundle. So `H_K^*` is free over `H_{O(2)}^*` with
the basis `1, x`. As for the circle bundle the rotations have to act continuously in both
variables. -/
def ProjectiveBundle (x : PointClass kleinGroup 1) : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] [MulAction circleIsometries Y]
    [ContinuousConstSMul circleIsometries Y], ContinuousRotation Y →
    ∀ {a b : InvSet Y} (h : a ≤ b),
    Function.Bijective (groupRes (le_top : kleinGroup ≤ ⊤) h 0) ∧
    ∀ j, Function.Bijective (projectiveMap x h j)

/-- Textbook input [Hatcher, Algebraic Topology, Theorems 3.15 and 3.18 (Künneth) in the numbering of
the 2015 reprint and of the online version], for one space `Y`.
On a pair of invariant subsets `a ≤ b` inside the points fixed by the half turn `τ`, the group
`K = R × ⟨τ⟩` acts through `R`, so that `b_K` is, up to homotopy, `b_R × ℝP^∞`, and
`H_K^*(b, a) = H_R^*(b, a)[v]`. Here `κ q l x` is the coefficient of `v^(q-l)` in the class `x` of
degree `q`. The coefficients are natural for restrictions and connecting maps, `v` shifts them, and
`wK`, the character of `K` with kernel `⟨τ⟩`, acts on them as `w`. No finiteness of `b` is needed,
since `ℝP^∞` has finite cohomology in every degree. The source states the theorems for CW complexes and
CW pairs; for all spaces the same follows from the Künneth theorem for singular chains
[Dold, Lectures on Algebraic Topology, VI.12]. -/
structure HalfTurnCoefficients (w : PointClass revGroup 1) (v wK : PointClass kleinGroup 1)
    (Y : Type) [TopologicalSpace Y] [MulAction circleIsometries Y] where
  κ : ∀ {a b : InvSet Y} (h : a ≤ b), b.1 ⊆ MulAction.fixedBy Y halfRot → ∀ q l : ℕ,
    (borelCoh (ZMod 2) Y kleinGroup).H h q →ₗ[ZMod 2] (borelCoh (ZMod 2) Y revGroup).H h l
  κ_res : ∀ {a b a' b' : InvSet Y} (h : a ≤ b) (h' : a' ≤ b')
    (hb : b.1 ⊆ MulAction.fixedBy Y halfRot) (hb' : b'.1 ⊆ MulAction.fixedBy Y halfRot)
    (ha : a ≤ a') (hbb : b ≤ b') (q l : ℕ) (x : (borelCoh (ZMod 2) Y kleinGroup).H h' q),
    κ h hb q l ((borelCoh (ZMod 2) Y kleinGroup).res h h' ha hbb q x) =
      (borelCoh (ZMod 2) Y revGroup).res h h' ha hbb l (κ h' hb' q l x)
  κ_δ_zero : ∀ {a b c : InvSet Y} (h : a ≤ b) (h' : b ≤ c)
    (hc : c.1 ⊆ MulAction.fixedBy Y halfRot) (q : ℕ)
    (x : (borelCoh (ZMod 2) Y kleinGroup).H h q),
    κ h' hc (q + 1) 0 ((borelCoh (ZMod 2) Y kleinGroup).δ h h' q x) = 0
  κ_δ : ∀ {a b c : InvSet Y} (h : a ≤ b) (h' : b ≤ c)
    (hb : b.1 ⊆ MulAction.fixedBy Y halfRot) (hc : c.1 ⊆ MulAction.fixedBy Y halfRot) (q l : ℕ)
    (x : (borelCoh (ZMod 2) Y kleinGroup).H h q),
    κ h' hc (q + 1) (l + 1) ((borelCoh (ZMod 2) Y kleinGroup).δ h h' q x) =
      (borelCoh (ZMod 2) Y revGroup).δ h h' l (κ h hb q l x)
  κ_v : ∀ {a b : InvSet Y} (h : a ≤ b) (hb : b.1 ⊆ MulAction.fixedBy Y halfRot) (q l : ℕ)
    (x : (borelCoh (ZMod 2) Y kleinGroup).H h q),
    κ h hb (q + 1) l (charMul kleinGroup v h q x) = κ h hb q l x
  κ_wK_zero : ∀ {a b : InvSet Y} (h : a ≤ b) (hb : b.1 ⊆ MulAction.fixedBy Y halfRot) (q : ℕ)
    (x : (borelCoh (ZMod 2) Y kleinGroup).H h q),
    κ h hb (q + 1) 0 (charMul kleinGroup wK h q x) = 0
  κ_wK : ∀ {a b : InvSet Y} (h : a ≤ b) (hb : b.1 ⊆ MulAction.fixedBy Y halfRot) (q l : ℕ)
    (x : (borelCoh (ZMod 2) Y kleinGroup).H h q),
    κ h hb (q + 1) (l + 1) (charMul kleinGroup wK h q x) =
      charMul revGroup w h l (κ h hb q l x)
  κ_of_lt : ∀ {a b : InvSet Y} (h : a ≤ b) (hb : b.1 ⊆ MulAction.fixedBy Y halfRot) (q l : ℕ),
    q < l → κ h hb q l = 0
  κ_bijective : ∀ {a b : InvSet Y} (h : a ≤ b) (hb : b.1 ⊆ MulAction.fixedBy Y halfRot) (q : ℕ),
    Function.Bijective fun (x : (borelCoh (ZMod 2) Y kleinGroup).H h q) (l : Fin (q + 1)) ↦
      κ h hb q l x

/-- **The characteristic classes with their textbook theorems.** `w` is the generator of `H¹(BR)`,
`v` and `wK` are the characters of `K = {1, ρ, τ, ρτ}` with kernels `R = ⟨ρ⟩` and `⟨τ⟩`, `U` is the
second Stiefel-Whitney class of the standard representation of `O(2)`; coefficients `𝔽₂`. The
theorems hold for all spaces with an action of `O(2)`, not only for the loop space. -/
structure ReflectionClasses where
  w : PointClass revGroup 1
  v : PointClass kleinGroup 1
  wK : PointClass kleinGroup 1
  U : PointClass ⊤ 2
  /-- [Hatcher, Proposition 2.19] -/
  homotopy : HomotopyInvariance (ZMod 2)
  /-- [Hatcher, Theorem 3.11] -/
  comm : CupCommutes (ZMod 2)
  /-- [CROSS, (4.4)] -/
  gysin_w : DoubleCoverSequence (bot_le : ⊥ ≤ revGroup) w
  /-- [CROSS, (4.5)] -/
  gysin_v : DoubleCoverSequence revGroup_le_kleinGroup v
  /-- [CROSS, (4.2)] -/
  gysin_U : CircleBundleSequence U
  /-- [CROSS, (4.3)] -/
  projective : ProjectiveBundle v
  kunneth : ∀ (Y : Type) [TopologicalSpace Y] [MulAction circleIsometries Y]
    [ContinuousConstSMul circleIsometries Y], Nonempty (HalfTurnCoefficients w v wK Y)

/-! ### Exact sequences and isomorphisms -/

section Algebra

variable {k V W V' : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup V'] [Module k V']

theorem ker_symm_comp (e : V ≃ₗ[k] W) (r : V' →ₗ[k] W) :
    LinearMap.ker (e.symm.toLinearMap ∘ₗ r) = LinearMap.ker r := by
  ext x; simp

theorem ker_comp_eq_range_symm (e : V ≃ₗ[k] W) {r : V' →ₗ[k] W} {t : W →ₗ[k] V'}
    (h : LinearMap.ker t = LinearMap.range r) :
    LinearMap.ker (t ∘ₗ e.toLinearMap) = LinearMap.range (e.symm.toLinearMap ∘ₗ r) := by
  ext x
  have h1 : e x ∈ LinearMap.ker t ↔ e x ∈ LinearMap.range r := by rw [h]
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := h1.1 hx
    exact ⟨y, by simp [hy]⟩
  · rintro ⟨y, rfl⟩
    exact h1.2 ⟨y, by simp⟩

theorem range_comp_equiv (e : V ≃ₗ[k] W) (t : W →ₗ[k] V') :
    LinearMap.range (t ∘ₗ e.toLinearMap) = LinearMap.range t := by
  rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]

end Algebra

section Transport

variable {Y : Type} [TopologicalSpace Y] [MulAction circleIsometries Y]
  [ContinuousConstSMul circleIsometries Y]

/-- The ordinary groups are the Borel groups of the trivial group. -/
def baseEquiv (hom : HomotopyInvariance (ZMod 2)) {a b : InvSet Y} (h : a ≤ b) (j : ℕ) :
    (ordCoh (ZMod 2) Y).H h j ≃ₗ[ZMod 2] (borelCoh (ZMod 2) Y ⊥).H h j :=
  LinearEquiv.ofBijective (baseMap (ZMod 2) (show a.1 ⊆ b.1 from h) j).dualMap
    (LinearMap.dualMap_bijective_iff.2 (baseMap_bijective hom (show a.1 ⊆ b.1 from h) j))

variable {x : PointClass kleinGroup 1} (hx : ProjectiveBundle x) (hY : ContinuousRotation Y)

/-- The coefficient of `x` in the projective bundle theorem. -/
def projectiveCoeff {a b : InvSet Y} (h : a ≤ b) (j : ℕ) :
    (borelCoh (ZMod 2) Y kleinGroup).H h (j + 1) →ₗ[ZMod 2] (borelCoh (ZMod 2) Y ⊤).H h j :=
  LinearMap.snd _ _ _ ∘ₗ (LinearEquiv.ofBijective _ ((hx Y hY h).2 j)).symm.toLinearMap

theorem projectiveCoeff_map {a b : InvSet Y} (h : a ≤ b) (j : ℕ)
    (p : (borelCoh (ZMod 2) Y ⊤).H h (j + 1) × (borelCoh (ZMod 2) Y ⊤).H h j) :
    projectiveCoeff hx hY h j (projectiveMap x h j p) = p.2 :=
  congrArg Prod.snd ((LinearEquiv.ofBijective _ ((hx Y hY h).2 j)).symm_apply_apply p)

theorem projectiveCoeff_res {a b a' b' : InvSet Y} (h : a ≤ b) (h' : a' ≤ b') (ha : a ≤ a')
    (hb : b ≤ b') (j : ℕ) (y : (borelCoh (ZMod 2) Y kleinGroup).H h' (j + 1)) :
    projectiveCoeff hx hY h j ((borelCoh (ZMod 2) Y kleinGroup).res h h' ha hb (j + 1) y) =
      (borelCoh (ZMod 2) Y ⊤).res h h' ha hb j (projectiveCoeff hx hY h' j y) := by
  obtain ⟨⟨p, q⟩, rfl⟩ := ((hx Y hY h').2 j).2 y
  have e : (borelCoh (ZMod 2) Y kleinGroup).res h h' ha hb (j + 1) (projectiveMap x h' j (p, q)) =
      projectiveMap x h j ((borelCoh (ZMod 2) Y ⊤).res h h' ha hb (j + 1) p,
        (borelCoh (ZMod 2) Y ⊤).res h h' ha hb j q) := by
    simp only [projectiveMap, LinearMap.coprod_apply, LinearMap.comp_apply, map_add]
    rw [groupRes_res, groupRes_res, charMul_res]
  rw [e, projectiveCoeff_map, projectiveCoeff_map]

include hx hY in
theorem ker_groupRes_klein {a b : InvSet Y} (h : a ≤ b) (j : ℕ) :
    LinearMap.ker (groupRes (le_top : kleinGroup ≤ ⊤) h j) = ⊥ := by
  cases j with
  | zero => exact LinearMap.ker_eq_bot.2 (hx Y hY h).1.1
  | succ j =>
    refine LinearMap.ker_eq_bot'.2 fun p hp ↦ ?_
    have e : projectiveMap x h j (p, 0) = projectiveMap x h j 0 := by
      rw [map_zero, projectiveMap, LinearMap.coprod_apply, map_zero, add_zero]
      exact hp
    exact congrArg Prod.fst (((hx Y hY h).2 j).1 e)

theorem ker_projectiveCoeff {a b : InvSet Y} (h : a ≤ b) (j : ℕ) :
    LinearMap.ker (projectiveCoeff hx hY h j) =
      LinearMap.range (groupRes (le_top : kleinGroup ≤ ⊤) h (j + 1)) := by
  ext y
  obtain ⟨⟨p, q⟩, rfl⟩ := ((hx Y hY h).2 j).2 y
  rw [LinearMap.mem_ker, projectiveCoeff_map]
  constructor
  · intro hq
    refine ⟨p, ?_⟩
    simp only at hq
    rw [hq, projectiveMap, LinearMap.coprod_apply, map_zero, add_zero]
  · rintro ⟨p', hp'⟩
    have e : projectiveMap x h j (p', 0) = projectiveMap x h j (p, q) := by
      rw [← hp', projectiveMap, LinearMap.coprod_apply, map_zero, add_zero]
    exact (congrArg Prod.snd (((hx Y hY h).2 j).1 e)).symm

theorem range_projectiveCoeff {a b : InvSet Y} (h : a ≤ b) (j : ℕ) :
    LinearMap.range (projectiveCoeff hx hY h j) = ⊤ :=
  LinearMap.range_eq_top.2 fun q ↦ ⟨projectiveMap x h j (0, q), projectiveCoeff_map hx hY h j _⟩

end Transport

/-! ### The loops fixed by the half turn -/

theorem halfRot_eq : halfRot = rotP 2 := by
  rw [halfRot, rotP, Nat.cast_ofNat]

theorem kleinGroup_eq : kleinGroup = kleinGrp := by rw [kleinGroup, halfRot_eq]

theorem mem_revGroup {g : circleIsometries} (hg : g ∈ revGroup) : g = 1 ∨ g = rev := by
  rcases mem_revGrp.1 hg with h | h
  · exact .inl (Subgroup.mem_bot.1 h)
  · rw [Subgroup.mem_bot, mul_eq_one_iff_inv_eq, rev_inv] at h
    exact .inr h.symm

open CategoryTheory in
/-- A map which restricts to a homeomorphism of pairs induces an isomorphism, also when its inverse
is defined only on the larger subset. -/
theorem mapOf_bijective_of_inverse {k X X' : Type} [Field k] [TopologicalSpace X]
    [TopologicalSpace X'] (f : C(X, X')) {A B : Set X} {A' B' : Set X'} (h : A ⊆ B) (h' : A' ⊆ B')
    (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') (g : C(B', B))
    (hg : ∀ y : B', y.1 ∈ A' → (g y).1 ∈ A) (h1 : ∀ x : B, g ⟨f x.1, hB x.2⟩ = x)
    (h2 : ∀ y : B', f (g y).1 = y.1) (j : ℕ) :
    Function.Bijective (relHomologyMapOf k f h h' hA hB j) := by
  let gA : C(A', A) := ⟨fun y ↦ ⟨(g ⟨y.1, h' y.2⟩).1, hg _ y.2⟩,
    (continuous_subtype_val.comp (g.continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _⟩
  let q : subsetPair h' ⟶ subsetPair h := SSetPair.homMk (X := subsetPair h') (Y := subsetPair h)
    (TopCat.toSSet.map (TopCat.ofHom gA : TopCat.of A' ⟶ TopCat.of A))
    (TopCat.toSSet.map (TopCat.ofHom g : TopCat.of B' ⟶ TopCat.of B)) (by
      change TopCat.toSSet.map _ ≫ TopCat.toSSet.map (subsetIncl h) =
        TopCat.toSSet.map (subsetIncl h') ≫ TopCat.toSSet.map _
      rw [← Functor.map_comp, ← Functor.map_comp]
      rfl)
  have e1 : mapOfPairs f h h' hA hB ≫ q = 𝟙 _ := by
    unfold mapOfPairs
    ext1
    · refine (TopCat.toSSet.map_comp _ _).symm.trans (Eq.trans ?_ (TopCat.toSSet.map_id _))
      congr 1
      ext x
      have h3 : (g ⟨f x.1, hB (h x.2)⟩).1 = x.1 := congrArg Subtype.val (h1 ⟨x.1, h x.2⟩)
      exact h3
    · refine (TopCat.toSSet.map_comp _ _).symm.trans (Eq.trans ?_ (TopCat.toSSet.map_id _))
      congr 1
      ext x
      exact congrArg Subtype.val (h1 x)
  have e2 : q ≫ mapOfPairs f h h' hA hB = 𝟙 _ := by
    unfold mapOfPairs
    ext1
    · refine (TopCat.toSSet.map_comp _ _).symm.trans (Eq.trans ?_ (TopCat.toSSet.map_id _))
      congr 1
      ext x
      exact h2 ⟨x.1, h' x.2⟩
    · refine (TopCat.toSSet.map_comp _ _).symm.trans (Eq.trans ?_ (TopCat.toSSet.map_id _))
      congr 1
      ext x
      exact h2 x
  have h3 := congrArg (fun φ ↦ (SSetPair.homologyMap φ (ModuleCat.of k k) j).hom) e1
  have h4 := congrArg (fun φ ↦ (SSetPair.homologyMap φ (ModuleCat.of k k) j).hom) e2
  simp only [SSetPair.homologyMap_comp, SSetPair.homologyMap_id] at h3 h4
  exact Function.bijective_iff_has_inverse.2 ⟨(SSetPair.homologyMap q (ModuleCat.of k k) j).hom,
    LinearMap.congr_fun h3, LinearMap.congr_fun h4⟩

namespace FinslerMetric

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

/-- `O(2)` acts continuously on the free loop space. -/
theorem continuousRotation : ContinuousRotation F.LoopSpace := by
  refine F.continuous_loopSpace_iff.2 ⟨?_, ?_⟩
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h1 : Continuous fun z : (ParamCircle × F.LoopSpace) × ParamCircle ↦
        z.1.2.1 (-z.1.1 + z.2) :=
      (F.continuous_val.comp (continuous_snd.comp continuous_fst)).eval
        ((continuous_neg.comp (continuous_fst.comp continuous_fst)).add continuous_snd)
    refine h1.congr fun z ↦ ?_
    change _ = (rot z.1.1 • z.1.2).1 z.2
    rw [smul_apply, rot_inv, app_rot]
  · simp only [energy_smul]
    exact F.continuous_energy.comp continuous_snd

/-- The part of an invariant subset fixed by the half turn. -/
def fixPart (a : InvSet F.LoopSpace) : InvSet F.LoopSpace :=
  ⟨a.1 ∩ F.fixedLoops 2, a.2.inter (F.isInvariant_fixedLoops _)⟩

theorem fixPart_mono : Monotone F.fixPart := fun _ _ h ↦ Set.inter_subset_inter_left _ h

theorem fixPart_le (a : InvSet F.LoopSpace) : F.fixPart a ≤ a := Set.inter_subset_left

theorem fixPart_fixed (a : InvSet F.LoopSpace) :
    (F.fixPart a).1 ⊆ MulAction.fixedBy F.LoopSpace halfRot := by
  rw [halfRot_eq]
  exact Set.inter_subset_right

/-- Doubling of loops as a continuous map. -/
def double : C(F.LoopSpace, F.LoopSpace) := ⟨F.iter two_pos, F.continuous_iter two_pos⟩

theorem double_smul : ∀ g ∈ revGroup, ∀ γ, F.double (g • γ) = g • F.double γ := by
  intro g hg γ
  rcases mem_revGroup hg with rfl | rfl
  · rw [one_smul, one_smul]
  · exact F.iter_rev_smul two_pos γ

theorem mapsTo_double (a : InvSet F.LoopSpace) :
    Set.MapsTo F.double (F.halve a).1 (F.fixPart a).1 :=
  fun γ hγ ↦ ⟨hγ, F.iter_mem_fixedLoops two_pos γ⟩

/-- The map from the groups of the fixed loops to the groups of the halved sets. -/
def doublePull {a b : InvSet F.LoopSpace} (h : a ≤ b) (l : ℕ) :
    (borelCoh (ZMod 2) F.LoopSpace revGroup).H (F.fixPart_mono h) l →ₗ[ZMod 2]
      (borelCoh (ZMod 2) F.LoopSpace revGroup).H (F.halve_mono h) l :=
  borelCohomologyMap revGroup (ZMod 2) (F.halve_mono h) (F.fixPart_mono h) F.double F.double_smul
    (F.mapsTo_double a) (F.mapsTo_double b) l

theorem doublePull_apply {a b : InvSet F.LoopSpace} (h : a ≤ b) (l : ℕ)
    (x : (borelCoh (ZMod 2) F.LoopSpace revGroup).H (F.fixPart_mono h) l) :
    F.doublePull h l x = x ∘ₗ borelHomologyMap revGroup (ZMod 2) (F.halve_mono h)
      (F.fixPart_mono h) F.double F.double_smul (F.mapsTo_double a) (F.mapsTo_double b) l := by
  rw [doublePull, borelCohomologyMap_eq_dualMap]
  rfl

theorem doublePull_res {a b a' b' : InvSet F.LoopSpace} (h : a ≤ b) (h' : a' ≤ b') (ha : a ≤ a')
    (hb : b ≤ b') (l : ℕ)
    (x : (borelCoh (ZMod 2) F.LoopSpace revGroup).H (F.fixPart_mono h') l) :
    F.doublePull h l ((borelCoh (ZMod 2) F.LoopSpace revGroup).res (F.fixPart_mono h)
        (F.fixPart_mono h') (F.fixPart_mono ha) (F.fixPart_mono hb) l x) =
      (borelCoh (ZMod 2) F.LoopSpace revGroup).res (F.halve_mono h) (F.halve_mono h')
        (F.halve_mono ha) (F.halve_mono hb) l (F.doublePull h' l x) := by
  rw [doublePull_apply, doublePull_apply]
  let x' : relCohomology (ZMod 2) (Borel.above_mono revGroup (F.fixPart_mono h')) l := x
  refine LinearMap.ext fun y ↦ congrArg x' ?_
  exact LinearMap.congr_fun (relHomologyMapOf_square (ZMod 2)
    (f := Borel.map revGroup F.double F.double_smul) (g := ContinuousMap.id _)
    (f' := ContinuousMap.id _) (g' := Borel.map revGroup F.double F.double_smul) rfl
    (Borel.above_mono revGroup (F.halve_mono h)) (Borel.above_mono revGroup (F.fixPart_mono h))
    (Borel.above_mono revGroup (F.halve_mono h')) (Borel.above_mono revGroup (F.fixPart_mono h'))
    (Borel.mapsTo_map _ _ _ (F.mapsTo_double a)) (Borel.mapsTo_map _ _ _ (F.mapsTo_double b))
    (Borel.above_mono revGroup (F.fixPart_mono ha)) (Borel.above_mono revGroup (F.fixPart_mono hb))
    (Borel.above_mono revGroup (F.halve_mono ha)) (Borel.above_mono revGroup (F.halve_mono hb))
    (Borel.mapsTo_map _ _ _ (F.mapsTo_double a')) (Borel.mapsTo_map _ _ _ (F.mapsTo_double b'))
    l) y

theorem doublePull_δ {a b c : InvSet F.LoopSpace} (h : a ≤ b) (h' : b ≤ c) (l : ℕ)
    (x : (borelCoh (ZMod 2) F.LoopSpace revGroup).H (F.fixPart_mono h) l) :
    F.doublePull h' (l + 1) ((borelCoh (ZMod 2) F.LoopSpace revGroup).δ (F.fixPart_mono h)
        (F.fixPart_mono h') l x) =
      (borelCoh (ZMod 2) F.LoopSpace revGroup).δ (F.halve_mono h) (F.halve_mono h') l
        (F.doublePull h l x) := by
  rw [doublePull_apply, doublePull_apply]
  let x' : relCohomology (ZMod 2) (Borel.above_mono revGroup (F.fixPart_mono h)) l := x
  refine LinearMap.ext fun y ↦ congrArg x' ?_
  exact (tripleConn_mapOf (Borel.map revGroup F.double F.double_smul)
    (Borel.above_mono revGroup (F.halve_mono h)) (Borel.above_mono revGroup (F.halve_mono h'))
    (Borel.above_mono revGroup (F.fixPart_mono h)) (Borel.above_mono revGroup (F.fixPart_mono h'))
    (Borel.mapsTo_map _ _ _ (F.mapsTo_double a)) (Borel.mapsTo_map _ _ _ (F.mapsTo_double b))
    (Borel.mapsTo_map _ _ _ (F.mapsTo_double c)) l y).symm

theorem charClass_double {m : ℕ} (x : PointClass revGroup m) :
    CochainCohomology.pull (ZMod 2)
      (Set.mapsTo_empty (Borel.map revGroup F.double F.double_smul) ∅) m
      (charClass revGroup F.LoopSpace x) = charClass revGroup F.LoopSpace x := by
  obtain ⟨c, rfl⟩ := CochainCohomology.mk_surjective x
  refine congrArg CochainCohomology.mk (Subtype.ext (funext fun σ ↦ congrArg c.1 ?_))
  have e : (toPoint revGroup F.LoopSpace).comp (Borel.map revGroup F.double F.double_smul) =
      toPoint revGroup F.LoopSpace := Borel.hom_ext _ fun _ _ ↦ rfl
  exact congrArg (fun f : C(Borel revGroup F.LoopSpace, Borel revGroup PUnit) ↦ f.comp σ) e

theorem doublePull_charMul {m : ℕ} (x : PointClass revGroup m) {a b : InvSet F.LoopSpace}
    (h : a ≤ b) (l : ℕ)
    (u : (borelCoh (ZMod 2) F.LoopSpace revGroup).H (F.fixPart_mono h) l) :
    F.doublePull h (l + m) (charMul revGroup x (F.fixPart_mono h) l u) =
      charMul revGroup x (F.halve_mono h) l (F.doublePull h l u) := by
  have e := mulClass_natural (Borel.map revGroup F.double F.double_smul)
    (Borel.above_mono revGroup (F.halve_mono h)) (Borel.above_mono revGroup (F.fixPart_mono h))
    (Borel.mapsTo_map _ _ _ (F.mapsTo_double a)) (Borel.mapsTo_map _ _ _ (F.mapsTo_double b))
    (charClass revGroup F.LoopSpace x) l u
  rw [charClass_double] at e
  exact e.symm

/-- The fixed part of an invariant subset, as an invariant subspace. -/
def fixAction (b : InvSet F.LoopSpace) : SubMulAction circleIsometries F.LoopSpace where
  carrier := (F.fixPart b).1
  smul_mem' g _ h := (F.fixPart b).2 g trivial _ h

/-- The loop which a loop fixed by the half turn runs through twice. -/
def halfLoop (b : InvSet F.LoopSpace) : C(F.fixAction b, F.LoopSpace) :=
  ⟨fun γ ↦ (F.iterHomeo two_pos).symm ⟨γ.1, γ.2.2⟩,
    (F.iterHomeo two_pos).symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩

theorem double_halfLoop (b : InvSet F.LoopSpace) (γ : F.fixAction b) :
    F.double (F.halfLoop b γ) = γ.1 :=
  congrArg Subtype.val ((F.iterHomeo two_pos).apply_symm_apply ⟨γ.1, γ.2.2⟩)

theorem double_injective : Function.Injective F.double := fun _ _ h ↦
  (F.iterHomeo two_pos).injective (Subtype.ext h)

theorem halfLoop_smul (b : InvSet F.LoopSpace) :
    ∀ g ∈ revGroup, ∀ γ, F.halfLoop b (g • γ) = g • F.halfLoop b γ := fun g hg γ ↦
  F.double_injective (by rw [double_halfLoop, F.double_smul g hg, double_halfLoop]; rfl)

/-- **Doubling identifies the groups of the fixed loops with the groups of all loops.** -/
theorem doublePull_bijective {a b : InvSet F.LoopSpace} (h : a ≤ b) (l : ℕ) :
    Function.Bijective (F.doublePull h l) := by
  have key : Function.Bijective (borelHomologyMap revGroup (ZMod 2) (F.halve_mono h)
      (F.fixPart_mono h) F.double F.double_smul (F.mapsTo_double a) (F.mapsTo_double b) l) := by
    let e := Borel.aboveHomeo revGroup (F.fixAction b)
    let g₀ : C(Borel.above revGroup (F.fixPart b).1, Borel revGroup F.LoopSpace) :=
      (Borel.map revGroup (F.halfLoop b) (F.halfLoop_smul b)).comp ⟨e.symm, e.symm.continuous⟩
    have hg₀ : ∀ (r : RoundCircles) (γ : F.LoopSpace) (hγ : γ ∈ (F.fixPart b).1)
        (hz : Borel.mk revGroup r γ ∈ Borel.above revGroup (F.fixPart b).1),
        g₀ ⟨Borel.mk revGroup r γ, hz⟩ = Borel.mk revGroup r (F.halfLoop b ⟨γ, hγ⟩) := by
      intro r γ hγ hz
      have : e.symm ⟨Borel.mk revGroup r γ, hz⟩ = Borel.mk revGroup r (⟨γ, hγ⟩ : F.fixAction b) := by
        rw [Homeomorph.symm_apply_eq]
        exact Subtype.ext rfl
      exact congrArg (Borel.map revGroup (F.halfLoop b) (F.halfLoop_smul b)) this
    have hh : ∀ (c : InvSet F.LoopSpace) (γ : F.LoopSpace) (hγ : γ ∈ (F.fixPart b).1), γ ∈ c.1 →
        F.halfLoop b ⟨γ, hγ⟩ ∈ (F.halve c).1 := by
      intro c γ hγ hc
      change F.double (F.halfLoop b ⟨γ, hγ⟩) ∈ c.1
      rw [double_halfLoop]
      exact hc
    have hmem : ∀ z, g₀ z ∈ Borel.above revGroup (F.halve b).1 := by
      rintro ⟨_, r, γ, hγ, rfl⟩
      exact (congrArg (· ∈ Borel.above revGroup (F.halve b).1) (hg₀ r γ hγ _)).mpr
        ⟨r, _, hh b γ hγ hγ.1, rfl⟩
    let g₁ : C(Borel.above revGroup (F.fixPart b).1, Borel.above revGroup (F.halve b).1) :=
      ⟨fun z ↦ ⟨g₀ z, hmem z⟩, g₀.continuous.subtype_mk hmem⟩
    refine mapOf_bijective_of_inverse (Borel.map revGroup F.double F.double_smul) _ _ _ _ g₁
      ?_ ?_ ?_ l
    · rintro ⟨_, r, γ, hγ, rfl⟩ hz
      have h1 : γ ∈ (F.fixPart a).1 := (Borel.mk_mem_above revGroup
        (fun g _ ↦ (F.fixPart a).2 g trivial)).1 hz
      exact (congrArg (· ∈ Borel.above revGroup (F.halve a).1) (hg₀ r γ hγ _)).mpr
        ⟨r, _, hh a γ hγ h1.1, rfl⟩
    · rintro ⟨_, r, γ, hγ, rfl⟩
      exact Subtype.ext ((hg₀ r (F.double γ) (F.mapsTo_double b hγ) _).trans
        (congrArg (Borel.mk revGroup r) (F.double_injective (F.double_halfLoop b _))))
    · rintro ⟨_, r, γ, hγ, rfl⟩
      exact (congrArg (Borel.map revGroup F.double F.double_smul) (hg₀ r γ hγ _)).trans
        (congrArg (Borel.mk revGroup r) (F.double_halfLoop b ⟨γ, hγ⟩))
  have e : ⇑(F.doublePull h l) = (borelHomologyMap revGroup (ZMod 2) (F.halve_mono h)
      (F.fixPart_mono h) F.double F.double_smul (F.mapsTo_double a) (F.mapsTo_double b) l).dualMap :=
    funext fun x ↦ F.doublePull_apply h l x
  rw [e]
  exact LinearMap.dualMap_bijective_iff.2 key

/-! ### The calculus -/

variable (cl : ReflectionClasses)

/-- The chosen coefficients on the loops fixed by the half turn. -/
def halfCoeff : HalfTurnCoefficients cl.w cl.v cl.wK F.LoopSpace := (cl.kunneth F.LoopSpace).some

/-- **The normalized restriction** `ε q l`: restrict to the loops fixed by the half turn, take the
coefficient of `v^(q-l)`, and identify the fixed loops with all loops by doubling. -/
def epsilon {a b : InvSet F.LoopSpace} (h : a ≤ b) (q l : ℕ) :
    (borelCoh (ZMod 2) F.LoopSpace kleinGroup).H h q →ₗ[ZMod 2]
      (borelCoh (ZMod 2) F.LoopSpace revGroup).H (F.halve_mono h) l :=
  F.doublePull h l ∘ₗ (F.halfCoeff cl).κ (F.fixPart_mono h) (F.fixPart_fixed b) q l ∘ₗ
    (borelCoh (ZMod 2) F.LoopSpace kleinGroup).res (F.fixPart_mono h) h (F.fixPart_le a)
      (F.fixPart_le b) q

theorem epsilon_apply {a b : InvSet F.LoopSpace} (h : a ≤ b) (q l : ℕ)
    (x : (borelCoh (ZMod 2) F.LoopSpace kleinGroup).H h q) :
    F.epsilon cl h q l x = F.doublePull h l ((F.halfCoeff cl).κ (F.fixPart_mono h)
      (F.fixPart_fixed b) q l ((borelCoh (ZMod 2) F.LoopSpace kleinGroup).res (F.fixPart_mono h) h
        (F.fixPart_le a) (F.fixPart_le b) q x)) := rfl

theorem epsilon_res {a b a' b' : InvSet F.LoopSpace} (h : a ≤ b) (h' : a' ≤ b') (ha : a ≤ a')
    (hb : b ≤ b') (q l : ℕ) (x : (borelCoh (ZMod 2) F.LoopSpace kleinGroup).H h' q) :
    F.epsilon cl h q l ((borelCoh (ZMod 2) F.LoopSpace kleinGroup).res h h' ha hb q x) =
      (borelCoh (ZMod 2) F.LoopSpace revGroup).res (F.halve_mono h) (F.halve_mono h')
        (F.halve_mono ha) (F.halve_mono hb) l (F.epsilon cl h' q l x) := by
  rw [epsilon_apply, epsilon_apply, ← F.doublePull_res h h' ha hb, ← (F.halfCoeff cl).κ_res _ _
    (F.fixPart_fixed b) (F.fixPart_fixed b'), Coh.res_res, Coh.res_res]

theorem epsilon_δ_zero {a b c : InvSet F.LoopSpace} (h : a ≤ b) (h' : b ≤ c) (q : ℕ)
    (x : (borelCoh (ZMod 2) F.LoopSpace kleinGroup).H h q) :
    F.epsilon cl h' (q + 1) 0 ((borelCoh (ZMod 2) F.LoopSpace kleinGroup).δ h h' q x) = 0 := by
  rw [epsilon_apply, ← Coh.δ_res _ (F.fixPart_mono h) (F.fixPart_mono h') h h' (F.fixPart_le a),
    (F.halfCoeff cl).κ_δ_zero, map_zero]

theorem epsilon_δ {a b c : InvSet F.LoopSpace} (h : a ≤ b) (h' : b ≤ c) (q l : ℕ)
    (x : (borelCoh (ZMod 2) F.LoopSpace kleinGroup).H h q) :
    F.epsilon cl h' (q + 1) (l + 1) ((borelCoh (ZMod 2) F.LoopSpace kleinGroup).δ h h' q x) =
      (borelCoh (ZMod 2) F.LoopSpace revGroup).δ (F.halve_mono h) (F.halve_mono h') l
        (F.epsilon cl h q l x) := by
  rw [epsilon_apply, ← Coh.δ_res _ (F.fixPart_mono h) (F.fixPart_mono h') h h' (F.fixPart_le a)
    (F.fixPart_le b), (F.halfCoeff cl).κ_δ _ _ (F.fixPart_fixed b), doublePull_δ]
  rfl

theorem epsilon_v {a b : InvSet F.LoopSpace} (h : a ≤ b) (q l : ℕ)
    (x : (borelCoh (ZMod 2) F.LoopSpace kleinGroup).H h q) :
    F.epsilon cl h (q + 1) l (charMul kleinGroup cl.v h q x) = F.epsilon cl h q l x := by
  rw [epsilon_apply, ← charMul_res, (F.halfCoeff cl).κ_v]
  rfl

theorem epsilon_wK_zero {a b : InvSet F.LoopSpace} (h : a ≤ b) (q : ℕ)
    (x : (borelCoh (ZMod 2) F.LoopSpace kleinGroup).H h q) :
    F.epsilon cl h (q + 1) 0 (charMul kleinGroup cl.wK h q x) = 0 := by
  rw [epsilon_apply, ← charMul_res, (F.halfCoeff cl).κ_wK_zero, map_zero]

theorem epsilon_wK {a b : InvSet F.LoopSpace} (h : a ≤ b) (q l : ℕ)
    (x : (borelCoh (ZMod 2) F.LoopSpace kleinGroup).H h q) :
    F.epsilon cl h (q + 1) (l + 1) (charMul kleinGroup cl.wK h q x) =
      charMul revGroup cl.w (F.halve_mono h) l (F.epsilon cl h q l x) := by
  rw [epsilon_apply, ← charMul_res, (F.halfCoeff cl).κ_wK, doublePull_charMul]
  rfl

theorem GR_eq {a b : InvSet F.LoopSpace} (h : a ≤ b) (j : ℕ) :
    F.reflectionGroups.GR h j = groupRes (le_top : revGroup ≤ ⊤) h j :=
  (borelRestrict_trans (ZMod 2) (show a.1 ⊆ b.1 from h) revGroup_le_kleinGroup le_top j).symm

/-- Multiplication by the class `h` of the text: the pullback of the class `g` of `M` under the
evaluation at time zero. -/
def evalMul (g : CochainCohomology (ZMod 2) (∅ : Set M) 3) {a b : InvSet F.LoopSpace} (h : a ≤ b)
    (j : ℕ) : (borelCoh (ZMod 2) F.LoopSpace revGroup).H h j →ₗ[ZMod 2]
      (borelCoh (ZMod 2) F.LoopSpace revGroup).H h (j + 3) :=
  mulClass (F.evalClass (G := revGroup) fixesZero_reversal g) (Borel.above_mono revGroup h) j

set_option maxRecDepth 8000 in
/-- The class `h` and the class `w` commute. -/
theorem evalMul_w (g : CochainCohomology (ZMod 2) (∅ : Set M) 3) {a b : InvSet F.LoopSpace}
    (h : a ≤ b) (j : ℕ) (x : (borelCoh (ZMod 2) F.LoopSpace revGroup).H h j) :
    F.evalMul g h (j + 1) (charMul revGroup cl.w h j x) =
      charMul revGroup cl.w h (j + 3) (F.evalMul g h j x) := by
  exact mulClass_comm cl.comm (charClass revGroup F.LoopSpace cl.w)
    (F.evalClass (G := revGroup) fixesZero_reversal g) (Borel.above_mono revGroup h) j x

theorem res_bijective_of_eq {k : Type} [Field k] {L : Type} [Preorder L] (T : Coh k L)
    {a b a' b' : L} (h : a ≤ b) (h' : a' ≤ b') (ha : a ≤ a') (hb : b ≤ b') (ea : a = a')
    (eb : b = b') (q : ℕ) : Function.Bijective (T.res h h' ha hb q) := by
  subst ea eb
  have : ⇑(T.res h h' ha hb q) = id := funext fun x ↦ T.res_self h ha hb q x
  rw [this]
  exact Function.bijective_id

/-- On subsets of the loops fixed by the half turn the normalized restriction is the Künneth
isomorphism. -/
theorem epsilon_fixed {a b : InvSet F.LoopSpace} (h : a ≤ b) (hb : b.1 ⊆ F.fixedLoops 2) (q : ℕ) :
    Function.Bijective fun (x : (borelCoh (ZMod 2) F.LoopSpace kleinGroup).H h q)
      (l : Fin (q + 1)) ↦ F.epsilon cl h q l x := by
  have ea : F.fixPart a = a := Subtype.ext (Set.inter_eq_left.2 fun γ hγ ↦ hb (h hγ))
  have eb : F.fixPart b = b := Subtype.ext (Set.inter_eq_left.2 hb)
  have H := res_bijective_of_eq (borelCoh (ZMod 2) F.LoopSpace kleinGroup) (F.fixPart_mono h) h
    (F.fixPart_le a) (F.fixPart_le b) ea eb q
  have h1 := (F.halfCoeff cl).κ_bijective (F.fixPart_mono h) (F.fixPart_fixed b) q
  have h2 : Function.Bijective fun (y : ∀ l : Fin (q + 1),
      (borelCoh (ZMod 2) F.LoopSpace revGroup).H (F.fixPart_mono h) l) (l : Fin (q + 1)) ↦
      F.doublePull h l (y l) :=
    Function.Bijective.piMap fun l ↦ F.doublePull_bijective h l
  exact h2.comp (h1.comp H)

/-- **The reflection calculus of the free loop space**, from the characteristic classes and a class
`g` of `H³(M)`. The operator `η` is the multiplication by the pullback of `g` under evaluation at
time zero. -/
def calculus (g : CochainCohomology (ZMod 2) (∅ : Set M) 3) :
    ReflectionCalculus F.reflectionGroups where
  w h j := charMul revGroup cl.w h j
  w_res h h' ha hb j x := charMul_res revGroup cl.w h h' ha hb j x
  w_δ h h' j x := charMul_δ revGroup cl.w h h' j x
  η h j := F.evalMul g h j
  η_res h h' ha hb j x := mulClass_res _ _ _ _ _ _ _
  η_w h j x := F.evalMul_w cl g h j x
  v h j := charMul kleinGroup cl.v h j
  wK h j := charMul kleinGroup cl.wK h j
  U h j := charMul ⊤ cl.U h j
  U_res h h' ha hb j x := charMul_res ⊤ cl.U h h' ha hb j x
  toE h j := (baseEquiv cl.homotopy h j).symm.toLinearMap ∘ₗ groupRes bot_le h j
  fromE h j := (cl.gysin_w F.LoopSpace h).2.choose j ∘ₗ (baseEquiv cl.homotopy h j).toLinearMap
  ker_toE_zero h := (ker_symm_comp _ _).trans (cl.gysin_w F.LoopSpace h).1
  ker_toE h j := (ker_symm_comp _ _).trans ((cl.gysin_w F.LoopSpace h).2.choose_spec j).1
  ker_fromE h j := ker_comp_eq_range_symm _ ((cl.gysin_w F.LoopSpace h).2.choose_spec j).2.1
  ker_w h j := ((cl.gysin_w F.LoopSpace h).2.choose_spec j).2.2.trans (range_comp_equiv _ _).symm
  RK h j := (cl.gysin_v F.LoopSpace h).2.choose j
  ker_KR_zero h := (cl.gysin_v F.LoopSpace h).1
  ker_KR h j := ((cl.gysin_v F.LoopSpace h).2.choose_spec j).1
  ker_RK h j := ((cl.gysin_v F.LoopSpace h).2.choose_spec j).2.1
  ker_v h j := ((cl.gysin_v F.LoopSpace h).2.choose_spec j).2.2
  KG h j := projectiveCoeff cl.projective F.continuousRotation h j
  KG_res h h' ha hb j x := projectiveCoeff_res cl.projective F.continuousRotation h h' ha hb j x
  ker_GK h j := ker_groupRes_klein cl.projective F.continuousRotation h j
  ker_KG h j := ker_projectiveCoeff cl.projective F.continuousRotation h j
  range_KG h j := range_projectiveCoeff cl.projective F.continuousRotation h j
  RG h j := (cl.gysin_U F.LoopSpace F.continuousRotation h).2.2.2.choose j
  ker_GR_zero h := by
    rw [GR_eq]; exact (cl.gysin_U F.LoopSpace F.continuousRotation h).1
  ker_GR_one h := by
    rw [GR_eq]; exact (cl.gysin_U F.LoopSpace F.continuousRotation h).2.2.1
  ker_GR h j := by
    rw [GR_eq]; exact ((cl.gysin_U F.LoopSpace F.continuousRotation h).2.2.2.choose_spec j).1
  range_GR_zero h := by
    rw [GR_eq]; exact (cl.gysin_U F.LoopSpace F.continuousRotation h).2.1
  ker_RG h j := by
    rw [GR_eq]; exact ((cl.gysin_U F.LoopSpace F.continuousRotation h).2.2.2.choose_spec j).2.1
  ker_U h j := ((cl.gysin_U F.LoopSpace F.continuousRotation h).2.2.2.choose_spec j).2.2
  ε h q l := F.epsilon cl h q l
  ε_res h h' ha hb q l x := F.epsilon_res cl h h' ha hb q l x
  ε_δ_zero h h' q x := F.epsilon_δ_zero cl h h' q x
  ε_δ h h' q l x := F.epsilon_δ cl h h' q l x
  ε_v h q l x := F.epsilon_v cl h q l x
  ε_wK_zero h q x := F.epsilon_wK_zero cl h q x
  ε_wK h q l x := F.epsilon_wK cl h q l x
  ε_fixed h hb q := F.epsilon_fixed cl h hb q

/-- The operator `η` of the calculus is the multiplication by the class `h` of the text. -/
theorem calculus_η (g : CochainCohomology (ZMod 2) (∅ : Set M) 3) {a b : InvSet F.LoopSpace}
    (h : a ≤ b) (j : ℕ) : (F.calculus cl g).η h j =
      mulClass (F.evalClass (G := revGroup) fixesZero_reversal g)
        (Borel.above_mono revGroup h) j := rfl

theorem calculus_ε (g : CochainCohomology (ZMod 2) (∅ : Set M) 3) {a b : InvSet F.LoopSpace}
    (h : a ≤ b) (q l : ℕ) : (F.calculus cl g).ε h q l = F.epsilon cl h q l := rfl

end FinslerMetric

/-! ### The cited theorem -/

/-- **Cited: [CROSS, Proposition 4.1 (Sphere decomposition)] for `n = 3`.** Printed, for `n ≥ 3`, with
`λ_r = (2r - 1)(n - 1)`, `w` the generator of `H¹(BR)`, `U` the second Stiefel-Whitney class of the
standard representation of `O(2)`, `h` the pullback of the generator of `H^n(S^n)` by evaluation at
zero, coefficients `𝔽₂`, and `Λ` the free loop space: "There are homogeneous classes
`X_r ∈ H_R^{λ_r}(ΛS^n, S^n)`, `r ≥ 1`, such that `B_∞ = ⨁_{r ≥ 1} 𝔽₂[w, h]/(w^n, h²) X_r` as a module
over `𝔽₂[w, h]`; in particular `w^n B_∞ = 0`. Every `X_r` is the restriction of a class
`ζ_r ∈ H_G^{λ_r}(ΛS^n, S^n)`. For odd `r` we can choose `ζ_r` with `U^n ζ_r = 0`. For even `r` the
class `h X_r` is also the restriction of a class of `H_G^*(ΛS^n, S^n)`. [...] every class of `W`"
(the span of `w^k X_r` with `r` odd, `k < n`) "is the restriction of a class annihilated by `U^n`, and
every class of `W_0`" (the blocks with `r` even) "is the restriction of a class of
`H_G^*(ΛS^n, S^n)`."

Here the statement is for every manifold diffeomorphic to the three-sphere and for the loop space of
finite energy of a reversible Finsler metric on it, with the characteristic classes `cl` fixed before
the manifold. -/
def CrossSphereDecomposition : Prop :=
  ∃ cl : ReflectionClasses,
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M],
      Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      ∀ F : FinslerMetric 3 M, ∃ (g : CochainCohomology (ZMod 2) (∅ : Set M) 3)
        (X : ∀ s, F.reflectionGroups.R.H (F.lev_le_whole 0) (4 * s + 2)),
        (F.calculus cl g).SphereDecomposition (F.lev_le_whole 0) X

end RecipLen
