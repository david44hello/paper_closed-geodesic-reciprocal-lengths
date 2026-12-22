-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.FixedSet.Pairs
public import RecipLen.FixedSet.Classify
public import Mathlib.Geometry.Manifold.Instances.Quotient

/-!
Borel homology of a free action of a finite group on a manifold: it vanishes where the homology of
the orbit space does, and the orbit space is a manifold of the same dimension.
-/

@[expose] public section

open scoped Manifold ContDiff unitInterval Topology

noncomputable section

namespace RecipLen

variable {G : Subgroup circleIsometries} {Y : Type} [MulAction circleIsometries Y]

/-- The action of the group on an invariant subset. -/
@[implicit_reducible]
def subsetAction {A : Set Y} (iA : IsInvariant G A) : MulAction G A where
  smul g y := ⟨g.1 • y.1, iA g.1 g.2 y.1 y.2⟩
  one_smul y := Subtype.ext (one_smul circleIsometries y.1)
  mul_smul g h y := Subtype.ext (mul_smul g.1 h.1 y.1)

variable [TopologicalSpace Y] [ContinuousConstSMul circleIsometries Y]

theorem continuousConstSMul_subsetAction {A : Set Y} (iA : IsInvariant G A) :
    letI := subsetAction iA; ContinuousConstSMul G A :=
  letI := subsetAction iA
  ⟨fun g ↦ ((continuous_const_smul g.1).comp continuous_subtype_val).subtype_mk _⟩

section Orbit

variable {A : Set Y} [MulAction G A] (hact : ∀ (g : G) (y : A), (g • y).1 = g.1 • y.1)
  (iA : IsInvariant G A)

/-- The inclusion as a continuous map. -/
def coeMap (A : Set Y) : C(A, Y) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The map from `E × A` onto the part over `A`. -/
abbrev pairAbove (G : Subgroup circleIsometries) (A : Set Y) : C(RoundCircles × A, Borel.above G A) :=
  ontoAbove G (coeMap A) Subtype.range_coe

include iA in
omit [MulAction G A] in
theorem isOpenQuotientMap_pairAbove : IsOpenQuotientMap (pairAbove G A) :=
  isOpenQuotientMap_ontoAbove G _ _ Topology.IsEmbedding.subtypeVal iA

/-- The projection of `E × A` to the orbit space of `A`. -/
def pairOrbits (G : Subgroup circleIsometries) (A : Set Y) [MulAction G A] :
    C(RoundCircles × A, MulAction.orbitRel.Quotient G A) :=
  ⟨fun p ↦ Quotient.mk (MulAction.orbitRel G A) p.2, continuous_quot_mk.comp continuous_snd⟩

include hact in
omit [ContinuousConstSMul circleIsometries Y] in
theorem pairOrbits_factors : Function.FactorsThrough (pairOrbits G A) (pairAbove G A) :=
  fun p p' h ↦ by
    obtain ⟨g, hg, -, h2⟩ := (ontoAbove_eq_iff G _ _).1 h
    exact Quotient.sound ⟨⟨g, hg⟩, Subtype.ext ((hact _ _).trans h2)⟩

/-- The projection of the part over `A` to the orbit space of `A`. -/
def toOrbits : C(Borel.above G A, MulAction.orbitRel.Quotient G A) :=
  (isOpenQuotientMap_pairAbove iA).isQuotientMap.lift (pairOrbits G A) (pairOrbits_factors hact)

theorem toOrbits_pairAbove (p : RoundCircles × A) :
    toOrbits hact iA (pairAbove G A p) = Quotient.mk (MulAction.orbitRel G A) p.2 :=
  DFunLike.congr_fun ((isOpenQuotientMap_pairAbove iA).isQuotientMap.lift_comp (pairOrbits G A)
    (pairOrbits_factors hact)) p

/-! ### The Borel space of a free action and the orbit space -/

omit [ContinuousConstSMul circleIsometries Y] in
include hact in
theorem pairAbove_smul (g : G) (e : RoundCircles) (y : A) :
    pairAbove G A (g.1 • e, g • y) = pairAbove G A (e, y) :=
  (ontoAbove_eq_iff G _ _).2 ⟨g.1, g.2, rfl, (hact g y).symm⟩

include hact iA in
/-- A homotopy which moves the round circles, depending on the point of `A`, and commutes with the
action gives a homotopy of the part over `A`. -/
theorem exists_slide (M : C(I × (RoundCircles × A), RoundCircles))
    (hM : ∀ (g : G) (s : I) (e : RoundCircles) (y : A), M (s, g.1 • e, g • y) = g.1 • M (s, e, y)) :
    ∃ Φ : C(I × Borel.above G A, Borel.above G A), ∀ (s : I) (p : RoundCircles × A),
      Φ (s, pairAbove G A p) = pairAbove G A (M (s, p), p.2) := by
  have hq := isOpenQuotientMap_pairAbove iA
  let f : C(I × (RoundCircles × A), Borel.above G A) :=
    ⟨fun p ↦ pairAbove G A (M p, p.2.2), by fun_prop⟩
  let Q : C(I × (RoundCircles × A), I × Borel.above G A) :=
    ⟨Prod.map id (pairAbove G A), by fun_prop⟩
  have hQ : Topology.IsQuotientMap Q := (IsOpenQuotientMap.id.prodMap hq).isQuotientMap
  have hfac : Function.FactorsThrough f Q := by
    rintro ⟨s, e, y⟩ ⟨s', e', y'⟩ h
    obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
    obtain ⟨g, hg, h1, h2⟩ := (ontoAbove_eq_iff G _ _).1 h
    obtain rfl : g • e' = e := h1
    obtain rfl : (⟨g, hg⟩ : G) • y' = y := Subtype.ext ((hact _ _).trans h2)
    exact (congrArg (fun e ↦ pairAbove G A (e, _)) (hM ⟨g, hg⟩ s e' y')).trans
      (pairAbove_smul hact ⟨g, hg⟩ _ y')
  exact ⟨hQ.lift f hfac, fun s p ↦ DFunLike.congr_fun (hQ.lift_comp f hfac) (s, p)⟩

include hact iA in
/-- **Step 3, first part.** For a free action of a finite group the identity of the part over `A`
is homotopic to a map through the orbit space, so its homology vanishes where that of the orbit
space does. -/
theorem subsingleton_of_orbits {k : Type} [Field k] (hom : HomotopyInvariance k) [Finite G]
    [T2Space A] [SecondCountableTopology A] [LocallyCompactSpace A] [ContinuousConstSMul G A]
    (hfree : ∀ (g : G) (y : A), g • y = y → g = 1) (q : ℕ)
    (h0 : Subsingleton (relHomology k
      (Set.empty_subset (Set.univ : Set (MulAction.orbitRel.Quotient G A))) q)) :
    Subsingleton (relHomology k (Set.empty_subset (Borel.above G A)) q) := by
  obtain ⟨f, hf⟩ := exists_equivariant hfree
  have hq := isOpenQuotientMap_pairAbove iA
  obtain ⟨Φ, hΦ⟩ := exists_slide hact iA
    ⟨fun p ↦ RoundCircles.spreading (p.1, p.2.1), by fun_prop⟩
    fun g s e _ ↦ RoundCircles.spreading_smul g.1 s e
  obtain ⟨Ψ, hΨ⟩ := exists_slide hact iA
    ⟨fun p ↦ RoundCircles.mixing (p.1, p.2.1, f p.2.2), by fun_prop⟩
    fun g s e y ↦ (congrArg (fun e' ↦ RoundCircles.mixing (s, g.1 • e, e')) (hf g y)).trans
      (RoundCircles.mixing_smul g.1 s e (f y))
  let back₀ : C(A, Borel.above G A) :=
    ⟨fun y ↦ pairAbove G A (RoundCircles.mixing (1, f y, f y), y), by fun_prop⟩
  have hfac : Function.FactorsThrough back₀ (Quotient.mk (MulAction.orbitRel G A)) := by
    intro y y' h
    obtain ⟨g, rfl⟩ : ∃ g : G, g • y' = y := Quotient.exact h
    refine Eq.trans ?_ (pairAbove_smul hact g (RoundCircles.mixing (1, f y', f y')) y')
    exact congrArg (fun e ↦ pairAbove G A (e, _))
      ((congrArg (fun e ↦ RoundCircles.mixing (1, e, e)) (hf g y')).trans
        (RoundCircles.mixing_smul g.1 1 (f y') (f y')))
  let orb : C(A, MulAction.orbitRel.Quotient G A) := ⟨_, continuous_quot_mk⟩
  have horb : Topology.IsQuotientMap orb := isQuotientMap_quot_mk
  let back : C(MulAction.orbitRel.Quotient G A, Borel.above G A) := horb.lift back₀ hfac
  have hback : ∀ y, back (orb y) = back₀ y := DFunLike.congr_fun (horb.lift_comp back₀ hfac)
  let j : C(Borel.above G A, Borel.above G A) := ⟨fun z ↦ Φ (1, z), by fun_prop⟩
  have mE : ∀ {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] (u : C(X, X')),
      Set.MapsTo u ∅ ∅ := fun u ↦ Set.mapsTo_empty u ∅
  have mU : ∀ {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] (u : C(X, X')),
      Set.MapsTo u Set.univ Set.univ := fun u ↦ Set.mapsTo_univ u _
  have hT := Set.empty_subset (Set.univ : Set (Borel.above G A))
  have e1 := hom _ _ (ContinuousMap.id _) j Φ
    (fun z ↦ by
      obtain ⟨p, rfl⟩ := hq.surjective z
      rw [hΦ]
      exact congrArg (fun e ↦ pairAbove G A (e, p.2)) (RoundCircles.spreading_zero p.1))
    (fun _ ↦ rfl) hT hT (fun _ _ h ↦ h) (fun _ _ _ ↦ trivial) (mE _) (mU _) (mE _) (mU _) q
  have e2 := hom _ _ j (back.comp (toOrbits hact iA)) Ψ
    (fun z ↦ by
      obtain ⟨p, rfl⟩ := hq.surjective z
      refine (hΨ 0 p).trans (Eq.trans ?_ (hΦ 1 p).symm)
      exact congrArg (fun e ↦ pairAbove G A (e, p.2)) (RoundCircles.spreading_one p.1 (f p.2)).symm)
    (fun z ↦ by
      obtain ⟨p, rfl⟩ := hq.surjective z
      refine (hΨ 1 p).trans (Eq.trans ?_
        ((congrArg back (toOrbits_pairAbove hact iA p)).trans (hback p.2)).symm)
      exact congrArg (fun e ↦ pairAbove G A (e, p.2))
        (RoundCircles.mixing_one p.1 (f p.2) (f p.2)))
    hT hT (fun _ _ h ↦ h) (fun _ _ _ ↦ trivial) (mE _) (mU _) (mE _) (mU _) q
  refine subsingleton_of_subtype _ q (subsingleton_of_forall_eq 0 fun z ↦ ?_)
  have e3 := LinearMap.congr_fun (relHomologyMapOf_id k hT (mE _) (mU _) q) z
  have e4 := mapOf_mapOf k (toOrbits hact iA) back hT
    (Set.empty_subset (Set.univ : Set (MulAction.orbitRel.Quotient G A))) hT (mE _) (mU _) (mE _)
    (mU _) q z
  exact (e3.symm.trans ((LinearMap.congr_fun e1 z).trans (LinearMap.congr_fun e2 z))).trans
    (e4.symm.trans ((congrArg _ (h0.elim _ 0)).trans (map_zero _)))

variable {k : Type} [Field k]

/-- **Step 3.** The Borel homology of a free action of a finite group on an `N`-manifold vanishes
above degree `N`. -/
theorem subsingleton_of_free (hom : HomotopyInvariance k) (hman : ManifoldHomologyAbove k)
    [Finite G] {N : ℕ} [ChartedSpace (EuclideanSpace ℝ (Fin N)) A] [T2Space A]
    [SecondCountableTopology A] [ContinuousConstSMul G A]
    (hact : ∀ (g : G) (y : A), (g • y).1 = g.1 • y.1)
    (iA : IsInvariant G A) (hfree : ∀ (g : G) (y : A), g • y = y → g = 1) {q : ℕ} (hq : N < q) :
    Subsingleton (relHomology k (Set.empty_subset (Borel.above G A)) q) := by
  have hloc : LocallyCompactSpace A := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin N)) A
  have hc : IsCancelSMul G A := isCancelSMul_iff_eq_one_of_smul_eq.2 hfree
  have h2 : SecondCountableTopology (MulAction.orbitRel.Quotient G A) :=
    ContinuousConstSMul.secondCountableTopology
  have hT2 : T2Space (MulAction.orbitRel.Quotient G A) :=
    t2Space_of_properlyDiscontinuousSMul_of_t2Space
  have h0 := hman N (MulAction.orbitRel.Quotient G A) q hq
  exact subsingleton_of_orbits hact iA hom hfree q h0

end Orbit

/-- **Step 3 for an open part of `P`.** -/
theorem subsingleton_of_free_open {k : Type} [Field k] (hom : HomotopyInvariance k)
    (hman : ManifoldHomologyAbove k) [Finite G] {P : Set Y} {N : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin N)) P] [T2Space P] [SecondCountableTopology P] {A : Set Y}
    (hAP : A ⊆ P) (hA : IsOpen {y : P | y.1 ∈ A}) (iA : IsInvariant G A)
    (hfree : ∀ g ∈ G, ∀ y ∈ A, g • y = y → g = 1) {q : ℕ} (hq : N < q) :
    Subsingleton (relHomology k (Set.empty_subset (Borel.above G A)) q) := by
  let O : TopologicalSpace.Opens P := ⟨{y : P | y.1 ∈ A}, hA⟩
  let e : O ≃ₜ A :=
    { toFun := fun y ↦ ⟨y.1.1, y.2⟩
      invFun := fun y ↦ ⟨⟨y.1, hAP y.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let : ChartedSpace (EuclideanSpace ℝ (Fin N)) A := e.chartedSpace
  have hT : T2Space A := e.t2Space
  have hS : SecondCountableTopology A := e.symm.secondCountableTopology
  let := subsetAction iA
  have hC := continuousConstSMul_subsetAction iA
  exact subsingleton_of_free (N := N) hom hman (fun _ _ ↦ rfl) iA
    (fun g y h ↦ Subtype.ext (hfree g.1 g.2 y.1 y.2 (congrArg Subtype.val h))) hq

end RecipLen
