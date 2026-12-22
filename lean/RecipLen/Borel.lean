-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Action
public import RecipLen.Local

/-!
The Borel construction of a space with an action of O(2), relative Borel homology and cohomology
of a pair of subsets, naturality, restriction to subgroups, and the action of the reversal.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology
open CategoryTheory

noncomputable section

namespace RecipLen

/-! ### Functoriality of relative homology and cohomology -/

section Functoriality

variable (k : Type) [Field k] {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]

/-- The map of pairs of singular simplicial sets induced by a continuous map. -/
def mapOfPairs (f : C(X, Y)) {A B : Set X} {A' B' : Set Y} (h : A ⊆ B) (h' : A' ⊆ B')
    (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') : subsetPair h ⟶ subsetPair h' :=
  SSetPair.homMk (X := subsetPair h) (Y := subsetPair h')
    (TopCat.toSSet.map (TopCat.ofHom ⟨hA.restrict f A A', f.continuous.restrict hA⟩ :
      TopCat.of A ⟶ TopCat.of A'))
    (TopCat.toSSet.map (TopCat.ofHom ⟨hB.restrict f B B', f.continuous.restrict hB⟩ :
      TopCat.of B ⟶ TopCat.of B'))
    (by
      change TopCat.toSSet.map _ ≫ TopCat.toSSet.map (subsetIncl h') =
        TopCat.toSSet.map (subsetIncl h) ≫ TopCat.toSSet.map _
      rw [← Functor.map_comp, ← Functor.map_comp]
      rfl)

theorem relHomologyMapOf_eq (f : C(X, Y)) {A B : Set X} {A' B' : Set Y} (h : A ⊆ B)
    (h' : A' ⊆ B') (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') (j : ℕ) :
    relHomologyMapOf k f h h' hA hB j =
      (SSetPair.homologyMap (mapOfPairs f h h' hA hB) (ModuleCat.of k k) j).hom := rfl

/-- The identity induces the identity. -/
theorem relHomologyMapOf_id {A B : Set X} (h : A ⊆ B)
    (hA : Set.MapsTo (ContinuousMap.id X) A A) (hB : Set.MapsTo (ContinuousMap.id X) B B) (j : ℕ) :
    relHomologyMapOf k (ContinuousMap.id X) h h hA hB j = LinearMap.id := by
  have e : mapOfPairs (ContinuousMap.id X) h h hA hB = 𝟙 _ := by
    unfold mapOfPairs
    ext1 <;> exact CategoryTheory.Functor.map_id TopCat.toSSet _
  rw [relHomologyMapOf_eq, e, SSetPair.homologyMap_id]
  rfl

/-- A composite induces the composite. -/
theorem relHomologyMapOf_comp (g : C(Y, Z)) (f : C(X, Y)) {A B : Set X} {A' B' : Set Y}
    {A'' B'' : Set Z} (h : A ⊆ B) (h' : A' ⊆ B') (h'' : A'' ⊆ B'') (hA : Set.MapsTo f A A')
    (hB : Set.MapsTo f B B') (hA' : Set.MapsTo g A' A'') (hB' : Set.MapsTo g B' B'')
    (hA'' : Set.MapsTo (g.comp f) A A'') (hB'' : Set.MapsTo (g.comp f) B B'') (j : ℕ) :
    relHomologyMapOf k (g.comp f) h h'' hA'' hB'' j =
      (relHomologyMapOf k g h' h'' hA' hB' j).comp (relHomologyMapOf k f h h' hA hB j) := by
  have e : mapOfPairs (g.comp f) h h'' hA'' hB'' =
      mapOfPairs f h h' hA hB ≫ mapOfPairs g h' h'' hA' hB' := by
    unfold mapOfPairs
    ext1
    · exact TopCat.toSSet.map_comp
        (TopCat.ofHom ⟨hA.restrict f A A', f.continuous.restrict hA⟩ : TopCat.of A ⟶ TopCat.of A')
        (TopCat.ofHom ⟨hA'.restrict g A' A'', g.continuous.restrict hA'⟩ :
          TopCat.of A' ⟶ TopCat.of A'')
    · exact TopCat.toSSet.map_comp
        (TopCat.ofHom ⟨hB.restrict f B B', f.continuous.restrict hB⟩ : TopCat.of B ⟶ TopCat.of B')
        (TopCat.ofHom ⟨hB'.restrict g B' B'', g.continuous.restrict hB'⟩ :
          TopCat.of B' ⟶ TopCat.of B'')
  rw [relHomologyMapOf_eq, e, SSetPair.homologyMap_comp]
  rfl

/-- The map induced by an inclusion is the one induced by the identity of the ambient space. -/
theorem relHomologyMap_eq_mapOf {A B A' B' : Set X} (h : A ⊆ B) (h' : A' ⊆ B') (hA : A ⊆ A')
    (hB : B ⊆ B') (j : ℕ) :
    relHomologyMap k h h' hA hB j = relHomologyMapOf k (ContinuousMap.id X) h h' hA hB j := rfl

/-- The map in relative cohomology induced by a continuous map which respects the subsets. -/
def relCohomologyMapOf (f : C(X, Y)) {A B : Set X} {A' B' : Set Y} (h : A ⊆ B) (h' : A' ⊆ B')
    (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') (j : ℕ) :
    relCohomology k h' j →ₗ[k] relCohomology k h j :=
  (relHomologyMapOf k f h h' hA hB j).dualMap

theorem relCohomologyMapOf_id {A B : Set X} (h : A ⊆ B)
    (hA : Set.MapsTo (ContinuousMap.id X) A A) (hB : Set.MapsTo (ContinuousMap.id X) B B) (j : ℕ) :
    relCohomologyMapOf k (ContinuousMap.id X) h h hA hB j = LinearMap.id := by
  rw [relCohomologyMapOf, relHomologyMapOf_id, LinearMap.dualMap_id]

theorem relCohomologyMapOf_comp (g : C(Y, Z)) (f : C(X, Y)) {A B : Set X} {A' B' : Set Y}
    {A'' B'' : Set Z} (h : A ⊆ B) (h' : A' ⊆ B') (h'' : A'' ⊆ B'') (hA : Set.MapsTo f A A')
    (hB : Set.MapsTo f B B') (hA' : Set.MapsTo g A' A'') (hB' : Set.MapsTo g B' B'')
    (hA'' : Set.MapsTo (g.comp f) A A'') (hB'' : Set.MapsTo (g.comp f) B B'') (j : ℕ) :
    relCohomologyMapOf k (g.comp f) h h'' hA'' hB'' j =
      (relCohomologyMapOf k f h h' hA hB j).comp (relCohomologyMapOf k g h' h'' hA' hB' j) := by
  rw [relCohomologyMapOf, relHomologyMapOf_comp k g f h h' h'' hA hB hA' hB']
  rfl

theorem relCohomologyMap_eq_mapOf {A B A' B' : Set X} (h : A ⊆ B) (h' : A' ⊆ B') (hA : A ⊆ A')
    (hB : B ⊆ B') (j : ℕ) :
    relCohomologyMap k h h' hA hB j = relCohomologyMapOf k (ContinuousMap.id X) h h' hA hB j := rfl

theorem relCohomologyMapOf_eq (f : C(X, Y)) {A B : Set X} {A' B' : Set Y} (h : A ⊆ B)
    (h' : A' ⊆ B') (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') (j : ℕ) :
    relCohomologyMapOf k f h h' hA hB j = (relHomologyMapOf k f h h' hA hB j).dualMap := rfl

attribute [irreducible] relCohomologyMapOf
attribute [local irreducible] relHomologyMapOf

/-- A map which is equal to the identity induces the identity in homology. -/
theorem relHomologyMapOf_of_eq_id {f : C(X, X)} (hf : f = ContinuousMap.id X) {A B : Set X}
    (h : A ⊆ B) (hA : Set.MapsTo f A A) (hB : Set.MapsTo f B B) (j : ℕ) :
    relHomologyMapOf k f h h hA hB j = LinearMap.id := by
  subst hf; exact relHomologyMapOf_id k h hA hB j

/-- A map which is equal to the identity induces the identity in cohomology. -/
theorem relCohomologyMapOf_of_eq_id {f : C(X, X)} (hf : f = ContinuousMap.id X) {A B : Set X}
    (h : A ⊆ B) (hA : Set.MapsTo f A A) (hB : Set.MapsTo f B B) (j : ℕ) :
    relCohomologyMapOf k f h h hA hB j = LinearMap.id := by
  subst hf; exact relCohomologyMapOf_id k h hA hB j

/-- A map which is equal to a composite induces the composite in homology. -/
theorem relHomologyMapOf_of_eq_comp {g : C(Y, Z)} {f : C(X, Y)} {u : C(X, Z)} (H : u = g.comp f)
    {A B : Set X} {A' B' : Set Y} {A'' B'' : Set Z} (h : A ⊆ B) (h' : A' ⊆ B') (h'' : A'' ⊆ B'')
    (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') (hA' : Set.MapsTo g A' A'')
    (hB' : Set.MapsTo g B' B'') (hA'' : Set.MapsTo u A A'') (hB'' : Set.MapsTo u B B'') (j : ℕ) :
    relHomologyMapOf k u h h'' hA'' hB'' j =
      (relHomologyMapOf k g h' h'' hA' hB' j).comp (relHomologyMapOf k f h h' hA hB j) := by
  subst H; exact relHomologyMapOf_comp k g f h h' h'' hA hB hA' hB' hA'' hB'' j

/-- A map which is equal to a composite induces the composite in cohomology. -/
theorem relCohomologyMapOf_of_eq_comp {g : C(Y, Z)} {f : C(X, Y)} {u : C(X, Z)}
    (H : u = g.comp f)
    {A B : Set X} {A' B' : Set Y} {A'' B'' : Set Z} (h : A ⊆ B) (h' : A' ⊆ B') (h'' : A'' ⊆ B'')
    (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') (hA' : Set.MapsTo g A' A'')
    (hB' : Set.MapsTo g B' B'') (hA'' : Set.MapsTo u A A'') (hB'' : Set.MapsTo u B B'') (j : ℕ) :
    relCohomologyMapOf k u h h'' hA'' hB'' j =
      (relCohomologyMapOf k f h h' hA hB j).comp (relCohomologyMapOf k g h' h'' hA' hB' j) := by
  subst H; exact relCohomologyMapOf_comp k g f h h' h'' hA hB hA' hB' hA'' hB'' j

/-- A commutative square of maps of pairs gives a commutative square in homology. -/
theorem relHomologyMapOf_square {f : C(X, Y)} {g : C(Y, Z)} {f' : C(X, W)} {g' : C(W, Z)}
    (H : g.comp f = g'.comp f') {A B : Set X} {A₁ B₁ : Set Y} {A₂ B₂ : Set W} {A₃ B₃ : Set Z}
    (h : A ⊆ B) (h₁ : A₁ ⊆ B₁) (h₂ : A₂ ⊆ B₂) (h₃ : A₃ ⊆ B₃) (hA : Set.MapsTo f A A₁)
    (hB : Set.MapsTo f B B₁) (hA₁ : Set.MapsTo g A₁ A₃) (hB₁ : Set.MapsTo g B₁ B₃)
    (hA' : Set.MapsTo f' A A₂) (hB' : Set.MapsTo f' B B₂) (hA₂ : Set.MapsTo g' A₂ A₃)
    (hB₂ : Set.MapsTo g' B₂ B₃) (j : ℕ) :
    (relHomologyMapOf k g h₁ h₃ hA₁ hB₁ j).comp (relHomologyMapOf k f h h₁ hA hB j) =
      (relHomologyMapOf k g' h₂ h₃ hA₂ hB₂ j).comp (relHomologyMapOf k f' h h₂ hA' hB' j) := by
  exact (relHomologyMapOf_comp k g f h h₁ h₃ hA hB hA₁ hB₁ (hA₁.comp hA) (hB₁.comp hB) j).symm.trans
    (relHomologyMapOf_of_eq_comp k H h h₂ h₃ hA' hB' hA₂ hB₂ _ _ j)

/-- A commutative square of maps of pairs gives a commutative square in cohomology. -/
theorem relCohomologyMapOf_square {f : C(X, Y)} {g : C(Y, Z)} {f' : C(X, W)} {g' : C(W, Z)}
    (H : g.comp f = g'.comp f') {A B : Set X} {A₁ B₁ : Set Y} {A₂ B₂ : Set W} {A₃ B₃ : Set Z}
    (h : A ⊆ B) (h₁ : A₁ ⊆ B₁) (h₂ : A₂ ⊆ B₂) (h₃ : A₃ ⊆ B₃) (hA : Set.MapsTo f A A₁)
    (hB : Set.MapsTo f B B₁) (hA₁ : Set.MapsTo g A₁ A₃) (hB₁ : Set.MapsTo g B₁ B₃)
    (hA' : Set.MapsTo f' A A₂) (hB' : Set.MapsTo f' B B₂) (hA₂ : Set.MapsTo g' A₂ A₃)
    (hB₂ : Set.MapsTo g' B₂ B₃) (j : ℕ) :
    (relCohomologyMapOf k f h h₁ hA hB j).comp (relCohomologyMapOf k g h₁ h₃ hA₁ hB₁ j) =
      (relCohomologyMapOf k f' h h₂ hA' hB' j).comp
        (relCohomologyMapOf k g' h₂ h₃ hA₂ hB₂ j) := by
  exact (relCohomologyMapOf_comp k g f h h₁ h₃ hA hB hA₁ hB₁ (hA₁.comp hA) (hB₁.comp hB)
    j).symm.trans (relCohomologyMapOf_of_eq_comp k H h h₂ h₃ hA' hB' hA₂ hB₂ _ _ j)

/-- If `g ∘ f` is the identity then `f* ∘ g*` is the identity in cohomology. -/
theorem relCohomologyMapOf_comp_eq_id {g : C(Y, X)} {f : C(X, Y)}
    (H : g.comp f = ContinuousMap.id X) {A B : Set X} {A' B' : Set Y} (h : A ⊆ B) (h' : A' ⊆ B')
    (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') (hA' : Set.MapsTo g A' A)
    (hB' : Set.MapsTo g B' B) (j : ℕ) :
    (relCohomologyMapOf k f h h' hA hB j).comp (relCohomologyMapOf k g h' h hA' hB' j) =
      LinearMap.id :=
  (relCohomologyMapOf_of_eq_comp k H.symm h h' h hA hB hA' hB' (Set.mapsTo_id A)
    (Set.mapsTo_id B) j).symm.trans (relCohomologyMapOf_id k h _ _ j)

/-- A homeomorphism of pairs induces an isomorphism in cohomology. -/
def relCohomologyEquivOf (e : X ≃ₜ Y) {A B : Set X} {A' B' : Set Y} (h : A ⊆ B) (h' : A' ⊆ B')
    (hA : Set.MapsTo e A A') (hB : Set.MapsTo e B B') (hA' : Set.MapsTo e.symm A' A)
    (hB' : Set.MapsTo e.symm B' B) (j : ℕ) :
    relCohomology k h' j ≃ₗ[k] relCohomology k h j :=
  LinearEquiv.ofLinearMap (relCohomologyMapOf k (e : C(X, Y)) h h' hA hB j)
    (relCohomologyMapOf k (e.symm : C(Y, X)) h' h hA' hB' j)
    (relCohomologyMapOf_comp_eq_id k (ContinuousMap.ext e.symm_apply_apply) h h' hA hB hA' hB' j)
    (relCohomologyMapOf_comp_eq_id k (ContinuousMap.ext e.apply_symm_apply) h' h hA' hB' hA hB j)

end Functoriality

/-! ### The Borel construction -/

section Borel

/-- The Borel construction `Y_G = (E × Y)/G` of a space `Y` with an action of `O(2)`, for a
subgroup `G` of `O(2)`. The free contractible space `E` is the space of round circles. -/
def Borel (G : Subgroup circleIsometries) (Y : Type) [MulAction circleIsometries Y] : Type :=
  Quotient (MulAction.orbitRel G (RoundCircles × Y))

variable (G : Subgroup circleIsometries) {Y Z W : Type}
  [MulAction circleIsometries Y] [MulAction circleIsometries Z] [MulAction circleIsometries W]

/-- A subset is `G`-invariant. -/
def IsInvariant (A : Set Y) : Prop := ∀ g ∈ G, ∀ y ∈ A, g • y ∈ A

namespace Borel

/-- The class of a pair. -/
def mk (e : RoundCircles) (y : Y) : Borel G Y :=
  Quotient.mk (MulAction.orbitRel G (RoundCircles × Y)) (e, y)

theorem mk_surjective : Function.Surjective fun p : RoundCircles × Y ↦ mk G p.1 p.2 :=
  Quotient.mk_surjective

/-- Two pairs have the same class exactly when an element of `G` moves one to the other. -/
theorem mk_eq_iff {e e' : RoundCircles} {y y' : Y} :
    mk G e y = mk G e' y' ↔ ∃ g ∈ G, g • e' = e ∧ g • y' = y := by
  refine (Quotient.eq (r := MulAction.orbitRel G (RoundCircles × Y))).trans ?_
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g.1, g.2, congrArg Prod.fst hg, congrArg Prod.snd hg⟩
  · rintro ⟨g, hg, h1, h2⟩
    exact ⟨⟨g, hg⟩, Prod.ext h1 h2⟩

theorem mk_smul {g : circleIsometries} (hg : g ∈ G) (e : RoundCircles) (y : Y) :
    mk G (g • e) (g • y) = mk G e y := (mk_eq_iff G).2 ⟨g, hg, rfl, rfl⟩

variable [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]

instance : TopologicalSpace (Borel G Y) :=
  inferInstanceAs (TopologicalSpace (Quotient (MulAction.orbitRel G (RoundCircles × Y))))

theorem continuous_mk : Continuous fun p : RoundCircles × Y ↦ mk G p.1 p.2 := continuous_quot_mk

/-- The projection `E × Y → Y_G` is open. -/
theorem isOpenMap_mk [ContinuousConstSMul circleIsometries Y] :
    IsOpenMap fun p : RoundCircles × Y ↦ mk G p.1 p.2 := by
  have : ContinuousConstSMul G (RoundCircles × Y) :=
    ⟨fun g ↦ continuous_const_smul (g : circleIsometries)⟩
  exact isOpenMap_quotient_mk'_mul

/-- A continuous map out of the Borel construction. -/
def lift {T : Type} [TopologicalSpace T] (f : C(RoundCircles × Y, T))
    (hf : ∀ g ∈ G, ∀ e y, f (g • e, g • y) = f (e, y)) : C(Borel G Y, T) where
  toFun := Quotient.lift f (by
    rintro ⟨e, y⟩ ⟨e', y'⟩ h
    obtain ⟨g, hg, rfl, rfl⟩ := (mk_eq_iff G).1 (Quotient.sound h)
    exact hf g hg e' y')
  continuous_toFun := continuous_quot_lift _ f.continuous

@[simp] theorem lift_mk {T : Type} [TopologicalSpace T] (f : C(RoundCircles × Y, T))
    (hf : ∀ g ∈ G, ∀ e y, f (g • e, g • y) = f (e, y)) (e : RoundCircles) (y : Y) :
    lift G f hf (mk G e y) = f (e, y) := rfl

theorem hom_ext {T : Type} [TopologicalSpace T] {f g : C(Borel G Y, T)}
    (h : ∀ e y, f (mk G e y) = g (mk G e y)) : f = g :=
  ContinuousMap.ext fun z ↦ by obtain ⟨⟨e, y⟩, rfl⟩ := mk_surjective G z; exact h e y

/-! #### The part over an invariant subset -/

omit [TopologicalSpace Y] in
/-- The part of the Borel construction over a subset of `Y`. -/
def above (A : Set Y) : Set (Borel G Y) := {z | ∃ e : RoundCircles, ∃ y ∈ A, mk G e y = z}

omit [TopologicalSpace Y] in
theorem above_mono {A B : Set Y} (h : A ⊆ B) : above G A ⊆ above G B := by
  rintro z ⟨e, y, hy, rfl⟩
  exact ⟨e, y, h hy, rfl⟩

omit [TopologicalSpace Y] in
/-- For an invariant subset `A` the preimage of the part over `A` is `E × A`. -/
theorem mk_mem_above {A : Set Y} (hA : IsInvariant G A) {e : RoundCircles} {y : Y} :
    mk G e y ∈ above G A ↔ y ∈ A := by
  constructor
  · rintro ⟨e', y', hy', h⟩
    obtain ⟨g, hg, -, rfl⟩ := (mk_eq_iff G).1 h.symm
    exact hA g hg y' hy'
  · exact fun hy ↦ ⟨e, y, hy, rfl⟩

/-! #### Naturality -/

/-- The multiplication by one element of `O(2)`. -/
def _root_.RecipLen.smulMap [ContinuousConstSMul circleIsometries Y] (g : circleIsometries) :
    C(Y, Y) := ⟨fun y ↦ g • y, continuous_const_smul g⟩

/-- The map `Y_G → Z_G` induced by a `G`-equivariant map. -/
def map (f : C(Y, Z)) (hf : ∀ g ∈ G, ∀ y, f (g • y) = g • f y) : C(Borel G Y, Borel G Z) :=
  lift G ⟨fun p ↦ mk G p.1 (f p.2),
    (continuous_mk G).comp (continuous_fst.prodMk (f.continuous.comp continuous_snd))⟩
    fun g hg e y ↦ by
      change mk G (g • e) (f (g • y)) = mk G e (f y)
      rw [hf g hg, mk_smul G hg]

@[simp] theorem map_mk (f : C(Y, Z)) (hf : ∀ g ∈ G, ∀ y, f (g • y) = g • f y) (e : RoundCircles)
    (y : Y) : map G f hf (mk G e y) = mk G e (f y) := rfl

theorem map_id : map G (ContinuousMap.id Y) (fun _ _ _ ↦ rfl) = ContinuousMap.id _ :=
  hom_ext G fun _ _ ↦ rfl

theorem map_comp (f' : C(Z, W)) (hf' : ∀ g ∈ G, ∀ z, f' (g • z) = g • f' z) (f : C(Y, Z))
    (hf : ∀ g ∈ G, ∀ y, f (g • y) = g • f y) :
    map G (f'.comp f) (fun g hg y ↦ (congrArg f' (hf g hg y)).trans (hf' g hg _)) =
      (map G f' hf').comp (map G f hf) := hom_ext G fun _ _ ↦ rfl

theorem mapsTo_map (f : C(Y, Z)) (hf : ∀ g ∈ G, ∀ y, f (g • y) = g • f y) {A : Set Y} {A' : Set Z}
    (h : Set.MapsTo f A A') : Set.MapsTo (map G f hf) (above G A) (above G A') := by
  rintro _ ⟨e, y, hy, rfl⟩
  exact ⟨e, f y, h hy, rfl⟩

/-! #### Restriction to a subgroup -/

variable {G} {G' G'' : Subgroup circleIsometries}

/-- For `G ≤ G'` the projection `Y_G → Y_{G'}`. -/
def proj (h : G ≤ G') : C(Borel G Y, Borel G' Y) :=
  lift G ⟨fun p ↦ mk G' p.1 p.2, continuous_mk G'⟩ fun _ hg e y ↦ mk_smul G' (h hg) e y

@[simp] theorem proj_mk (h : G ≤ G') (e : RoundCircles) (y : Y) :
    proj h (mk G e y) = mk G' e y := rfl

theorem proj_refl : proj (le_refl G) = ContinuousMap.id (Borel G Y) := hom_ext G fun _ _ ↦ rfl

theorem proj_trans (h : G ≤ G') (h' : G' ≤ G'') :
    proj (Y := Y) (h.trans h') = (proj h').comp (proj h) := hom_ext G fun _ _ ↦ rfl

theorem mapsTo_proj (h : G ≤ G') (A : Set Y) : Set.MapsTo (proj h) (above G A) (above G' A) := by
  rintro _ ⟨e, y, hy, rfl⟩
  exact ⟨e, y, hy, rfl⟩

theorem proj_map (h : G ≤ G') (f : C(Y, Z)) (hf : ∀ g ∈ G', ∀ y, f (g • y) = g • f y) :
    (proj h).comp (map G f fun g hg ↦ hf g (h hg)) = (map G' f hf).comp (proj h) :=
  hom_ext G fun _ _ ↦ rfl

variable [ContinuousConstSMul circleIsometries Y] [ContinuousConstSMul circleIsometries Z]

/-! #### The part over an invariant subspace is its Borel construction -/

variable (G) in
/-- For an invariant subspace `A` of `Y`, the Borel construction of `A` is the part of `Y_G`
over `A`. -/
def aboveHomeo (A : SubMulAction circleIsometries Y) :
    Borel G A ≃ₜ above G (A : Set Y) :=
  let incl : C(A, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(Borel G A, Borel G Y) := map G incl fun _ _ _ ↦ rfl
  have hinv : IsInvariant G (A : Set Y) := fun g _ y hy ↦ A.smul_mem g hy
  have hf : ∀ z, f z ∈ above G (A : Set Y) := fun z ↦ by
    obtain ⟨⟨e, y⟩, rfl⟩ := mk_surjective G z
    exact ⟨e, y.1, y.2, rfl⟩
  let φ : Borel G A → above G (A : Set Y) := fun z ↦ ⟨f z, hf z⟩
  have hc : Continuous φ := f.continuous.subtype_mk hf
  have hb : Function.Bijective φ := by
    constructor
    · intro z z' h
      obtain ⟨⟨e, y⟩, rfl⟩ := mk_surjective G z
      obtain ⟨⟨e', y'⟩, rfl⟩ := mk_surjective G z'
      obtain ⟨g, hg, h1, h2⟩ := (mk_eq_iff G).1 (congrArg Subtype.val h)
      exact (mk_eq_iff G).2 ⟨g, hg, h1, Subtype.ext h2⟩
    · rintro ⟨_, e, y, hy, rfl⟩
      exact ⟨mk G e ⟨y, hy⟩, rfl⟩
  let q : RoundCircles × Y → Borel G Y := fun p ↦ mk G p.1 p.2
  let ψ : RoundCircles × A ≃ₜ q ⁻¹' above G (A : Set Y) :=
    { toFun := fun p ↦ ⟨(p.1, p.2.1), (mk_mem_above G hinv).2 p.2.2⟩
      invFun := fun p ↦ (p.1.1, ⟨p.1.2, (mk_mem_above G hinv).1 p.2⟩)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _) }
  have ho : IsOpenMap φ := by
    have h1 : IsOpenMap (φ ∘ fun p : RoundCircles × A ↦ mk G p.1 p.2) :=
      ((isOpenMap_mk G).restrictPreimage (above G (A : Set Y))).comp ψ.isOpenMap
    intro U hU
    have h2 := h1 _ (hU.preimage (continuous_mk G))
    rwa [Set.image_comp, Set.image_preimage_eq _ (mk_surjective G)] at h2
  (Equiv.ofBijective φ hb).toHomeomorphOfContinuousOpen hc ho

@[simp] theorem aboveHomeo_mk (A : SubMulAction circleIsometries Y) (e : RoundCircles) (y : A) :
    (aboveHomeo G A (mk G e y)).1 = mk G e y.1 := rfl

/-! #### The action of the normalizer -/

variable (G) in
/-- An element `g` of the normalizer of `G` acts on `Y_G` by `[e, y] ↦ [g e, g y]`. -/
def turn (g : circleIsometries) (hg : g ∈ Subgroup.normalizer (G : Set circleIsometries)) :
    C(Borel G Y, Borel G Y) :=
  lift G ⟨fun p ↦ mk G (g • p.1) (g • p.2), (continuous_mk G).comp
    ((continuous_fst.const_smul g).prodMk (continuous_snd.const_smul g))⟩
    fun h hh e y ↦ by
      change mk G (g • h • e) (g • h • y) = mk G (g • e) (g • y)
      have h1 : ∀ {T : Type} [MulAction circleIsometries T] (t : T),
          g • h • t = (g * h * g⁻¹) • g • t := fun t ↦ by simp [smul_smul]
      rw [h1 e, h1 y, mk_smul G ((Subgroup.mem_normalizer_iff.1 hg h).1 hh)]

variable (G) in
@[simp] theorem turn_mk (g : circleIsometries)
    (hg : g ∈ Subgroup.normalizer (G : Set circleIsometries)) (e : RoundCircles) (y : Y) :
    turn G g hg (mk G e y) = mk G (g • e) (g • y) := rfl

/-- The elements of `G` itself act trivially. -/
theorem turn_of_mem {g : circleIsometries} (h : g ∈ G) :
    turn (Y := Y) G g (Subgroup.le_normalizer h) = ContinuousMap.id _ :=
  hom_ext G fun e y ↦ mk_smul G h e y

theorem turn_mul {g h : circleIsometries}
    (hg : g ∈ Subgroup.normalizer (G : Set circleIsometries))
    (hh : h ∈ Subgroup.normalizer (G : Set circleIsometries)) :
    turn (Y := Y) G (g * h) (mul_mem hg hh) = (turn G g hg).comp (turn G h hh) :=
  hom_ext G fun e y ↦ by simp [mul_smul]

theorem mapsTo_turn {g : circleIsometries}
    (hg : g ∈ Subgroup.normalizer (G : Set circleIsometries)) {A : Set Y}
    (hA : ∀ y ∈ A, g • y ∈ A) : Set.MapsTo (turn G g hg) (above G A) (above G A) := by
  rintro _ ⟨e, y, hy, rfl⟩
  exact ⟨g • e, g • y, hA y hy, rfl⟩

theorem map_turn {g : circleIsometries}
    (hg : g ∈ Subgroup.normalizer (G : Set circleIsometries)) (f : C(Y, Z))
    (hf : ∀ g y, f (g • y) = g • f y) :
    (map G f fun g _ ↦ hf g).comp (turn G g hg) = (turn G g hg).comp (map G f fun g _ ↦ hf g) :=
  hom_ext G fun e y ↦ by simp [hf]

theorem proj_turn (h : G ≤ G') {g : circleIsometries}
    (hg : g ∈ Subgroup.normalizer (G : Set circleIsometries))
    (hg' : g ∈ Subgroup.normalizer (G' : Set circleIsometries)) :
    (proj h).comp (turn (Y := Y) G g hg) = (turn G' g hg').comp (proj h) :=
  hom_ext G fun _ _ ↦ rfl

/-- The projection of the Borel construction of the trivial group to `Y`. -/
def toBase : C(Borel (⊥ : Subgroup circleIsometries) Y, Y) :=
  lift ⊥ ⟨Prod.snd, continuous_snd⟩ fun g hg e y ↦ by
    obtain rfl := Subgroup.mem_bot.1 hg
    exact one_smul _ y

end Borel

/-! ### Relative Borel homology and cohomology -/

variable [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W] (k : Type) [Field k]

/-- Relative Borel homology `H_j^G(B, A; k)`, for subsets `A ⊆ B` of `Y`. -/
abbrev borelHomology {A B : Set Y} (h : A ⊆ B) (j : ℕ) : ModuleCat.{0} k :=
  relHomology k (Borel.above_mono G h) j

/-- Relative Borel cohomology `H^j_G(B, A; k)`, for subsets `A ⊆ B` of `Y`. -/
abbrev borelCohomology {A B : Set Y} (h : A ⊆ B) (j : ℕ) : Type :=
  relCohomology k (Borel.above_mono G h) j

section Naturality

variable {A B : Set Y} {A' B' : Set Z} {A'' B'' : Set W} (h : A ⊆ B) (h' : A' ⊆ B')
  (h'' : A'' ⊆ B'')

/-- The map in Borel homology induced by a `G`-equivariant map of pairs. -/
def borelHomologyMap (f : C(Y, Z)) (hf : ∀ g ∈ G, ∀ y, f (g • y) = g • f y)
    (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') (j : ℕ) :
    borelHomology G k h j →ₗ[k] borelHomology G k h' j :=
  relHomologyMapOf k (Borel.map G f hf) _ _ (Borel.mapsTo_map G f hf hA)
    (Borel.mapsTo_map G f hf hB) j

/-- The map in Borel cohomology induced by a `G`-equivariant map of pairs. -/
def borelCohomologyMap (f : C(Y, Z)) (hf : ∀ g ∈ G, ∀ y, f (g • y) = g • f y)
    (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') (j : ℕ) :
    borelCohomology G k h' j →ₗ[k] borelCohomology G k h j :=
  relCohomologyMapOf k (Borel.map G f hf) _ _ (Borel.mapsTo_map G f hf hA)
    (Borel.mapsTo_map G f hf hB) j

theorem borelHomologyMap_id (j : ℕ) :
    borelHomologyMap G k h h (ContinuousMap.id Y) (fun _ _ _ ↦ rfl) (Set.mapsTo_id A)
      (Set.mapsTo_id B) j = LinearMap.id :=
  relHomologyMapOf_of_eq_id k (Borel.map_id G) _ _ _ j

theorem borelCohomologyMap_id (j : ℕ) :
    borelCohomologyMap G k h h (ContinuousMap.id Y) (fun _ _ _ ↦ rfl) (Set.mapsTo_id A)
      (Set.mapsTo_id B) j = LinearMap.id :=
  relCohomologyMapOf_of_eq_id k (Borel.map_id G) _ _ _ j

theorem borelHomologyMap_comp (f' : C(Z, W)) (hf' : ∀ g ∈ G, ∀ z, f' (g • z) = g • f' z)
    (f : C(Y, Z)) (hf : ∀ g ∈ G, ∀ y, f (g • y) = g • f y) (hA : Set.MapsTo f A A')
    (hB : Set.MapsTo f B B') (hA' : Set.MapsTo f' A' A'') (hB' : Set.MapsTo f' B' B'') (j : ℕ) :
    borelHomologyMap G k h h'' (f'.comp f)
        (fun g hg y ↦ (congrArg f' (hf g hg y)).trans (hf' g hg _)) (hA'.comp hA) (hB'.comp hB) j =
      (borelHomologyMap G k h' h'' f' hf' hA' hB' j).comp
        (borelHomologyMap G k h h' f hf hA hB j) :=
  relHomologyMapOf_of_eq_comp k (Borel.map_comp G f' hf' f hf) _ _ _ _ _ _ _ _ _ j

theorem borelCohomologyMap_comp (f' : C(Z, W)) (hf' : ∀ g ∈ G, ∀ z, f' (g • z) = g • f' z)
    (f : C(Y, Z)) (hf : ∀ g ∈ G, ∀ y, f (g • y) = g • f y) (hA : Set.MapsTo f A A')
    (hB : Set.MapsTo f B B') (hA' : Set.MapsTo f' A' A'') (hB' : Set.MapsTo f' B' B'') (j : ℕ) :
    borelCohomologyMap G k h h'' (f'.comp f)
        (fun g hg y ↦ (congrArg f' (hf g hg y)).trans (hf' g hg _)) (hA'.comp hA) (hB'.comp hB) j =
      (borelCohomologyMap G k h h' f hf hA hB j).comp
        (borelCohomologyMap G k h' h'' f' hf' hA' hB' j) :=
  relCohomologyMapOf_of_eq_comp k (Borel.map_comp G f' hf' f hf) _ _ _ _ _ _ _ _ _ j

/-- The map in Borel cohomology is the dual of the map in Borel homology. -/
theorem borelCohomologyMap_eq_dualMap (f : C(Y, Z)) (hf : ∀ g ∈ G, ∀ y, f (g • y) = g • f y)
    (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') (j : ℕ) :
    borelCohomologyMap G k h h' f hf hA hB j =
      (borelHomologyMap G k h h' f hf hA hB j).dualMap :=
  relCohomologyMapOf_eq k _ _ _ _ _ j

variable {G} {G' G'' : Subgroup circleIsometries}

/-- The map `H_j^G(B, A; k) → H_j^{G'}(B, A; k)` for a subgroup `G ≤ G'`. -/
def borelHomologyProj (hG : G ≤ G') (j : ℕ) :
    borelHomology G k h j →ₗ[k] borelHomology G' k h j :=
  relHomologyMapOf k (Borel.proj hG) _ _ (Borel.mapsTo_proj hG A) (Borel.mapsTo_proj hG B) j

theorem borelHomologyProj_refl (j : ℕ) : borelHomologyProj k h (le_refl G) j = LinearMap.id :=
  relHomologyMapOf_of_eq_id k Borel.proj_refl _ _ _ j

theorem borelHomologyProj_trans (hG : G ≤ G') (hG' : G' ≤ G'') (j : ℕ) :
    borelHomologyProj k h (hG.trans hG') j =
      (borelHomologyProj k h hG' j).comp (borelHomologyProj k h hG j) :=
  relHomologyMapOf_of_eq_comp k (Borel.proj_trans hG hG') _ _ _ _ _ _ _ _ _ j

/-- The map to a larger group is natural for equivariant maps. -/
theorem borelHomologyProj_naturality (hG : G ≤ G') (f : C(Y, Z))
    (hf : ∀ g ∈ G', ∀ y, f (g • y) = g • f y) (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B')
    (j : ℕ) :
    (borelHomologyProj k h' hG j).comp
        (borelHomologyMap G k h h' f (fun g hg ↦ hf g (hG hg)) hA hB j) =
      (borelHomologyMap G' k h h' f hf hA hB j).comp (borelHomologyProj k h hG j) :=
  relHomologyMapOf_square k (Borel.proj_map hG f hf) _ _ _ _ _ _ _ _ _ _ _ _ j

/-- Restriction `H^j_{G'}(B, A; k) → H^j_G(B, A; k)` to a subgroup `G ≤ G'`. -/
def borelRestrict (hG : G ≤ G') (j : ℕ) :
    borelCohomology G' k h j →ₗ[k] borelCohomology G k h j :=
  relCohomologyMapOf k (Borel.proj hG) _ _ (Borel.mapsTo_proj hG A) (Borel.mapsTo_proj hG B) j

/-- Restriction in Borel cohomology is the dual of the map in Borel homology. -/
theorem borelRestrict_eq_dualMap (hG : G ≤ G') (j : ℕ) :
    borelRestrict k h hG j = (borelHomologyProj k h hG j).dualMap :=
  relCohomologyMapOf_eq k _ _ _ _ _ j

theorem borelRestrict_refl (j : ℕ) : borelRestrict k h (le_refl G) j = LinearMap.id :=
  relCohomologyMapOf_of_eq_id k Borel.proj_refl _ _ _ j

theorem borelRestrict_trans (hG : G ≤ G') (hG' : G' ≤ G'') (j : ℕ) :
    borelRestrict k h (hG.trans hG') j = (borelRestrict k h hG j).comp (borelRestrict k h hG' j) :=
  relCohomologyMapOf_of_eq_comp k (Borel.proj_trans hG hG') _ _ _ _ _ _ _ _ _ j

/-- Restriction to a subgroup is natural for equivariant maps. -/
theorem borelRestrict_naturality (hG : G ≤ G') (f : C(Y, Z))
    (hf : ∀ g ∈ G', ∀ y, f (g • y) = g • f y) (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B')
    (j : ℕ) :
    (borelRestrict k h hG j).comp (borelCohomologyMap G' k h h' f hf hA hB j) =
      (borelCohomologyMap G k h h' f (fun g hg ↦ hf g (hG hg)) hA hB j).comp
        (borelRestrict k h' hG j) :=
  relCohomologyMapOf_square k (Borel.proj_map hG f hf).symm _ _ _ _ _ _ _ _ _ _ _ _ j

variable [ContinuousConstSMul circleIsometries Y] [ContinuousConstSMul circleIsometries Z]

/-- The action of an element `g` of the normalizer of `G` on the Borel cohomology of a pair of
`g`-invariant subsets. -/
def borelTurn {g : circleIsometries} (hg : g ∈ Subgroup.normalizer (G : Set circleIsometries))
    (hA : ∀ y ∈ A, g • y ∈ A) (hB : ∀ y ∈ B, g • y ∈ B) (j : ℕ) :
    borelCohomology G k h j →ₗ[k] borelCohomology G k h j :=
  relCohomologyMapOf k (Borel.turn G g hg) _ _ (Borel.mapsTo_turn hg hA)
    (Borel.mapsTo_turn hg hB) j

/-- An element of order two acts by an involution. -/
theorem borelTurn_sq {g : circleIsometries} (hg2 : g * g = 1)
    (hg : g ∈ Subgroup.normalizer (G : Set circleIsometries))
    (hA : ∀ y ∈ A, g • y ∈ A) (hB : ∀ y ∈ B, g • y ∈ B) (j : ℕ) :
    (borelTurn k h hg hA hB j).comp (borelTurn k h hg hA hB j) = LinearMap.id := by
  exact relCohomologyMapOf_comp_eq_id k (Borel.hom_ext G fun e y ↦ by
    simp [smul_smul, hg2]) _ _ _ _ _ _ j

/-- The action of the normalizer is natural for equivariant maps. -/
theorem borelTurn_naturality {g : circleIsometries}
    (hg : g ∈ Subgroup.normalizer (G : Set circleIsometries)) (f : C(Y, Z))
    (hf : ∀ g y, f (g • y) = g • f y) (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B')
    (gA : ∀ y ∈ A, g • y ∈ A) (gB : ∀ y ∈ B, g • y ∈ B) (gA' : ∀ y ∈ A', g • y ∈ A')
    (gB' : ∀ y ∈ B', g • y ∈ B') (j : ℕ) :
    (borelTurn k h hg gA gB j).comp (borelCohomologyMap G k h h' f (fun g _ ↦ hf g) hA hB j) =
      (borelCohomologyMap G k h h' f (fun g _ ↦ hf g) hA hB j).comp
        (borelTurn k h' hg gA' gB' j) :=
  relCohomologyMapOf_square k (Borel.map_turn hg f hf) _ _ _ _ _ _ _ _ _ _ _ _ j

/-- The action of the normalizer commutes with restriction to a subgroup. -/
theorem borelTurn_restrict (hG : G ≤ G') {g : circleIsometries}
    (hg : g ∈ Subgroup.normalizer (G : Set circleIsometries))
    (hg' : g ∈ Subgroup.normalizer (G' : Set circleIsometries))
    (gA : ∀ y ∈ A, g • y ∈ A) (gB : ∀ y ∈ B, g • y ∈ B) (j : ℕ) :
    (borelTurn k h hg gA gB j).comp (borelRestrict k h hG j) =
      (borelRestrict k h hG j).comp (borelTurn k h hg' gA gB j) :=
  relCohomologyMapOf_square k (Borel.proj_turn hG hg hg') _ _ _ _ _ _ _ _ _ _ _ _ j

/-! ### The action on ordinary relative cohomology -/

/-- The action of an element `g` of `O(2)` on the ordinary relative cohomology of a pair of
`g`-invariant subsets. -/
def cohomologyTurn (g : circleIsometries) (hA : ∀ y ∈ A, g • y ∈ A) (hB : ∀ y ∈ B, g • y ∈ B)
    (j : ℕ) : relCohomology k h j →ₗ[k] relCohomology k h j :=
  relCohomologyMapOf k (smulMap g) h h hA hB j

theorem cohomologyTurn_sq {g : circleIsometries} (hg2 : g * g = 1) (hA : ∀ y ∈ A, g • y ∈ A)
    (hB : ∀ y ∈ B, g • y ∈ B) (j : ℕ) :
    (cohomologyTurn k h g hA hB j).comp (cohomologyTurn k h g hA hB j) = LinearMap.id :=
  relCohomologyMapOf_comp_eq_id k (ContinuousMap.ext fun y ↦ by
    simp [smulMap, smul_smul, hg2]) _ _ _ _ _ _ j

theorem cohomologyTurn_naturality {g : circleIsometries} (f : C(Y, Z))
    (hf : ∀ y, f (g • y) = g • f y) (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B')
    (gA : ∀ y ∈ A, g • y ∈ A) (gB : ∀ y ∈ B, g • y ∈ B) (gA' : ∀ y ∈ A', g • y ∈ A')
    (gB' : ∀ y ∈ B', g • y ∈ B') (j : ℕ) :
    (cohomologyTurn k h g gA gB j).comp (relCohomologyMapOf k f h h' hA hB j) =
      (relCohomologyMapOf k f h h' hA hB j).comp (cohomologyTurn k h' g gA' gB' j) :=
  relCohomologyMapOf_square k (ContinuousMap.ext hf) _ _ _ _ _ _ _ _ _ _ _ _ j

end Naturality

end Borel

/-! ### The Borel construction of the free loop space -/

namespace FinslerMetric

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

/-- The energy sublevels are invariant under every subgroup of `O(2)`. -/
theorem isInvariant_sublevel (G : Subgroup circleIsometries) (a : ℝ≥0∞) :
    IsInvariant G (F.sublevel a) := fun g _ _ h ↦ F.smul_mem_sublevel a g h

/-- The set of constant loops is invariant under every subgroup of `O(2)`. -/
theorem isInvariant_constantLoops (G : Subgroup circleIsometries) :
    IsInvariant G F.constantLoops := fun g _ _ h ↦ F.smul_mem_constantLoops g h

/-- The energy sublevel as an invariant subspace of the free loop space. -/
def sublevelAction (a : ℝ≥0∞) : SubMulAction circleIsometries F.LoopSpace where
  carrier := F.sublevel a
  smul_mem' g _ h := F.smul_mem_sublevel a g h

/-- The constant loops as an invariant subspace of the free loop space. -/
def constantAction : SubMulAction circleIsometries F.LoopSpace where
  carrier := F.constantLoops
  smul_mem' g _ h := F.smul_mem_constantLoops g h

variable {H H' : Subgroup (ParamCircle ≃ₜ ParamCircle)} (hH : H ≤ circleIsometries)
  (hH' : H' ≤ circleIsometries)

include hH in
/-- **The equivalence relation of the Borel space of loops is the orbit relation of the action.** -/
theorem borelSetoid_eq : F.borelSetoid H =
    MulAction.orbitRel (H.subgroupOf circleIsometries) (RoundCircles × F.LoopSpace) := by
  refine Setoid.ext fun p q ↦ ?_
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, hg, h1, h2⟩
    have hs : ∀ t, g (g.symm t) = t := g.apply_symm_apply
    exact ⟨⟨⟨g, hH hg⟩, hg⟩, Prod.ext
      (Subtype.ext (ContinuousMap.ext fun t ↦ (h1 (g.symm t)).trans (congrArg p.1.1 (hs t))))
      (Subtype.ext (ContinuousMap.ext fun t ↦ (h2 (g.symm t)).trans (congrArg p.2.1 (hs t))))⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g.1.1, g.2, fun t ↦ (congrArg q.1.1 (app_inv_app g.1 t)).symm,
      fun t ↦ (congrArg q.2.1 (app_inv_app g.1 t)).symm⟩

/-- **The Borel space of loops is the Borel construction of the action on the loop space.** -/
def borelHomeo : F.BorelSpace H ≃ₜ Borel (H.subgroupOf circleIsometries) F.LoopSpace where
  toFun := Quotient.map' id fun p q h ↦ by rw [F.borelSetoid_eq hH] at h; exact h
  invFun := Quotient.map' id fun p q h ↦ by rw [F.borelSetoid_eq hH]; exact h
  left_inv z := by induction z using Quotient.inductionOn; rfl
  right_inv z := by induction z using Quotient.inductionOn; rfl
  continuous_toFun := Continuous.quotient_map' continuous_id _
  continuous_invFun := Continuous.quotient_map' continuous_id _

/-- The class of a pair (round circle, loop) in the Borel space. -/
def borelMk (H : Subgroup (ParamCircle ≃ₜ ParamCircle)) (e : RoundCircles) (γ : F.LoopSpace) :
    F.BorelSpace H := Quotient.mk (F.borelSetoid H) (e, γ)

@[simp] theorem borelHomeo_mk (e : RoundCircles) (γ : F.LoopSpace) :
    F.borelHomeo hH (F.borelMk H e γ) = Borel.mk _ e γ := rfl

@[simp] theorem borelHomeo_symm_mk (e : RoundCircles) (γ : F.LoopSpace) :
    (F.borelHomeo hH).symm (Borel.mk _ e γ) = F.borelMk H e γ := rfl

theorem borelSpace_hom_ext {T : Type} [TopologicalSpace T] {f g : C(F.BorelSpace H, T)}
    (h : ∀ e γ, f (F.borelMk H e γ) = g (F.borelMk H e γ)) : f = g :=
  ContinuousMap.ext fun z ↦ by
    induction z using Quotient.inductionOn with | h p => exact h p.1 p.2

theorem mapsTo_borelHomeo (A : Set F.LoopSpace) :
    Set.MapsTo (F.borelHomeo hH) (F.borelSet H A)
      (Borel.above (H.subgroupOf circleIsometries) A) := by
  rintro _ ⟨e, γ, hγ, rfl⟩
  exact ⟨e, γ, hγ, rfl⟩

theorem mapsTo_borelHomeo_symm (A : Set F.LoopSpace) :
    Set.MapsTo (F.borelHomeo hH).symm (Borel.above (H.subgroupOf circleIsometries) A)
      (F.borelSet H A) := by
  rintro _ ⟨e, γ, hγ, rfl⟩
  exact ⟨e, γ, hγ, rfl⟩

variable (k : Type) [Field k] {a b : ℝ≥0∞} (ha : 0 < a) (hab : a ≤ b)

/-- The two definitions of `H^j_G(X_a, M; k)` agree. -/
def levelBorelEquiv (j : ℕ) :
    borelCohomology (H.subgroupOf circleIsometries) k (F.constantLoops_subset ha) j ≃ₗ[k]
      F.levelBorelCohomology H k ha j :=
  relCohomologyEquivOf k (F.borelHomeo hH) _ _ (F.mapsTo_borelHomeo hH _)
    (F.mapsTo_borelHomeo hH _) (F.mapsTo_borelHomeo_symm hH _) (F.mapsTo_borelHomeo_symm hH _) j

theorem levelBorelEquiv_coe (j : ℕ) :
    (F.levelBorelEquiv hH k ha j).toLinearMap =
      relCohomologyMapOf k (F.borelHomeo hH : C(F.BorelSpace H, Borel _ F.LoopSpace)) _ _
        (F.mapsTo_borelHomeo hH _) (F.mapsTo_borelHomeo hH _) j := rfl

theorem mapsTo_borelProj (h : H ≤ H') (A : Set F.LoopSpace) :
    Set.MapsTo (F.borelProj h) (F.borelSet H A) (F.borelSet H' A) := by
  rintro _ ⟨e, γ, hγ, rfl⟩
  exact ⟨e, γ, hγ, rfl⟩

theorem levelRestrict_eq (h : H ≤ H') (j : ℕ) :
    F.levelRestrict h k ha j = relCohomologyMapOf k (F.borelProj h) _ _
      (F.mapsTo_borelProj h _) (F.mapsTo_borelProj h _) j := by
  rw [relCohomologyMapOf_eq]; rfl

/-- The comparison is compatible with restriction to a lower level. -/
theorem levelBorelEquiv_levelBorelMap (j : ℕ) :
    (F.levelBorelMap H k ha hab j).comp
        (F.levelBorelEquiv hH k (ha.trans_le hab) j).toLinearMap =
      (F.levelBorelEquiv hH k ha j).toLinearMap.comp
        (borelCohomologyMap (H.subgroupOf circleIsometries) k (F.constantLoops_subset ha)
          (F.constantLoops_subset (ha.trans_le hab)) (ContinuousMap.id _) (fun _ _ _ ↦ rfl)
          (Set.mapsTo_id _) (F.sublevel_mono hab) j) := by
  have e : (F.borelHomeo hH : C(F.BorelSpace H, Borel _ F.LoopSpace)).comp (ContinuousMap.id _) =
      (Borel.map (H.subgroupOf circleIsometries) (ContinuousMap.id F.LoopSpace)
        fun _ _ _ ↦ rfl).comp (F.borelHomeo hH : C(F.BorelSpace H, Borel _ F.LoopSpace)) :=
    F.borelSpace_hom_ext fun _ _ ↦ rfl
  rw [levelBorelMap, relCohomologyMap_eq_mapOf, levelBorelEquiv_coe, levelBorelEquiv_coe]
  exact relCohomologyMapOf_square k e _ _ _ _ _ _ _ _ _ _ _ _ j

/-- The comparison is compatible with restriction to a subgroup. -/
theorem levelBorelEquiv_levelRestrict (h : H ≤ H') (j : ℕ) :
    (F.levelRestrict h k ha j).comp (F.levelBorelEquiv hH' k ha j).toLinearMap =
      (F.levelBorelEquiv hH k ha j).toLinearMap.comp
        (borelRestrict k (F.constantLoops_subset ha) (Subgroup.comap_mono h) j) := by
  have h' : H.subgroupOf circleIsometries ≤ H'.subgroupOf circleIsometries :=
    Subgroup.comap_mono h
  have e : (F.borelHomeo hH' : C(F.BorelSpace H',
        Borel (H'.subgroupOf circleIsometries) F.LoopSpace)).comp (F.borelProj h) =
      (Borel.proj h').comp (F.borelHomeo hH : C(F.BorelSpace H,
        Borel (H.subgroupOf circleIsometries) F.LoopSpace)) :=
    F.borelSpace_hom_ext fun _ _ ↦ rfl
  rw [levelRestrict_eq, levelBorelEquiv_coe, levelBorelEquiv_coe]
  exact relCohomologyMapOf_square k e _ _ _ _ _ _ _ _ _ _ _ _ j

/-! ### The reversal on the cohomology of the energy sublevels -/

/-- The involution of `H^j(X_a, M; k)` given by the reversal of loops. -/
def levelReversal (j : ℕ) :
    relCohomology k (F.constantLoops_subset ha) j →ₗ[k]
      relCohomology k (F.constantLoops_subset ha) j :=
  cohomologyTurn k (F.constantLoops_subset ha) rev (fun _ ↦ F.smul_mem_constantLoops rev)
    (fun _ ↦ F.smul_mem_sublevel a rev) j

/-- The reversal squares to the identity on `H^j(X_a, M; k)`. -/
theorem levelReversal_sq (j : ℕ) :
    (F.levelReversal k ha j).comp (F.levelReversal k ha j) = LinearMap.id :=
  cohomologyTurn_sq k _ rev_mul_self _ _ j

/-- The restriction `H^j(X_b, M; k) → H^j(X_a, M; k)` for `a ≤ b`. -/
def levelCohomologyMap (j : ℕ) :
    relCohomology k (F.constantLoops_subset (ha.trans_le hab)) j →ₗ[k]
      relCohomology k (F.constantLoops_subset ha) j :=
  relCohomologyMap k _ _ subset_rfl (F.sublevel_mono hab) j

/-- The reversal commutes with the restriction between levels. -/
theorem levelReversal_levelCohomologyMap (j : ℕ) :
    (F.levelReversal k ha j).comp (F.levelCohomologyMap k ha hab j) =
      (F.levelCohomologyMap k ha hab j).comp (F.levelReversal k (ha.trans_le hab) j) := by
  rw [levelCohomologyMap, relCohomologyMap_eq_mapOf]
  exact cohomologyTurn_naturality k _ _ (ContinuousMap.id _) (fun _ ↦ rfl) _ _ _ _ _ _ j

/-- The rotations form a subgroup of `O(2)`. -/
theorem _root_.RecipLen.rotations_le : rotations ≤ circleIsometries :=
  fun _ ⟨s, hs⟩ ↦ ⟨s, .inl hs⟩

/-- The rotations form a normal subgroup of `O(2)`. -/
instance _root_.RecipLen.rotations_normal : (rotations.subgroupOf circleIsometries).Normal where
  conj_mem := by
    rintro h ⟨s, hs⟩ g
    have hs' : h = rot s := circleIsometries_ext hs
    subst hs'
    obtain ⟨r, rfl | rfl⟩ := eq_rot_or g
    · exact ⟨s, fun t ↦ by
        change app (rot r * rot s * (rot r)⁻¹) t = _
        simp only [rot_inv, app_mul, app_rot]; abel⟩
    · exact ⟨-s, fun t ↦ by
        change app (rot r * rev * rot s * (rot r * rev)⁻¹) t = _
        simp only [mul_inv_rev, rev_inv, rot_inv, app_mul, app_rot, app_rev]; abel⟩

/-- An element `g` of the normalizer of `H` acts on the Borel space by `[e, γ] ↦ [g e, g γ]`. -/
def borelSpaceTurn (g : circleIsometries) (hg : g ∈ Subgroup.normalizer
    (H.subgroupOf circleIsometries : Set circleIsometries)) : C(F.BorelSpace H, F.BorelSpace H) :=
  ((F.borelHomeo hH).symm : C(Borel (H.subgroupOf circleIsometries) F.LoopSpace, F.BorelSpace H)).comp
    ((Borel.turn _ g hg).comp
      (F.borelHomeo hH : C(F.BorelSpace H, Borel (H.subgroupOf circleIsometries) F.LoopSpace)))

@[simp] theorem borelSpaceTurn_mk (g : circleIsometries) (hg : g ∈ Subgroup.normalizer
    (H.subgroupOf circleIsometries : Set circleIsometries)) (e : RoundCircles) (γ : F.LoopSpace) :
    F.borelSpaceTurn hH g hg (F.borelMk H e γ) = F.borelMk H (g • e) (g • γ) := rfl

theorem mapsTo_borelSpaceTurn (g : circleIsometries) (hg : g ∈ Subgroup.normalizer
    (H.subgroupOf circleIsometries : Set circleIsometries)) {A : Set F.LoopSpace}
    (hA : ∀ γ ∈ A, g • γ ∈ A) :
    Set.MapsTo (F.borelSpaceTurn hH g hg) (F.borelSet H A) (F.borelSet H A) := by
  rintro _ ⟨e, γ, hγ, rfl⟩
  exact ⟨g • e, g • γ, hA γ hγ, rfl⟩

/-- The involution of `H^j_G(X_a, M; k)` given by the reversal, for a subgroup `G` of `O(2)` which
is normalized by the reversal. -/
def levelBorelReversal (hr : rev ∈ Subgroup.normalizer
    (H.subgroupOf circleIsometries : Set circleIsometries)) (j : ℕ) :
    F.levelBorelCohomology H k ha j →ₗ[k] F.levelBorelCohomology H k ha j :=
  relCohomologyMapOf k (F.borelSpaceTurn hH rev hr) _ _
    (F.mapsTo_borelSpaceTurn hH rev hr fun _ ↦ F.smul_mem_constantLoops rev)
    (F.mapsTo_borelSpaceTurn hH rev hr fun _ ↦ F.smul_mem_sublevel a rev) j

section Reversal

variable (hr : rev ∈ Subgroup.normalizer (H.subgroupOf circleIsometries : Set circleIsometries))
  (hr' : rev ∈ Subgroup.normalizer (H'.subgroupOf circleIsometries : Set circleIsometries))

/-- The reversal squares to the identity on `H^j_G(X_a, M; k)`. -/
theorem levelBorelReversal_sq (j : ℕ) :
    (F.levelBorelReversal hH k ha hr j).comp (F.levelBorelReversal hH k ha hr j) =
      LinearMap.id :=
  relCohomologyMapOf_comp_eq_id k (F.borelSpace_hom_ext fun e γ ↦ by
    simp [smul_smul, rev_mul_self]) _ _ _ _ _ _ j

/-- The reversal commutes with the restriction between levels, in Borel cohomology. -/
theorem levelBorelReversal_levelBorelMap (j : ℕ) :
    (F.levelBorelReversal hH k ha hr j).comp (F.levelBorelMap H k ha hab j) =
      (F.levelBorelMap H k ha hab j).comp
        (F.levelBorelReversal hH k (ha.trans_le hab) hr j) := by
  have e : (ContinuousMap.id _).comp (F.borelSpaceTurn hH rev hr) =
      (F.borelSpaceTurn hH rev hr).comp (ContinuousMap.id _) := rfl
  rw [levelBorelMap, relCohomologyMap_eq_mapOf]
  exact relCohomologyMapOf_square k e _ _ _ _ _ _ _ _ _ _ _ _ j

/-- The reversal commutes with the restriction to a subgroup. -/
theorem levelBorelReversal_levelRestrict (h : H ≤ H') (j : ℕ) :
    (F.levelBorelReversal hH k ha hr j).comp (F.levelRestrict h k ha j) =
      (F.levelRestrict h k ha j).comp (F.levelBorelReversal hH' k ha hr' j) := by
  have e : (F.borelProj h).comp (F.borelSpaceTurn hH rev hr) =
      (F.borelSpaceTurn hH' rev hr').comp (F.borelProj h) :=
    F.borelSpace_hom_ext fun _ _ ↦ rfl
  rw [levelRestrict_eq]
  exact relCohomologyMapOf_square k e _ _ _ _ _ _ _ _ _ _ _ _ j

/-- The reversal agrees with the action of the normalizer on the Borel cohomology of the pair. -/
theorem levelBorelEquiv_levelBorelReversal (j : ℕ) :
    (F.levelBorelReversal hH k ha hr j).comp (F.levelBorelEquiv hH k ha j).toLinearMap =
      (F.levelBorelEquiv hH k ha j).toLinearMap.comp
        (borelTurn k (F.constantLoops_subset ha) hr (fun _ ↦ F.smul_mem_constantLoops rev)
          (fun _ ↦ F.smul_mem_sublevel a rev) j) := by
  have e : (F.borelHomeo hH : C(F.BorelSpace H, Borel _ F.LoopSpace)).comp
        (F.borelSpaceTurn hH rev hr) =
      (Borel.turn _ rev hr).comp (F.borelHomeo hH : C(F.BorelSpace H, Borel _ F.LoopSpace)) :=
    F.borelSpace_hom_ext fun _ _ ↦ rfl
  rw [levelBorelEquiv_coe]
  exact relCohomologyMapOf_square k e _ _ _ _ _ _ _ _ _ _ _ _ j

end Reversal

theorem _root_.RecipLen.rev_mem_normalizer_rotations : rev ∈ Subgroup.normalizer
    (rotations.subgroupOf circleIsometries : Set circleIsometries) := by
  rw [Subgroup.normalizer_eq_top]; trivial

theorem _root_.RecipLen.rev_mem_normalizer_bot : rev ∈ Subgroup.normalizer
    ((⊥ : Subgroup (ParamCircle ≃ₜ ParamCircle)).subgroupOf circleIsometries :
      Set circleIsometries) := by
  rw [Subgroup.bot_subgroupOf, Subgroup.normalizer_eq_top]; trivial

/-- The restriction from the circle to the trivial group commutes with the reversal. -/
theorem circleReversal_levelRestrict (j : ℕ) :
    (F.levelBorelReversal bot_le k ha rev_mem_normalizer_bot j).comp
        (F.levelRestrict (bot_le : ⊥ ≤ rotations) k ha j) =
      (F.levelRestrict (bot_le : ⊥ ≤ rotations) k ha j).comp
        (F.levelBorelReversal rotations_le k ha rev_mem_normalizer_rotations j) :=
  F.levelBorelReversal_levelRestrict bot_le rotations_le k ha _ _ bot_le j

/-- The involution of the circle-equivariant group `H^j_T(X_a, M; k)` given by the reversal. -/
def circleReversal (j : ℕ) :
    F.levelBorelCohomology rotations k ha j →ₗ[k] F.levelBorelCohomology rotations k ha j :=
  F.levelBorelReversal rotations_le k ha rev_mem_normalizer_rotations j

/-- The reversal squares to the identity on `H^j_T(X_a, M; k)`. -/
theorem circleReversal_sq (j : ℕ) :
    (F.circleReversal k ha j).comp (F.circleReversal k ha j) = LinearMap.id :=
  F.levelBorelReversal_sq rotations_le k ha _ j

/-- The reversal commutes with `H^j_T(X_b, M; k) → H^j_T(X_a, M; k)`. -/
theorem circleReversal_levelBorelMap (j : ℕ) :
    (F.circleReversal k ha j).comp (F.levelBorelMap rotations k ha hab j) =
      (F.levelBorelMap rotations k ha hab j).comp (F.circleReversal k (ha.trans_le hab) j) :=
  F.levelBorelReversal_levelBorelMap rotations_le k ha hab _ j

/-! ### The Borel space of the trivial group and the loop space -/

/-- The projection of the Borel space of the trivial group to the free loop space. -/
def borelToBase : C(F.BorelSpace ⊥, F.LoopSpace) where
  toFun := Quotient.lift (fun p : RoundCircles × F.LoopSpace ↦ p.2) (by
    rintro p q ⟨g, hg, -, h⟩
    obtain rfl := Subgroup.mem_bot.1 hg
    exact F.loopSpace_ext fun t ↦ (h t).symm)
  continuous_toFun := continuous_quot_lift _ continuous_snd

/-- The map from ordinary cohomology to the Borel cohomology of the trivial group. -/
def levelFromBase (j : ℕ) :
    relCohomology k (F.constantLoops_subset ha) j →ₗ[k] F.levelBorelCohomology ⊥ k ha j :=
  relCohomologyMapOf k F.borelToBase _ _ (by rintro _ ⟨e, γ, hγ, rfl⟩; exact hγ)
    (by rintro _ ⟨e, γ, hγ, rfl⟩; exact hγ) j

/-- The map from ordinary cohomology commutes with the reversal. -/
theorem levelFromBase_reversal (j : ℕ) :
    (F.levelBorelReversal bot_le k ha rev_mem_normalizer_bot j).comp (F.levelFromBase k ha j) =
      (F.levelFromBase k ha j).comp (F.levelReversal k ha j) := by
  have e : F.borelToBase.comp (F.borelSpaceTurn bot_le rev rev_mem_normalizer_bot) =
      (smulMap rev).comp F.borelToBase := F.borelSpace_hom_ext fun _ _ ↦ rfl
  exact relCohomologyMapOf_square k e _ _ _ _ _ _ _ _ _ _ _ _ j

end FinslerMetric

end RecipLen
