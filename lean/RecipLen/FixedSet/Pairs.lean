-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.FixedSet.Inputs
public import RecipLen.Equivariant.Induced
public import RecipLen.Section3.Triple
public import RecipLen.Sphere3.Theory

/-!
The part of a Borel space over an invariant subset as an open quotient; equivariant retractions;
the exact sequences used for the fixed set.
-/

@[expose] public section

open scoped unitInterval

noncomputable section

namespace RecipLen

/-! ### Relative groups -/

section Groups

variable {X : Type} [TopologicalSpace X] {k : Type} [Field k]

/-- The groups of a pair do not depend on the ambient space. -/
theorem subsingleton_of_subtype {A B : Set X} (h : A ⊆ B) (q : ℕ)
    (h0 : Subsingleton (relHomology k (Set.subset_univ {x : B | x.1 ∈ A}) q)) :
    Subsingleton (relHomology k h q) :=
  (relMap_bijective k (Set.subset_univ {x : B | x.1 ∈ A}) h
    (⟨fun x ↦ x.1, by fun_prop⟩ : C((Set.univ : Set B), B)) (fun _ hx ↦ hx)
    ⟨fun x ↦ ⟨x, trivial⟩, by fun_prop⟩ (fun _ hx ↦ hx) rfl rfl q).2.subsingleton

/-- `H_q(C, A) = 0` when the groups of `(B, A)` and `(C, B)` vanish. -/
theorem subsingleton_triple {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C) (q : ℕ)
    (h1 : Subsingleton (relHomology k hAB q)) (h2 : Subsingleton (relHomology k hBC q)) :
    Subsingleton (relHomology k (hAB.trans hBC) q) :=
  (relHomologyMap_injective_of_subsingleton k hAB hBC q).subsingleton

/-- `H_{q+1}(B, A) = 0` when the groups of `B` in degree `q + 1` and of `A` in degree `q` vanish. -/
theorem subsingleton_of_absolute {A B : Set X} (hAB : A ⊆ B) (q : ℕ)
    (h1 : Subsingleton (relHomology k (Set.empty_subset B) (q + 1)))
    (h2 : Subsingleton (relHomology k (Set.empty_subset A) q)) :
    Subsingleton (relHomology k hAB (q + 1)) := by
  refine relHomology_subsingleton_of k (Set.empty_subset A) hAB (q + 1)
    (fun x ↦ ⟨0, h1.elim _ _⟩) ?_
  rintro i hi
  obtain rfl : q = i := by omega
  exact (Submodule.eq_bot_iff _).2 fun x _ ↦ h2.elim _ _

end Groups

/-! ### The part over an invariant subset -/

section Onto

variable (G : Subgroup circleIsometries) {Y : Type} [TopologicalSpace Y]
  [MulAction circleIsometries Y] {X : Type} [TopologicalSpace X] (i : C(X, Y)) {A : Set Y}
  (hA : Set.range i = A)

/-- For a space `X` embedded in `Y` with image `A`, the map from `E × X` to the part over `A`. -/
def ontoAbove : C(RoundCircles × X, Borel.above G A) where
  toFun p := ⟨Borel.mk G p.1 (i p.2), p.1, i p.2, hA ▸ ⟨p.2, rfl⟩, rfl⟩
  continuous_toFun := ((Borel.continuous_mk G).comp (f := fun p : RoundCircles × X ↦ (p.1, i p.2))
    (by fun_prop)).subtype_mk _

theorem ontoAbove_eq_iff {p p' : RoundCircles × X} :
    ontoAbove G i hA p = ontoAbove G i hA p' ↔ ∃ g ∈ G, g • p'.1 = p.1 ∧ g • i p'.2 = i p.2 :=
  Subtype.ext_iff.trans (Borel.mk_eq_iff G)

variable [ContinuousConstSMul circleIsometries Y]

/-- This map is an open quotient map. -/
theorem isOpenQuotientMap_ontoAbove (hi : Topology.IsEmbedding i) (iA : IsInvariant G A) :
    IsOpenQuotientMap (ontoAbove G i hA) := by
  refine ⟨?_, (ontoAbove G i hA).continuous, ?_⟩
  · rintro ⟨_, e, y, hy, rfl⟩
    rw [← hA] at hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨(e, x), rfl⟩
  · intro O hO
    have hemb : Topology.IsEmbedding fun p : RoundCircles × X ↦ (p.1, i p.2) :=
      Topology.IsEmbedding.id.prodMap hi
    obtain ⟨O', hO', rfl⟩ := hemb.isOpen_iff.1 hO
    have e : ontoAbove G i hA '' ((fun p : RoundCircles × X ↦ (p.1, i p.2)) ⁻¹' O') =
        Subtype.val ⁻¹' ((fun p : RoundCircles × Y ↦ Borel.mk G p.1 p.2) '' O') := by
      ext z
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(p.1, i p.2), hp, rfl⟩
      · rintro ⟨⟨e, y⟩, hp, h⟩
        have hy : y ∈ A := (Borel.mk_mem_above G iA (e := e)).1 (by
          change Borel.mk G e y = z.1 at h
          rw [h]; exact z.2)
        rw [← hA] at hy
        obtain ⟨x, rfl⟩ := hy
        exact ⟨(e, x), hp, Subtype.ext h⟩
    rw [e]
    exact (Borel.isOpenMap_mk G _ hO').preimage continuous_subtype_val

variable {k : Type} [Field k]

include hA in
/-- **Step 1.** An equivariant homotopy of `A` from the identity to a map into `S ⊆ A`, which keeps
`S`, makes the Borel groups of `(A, S)` vanish. -/
theorem subsingleton_of_retraction (hom : HomotopyInvariance k) (hi : Topology.IsEmbedding i)
    (iA : IsInvariant G A) {S : Set Y} (hS : S ⊆ A) (iS : IsInvariant G S) (K : C(I × X, X))
    (K0 : ∀ x, K (0, x) = x) (K1 : ∀ x, i (K (1, x)) ∈ S)
    (KS : ∀ s x, i x ∈ S → i (K (s, x)) ∈ S)
    (Keq : ∀ g ∈ G, ∀ s x x', i x' = g • i x → i (K (s, x')) = g • i (K (s, x))) (q : ℕ) :
    Subsingleton (borelHomology G k hS q) := by
  have hq := isOpenQuotientMap_ontoAbove G i hA hi iA
  let T := Borel.above G A
  let f : C(I × (RoundCircles × X), T) :=
    ⟨fun p ↦ ontoAbove G i hA (p.2.1, K (p.1, p.2.2)), by fun_prop⟩
  let Q : C(I × (RoundCircles × X), I × T) := ⟨Prod.map id (ontoAbove G i hA), by fun_prop⟩
  have hQ : Topology.IsQuotientMap Q := (IsOpenQuotientMap.id.prodMap hq).isQuotientMap
  have hfac : Function.FactorsThrough f Q := by
    rintro ⟨s, p⟩ ⟨s', p'⟩ h
    obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
    obtain ⟨g, hg, h1, h2⟩ := (ontoAbove_eq_iff G i hA).1 h
    exact (ontoAbove_eq_iff G i hA).2 ⟨g, hg, h1, (Keq g hg s _ _ h2.symm).symm⟩
  let Φ : C(I × T, T) := hQ.lift f hfac
  have hΦ : ∀ s p, Φ (s, ontoAbove G i hA p) = ontoAbove G i hA (p.1, K (s, p.2)) := fun s p ↦
    DFunLike.congr_fun (hQ.lift_comp f hfac) (s, p)
  let S' : Set T := {z | z.1 ∈ Borel.above G S}
  have hS' : ∀ p, ontoAbove G i hA p ∈ S' ↔ i p.2 ∈ S := fun p ↦ Borel.mk_mem_above G iS
  let r : C(T, T) := ⟨fun z ↦ Φ (1, z), by fun_prop⟩
  have rS : ∀ z, r z ∈ S' := fun z ↦ by
    obtain ⟨p, rfl⟩ := hq.surjective z
    change Φ (1, _) ∈ S'
    rw [hΦ, hS']
    exact K1 _
  have mS : Set.MapsTo r S' S' := fun z _ ↦ rS z
  have mT : Set.MapsTo r Set.univ S' := fun z _ ↦ rS z
  have mU : Set.MapsTo r Set.univ Set.univ := Set.mapsTo_univ _ _
  refine subsingleton_of_subtype _ q ?_
  have e1 := hom T T (ContinuousMap.id T) r Φ
    (fun z ↦ by
      obtain ⟨p, rfl⟩ := hq.surjective z
      rw [hΦ, K0]; rfl)
    (fun _ ↦ rfl) (Set.subset_univ S') (Set.subset_univ S')
    (fun s z hz ↦ by
      obtain ⟨p, rfl⟩ := hq.surjective z
      rw [hΦ, hS']
      exact KS s _ ((hS' p).1 hz))
    (fun _ _ _ ↦ trivial) (Set.mapsTo_id _) (Set.mapsTo_id _) mS mU q
  refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  have e2 := LinearMap.congr_fun (relHomologyMapOf_id k (Set.subset_univ S') (Set.mapsTo_id _)
    (Set.mapsTo_id _) q) z
  have hself := subsingleton_relHomology_self k S' q
  have e3 : relHomologyMapOf k r (Set.subset_univ S') (Set.subset_univ S') mS mU q z =
      relHomologyMap k (subset_refl S') (Set.subset_univ S') subset_rfl (Set.subset_univ S') q
        (relHomologyMapOf k r (Set.subset_univ S') (subset_refl S') mS mT q z) :=
    (mapOf_mapOf k r (ContinuousMap.id T) (Set.subset_univ S') (subset_refl S') (Set.subset_univ S')
      mS mT (mapsTo_id_of_subset subset_rfl) (mapsTo_id_of_subset (Set.subset_univ S')) q z).symm
  exact (e2.symm.trans (LinearMap.congr_fun e1 z)).trans
    (e3.trans ((congrArg _ (hself.elim _ 0)).trans (map_zero _)))

end Onto

end RecipLen
