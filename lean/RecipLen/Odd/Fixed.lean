-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Odd.Real
public import RecipLen.Odd.Base

/-!
Localization (5) for the circle: from the localization for the cyclic group `C_p`, return to loops
by iteration and take the quotient by the class `s`.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal
open GeodesicReciprocal CategoryTheory

noncomputable section

namespace RecipLen

namespace Odd

/-! ### A homeomorphism of pairs between different ambient spaces -/

/-- A map which restricts to a homeomorphism of pairs induces an isomorphism, also when its inverse
is defined only on the larger subset. -/
theorem relHomologyMapOf_bijective {k X X' : Type} [Field k] [TopologicalSpace X]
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
  have e1 : pairMapOf f h h' hA hB ≫ q = 𝟙 _ := by
    unfold pairMapOf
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
  have e2 : q ≫ pairMapOf f h h' hA hB = 𝟙 _ := by
    unfold pairMapOf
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

/-- The powers of `u` commute with restrictions. -/
theorem iterU_res {k Y : Type} [Field k] [MulAction circleIsometries Y] [TopologicalSpace Y]
    [ContinuousConstSMul circleIsometries Y] (G : GysinData k Y) {P P' : InvPair Y}
    (hA : P.A ⊆ P'.A) (hB : P.B ⊆ P'.B) (i j : ℕ) (x : P'.H circleT k j) :
    iterU (P.H circleT k) (G.u P) i j (InvPair.res circleT k j hA hB x) =
      InvPair.res circleT k (j + 2 * i) hA hB (iterU (P'.H circleT k) (G.u P') i j x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change G.u P (j + 2 * i) (iterU (P.H circleT k) (G.u P) i j _) = _
    rw [ih]
    exact LinearMap.congr_fun (G.u_res hA hB (j + 2 * i)) _

end Odd

namespace FinslerMetric

open RecipLen.Odd

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M) {k : Type} [Field k] {p : ℕ} (hp : 0 < p)

/-! ### Iteration -/

/-- The iteration `γ(t) ↦ γ(p t)` as a continuous map. -/
def iterMap : C(F.LoopSpace, F.LoopSpace) := ⟨F.iter hp, F.continuous_iter hp⟩

theorem mapsTo_iter_constant : Set.MapsTo (F.iterMap hp) F.constantLoops F.constantLoops :=
  fun γ hγ ↦ (F.image_iter_constantLoops hp).le ⟨γ, hγ, rfl⟩

theorem mapsTo_iter_sublevel (a : Level) : Set.MapsTo (F.iterMap hp) (F.sublevel (a.div p).1)
    (F.sublevel a.1 ∩ F.fixedLoops p) :=
  fun γ hγ ↦ (F.image_iter_sublevel hp a.1).le ⟨γ, hγ, rfl⟩

/-- The map `B(X_a ∩ Fix C_p, M) → B(X_{a/p}, M)` given by iteration. -/
def iterRes (a : Level) (j : ℕ) :
    (F.fixedPair p a).H ⊥ k j →ₗ[k] (F.levelPair (a.div p)).H ⊥ k j :=
  borelCohomologyMap ⊥ k _ _ (F.iterMap hp)
    (fun g hg γ ↦ by obtain rfl := Subgroup.mem_bot.1 hg; rw [one_smul, one_smul])
    (F.mapsTo_iter_constant hp) (F.mapsTo_iter_sublevel hp a) j

theorem iterRes_res {a b : Level} (h : a ≤ b) (j : ℕ) :
    (F.iterRes hp a j).comp (InvPair.res (P := F.fixedPair p a) (P' := F.fixedPair p b) ⊥ k j
        subset_rfl (Set.inter_subset_inter_left _ (F.sublevel_mono h))) =
      (InvPair.res (P := F.levelPair (a.div p)) (P' := F.levelPair (b.div p)) ⊥ k j subset_rfl
        (F.sublevel_mono (Level.div_mono h p))).comp (F.iterRes hp b j) := by
  unfold InvPair.res iterRes borelCohomologyMap
  rw [relCohomologyMap_eq_mapOf, relCohomologyMap_eq_mapOf]
  exact relCohomologyMapOf_square k
    (f := Borel.map ⊥ (F.iterMap hp) (fun g hg γ ↦ by
      obtain rfl := Subgroup.mem_bot.1 hg; rw [one_smul, one_smul]))
    (g := ContinuousMap.id _) (f' := ContinuousMap.id _) (g' := Borel.map ⊥ (F.iterMap hp)
      (fun g hg γ ↦ by obtain rfl := Subgroup.mem_bot.1 hg; rw [one_smul, one_smul])) rfl _ _ _ _ _ _ _ _ _ _ _ _ j

/-- **Return to loops**: iteration identifies the fixed loops in `X_a` with `X_{a/p}`. -/
theorem iterRes_bijective (a : Level) (j : ℕ) : Function.Bijective (F.iterRes (k := k) hp a j) := by
  have hfix : ∀ z : Borel.above ⊥ (F.sublevel a.1 ∩ F.fixedLoops p),
      (Borel.split z.1).2 ∈ F.fixedLoops p := fun z ↦ (Borel.split_snd_mem z.2).2
  let g₀ : C(Borel.above ⊥ (F.sublevel a.1 ∩ F.fixedLoops p), F.LoopSpace) :=
    ⟨fun z ↦ (F.iterHomeo hp).symm ⟨(Borel.split z.1).2, hfix z⟩,
      (F.iterHomeo hp).symm.continuous.comp ((continuous_snd.comp
        (Borel.split.continuous.comp continuous_subtype_val)).subtype_mk _)⟩
  have hg₀ : ∀ z, F.iter hp (g₀ z) = (Borel.split z.1).2 := fun z ↦
    congrArg Subtype.val ((F.iterHomeo hp).apply_symm_apply ⟨(Borel.split z.1).2, hfix z⟩)
  have hg₁ : ∀ z, g₀ z ∈ F.sublevel (a.div p).1 := fun z ↦
    (F.iter_mem_sublevel_iff hp a.1 _).1 (by rw [hg₀]; exact (Borel.split_snd_mem z.2).1)
  have hg₂ : ∀ (γ : F.LoopSpace) (h : F.iter hp γ ∈ F.fixedLoops p),
      (F.iterHomeo hp).symm ⟨F.iter hp γ, h⟩ = γ := fun γ h ↦
    (F.iterHomeo hp).symm_apply_apply γ
  let g : C(Borel.above ⊥ (F.sublevel a.1 ∩ F.fixedLoops p),
      Borel.above ⊥ (F.sublevel (a.div p).1)) :=
    ⟨fun z ↦ ⟨Borel.mk ⊥ (Borel.split z.1).1 (g₀ z), _, _, hg₁ z, rfl⟩,
      ((Borel.continuous_mk ⊥).comp ((continuous_fst.comp
        (Borel.split.continuous.comp continuous_subtype_val)).prodMk g₀.continuous)).subtype_mk _⟩
  have hb := relHomologyMapOf_bijective (k := k) (Borel.map ⊥ (F.iterMap hp)
      (fun g hg γ ↦ by obtain rfl := Subgroup.mem_bot.1 hg; rw [one_smul, one_smul]))
    (Borel.above_mono ⊥ (F.levelPair (a.div p)).le) (Borel.above_mono ⊥ (F.fixedPair p a).le)
    (Borel.mapsTo_map ⊥ _ _ (F.mapsTo_iter_constant hp))
    (Borel.mapsTo_map ⊥ _ _ (F.mapsTo_iter_sublevel hp a)) g
    (fun z hz ↦ by
      refine ⟨_, _, ?_, rfl⟩
      obtain ⟨x, hx⟩ : (Borel.split z.1).2 ∈ F.constantLoops := Borel.split_snd_mem hz
      refine ⟨x, fun t ↦ ?_⟩
      obtain ⟨s, rfl⟩ := multiply_surjective hp t
      have := congrArg (fun γ : F.LoopSpace ↦ γ.1 s) (hg₀ z)
      exact this.trans (hx s))
    (fun z ↦ by
      obtain ⟨_, e, γ, hγ, rfl⟩ := z
      exact Subtype.ext (congrArg (Borel.mk ⊥ e) (hg₂ γ _)))
    (fun z ↦ by
      obtain ⟨_, e, γ, hγ, rfl⟩ := z
      exact congrArg (Borel.mk ⊥ e) (hg₀ ⟨Borel.mk ⊥ e γ, e, γ, hγ, rfl⟩)) j
  unfold iterRes borelCohomologyMap
  rw [relCohomologyMapOf_eq]
  exact ⟨LinearMap.dualMap_injective_of_surjective hb.2,
    LinearMap.dualMap_surjective_of_injective hb.1⟩

/-! ### The restriction to the fixed loops -/

theorem isFixed_fixedPair (p : ℕ) (a : Level) : (F.fixedPair p a).IsFixed p := fun _ h ↦ h.2

/-- Restriction from `X_a` to the fixed loops in it. -/
def toFixed (G : Subgroup circleIsometries) (k : Type) [Field k] (p : ℕ) (a : Level) (j : ℕ) :
    (F.levelPair a).H G k j →ₗ[k] (F.fixedPair p a).H G k j :=
  InvPair.res G k j subset_rfl Set.inter_subset_left

/-- **The restriction `ρ`**, constructed from the Künneth formula and iteration. -/
def fixedRestriction (K : CircleData p k F.LoopSpace) : F.FixedRestriction p K.gysin where
  ρ a m j := (F.iterRes hp a j).comp
    ((K.kunneth.κ (F.fixedPair p a) m j).comp (F.toFixed circleT k p a m))
  ρ_res {a b} h m j := by
    have h1 := K.kunneth.κ_res (F.isFixed_fixedPair p a) (F.isFixed_fixedPair p b) subset_rfl
      (Set.inter_subset_inter_left _ (F.sublevel_mono h)) m j
    have h2 := F.iterRes_res (k := k) hp h j
    have h3 : (F.toFixed circleT k p a m).comp (InvPair.res (P := F.levelPair a)
        (P' := F.levelPair b) circleT k m subset_rfl (F.sublevel_mono h)) =
        (InvPair.res (P := F.fixedPair p a) (P' := F.fixedPair p b) circleT k m subset_rfl
          (Set.inter_subset_inter_left _ (F.sublevel_mono h))).comp (F.toFixed circleT k p b m) :=
      (InvPair.res_res k m _ _ _ _).trans (InvPair.res_res k m _ _ _ _).symm
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc, h3, ← LinearMap.comp_assoc (F.toFixed _ _ _ _ _),
      h1, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, h2]
    rfl
  ρ_u a m j := by
    have h1 : (F.toFixed circleT k p a (m + 2)).comp (K.gysin.u (F.levelPair a) m) =
        (K.gysin.u (F.fixedPair p a) m).comp (F.toFixed circleT k p a m) :=
      (K.gysin.u_res _ _ m).symm
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc, h1, ← LinearMap.comp_assoc (F.toFixed _ _ _ _ _),
      K.kunneth.κ_u _ (F.isFixed_fixedPair p a)]
  ρ_support a m j h := by
    rw [K.kunneth.κ_support _ (F.isFixed_fixedPair p a) m j h, LinearMap.zero_comp,
      LinearMap.comp_zero]

variable {F}

/-- The restriction from the circle to the cyclic group is injective. -/
theorem restr_cyc_injective (K : CyclicData p k F.LoopSpace) (P : InvPair F.LoopSpace) :
    ∀ j, Function.Injective (P.restr k j (cyc_le p))
  | 0 => (K.zero_bijective P).1
  | j + 1 => fun x y hxy ↦ by
    have : (P.restr k (j + 1) (cyc_le p)).coprod (K.s P j) (x, 0) =
        (P.restr k (j + 1) (cyc_le p)).coprod (K.s P j) (y, 0) := by
      simpa [LinearMap.coprod_apply] using hxy
    exact congrArg Prod.fst ((K.succ_bijective P j).1 this)

/-- **Localization (5)** at a finite regular cut. -/
theorem localizes_of_cyclic (K : CircleData p k F.LoopSpace) (hloc : F.CyclicLocalization p k)
    (a : Level) (ha : F.IsRegularCut a.1) :
    (F.oddSystem (F.fixedRestriction hp K)).Localizes a := by
  obtain ⟨N, hN⟩ := hloc a ha
  have hbij : ∀ q > N, Function.Bijective (F.toFixed (cyc p) k p a q) := fun q hq ↦
    ⟨LinearMap.dualMap_injective_of_surjective (hN q hq).2,
      LinearMap.dualMap_surjective_of_injective (hN q hq).1⟩
  have hfix := F.isFixed_fixedPair p a
  have hcomm : ∀ j (x : (F.levelPair a).H circleT k j),
      (F.fixedPair p a).restr k j (cyc_le p) (F.toFixed circleT k p a j x) =
        F.toFixed (cyc p) k p a j ((F.levelPair a).restr k j (cyc_le p) x) := fun j x ↦
    LinearMap.congr_fun (InvPair.restr_res k j _ _ _) x
  constructor
  · intro m x hx
    have h0 : F.toFixed circleT k p a m x = 0 := K.kunneth.eq_zero _ hfix m _ fun j ↦
      (F.iterRes_bijective (k := k) hp a j).1 ((hx j).trans (map_zero _).symm)
    refine ⟨N + 1, ?_⟩
    have h1 := iterU_res K.gysin (P := F.fixedPair p a) (P' := F.levelPair a) subset_rfl
      Set.inter_subset_left (N + 1) m x
    have h2 : F.toFixed circleT k p a (m + 2 * (N + 1))
        (iterU ((F.levelPair a).H circleT k) (K.gysin.u (F.levelPair a)) (N + 1) m x) = 0 := by
      refine h1.symm.trans ?_
      change iterU _ _ (N + 1) m (F.toFixed circleT k p a m x) = 0
      rw [h0, map_zero]
    have h4 : (F.levelPair a).restr k (m + 2 * (N + 1)) (cyc_le p)
        (iterU ((F.levelPair a).H circleT k) (K.gysin.u (F.levelPair a)) (N + 1) m x) = 0 :=
      (hbij _ (by omega)).1 (by rw [map_zero, ← hcomm, h2, map_zero])
    exact restr_cyc_injective K.cyclic (F.levelPair a) _ (h4.trans (map_zero _).symm)
  · intro j y
    obtain ⟨y', rfl⟩ := (F.iterRes_bijective (k := k) hp a j).2 y
    obtain ⟨w, hw, hw'⟩ := K.kunneth.exists_eq _ hfix j (N + 1) y'
    have key : ∀ q (_ : 0 < q) (_ : N < q) (w : (F.fixedPair p a).H circleT k q),
        ∃ x : (F.levelPair a).H circleT k q, F.toFixed circleT k p a q x = w := by
      rintro (_ | q) h0 hq w
      · exact absurd h0 (lt_irrefl 0)
      obtain ⟨z, hz⟩ := (hbij (q + 1) hq).2 ((F.fixedPair p a).restr k (q + 1) (cyc_le p) w)
      obtain ⟨⟨x, x'⟩, rfl⟩ := (K.cyclic.succ_bijective (F.levelPair a) q).2 z
      refine ⟨x, ?_⟩
      have h1 := LinearMap.congr_fun (K.cyclic.s_res (P := F.fixedPair p a) (P' := F.levelPair a)
        subset_rfl Set.inter_subset_left q) x'
      have h2 : ((F.fixedPair p a).restr k (q + 1) (cyc_le p)).coprod (K.cyclic.s _ q)
          (F.toFixed circleT k p a (q + 1) x, F.toFixed circleT k p a q x') =
          ((F.fixedPair p a).restr k (q + 1) (cyc_le p)).coprod (K.cyclic.s _ q) (w, 0) := by
        rw [LinearMap.coprod_apply, LinearMap.coprod_apply, map_zero, add_zero, ← hz,
          LinearMap.coprod_apply, map_add, hcomm]
        exact congrArg _ h1
      exact congrArg Prod.fst ((K.cyclic.succ_bijective (F.fixedPair p a) q).1 h2)
    obtain ⟨x, hx⟩ := key (j + 2 * (N + 1)) (by omega) (by omega) w
    refine ⟨N + 1, x, ?_, fun j' hj' ↦ ?_⟩
    · have h1 : F.iterRes hp a j (K.kunneth.κ (F.fixedPair p a) (j + 2 * (N + 1)) j
          (F.toFixed circleT k p a _ x)) = F.iterRes hp a j y' := by rw [hx, hw]
      exact h1
    · have h1 : F.iterRes hp a j' (K.kunneth.κ (F.fixedPair p a) (j + 2 * (N + 1)) j'
          (F.toFixed circleT k p a _ x)) = 0 := by rw [hx, hw' j' hj', map_zero]
      exact h1

end FinslerMetric

end RecipLen
