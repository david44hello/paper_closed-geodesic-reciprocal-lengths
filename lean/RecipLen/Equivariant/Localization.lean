-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Equivariant.Crossing

/-!
Localization at a finite cut: for the rotations of prime order `p` the restriction from an energy
sublevel to its fixed loops is an isomorphism of Borel homology in all high degrees.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal unitInterval

noncomputable section

namespace RecipLen

/-- The rotation by `1/p`. -/
abbrev rotP (p : ℕ) : circleIsometries := rot ((1 / p : ℝ) : ParamCircle)

/-- The cyclic group of the rotations by multiples of `1/p`. -/
abbrev cyc (p : ℕ) : Subgroup circleIsometries := Subgroup.zpowers (rotP p)

/-- Proved in `FixedSet/Main.lean` from textbook theorems: let the
cyclic group of prime order `p` act smoothly on a smooth manifold `P` of dimension `N` (Hausdorff,
second countable). Then the Borel groups of `(P, P^G)` vanish above degree `N + 1`. Here `P` is an
invariant subset of a space `Y` with an action, and it carries a smooth structure. Reason: the fixed
set is a closed submanifold with an invariant tube; after excision of the fixed set the action is
free, so that the groups are those of a pair of an `N`-manifold and an open subset. For a composite
order the statement is false. -/
def FixedSetHighDegrees (p : ℕ) (k : Type) [Field k] : Prop :=
  p.Prime → ∀ (Y : Type) [TopologicalSpace Y] [MulAction circleIsometries Y]
    [ContinuousConstSMul circleIsometries Y] (P : Set Y) (N : ℕ)
    [ChartedSpace (EuclideanSpace ℝ (Fin N)) P] [IsManifold (𝓡 N) ∞ P] [T2Space P]
    [SecondCountableTopology P] (hP : ∀ y ∈ P, rotP p • y ∈ P),
    ContMDiff (𝓡 N) (𝓡 N) ∞ (fun y : P ↦ (⟨rotP p • y.1, hP y.1 y.2⟩ : P)) →
    ∀ q > N + 1, Subsingleton (borelHomology (cyc p) k
      (Set.inter_subset_left : P ∩ MulAction.fixedBy Y (rotP p) ⊆ P) q)

namespace FinslerMetric

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

/-- Cited input [Bangert, Long, The existence of two closed geodesics on every Finsler 2-sphere,
section 3, (3.7) and the text around it; Rademacher, section 6.2], for a compact Finsler manifold:
below a finite level `a` there is a finite-dimensional manifold `P` of broken geodesics, invariant
under the rotation by `1/m`, and an equivariant deformation of the open sublevel into `P` which does
not raise the energy. The manifold is an open set of tuples of vertices; the source does not say in
words that the rotation acts smoothly, but it only shifts the vertices when `m` divides their
number. The definition below asks only for some set `P` of loops with the structure of a smooth manifold
of finite dimension, a smooth rotation and the deformation. That `P` consists of broken geodesics,
described by their vertices, is not required. -/
def PolygonModel : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ a : ℝ≥0∞, 0 < a → a < ⊤ →
    ∃ (P : Set (F.sublevelAction a)) (N : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin N)) P)
      (_ : IsManifold (𝓡 N) ∞ P) (_ : T2Space P) (_ : SecondCountableTopology P)
      (hP : ∀ y ∈ P, rotP m • y ∈ P),
      ContMDiff (𝓡 N) (𝓡 N) ∞ (fun y : P ↦ (⟨rotP m • y.1, hP y.1 y.2⟩ : P)) ∧
      ∃ H : C(I × F.sublevelAction a, F.sublevelAction a),
        (∀ y, H (0, y) = y) ∧ (∀ y, H (1, y) ∈ P) ∧
        (∀ s y, H (s, rotP m • y) = rotP m • H (s, y)) ∧
        ∀ s y, F.energy (H (s, y)).1.1 ≤ F.energy y.1.1

end FinslerMetric

/-- The cited input as printed: every closed Finsler manifold has the polygon models. Without
compactness the statement is false. -/
def PrintedPolygonModel : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M),
    F.PolygonModel

/-! ### Equivariant homotopies on Borel spaces -/

section Homotopy

variable (G : Subgroup circleIsometries) {Y : Type} [TopologicalSpace Y]
  [MulAction circleIsometries Y] [ContinuousConstSMul circleIsometries Y]

/-- One stage of a homotopy. -/
def stage (H : C(I × Y, Y)) (s : I) : C(Y, Y) := ⟨fun y ↦ H (s, y), by fun_prop⟩

/-- An equivariant homotopy induces a homotopy of the Borel space. -/
def borelHomotopy (H : C(I × Y, Y)) (hH : ∀ g ∈ G, ∀ s y, H (s, g • y) = g • H (s, y)) :
    C(I × Borel G Y, Borel G Y) where
  toFun p := Borel.map G (stage H p.1) (fun g hg y ↦ hH g hg p.1 y) p.2
  continuous_toFun := by
    have hq : IsOpenQuotientMap fun p : RoundCircles × Y ↦ Borel.mk G p.1 p.2 :=
      ⟨Borel.mk_surjective G, Borel.continuous_mk G, Borel.isOpenMap_mk G⟩
    have hq' := (IsOpenQuotientMap.id (X := I)).prodMap hq
    rw [hq'.isQuotientMap.continuous_iff]
    change Continuous fun p : I × (RoundCircles × Y) ↦ Borel.mk G p.2.1 (H (p.1, p.2.2))
    exact (Borel.continuous_mk G).comp (f := fun p : I × (RoundCircles × Y) ↦
      (p.2.1, H (p.1, p.2.2))) (by fun_prop)

/-- An equivariance statement for a generator holds for the cyclic group. -/
theorem equivariant_zpowers {g₀ : circleIsometries} {f : Y → Y} (hf : ∀ y, f (g₀ • y) = g₀ • f y) :
    ∀ g ∈ Subgroup.zpowers g₀, ∀ y, f (g • y) = g • f y := by
  let S : Subgroup circleIsometries :=
    { carrier := {g | ∀ y, f (g • y) = g • f y}
      mul_mem' := fun {g h} hg hh y ↦ by rw [mul_smul, hg, hh, mul_smul]
      one_mem' := fun y ↦ by simp
      inv_mem' := fun {g} hg y ↦ by
        have h := hg (g⁻¹ • y)
        rw [smul_inv_smul] at h
        rw [h, inv_smul_smul] }
  exact fun g hg ↦ (Subgroup.zpowers_le (H := S)).2 hf hg

variable {k : Type} [Field k]

/-- If an equivariant deformation of `Y` takes everything into `P`, keeping an invariant subset `A`,
then the vanishing of a group of `(P, P ∩ A)` gives that of `(Y, A)`. -/
theorem subsingleton_of_deformation_into (hom : HomotopyInvariance k) (H : C(I × Y, Y))
    (hH : ∀ g ∈ G, ∀ s y, H (s, g • y) = g • H (s, y)) (H0 : ∀ y, H (0, y) = y) {P A : Set Y}
    (H1 : ∀ y, H (1, y) ∈ P) (HA : ∀ s, ∀ y ∈ A, H (s, y) ∈ A) (q : ℕ)
    (h : Subsingleton (borelHomology G k (Set.inter_subset_left : P ∩ A ⊆ P) q)) :
    Subsingleton (borelHomology G k (Set.subset_univ A) q) := by
  let Φ := borelHomotopy G H hH
  let f := Borel.map G (stage H 0) fun g hg y ↦ hH g hg 0 y
  let g := Borel.map G (stage H 1) fun g hg y ↦ hH g hg 1 y
  have mapsTo : ∀ (s : I) {S T : Set Y}, (∀ y ∈ S, H (s, y) ∈ T) →
      Set.MapsTo (Borel.map G (stage H s) fun g hg y ↦ hH g hg s y) (Borel.above G S)
        (Borel.above G T) := by
    rintro s S T hST _ ⟨e, y, hy, rfl⟩
    exact ⟨e, H (s, y), hST y hy, rfl⟩
  have huniv := Borel.above_mono G (Set.subset_univ A)
  have e1 := hom (Borel G Y) (Borel G Y) f g Φ (fun _ ↦ rfl) (fun _ ↦ rfl) huniv huniv
    (fun s z hz ↦ mapsTo s (HA s) hz) (fun s z hz ↦ mapsTo s (T := Set.univ) (fun _ _ ↦ trivial) hz)
    (mapsTo 0 (HA 0)) (mapsTo 0 (T := Set.univ) fun _ _ ↦ trivial) (mapsTo 1 (HA 1)) (mapsTo 1 (T := Set.univ) fun _ _ ↦ trivial) q
  have hf : f = ContinuousMap.id _ := Borel.hom_ext G fun e y ↦ congrArg (Borel.mk G e) (H0 y)
  refine subsingleton_of_forall_eq 0 fun z ↦ ?_
  have e2 : relHomologyMapOf k f huniv huniv (mapsTo 0 (HA 0)) (mapsTo 0 (T := Set.univ) fun _ _ ↦ trivial) q z = z :=
    LinearMap.congr_fun (relHomologyMapOf_of_eq_id k hf _ _ _ q) z
  have hPA : Borel.above G (P ∩ A) ⊆ Borel.above G A := Borel.above_mono G Set.inter_subset_right
  have e3 : relHomologyMapOf k g huniv huniv (mapsTo 1 (HA 1)) (mapsTo 1 (T := Set.univ) fun _ _ ↦ trivial) q z =
      relHomologyMap k (Borel.above_mono G (Set.inter_subset_left : P ∩ A ⊆ P)) huniv hPA
        (Borel.above_mono G (Set.subset_univ P)) q
        (relHomologyMapOf k g huniv (Borel.above_mono G Set.inter_subset_left)
          (mapsTo 1 fun y hy ↦ ⟨H1 y, HA 1 y hy⟩) (mapsTo 1 fun y _ ↦ H1 y) q z) := by
    rw [relHomologyMap_eq, mapOf_mapOf]
    rfl
  rw [← e2, e1, e3, Subsingleton.elim (relHomologyMapOf k g _ _ _ _ q z) 0, map_zero]

end Homotopy

/-! ### From an invariant subspace to the ambient space -/

section Subspace

variable (G : Subgroup circleIsometries) {Y : Type} [TopologicalSpace Y]
  [MulAction circleIsometries Y] [ContinuousConstSMul circleIsometries Y] {k : Type} [Field k]

/-- The Borel groups of a pair do not depend on the ambient space. -/
theorem subsingleton_ambient (A : SubMulAction circleIsometries Y) (S : Set Y) (q : ℕ)
    (h : Subsingleton (borelHomology G k (Set.subset_univ {y : A | y.1 ∈ S}) q)) :
    Subsingleton (borelHomology G k (Set.inter_subset_left : (A : Set Y) ∩ S ⊆ A) q) := by
  let e := Borel.aboveHomeo G A
  have huniv : ∀ z : Borel G A, z ∈ Borel.above G (Set.univ : Set A) := fun z ↦ by
    obtain ⟨⟨x, y⟩, rfl⟩ := Borel.mk_surjective G z
    exact ⟨x, y, trivial, rfl⟩
  let φ : C(Borel.above G (Set.univ : Set A), Borel.above G (A : Set Y)) :=
    ⟨fun z ↦ e z.1, e.continuous.comp continuous_subtype_val⟩
  let ψ : C(Borel.above G (A : Set Y), Borel.above G (Set.univ : Set A)) :=
    ⟨fun w ↦ ⟨e.symm w, huniv _⟩, e.symm.continuous.subtype_mk _⟩
  have hb := relMap_bijective k (Borel.above_mono G (Set.subset_univ {y : A | y.1 ∈ S}))
    (Borel.above_mono G (Set.inter_subset_left : (A : Set Y) ∩ S ⊆ A)) φ
    (by
      rintro ⟨_, _⟩ ⟨x, y, hy, rfl⟩
      exact ⟨x, y.1, ⟨y.2, hy⟩, rfl⟩) ψ
    (by
      rintro ⟨w, hw⟩ ⟨x, y, hy, h⟩
      refine ⟨x, ⟨y, hy.1⟩, hy.2, ?_⟩
      exact (e.symm_apply_eq.2 (Subtype.ext h.symm)).symm)
    (ContinuousMap.ext fun z ↦ Subtype.ext (e.symm_apply_apply z.1))
    (ContinuousMap.ext fun w ↦ e.apply_symm_apply w) q
  exact hb.2.subsingleton

end Subspace

/-! ### The statement for loops -/

namespace FinslerMetric

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M) {k : Type} [Field k]

/-- **Localization at a finite cut**, relative form: the Borel groups of a sublevel relative to its
fixed loops vanish in high degrees. -/
theorem localization_vanishing (hom : HomotopyInvariance k) {p : ℕ} (hp : p.Prime)
    (hL : FixedSetHighDegrees p k) (hpoly : F.PolygonModel) {a : ℝ≥0∞} (ha : 0 < a) (ha' : a < ⊤) :
    ∃ N : ℕ, ∀ q > N, Subsingleton (borelHomology (cyc p) k
      (Set.inter_subset_left : F.sublevel a ∩ F.fixedLoops p ⊆ F.sublevel a) q) := by
  obtain ⟨P, N, _, _, _, _, hP, hsm, H, H0, H1, Heq, -⟩ := hpoly p hp.pos a ha ha'
  refine ⟨N + 1, fun q hq ↦ ?_⟩
  have h1 := hL hp (F.sublevelAction a) P N hP hsm q hq
  have h2 := subsingleton_of_deformation_into (k := k) (cyc p) hom H
    (fun g hg s y ↦ equivariant_zpowers (f := fun y ↦ H (s, y)) (Heq s) g hg y) H0 H1
    (A := MulAction.fixedBy (F.sublevelAction a) (rotP p))
    (fun s y hy ↦ by
      change rotP p • H (s, y) = H (s, y)
      rw [← Heq, show rotP p • y = y from hy]) q h1
  refine subsingleton_ambient (cyc p) (F.sublevelAction a) (F.fixedLoops p) q ?_
  have e : {y : F.sublevelAction a | y.1 ∈ F.fixedLoops p} =
      MulAction.fixedBy (F.sublevelAction a) (rotP p) := by
    ext y
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  rw [e]
  exact h2

/-- Vanishing of two groups of `(C, B)` gives a bijection from `(B, A)` to `(C, A)`. -/
theorem _root_.RecipLen.bijective_of_top {X : Type} [TopologicalSpace X] {A B C : Set X}
    (hAB : A ⊆ B) (hBC : B ⊆ C) (q : ℕ) (h1 : Subsingleton (relHomology k hBC q))
    (h2 : Subsingleton (relHomology k hBC (q + 1))) :
    Function.Bijective (relHomologyMap k hAB (hAB.trans hBC) subset_rfl hBC q) := by
  constructor
  · obtain ⟨w, hw⟩ := triple_shortExact k hAB hBC
    have hex := hw.homology_exact₁ (q + 1) q rfl
    have hz : CategoryTheory.Limits.IsZero (relHomology k hBC (q + 1)) :=
      ModuleCat.isZero_of_subsingleton _
    have hm := hex.mono_g (hz.eq_of_src _ _)
    exact (ModuleCat.mono_iff_injective _).1 hm
  · intro z
    have hz : z ∈ LinearMap.ker (relHomologyMap k (hAB.trans hBC) hBC hAB subset_rfl q) :=
      LinearMap.mem_ker.2 (h1.elim _ _)
    rw [← relHomology_triple_exact k hAB hBC q] at hz
    exact hz

/-- **Localization (5) at a finite cut**: relative to the constant loops, the inclusion of the
fixed loops is an isomorphism of Borel homology in all high degrees. By duality the restriction in
Borel cohomology is an isomorphism there. -/
theorem localization_bijective (hom : HomotopyInvariance k) {p : ℕ} (hp : p.Prime)
    (hL : FixedSetHighDegrees p k) (hpoly : F.PolygonModel) {a : ℝ≥0∞} (ha : 0 < a) (ha' : a < ⊤) :
    ∃ N : ℕ, ∀ q > N, Function.Bijective (relHomologyMap k
      (Borel.above_mono (cyc p) (Set.subset_inter (F.constantLoops_subset ha)
        fun _ h ↦ F.smul_eq_of_mem_constantLoops (rotP p) h :
          F.constantLoops ⊆ F.sublevel a ∩ F.fixedLoops p))
      (Borel.above_mono (cyc p) (F.constantLoops_subset ha)) subset_rfl
      (Borel.above_mono (cyc p) Set.inter_subset_left) q) := by
  obtain ⟨N, h⟩ := F.localization_vanishing hom hp hL hpoly ha ha'
  exact ⟨N, fun q hq ↦ bijective_of_top _ _ q (h q hq) (h (q + 1) (by omega))⟩

end FinslerMetric

end RecipLen
