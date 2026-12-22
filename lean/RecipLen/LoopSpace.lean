-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Finsler
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Topology.Category.TopCat.EpiMono
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.CompactOpen
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
The free loop space of a Finsler manifold, its energy sublevels, relative homology of subsets,
the circle and reversal symmetries, and Borel (equivariant) homology of invariant subsets.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal
open CategoryTheory

noncomputable section

namespace RecipLen

/-! ### Relative singular homology of a pair of subsets -/

section Homology

variable {X : Type} [TopologicalSpace X]

/-- The inclusion of one subset into a larger one, as a map of spaces. -/
def subsetIncl {A B : Set X} (h : A ⊆ B) : TopCat.of A ⟶ TopCat.of B :=
  TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩

instance {A B : Set X} (h : A ⊆ B) : Mono (subsetIncl h) :=
  (TopCat.mono_iff_injective _).2 (Set.inclusion_injective h)

/-- The pair `(B, A)` of singular simplicial sets, for subsets `A ⊆ B` of `X`. -/
def subsetPair {A B : Set X} (h : A ⊆ B) : SSetPair.{0} :=
  SSetPair.of (TopCat.toSSet.map (subsetIncl h))

/-- The map of pairs `(B, A) → (B', A')` given by inclusion. -/
def subsetPairMap {A B A' B' : Set X} (h : A ⊆ B) (h' : A' ⊆ B') (hA : A ⊆ A') (hB : B ⊆ B') :
    subsetPair h ⟶ subsetPair h' :=
  SSetPair.homMk (TopCat.toSSet.map (subsetIncl hA)) (TopCat.toSSet.map (subsetIncl hB))
    (by
      change TopCat.toSSet.map (subsetIncl hA) ≫ TopCat.toSSet.map (subsetIncl h') =
        TopCat.toSSet.map (subsetIncl h) ≫ TopCat.toSSet.map (subsetIncl hB)
      rw [← Functor.map_comp, ← Functor.map_comp]
      rfl)

variable (k : Type) [Field k]

/-- Relative singular homology `H_j(B, A; k)`. -/
abbrev relHomology {A B : Set X} (h : A ⊆ B) (j : ℕ) : ModuleCat.{0} k :=
  (subsetPair h).homology (ModuleCat.of k k) j

/-- The map `H_j(B, A; k) → H_j(B', A'; k)` induced by inclusion. -/
def relHomologyMap {A B A' B' : Set X} (h : A ⊆ B) (h' : A' ⊆ B') (hA : A ⊆ A') (hB : B ⊆ B')
    (j : ℕ) : relHomology k h j →ₗ[k] relHomology k h' j :=
  (SSetPair.homologyMap (subsetPairMap h h' hA hB) (ModuleCat.of k k) j).hom

/-- Relative singular cohomology over the field `k`, as the dual of homology. -/
abbrev relCohomology {A B : Set X} (h : A ⊆ B) (j : ℕ) : Type :=
  Module.Dual k (relHomology k h j)

/-- Restriction in relative cohomology. -/
def relCohomologyMap {A B A' B' : Set X} (h : A ⊆ B) (h' : A' ⊆ B') (hA : A ⊆ A') (hB : B ⊆ B')
    (j : ℕ) : relCohomology k h' j →ₗ[k] relCohomology k h j :=
  (relHomologyMap k h h' hA hB j).dualMap

/-- The map in relative homology induced by a continuous self-map of the ambient space which
respects both subsets. -/
def relHomologySelfMap (f : C(X, X)) {A B : Set X} (h : A ⊆ B) (hA : Set.MapsTo f A A)
    (hB : Set.MapsTo f B B) (j : ℕ) : relHomology k h j →ₗ[k] relHomology k h j :=
  (SSetPair.homologyMap (P := subsetPair h) (P' := subsetPair h)
    (SSetPair.homMk
      (TopCat.toSSet.map (TopCat.ofHom ⟨hA.restrict f A A, f.continuous.restrict hA⟩ :
        TopCat.of A ⟶ TopCat.of A))
      (TopCat.toSSet.map (TopCat.ofHom ⟨hB.restrict f B B, f.continuous.restrict hB⟩ :
        TopCat.of B ⟶ TopCat.of B))
      (by
        change TopCat.toSSet.map _ ≫ TopCat.toSSet.map (subsetIncl h) =
          TopCat.toSSet.map (subsetIncl h) ≫ TopCat.toSSet.map _
        rw [← Functor.map_comp, ← Functor.map_comp]
        rfl)) (ModuleCat.of k k) j).hom

end Homology

/-! ### The free loop space and its energy filtration -/

/-- The parameter circle `ℝ/ℤ`. -/
abbrev ParamCircle : Type := AddCircle (1 : ℝ)

namespace FinslerMetric

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

/-- The energy `∫₀¹ F(γ')² dt` of a loop, as the supremum over partitions of `[0,1]` of
`∑ d(γ tⱼ, γ tⱼ₊₁)² / (tⱼ₊₁ - tⱼ)`. It is finite exactly for loops of class `H¹`. -/
def energy (γ : C(ParamCircle, M)) : ℝ≥0∞ :=
  ⨆ (N : ℕ) (t : ℕ → ℝ) (_ : StrictMono t) (_ : 0 ≤ t 0 ∧ t N ≤ 1),
    ∑ j ∈ Finset.range N,
      F.dist (γ (t j : ParamCircle)) (γ (t (j + 1) : ParamCircle)) ^ 2 /
        ENNReal.ofReal (t (j + 1) - t j)

/-- The free loop space `Λ = H¹(ℝ/ℤ, M)`. -/
def LoopSpace : Type := {γ : C(ParamCircle, M) // F.energy γ < ⊤}

/-- The topology of `Λ`: uniform convergence together with convergence of the energy. This is the
strong `H¹` topology. One direction is [Goel, Corollary 2.2], an earlier paper of the same author: "If
`γ_i → γ` uniformly and `E_F(γ_i) → E_F(γ)` as `i → ∞`, then `γ_i → γ` strongly in `H¹`." The other
direction is standard: strong convergence in `H¹` gives uniform convergence and convergence of the
energy. The printed theorems on the free loop space are read through this identification. It is a
translation, not a hypothesis in Lean. -/
instance : TopologicalSpace F.LoopSpace :=
  TopologicalSpace.induced (fun γ : F.LoopSpace ↦ (γ.1, F.energy γ.1)) inferInstance

/-- The open sublevel `X_a = {energy < a²}`, for `a` in `[0, ∞]`. `X_∞ = Λ`. -/
def sublevel (a : ℝ≥0∞) : Set F.LoopSpace := {γ | F.energy γ.1 < a ^ 2}

/-- The constant loops, a copy of `M` inside `Λ`. -/
def constantLoops : Set F.LoopSpace := {γ | ∃ x : M, ∀ t, γ.1 t = x}

/-- Constant loops have energy zero, so they lie in every sublevel `X_a` with `a > 0`. -/
theorem constantLoops_subset {a : ℝ≥0∞} (ha : 0 < a) : F.constantLoops ⊆ F.sublevel a := by
  rintro γ ⟨x, hx⟩
  have h0 : F.energy γ.1 = 0 := by
    have hd : F.dist x x = 0 := by
      unfold dist
      let _ : ∀ z : M, ENorm (TangentSpace (𝓡 n) z) :=
        fun z ↦ ⟨fun v ↦ ENNReal.ofReal (F.norm z v)⟩
      have : ∀ z : M, ENormSMulClass ℝ (TangentSpace (𝓡 n) z) := fun z ↦ ⟨fun c v ↦ by
        change ENNReal.ofReal (F.norm z (c • v)) = ‖c‖ₑ * ENNReal.ofReal (F.norm z v)
        rw [F.homogeneous, ENNReal.ofReal_mul (abs_nonneg c), Real.enorm_eq_ofReal_abs]⟩
      exact Manifold.riemannianEDist_self
    simp [energy, hx, hd]
  change F.energy γ.1 < a ^ 2
  rw [h0]
  exact pos_iff_ne_zero.2 (pow_ne_zero 2 ha.ne')

/-- `a < b` gives `X_a ⊆ X_b`. -/
theorem sublevel_mono {a b : ℝ≥0∞} (h : a ≤ b) : F.sublevel a ⊆ F.sublevel b :=
  fun _ hγ ↦ lt_of_lt_of_le hγ (pow_le_pow_left' h 2)

/-- `H_j(X_a, M; k)`. -/
abbrev levelHomology (k : Type) [Field k] {a : ℝ≥0∞} (ha : 0 < a) (j : ℕ) : ModuleCat.{0} k :=
  relHomology k (F.constantLoops_subset ha) j

/-- `H_j(X_a, M; k) → H_j(X_b, M; k)` for `a ≤ b`. With `b = ∞` this is the map `i_{a,j}`. -/
def levelMap (k : Type) [Field k] {a b : ℝ≥0∞} (ha : 0 < a) (hab : a ≤ b) (j : ℕ) :
    F.levelHomology k ha j →ₗ[k] F.levelHomology k (ha.trans_le hab) j :=
  relHomologyMap k _ _ subset_rfl (F.sublevel_mono hab) j

/-! ### Rotations, reversal and Borel homology -/

end FinslerMetric

/-- The group `O(2)` acting on the parameter circle: `t ↦ s + t` and `t ↦ s - t`. -/
def circleIsometries : Subgroup (ParamCircle ≃ₜ ParamCircle) where
  carrier := {g | ∃ s : ParamCircle, (∀ t, g t = s + t) ∨ (∀ t, g t = s - t)}
  mul_mem' := by
    rintro g h ⟨s, hg⟩ ⟨r, hh⟩
    rcases hg with hg | hg <;> rcases hh with hh | hh
    · exact ⟨s + r, .inl fun t ↦ by simp [hg, hh, add_assoc]⟩
    · exact ⟨s + r, .inr fun t ↦ by simp [hg, hh]; abel⟩
    · exact ⟨s - r, .inr fun t ↦ by simp [hg, hh]; abel⟩
    · exact ⟨s - r, .inl fun t ↦ by simp [hg, hh]; abel⟩
  one_mem' := ⟨0, .inl fun t ↦ by simp⟩
  inv_mem' := by
    rintro g ⟨s, hg | hg⟩
    · refine ⟨-s, .inl fun t ↦ ?_⟩
      apply g.injective
      rw [show g (g⁻¹ t) = t from g.apply_symm_apply t, hg]; abel
    · refine ⟨s, .inr fun t ↦ ?_⟩
      apply g.injective
      rw [show g (g⁻¹ t) = t from g.apply_symm_apply t, hg]; abel

/-- The rotations. -/
def rotations : Subgroup (ParamCircle ≃ₜ ParamCircle) where
  carrier := {g | ∃ s : ParamCircle, ∀ t, g t = s + t}
  mul_mem' := by
    rintro g h ⟨s, hg⟩ ⟨r, hh⟩
    exact ⟨s + r, fun t ↦ by simp [hg, hh, add_assoc]⟩
  one_mem' := ⟨0, fun t ↦ by simp⟩
  inv_mem' := by
    rintro g ⟨s, hg⟩
    refine ⟨-s, fun t ↦ ?_⟩
    apply g.injective
    rw [show g (g⁻¹ t) = t from g.apply_symm_apply t, hg]; abel

/-- The reversal `t ↦ -t`. -/
def reversal : ParamCircle ≃ₜ ParamCircle := Homeomorph.neg _

/-- The rotation by `1/2`. -/
def halfTurn : ParamCircle ≃ₜ ParamCircle := Homeomorph.addLeft ((1 / 2 : ℝ) : ParamCircle)

/-- A contractible space with a free action of `O(2)`: the parametrized round unit circles in the
Hilbert space `ℓ²`. An isometry of the parameter circle acts by change of parameter. -/
def RoundCircles : Type :=
  {e : C(ParamCircle, lp (fun _ : ℕ ↦ ℝ) 2) //
    ∃ u v : lp (fun _ : ℕ ↦ ℝ) 2, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ inner ℝ u v = 0 ∧
      ∀ t : ℝ, e (t : ParamCircle) =
        Real.cos (2 * Real.pi * t) • u + Real.sin (2 * Real.pi * t) • v}

instance : TopologicalSpace RoundCircles := instTopologicalSpaceSubtype

namespace FinslerMetric

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

/-- Two pairs (round circle, loop) are equivalent when one change of parameter from `G` takes both
components of the first to those of the second. -/
def borelSetoid (G : Subgroup (ParamCircle ≃ₜ ParamCircle)) :
    Setoid (RoundCircles × F.LoopSpace) where
  r p q := ∃ g ∈ G, (∀ t, q.1.1 t = p.1.1 (g t)) ∧ ∀ t, q.2.1 t = p.2.1 (g t)
  iseqv :=
    { refl := fun p ↦ ⟨1, G.one_mem, fun _ ↦ rfl, fun _ ↦ rfl⟩
      symm := by
        rintro p q ⟨g, hg, h1, h2⟩
        refine ⟨g⁻¹, G.inv_mem hg, fun t ↦ ?_, fun t ↦ ?_⟩
        · rw [h1, show g (g⁻¹ t) = t from g.apply_symm_apply t]
        · rw [h2, show g (g⁻¹ t) = t from g.apply_symm_apply t]
      trans := by
        rintro p q r ⟨g, hg, h1, h2⟩ ⟨h, hh, h3, h4⟩
        exact ⟨g * h, G.mul_mem hg hh, fun t ↦ by rw [h3, h1]; rfl, fun t ↦ by rw [h4, h2]; rfl⟩ }

/-- The Borel construction `Λ_G = (E × Λ)/G` with the quotient topology. -/
def BorelSpace (G : Subgroup (ParamCircle ≃ₜ ParamCircle)) : Type := Quotient (F.borelSetoid G)

instance (G : Subgroup (ParamCircle ≃ₜ ParamCircle)) : TopologicalSpace (F.BorelSpace G) :=
  inferInstanceAs (TopologicalSpace (Quotient (F.borelSetoid G)))

/-- The part of the Borel construction over an invariant set of loops. -/
def borelSet (G : Subgroup (ParamCircle ≃ₜ ParamCircle)) (A : Set F.LoopSpace) :
    Set (F.BorelSpace G) :=
  {z | ∃ (e : RoundCircles) (γ : F.LoopSpace), γ ∈ A ∧ Quotient.mk (F.borelSetoid G) (e, γ) = z}

theorem borelSet_mono (G : Subgroup (ParamCircle ≃ₜ ParamCircle)) {A B : Set F.LoopSpace}
    (h : A ⊆ B) : F.borelSet G A ⊆ F.borelSet G B := by
  rintro z ⟨e, γ, hγ, rfl⟩
  exact ⟨e, γ, h hγ, rfl⟩

/-- `H^j_G(X_a, M; k)`, Borel cohomology of an energy sublevel relative to the constant loops. -/
abbrev levelBorelCohomology (G : Subgroup (ParamCircle ≃ₜ ParamCircle)) (k : Type) [Field k]
    {a : ℝ≥0∞} (ha : 0 < a) (j : ℕ) : Type :=
  relCohomology k (F.borelSet_mono G (F.constantLoops_subset ha)) j

/-- Restriction `H^j_G(X_b, M; k) → H^j_G(X_a, M; k)` for `a ≤ b`. -/
def levelBorelMap (G : Subgroup (ParamCircle ≃ₜ ParamCircle)) (k : Type) [Field k]
    {a b : ℝ≥0∞} (ha : 0 < a) (hab : a ≤ b) (j : ℕ) :
    F.levelBorelCohomology G k (ha.trans_le hab) j →ₗ[k] F.levelBorelCohomology G k ha j :=
  relCohomologyMap k _ _ subset_rfl (F.borelSet_mono G (F.sublevel_mono hab)) j

end FinslerMetric

end RecipLen
