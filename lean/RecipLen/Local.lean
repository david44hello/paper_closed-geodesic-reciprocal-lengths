-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.LoopSpace
public import RecipLen.Counting
public import RecipLen.CohomologyRing
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Topology.Instances.ENat
public import Mathlib.SetTheory.Cardinal.ToNat

/-!
Local groups of closed geodesics, Proposition 2.1, and the quantities of Section 4, on the real
loop space.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal
open CategoryTheory

noncomputable section

namespace RecipLen

/-! ### Maps between Borel constructions -/

/-- The map in relative homology induced by a continuous map which respects the subsets. -/
def relHomologyMapOf (k : Type) [Field k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {A B : Set X} {A' B' : Set Y} (h : A ⊆ B) (h' : A' ⊆ B')
    (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') (j : ℕ) :
    relHomology k h j →ₗ[k] relHomology k h' j :=
  (SSetPair.homologyMap (P := subsetPair h) (P' := subsetPair h')
    (SSetPair.homMk
      (TopCat.toSSet.map (TopCat.ofHom ⟨hA.restrict f A A', f.continuous.restrict hA⟩ :
        TopCat.of A ⟶ TopCat.of A'))
      (TopCat.toSSet.map (TopCat.ofHom ⟨hB.restrict f B B', f.continuous.restrict hB⟩ :
        TopCat.of B ⟶ TopCat.of B'))
      (by
        change TopCat.toSSet.map _ ≫ TopCat.toSSet.map (subsetIncl h') =
          TopCat.toSSet.map (subsetIncl h) ≫ TopCat.toSSet.map _
        rw [← Functor.map_comp, ← Functor.map_comp]
        rfl)) (ModuleCat.of k k) j).hom

/-- The dimension of a vector space, `∞` when it is not finite. -/
def edim (k V : Type) [Field k] [AddCommGroup V] [Module k V] : ℕ∞ :=
  Cardinal.toENat (Module.rank k V)

namespace FinslerMetric

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

/-- For `G ≤ G'` the projection `Λ_G → Λ_G'`. -/
def borelProj {G G' : Subgroup (ParamCircle ≃ₜ ParamCircle)} (h : G ≤ G') :
    C(F.BorelSpace G, F.BorelSpace G') where
  toFun := Quotient.map' id fun _ _ ⟨g, hg, h1, h2⟩ ↦ ⟨g, h hg, h1, h2⟩
  continuous_toFun := Continuous.quotient_map' continuous_id _

/-- Restriction `H^j_{G'}(X_a, M; k) → H^j_G(X_a, M; k)` to a subgroup. -/
def levelRestrict {G G' : Subgroup (ParamCircle ≃ₜ ParamCircle)} (h : G ≤ G') (k : Type) [Field k]
    {a : ℝ≥0∞} (ha : 0 < a) (j : ℕ) :
    F.levelBorelCohomology G' k ha j →ₗ[k] F.levelBorelCohomology G k ha j :=
  (relHomologyMapOf k (F.borelProj h) _ _
    (by rintro _ ⟨e, γ, hγ, rfl⟩; exact ⟨e, γ, hγ, rfl⟩)
    (by rintro _ ⟨e, γ, hγ, rfl⟩; exact ⟨e, γ, hγ, rfl⟩) j).dualMap

/-! ### Labels, regular cuts and local groups -/

/-- `a` is a regular cut: positive, finite, and not a multiple of a prime length. -/
def IsRegularCut (a : ℝ≥0∞) : Prop :=
  0 < a ∧ a < ⊤ ∧ ∀ (c : F.PrimeClosedGeodesic) (m : ℕ), 1 ≤ m → a ≠ ENNReal.ofReal (m * c.length)

/-- The oriented circle of the `m`-fold traversals of `c`; `σ = -1` is the reversed direction. -/
def orbit (c : F.PrimeClosedGeodesic) (m : ℕ) (σ : ℤˣ) : Set F.LoopSpace :=
  {γ | ∃ s : ℝ, ∀ t : ℝ, γ.1 (t : ParamCircle) = c.curve (s + ((σ : ℤ) : ℝ) * (m * c.length * t))}

/-- The local group of one oriented circle, `H_j(X_c ∪ S, X_c; k)` with `c = m ℓ`. -/
abbrev localHomology (k : Type) [Field k] (c : F.PrimeClosedGeodesic) (m : ℕ) (σ : ℤˣ) (j : ℕ) :
    ModuleCat.{0} k :=
  relHomology k (Set.subset_union_left :
    F.sublevel (ENNReal.ofReal (m * c.length)) ⊆
      F.sublevel (ENNReal.ofReal (m * c.length)) ∪ F.orbit c m σ) j

/-- **Proposition 2.1**, ordinary part, for the representatives `r` of the prime images. The index
`I` and the nullity `ν` enter through the properties that the paper uses. -/
structure GeometryAtFiniteCuts (r : F.Representatives) (k : Type) [Field k] : Prop where
  /-- finite homology at a regular cut -/
  finite : ∀ a (ha : F.IsRegularCut a), (∀ j, Module.Finite k (F.levelHomology k ha.1 j)) ∧
    ∃ J : ℕ, ∀ j > J, Subsingleton (F.levelHomology k ha.1 j)
  /-- small sublevels contract to the constant loops -/
  small : ∃ a₀ > 0, ∀ a (ha : 0 < a), a ≤ a₀ → ∀ j, Subsingleton (F.levelHomology k ha j)
  /-- no change between regular cuts in one component of the regular set -/
  constant : ∀ a b (ha : 0 < a) (hab : a ≤ b), (∀ x ∈ Set.Icc a b, F.IsRegularCut x) →
    ∀ j, Function.Bijective (F.levelMap k ha hab j)
  /-- the crossing group splits over the oriented circles of the event -/
  splitting : ∀ a b (hab : a ≤ b) (c : ℝ≥0∞), a < c → c < b → F.IsRegularCut a →
    F.IsRegularCut b → (∀ x ∈ Set.Icc a b, x ≠ c → F.IsRegularCut x) →
    ∀ j, edim k (relHomology k (F.sublevel_mono hab) j) =
      ∑' q : {q : F.primeImages × ℕ × ℤˣ //
          1 ≤ q.2.1 ∧ ENNReal.ofReal (q.2.1 * (r.geodesic q.1).length) = c},
        edim k (F.localHomology k (r.geodesic q.1.1) q.1.2.1 q.1.2.2 j)
  /-- index and nullity: support, iteration inequalities, frequency bound. The paper has the bound `n`
  for `|I(2m) - 2 I(m)|`. The weaker bound `3(n-1)` follows from the printed bound by the mean index,
  and it is enough for the main theorem. -/
  index : ∃ I ν : F.primeImages → ℕ → ℕ, ∃ Δ : F.primeImages → ℝ, ∃ B : ℝ,
    (∀ S m, 1 ≤ m → 1 ≤ ν S m ∧ ν S m ≤ 2 * n) ∧
    (∀ S m σ j, 1 ≤ m → ¬ (I S m ≤ j ∧ j ≤ I S m + ν S m) →
      Subsingleton (F.localHomology k (r.geodesic S) m σ j)) ∧
    (∀ S, 0 ≤ Δ S ∧ Δ S ≤ B * (r.geodesic S).length) ∧
    (∀ S m, 1 ≤ m → |(I S m : ℝ) - m * Δ S| ≤ n) ∧
    (∀ S m, 1 ≤ m → |(I S (2 * m) : ℝ) - 2 * I S m| ≤ 3 * (n - 1) ∧ I S m ≤ I S (2 * m))
  /-- the total local rank is bounded over all iterates of one prime -/
  rank_bounded : ∀ S : F.primeImages, ∃ R : ℕ, ∀ m σ, 1 ≤ m →
    ∑' j, edim k (F.localHomology k (r.geodesic S) m σ j) ≤ R

end FinslerMetric

end RecipLen
