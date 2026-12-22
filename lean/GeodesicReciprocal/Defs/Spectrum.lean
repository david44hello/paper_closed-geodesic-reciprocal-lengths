-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

namespace GeodesicReciprocal

/-- The prime closed geodesic length spectrum of a closed manifold equipped with a
smooth strongly convex reversible Finsler (in particular, Riemannian) metric.
Each geometrically distinct prime closed geodesic image is counted once. -/
structure PrimeSpectrum (ι : Type*) where
  ℓ : ι → ℝ
  pos : ∀ i : ι, 0 < ℓ i

/-- Convergence of the unordered sum of reciprocal prime lengths `∑_i ℓ_i⁻¹`. -/
def ReciprocalSumConverges {ι : Type*} (S : PrimeSpectrum ι) : Prop :=
  Summable fun i : ι => (S.ℓ i)⁻¹

/-- Total reciprocal sum `S = ∑_i ℓ_i⁻¹`. -/
noncomputable def totalRecipSum {ι : Type*} (S : PrimeSpectrum ι) : ℝ :=
  ∑' i : ι, (S.ℓ i)⁻¹

/-- Tail reciprocal sum `S_H = ∑_{i ∉ H} ℓ_i⁻¹` outside a finite head `H`. -/
noncomputable def tailRecipSum {ι : Type*} (S : PrimeSpectrum ι) (H : Finset ι) : ℝ :=
  open Classical in
  ∑' i : ι, if i ∈ H then (0 : ℝ) else (S.ℓ i)⁻¹

/-- Set of prime closed geodesic images of length at most `L`. -/
def countingSet {ι : Type*} (S : PrimeSpectrum ι) (L : ℝ) : Set ι :=
  {i : ι | S.ℓ i ≤ L}

/-- The set of critical lengths (events) `{m ℓ_i : m ≥ 1}`. -/
def EventSet {ι : Type*} (S : PrimeSpectrum ι) : Set ℝ :=
  {c : ℝ | ∃ (i : ι) (m : ℕ), 1 ≤ m ∧ c = (m : ℝ) * S.ℓ i}

/-- A positive cut `a` is regular if it is not an event. -/
def IsRegular {ι : Type*} (S : PrimeSpectrum ι) (a : ℝ) : Prop :=
  0 < a ∧ a ∉ EventSet S

/-- A function `T : ℝ → ℕ` is constant on each regular interval. -/
def ConstOnRegularIntervals {ι : Type*} (S : PrimeSpectrum ι) (T : ℝ → ℕ) : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b → (∀ x ∈ Set.Icc a b, IsRegular S x) → T a = T b

/-- Tightness on `[X, 2X]` with respect to Lebesgue measure as `X → ∞`. -/
def IsTight (T : ℝ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    MeasureTheory.volume {a : ℝ | a ∈ Set.Icc X (2 * X) ∧ K < T a} ≤ ENNReal.ofReal (ε * X)

/-- Event `c` is `p`-good for `T` if `T(a) = T(a/p)` holds on both entire regular
intervals adjacent to `c`. -/
def IsGoodEvent {ι : Type*} (S : PrimeSpectrum ι) (T : ℝ → ℕ) (p : ℕ) (c : ℝ) : Prop :=
  ∀ a : ℝ, IsRegular S a →
    (∀ x : ℝ, x ∈ Set.Ioo (min a c) (max a c) → IsRegular S x) →
    T a = T (a / (p : ℝ))

/-- Labels `(i, m)` with `m ≥ 1` and length `m ℓ_i ≤ X`. -/
def LabelSetUpTo {ι : Type*} (S : PrimeSpectrum ι) (X : ℝ) : Set (ι × ℕ) :=
  {q : ι × ℕ | 1 ≤ q.2 ∧ (q.2 : ℝ) * S.ℓ q.1 ≤ X}

/-- Tail labels `(i, m)` with `i ∉ H`, `m ≥ 1`, and length `m ℓ_i ≤ X`. -/
def TailLabelSetUpTo {ι : Type*} (S : PrimeSpectrum ι) (H : Finset ι) (X : ℝ) : Set (ι × ℕ) :=
  {q : ι × ℕ | q.1 ∉ H ∧ 1 ≤ q.2 ∧ (q.2 : ℝ) * S.ℓ q.1 ≤ X}

/-- Labels `(i, m)` up to `X` whose event is not `p`-good for `T`. -/
def BadLabelSetUpTo {ι : Type*} (S : PrimeSpectrum ι) (T : ℝ → ℕ) (p : ℕ) (X : ℝ) : Set (ι × ℕ) :=
  {q : ι × ℕ | 1 ≤ q.2 ∧ (q.2 : ℝ) * S.ℓ q.1 ≤ X ∧ ¬ IsGoodEvent S T p ((q.2 : ℝ) * S.ℓ q.1)}

/-- Subset of `[X, 2X]` within distance `D` of some tail label (`i ∉ H`). -/
def StripBadCutSet {ι : Type*} (S : PrimeSpectrum ι) (H : Finset ι) (D X : ℝ) : Set ℝ :=
  {a : ℝ | a ∈ Set.Icc X (2 * X) ∧ ∃ (i : ι) (m : ℕ), i ∉ H ∧ 1 ≤ m ∧ |a - (m : ℝ) * S.ℓ i| ≤ D}

/-- Sum of local ranks over all labels within distance `D` of cut `a`. -/
noncomputable def stripRankSum {ι : Type*} (S : PrimeSpectrum ι)
    (localRank : ι → ℕ → ℕ) (D a : ℝ) : ℕ :=
  open Classical in
  ∑' q : ι × ℕ, if 1 ≤ q.2 ∧ |a - (q.2 : ℝ) * S.ℓ q.1| ≤ D then localRank q.1 q.2 else 0

/-- Near-additivity and linear growth hypotheses for Morse indices of iterates
(Proposition 2.1, index part). -/
structure IndexIterationData (ι : Type*) where
  S : PrimeSpectrum ι
  n : ℕ
  hn : 2 ≤ n
  I : ι → ℕ → ℕ
  ρ : ℝ
  hρ : 0 < ρ
  near_add : ∀ (i : ι) (m r : ℕ), 1 ≤ m → 1 ≤ r →
    |(I i (m + r) : ℝ) - ((I i m : ℝ) + (I i r : ℝ))| ≤ (n : ℝ)
  double_ge : ∀ (i : ι) (m : ℕ), 1 ≤ m → I i m ≤ I i (2 * m)
  linear_bound : ∀ (i : ι) (m : ℕ), 1 ≤ m →
    (I i m : ℝ) ≤ (n : ℝ) * (1 + 2 * (m : ℝ) * S.ℓ i / ρ)

/-- Finite covering descent data (Section 6): a finite cover of degree `r ≥ 1`
lifts each downstairs prime closed geodesic image to at most `r` upstairs prime images,
each of length at least the downstairs prime length. -/
structure FiniteCoveringData (ιDown ιUp : Type*) where
  down : PrimeSpectrum ιDown
  up : PrimeSpectrum ιUp
  deg : ℕ
  hdeg : 1 ≤ deg
  proj : ιUp → ιDown
  fiber_finite : ∀ i : ιDown, Set.Finite {j : ιUp | proj j = i}
  fiber_card_le : ∀ i : ιDown, Set.ncard {j : ιUp | proj j = i} ≤ deg
  len_ge : ∀ j : ιUp, down.ℓ (proj j) ≤ up.ℓ j

end GeodesicReciprocal
