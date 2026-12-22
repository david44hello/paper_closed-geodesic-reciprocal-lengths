-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Local
public import RecipLen.Riemannian
public import RecipLen.Cover.Distance
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
Printed theorems on closed geodesics, stated as named inputs. Definitions only, no proofs.

Dictionary. The sources use the energy `E(γ) = ½ ∫ F(γ')²` or `L(γ) = ∫ F(γ')²`; here
`F.energy γ = ∫ F(γ')²`. A sublevel `{E ≤ κ}` of the sources is `{F.energy ≤ 2 κ}` here. Only the
name of the level changes, since every input below is stated for all levels.
Critical points of positive energy are the closed geodesics, that is the loops `t ↦ g(L t)` with a
unit speed geodesic `g` and `L > 0`.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace RecipLen

/-- The `m`-th iterate `γ^m(t) = γ(m t)` of a loop. -/
def loopIterate {M : Type} [TopologicalSpace M] (m : ℕ) (γ : C(ParamCircle, M)) :
    C(ParamCircle, M) :=
  γ.comp ⟨fun t : ParamCircle ↦ m • t, continuous_nsmul m⟩

namespace FinslerMetric

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

/-! ### Closed geodesics as loops, their circles, their index and nullity -/

/-- `γ` is a closed geodesic of length `L > 0`, parametrized on `ℝ/ℤ` with constant speed `L`. It
may be a multiple of a shorter closed geodesic. -/
def IsClosedGeodesic (γ : C(ParamCircle, M)) (L : ℝ) : Prop :=
  0 < L ∧ ∃ g : ℝ → M, F.IsUnitGeodesic g ∧ ∀ t : ℝ, γ (t : ParamCircle) = g (L * t)

/-- The critical orbit `S¹ · γ`: all rotations of the loop `γ`. -/
def circle (γ : C(ParamCircle, M)) : Set F.LoopSpace :=
  {δ | ∃ s : ℝ, ∀ t : ℝ, δ.1 (t : ParamCircle) = γ ((s + t : ℝ) : ParamCircle)}

/-- The circle of `γ` is an isolated critical orbit: near it there is no closed geodesic outside
of it. Constant loops have energy zero, so they stay away from it in any case. -/
def IsIsolated (γ : C(ParamCircle, M)) : Prop :=
  ∃ U : Set F.LoopSpace, IsOpen U ∧ F.circle γ ⊆ U ∧
    ∀ δ ∈ U, (∃ L, F.IsClosedGeodesic δ.1 L) → δ ∈ F.circle γ

/-- The closed sublevel `{energy ≤ κ}`. -/
def closedLevel (κ : ℝ≥0∞) : Set F.LoopSpace := {γ | F.energy γ.1 ≤ κ}

theorem closedLevel_mono {κ μ : ℝ≥0∞} (h : κ ≤ μ) : F.closedLevel κ ⊆ F.closedLevel μ :=
  fun _ hγ ↦ le_trans hγ h

/-- The open sublevel `Λ(γ) = {energy < energy γ}` below a loop `γ`. -/
def belowLoop (γ : C(ParamCircle, M)) : Set F.LoopSpace := {δ | F.energy δ.1 < F.energy γ}

/-- A smooth variation of the loop `γ` with parameters in `ℝ^k`. -/
structure IsVariation (k : ℕ) (γ : C(ParamCircle, M))
    (Φ : EuclideanSpace ℝ (Fin k) → C(ParamCircle, M)) : Prop where
  smooth : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × ℝ) (𝓡 n) ∞
    fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦ Φ p.1 (p.2 : ParamCircle)
  base : Φ 0 = γ

/-- The second derivative at `0` of the energy in the direction `v` of the parameters. At a closed
geodesic this is a positive multiple of the index form on the variation field of `v`. -/
def secondVariation {k : ℕ} (Φ : EuclideanSpace ℝ (Fin k) → C(ParamCircle, M))
    (v : EuclideanSpace ℝ (Fin k)) : ℝ :=
  iteratedDeriv 2 (fun s : ℝ ↦ (F.energy (Φ (s • v))).toReal) 0

/-- The Morse index of a closed geodesic, `ind(γ)` in the sources: the largest number of parameters
of a smooth variation whose energy has a negative second derivative in every direction. -/
def morseIndex (γ : C(ParamCircle, M)) : ℕ∞ :=
  ⨆ k ∈ {k : ℕ | ∃ Φ : EuclideanSpace ℝ (Fin k) → C(ParamCircle, M),
    IsVariation (n := n) k γ Φ ∧ ∀ v ≠ 0, F.secondVariation Φ v < 0}, (k : ℕ∞)

/-- Index plus nullity: the largest dimension of a space of smooth variation fields on which the
index form is negative semidefinite, as in [De Philippis, Marini, Mazzucchelli, Suhr, arXiv
2002.00415v2, §4.2, p. 29]. The second condition says that the variation field of `v` is not
zero. -/
def morseIndexAddNullity (γ : C(ParamCircle, M)) : ℕ∞ :=
  ⨆ k ∈ {k : ℕ | ∃ Φ : EuclideanSpace ℝ (Fin k) → C(ParamCircle, M),
    IsVariation (n := n) k γ Φ ∧ ∀ v ≠ 0, F.secondVariation Φ v ≤ 0 ∧
      ∃ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ ↦ Φ (s • v) (t : ParamCircle)) 0 (1 : ℝ) ≠ 0},
    (k : ℕ∞)

/-- The nullity of a closed geodesic: the dimension of the space of periodic Jacobi fields. It
includes the direction of the circle. In the sources which leave this direction out the nullity is
smaller by one. -/
def nullity (γ : C(ParamCircle, M)) : ℕ∞ := F.morseIndexAddNullity γ - F.morseIndex γ

/-- `α` is the mean index of `γ`: the limit of `ind(γ^m) / m`. -/
def IsMeanIndex (γ : C(ParamCircle, M)) (α : ℝ) : Prop :=
  Filter.Tendsto (fun m : ℕ ↦ ((F.morseIndex (loopIterate m γ)).toNat : ℝ) / m) Filter.atTop (𝓝 α)

/-! ### Inputs on the sublevels -/

/-- [Goel, Hexagon 2612.01952v1, Proposition 4.4 (2), p. 13], an earlier paper of the same author, for
a closed manifold and a reversible Finsler metric, before any assumption on the number of closed
geodesics: "For any `a₀ > 0` strictly smaller than `r₀` and smaller than the minimum length of all
nonconstant closed `F`-geodesics on `M`, the inclusion `M ↪ X_{a₀}` is a
`K`-equivariant homotopy equivalence."
Translation: `ρ` is the smaller one of the two positive bounds of the source; `X_a` is the same open
sublevel `{energy < a²}`; `M` is the subspace of constant loops. We drop the equivariance. -/
def SmallSublevels : Prop :=
  ∃ ρ > (0 : ℝ≥0∞), ∀ a : ℝ≥0∞, 0 < a → a < ρ →
    ∃ e : ContinuousMap.HomotopyEquiv F.constantLoops (F.sublevel a),
      ∀ γ : F.constantLoops, (e γ : F.LoopSpace) = γ

/-- [Rademacher, Habilitationsschrift 1992, §6.1, p. 47], for a compact manifold and any Finsler
metric: "Wenn `Λ^b − Λ^a` frei von geschlossenen Geodätischen ist, dann definiert der Gradientenfluß
eine `S¹`-äquivariante Retraktion von `Λ^b` nach `Λ^a`."
Translation: `Λ^a` is a closed sublevel. We ask in addition that the lower level carries no closed
geodesic, so this is a special case of the printed sentence. The retraction given by the flow is
written out as a homotopy `H` which starts at the identity, ends in `Λ^a` and fixes `Λ^a`. We drop
the equivariance. -/
def NoCriticalLevel : Prop :=
  ∀ κ μ : ℝ≥0∞, 0 < κ → κ ≤ μ → μ < ⊤ →
    (∀ (γ : F.LoopSpace) (L : ℝ), F.IsClosedGeodesic γ.1 L → F.energy γ.1 ∉ Set.Icc κ μ) →
    ∃ H : C(unitInterval × F.closedLevel μ, F.closedLevel μ),
      (∀ x, H (0, x) = x) ∧ (∀ x, (H (1, x) : F.LoopSpace) ∈ F.closedLevel κ) ∧
      ∀ (s : unitInterval) (x : F.closedLevel μ), (x : F.LoopSpace) ∈ F.closedLevel κ → H (s, x) = x

/-- **The ranks at one critical level.** Proved in `Lists.lean` from the crossing by inclusion. The
statement is that of [Rademacher, Habilitationsschrift 1992, §6.1, pp. 46-47], for a compact manifold
and any field: "Wenn das Intervall `(a,b)` genau einen kritischen Wert enthält, dann gilt
`M_j(Λ^b, Λ^a) = b_j(Λ^b, Λ^a)`, für alle `j`." Here `M_j` is the sum of the dimensions of the local
groups `C_*(E, S¹·c) = H_*(Λ(c) ∪ S¹·c, Λ(c))` of the critical orbits, with the open sublevel
`Λ(c) = {E < E(c)}`.
`κ < υ < μ` are the levels, `υ` the critical value, `𝒪` the finite set of critical orbits at the level
`υ`; the levels `κ` and `μ` are not critical. All closed geodesics lie on isolated critical orbits. -/
def OneCriticalLevel (k : Type) [Field k] : Prop :=
  (∀ (γ : F.LoopSpace) (L : ℝ), F.IsClosedGeodesic γ.1 L → F.IsIsolated γ.1) →
  ∀ (κ υ μ : ℝ≥0∞) (hκυ : κ < υ) (hυμ : υ < μ), 0 < κ → μ < ⊤ →
    (∀ (γ : F.LoopSpace) (L : ℝ), F.IsClosedGeodesic γ.1 L → F.energy γ.1 ∈ Set.Icc κ μ →
      F.energy γ.1 = υ) →
    ∀ 𝒪 : Finset (Set F.LoopSpace), 𝒪.Nonempty →
      (∀ O ∈ 𝒪, ∃ (γ : F.LoopSpace) (L : ℝ), F.IsClosedGeodesic γ.1 L ∧ F.energy γ.1 = υ ∧
        F.circle γ.1 = O) →
      (∀ (γ : F.LoopSpace) (L : ℝ), F.IsClosedGeodesic γ.1 L → F.energy γ.1 = υ → ∃ O ∈ 𝒪, γ ∈ O) →
      ∀ j, ∑ O ∈ 𝒪, edim k (relHomology k (Set.subset_union_left :
          {δ : F.LoopSpace | F.energy δ.1 < υ} ⊆ {δ | F.energy δ.1 < υ} ∪ O) j) =
        edim k (relHomology k (F.closedLevel_mono (hκυ.trans hυμ).le) j)

/-! ### Inputs on index and nullity -/

/-- [Rademacher, Habilitationsschrift 1992, Theorem 4.6, p. 31]: "Wenn `α_c` der mittlere Index von `c`
ist, dann gilt für alle `m ≥ 1`: `|ind(c^m) − m α_c| ≤ S_c ≤ L_c ≤ n − 1`." This is carried over to
Finsler metrics on p. 42, by an osculating Riemannian metric with the same index form: "Deshalb lassen
sich die Ergebnisse der vorigen Kapitel auf geschlossene Geodätische von Finsler-Metriken übertragen."
Translation: we keep the outer inequality. The mean index exists, is a real number and is not
negative; the indices are finite. -/
def MeanIndexBound : Prop :=
  ∀ (γ : C(ParamCircle, M)) (L : ℝ), F.IsClosedGeodesic γ L →
    ∃ α : ℝ, 0 ≤ α ∧ F.IsMeanIndex γ α ∧ ∀ m : ℕ, 1 ≤ m →
      ∃ i : ℕ, F.morseIndex (loopIterate m γ) = i ∧ |(i : ℝ) - m * α| ≤ n - 1

/-- [Hingston-Rademacher, arXiv 1105.0783v2, Lemma 9.1 (b), p. 29], for a closed geodesic on a
manifold with a Finsler metric with flag curvature `K`: "If `K(γ') ≤ Δ²` for some `Δ > 0` then
`ᾱ_γ ≤ (n−1)Δ/π`." Here `ᾱ_γ` is the mean index divided by the length.
Translation: the library has no flag curvature. We use the lemma with one number `Δ` for the whole
metric: on a compact manifold the flag curvature is bounded above. This step is included in the
input. -/
def MeanFrequencyBound : Prop :=
  ∃ Δ > (0 : ℝ), ∀ (γ : C(ParamCircle, M)) (L α : ℝ), F.IsClosedGeodesic γ L →
    F.IsMeanIndex γ α → α / L ≤ (n - 1) * Δ / Real.pi

/-- [De Philippis, Marini, Mazzucchelli, Suhr, arXiv 2002.00415v2, Lemma 4.1 (iv), p. 29], for any
Finsler metric: "`ind(γ^m) ≥ ind(γ)` […] for all `m ∈ ℕ`." The half on the nullity is not used. -/
def IndexMonotone : Prop :=
  ∀ (γ : C(ParamCircle, M)) (L : ℝ), F.IsClosedGeodesic γ L → ∀ m : ℕ, 1 ≤ m →
    F.morseIndex γ ≤ F.morseIndex (loopIterate m γ)

/-- [Rademacher, Habilitationsschrift 1992, Theorem 4.1, pp. 24-25], with p. 42 for Finsler metrics: the
nullity of `c^m` is the sum of `N_c(z)` over the `m`-th roots of unity `z`, and `N_c(z) ≠ 0` only for
finitely many `z` (the eigenvalues of the linearized Poincaré map `P`). For Finsler metrics see also
[De Philippis, Marini, Mazzucchelli, Suhr, arXiv 2002.00415v2, p. 31],
`nul(γ) = dim ker(P − I)` in our notation, applied to `γ^m`; since `x^m − 1` has simple
roots, this is the sum of `dim ker(P − z)` over the roots `z`.
Translation: the statement is the same for the nullity with and without the direction of the circle;
the two differ by one in the number `N_c(1)`. -/
def NullityOfIterates : Prop :=
  ∀ (γ : C(ParamCircle, M)) (L : ℝ), F.IsClosedGeodesic γ L →
    ∃ N : ℂ → ℕ, N.support.Finite ∧ ∀ m : ℕ, 1 ≤ m →
      F.nullity (loopIterate m γ) = ∑ z ∈ Polynomial.nthRootsFinset m (1 : ℂ), (N z : ℕ∞)

/-! ### Inputs on the local groups -/

/-- The properties of the ranks at a point. In the sources `ρ γ q` is `dim C_q(L|_{N_γ}, γ; k)`: the
critical group in degree `q` at the point `γ` of the restriction of the energy to a local
characteristic manifold `N_γ`, whose dimension is the nullity of `γ` without the direction of the
circle; [Lu 1411.3209] writes `H⁰_q(L, γ; k)` for this group. The characteristic manifold is not
constructed here. -/
structure IsPointRank (k : Type) [Field k] (ρ : C(ParamCircle, M) → ℕ → ℕ∞) : Prop where
  /-- [Gromoll-Meyer, *On differentiable functions with isolated critical points*, Lemma 2], as cited
  in [Bangert-Long, arXiv 0709.1243v2, p. 13]: "the finiteness of `k_j(c)` follows from Lemma 2 of
  [GrM1]", for the critical groups of the energy on a local characteristic manifold at `c`.
  Bangert-Long have rational coefficients; we use the lemma for every field. -/
  finite : ∀ (γ : C(ParamCircle, M)) (L : ℝ), F.IsClosedGeodesic γ L → F.IsIsolated γ →
    ∀ q, ρ γ q < ⊤
  /-- [Lu, arXiv 1411.3209v2, p. 10]: "`H⁰_q(L, γ; K) = 0` for all `q ≥ 2 dim M − 1`." -/
  eq_zero : ∀ (γ : C(ParamCircle, M)) (L : ℝ), F.IsClosedGeodesic γ L → F.IsIsolated γ →
    ∀ q, 2 * n - 1 ≤ q → ρ γ q = 0
  /-- [Lu, arXiv 1212.2078v7, Theorem 1.10, p. 13]: "Let `K` be a field. Suppose that
  `m⁰(O) = m⁰(φ_m(O))`. Then `dim C_q(L|_{N_x}, x; K) = dim C_q(L|_{N_{x^m}}, x^m; K)` for all `q`
  for any `x ∈ O`." Both orbits are isolated. Lu's nullity `m⁰` leaves out the direction of the
  circle; equality of two nullities means the same in both conventions. -/
  iterate : ∀ (γ : C(ParamCircle, M)) (L : ℝ) (m : ℕ), F.IsClosedGeodesic γ L → 1 ≤ m →
    F.IsIsolated γ → F.IsIsolated (loopIterate m γ) →
    F.nullity γ = F.nullity (loopIterate m γ) → ∀ q, ρ γ q = ρ (loopIterate m γ) q
  /-- [Lu, arXiv 1411.3209v2, (1.30), p. 10]: "if the Abelian group `K` is a field we get
  `dim C_q(L, O; K) ≤ 2 ∑_{i=0}^{1} dim H⁰_{q−m⁻(L,O)−i}(L, γ; K)` for all `q`", for an isolated
  critical orbit `O`. Groups in negative degrees are zero, which is the condition `I + i ≤ q`. The
  group of the circle is written as `H_q(Λ(γ) ∪ S¹·γ, Λ(γ))`; by [Lu, arXiv 1212.2078v7, p. 11] this
  agrees with the critical group of the functional. -/
  circle_le : ∀ (γ : C(ParamCircle, M)) (L : ℝ) (I : ℕ), F.IsClosedGeodesic γ L →
    F.IsIsolated γ → F.morseIndex γ = I → ∀ q,
      edim k (relHomology k (Set.subset_union_left :
        F.belowLoop γ ⊆ F.belowLoop γ ∪ F.circle γ) q) ≤
        2 * ∑ i ∈ Finset.range 2, if I + i ≤ q then ρ γ (q - I - i) else 0

/-- The ranks at a point exist, with the properties of `IsPointRank`. -/
def PointRanks (k : Type) [Field k] : Prop := ∃ ρ, F.IsPointRank k ρ

/-- All inputs for the ordinary part of Proposition 2.1, over one field. -/
structure GeometryInputs (k : Type) [Field k] : Prop where
  small : F.SmallSublevels
  noCritical : F.NoCriticalLevel
  oneCritical : F.OneCriticalLevel k
  meanIndex : F.MeanIndexBound
  frequency : F.MeanFrequencyBound
  monotone : F.IndexMonotone
  nullity : F.NullityOfIterates
  pointRanks : F.PointRanks k

/-! ### Inputs for Lemma 3.2 -/

/-- [Heistercamp, arXiv 1105.3886v1, Appendix C, Theorem 7, p. 75], there attributed to Gromov, for a
compact simply connected manifold and free loops: "Given a Riemannian metric `g` on `M` there exists
a constant `κ = κ(g) > 0`, such that `H_j(Λ^{κt²}; 𝔽_p) → H_j(ΛM; 𝔽_p)` is surjective for `j ≤ t`."
There `Λ^a = {E ≤ a}` with `E(q) = ½ ∫ |q'|²`, and `𝔽_p` is `ℤ/p` for a prime `p` and `ℚ` for `p = 0`.
Translation: `E ≤ κt²` is `energy ≤ 2κt²` for the energy without the factor `½`. The loop space
`F.LoopSpace` of any Finsler metric `F` is the space of the loops of class `H¹` with the `H¹` topology,
which does not depend on the metric; so it serves as the model of `ΛM`, and the energy which cuts out
the sublevels is that of `g`. The field `k` is one of the `𝔽_p`. -/
def GromovSurjectivity (F : FinslerMetric n M) (g : RiemannianMetric n M) : Prop :=
  ∃ κ > (0 : ℝ), ∀ (k : Type) [Field k], ((∃ p : ℕ, p.Prime ∧ Nonempty (k ≃+* ZMod p)) ∨
      Nonempty (k ≃+* ℚ)) → ∀ (t : ℝ) (j : ℕ), (j : ℝ) ≤ t →
    Function.Surjective (relHomologyMap k
      (Set.empty_subset {γ : F.LoopSpace |
        (FinslerMetric.ofRiemannian g).energy γ.1 ≤ ENNReal.ofReal (2 * (κ * t ^ 2))})
      (Set.empty_subset (Set.univ : Set F.LoopSpace)) subset_rfl (Set.subset_univ _) j)

end FinslerMetric

/-! ### The inputs with the standing hypotheses of the sources -/

/-- The printed theorems used for Proposition 2.1, for all closed connected manifolds of dimension at
least two, all reversible Finsler metrics and all fields. -/
def PrintedGeometry : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)
    (k : Type) [Field k], 2 ≤ n → F.GeometryInputs k

/-- Gromov's theorem as printed in [Heistercamp], for all compact simply connected manifolds and all
smooth Riemannian metrics. -/
def PrintedGromov : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [SimplyConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)
    (g : RiemannianMetric n M), F.GromovSurjectivity g

end RecipLen
