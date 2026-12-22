-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Odd.Assemble
public import RecipLen.Borel
public import RecipLen.FillingBound
public import RecipLen.Several

/-!
The hypotheses of Section 4 on the real loop space: the Gysin sequence, the cohomology of the cyclic
group, localization at a regular cut, the splitting at a crossing, and the facts on the whole loop
space.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal
open GeodesicReciprocal

noncomputable section

namespace RecipLen

namespace Odd

/-! ### The groups -/

/-- The rotations, as a subgroup of `O(2)`. -/
abbrev circleT : Subgroup circleIsometries := rotations.subgroupOf circleIsometries

/-- The cyclic group `C_p` of the rotations by multiples of `1/p`. -/
abbrev cyc (p : ℕ) : Subgroup circleIsometries := Subgroup.zpowers (rot ((1 / p : ℝ) : ParamCircle))

theorem cyc_le (p : ℕ) : cyc p ≤ circleT := by
  rw [cyc, Subgroup.zpowers_le]
  exact ⟨((1 / p : ℝ) : ParamCircle), fun _ ↦ rfl⟩

theorem rev_mem_normalizer_circleT :
    rev ∈ Subgroup.normalizer (circleT : Set circleIsometries) := rev_mem_normalizer_rotations

theorem rev_mem_normalizer_one :
    rev ∈ Subgroup.normalizer ((⊥ : Subgroup circleIsometries) : Set circleIsometries) := by
  rw [Subgroup.normalizer_eq_top]; trivial

theorem rev_mem_normalizer_cyc (p : ℕ) :
    rev ∈ Subgroup.normalizer (cyc p : Set circleIsometries) := by
  have h1 : ∀ s : ParamCircle, rev * rot s * rev⁻¹ = (rot s)⁻¹ := fun s ↦ by
    rw [rev_mul_rot, rot_inv, mul_assoc, mul_inv_cancel, mul_one]
  have h2 : ∀ x ∈ cyc p, rev * x * rev⁻¹ ∈ cyc p := by
    rintro x ⟨i, rfl⟩
    refine ⟨-i, ?_⟩
    change (rot _) ^ (-i) = rev * (rot _) ^ i * rev⁻¹
    rw [← conj_zpow, h1, inv_zpow, zpow_neg]
  rw [Subgroup.mem_normalizer_iff]
  refine fun x ↦ ⟨h2 x, fun h ↦ ?_⟩
  have h3 := h2 _ h
  rwa [rev_inv, mul_assoc, mul_assoc, mul_assoc, rev_mul_self, mul_one, ← mul_assoc, rev_mul_self,
    one_mul] at h3

/-! ### Invariant pairs -/

/-- A pair of subspaces invariant under rotations and reversal. -/
structure InvPair (Y : Type) [MulAction circleIsometries Y] where
  A : Set Y
  B : Set Y
  le : A ⊆ B
  invA : ∀ (g : circleIsometries), ∀ y ∈ A, g • y ∈ A
  invB : ∀ (g : circleIsometries), ∀ y ∈ B, g • y ∈ B

namespace InvPair

variable {Y : Type} [MulAction circleIsometries Y] [TopologicalSpace Y] (P P' : InvPair Y)
  (G G' : Subgroup circleIsometries) (k : Type) [Field k] (j : ℕ)

/-- `H^j_G(B, A; k)`. For the trivial group this is the cohomology of `E × B` relative to `E × A`. -/
abbrev H : Type := borelCohomology G k P.le j

variable {P P'} in
/-- Restriction to a smaller pair. -/
def res (hA : P.A ⊆ P'.A) (hB : P.B ⊆ P'.B) : P'.H G k j →ₗ[k] P.H G k j :=
  relCohomologyMap k _ _ (Borel.above_mono G hA) (Borel.above_mono G hB) j

variable {G G'} in
/-- Restriction to a smaller group. -/
def restr (h : G ≤ G') : P.H G' k j →ₗ[k] P.H G k j := borelRestrict k P.le h j

variable {G} [ContinuousConstSMul circleIsometries Y] in
/-- The action of the reversal. -/
def turn (h : rev ∈ Subgroup.normalizer (G : Set circleIsometries)) : P.H G k j →ₗ[k] P.H G k j :=
  borelTurn k P.le h (P.invA rev) (P.invB rev) j

end InvPair

/-! ### The Gysin sequence -/

/-- **The Gysin sequence** of the circle bundle `E × B → (E × B) / T` for invariant pairs of
subspaces of `Y`: `u` is the product with the Euler class, `out` the integration over the fibre.
[Hatcher, Algebraic Topology, Section 4.D]; for pairs, with the signs, [CDZ, (2.1), p. 5]. The
reversal covers the bundle and reverses the fibre, so that `R u = - u R` and `R out = - out R`.
The structure asks only for linear maps with the laws below. That `u` is the product with the Euler
class and `out` the integration over the fibre is where they come from; it is not a field. -/
structure GysinData (k Y : Type) [Field k] [MulAction circleIsometries Y] [TopologicalSpace Y]
    [ContinuousConstSMul circleIsometries Y] where
  u : ∀ (P : InvPair Y) (j : ℕ), P.H circleT k j →ₗ[k] P.H circleT k (j + 2)
  out : ∀ (P : InvPair Y) (j : ℕ), P.H ⊥ k (j + 1) →ₗ[k] P.H circleT k j
  u_res : ∀ {P P' : InvPair Y} (hA : P.A ⊆ P'.A) (hB : P.B ⊆ P'.B) (j : ℕ),
    (u P j).comp (InvPair.res circleT k j hA hB) =
      (InvPair.res circleT k (j + 2) hA hB).comp (u P' j)
  turn_u : ∀ (P : InvPair Y) (j : ℕ),
    (P.turn k (j + 2) rev_mem_normalizer_circleT).comp (u P j) =
      -(u P j).comp (P.turn k j rev_mem_normalizer_circleT)
  turn_out : ∀ (P : InvPair Y) (j : ℕ),
    (P.turn k j rev_mem_normalizer_circleT).comp (out P j) =
      -(out P j).comp (P.turn k (j + 1) rev_mem_normalizer_one)
  ker_zero : ∀ P : InvPair Y, LinearMap.ker (P.restr k 0 (bot_le : ⊥ ≤ circleT)) = ⊥
  ker_one : ∀ P : InvPair Y, LinearMap.ker (P.restr k 1 (bot_le : ⊥ ≤ circleT)) = ⊥
  ker_succ : ∀ (P : InvPair Y) (j : ℕ),
    LinearMap.ker (P.restr k (j + 2) (bot_le : ⊥ ≤ circleT)) = LinearMap.range (u P j)
  zero_surjective : ∀ P : InvPair Y, Function.Surjective (P.restr k 0 (bot_le : ⊥ ≤ circleT))
  ker_out : ∀ (P : InvPair Y) (j : ℕ),
    LinearMap.ker (out P j) = LinearMap.range (P.restr k (j + 1) (bot_le : ⊥ ≤ circleT))
  range_out : ∀ (P : InvPair Y) (j : ℕ), LinearMap.range (out P j) = LinearMap.ker (u P j)

/-- [CDZ, (2.2), p. 6]: for `C_p ⊂ T`, `p` an odd prime and `k` of characteristic `p`,
`H^*_{C_p}(Y; k) = A(Y) ⊕ s A(Y)` naturally for invariant pairs `Y`, where `|s| = 1` and the reversal
maps `s` to `-s`. The first summand is embedded by restriction from the circle, and `s P j x` is the
product `s x` in the source. The structure asks only for natural linear maps `s P j` with the sign
under the reversal and the direct sum; that they are products with one class is not a field. -/
structure CyclicData (p : ℕ) (k Y : Type) [Field k] [MulAction circleIsometries Y]
    [TopologicalSpace Y] [ContinuousConstSMul circleIsometries Y] where
  s : ∀ (P : InvPair Y) (j : ℕ), P.H circleT k j →ₗ[k] P.H (cyc p) k (j + 1)
  s_res : ∀ {P P' : InvPair Y} (hA : P.A ⊆ P'.A) (hB : P.B ⊆ P'.B) (j : ℕ),
    (s P j).comp (InvPair.res circleT k j hA hB) =
      (InvPair.res (cyc p) k (j + 1) hA hB).comp (s P' j)
  turn_s : ∀ (P : InvPair Y) (j : ℕ),
    (P.turn k (j + 1) (rev_mem_normalizer_cyc p)).comp (s P j) =
      -(s P j).comp (P.turn k j rev_mem_normalizer_circleT)
  zero_bijective : ∀ P : InvPair Y, Function.Bijective (P.restr k 0 (cyc_le p))
  succ_bijective : ∀ (P : InvPair Y) (j : ℕ),
    Function.Bijective ((P.restr k (j + 1) (cyc_le p)).coprod (s P j))

/-- The cyclic group `C_p` acts trivially on the pair. -/
def InvPair.IsFixed {Y : Type} [MulAction circleIsometries Y] (P : InvPair Y) (p : ℕ) : Prop :=
  ∀ y ∈ P.B, rot ((1 / p : ℝ) : ParamCircle) • y = y

/-- [CDZ, (2.3), p. 6]: if `C_p` acts trivially on the pair `Y`, then `A(Y) = B(Y)[u]`. It is the
Künneth formula for `BC_p × Y` after division by the class `s`, so it is natural in `Y` and linear
over `k[u]`. The value `κ Y m j x` is the coefficient in `B^j(Y)` of the power `u^i`,
`m = j + 2 i`. For other pairs `κ` carries no information. The structure asks only for the laws below:
naturality, the shift by `u`, the support in the degrees `j + 2 i`, and that the coefficients
determine a class and can be prescribed one at a time. That `κ` is the coefficient of the source, with
its normalization, is not a field. -/
structure KunnethData (p : ℕ) {k Y : Type} [Field k] [MulAction circleIsometries Y]
    [TopologicalSpace Y] [ContinuousConstSMul circleIsometries Y] (G : GysinData k Y) where
  κ : ∀ (P : InvPair Y) (m j : ℕ), P.H circleT k m →ₗ[k] P.H ⊥ k j
  κ_res : ∀ {P P' : InvPair Y}, P.IsFixed p → P'.IsFixed p → ∀ (hA : P.A ⊆ P'.A) (hB : P.B ⊆ P'.B)
    (m j : ℕ), (κ P m j).comp (InvPair.res circleT k m hA hB) =
      (InvPair.res ⊥ k j hA hB).comp (κ P' m j)
  κ_u : ∀ P : InvPair Y, P.IsFixed p → ∀ m j, (κ P (m + 2) j).comp (G.u P m) = κ P m j
  κ_support : ∀ P : InvPair Y, P.IsFixed p → ∀ m j, (∀ i, m ≠ j + 2 * i) → κ P m j = 0
  eq_zero : ∀ P : InvPair Y, P.IsFixed p → ∀ m (x : P.H circleT k m), (∀ j, κ P m j x = 0) → x = 0
  exists_eq : ∀ P : InvPair Y, P.IsFixed p → ∀ j i (y : P.H ⊥ k j), ∃ x : P.H circleT k (j + 2 * i),
    κ P (j + 2 * i) j x = y ∧ ∀ j' ≠ j, κ P (j + 2 * i) j' x = 0

/-- The cited facts on the circle and its cyclic subgroup together, for the same class `u`. -/
structure CircleData (p : ℕ) (k Y : Type) [Field k] [MulAction circleIsometries Y]
    [TopologicalSpace Y] [ContinuousConstSMul circleIsometries Y] where
  gysin : GysinData k Y
  cyclic : CyclicData p k Y
  kunneth : KunnethData p gysin

/-! ### Direct sums of relative groups -/

/-- `H_j(C, A)` is the direct sum of the groups `H_j(P i, A)`, by the maps induced by the
inclusions. -/
def Splits (k : Type) [Field k] {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] {A C : Set X}
    (P : ι → Set X) (hAP : ∀ i, A ⊆ P i) (hAC : A ⊆ C) (hPC : ∀ i, P i ⊆ C) (j : ℕ) : Prop :=
  (∀ v : ∀ i, relHomology k (hAP i) j,
    ∑ i, relHomologyMap k (hAP i) hAC subset_rfl (hPC i) j (v i) = 0 → ∀ i, v i = 0) ∧
  ∀ z : relHomology k hAC j, ∃ v : ∀ i, relHomology k (hAP i) j,
    z = ∑ i, relHomologyMap k (hAP i) hAC subset_rfl (hPC i) j (v i)

end Odd

namespace FinslerMetric

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

open RecipLen.Odd

/-- The pair `(X_a, M)`. -/
def levelPair (a : Level) : InvPair F.LoopSpace where
  A := F.constantLoops
  B := F.sublevel a.1
  le := F.constantLoops_subset a.2
  invA g _ h := F.smul_mem_constantLoops g h
  invB g _ h := F.smul_mem_sublevel a.1 g h

/-- The pair `(X_b, X_a)`. -/
def crossPair {a b : Level} (h : a ≤ b) : InvPair F.LoopSpace where
  A := F.sublevel a.1
  B := F.sublevel b.1
  le := F.sublevel_mono h
  invA g _ h := F.smul_mem_sublevel a.1 g h
  invB g _ h := F.smul_mem_sublevel b.1 g h

/-- The loops fixed by `C_p` are invariant under rotations and reversal. -/
theorem smul_mem_fixedLoops (p : ℕ) (g : circleIsometries) {γ : F.LoopSpace}
    (h : γ ∈ F.fixedLoops p) : g • γ ∈ F.fixedLoops p := by
  set z : circleIsometries := rot ((1 / p : ℝ) : ParamCircle) with hz
  have h1 : z • γ = γ := h
  have h2 : z⁻¹ • γ = γ := by rw [inv_smul_eq_iff, h1]
  change z • g • γ = g • γ
  obtain ⟨s, rfl | rfl⟩ := eq_rot_or g
  · rw [smul_smul, hz, ← rot_add, add_comm, rot_add, mul_smul, ← hz, h1]
  · have h3 : z * (rot s * rev) = rot s * rev * z⁻¹ := by
      rw [hz, rot_inv, mul_assoc, rev_mul_rot, neg_neg, ← mul_assoc, ← mul_assoc, ← rot_add,
        ← rot_add, add_comm]
    rw [smul_smul, h3, mul_smul, h2]

/-- The pair `(X_a ∩ Fix C_p, M)`. -/
def fixedPair (p : ℕ) (a : Level) : InvPair F.LoopSpace where
  A := F.constantLoops
  B := F.sublevel a.1 ∩ F.fixedLoops p
  le := Set.subset_inter (F.constantLoops_subset a.2) fun _ h ↦ F.smul_eq_of_mem_constantLoops _ h
  invA g _ h := F.smul_mem_constantLoops g h
  invB g _ h := ⟨F.smul_mem_sublevel a.1 g h.1, F.smul_mem_fixedLoops p g h.2⟩

/-! ### Cited facts -/

/-- `J_∞(q) = σ(B_∞^q) - σ(B_∞^{q-1})` on the whole loop space relative to the constant loops. -/
def traceAtInfinity (k : Type) [Field k] (q : ℕ) : ℤ :=
  OddSystem.diff (fun j ↦ sig ((F.levelPair Level.top).turn k j rev_mem_normalizer_one)) q

/-- [CDZ, Proposition 3.1]: for every sufficiently large prime `p` the map from the circle
cohomology to the ordinary cohomology of `(ΛM, M)` is onto in the degrees of one parity `ε`, and
`|J_∞(q)| ≥ 1` along an infinite arithmetic progression of degrees of this parity, which does not
depend on `p`. -/
def WholeSpaceFacts : Prop :=
  ∃ ε q0 g : ℕ, 0 < g ∧ (∀ i, (q0 + g * i) % 2 = ε % 2) ∧ ∃ bad : Finset ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p ∉ bad →
      (∀ j, j % 2 = ε % 2 → Function.Surjective
        ((F.levelPair Level.top).restr (ZMod p) j (bot_le : ⊥ ≤ circleT))) ∧
      ∀ i, F.traceAtInfinity (ZMod p) (q0 + g * i) ≠ 0

/-- The conclusion of **Lemma 4.1**. -/
def FillingBounds : Prop :=
  ∃ C > (0 : ℝ), ∃ bad : Finset ℕ, ∀ (p : ℕ) [Fact p.Prime], p ∉ bad →
    ∃ D ≥ (0 : ℝ), ∃ E ≥ (0 : ℝ), FillingBound F (ZMod p) C D E

/-! ### The two steps of the paper which are proved in `OddJoin.lean` -/

/-- Proved in `OddJoin.lean`. **Localization at the finite regular cuts** for the group `C_p`: the inclusion of the fixed loops is an isomorphism of the `C_p`-equivariant homology of
`(X_a, M)` in all high degrees. This is (5) before "return to loops and take the quotient by `s`";
that last step is proved in `RecipLen.Odd.Fixed`. -/
def CyclicLocalization (p : ℕ) (k : Type) [Field k] : Prop :=
  ∀ a : Level, F.IsRegularCut a.1 → ∃ N : ℕ, ∀ q > N, Function.Bijective
    (relHomologyMap k (Borel.above_mono (cyc p) (F.fixedPair p a).le)
      (Borel.above_mono (cyc p) (F.levelPair a).le) subset_rfl
      (Borel.above_mono (cyc p) Set.inter_subset_left) q)

/-- The oriented circles of length `c`. -/
def CirclesAt (r : F.Representatives) (c : ℝ≥0∞) : Type :=
  {q : F.primeImages × ℕ × ℤˣ //
    1 ≤ q.2.1 ∧ ENNReal.ofReal (q.2.1 * (r.geodesic q.1).length) = c}

/-- Proved in `OddJoin.lean`. **The splitting at one crossing** `a < c < b` for the group `C_p`: the group of `(X_b, X_a)` is that of `(X_b, X_c)`, and this is the direct sum of the groups
of `(X_c ∪ S, X_c)` over the oriented circles `S` of length `c`, by the maps induced by the
inclusions. Nothing is said about the reversal. -/
def CrossingPieces (r : F.Representatives) (p : ℕ) (k : Type) [Field k] : Prop :=
  ∀ (a b c : Level) (hac : a ≤ c) (hcb : c ≤ b), a < c → c < b → F.IsRegularCut a.1 →
    F.IsRegularCut b.1 → (∀ x ∈ Set.Icc a.1 b.1, x ≠ c.1 → F.IsRegularCut x) → ∀ j,
      Function.Bijective (relHomologyMap k
        (Borel.above_mono (cyc p) (F.sublevel_mono (hac.trans hcb)))
        (Borel.above_mono (cyc p) (F.sublevel_mono hcb))
        (Borel.above_mono (cyc p) (F.sublevel_mono hac)) subset_rfl j) ∧
      ∀ [Fintype (F.CirclesAt r c.1)],
        ∃ hPC : ∀ i : F.CirclesAt r c.1,
          Borel.above (cyc p) (F.sublevel c.1 ∪ F.orbit (r.geodesic i.1.1) i.1.2.1 i.1.2.2) ⊆
            Borel.above (cyc p) (F.sublevel b.1),
          Splits k (fun i : F.CirclesAt r c.1 ↦
              Borel.above (cyc p) (F.sublevel c.1 ∪ F.orbit (r.geodesic i.1.1) i.1.2.1 i.1.2.2))
            (fun _ ↦ Borel.above_mono (cyc p) Set.subset_union_left)
            (Borel.above_mono (cyc p) (F.sublevel_mono hcb)) hPC j

end FinslerMetric

end RecipLen
