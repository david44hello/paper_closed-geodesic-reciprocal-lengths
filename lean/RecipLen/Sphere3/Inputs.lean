-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Sphere3.Loops
public import RecipLen.Sphere3.Gap
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.Diffeomorph

/-!
The inputs of the three-sphere argument on the free loop space, each as a named statement:
three steps of the paper which are proved in `Cross.lean`, and two cited theorems.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RecipLen

namespace FinslerMetric

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

/-- The constant loops lie in every level. -/
theorem base_le (x : ℝ) : F.lev 0 ≤ F.lev x := by
  change (F.lev 0).1 ⊆ (F.lev x).1
  rw [lev_zero_val]
  exact Set.subset_union_left

/-- The labels at the length `x`: the prime images `S` and multiplicities `m ≥ 1` with
`m ℓ(S) = x`. -/
abbrev LabelAt (r : F.Representatives) (x : ℝ) : Type :=
  {q : F.primeImages × ℕ // 1 ≤ q.2 ∧ q.2 * (r.geodesic q.1).length = x}

/-- The level `x` with the two circles of a label at `x`. -/
abbrev labelPiece (r : F.Representatives) {x : ℝ} (q : F.LabelAt r x) : InvSet F.LoopSpace :=
  F.piece x (r.geodesic q.1.1) q.1.2

variable {F}

/-- Proved in `Cross.lean`: **one crossing**. For the group of the reversal and the
group of the reversal with the half turn, the cohomology of the pair above a critical open level `c`
is the direct sum over the labels at `c`, by restriction to the level with the two circles of one
label; and the group of a label for the reversal has the ranks of the ordinary group of one of its
two circles. -/
structure CrossingStep (r : F.Representatives) : Prop where
  split_R : ∀ (c b : ℝ) (hc : 0 < c) (hcb : c < b),
    (∀ x ∈ Set.Ioc c b, F.IsRegularCut (ENNReal.ofReal x)) →
    ∀ j, F.reflectionGroups.R.SplitsOver (F.lev_mono hcb.le) (P := F.labelPiece r (x := c))
      (fun _ ↦ F.lev_le_piece c _ _)
      (fun q ↦ F.piece_le_lev hcb (hc.trans hcb) _ _ q.2.2) j
  split_K : ∀ (c b : ℝ) (hc : 0 < c) (hcb : c < b),
    (∀ x ∈ Set.Ioc c b, F.IsRegularCut (ENNReal.ofReal x)) →
    ∀ j, F.reflectionGroups.K.SplitsOver (F.lev_mono hcb.le) (P := F.labelPiece r (x := c))
      (fun _ ↦ F.lev_le_piece c _ _)
      (fun q ↦ F.piece_le_lev hcb (hc.trans hcb) _ _ q.2.2) j
  rank : ∀ (c : ℝ) (q : F.LabelAt r c) (j : ℕ),
    edim (ZMod 2) (F.reflectionGroups.R.H (F.lev_le_piece c (r.geodesic q.1.1) q.1.2) j) =
      edim (ZMod 2) (F.localHomology (ZMod 2) (r.geodesic q.1.1) q.1.2 1 j)

/-- Proved in `Cross.lean`: the class `η` of degree three acts as zero on the
group of one label. -/
def LabelKill (r : F.Representatives) (C : ReflectionCalculus F.reflectionGroups) : Prop :=
  ∀ (c : ℝ) (q : F.LabelAt r c) (j : ℕ)
    (x : F.reflectionGroups.R.H (F.lev_le_piece c (r.geodesic q.1.1) q.1.2) j), C.η _ j x = 0

variable (F) in
/-- Proved in `Cross.lean`: **localization at one cut**. At a regular cut the
restriction to the loops fixed by the half turn is, for the group of the reversal and the half turn
and relative to the constant loops, an isomorphism in all sufficiently high degrees. -/
def LocalizationStep : Prop :=
  ∀ x : ℝ, 0 < x → F.IsRegularCut (ENNReal.ofReal x) →
    ∃ N, ∀ q ≥ N, Function.Bijective (F.reflectionGroups.K.res (F.base_le_fixLev x) (F.base_le x)
      le_rfl (F.fixLev_le x) q)

variable (F)

/-- The conclusion of [Goel, Proposition 3.3]: uniform death, spectral resonance, and a uniform
bound for the ranks of the free loop space. -/
def Resonance : Prop :=
  ∃ D Csp χ : ℝ, 0 ≤ D ∧ 0 ≤ Csp ∧ 0 < χ ∧
    (∀ (j : ℕ) (a : ℝ≥0∞) (ha : 0 < a),
      LinearMap.ker (F.levelMap (ZMod 2) ha le_top j) ≤
        LinearMap.ker (F.levelMap (ZMod 2) ha (le_self_add : a ≤ a + ENNReal.ofReal D) j)) ∧
    (∀ (j : ℕ) (a : ℝ) (ha : 0 < a), a < χ * j - Csp →
      F.levelMap (ZMod 2) (ENNReal.ofReal_pos.2 ha) le_top j = 0) ∧
    (∀ (j : ℕ) (a : ℝ) (ha : 0 < a), χ * j + Csp < a →
      Function.Surjective (F.levelMap (ZMod 2) (ENNReal.ofReal_pos.2 ha) le_top j)) ∧
    ∃ N : ℕ, ∀ j, edim (ZMod 2) (F.levelHomology (ZMod 2) ENNReal.zero_lt_top j) ≤ N

end FinslerMetric

/-- **Two printed facts joined, for the three-sphere**, with `𝔽₂` coefficients, for every reversible
Finsler metric.
(1) [Goel, Proposition 3.3], an earlier paper of the same author: "Let `(M,F)` be a closed simply
connected smooth strongly convex reversible Finsler manifold of dimension `n ≥ 2` whose based loop
homology `H_*(Ω; 𝔽₂)` and Goresky-Hingston cohomology powers satisfy the algebraic hypotheses of"
[CROSS, Lemma 2.10 and Proposition 2.11]. The conclusion is that of `Resonance`. The proposition does
not assume that there are finitely many prime closed geodesics.
(2) [CROSS, (2.8) to (2.10) and Proposition 2.11, pp. 21-23]: spheres satisfy these hypotheses,
"`H_*(ΩS^n; 𝔽₂) = 𝔽₂[v]`, `|v| = n - 1`; in this case we put `e = n - 1`, `ν = 2(n - 1)`, `u = v`,
`y = v²`". Here `n = 3`. -/
def GoelResonance : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M],
    Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
    ∀ F : FinslerMetric 3 M, F.Resonance

/-! ### The global decomposition -/

namespace ReflectionCalculus

variable {L : Type} [Preorder L] {Q : ReflectionGroups L} (C : ReflectionCalculus Q)

/-- Groups in equal degrees. -/
def degCast {a b : L} (h : a ≤ b) {i j : ℕ} (e : i = j) : Q.R.H h i →ₗ[ZMod 2] Q.R.H h j :=
  e ▸ LinearMap.id

/-- The monomials `w^i X_s` and `w^i η X_s` with `i < 3` of degree `j`, where `X_s` has degree
`4 s + 2`. -/
def monomials {a b : L} (h : a ≤ b) (X : ∀ s, Q.R.H h (4 * s + 2)) (j : ℕ) :
    ({p : ℕ × Fin 3 // 4 * p.1 + 2 + p.2 = j} ⊕ {p : ℕ × Fin 3 // 4 * p.1 + 2 + 3 + p.2 = j}) →
      Q.R.H h j :=
  Sum.elim (fun p ↦ degCast h p.2 (C.wPow h _ p.1.2 (X p.1.1)))
    fun p ↦ degCast h p.2 (C.wPow h _ p.1.2 (C.η h _ (X p.1.1)))

/-- **[CROSS, Proposition 4.1] for `n = 3`.** The class `X_s` is the class `X_r` of the source with
`r = s + 1`, of degree `λ_r = 4 r - 2 = 4 s + 2`. The group of the whole space is
`⨁ 𝔽₂[w, η]/(w³, η²) X_r`: the monomials form a basis in every degree, and `w³ = 0`, `η² = 0`. For
odd `r` (even `s`) the classes `w^i X_r` are restrictions of classes for `O(2)` killed by `U³`, for
even `r` (odd `s`) all monomials are restrictions of classes for `O(2)`. -/
structure SphereDecomposition {a b : L} (h : a ≤ b) (X : ∀ s, Q.R.H h (4 * s + 2)) : Prop where
  independent : ∀ j, LinearIndependent (ZMod 2) (C.monomials h X j)
  span : ∀ j, Submodule.span (ZMod 2) (Set.range (C.monomials h X j)) = ⊤
  w_cube : ∀ j x, C.w h (j + 2) (C.w h (j + 1) (C.w h j x)) = 0
  η_square : ∀ j x, C.η h (j + 3) (C.η h j x) = 0
  lift_torsion : ∀ s, Even s → ∀ i < 3, C.wPow h _ i (X s) ∈ C.torsionLift h (4 * s + 2 + i)
  lift_even : ∀ s, Odd s → ∀ i < 3,
    C.wPow h _ i (X s) ∈ LinearMap.range (Q.GR h (4 * s + 2 + i)) ∧
      C.wPow h _ i (C.η h _ (X s)) ∈ LinearMap.range (Q.GR h (4 * s + 2 + 3 + i))

section Decomposition

variable {C} {a b : L} {h : a ≤ b} {X : ∀ s, Q.R.H h (4 * s + 2)}

theorem SphereDecomposition.finrank_le (hX : C.SphereDecomposition h X) (j : ℕ) :
    Module.Finite (ZMod 2) (Q.R.H h j) ∧ Module.finrank (ZMod 2) (Q.R.H h j) ≤ 2 := by
  classical
  have s1 : Subsingleton {p : ℕ × Fin 3 // 4 * p.1 + 2 + p.2 = j} := ⟨by
    rintro ⟨⟨s, i⟩, h1⟩ ⟨⟨s', i'⟩, h2⟩
    simp only at h1 h2
    have := i.2
    have := i'.2
    refine Subtype.ext (Prod.ext ?_ (Fin.ext ?_))
    · change s = s'; omega
    · change (i : ℕ) = i'; omega⟩
  have s2 : Subsingleton {p : ℕ × Fin 3 // 4 * p.1 + 2 + 3 + p.2 = j} := ⟨by
    rintro ⟨⟨s, i⟩, h1⟩ ⟨⟨s', i'⟩, h2⟩
    simp only at h1 h2
    have := i.2
    have := i'.2
    refine Subtype.ext (Prod.ext ?_ (Fin.ext ?_))
    · change s = s'; omega
    · change (i : ℕ) = i'; omega⟩
  have := Fintype.ofFinite {p : ℕ × Fin 3 // 4 * p.1 + 2 + p.2 = j}
  have := Fintype.ofFinite {p : ℕ × Fin 3 // 4 * p.1 + 2 + 3 + p.2 = j}
  have c1 := Fintype.card_le_one_iff_subsingleton.2 s1
  have c2 := Fintype.card_le_one_iff_subsingleton.2 s2
  have hf : Module.Finite (ZMod 2) (Q.R.H h j) :=
    ⟨by rw [← hX.span j]; exact Submodule.fg_span (Set.finite_range _)⟩
  refine ⟨hf, ?_⟩
  have e := finrank_range_le_card (R := ZMod 2) (C.monomials h X j)
  rw [Set.finrank, hX.span j, finrank_top, Fintype.card_sum] at e
  omega

theorem SphereDecomposition.X_ne_zero (hX : C.SphereDecomposition h X) (s : ℕ) : X s ≠ 0 := by
  have e : C.monomials h X (4 * s + 2) (Sum.inl ⟨(s, 0), rfl⟩) = X s := rfl
  rw [← e]
  exact (hX.independent (4 * s + 2)).ne_zero _

theorem SphereDecomposition.X_mem (hX : C.SphereDecomposition h X) {s : ℕ} (hs : Even s) :
    X s ∈ C.torsionLift h (4 * s + 2) := hX.lift_torsion s hs 0 (by norm_num)

theorem torsionLift_le (j : ℕ) : C.torsionLift h j ≤ LinearMap.range (Q.GR h j) :=
  LinearMap.map_le_range

theorem wPow_η (l i : ℕ) (hi : i < 3) (x : Q.R.H h l) (e : l + 3 + i = l + i + 3) :
    degCast h e (C.wPow h (l + 3) i (C.η h l x)) = C.η h (l + i) (C.wPow h l i x) := by
  interval_cases i
  · rfl
  · exact (C.η_w h l x).symm
  · change C.w h _ (C.w h _ (C.η h l x)) = C.η h (l + 1 + 1) (C.w h _ (C.w h _ x))
    rw [C.η_w, C.η_w]

theorem SphereDecomposition.lifts (hX : C.SphereDecomposition h X) : C.LiftsToO2 h := by
  constructor
  · intro j hj
    rw [eq_top_iff, ← hX.span j, Submodule.span_le]
    rintro _ ⟨⟨⟨s, i⟩, e⟩ | ⟨⟨s, i⟩, e⟩, rfl⟩
    · simp only at e
      subst e
      obtain rfl : s = 0 := by omega
      exact torsionLift_le _ (hX.lift_torsion 0 (by simp) i i.2)
    · simp only at e
      omega
  · intro j
    rw [eq_top_iff, ← hX.span (j + 3), Submodule.span_le]
    rintro _ ⟨⟨⟨s, i⟩, e⟩ | ⟨⟨s, i⟩, e⟩, rfl⟩
    · refine Submodule.mem_sup_left ?_
      change degCast h e (C.wPow h _ i (X s)) ∈ LinearMap.range (Q.GR h (j + 3))
      simp only at e
      have key : ∀ j', ∀ e : 4 * s + 2 + (i : ℕ) = j',
          degCast h e (C.wPow h _ i (X s)) ∈ LinearMap.range (Q.GR h j') := by
        rintro _ rfl
        rcases Nat.even_or_odd s with hs | hs
        · exact torsionLift_le _ (hX.lift_torsion s hs i i.2)
        · exact (hX.lift_even s hs i i.2).1
      exact key _ e
    · change degCast h e (C.wPow h _ i (C.η h _ (X s))) ∈ _
      simp only at e
      rcases Nat.even_or_odd s with hs | hs
      · obtain rfl : j = 4 * s + 2 + i := by omega
        refine Submodule.mem_sup_right ?_
        rw [wPow_η _ _ i.2]
        exact ⟨_, hX.lift_torsion s hs i i.2, rfl⟩
      · refine Submodule.mem_sup_left ?_
        have key : ∀ j', ∀ e : 4 * s + 2 + 3 + (i : ℕ) = j',
            degCast h e (C.wPow h _ i (C.η h _ (X s))) ∈ LinearMap.range (Q.GR h j') := by
          rintro _ rfl
          exact (hX.lift_even s hs i i.2).2
        exact key _ e

end Decomposition

end ReflectionCalculus

end RecipLen
