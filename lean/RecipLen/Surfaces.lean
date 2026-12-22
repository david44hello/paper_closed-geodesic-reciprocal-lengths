-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Assembly
public import RecipLen.LoopSpace
public import RecipLen.Counting
public import RecipLen.Surfaces.PathMetric
public import Mathlib.Tactic

/-!
Section 6: closed manifolds whose fundamental group maps onto `ℤ²`, and closed surfaces with
infinite fundamental group.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RecipLen

/-- Textbook input: on a closed manifold two loops which are uniformly close are freely
homotopic. -/
def CloseLoopsHomotopic {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M) :
    Prop :=
  ∃ ε > 0, ∀ γ₀ γ₁ : C(ParamCircle, M), (∀ t, F.dist (γ₀ t) (γ₁ t) < ε) → γ₀.Homotopic γ₁

/-- Textbook input (classification of surfaces): a closed surface with infinite fundamental group
has a finite covering whose fundamental group maps onto `ℤ²`. -/
def SurfaceCover : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] (F : FinslerMetric 2 M),
    (¬ ∀ x : M, Finite (FundamentalGroup M x)) →
    ∃ (c : FiniteCover F) (x₀ : c.Total) (φ : FundamentalGroup c.Total x₀ →* Multiplicative (ℤ × ℤ)),
      Function.Surjective φ

/-- The class `(1, m)`. -/
def cls (m : ℕ) : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd (1, (m : ℤ))

theorem cls_eq (m : ℕ) : Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) *
    Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ)) ^ m = cls m := by
  rw [← ofAdd_nsmul, ← ofAdd_add, cls]
  congr 1
  ext <;> simp

theorem cls_ne_one (m : ℕ) : cls m ≠ 1 := fun h ↦ by
  have := congrArg (fun z : Multiplicative (ℤ × ℤ) ↦ (Multiplicative.toAdd z).1) h
  simp [cls] at this

theorem cls_injective {m m' : ℕ} (h : cls m = cls m') : m = m' := by
  have := congrArg (fun z : Multiplicative (ℤ × ℤ) ↦ (Multiplicative.toAdd z).2) h
  simpa [cls] using this

theorem cls_ne_inv (m m' : ℕ) : cls m ≠ (cls m')⁻¹ := fun h ↦ by
  have := congrArg (fun z : Multiplicative (ℤ × ℤ) ↦ (Multiplicative.toAdd z).1) h
  simp [cls] at this

/-- The class `(1, m)` is not a proper multiple. -/
theorem eq_of_pow_eq_cls {u : Multiplicative (ℤ × ℤ)} {k m : ℕ} (h : u ^ k = cls m) :
    u = cls m := by
  have h1 := congrArg (fun z : Multiplicative (ℤ × ℤ) ↦ (Multiplicative.toAdd z).1) h
  have h2 : (k : ℤ) * (Multiplicative.toAdd u).1 = 1 := by simpa [cls] using h1
  have h3 : k = 1 := by
    have := Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ h2)
    omega
  simpa [h3] using h

/-- A period of a curve is a multiple of the length of its prime closed geodesic. -/
theorem FinslerMetric.PrimeClosedGeodesic.exists_mul_eq {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {F : FinslerMetric n M}
    (c : F.PrimeClosedGeodesic) {T : ℝ} (hT : 0 < T) (h : Function.Periodic c.curve T) :
    ∃ k : ℕ, T = k * c.length := by
  have hl := c.length_pos
  refine ⟨⌊T / c.length⌋₊, ?_⟩
  have h1 : (⌊T / c.length⌋₊ : ℝ) * c.length ≤ T :=
    (le_div_iff₀ hl).1 (Nat.floor_le (by positivity))
  have h2 : T < (⌊T / c.length⌋₊ + 1) * c.length := (div_lt_iff₀ hl).1 (Nat.lt_floor_add_one _)
  by_contra hne
  have h3 : 0 < T - ⌊T / c.length⌋₊ * c.length :=
    sub_pos.2 (lt_of_le_of_ne h1 fun e ↦ hne e.symm)
  have h4 := c.traversed_once _ h3 (h.sub_period (c.periodic.nat_mul _))
  linarith

/-- The argument of the paper for surfaces, for every closed manifold whose fundamental group maps
onto `ℤ²`: the shortest loops in the classes `(1, m)` are different primes of length at most
`A + B m`. -/
theorem diverges_of_onto_int_sq {n : ℕ} (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M) (hU : F.UniqueContinuation)
    (hT : F.DistInducesTopology) (hL : CloseLoopsHomotopic F) (x₀ : M)
    (φ : FundamentalGroup M x₀ →* Multiplicative (ℤ × ℤ)) (hφ : Function.Surjective φ)
    (r : F.Representatives) : F.reciprocalSum r = ⊤ := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hc : ∀ γ : ℝ → M, F.IsUnitGeodesic γ → Continuous γ := fun _ ↦ hT.continuous
  obtain ⟨g₁, hg₁⟩ := hφ (Multiplicative.ofAdd (1, 0))
  obtain ⟨g₂, hg₂⟩ := hφ (Multiplicative.ofAdd (0, 1))
  obtain ⟨a, ha0, ha1, ha⟩ := LoopClass.exists_curve φ g₁
  obtain ⟨b, hb0, hb1, hb⟩ := LoopClass.exists_curve φ g₂
  obtain ⟨Ta, Tb, hTa, hTb, H⟩ := hT.exists_shortest hL φ a b ha0 ha1 hb0 hb1
  rw [ha, hb, hg₁, hg₂] at H
  have key : ∀ m : ℕ, ∃ c : F.PrimeClosedGeodesic, c.length ≤ Ta + m * Tb ∧
      LoopClass.W φ ⟨c.curve, hc _ c.isGeodesic⟩ 0 c.length = cls m := by
    intro m
    have hm := H m
    rw [cls_eq] at hm
    obtain ⟨γ, T, hT0, hTle, hper, hgeo, hW⟩ := hm (cls_ne_one m)
    obtain ⟨c, hcγ, hcT⟩ := hgeo.exists_prime hT0 hper
    refine ⟨c, hcT.trans hTle, ?_⟩
    obtain ⟨k, hk⟩ := c.exists_mul_eq hT0 (hcγ ▸ hper)
    have e : (⟨c.curve, hc _ c.isGeodesic⟩ : C(ℝ, M)) = γ := by
      ext t
      exact congrFun hcγ t
    apply eq_of_pow_eq_cls (k := k)
    rw [← LoopClass.W_nat_mul φ (f := ⟨c.curve, hc _ c.isGeodesic⟩) c.periodic, ← hk, e, hW]
  choose c hcl hcW using key
  have hinj : ∀ m m', Set.range (c m).curve = Set.range (c m').curve → m = m' := by
    intro m m' h
    have hlen := F.length_eq_of_range_eq hU hc _ _ h
    obtain ⟨s, hs | hs⟩ := F.eq_up_to_phase_of_range_eq hU hc _ _ h
    · have h1 := LoopClass.W_shift φ ⟨(c m).curve, hc _ (c m).isGeodesic⟩ s 0 (c m').length
        ⟨(c m').curve, hc _ (c m').isGeodesic⟩ hs
      rw [hcW, ← hlen, add_zero, LoopClass.W_period φ (f := ⟨(c m).curve, hc _ (c m).isGeodesic⟩)
        (c m).periodic, hcW] at h1
      exact (cls_injective h1).symm
    · have h1 := LoopClass.W_reflect φ (f := ⟨(c m).curve, hc _ (c m).isGeodesic⟩)
        (c m).periodic s ⟨(c m').curve, hc _ (c m').isGeodesic⟩ hs
      rw [hcW, hlen, hcW] at h1
      exact absurd h1 (cls_ne_inv _ _)
  rw [F.reciprocalSum_eq_top_iff r]
  refine GeodesicReciprocal.section_6_surface_inf_pi1_divergence _
    { γ := fun m ↦ ⟨Set.range (c m).curve, c m, rfl⟩
      γ_inj := fun m m' h ↦ hinj m m' (congrArg Subtype.val h)
      A := Ta
      B := Tb + 1
      hB := by linarith
      len_le := fun m _ ↦ ?_ }
  have h1 := F.length_eq_of_range_eq hU hc (r.geodesic ⟨Set.range (c m).curve, c m, rfl⟩) (c m)
    (r.range_eq _)
  change (r.geodesic _).length ≤ _
  rw [h1]
  refine (hcl m).trans ?_
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  nlinarith

/-- Theorem 1.1 on closed surfaces with infinite fundamental group. -/
theorem diverges_infinite_group_dim_two (hO : OutsideFacts) (hS : SurfaceCover)
    (hL : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] (F : FinslerMetric 2 M),
      CloseLoopsHomotopic F) :
    DivergesOn 2 fun M _ ↦ ¬ ∀ x : M, Finite (FundamentalGroup M x) := by
  intro M _ _ _ _ _ _ hM F r
  obtain ⟨c, x₀, φ, hφ⟩ := hS M F hM
  have h := hO.unique_continuation 2 M F
  have h' := hO.unique_continuation 2 c.Total c.metric
  let r' := c.metric.nonempty_representatives.some
  exact descent F c h.2 h.1 (fun _ ↦ h.2.continuous) r r'
    (diverges_of_onto_int_sq c.Total c.metric h'.1 h'.2 (hL c.Total c.metric) x₀ φ hφ r')

/-- Textbook inputs on closed surfaces and on loops in closed manifolds. -/
structure SurfaceFacts : Prop where
  cover : SurfaceCover
  close_loops : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] (F : FinslerMetric 2 M),
    CloseLoopsHomotopic F

/-- **Theorem 1.1 in dimension two**: every closed surface, from the listed outside facts. -/
theorem theorem_1_1_surfaces (hO : OutsideFacts) (hC : CitedLowDim) (hS : SurfaceFacts) :
    DivergesOn 2 fun _ _ ↦ True := by
  intro M _ _ _ _ _ _ _ F r
  by_cases h : ∀ x : M, Finite (FundamentalGroup M x)
  · exact diverges_finite_group_dim_two hO hC M h F r
  · exact diverges_infinite_group_dim_two hO hS.cover hS.close_loops M h F r

end RecipLen
