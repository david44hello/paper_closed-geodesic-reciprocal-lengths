-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Lemma31.Model
public import RecipLen.CohomologyRing
public import RecipLen.Local

/-!
The cited theorems used in the proof of Lemma 3.1, in their textbook form. They enter as named
hypotheses. The notion "minimal model of a space" is the textbook one: a quasi-isomorphism to the
algebra `A_PL(X)` of polynomial differential forms on the singular simplices of `X`.
-/

@[expose] public section

open scoped Manifold ContDiff

noncomputable section

namespace RecipLen.Lemma31

/-! ### Polynomial differential forms on a space -/

/-- Degrees of the generators `t_1, …, t_n` (left, degree `0`) and `dt_1, …, dt_n` (right,
degree `1`). -/
def aplDeg (n : ℕ) : Fin n ⊕ Fin n → ℕ := Sum.elim (fun _ ↦ 0) fun _ ↦ 1

/-- The algebra `(A_PL)_n = Λ(t_0, …, t_n, dt_0, …, dt_n) / (∑ t_i - 1, ∑ dt_i)` of polynomial
forms with rational coefficients on the `n`-simplex, written as the free algebra on
`t_1, …, t_n, dt_1, …, dt_n` [Félix–Halperin–Thomas, §10]. -/
abbrev APL (n : ℕ) : Type := FreeGC (aplDeg n)

theorem aplDgen_shift (n : ℕ) : OddShift (aplDeg n)
    (Sum.elim (fun i ↦ gen (aplDeg n) (.inr i)) fun _ ↦ 0) := by
  rintro (i | i)
  · exact ⟨1, ⟨0, rfl⟩, gen_mem_homog (deg := aplDeg n) (.inr i)⟩
  · exact ⟨0, ⟨0, rfl⟩, zero_mem _⟩

/-- The exterior derivative: the derivation with `d(t_i) = dt_i`, `d(dt_i) = 0`. -/
def aplD (n : ℕ) : APL n →ₗ[ℚ] APL n := deriv (aplDgen_shift n)

/-- The barycentric coordinates `t_0 = 1 - ∑ t_i, t_1, …, t_n`. -/
def bary (n : ℕ) : Fin (n + 1) → APL n :=
  Fin.cases (1 - ∑ i, gen (aplDeg n) (.inl i)) fun i ↦ gen (aplDeg n) (.inl i)

/-- Their differentials `dt_0 = -∑ dt_i, dt_1, …, dt_n`. -/
def dbary (n : ℕ) : Fin (n + 1) → APL n :=
  Fin.cases (- ∑ i, gen (aplDeg n) (.inr i)) fun i ↦ gen (aplDeg n) (.inr i)

theorem bary_mem (n : ℕ) (k : Fin (n + 1)) : bary n k ∈ homog (aplDeg n) 0 := by
  refine Fin.cases ?_ (fun i ↦ ?_) k
  · exact sub_mem one_mem_homog (sum_mem fun i _ ↦ gen_mem_homog (deg := aplDeg n) (.inl i))
  · exact gen_mem_homog (deg := aplDeg n) (.inl i)

theorem dbary_mem (n : ℕ) (k : Fin (n + 1)) : dbary n k ∈ homog (aplDeg n) 1 := by
  refine Fin.cases ?_ (fun i ↦ ?_) k
  · exact neg_mem (sum_mem fun i _ ↦ gen_mem_homog (deg := aplDeg n) (.inr i))
  · exact gen_mem_homog (deg := aplDeg n) (.inr i)

/-- Pullback of forms along the affine map of simplices given by a map `f` of vertices:
`t_i ↦ ∑_{f k = i} t_k` and `dt_i ↦ ∑_{f k = i} dt_k`. -/
def aplPull {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) : APL n →ₐ[ℚ] APL m :=
  lift (deg := aplDeg n)
    (f := Sum.elim (fun i ↦ ∑ k with f k = i.succ, bary m k) fun i ↦ ∑ k with f k = i.succ, dbary m k)
    (gradedCommute_of_homog (by
      rintro (i | i)
      · exact sum_mem fun k _ ↦ bary_mem m k
      · exact sum_mem fun k _ ↦ dbary_mem m k))

section Forms

variable (X : Type) [TopologicalSpace X]

/-- Families of polynomial forms, one for each singular simplex. -/
abbrev FormFamily : Type := (n : ℕ) → C(TopSimplex n, X) → APL n

/-- `A_PL^p(X)`: families of `p`-forms, one on each singular simplex of `X`, compatible with all
face and degeneracy maps. -/
def Form (p : ℕ) : Submodule ℚ (FormFamily X) where
  carrier := {η | (∀ n σ, η n σ ∈ homog (aplDeg n) p) ∧
    ∀ (m n : ℕ) (f : Fin (m + 1) →o Fin (n + 1)) (σ : C(TopSimplex n, X)),
      η m (σ.comp (simplexMap f)) = aplPull f (η n σ)}
  zero_mem' := ⟨fun _ _ ↦ zero_mem _, fun _ _ _ _ ↦ (map_zero _).symm⟩
  add_mem' := fun ha hb ↦ ⟨fun n σ ↦ add_mem (ha.1 n σ) (hb.1 n σ), fun m n f σ ↦
    (congrArg₂ (· + ·) (ha.2 m n f σ) (hb.2 m n f σ)).trans (map_add _ _ _).symm⟩
  smul_mem' := fun c _ ha ↦ ⟨fun n σ ↦ Submodule.smul_mem _ c (ha.1 n σ), fun m n f σ ↦
    (congrArg (c • ·) (ha.2 m n f σ)).trans (map_smul _ _ _).symm⟩

/-- The differential of `A_PL(X)`, simplex by simplex. -/
def formD : FormFamily X →ₗ[ℚ] FormFamily X where
  toFun η n σ := aplD n (η n σ)
  map_add' _ _ := funext fun n ↦ funext fun _ ↦ (aplD n).map_add _ _
  map_smul' c _ := funext fun n ↦ funext fun _ ↦ (aplD n).map_smul c _

/-- The exact forms of each degree. -/
def exactForm : ℕ → Submodule ℚ (FormFamily X)
  | 0 => ⊥
  | p + 1 => (Form X p).map (formD X)

variable {X} in
/-- The exterior derivative commutes with pullback of forms. -/
theorem aplD_pull {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (a : APL n) :
    aplD m (aplPull f a) = aplPull f (aplD n a) := by
  have hm : IsOddDer (aplD m) := deriv_isOddDer _
  have hn : IsOddDer (aplD n) := deriv_isOddDer _
  have hb : ∀ k, aplD m (bary m k) = dbary m k := by
    refine Fin.cases ?_ fun i ↦ deriv_gen _ _
    change aplD m (1 - ∑ i, gen (aplDeg m) (.inl i)) = - ∑ i, gen (aplDeg m) (.inr i)
    rw [map_sub, hm.map_one, map_sum, zero_sub]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ deriv_gen _ _)
  have hdb : ∀ k, aplD m (dbary m k) = 0 := by
    refine Fin.cases ?_ fun i ↦ deriv_gen _ _
    change aplD m (- ∑ i, gen (aplDeg m) (.inr i)) = 0
    rw [map_neg, map_sum, Finset.sum_eq_zero fun i _ ↦ deriv_gen _ _, neg_zero]
  have hp : ∀ a, parity (aplDeg m) (aplPull f a) = aplPull f (parity (aplDeg n) a) := by
    intro a
    have : (parity (aplDeg m)).comp (aplPull f) = (aplPull f).comp (parity (aplDeg n)) := by
      refine algHom_ext fun i ↦ ?_
      have hi : aplPull f (gen (aplDeg n) i) ∈ homog (aplDeg m) (aplDeg n i) := by
        rw [aplPull, lift_gen]
        rcases i with i | i
        · exact sum_mem fun k _ ↦ bary_mem m k
        · exact sum_mem fun k _ ↦ dbary_mem m k
      rw [AlgHom.comp_apply, AlgHom.comp_apply, parity_homog hi, parity_gen, map_smul]
    exact congrArg (fun φ : APL n →ₐ[ℚ] APL m ↦ φ a) this
  induction a using alg_induction with
  | hc c => rw [AlgHom.commutes, hm.map_algebraMap, hn.map_algebraMap, map_zero]
  | hg i =>
    rcases i with i | i
    · rw [show aplD n (gen _ (.inl i)) = gen _ (.inr i) from deriv_gen _ _, aplPull, lift_gen,
        lift_gen]
      exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun k _ ↦ hb k)
    · rw [show aplD n (gen _ (.inr i)) = 0 from deriv_gen _ _, map_zero, aplPull, lift_gen]
      exact (map_sum _ _ _).trans (Finset.sum_eq_zero fun k _ ↦ hdb k)
  | hadd a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | hmul a b ha hb =>
    rw [map_mul, hm.leib, hn.leib, map_add, map_mul, map_mul, ha, hb, hp]

/-- The differential of a `p`-form is a `(p+1)`-form, so `A_PL(X)` is a complex. -/
theorem formD_mem {p : ℕ} {η : FormFamily X} (h : η ∈ Form X p) : formD X η ∈ Form X (p + 1) := by
  refine ⟨fun n σ ↦ ?_, fun m n f σ ↦ ?_⟩
  · refine (deriv_isOddDer (aplDgen_shift n)).raise ?_ (h.1 n σ)
    rintro (i | i)
    · rw [deriv_gen]; exact gen_mem_homog (deg := aplDeg n) (.inr i)
    · rw [deriv_gen]; exact zero_mem _
  · change aplD m (η m (σ.comp (simplexMap f))) = aplPull f (aplD n (η n σ))
    rw [h.2 m n f σ, aplD_pull]

end Forms

/-! ### Minimal models of spaces -/

namespace MinimalModel

variable (A : MinimalModel)

/-- The cocycles of `(ΛV, d)` of degree `j`. -/
def cocycles (j : ℕ) : Submodule ℚ (FreeGC A.deg) := homog A.deg j ⊓ LinearMap.ker A.d

/-- The coboundaries of `(ΛV, d)` of degree `j`. -/
def exact : ℕ → Submodule ℚ (FreeGC A.deg)
  | 0 => ⊥
  | j + 1 => (homog A.deg j).map A.d

theorem one_mem_cocycles : (1 : FreeGC A.deg) ∈ A.cocycles 0 :=
  ⟨one_mem_homog, A.d_isOddDer.map_one⟩

theorem mul_mem_cocycles {i j : ℕ} {a b : FreeGC A.deg} (ha : a ∈ A.cocycles i)
    (hb : b ∈ A.cocycles j) : a * b ∈ A.cocycles (i + j) := by
  refine ⟨mul_mem_homog ha.1 hb.1, ?_⟩
  change A.d (a * b) = 0
  rw [A.d_isOddDer.leib, show A.d a = 0 from ha.2, show A.d b = 0 from hb.2, mul_zero, zero_mul,
    add_zero]

/-- `(ΛV, d)` is a **minimal Sullivan model** of the space `X`: there is a quasi-isomorphism
`(ΛV, d) → A_PL(X)` of differential graded algebras [Félix–Halperin–Thomas, §12]. -/
def IsModelOf (X : Type) [TopologicalSpace X] : Prop :=
  ∃ φ : FreeGC A.deg →ₐ[ℚ] FormFamily X,
    (∀ j, ∀ a ∈ homog A.deg j, φ a ∈ Form X j) ∧ (∀ a, φ (A.d a) = formD X (φ a)) ∧
    (∀ j, ∀ a ∈ A.cocycles j, φ a ∈ exactForm X j → a ∈ A.exact j) ∧
    ∀ j, ∀ η ∈ Form X j, formD X η = 0 → ∃ a ∈ A.cocycles j, η - φ a ∈ exactForm X j

/-- The algebra `H(ΛV, d)` is generated by a single class: there is a cocycle `α` of some degree
`d` such that every class of degree `j` is zero or a multiple of a power `α^m`, `d m = j`. -/
def SingleClass : Prop :=
  ∃ (d : ℕ) (α : FreeGC A.deg), α ∈ A.cocycles d ∧ ∀ j, ∀ a ∈ A.cocycles j,
    a ∈ A.exact j ∨ ∃ (c : ℚ) (m : ℕ), d * m = j ∧ a - c • α ^ m ∈ A.exact j

end MinimalModel

/-! ### The singular cohomology ring -/

section Cohomology

variable (X : Type) [TopologicalSpace X]

/-- The coboundary of singular cochains as a linear map. -/
def coboundaryₗ (j : ℕ) : Cochain ℚ X j →ₗ[ℚ] Cochain ℚ X (j + 1) where
  toFun := coboundary
  map_add' c c' := funext fun σ ↦ by simp [coboundary, mul_add, Finset.sum_add_distrib]
  map_smul' q c := funext fun σ ↦ by
    simp only [coboundary, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The singular coboundaries of degree `j`. -/
def bdCochain : (j : ℕ) → Submodule ℚ (Cochain ℚ X j)
  | 0 => ⊥
  | j + 1 => LinearMap.range (coboundaryₗ X j)

/-- An isomorphism of graded algebras `H(ΛV, d) ≅ H^*(X; ℚ)` to the singular cohomology ring with
the cup product, written on representatives: `toFun a` is a cocycle in the image of the class of
`a`. The product of classes is stated for all choices of representatives. -/
structure CohomologyIso (A : MinimalModel) where
  /-- A cocycle representing the image of the class. -/
  toFun : ∀ j, A.cocycles j →ₗ[ℚ] Cochain ℚ X j
  cocycle : ∀ j a, coboundary (toFun j a) = 0
  well_defined : ∀ j (a : A.cocycles j), a.1 ∈ A.exact j → toFun j a ∈ bdCochain X j
  injective : ∀ j (a : A.cocycles j), toFun j a ∈ bdCochain X j → a.1 ∈ A.exact j
  surjective : ∀ j (z : Cochain ℚ X j), coboundary z = 0 → ∃ a, z - toFun j a ∈ bdCochain X j
  one : toFun 0 ⟨1, A.one_mem_cocycles⟩ = 1
  mul : ∀ i j (a : A.cocycles i) (b : A.cocycles j) (z : Cochain ℚ X i) (w : Cochain ℚ X j),
    z - toFun i a ∈ bdCochain X i → w - toFun j b ∈ bdCochain X j →
      cup z w - toFun (i + j) ⟨a.1 * b.1, A.mul_mem_cocycles a.2 b.2⟩ ∈ bdCochain X (i + j)

end Cohomology

/-! ### The cited theorems -/

/-- **[Félix–Halperin–Thomas, *Rational Homotopy Theory*, Proposition 12.2]**,
existence, for closed manifolds: a simply connected closed manifold (its rational homology has
finite type) has a minimal Sullivan model `(ΛV, d)` with `V = V^{≥2}` of finite type. -/
def ExistsMinimalModel : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [SimplyConnectedSpace M],
    ∃ A : MinimalModel, A.IsModelOf M

/-- **[Félix–Halperin–Thomas, *Rational Homotopy Theory*, §10 and §12]**: a Sullivan model of `X`
computes the rational cohomology ring, `H(ΛV, d) ≅ H(A_PL(X)) ≅ H^*(X; ℚ)` as graded algebras. -/
def ModelComputesCohomology : Prop :=
  ∀ (A : MinimalModel) (X : Type) [TopologicalSpace X], A.IsModelOf X →
    Nonempty (CohomologyIso X A)

/-- **[Vigué-Poirrier–Sullivan, first theorem on p. 637]**, for closed manifolds (they have the homotopy
type of finite complexes): if the simply connected `M` has minimal model `(ΛV, d)`, then the space
of closed curves on `M`, all continuous maps of the circle with the compact-open topology, has model
`(Λ(V ⊕ sV), D)` with `Dv = dv`, `D(sv) = -s(dv)`. We use only that this complex computes its
rational cohomology, the dual of rational homology. -/
def FreeLoopModel : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [SimplyConnectedSpace M]
    (A : MinimalModel), A.IsModelOf M → ∀ j : ℕ,
      Nonempty (coh A.loopComplex j ≃ₗ[ℚ]
        relCohomology ℚ (Set.empty_subset (Set.univ : Set C(ParamCircle, M))) j)

/-- The inclusion of the `H¹` loops into the continuous loops. -/
def loopIncl {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M) : C(F.LoopSpace, C(ParamCircle, M)) where
  toFun γ := γ.1
  continuous_toFun := by
    have h : Continuous fun γ : F.LoopSpace ↦ (γ.1, F.energy γ.1) := continuous_induced_dom
    exact continuous_fst.comp h

/-- **Comparison of `H¹` loops and continuous loops**, the sentence of the paper before the
quotient argument: the inclusion induces isomorphisms in rational homology. This is standard: the
inclusion is a homotopy equivalence, by short polygon approximation on compact families
[Klingenberg, *Lectures on Closed Geodesics*, §1.2; Milnor, *Morse Theory*, §17]. -/
def LoopComparison : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)
    (j : ℕ), Function.Bijective (relHomologyMapOf ℚ (loopIncl F)
      (Set.empty_subset (Set.univ : Set F.LoopSpace))
      (Set.empty_subset (Set.univ : Set C(ParamCircle, M)))
      (Set.mapsTo_empty _ _) (Set.mapsTo_univ _ _) j)

/-- **[Hatcher, *Algebraic Topology*, Theorem 3.26 and Proposition 3.29, with the universal
coefficient theorem over `ℚ`]**: a closed `n`-manifold has no rational cohomology above degree
`n`. -/
def ClosedManifoldVanishing : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M],
    ∀ j > n, ∀ z : Cochain ℚ M j, coboundary z = 0 → z ∈ bdCochain M j

/-- **[HV, Lemma 4.1]**: let `(ΛV, d)` be a minimal algebra with `V = V^{≥2}` (of finite type here)
and finite-dimensional cohomology, that is, with no cohomology in high degrees. The algebra
`H(ΛV)` is generated by a single class if and only if `dim V^odd ≤ 1`. -/
def SingleClassIff : Prop :=
  ∀ A : MinimalModel, (∃ N, ∀ j ≥ N, A.cocycles j ≤ A.exact j) →
    (A.SingleClass ↔ ∀ i i' : A.ι, Odd (A.deg i) → Odd (A.deg i') → i = i')

end RecipLen.Lemma31
