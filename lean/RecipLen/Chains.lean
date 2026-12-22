-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.LoopSpace
public import RecipLen.CohomologyRing

/-!
An explicit model of singular chains: finitely supported functions on singular simplices, the
boundary, chains inside a subset, relative homology as cycles modulo boundaries, and the comparison
with the relative singular homology of simplicial sets.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped BigOperators

noncomputable section

namespace RecipLen

variable (k : Type) [Field k] (X : Type) [TopologicalSpace X]

/-! ### Chains and the boundary -/

/-- Singular `q`-chains of `X` with coefficients in `k`. -/
abbrev Chain (q : ℕ) : Type := C(TopSimplex q, X) →₀ k

/-- The boundary `∂σ = ∑ (-1)^i σ ∘ dᵢ` from degree `q + 1` to degree `q`. -/
def bdry (q : ℕ) : Chain k X (q + 1) →ₗ[k] Chain k X q :=
  ∑ i : Fin (q + 2), (-1 : k) ^ (i : ℕ) •
    Finsupp.lmapDomain k k fun σ : C(TopSimplex (q + 1), X) ↦ σ.comp (simplexMap (Fin.succAbove i))

/-- The boundary out of degree `q`, which is zero for `q = 0`. -/
def bdryFrom : (q : ℕ) → Chain k X q →ₗ[k] Chain k X (q - 1)
  | 0 => 0
  | q + 1 => bdry k X q

variable {k X}

theorem bdry_single {q : ℕ} (σ : C(TopSimplex (q + 1), X)) (a : k) :
    bdry k X q (Finsupp.single σ a) =
      ∑ i : Fin (q + 2), (-1 : k) ^ (i : ℕ) •
        Finsupp.single (σ.comp (simplexMap (Fin.succAbove i))) a := by
  simp [bdry, Finsupp.mapDomain_single]

variable (k) in
/-- The chains all of whose simplices lie in the subset `A`. -/
def chainsIn (A : Set X) (q : ℕ) : Submodule k (Chain k X q) :=
  Finsupp.supported k k {σ | ∀ t, σ t ∈ A}

theorem single_mem_chainsIn {A : Set X} {q : ℕ} {σ : C(TopSimplex q, X)} (hσ : ∀ t, σ t ∈ A)
    (a : k) : Finsupp.single σ a ∈ chainsIn k A q :=
  Finsupp.single_mem_supported k a hσ

theorem chainsIn_mono {A B : Set X} (h : A ⊆ B) (q : ℕ) : chainsIn k A q ≤ chainsIn k B q :=
  Finsupp.supported_mono fun _ hσ t ↦ h (hσ t)

@[simp] theorem chainsIn_univ (q : ℕ) : chainsIn k (Set.univ : Set X) q = ⊤ := by
  simp [chainsIn]

/-- A linear map sends chains in `A` into a subspace as soon as it does so for simplices in `A`. -/
theorem map_mem_of_chainsIn {A : Set X} {q : ℕ} {V : Type} [AddCommGroup V] [Module k V]
    (φ : Chain k X q →ₗ[k] V) (W : Submodule k V)
    (h : ∀ σ : C(TopSimplex q, X), (∀ t, σ t ∈ A) → φ (Finsupp.single σ 1) ∈ W)
    {z : Chain k X q} (hz : z ∈ chainsIn k A q) : φ z ∈ W := by
  have : chainsIn k A q ≤ W.comap φ := by
    rw [chainsIn, Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨σ, hσ, rfl⟩
    exact h σ hσ
  exact this hz

/-- The boundary of a chain in `A` is a chain in `A`. -/
theorem bdry_mem_chainsIn {A : Set X} {q : ℕ} {z : Chain k X (q + 1)}
    (hz : z ∈ chainsIn k A (q + 1)) : bdry k X q z ∈ chainsIn k A q := by
  refine map_mem_of_chainsIn _ _ (fun σ hσ ↦ ?_) hz
  rw [bdry_single]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  exact single_mem_chainsIn (k := k) (σ := σ.comp (simplexMap (Fin.succAbove i)))
    (fun t ↦ hσ _) 1

/-! ### Homology of a pair of graded subspaces -/

section HomologyMod

/-- The quotient of a subspace `Z` by the part of `B` inside `Z`. -/
abbrev SubQuot {M : Type} [AddCommGroup M] [Module k M] (Z B : Submodule k M) : Type :=
  Z ⧸ B.comap Z.subtype

variable (S T : ∀ q, Submodule k (Chain k X q))

/-- The chains in `T` whose boundary lies in `S`. -/
def cyclesMod (q : ℕ) : Submodule k (Chain k X q) :=
  T q ⊓ (S (q - 1)).comap (bdryFrom k X q)

/-- The sums of a chain in `S` and the boundary of a chain in `T`. -/
def boundariesMod (q : ℕ) : Submodule k (Chain k X q) :=
  S q ⊔ (T (q + 1)).map (bdry k X q)

/-- The homology of `T / S` in degree `q`: cycles modulo boundaries. -/
abbrev HomologyMod (q : ℕ) : Type :=
  SubQuot (cyclesMod S T q) (boundariesMod S T q)

variable {S T}

/-- The class of a relative cycle. -/
def HomologyMod.mk {q : ℕ} : cyclesMod S T q →ₗ[k] HomologyMod S T q := Submodule.mkQ _

theorem HomologyMod.mk_surjective {q : ℕ} :
    Function.Surjective (HomologyMod.mk (S := S) (T := T) (q := q)) := Submodule.mkQ_surjective _

theorem HomologyMod.mk_eq_zero {q : ℕ} {z : cyclesMod S T q} :
    HomologyMod.mk z = 0 ↔ (z : Chain k X q) ∈ boundariesMod S T q := by
  simp [HomologyMod.mk]

theorem mem_cyclesMod_zero {z : Chain k X 0} : z ∈ cyclesMod S T 0 ↔ z ∈ T 0 := by
  simp [cyclesMod, bdryFrom]

theorem mem_cyclesMod_succ {q : ℕ} {z : Chain k X (q + 1)} :
    z ∈ cyclesMod S T (q + 1) ↔ z ∈ T (q + 1) ∧ bdry k X q z ∈ S q := Iff.rfl

theorem mem_boundariesMod {q : ℕ} {z : Chain k X q} :
    z ∈ boundariesMod S T q ↔ ∃ s ∈ S q, ∃ w ∈ T (q + 1), s + bdry k X q w = z := by
  simp [boundariesMod, Submodule.mem_sup]

variable {Y : Type} [TopologicalSpace Y] {S' T' : ∀ q, Submodule k (Chain k Y q)}

/-- The map in homology given by a linear map of chains, possibly of nonzero degree, which
respects cycles and boundaries. -/
def HomologyMod.map {n q : ℕ} (φ : Chain k X n →ₗ[k] Chain k Y q)
    (hc : ∀ z ∈ cyclesMod S T n, φ z ∈ cyclesMod S' T' q)
    (hb : ∀ z ∈ boundariesMod S T n, φ z ∈ boundariesMod S' T' q) :
    HomologyMod S T n →ₗ[k] HomologyMod S' T' q :=
  Submodule.mapQ _ _ (φ.restrict hc) fun z hz ↦ hb z.1 hz

@[simp] theorem HomologyMod.map_mk {n q : ℕ} (φ : Chain k X n →ₗ[k] Chain k Y q)
    (hc : ∀ z ∈ cyclesMod S T n, φ z ∈ cyclesMod S' T' q)
    (hb : ∀ z ∈ boundariesMod S T n, φ z ∈ boundariesMod S' T' q) (z : cyclesMod S T n) :
    HomologyMod.map φ hc hb (HomologyMod.mk z) = HomologyMod.mk ⟨φ z.1, hc _ z.2⟩ := rfl

end HomologyMod

/-! ### Chains and continuous maps -/

section Push

variable {Y : Type} [TopologicalSpace Y]

variable (k) in
/-- The map of chains given by a continuous map. -/
def push (f : C(X, Y)) (q : ℕ) : Chain k X q →ₗ[k] Chain k Y q :=
  Finsupp.lmapDomain k k fun σ : C(TopSimplex q, X) ↦ f.comp σ

@[simp] theorem push_single (f : C(X, Y)) {q : ℕ} (σ : C(TopSimplex q, X)) (a : k) :
    push k f q (Finsupp.single σ a) = Finsupp.single (f.comp σ) a := by
  simp [push, Finsupp.mapDomain_single]

theorem bdry_push (f : C(X, Y)) (q : ℕ) (z : Chain k X (q + 1)) :
    bdry k Y q (push k f (q + 1) z) = push k f q (bdry k X q z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | single σ a =>
    simp only [push_single, bdry_single, map_sum, map_smul]
    rfl

theorem push_mem_chainsIn {f : C(X, Y)} {A : Set X} {A' : Set Y} (hA : Set.MapsTo f A A') {q : ℕ}
    {z : Chain k X q} (hz : z ∈ chainsIn k A q) : push k f q z ∈ chainsIn k A' q := by
  refine map_mem_of_chainsIn _ _ (fun σ hσ ↦ ?_) hz
  rw [push_single]
  exact single_mem_chainsIn (k := k) (σ := f.comp σ) (fun t ↦ hA (hσ t)) 1

theorem push_id (q : ℕ) (z : Chain k X q) : push k (ContinuousMap.id X) q z = z := by
  have : (fun σ : C(TopSimplex q, X) ↦ (ContinuousMap.id X).comp σ) = id := by
    funext σ; exact ContinuousMap.id_comp σ
  rw [push, Finsupp.lmapDomain_apply, this, Finsupp.mapDomain_id]

/-- The map in homology given by a continuous map which respects the graded subspaces. -/
def HomologyMod.push (f : C(X, Y)) {S T : ∀ q, Submodule k (Chain k X q)}
    {S' T' : ∀ q, Submodule k (Chain k Y q)}
    (hS : ∀ q, ∀ z ∈ S q, RecipLen.push k f q z ∈ S' q)
    (hT : ∀ q, ∀ z ∈ T q, RecipLen.push k f q z ∈ T' q) (q : ℕ) :
    HomologyMod S T q →ₗ[k] HomologyMod S' T' q :=
  HomologyMod.map (RecipLen.push k f q)
    (by
      intro z hz
      cases q with
      | zero => exact mem_cyclesMod_zero.2 (hT 0 z (mem_cyclesMod_zero.1 hz))
      | succ q =>
        refine mem_cyclesMod_succ.2 ⟨hT _ z hz.1, ?_⟩
        rw [bdry_push]
        exact hS q _ (mem_cyclesMod_succ.1 hz).2)
    (by
      intro z hz
      obtain ⟨s, hs, w, hw, rfl⟩ := mem_boundariesMod.1 hz
      exact mem_boundariesMod.2 ⟨_, hS q s hs, _, hT _ w hw, by rw [map_add, bdry_push]⟩)

end Push

/-! ### Chains of the simplicial set of a subset -/

section Realize

open scoped Simplicial

variable (k)

/-- The simplicial chain complex of the singular simplicial set of a subset. -/
abbrev setComplex (A : Set X) : ChainComplex (ModuleCat.{0} k) ℕ :=
  (TopCat.toSSet.obj (TopCat.of A)).chainComplex (ModuleCat.of k k)

/-- A simplex of the singular simplicial set of `A`, seen as a singular simplex of `X`. -/
def simplexOf (A : Set X) (q : ℕ) (x : (TopCat.toSSet.obj (TopCat.of A)) _⦋q⦌) :
    C(TopSimplex q, X) :=
  (ContinuousMap.mk (Subtype.val : A → X) continuous_subtype_val).comp
    (TopCat.toSSetObjEquiv (TopCat.of A) (op ⦋q⦌) x)

theorem simplexOf_injective (A : Set X) (q : ℕ) : Function.Injective (simplexOf A q) := by
  intro x y hxy
  apply (TopCat.toSSetObjEquiv (TopCat.of A) (op ⦋q⦌)).injective
  ext t
  exact congrArg (fun σ : C(TopSimplex q, X) ↦ σ t) hxy

theorem range_simplexOf (A : Set X) (q : ℕ) :
    Set.range (simplexOf A q) = {σ | ∀ t, σ t ∈ A} := by
  ext σ
  constructor
  · rintro ⟨x, rfl⟩ t
    exact (TopCat.toSSetObjEquiv (TopCat.of A) (op ⦋q⦌) x t).2
  · intro hσ
    refine ⟨(TopCat.toSSetObjEquiv (TopCat.of A) (op ⦋q⦌)).symm
      ⟨fun t ↦ ⟨σ t, hσ t⟩, by fun_prop⟩, ?_⟩
    ext t
    simp [simplexOf]

theorem simplexOf_δ (A : Set X) (q : ℕ) (x : (TopCat.toSSet.obj (TopCat.of A)) _⦋q + 1⦌)
    (i : Fin (q + 2)) :
    simplexOf A q ((TopCat.toSSet.obj (TopCat.of A)).δ i x) =
      (simplexOf A (q + 1) x).comp (simplexMap (Fin.succAbove i)) := rfl

/-- Coordinates of a simplicial chain. -/
def coords (A : Set X) (q : ℕ) :
    (setComplex k A).X q →ₗ[k] ((TopCat.toSSet.obj (TopCat.of A)) _⦋q⦌ →₀ k) :=
  (((TopCat.toSSet.obj (TopCat.of A)).isColimitChainComplexXCofan (ModuleCat.of k k) q).desc
    (Cofan.mk (ModuleCat.of k ((TopCat.toSSet.obj (TopCat.of A)) _⦋q⦌ →₀ k))
      fun x ↦ ModuleCat.ofHom (Finsupp.lsingle x))).hom

theorem coords_ι (A : Set X) (q : ℕ) (x : (TopCat.toSSet.obj (TopCat.of A)) _⦋q⦌) (a : k) :
    coords k A q (((TopCat.toSSet.obj (TopCat.of A)).ιChainComplex (R := ModuleCat.of k k) x).hom a)
      = Finsupp.single x a := by
  have := ((TopCat.toSSet.obj (TopCat.of A)).isColimitChainComplexXCofan
    (ModuleCat.of k k) q).fac (Cofan.mk (ModuleCat.of k ((TopCat.toSSet.obj (TopCat.of A)) _⦋q⦌ →₀ k))
      fun x ↦ ModuleCat.ofHom (Finsupp.lsingle x)) ⟨x⟩
  exact congrArg (fun f ↦ (ModuleCat.Hom.hom f) a) this

/-- The simplicial chain with given coordinates. -/
def ofCoords (A : Set X) (q : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of A)) _⦋q⦌ →₀ k) →ₗ[k] (setComplex k A).X q :=
  Finsupp.lsum k fun x ↦
    ((TopCat.toSSet.obj (TopCat.of A)).ιChainComplex (R := ModuleCat.of k k) x).hom

theorem ofCoords_single (A : Set X) (q : ℕ) (x : (TopCat.toSSet.obj (TopCat.of A)) _⦋q⦌) (a : k) :
    ofCoords k A q (Finsupp.single x a) =
      ((TopCat.toSSet.obj (TopCat.of A)).ιChainComplex (R := ModuleCat.of k k) x).hom a := by
  simp [ofCoords]

/-- Two linear maps out of simplicial chains agree if they agree on simplices. -/
theorem setComplex_ext {A : Set X} {q : ℕ} {V : Type} [AddCommGroup V] [Module k V]
    {f g : (setComplex k A).X q →ₗ[k] V}
    (h : ∀ x (a : k), f (((TopCat.toSSet.obj (TopCat.of A)).ιChainComplex
      (R := ModuleCat.of k k) x).hom a) = g (((TopCat.toSSet.obj (TopCat.of A)).ιChainComplex
      (R := ModuleCat.of k k) x).hom a)) : f = g := by
  have : ModuleCat.ofHom f = ModuleCat.ofHom g := by
    apply SSet.chainComplex_hom_ext
    intro x
    ext a
    exact h x _
  exact congrArg ModuleCat.Hom.hom this

theorem ofCoords_coords (A : Set X) (q : ℕ) (c : (setComplex k A).X q) :
    ofCoords k A q (coords k A q c) = c := by
  have : (ofCoords k A q).comp (coords k A q) = LinearMap.id :=
    setComplex_ext k fun x a ↦ by
      rw [LinearMap.comp_apply, coords_ι, ofCoords_single]; rfl
  exact LinearMap.congr_fun this c

theorem coords_ofCoords (A : Set X) (q : ℕ) (c : (TopCat.toSSet.obj (TopCat.of A)) _⦋q⦌ →₀ k) :
    coords k A q (ofCoords k A q c) = c := by
  have : (coords k A q).comp (ofCoords k A q) = LinearMap.id := by
    ext1 x
    ext1
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lsingle_apply, ofCoords_single, coords_ι]
    rfl
  exact LinearMap.congr_fun this c

/-- A simplicial chain of the singular simplicial set of `A`, seen as a singular chain of `X`. -/
def realize (A : Set X) (q : ℕ) : (setComplex k A).X q →ₗ[k] Chain k X q :=
  (Finsupp.lmapDomain k k (simplexOf A q)).comp (coords k A q)

theorem realize_ι (A : Set X) (q : ℕ) (x : (TopCat.toSSet.obj (TopCat.of A)) _⦋q⦌) (a : k) :
    realize k A q (((TopCat.toSSet.obj (TopCat.of A)).ιChainComplex (R := ModuleCat.of k k) x).hom a)
      = Finsupp.single (simplexOf A q x) a := by
  rw [realize, LinearMap.comp_apply, coords_ι]
  simp [Finsupp.mapDomain_single]

theorem realize_injective (A : Set X) (q : ℕ) : Function.Injective (realize k A q) :=
  (Finsupp.mapDomain_injective (simplexOf_injective A q)).comp
    (Function.LeftInverse.injective (ofCoords_coords k A q))

theorem realize_mem (A : Set X) (q : ℕ) (c : (setComplex k A).X q) :
    realize k A q c ∈ chainsIn k A q := by
  have : (realize k A q).range = chainsIn k A q := by
    rw [realize, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.2 (Function.RightInverse.surjective (coords_ofCoords k A q))),
      ← Submodule.map_top, ← Finsupp.supported_univ, Finsupp.lmapDomain_supported, chainsIn,
      Set.image_univ, range_simplexOf]
  exact this ▸ LinearMap.mem_range_self _ c

theorem exists_realize {A : Set X} {q : ℕ} {z : Chain k X q} (hz : z ∈ chainsIn k A q) :
    ∃ c, realize k A q c = z := by
  have : (realize k A q).range = chainsIn k A q := by
    rw [realize, LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.2 (Function.RightInverse.surjective (coords_ofCoords k A q))),
      ← Submodule.map_top, ← Finsupp.supported_univ, Finsupp.lmapDomain_supported, chainsIn,
      Set.image_univ, range_simplexOf]
  exact LinearMap.mem_range.1 (this ▸ hz)

/-- Realization commutes with the boundary. -/
theorem realize_d (A : Set X) (q : ℕ) (c : (setComplex k A).X (q + 1)) :
    realize k A q (((setComplex k A).d (q + 1) q).hom c) =
      bdry k X q (realize k A (q + 1) c) := by
  have : (realize k A q).comp ((setComplex k A).d (q + 1) q).hom =
      (bdry k X q).comp (realize k A (q + 1)) := by
    refine setComplex_ext k fun x a ↦ ?_
    have hd := congrArg (fun f ↦ (ModuleCat.Hom.hom f) a)
      ((TopCat.toSSet.obj (TopCat.of A)).ιChainComplex_d (R := ModuleCat.of k k) x)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, realize_ι, bdry_single]
    refine (congrArg (realize k A q) hd).trans ?_
    simp only [ModuleCat.hom_sum, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← simplexOf_δ, ← realize_ι]
    rcases Nat.even_or_odd (i : ℕ) with hi | hi <;> simp [hi.neg_one_pow]
  exact LinearMap.congr_fun this c

/-- Boundary of boundary is zero. -/
theorem bdry_bdry (q : ℕ) (z : Chain k X (q + 2)) : bdry k X q (bdry k X (q + 1) z) = 0 := by
  obtain ⟨c, rfl⟩ := exists_realize k (A := (Set.univ : Set X)) (z := z) (by simp)
  rw [← realize_d, ← realize_d]
  have := congrArg (fun f ↦ (ModuleCat.Hom.hom f) c)
    ((setComplex k (Set.univ : Set X)).d_comp_d (q + 2) (q + 1) q)
  exact (congrArg (realize k _ q) this).trans (map_zero _)

end Realize

/-! ### Comparison with the relative homology of simplicial sets -/

section Compare

open scoped Simplicial

variable (k)

/-- The explicit relative homology `H_q(B, A; k)`: chains in `B` with boundary in `A`, modulo
chains in `A` and boundaries of chains in `B`. -/
abbrev ExplicitRelHomology (A B : Set X) (q : ℕ) : Type :=
  HomologyMod (chainsIn k A) (chainsIn k B) q

variable {A B : Set X} (h : A ⊆ B) (q : ℕ)

/-- The relative simplicial chain complex of a pair of subsets. -/
abbrev relComplex : ChainComplex (ModuleCat.{0} k) ℕ :=
  (subsetPair h).chainComplex (ModuleCat.of k k)

/-- The projection from the chains of `B` to the chains of the pair. -/
def relProj : (setComplex k B).X q →ₗ[k] (relComplex k h).X q :=
  (((subsetPair h).chainComplexπ (ModuleCat.of k k)).f q).hom

theorem relProj_surjective : Function.Surjective (relProj k h q) :=
  (ModuleCat.epi_iff_surjective (((subsetPair h).chainComplexπ (ModuleCat.of k k)).f q)).1
    inferInstance

theorem relProj_d (c : (setComplex k B).X (q + 1)) :
    relProj k h q (((setComplex k B).d (q + 1) q).hom c) =
      ((relComplex k h).d (q + 1) q).hom (relProj k h (q + 1) c) :=
  (congrArg (fun f ↦ (ModuleCat.Hom.hom f) c)
    (((subsetPair h).chainComplexπ (ModuleCat.of k k)).comm (q + 1) q)).symm

/-- The inclusion of the chains of `A` in the chains of `B`. -/
def relIncl : (setComplex k A).X q →ₗ[k] (setComplex k B).X q :=
  ((SSet.chainComplexMap (subsetPair h).hom (ModuleCat.of k k)).f q).hom

theorem realize_relIncl (c : (setComplex k A).X q) :
    realize k B q (relIncl k h q c) = realize k A q c := by
  have : (realize k B q).comp (relIncl k h q) = realize k A q := by
    refine setComplex_ext k fun x a ↦ ?_
    have hd := congrArg (fun f ↦ (ModuleCat.Hom.hom f) a)
      (SSet.ι_chainComplexMap_f _ _ (subsetPair h).hom (ModuleCat.of k k) x)
    rw [LinearMap.comp_apply, realize_ι]
    refine (congrArg (realize k B q) hd).trans ?_
    exact realize_ι k B q _ a
  exact LinearMap.congr_fun this c

theorem relProj_eq_zero (c : (setComplex k B).X q) :
    relProj k h q c = 0 ↔ realize k B q c ∈ chainsIn k A q := by
  have hex := (ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk _ _ ((subsetPair h).chainComplex_condition_f (ModuleCat.of k k) q))
    ((subsetPair h).isColimitCokernelCoforkChainComplexX (ModuleCat.of k k) q))
  constructor
  · intro hc
    obtain ⟨a, ha⟩ := hex c hc
    have ha' : realize k B q c = realize k A q a :=
      (congrArg (realize k B q) (show c = relIncl k h q a from ha.symm)).trans
        (realize_relIncl k h q a)
    exact ha' ▸ realize_mem k A q a
  · intro hc
    obtain ⟨a, ha⟩ := exists_realize k hc
    rw [← realize_relIncl k h] at ha
    rw [← realize_injective k B q ha]
    exact congrArg (fun f ↦ (ModuleCat.Hom.hom f) a)
      ((subsetPair h).chainComplex_condition_f (ModuleCat.of k k) q)

/-- The simplicial chains of `B` which are relative cycles. -/
def preCycles : Submodule k ((setComplex k B).X q) :=
  (cyclesMod (chainsIn k A) (chainsIn k B) q).comap (realize k B q)

theorem mem_preCycles (c : (setComplex k B).X q) :
    c ∈ preCycles k (A := A) q ↔ ((relComplex k h).d q (q - 1)).hom (relProj k h q c) = 0 := by
  rw [preCycles, Submodule.mem_comap]
  cases q with
  | zero =>
    rw [mem_cyclesMod_zero, HomologicalComplex.shape _ _ _ (by simp)]
    exact ⟨fun _ ↦ rfl, fun _ ↦ realize_mem k B 0 c⟩
  | succ m =>
    rw [mem_cyclesMod_succ, ← realize_d, ← relProj_eq_zero k h, relProj_d]
    exact ⟨fun hc ↦ hc.2, fun hc ↦ ⟨realize_mem k B _ c, hc⟩⟩

/-- A relative cycle as a cycle of the simplicial chain complex of the pair. -/
def simplicialCycle : preCycles k (A := A) (B := B) q →ₗ[k] (relComplex k h).cycles q :=
  ((relComplex k h).liftCycles
    (ModuleCat.ofHom ((relProj k h q).comp (preCycles k (A := A) (B := B) q).subtype)) (q - 1)
    (by cases q <;> simp)
    (by ext c; exact (mem_preCycles k h q c.1).1 c.2)).hom

theorem iCycles_simplicialCycle (c : preCycles k (A := A) (B := B) q) :
    ((relComplex k h).iCycles q).hom (simplicialCycle k h q c) = relProj k h q c.1 :=
  congrArg (fun f ↦ (ModuleCat.Hom.hom f) c) ((relComplex k h).liftCycles_i
    (ModuleCat.ofHom ((relProj k h q).comp (preCycles k (A := A) (B := B) q).subtype)) (q - 1)
    (by cases q <;> simp) (by ext c; exact (mem_preCycles k h q c.1).1 c.2))

/-- The homology class of a relative cycle, in the homology of simplicial sets. -/
def simplicialClass : preCycles k (A := A) (B := B) q →ₗ[k] relHomology k h q :=
  ((relComplex k h).homologyπ q).hom.comp (simplicialCycle k h q)

/-- The homology class of a relative cycle, in the explicit relative homology. -/
def explicitClass : preCycles k (A := A) (B := B) q →ₗ[k] ExplicitRelHomology k A B q :=
  HomologyMod.mk.comp ((realize k B q).restrict fun _ hc ↦ hc)

theorem explicitClass_surjective :
    Function.Surjective (explicitClass k (A := A) (B := B) q) := by
  intro y
  obtain ⟨z, rfl⟩ := HomologyMod.mk_surjective y
  obtain ⟨c, hc⟩ := exists_realize k z.2.1
  exact ⟨⟨c, by rw [preCycles, Submodule.mem_comap, hc]; exact z.2⟩,
    congrArg HomologyMod.mk (Subtype.ext hc)⟩

theorem simplicialClass_surjective : Function.Surjective (simplicialClass k h q) := by
  intro y
  obtain ⟨w, rfl⟩ := (ModuleCat.epi_iff_surjective ((relComplex k h).homologyπ q)).1 inferInstance y
  obtain ⟨c, hc⟩ := relProj_surjective k h q (((relComplex k h).iCycles q).hom w)
  have hc' : c ∈ preCycles k (A := A) q := by
    rw [mem_preCycles k h, hc]
    exact congrArg (fun f ↦ (ModuleCat.Hom.hom f) w) ((relComplex k h).iCycles_d q (q - 1))
  let d : preCycles k (A := A) (B := B) q := ⟨c, hc'⟩
  refine ⟨d, congrArg ((relComplex k h).homologyπ q).hom ?_⟩
  apply (ModuleCat.mono_iff_injective ((relComplex k h).iCycles q)).1 inferInstance
  exact (iCycles_simplicialCycle k h q d).trans hc

theorem simplicialClass_eq_zero (c : preCycles k (A := A) (B := B) q) :
    simplicialClass k h q c = 0 ↔ explicitClass k q c = 0 := by
  have hex := (ShortComplex.moduleCat_exact_iff _).1 (ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk _ _ ((relComplex k h).toCycles_comp_homologyπ (q + 1) q))
    ((relComplex k h).homologyIsCokernel (q + 1) q (by simp)))
  have key : simplicialClass k h q c = 0 ↔
      ∃ y, ((relComplex k h).d (q + 1) q).hom y = relProj k h q c.1 := by
    have hi := (ModuleCat.mono_iff_injective ((relComplex k h).iCycles q)).1 inferInstance
    have hl := iCycles_simplicialCycle k h q c
    have ht : ∀ y, ((relComplex k h).iCycles q).hom (((relComplex k h).toCycles (q + 1) q).hom y) =
        ((relComplex k h).d (q + 1) q).hom y := fun y ↦
      congrArg (fun f ↦ (ModuleCat.Hom.hom f) y) ((relComplex k h).toCycles_i (q + 1) q)
    constructor
    · intro hc
      obtain ⟨y, hy⟩ := hex _ hc
      exact ⟨y, (ht y).symm.trans ((congrArg ((relComplex k h).iCycles q).hom hy).trans hl)⟩
    · rintro ⟨y, hy⟩
      have : ((relComplex k h).toCycles (q + 1) q).hom y = _ :=
        hi ((ht y).trans (hy.trans hl.symm))
      refine (congrArg ((relComplex k h).homologyπ q).hom this).symm.trans ?_
      exact congrArg (fun f ↦ (ModuleCat.Hom.hom f) y)
        ((relComplex k h).toCycles_comp_homologyπ (q + 1) q)
  rw [key, explicitClass, LinearMap.comp_apply, HomologyMod.mk_eq_zero, mem_boundariesMod]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨b, rfl⟩ := relProj_surjective k h (q + 1) y
    refine ⟨realize k B q (c.1 - ((setComplex k B).d (q + 1) q).hom b), ?_,
      realize k B (q + 1) b, realize_mem k B _ b, ?_⟩
    · rw [← relProj_eq_zero k h, map_sub, relProj_d, hy, sub_self]
    · rw [map_sub, realize_d]; exact sub_add_cancel _ _
  · rintro ⟨s, hs, w, hw, hz⟩
    obtain ⟨b, rfl⟩ := exists_realize k hw
    refine ⟨relProj k h (q + 1) b, ?_⟩
    rw [← relProj_d, ← sub_eq_zero, ← map_sub, relProj_eq_zero, map_sub, realize_d]
    have : realize k B q c.1 = s + bdry k X q (realize k B (q + 1) b) := hz.symm
    rw [this]
    simpa using hs

/-- **Comparison theorem.** The relative singular homology `H_q(B, A; k)` of simplicial sets is the
explicit relative homology: cycles modulo boundaries. -/
def relHomologyEquiv : relHomology k h q ≃ₗ[k] ExplicitRelHomology k A B q :=
  ((simplicialClass k h q).quotKerEquivOfSurjective (simplicialClass_surjective k h q)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (by
      ext c
      exact simplicialClass_eq_zero k h q c)).trans
    ((explicitClass k q).quotKerEquivOfSurjective (explicitClass_surjective k q)))

theorem relHomologyEquiv_class (c : preCycles k (A := A) (B := B) q) :
    relHomologyEquiv k h q (simplicialClass k h q c) = explicitClass k q c := by
  have : ((simplicialClass k h q).quotKerEquivOfSurjective
      (simplicialClass_surjective k h q)).symm (simplicialClass k h q c) =
      Submodule.Quotient.mk c := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  rw [relHomologyEquiv, LinearEquiv.trans_apply, this]
  rfl

/-- The map in explicit relative homology given by a continuous map of pairs. -/
def ExplicitRelHomology.push {Y : Type} [TopologicalSpace Y] (f : C(X, Y)) {A B : Set X}
    {A' B' : Set Y} (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') (q : ℕ) :
    ExplicitRelHomology k A B q →ₗ[k] ExplicitRelHomology k A' B' q :=
  HomologyMod.push f (fun _ _ hz ↦ push_mem_chainsIn hA hz) (fun _ _ hz ↦ push_mem_chainsIn hB hz) q

/-- Naturality of the comparison for a map of simplicial pairs which is given on simplices by
composition with a continuous map `f`. -/
theorem relHomologyEquiv_naturality {Y : Type} [TopologicalSpace Y] (f : C(X, Y)) {A B : Set X}
    {A' B' : Set Y} (h : A ⊆ B) (h' : A' ⊆ B') (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B')
    (F : subsetPair h ⟶ subsetPair h') (q : ℕ)
    (hF : ∀ x, simplexOf B' q (F.right.app (op ⦋q⦌) x) = f.comp (simplexOf B q x))
    (y : relHomology k h q) :
    relHomologyEquiv k h' q ((SSetPair.homologyMap F (ModuleCat.of k k) q).hom y) =
      ExplicitRelHomology.push k f hA hB q (relHomologyEquiv k h q y) := by
  obtain ⟨c, rfl⟩ := simplicialClass_surjective k h q y
  let g : (setComplex k B).X q →ₗ[k] (setComplex k B').X q :=
    ((SSet.chainComplexMap F.right (ModuleCat.of k k)).f q).hom
  have hg : ∀ c, realize k B' q (g c) = push k f q (realize k B q c) := by
    intro c
    have : (realize k B' q).comp g = (push k f q).comp (realize k B q) := by
      refine setComplex_ext k fun x a ↦ ?_
      have hd := congrArg (fun f ↦ (ModuleCat.Hom.hom f) a)
        (SSet.ι_chainComplexMap_f _ _ F.right (ModuleCat.of k k) x)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, realize_ι, push_single]
      refine (congrArg (realize k B' q) hd).trans ?_
      exact (realize_ι k B' q _ a).trans (congrArg (Finsupp.single · a) (hF x))
    exact LinearMap.congr_fun this c
  have hc' : g c.1 ∈ preCycles k (A := A') (B := B') q := by
    rw [preCycles, Submodule.mem_comap, hg]
    have hc : realize k B q c.1 ∈ cyclesMod (chainsIn k A) (chainsIn k B) q := c.2
    revert hc
    generalize realize k B q c.1 = z
    intro hz
    cases q with
    | zero => exact mem_cyclesMod_zero.2 (push_mem_chainsIn hB hz.1)
    | succ q =>
      refine mem_cyclesMod_succ.2 ⟨push_mem_chainsIn hB hz.1, ?_⟩
      rw [bdry_push]
      exact push_mem_chainsIn hA (mem_cyclesMod_succ.1 hz).2
  let d : preCycles k (A := A') (B := B') q := ⟨g c.1, hc'⟩
  have key : (SSetPair.homologyMap F (ModuleCat.of k k) q).hom (simplicialClass k h q c) =
      simplicialClass k h' q d := by
    refine (congrArg (fun f ↦ (ModuleCat.Hom.hom f) (simplicialCycle k h q c))
      (HomologicalComplex.homologyπ_naturality
        (SSetPair.chainComplexMap F (ModuleCat.of k k)) q)).trans ?_
    refine congrArg ((relComplex k h').homologyπ q).hom ?_
    apply (ModuleCat.mono_iff_injective ((relComplex k h').iCycles q)).1 inferInstance
    refine (congrArg (fun f ↦ (ModuleCat.Hom.hom f) (simplicialCycle k h q c))
      (HomologicalComplex.cyclesMap_i
        (SSetPair.chainComplexMap F (ModuleCat.of k k)) q)).trans ?_
    refine Eq.trans ?_ (iCycles_simplicialCycle k h' q d).symm
    refine (congrArg ((SSetPair.chainComplexMap F (ModuleCat.of k k)).f q).hom
      (iCycles_simplicialCycle k h q c)).trans ?_
    exact (congrArg (fun f ↦ (ModuleCat.Hom.hom f) c.1) (HomologicalComplex.congr_hom
      (((SSetPair.chainComplexFunctorπ (ModuleCat.{0} k)).app (ModuleCat.of k k)).naturality F)
        q)).symm
  rw [key, relHomologyEquiv_class, relHomologyEquiv_class]
  exact congrArg HomologyMod.mk (Subtype.ext (hg c.1))

/-- **Naturality of the comparison** for inclusions of pairs. -/
theorem relHomologyEquiv_relHomologyMap {A B A' B' : Set X} (h : A ⊆ B) (h' : A' ⊆ B')
    (hA : A ⊆ A') (hB : B ⊆ B') (q : ℕ) (y : relHomology k h q) :
    relHomologyEquiv k h' q (relHomologyMap k h h' hA hB q y) =
      ExplicitRelHomology.push k (ContinuousMap.id X) hA hB q (relHomologyEquiv k h q y) :=
  relHomologyEquiv_naturality k (ContinuousMap.id X) h h' hA hB (subsetPairMap h h' hA hB) q
    (fun _ ↦ rfl) y

/-- **Naturality of the comparison** for a continuous self-map which respects both subsets. -/
theorem relHomologyEquiv_relHomologySelfMap (f : C(X, X)) {A B : Set X} (h : A ⊆ B)
    (hA : Set.MapsTo f A A) (hB : Set.MapsTo f B B) (q : ℕ) (y : relHomology k h q) :
    relHomologyEquiv k h q (relHomologySelfMap k f h hA hB q y) =
      ExplicitRelHomology.push k f hA hB q (relHomologyEquiv k h q y) :=
  relHomologyEquiv_naturality k f h h hA hB _ q (fun _ ↦ rfl) y

/-- The map in relative singular homology given by a continuous map of pairs. -/
def relHomologyPush {Y : Type} [TopologicalSpace Y] (f : C(X, Y)) {A B : Set X} {A' B' : Set Y}
    (h : A ⊆ B) (h' : A' ⊆ B') (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') (q : ℕ) :
    relHomology k h q →ₗ[k] relHomology k h' q :=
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
        rfl)) (ModuleCat.of k k) q).hom

/-- **Naturality of the comparison** for a continuous map of pairs. -/
theorem relHomologyEquiv_relHomologyPush {Y : Type} [TopologicalSpace Y] (f : C(X, Y))
    {A B : Set X} {A' B' : Set Y} (h : A ⊆ B) (h' : A' ⊆ B') (hA : Set.MapsTo f A A')
    (hB : Set.MapsTo f B B') (q : ℕ) (y : relHomology k h q) :
    relHomologyEquiv k h' q (relHomologyPush k f h h' hA hB q y) =
      ExplicitRelHomology.push k f hA hB q (relHomologyEquiv k h q y) :=
  relHomologyEquiv_naturality k f h h' hA hB _ q (fun _ ↦ rfl) y

end Compare

end RecipLen
