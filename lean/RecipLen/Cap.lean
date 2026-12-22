-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Chains

/-!
The cap product of singular cochains and chains, its boundary formula, the relative cap product
`H^m(X, B) × H_n(X; A + B) → H_{n-m}(X, A)`, its naturality, and evaluation in degree zero.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace RecipLen

variable {k : Type} [Field k] {X : Type} [TopologicalSpace X]

/-! ### Front and back faces -/

theorem comp_simplexMap_comp {i j l : ℕ} (σ : C(TopSimplex l, X)) (f : Fin (j + 1) → Fin (l + 1))
    (g : Fin (i + 1) → Fin (j + 1)) :
    (σ.comp (simplexMap f)).comp (simplexMap g) = σ.comp (simplexMap (f ∘ g)) := by
  ext t
  exact congrArg σ (Convexity.StdSimplex.map_comp t g f).symm

theorem comp_simplexMap_id {j : ℕ} (σ : C(TopSimplex j, X)) (f : Fin (j + 1) → Fin (j + 1))
    (hf : ∀ i, f i = i) : σ.comp (simplexMap f) = σ := by
  obtain rfl : f = id := funext hf
  ext t
  exact congrArg σ (Convexity.StdSimplex.map_id t)

/-- The vertices `0, …, m` of the front `m`-face of an `n`-simplex, for `m + q = n`. -/
def frontMap {m q n : ℕ} (h : m + q = n) (i : Fin (m + 1)) : Fin (n + 1) := ⟨i.1, by omega⟩

/-- The vertices `m, …, m + q` of the back `q`-face of an `n`-simplex, for `m + q = n`. -/
def backMap {m q n : ℕ} (h : m + q = n) (i : Fin (q + 1)) : Fin (n + 1) := ⟨m + i.1, by omega⟩

/-! ### The cap product of cochains and chains -/

/-- The cap product `c ⌢ σ = c(front m-face of σ) • (back q-face of σ)`, for `m + q = n`. -/
def cap {m q n : ℕ} (h : m + q = n) : Cochain k X m →ₗ[k] Chain k X n →ₗ[k] Chain k X q where
  toFun c := Finsupp.lsum k fun σ : C(TopSimplex n, X) ↦
    c (σ.comp (simplexMap (frontMap h))) • Finsupp.lsingle (σ.comp (simplexMap (backMap h)))
  map_add' c c' := by
    refine Finsupp.lhom_ext fun σ a ↦ ?_
    simp [add_smul]
  map_smul' r c := by
    refine Finsupp.lhom_ext fun σ a ↦ ?_
    simp [mul_assoc]

theorem cap_single {m q n : ℕ} (h : m + q = n) (c : Cochain k X m) (σ : C(TopSimplex n, X))
    (a : k) : cap h c (Finsupp.single σ a) =
      c (σ.comp (simplexMap (frontMap h))) •
        Finsupp.single (σ.comp (simplexMap (backMap h))) a := by
  simp [cap]

/-- The coboundary as a linear map. -/
def coboundaryHom (m : ℕ) : Cochain k X m →ₗ[k] Cochain k X (m + 1) where
  toFun := coboundary
  map_add' c c' := by
    funext σ
    simp [coboundary, mul_add, Finset.sum_add_distrib]
  map_smul' r c := by
    funext σ
    simp [coboundary, Finset.mul_sum, mul_left_comm]

theorem sum_fin_split {V : Type} [AddCommMonoid V] {a b N : ℕ} (h : a + b = N) (f : Fin N → V) :
    ∑ i, f i = ∑ i : Fin a, f ⟨i.1, by omega⟩ + ∑ j : Fin b, f ⟨a + j.1, by omega⟩ := by
  subst h
  exact Fin.sum_univ_add f

/-- **The boundary formula** for the cap product:
`∂(c ⌢ z) = (-1)^m (c ⌢ ∂z - δc ⌢ z)` for a cochain `c` of degree `m`. -/
theorem bdry_cap {m q n : ℕ} (h : m + q = n) (c : Cochain k X m) (z : Chain k X (n + 1)) :
    bdry k X q (cap (show m + (q + 1) = n + 1 by omega) c z) =
      (-1 : k) ^ m • (cap h c (bdry k X n z) -
        cap (show (m + 1) + q = n + 1 by omega) (coboundary c) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]; module
  | single σ a =>
    have h1 : m + (q + 1) = n + 1 := by omega
    have h2 : (m + 1) + q = n + 1 := by omega
    -- the combinatorial identities between face maps
    have e1 : ∀ i : Fin (m + 1), Fin.succAbove (⟨i.1, by omega⟩ : Fin (n + 2)) ∘ frontMap h =
        frontMap h2 ∘ Fin.succAbove i.castSucc := by
      intro i; funext x; ext
      simp only [Function.comp, frontMap, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      split_ifs <;> simp
    have e2 : ∀ i : Fin (m + 1), Fin.succAbove (⟨i.1, by omega⟩ : Fin (n + 2)) ∘ backMap h =
        backMap h2 := by
      intro i; funext x; ext
      simp only [Function.comp, backMap, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      split_ifs <;> simp <;> omega
    have e3 : ∀ j : Fin (q + 1), Fin.succAbove (⟨m + 1 + j.1, by omega⟩ : Fin (n + 2)) ∘
        frontMap h = frontMap h1 := by
      intro j; funext x; ext
      simp only [Function.comp, frontMap, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      split_ifs <;> simp <;> omega
    have e4 : ∀ j : Fin (q + 1), Fin.succAbove (⟨m + 1 + j.1, by omega⟩ : Fin (n + 2)) ∘
        backMap h = backMap h1 ∘ Fin.succAbove j.succ := by
      intro j; funext x; ext
      simp only [Function.comp, backMap, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> simp <;> omega
    have e5 : backMap h1 ∘ Fin.succAbove 0 = backMap h2 := by
      funext x; ext
      simp [Function.comp, backMap]; omega
    have e6 : frontMap h2 ∘ Fin.succAbove (Fin.last (m + 1)) = frontMap h1 := by
      funext x; ext
      simp [Function.comp, frontMap]
    have hco : coboundary c (σ.comp (simplexMap (frontMap h2))) =
        ∑ i : Fin (m + 1), (-1 : k) ^ (i : ℕ) *
          c (σ.comp (simplexMap (frontMap h2 ∘ Fin.succAbove i.castSucc))) +
        (-1 : k) ^ (m + 1) * c (σ.comp (simplexMap (frontMap h1))) := by
      rw [coboundary, Fin.sum_univ_castSucc]
      simp only [comp_simplexMap_comp, e6]
      rfl
    -- expand both sides
    rw [cap_single, cap_single, bdry_single, map_smul, bdry_single, map_sum,
      sum_fin_split (show (m + 1) + (q + 1) = n + 2 by omega), Fin.sum_univ_succ, hco]
    simp only [map_smul, cap_single, comp_simplexMap_comp, e1, e2, e3, e4, e5]
    generalize c (σ.comp (simplexMap (frontMap h1))) = F
    generalize Finsupp.single (σ.comp (simplexMap (backMap h2))) a = G
    have s1 : ∑ i : Fin (m + 1), (-1 : k) ^ (i : ℕ) •
          c (σ.comp (simplexMap (frontMap h2 ∘ Fin.succAbove i.castSucc))) • G =
        (∑ i : Fin (m + 1), (-1 : k) ^ (i : ℕ) *
          c (σ.comp (simplexMap (frontMap h2 ∘ Fin.succAbove i.castSucc)))) • G := by
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _
    have s2 : ∑ j : Fin (q + 1), (-1 : k) ^ (m + 1 + (j : ℕ)) • F •
          Finsupp.single (σ.comp (simplexMap (backMap h1 ∘ Fin.succAbove j.succ))) a =
        ((-1 : k) ^ (m + 1) * F) • ∑ j : Fin (q + 1), (-1 : k) ^ (j : ℕ) •
          Finsupp.single (σ.comp (simplexMap (backMap h1 ∘ Fin.succAbove j.succ))) a := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, smul_smul, pow_add]
      ring_nf
    have s3 : ∑ j : Fin (q + 1), (-1 : k) ^ ((j.succ : Fin (q + 2)) : ℕ) •
          Finsupp.single (σ.comp (simplexMap (backMap h1 ∘ Fin.succAbove j.succ))) a =
        -∑ j : Fin (q + 1), (-1 : k) ^ (j : ℕ) •
          Finsupp.single (σ.comp (simplexMap (backMap h1 ∘ Fin.succAbove j.succ))) a := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Fin.val_succ, pow_succ]
      module
    rw [s1, s2, s3]
    simp only [Fin.val_zero, pow_zero, one_smul]
    generalize ∑ j : Fin (q + 1), (-1 : k) ^ (j : ℕ) •
          Finsupp.single (σ.comp (simplexMap (backMap h1 ∘ Fin.succAbove j.succ))) a = P
    generalize ∑ i : Fin (m + 1), (-1 : k) ^ (i : ℕ) *
          c (σ.comp (simplexMap (frontMap h2 ∘ Fin.succAbove i.castSucc))) = D
    rcases neg_one_pow_eq_or k m with hm | hm <;> rw [pow_succ, hm] <;> module

/-- **The boundary formula for a cocycle**: `∂(c ⌢ z) = (-1)^m c ⌢ ∂z`. -/
theorem bdry_cap_of_cocycle {m q n : ℕ} (h : m + q = n) (c : Cochain k X m)
    (hc : coboundary c = 0) (z : Chain k X (n + 1)) :
    bdry k X q (cap (show m + (q + 1) = n + 1 by omega) c z) =
      (-1 : k) ^ m • cap h c (bdry k X n z) := by
  rw [bdry_cap h, hc, map_zero, LinearMap.zero_apply, sub_zero]

/-! ### Relative cohomology by cochains -/

variable (k) in
/-- The cochains which vanish on all simplices inside `B`. -/
def vanishingOn (B : Set X) (m : ℕ) : Submodule k (Cochain k X m) where
  carrier := {c | ∀ σ : C(TopSimplex m, X), (∀ t, σ t ∈ B) → c σ = 0}
  add_mem' hc hc' σ hσ := by simp [hc σ hσ, hc' σ hσ]
  zero_mem' _ _ := rfl
  smul_mem' r c hc σ hσ := by simp [hc σ hσ]

variable (k) in
/-- The cocycles which vanish on all simplices inside `B`. -/
def relCocycles (B : Set X) (m : ℕ) : Submodule k (Cochain k X m) :=
  vanishingOn k B m ⊓ (coboundaryHom m).ker

variable (k) in
/-- The coboundaries of cochains which vanish on all simplices inside `B`. -/
def relCoboundaries (B : Set X) : (m : ℕ) → Submodule k (Cochain k X m)
  | 0 => ⊥
  | m + 1 => (vanishingOn k B m).map (coboundaryHom m)

variable (k) in
/-- The relative singular cohomology `H^m(X, B; k)`, by cochains vanishing on `B`. -/
abbrev CochainCohomology (B : Set X) (m : ℕ) : Type :=
  SubQuot (relCocycles k B m) (relCoboundaries k B m)

variable (k) in
/-- The homology `H_n(X; A + B)` of the chains of `X` modulo sums of a chain in `A` and a chain
in `B`. -/
abbrev SumRelHomology (A B : Set X) (n : ℕ) : Type :=
  HomologyMod (fun q ↦ chainsIn k A q ⊔ chainsIn k B q) (chainsIn k Set.univ) n

/-! ### The relative cap product -/

section RelCap

variable {A B : Set X} {m q n : ℕ} (h : m + q = n)

theorem cap_mem_chainsIn (c : Cochain k X m) {z : Chain k X n} (hz : z ∈ chainsIn k A n) :
    cap h c z ∈ chainsIn k A q := by
  refine map_mem_of_chainsIn _ _ (fun σ hσ ↦ ?_) hz
  rw [cap_single]
  exact Submodule.smul_mem _ _
    (single_mem_chainsIn (k := k) (σ := σ.comp (simplexMap (backMap h))) (fun t ↦ hσ _) 1)

theorem cap_eq_zero {c : Cochain k X m} (hc : c ∈ vanishingOn k B m) {z : Chain k X n}
    (hz : z ∈ chainsIn k B n) : cap h c z = 0 := by
  refine (Submodule.mem_bot k).1 (map_mem_of_chainsIn _ _ (fun σ hσ ↦ ?_) hz)
  rw [cap_single, hc (σ.comp (simplexMap (frontMap h))) (fun t ↦ hσ _), zero_smul]
  exact zero_mem _

theorem cap_mem_of_mem_sup {c : Cochain k X m} (hc : c ∈ vanishingOn k B m) {z : Chain k X n}
    (hz : z ∈ chainsIn k A n ⊔ chainsIn k B n) : cap h c z ∈ chainsIn k A q := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
  rw [map_add, cap_eq_zero h hc hb, add_zero]
  exact cap_mem_chainsIn h c ha

theorem cap_mem_cyclesMod {c : Cochain k X m} (hc : c ∈ relCocycles k B m) {z : Chain k X n}
    (hz : z ∈ cyclesMod (fun q ↦ chainsIn k A q ⊔ chainsIn k B q) (chainsIn k Set.univ) n) :
    cap h c z ∈ cyclesMod (chainsIn k A) (chainsIn k Set.univ) q := by
  cases q with
  | zero => exact mem_cyclesMod_zero.2 (by simp)
  | succ q =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨m + q, by omega⟩
    refine mem_cyclesMod_succ.2 ⟨by simp, ?_⟩
    rw [bdry_cap_of_cocycle (by omega) c hc.2]
    exact Submodule.smul_mem _ _ (cap_mem_of_mem_sup _ hc.1 (mem_cyclesMod_succ.1 hz).2)

theorem cap_mem_boundariesMod {c : Cochain k X m} (hc : c ∈ relCocycles k B m) {z : Chain k X n}
    (hz : z ∈ boundariesMod (fun q ↦ chainsIn k A q ⊔ chainsIn k B q) (chainsIn k Set.univ) n) :
    cap h c z ∈ boundariesMod (chainsIn k A) (chainsIn k Set.univ) q := by
  obtain ⟨s, hs, w, -, rfl⟩ := mem_boundariesMod.1 hz
  refine mem_boundariesMod.2 ⟨_, cap_mem_of_mem_sup h hc.1 hs,
    (-1 : k) ^ m • cap (show m + (q + 1) = n + 1 by omega) c w, by simp, ?_⟩
  rw [map_smul, bdry_cap_of_cocycle h c hc.2, smul_smul, ← mul_pow, map_add]
  simp

/-- The cap product with the coboundary of a cochain vanishing on `B` is a boundary. -/
theorem cap_coboundary_mem {c : Cochain k X m} (hc : c ∈ relCoboundaries k B m) {z : Chain k X n}
    (hz : z ∈ cyclesMod (fun q ↦ chainsIn k A q ⊔ chainsIn k B q) (chainsIn k Set.univ) n) :
    cap h c z ∈ boundariesMod (chainsIn k A) (chainsIn k Set.univ) q := by
  cases m with
  | zero =>
    obtain rfl : c = 0 := hc
    simp
  | succ p =>
    obtain ⟨b, hb, rfl⟩ := hc
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨p + q, by omega⟩
    have h' : p + q = n := by omega
    refine mem_boundariesMod.2 ⟨_, cap_mem_of_mem_sup h' hb (mem_cyclesMod_succ.1 hz).2,
      -((-1 : k) ^ p • cap (show p + (q + 1) = n + 1 by omega) b z), by simp, ?_⟩
    rw [map_neg, map_smul, bdry_cap h', smul_smul, ← mul_pow]
    simp [coboundaryHom]

/-- The relative cap product with a fixed relative cocycle. -/
def relCapCocycle (c : relCocycles k B m) :
    SumRelHomology k A B n →ₗ[k] ExplicitRelHomology k A Set.univ q :=
  HomologyMod.map (cap h c.1) (fun _ hz ↦ cap_mem_cyclesMod h c.2 hz)
    (fun _ hz ↦ cap_mem_boundariesMod h c.2 hz)

/-- **The relative cap product** `H^m(X, B) × H_n(X; A + B) → H_q(X, A)` for `m + q = n`. -/
def relCap : CochainCohomology k B m →ₗ[k]
    SumRelHomology k A B n →ₗ[k] ExplicitRelHomology k A Set.univ q :=
  Submodule.liftQ _
    { toFun := relCapCocycle h
      map_add' := fun c c' ↦ by
        refine LinearMap.ext fun y ↦ ?_
        obtain ⟨z, rfl⟩ := HomologyMod.mk_surjective y
        rw [LinearMap.add_apply]
        simp only [relCapCocycle, HomologyMod.map_mk]
        rw [← map_add]
        exact congrArg HomologyMod.mk (Subtype.ext (by simp))
      map_smul' := fun r c ↦ by
        refine LinearMap.ext fun y ↦ ?_
        obtain ⟨z, rfl⟩ := HomologyMod.mk_surjective y
        rw [LinearMap.smul_apply]
        simp only [relCapCocycle, HomologyMod.map_mk, RingHom.id_apply]
        rw [← map_smul]
        exact congrArg HomologyMod.mk (Subtype.ext (by simp)) }
    (by
      intro c hc
      rw [LinearMap.mem_ker]
      refine LinearMap.ext fun y ↦ ?_
      obtain ⟨z, rfl⟩ := HomologyMod.mk_surjective y
      exact HomologyMod.mk_eq_zero.2 (cap_coboundary_mem h hc z.2))

/-- The class of a relative cocycle. -/
def CochainCohomology.mk : relCocycles k B m →ₗ[k] CochainCohomology k B m := Submodule.mkQ _

theorem CochainCohomology.mk_surjective :
    Function.Surjective (CochainCohomology.mk (k := k) (B := B) (m := m)) :=
  Submodule.mkQ_surjective _

/-- The relative cap product on representatives. -/
theorem relCap_mk (c : relCocycles k B m)
    (z : cyclesMod (fun q ↦ chainsIn k A q ⊔ chainsIn k B q) (chainsIn k Set.univ) n) :
    relCap h (CochainCohomology.mk c) (HomologyMod.mk z) =
      HomologyMod.mk ⟨cap h c.1 z.1, cap_mem_cyclesMod h c.2 z.2⟩ := rfl

/-- The relative cap product with a cocycle depends only on its class modulo coboundaries of
cochains vanishing on simplices inside `B`. -/
theorem relCapCocycle_eq_of_sub_mem {c c' : relCocycles k B m}
    (hcc : c.1 - c'.1 ∈ relCoboundaries k B m) :
    relCapCocycle (A := A) h c = relCapCocycle h c' := by
  have : CochainCohomology.mk c = CochainCohomology.mk c' :=
    (Submodule.Quotient.eq _).2 hcc
  exact congrArg (relCap (A := A) h) this

/-- The relative cap product with values in the relative singular homology of simplicial sets. -/
def relCapSingular : CochainCohomology k B m →ₗ[k]
    SumRelHomology k A B n →ₗ[k] relHomology k (Set.subset_univ A) q :=
  (relCap h).compr₂ (relHomologyEquiv k (Set.subset_univ A) q).symm.toLinearMap

end RelCap

/-! ### Naturality -/

section Natural

variable {Y : Type} [TopologicalSpace Y] (f : C(X, Y)) {A B : Set X} {A' B' : Set Y}

variable (k) in
/-- The pullback of cochains along a continuous map. -/
def pullCochain (m : ℕ) : Cochain k Y m →ₗ[k] Cochain k X m where
  toFun c σ := c (f.comp σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pullCochain_coboundary {m : ℕ} (c : Cochain k Y m) :
    pullCochain k f (m + 1) (coboundary c) = coboundary (pullCochain k f m c) := rfl

/-- `f_*(f^*c ⌢ z) = c ⌢ f_* z` for chains. -/
theorem push_cap {m q n : ℕ} (h : m + q = n) (c : Cochain k Y m) (z : Chain k X n) :
    push k f q (cap h (pullCochain k f m c) z) = cap h c (push k f n z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | single σ a =>
    rw [cap_single, map_smul, push_single, push_single, cap_single]
    rfl

theorem pullCochain_mem_vanishingOn {f : C(X, Y)} (hB : Set.MapsTo f B B') {m : ℕ}
    {c : Cochain k Y m} (hc : c ∈ vanishingOn k B' m) :
    pullCochain k f m c ∈ vanishingOn k B m :=
  fun σ hσ ↦ hc (f.comp σ) fun t ↦ hB (hσ t)

theorem pullCochain_mem_relCocycles {f : C(X, Y)} (hB : Set.MapsTo f B B') {m : ℕ}
    {c : Cochain k Y m} (hc : c ∈ relCocycles k B' m) :
    pullCochain k f m c ∈ relCocycles k B m := by
  refine ⟨pullCochain_mem_vanishingOn hB hc.1, ?_⟩
  have hc2 : coboundary c = 0 := hc.2
  change coboundary (pullCochain k f m c) = 0
  rw [← pullCochain_coboundary, hc2, map_zero]

variable {f}

variable (k) in
/-- The pullback `H^m(Y, B') → H^m(X, B)` in relative cohomology. -/
def CochainCohomology.pull (hB : Set.MapsTo f B B') (m : ℕ) :
    CochainCohomology k B' m →ₗ[k] CochainCohomology k B m :=
  Submodule.mapQ _ _ ((pullCochain k f m).restrict fun _ hc ↦ pullCochain_mem_relCocycles hB hc)
    (by
      intro c hc
      have hc' : c.1 ∈ relCoboundaries k B' m := hc
      change pullCochain k f m c.1 ∈ relCoboundaries k B m
      cases m with
      | zero =>
        have : c.1 = 0 := hc'
        rw [this, map_zero]
        exact zero_mem _
      | succ p =>
        obtain ⟨b, hb, hbc⟩ := hc'
        rw [← hbc]
        exact ⟨_, pullCochain_mem_vanishingOn hB hb, rfl⟩)

variable (k) in
/-- The map `H_n(X; A + B) → H_n(Y; A' + B')`. -/
def SumRelHomology.push (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') (n : ℕ) :
    SumRelHomology k A B n →ₗ[k] SumRelHomology k A' B' n :=
  HomologyMod.push f
    (fun q z hz ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
      rw [map_add]
      exact Submodule.add_mem_sup (push_mem_chainsIn hA ha) (push_mem_chainsIn hB hb))
    (fun q z _ ↦ by simp) n

/-- **Naturality of the relative cap product**: `f_*(f^*x ⌢ y) = x ⌢ f_* y`. -/
theorem relCap_natural (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') {m q n : ℕ}
    (h : m + q = n) (x : CochainCohomology k B' m) (y : SumRelHomology k A B n) :
    ExplicitRelHomology.push k f hA (Set.mapsTo_univ f Set.univ) q
        (relCap h (CochainCohomology.pull k hB m x) y) =
      relCap h x (SumRelHomology.push k hA hB n y) := by
  obtain ⟨c, rfl⟩ := CochainCohomology.mk_surjective x
  obtain ⟨z, rfl⟩ := HomologyMod.mk_surjective y
  exact congrArg HomologyMod.mk (Subtype.ext (push_cap f h c.1 z.1))

/-- **Naturality of the relative cap product**, for the relative singular homology of simplicial
sets. -/
theorem relCapSingular_natural (hA : Set.MapsTo f A A') (hB : Set.MapsTo f B B') {m q n : ℕ}
    (h : m + q = n) (x : CochainCohomology k B' m) (y : SumRelHomology k A B n) :
    relHomologyPush k f (Set.subset_univ A) (Set.subset_univ A') hA (Set.mapsTo_univ f Set.univ) q
        (relCapSingular h (CochainCohomology.pull k hB m x) y) =
      relCapSingular h x (SumRelHomology.push k hA hB n y) := by
  apply (relHomologyEquiv k (Set.subset_univ A') q).injective
  rw [relHomologyEquiv_relHomologyPush]
  simp only [relCapSingular, LinearMap.compr₂_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  exact relCap_natural hA hB h x y

end Natural

/-! ### Chains modulo `A + B` and chains modulo a larger subset -/

section Union

variable {A B C : Set X}

variable (k) in
/-- The map `H_n(X; A + B) → H_n(X, C)` for `A ⊆ C` and `B ⊆ C`. For open `A`, `B` and
`C = A ∪ B` it is an isomorphism by subdivision, which is not proved here. -/
def SumRelHomology.toRel (hA : A ⊆ C) (hB : B ⊆ C) (n : ℕ) :
    SumRelHomology k A B n →ₗ[k] ExplicitRelHomology k C Set.univ n :=
  HomologyMod.push (ContinuousMap.id X)
    (fun q z hz ↦ by
      rw [push_id]
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
      exact add_mem (chainsIn_mono hA q ha) (chainsIn_mono hB q hb))
    (fun q z _ ↦ by simp) n

/-- For `B ⊆ A` the chains modulo `A + B` are the chains modulo `A`, so no subdivision is
needed. -/
theorem SumRelHomology.toRel_bijective (hB : B ⊆ A) (n : ℕ) :
    Function.Bijective (SumRelHomology.toRel k (subset_refl A) hB n) := by
  have hs : ∀ q, chainsIn k A q ⊔ chainsIn k B q = chainsIn k A q := fun q ↦
    sup_eq_left.2 (chainsIn_mono hB q)
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
    obtain ⟨z, rfl⟩ := HomologyMod.mk_surjective y
    have h1 : RecipLen.push k (ContinuousMap.id X) n z.1 ∈
        boundariesMod (chainsIn k A) (chainsIn k Set.univ) n := HomologyMod.mk_eq_zero.1 hy
    rw [push_id] at h1
    obtain ⟨s, hs', w, hw, hz⟩ := mem_boundariesMod.1 h1
    exact HomologyMod.mk_eq_zero.2 (mem_boundariesMod.2 ⟨s, by rw [hs]; exact hs', w, hw, hz⟩)
  · intro y
    obtain ⟨z, rfl⟩ := HomologyMod.mk_surjective y
    refine ⟨HomologyMod.mk ⟨z.1, z.2.1, ?_⟩, congrArg HomologyMod.mk (Subtype.ext (push_id n z.1))⟩
    exact Submodule.mem_sup_left z.2.2

end Union

/-! ### Evaluation in degree zero -/

section Augmentation

variable (k X) in
/-- The augmentation: the sum of the coefficients of a chain of degree `0`. -/
def aug : Chain k X 0 →ₗ[k] k := Finsupp.lsum k fun _ ↦ LinearMap.id

theorem aug_single (σ : C(TopSimplex 0, X)) (a : k) : aug k X (Finsupp.single σ a) = a := by
  simp [aug]

/-- The value of a cochain on a chain. -/
def evalCochain {m : ℕ} : Cochain k X m →ₗ[k] Chain k X m →ₗ[k] k where
  toFun c := Finsupp.lsum k fun σ : C(TopSimplex m, X) ↦ c σ • LinearMap.id
  map_add' c c' := by
    refine Finsupp.lhom_ext fun σ a ↦ ?_
    simp [add_mul]
  map_smul' r c := by
    refine Finsupp.lhom_ext fun σ a ↦ ?_
    simp [mul_assoc]

theorem evalCochain_single {m : ℕ} (c : Cochain k X m) (σ : C(TopSimplex m, X)) (a : k) :
    evalCochain c (Finsupp.single σ a) = c σ * a := by
  simp [evalCochain]

/-- `(δc)(z) = c(∂z)`. -/
theorem evalCochain_coboundary {m : ℕ} (c : Cochain k X m) (z : Chain k X (m + 1)) :
    evalCochain (coboundary c) z = evalCochain c (bdry k X m z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | single σ a =>
    rw [evalCochain_single, bdry_single, map_sum, coboundary, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, evalCochain_single, smul_eq_mul, mul_assoc]

/-- The augmentation vanishes on boundaries. -/
theorem aug_bdry (z : Chain k X 1) : aug k X (bdry k X 0 z) = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw, add_zero]
  | single σ a =>
    rw [bdry_single, Fin.sum_univ_two, map_add, map_smul, map_smul, aug_single, aug_single]
    simp

/-- **Cap product and evaluation**: `aug (c ⌢ z) = c(z)`. -/
theorem aug_cap {m : ℕ} (c : Cochain k X m) (z : Chain k X m) :
    aug k X (cap (Nat.add_zero m) c z) = evalCochain c z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | single σ a =>
    rw [cap_single, map_smul, evalCochain_single, aug_single,
      comp_simplexMap_id σ (frontMap (Nat.add_zero m)) fun i ↦ rfl, smul_eq_mul]

theorem chainsIn_empty (q : ℕ) : chainsIn k (∅ : Set X) q = ⊥ := by
  have : {σ : C(TopSimplex q, X) | ∀ t, σ t ∈ (∅ : Set X)} = ∅ := by
    ext σ
    simp
  rw [chainsIn, this, Finsupp.supported_empty]

variable (k X) in
/-- The augmentation `H_0(X) → k`. -/
def augHomology : ExplicitRelHomology k (∅ : Set X) Set.univ 0 →ₗ[k] k :=
  Submodule.liftQ _ ((aug k X).comp (Submodule.subtype _)) (by
    intro z hz
    obtain ⟨s, hs, w, -, hw⟩ := mem_boundariesMod.1 (show z.1 ∈ _ from hz)
    rw [chainsIn_empty] at hs
    obtain rfl : s = 0 := hs
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, ← hw, map_add,
      map_zero, aug_bdry, add_zero])

theorem evalCochain_eq_zero {B : Set X} {m : ℕ} {c : Cochain k X m} (hc : c ∈ vanishingOn k B m)
    {z : Chain k X m} (hz : z ∈ chainsIn k (∅ : Set X) m ⊔ chainsIn k B m) :
    evalCochain c z = 0 := by
  rw [chainsIn_empty, bot_sup_eq] at hz
  refine (Submodule.mem_bot k).1 (map_mem_of_chainsIn _ _ (fun σ hσ ↦ ?_) hz)
  rw [evalCochain_single, hc σ hσ, zero_mul]
  exact zero_mem _

variable (k) in
/-- The evaluation pairing `H^m(X, B) × H_m(X, B) → k`. The chains are taken modulo `∅ + B`. -/
def evalHomology (B : Set X) (m : ℕ) :
    CochainCohomology k B m →ₗ[k] SumRelHomology k ∅ B m →ₗ[k] k :=
  (relCap (Nat.add_zero m)).compr₂ (augHomology k X)

/-- **The evaluation pairing on representatives** is the value of the cocycle on the cycle. With
the definition of the pairing this is the formula `aug (x ⌢ y) = x(y)`. -/
theorem evalHomology_mk {B : Set X} {m : ℕ} (c : relCocycles k B m)
    (z : cyclesMod (fun q ↦ chainsIn k (∅ : Set X) q ⊔ chainsIn k B q) (chainsIn k Set.univ) m) :
    evalHomology k B m (CochainCohomology.mk c) (HomologyMod.mk z) = evalCochain c.1 z.1 :=
  aug_cap c.1 z.1

end Augmentation

end RecipLen
