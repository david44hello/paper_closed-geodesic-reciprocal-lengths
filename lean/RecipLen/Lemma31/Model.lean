-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Lemma31.Kill
public import GeodesicReciprocal.Defs.MultiGen

/-!
Minimal Sullivan algebras and the free-loop algebra `(Λ(V ⊕ sV), D)`, `Dv = dv`, `D(sv) = -s(dv)`.
-/

@[expose] public section

noncomputable section

namespace RecipLen.Lemma31

open GeodesicReciprocal

/-! ### Minimal algebras -/

section

variable {ι : Type}

/-- Decomposable elements of degree `j`: linear combinations of products of at least two
generators, of total degree `j`. -/
def decomposable (deg : ι → ℕ) (j : ℕ) : Submodule ℚ (FreeGC deg) :=
  Submodule.span ℚ {a | ∃ l : List ι, 2 ≤ l.length ∧ wdeg deg l = j ∧ wprod deg l = a}

variable {deg : ι → ℕ}

theorem decomposable_le (j : ℕ) : decomposable deg j ≤ homog deg j :=
  Submodule.span_mono fun _ ⟨l, _, h, h'⟩ ↦ ⟨l, h, h'⟩

theorem oddShift_of_decomposable {δ : ι → FreeGC deg}
    (h : ∀ i, δ i ∈ decomposable deg (deg i + 1)) : OddShift deg δ :=
  fun i ↦ ⟨deg i + 1, ⟨deg i, by ring⟩, decomposable_le _ (h i)⟩

end

/-- A minimal Sullivan algebra `(ΛV, d)` over `ℚ` with `V = V^{≥2}` of finite type
[Félix–Halperin–Thomas, §12]: `V` has the homogeneous basis `ι`, the differential `d` is the
derivation of degree one with `d v` decomposable for every generator `v`, and `d² = 0`. -/
structure MinimalModel where
  /-- The index set of a homogeneous basis of `V`. -/
  ι : Type
  /-- The degrees. -/
  deg : ι → ℕ
  two_le : ∀ i, 2 ≤ deg i
  finite_type : ∀ j, {i | deg i = j}.Finite
  /-- The values `dv` on the generators. -/
  dgen : ι → FreeGC deg
  minimal : ∀ i, dgen i ∈ decomposable deg (deg i + 1)
  d_dgen : ∀ i, deriv (oddShift_of_decomposable minimal) (dgen i) = 0

namespace MinimalModel

variable (A : MinimalModel)

/-- The differential of `ΛV`. -/
def d : FreeGC A.deg →ₗ[ℚ] FreeGC A.deg := deriv (oddShift_of_decomposable A.minimal)

theorem d_isOddDer : IsOddDer A.d := deriv_isOddDer _
theorem d_gen (i : A.ι) : A.d (gen A.deg i) = A.dgen i := deriv_gen _ i
theorem d_raise {j : ℕ} {a : FreeGC A.deg} (ha : a ∈ homog A.deg j) : A.d a ∈ homog A.deg (j + 1) :=
  A.d_isOddDer.raise (fun i ↦ by rw [d_gen]; exact decomposable_le _ (A.minimal i)) ha
theorem d_d (a : FreeGC A.deg) : A.d (A.d a) = 0 :=
  A.d_isOddDer.sq_zero (fun i ↦ by rw [d_gen]; exact A.d_dgen i) a

theorem finite_le (j : ℕ) : {i | A.deg i ≤ j}.Finite :=
  ((Set.finite_Iic j).biUnion fun k _ ↦ A.finite_type k).subset fun i hi ↦
    Set.mem_biUnion (x := A.deg i) hi rfl

/-! ### The free-loop algebra -/

/-- Degrees in `V ⊕ sV`: `|v|` for `v` (left copy) and `|v| - 1` for `sv` (right copy). -/
def loopDeg : A.ι ⊕ A.ι → ℕ := Sum.elim A.deg fun i ↦ A.deg i - 1

theorem one_le_loopDeg (i : A.ι ⊕ A.ι) : 1 ≤ A.loopDeg i := by
  rcases i with i | i
  · exact (A.two_le i).trans' one_le_two
  · have := A.two_le i
    change 1 ≤ A.deg i - 1
    omega

theorem finite_loop_le (j : ℕ) : {i | A.loopDeg i ≤ j}.Finite := by
  refine (((A.finite_le j).image Sum.inl).union ((A.finite_le (j + 1)).image Sum.inr)).subset ?_
  rintro (i | i) hi
  · exact .inl ⟨i, hi, rfl⟩
  · have hi' : A.deg i - 1 ≤ j := hi
    exact .inr ⟨i, show A.deg i ≤ j + 1 by omega, rfl⟩

/-- The inclusion `ΛV → Λ(V ⊕ sV)`. -/
def incl : FreeGC A.deg →ₐ[ℚ] FreeGC A.loopDeg :=
  lift (deg := A.deg) (f := fun i ↦ gen A.loopDeg (.inl i))
    (gradedCommute_of_homog fun i ↦ gen_mem_homog (deg := A.loopDeg) (.inl i))

theorem incl_gen (i : A.ι) : A.incl (gen A.deg i) = gen A.loopDeg (.inl i) := lift_gen _ i

theorem incl_word (l : List A.ι) : A.incl (wprod A.deg l) = wprod A.loopDeg (l.map .inl) := by
  induction l with
  | nil => simp
  | cons i l ih => rw [wprod_cons, map_mul, ih, incl_gen, List.map_cons, wprod_cons]

theorem incl_homog {j : ℕ} {a : FreeGC A.deg} (ha : a ∈ homog A.deg j) :
    A.incl a ∈ homog A.loopDeg j :=
  lift_homog _ (fun i ↦ gen_mem_homog (deg := A.loopDeg) (.inl i)) ha

theorem sgen_shift : OddShift A.loopDeg
    (Sum.elim (fun i ↦ gen A.loopDeg (.inr i)) fun _ ↦ 0) := by
  rintro (i | i)
  · have := A.two_le i
    exact ⟨A.deg i - 1, ⟨A.deg i - 1, by change A.deg i - 1 + A.deg i = _; omega⟩,
      gen_mem_homog (deg := A.loopDeg) (.inr i)⟩
  · exact ⟨A.loopDeg (.inr i) + 1, ⟨A.loopDeg (.inr i), by ring⟩, zero_mem _⟩

/-- The derivation `s` of degree `-1` of `Λ(V ⊕ sV)` with `s(v) = sv` and `s(sv) = 0`. -/
def s : FreeGC A.loopDeg →ₗ[ℚ] FreeGC A.loopDeg := deriv A.sgen_shift

theorem s_isOddDer : IsOddDer A.s := deriv_isOddDer _
theorem s_inl (i : A.ι) : A.s (gen A.loopDeg (.inl i)) = gen A.loopDeg (.inr i) := deriv_gen _ _
theorem s_inr (i : A.ι) : A.s (gen A.loopDeg (.inr i)) = 0 := deriv_gen _ _

theorem s_lower {j : ℕ} {a : FreeGC A.loopDeg} (ha : a ∈ homog A.loopDeg (j + 1)) :
    A.s a ∈ homog A.loopDeg j := by
  refine A.s_isOddDer.lower A.one_le_loopDeg ?_ ha
  rintro (i | i)
  · rw [s_inl]; exact gen_mem_homog (deg := A.loopDeg) (.inr i)
  · rw [s_inr]; exact zero_mem _

theorem Dgen_shift : OddShift A.loopDeg
    (Sum.elim (fun i ↦ A.incl (A.dgen i)) fun i ↦ - A.s (A.incl (A.dgen i))) := by
  rintro (i | i)
  · exact ⟨A.deg i + 1, ⟨A.deg i, by change A.deg i + 1 + A.deg i = _; ring⟩,
      A.incl_homog (decomposable_le _ (A.minimal i))⟩
  · have := A.two_le i
    exact ⟨A.deg i, ⟨A.deg i - 1, by change A.deg i + (A.deg i - 1) = _; omega⟩,
      neg_mem (A.s_lower (A.incl_homog (decomposable_le _ (A.minimal i))))⟩

/-- The differential `D` of the free-loop algebra: the derivation of degree one with `Dv = dv` and
`D(sv) = -s(dv)`. -/
def D : FreeGC A.loopDeg →ₗ[ℚ] FreeGC A.loopDeg := deriv A.Dgen_shift

theorem D_isOddDer : IsOddDer A.D := deriv_isOddDer _
theorem D_inl (i : A.ι) : A.D (gen A.loopDeg (.inl i)) = A.incl (A.dgen i) := deriv_gen _ _
theorem D_inr (i : A.ι) : A.D (gen A.loopDeg (.inr i)) = - A.s (A.incl (A.dgen i)) :=
  deriv_gen _ _

theorem D_raise {j : ℕ} {a : FreeGC A.loopDeg} (ha : a ∈ homog A.loopDeg j) :
    A.D a ∈ homog A.loopDeg (j + 1) := by
  refine A.D_isOddDer.raise ?_ ha
  rintro (i | i)
  · rw [D_inl]; exact A.incl_homog (decomposable_le _ (A.minimal i))
  · have := A.two_le i
    rw [D_inr, show A.loopDeg (.inr i) + 1 = A.deg i by change A.deg i - 1 + 1 = _; omega]
    exact neg_mem (A.s_lower (A.incl_homog (decomposable_le _ (A.minimal i))))

theorem parity_incl (a : FreeGC A.deg) :
    parity A.loopDeg (A.incl a) = A.incl (parity A.deg a) := by
  have : (parity A.loopDeg).comp A.incl = A.incl.comp (parity A.deg) :=
    algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, incl_gen, parity_gen, parity_gen, map_smul,
        incl_gen]
      rfl
  exact congrArg (fun φ : FreeGC A.deg →ₐ[ℚ] FreeGC A.loopDeg ↦ φ a) this

theorem D_incl (a : FreeGC A.deg) : A.D (A.incl a) = A.incl (A.d a) := by
  induction a using alg_induction with
  | hc c =>
    rw [AlgHom.commutes, A.D_isOddDer.map_algebraMap, A.d_isOddDer.map_algebraMap, map_zero]
  | hg i => rw [incl_gen, D_inl, d_gen]
  | hadd a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | hmul a b ha hb =>
    rw [map_mul, A.D_isOddDer.leib, A.d_isOddDer.leib, map_add, map_mul, map_mul, ha, hb,
      parity_incl]

theorem s_s (a : FreeGC A.loopDeg) : A.s (A.s a) = 0 := by
  refine A.s_isOddDer.sq_zero ?_ a
  rintro (i | i)
  · rw [s_inl, s_inr]
  · rw [s_inr, map_zero]

theorem D_s (a : FreeGC A.loopDeg) : A.D (A.s a) + A.s (A.D a) = 0 := by
  refine A.D_isOddDer.anticomm A.s_isOddDer ?_ a
  rintro (i | i)
  · rw [s_inl, D_inr, D_inl, neg_add_cancel]
  · rw [s_inr, D_inr, map_zero, map_neg, s_s, neg_zero, add_zero]

theorem D_D (a : FreeGC A.loopDeg) : A.D (A.D a) = 0 := by
  refine A.D_isOddDer.sq_zero ?_ a
  rintro (i | i)
  · rw [D_inl, D_incl, ← d_gen, d_d, map_zero]
  · rw [D_inr, map_neg, eq_neg_of_add_eq_zero_left (A.D_s _), D_incl, ← d_gen, d_d, map_zero,
      map_zero, neg_zero, neg_zero]

end MinimalModel

/-! ### The complexes -/

section Complex

variable {ι : Type} {deg : ι → ℕ} (h1 : ∀ i, 1 ≤ deg i) (hfin : ∀ j, {i | deg i ≤ j}.Finite)
  (P : FreeGC deg →ₗ[ℚ] FreeGC deg) (hr : ∀ j, ∀ a ∈ homog deg j, P a ∈ homog deg (j + 1))
  (hsq : ∀ a, P (P a) = 0)

/-- The graded complex `(ΛV, P)`. -/
def freeComplex : GradedQComplex where
  C j := homog deg j
  addCommGroup _ := inferInstance
  moduleQ _ := inferInstance
  finiteDim j := finite_homog h1 hfin j
  d j := P.restrict (hr j)
  d_comp_d _ := LinearMap.ext fun a ↦ Subtype.ext (hsq a.1)

/-- The graded complex `ΛV / I` for a subspace `I` preserved by `P`. -/
def quotComplex (I : Submodule ℚ (FreeGC deg)) (hI : ∀ a ∈ I, P a ∈ I) : GradedQComplex where
  C j := homog deg j ⧸ I.comap (homog deg j).subtype
  addCommGroup _ := inferInstance
  moduleQ _ := inferInstance
  finiteDim j := by
    have := finite_homog h1 hfin j
    infer_instance
  d j := Submodule.mapQ _ _ (P.restrict (hr j)) fun a ha ↦ hI a.1 ha
  d_comp_d j := by
    refine LinearMap.ext fun a ↦ ?_
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    change P (P a.1) ∈ I
    rw [hsq]; exact I.zero_mem

end Complex

/-- The coboundaries inside the cocycles. -/
def bd (G : GradedQComplex) : (j : ℕ) → Submodule ℚ (LinearMap.ker (G.d j))
  | 0 => ⊥
  | j + 1 => (LinearMap.range (G.d j)).comap (LinearMap.ker (G.d (j + 1))).subtype

/-- The cohomology of a graded complex in degree `j`. -/
abbrev coh (G : GradedQComplex) (j : ℕ) : Type := LinearMap.ker (G.d j) ⧸ bd G j

theorem betti_eq (G : GradedQComplex) (j : ℕ) : G.betti j = Module.finrank ℚ (coh G j) := by
  cases j with
  | zero => exact (Submodule.quotEquivOfEqBot _ rfl).finrank_eq.symm
  | succ j => rfl

/-- Isomorphic complexes have the same Betti numbers. -/
theorem betti_congr {G G' : GradedQComplex} (e : ∀ j, G.C j ≃ₗ[ℚ] G'.C j)
    (he : ∀ j a, e (j + 1) (G.d j a) = G'.d j (e j a)) (j : ℕ) : G.betti j = G'.betti j := by
  rw [betti_eq, betti_eq]
  have hk : ∀ j, (LinearMap.ker (G.d j)).map (e j : G.C j →ₗ[ℚ] G'.C j) = LinearMap.ker (G'.d j) := by
    intro j
    ext b
    constructor
    · rintro ⟨a, ha, rfl⟩
      change G'.d j (e j a) = 0
      rw [← he, show G.d j a = 0 from ha, map_zero]
    · intro hb
      refine ⟨(e j).symm b, ?_, (e j).apply_symm_apply b⟩
      apply (e (j + 1)).injective
      rw [he, map_zero, (e j).apply_symm_apply]
      exact hb
  refine (Submodule.Quotient.equiv _ _ ((e j).ofSubmodules _ _ (hk j)) ?_).finrank_eq
  cases j with
  | zero => exact Submodule.map_bot _
  | succ j =>
    ext b
    constructor
    · rintro ⟨a, ⟨c, hc⟩, rfl⟩
      exact ⟨e j c, (he j c).symm.trans (congrArg _ hc)⟩
    · rintro ⟨c, hc⟩
      refine ⟨((e (j + 1)).ofSubmodules _ _ (hk (j + 1))).symm b, ⟨(e j).symm c, ?_⟩,
        LinearEquiv.apply_symm_apply _ _⟩
      apply (e (j + 1)).injective
      rw [he, (e j).apply_symm_apply, hc]
      exact ((e (j + 1)).apply_symm_apply b.1).symm

namespace MinimalModel

variable (A : MinimalModel)

/-- The complex `(ΛV, d)`. -/
def complex : GradedQComplex :=
  freeComplex (fun i ↦ (A.two_le i).trans' one_le_two) A.finite_le A.d (fun _ _ ↦ A.d_raise) A.d_d

/-- The complex `(Λ(V ⊕ sV), D)`. -/
def loopComplex : GradedQComplex :=
  freeComplex A.one_le_loopDeg A.finite_loop_le A.D (fun _ _ ↦ A.D_raise) A.D_D

end MinimalModel

end RecipLen.Lemma31
