-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Mathlib.Algebra.MonoidAlgebra.Division
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Tactic

/-!
The free graded-commutative algebra `ΛV` over `ℚ` on generators of given degrees, as
`Λ(V^odd) ⊗ ℚ[V^even]`, its universal property, its grading by words, and odd derivations.
-/

@[expose] public section

noncomputable section

namespace RecipLen.Lemma31

variable {ι : Type}

/-- Indices of the generators of even degree. -/
abbrev EvenIx (deg : ι → ℕ) : Type := {i : ι // Even (deg i)}

/-- Indices of the generators of odd degree. -/
abbrev OddIx (deg : ι → ℕ) : Type := {i : ι // ¬ Even (deg i)}

/-- The exterior algebra on the generators of odd degree. -/
abbrev OddPart (deg : ι → ℕ) : Type := ExteriorAlgebra ℚ (OddIx deg →₀ ℚ)

/-- The free graded-commutative algebra `ΛV = Λ(V^odd) ⊗ ℚ[V^even]` on a graded vector space `V`
with basis `ι`, the basis vector `i` having degree `deg i`. An element is a polynomial in the even
generators with coefficients in the exterior algebra on the odd ones. -/
def FreeGC (deg : ι → ℕ) : Type := AddMonoidAlgebra (OddPart deg) (EvenIx deg →₀ ℕ)

variable (deg : ι → ℕ)

instance : Ring (FreeGC deg) :=
  inferInstanceAs (Ring (AddMonoidAlgebra (OddPart deg) (EvenIx deg →₀ ℕ)))

instance : Algebra ℚ (FreeGC deg) :=
  inferInstanceAs (Algebra ℚ (AddMonoidAlgebra (OddPart deg) (EvenIx deg →₀ ℕ)))

/-- The monomial with exponent `m` and exterior coefficient `q`. -/
def mono (m : EvenIx deg →₀ ℕ) (q : OddPart deg) : FreeGC deg := AddMonoidAlgebra.single m q

/-- The coefficient of an element at an exponent of the even generators. -/
def cf (m : EvenIx deg →₀ ℕ) : FreeGC deg →ₗ[ℚ] OddPart deg where
  toFun a := AddMonoidAlgebra.coeff a m
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The generator with index `i`. -/
def gen (i : ι) : FreeGC deg :=
  if h : Even (deg i) then mono deg (Finsupp.single ⟨i, h⟩ 1) 1
  else mono deg 0 (ExteriorAlgebra.ι ℚ (Finsupp.single ⟨i, h⟩ 1))

variable {deg}

theorem gen_even {i : ι} (h : Even (deg i)) :
    gen deg i = mono deg (Finsupp.single ⟨i, h⟩ 1) 1 := dite_eq_left h

theorem gen_odd {i : ι} (h : ¬ Even (deg i)) :
    gen deg i = mono deg 0 (ExteriorAlgebra.ι ℚ (Finsupp.single ⟨i, h⟩ 1)) := dite_eq_right h

theorem mono_mul (m m' : EvenIx deg →₀ ℕ) (q q' : OddPart deg) :
    mono deg m q * mono deg m' q' = mono deg (m + m') (q * q') :=
  AddMonoidAlgebra.single_mul_single _ _ _ _

theorem mono_add (m : EvenIx deg →₀ ℕ) (q q' : OddPart deg) :
    mono deg m (q + q') = mono deg m q + mono deg m q' := AddMonoidAlgebra.single_add _ _ _

theorem mono_zero (m : EvenIx deg →₀ ℕ) : mono deg m 0 = 0 := AddMonoidAlgebra.single_zero _

theorem mono_smul (m : EvenIx deg →₀ ℕ) (c : ℚ) (q : OddPart deg) :
    mono deg m (c • q) = c • mono deg m q := (AddMonoidAlgebra.smul_single _ _ _).symm

theorem one_eq_mono : (1 : FreeGC deg) = mono deg 0 1 := rfl

theorem algebraMap_eq_mono (c : ℚ) :
    algebraMap ℚ (FreeGC deg) c = mono deg 0 (algebraMap ℚ _ c) := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, mono_smul]; rfl

theorem cf_mono [DecidableEq (EvenIx deg →₀ ℕ)] (m m' : EvenIx deg →₀ ℕ) (q : OddPart deg) :
    cf deg m' (mono deg m q) = if m = m' then q else 0 := by
  change (AddMonoidAlgebra.coeff (AddMonoidAlgebra.single m q)) m' = _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem ext_cf {a b : FreeGC deg} (h : ∀ m, cf deg m a = cf deg m b) : a = b :=
  AddMonoidAlgebra.ext (Finsupp.ext h)

theorem mono_induction {p : FreeGC deg → Prop} (a : FreeGC deg) (h0 : p 0)
    (hadd : ∀ a b, p a → p b → p (a + b)) (hm : ∀ m q, p (mono deg m q)) : p a :=
  AddMonoidAlgebra.induction_linear a h0 hadd hm

/-- A coefficient of a product vanishes when for each splitting one factor vanishes. -/
theorem cf_mul_eq_zero {a b : FreeGC deg} {m : EvenIx deg →₀ ℕ}
    (h : ∀ m₁ m₂, m₁ + m₂ = m → cf deg m₁ a = 0 ∨ cf deg m₂ b = 0) : cf deg m (a * b) = 0 := by
  classical
  refine (AddMonoidAlgebra.coeff_mul (R := OddPart deg) (M := EvenIx deg →₀ ℕ) a b m).trans ?_
  refine Finset.sum_eq_zero fun m₁ _ ↦ Finset.sum_eq_zero fun m₂ _ ↦ ?_
  dsimp only
  split_ifs with hm
  · rcases h m₁ m₂ hm with h' | h'
    · exact (congrArg (· * _) h').trans (zero_mul _)
    · exact (congrArg (_ * ·) h').trans (mul_zero _)
  · rfl

theorem cf_gen_mul {i : ι} (h : Even (deg i)) (a : FreeGC deg) (m : EvenIx deg →₀ ℕ) :
    cf deg (Finsupp.single ⟨i, h⟩ 1 + m) (gen deg i * a) = cf deg m a := by
  rw [gen_even h]
  exact (AddMonoidAlgebra.coeff_single_mul_add _ _ _ _).trans (one_mul _)

/-! ### Generation by the generators -/

theorem adjoin_gen : Algebra.adjoin ℚ (Set.range (gen deg)) = ⊤ := by
  set S := Algebra.adjoin ℚ (Set.range (gen deg)) with hS
  have hg : ∀ i, gen deg i ∈ S := fun i ↦ Algebra.subset_adjoin ⟨i, rfl⟩
  have hodd : ∀ q : OddPart deg, mono deg 0 q ∈ S := by
    intro q
    induction q using ExteriorAlgebra.induction with
    | algebraMap r => rw [← algebraMap_eq_mono]; exact S.algebraMap_mem r
    | ι x =>
      induction x using Finsupp.induction_linear with
      | zero => rw [map_zero, mono_zero]; exact S.zero_mem
      | add f g hf hg => rw [map_add, mono_add]; exact S.add_mem hf hg
      | single o c =>
        have : Finsupp.single o c = c • Finsupp.single o (1 : ℚ) := by simp
        rw [this, map_smul, mono_smul]
        refine S.smul_mem ?_ c
        have h := hg o.1
        rwa [gen_odd o.2] at h
    | mul a b ha hb =>
      have := S.mul_mem ha hb
      rwa [mono_mul, add_zero] at this
    | add a b ha hb => rw [mono_add]; exact S.add_mem ha hb
  have heven : ∀ m : EvenIx deg →₀ ℕ, mono deg m 1 ∈ S := by
    intro m
    induction m using Finsupp.induction_linear with
    | zero => exact S.one_mem
    | add f g hf hg =>
      have := S.mul_mem hf hg
      rwa [mono_mul, one_mul] at this
    | single e n =>
      induction n with
      | zero => rw [Finsupp.single_zero]; exact S.one_mem
      | succ n ih =>
        have h := hg e.1
        rw [gen_even e.2] at h
        have := S.mul_mem ih h
        rwa [mono_mul, one_mul, ← Finsupp.single_add] at this
  rw [eq_top_iff]
  intro a _
  induction a using mono_induction with
  | h0 => exact S.zero_mem
  | hadd a b ha hb => exact S.add_mem (ha trivial) (hb trivial)
  | hm m q =>
    have := S.mul_mem (heven m) (hodd q)
    rwa [mono_mul, add_zero, one_mul] at this

theorem alg_induction {p : FreeGC deg → Prop} (hc : ∀ c : ℚ, p (algebraMap ℚ _ c))
    (hg : ∀ i, p (gen deg i)) (hadd : ∀ a b, p a → p b → p (a + b))
    (hmul : ∀ a b, p a → p b → p (a * b)) (a : FreeGC deg) : p a := by
  have ha : a ∈ Algebra.adjoin ℚ (Set.range (gen deg)) := by rw [adjoin_gen]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hg i
  | algebraMap r => exact hc r
  | add x y _ _ hx hy => exact hadd x y hx hy
  | mul x y _ _ hx hy => exact hmul x y hx hy

theorem algHom_ext {B : Type} [Ring B] [Algebra ℚ B] {f g : FreeGC deg →ₐ[ℚ] B}
    (h : ∀ i, f (gen deg i) = g (gen deg i)) : f = g := by
  refine AlgHom.ext fun a ↦ ?_
  induction a using alg_induction with
  | hc c => simp
  | hg i => exact h i
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hmul a b ha hb => rw [map_mul, map_mul, ha, hb]

/-! ### Universal property -/

section Lift

variable {B : Type} [Ring B] [Algebra ℚ B]

/-- A family of elements which commutes in the graded sense. -/
def GradedCommute (deg : ι → ℕ) (f : ι → B) : Prop :=
  ∀ i j, f i * f j = (-1 : ℚ) ^ (deg i * deg j) • (f j * f i)

variable {f : ι → B} (hf : GradedCommute deg f)
include hf

theorem GradedCommute.comm_of_even {i : ι} (h : Even (deg i)) (j : ι) : f i * f j = f j * f i := by
  rw [hf i j, (h.mul_right _).neg_one_pow, one_smul]

theorem GradedCommute.anti {i j : ι} (h : ¬ Even (deg i)) (h' : ¬ Even (deg j)) :
    f i * f j + f j * f i = 0 := by
  rw [Nat.not_even_iff_odd] at h h'
  rw [hf i j, (h.mul h').neg_one_pow, neg_smul, one_smul, neg_add_cancel]

theorem GradedCommute.sq_zero (v : OddIx deg →₀ ℚ) :
    Finsupp.linearCombination ℚ (fun o : OddIx deg ↦ f o) v *
      Finsupp.linearCombination ℚ (fun o : OddIx deg ↦ f o) v = 0 := by
  set φ := Finsupp.linearCombination ℚ (fun o : OddIx deg ↦ f o)
  have key : ∀ v w, φ v * φ w + φ w * φ v = 0 := by
    intro v w
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v v' h h' =>
      rw [map_add, add_mul, mul_add, add_add_add_comm, h, h', add_zero]
    | single o c =>
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add v v' h h' =>
        rw [map_add, add_mul, mul_add, add_add_add_comm, h, h', add_zero]
      | single o' c' =>
        simp only [φ, Finsupp.linearCombination_single, smul_mul_assoc, mul_smul_comm]
        rw [smul_comm c' c, ← smul_add, ← smul_add, hf.anti o.2 o'.2, smul_zero, smul_zero]
  have h := key v v
  rw [← two_smul ℚ] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

/-- The map on the exterior part. -/
def oddLift : OddPart deg →ₐ[ℚ] B :=
  ExteriorAlgebra.lift ℚ ⟨Finsupp.linearCombination ℚ (fun o : OddIx deg ↦ f o), hf.sq_zero⟩

omit [Algebra ℚ B] hf in
theorem closure_comm {s : Set B} (hs : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x) {x y : B}
    (hx : x ∈ Submonoid.closure s) (hy : y ∈ Submonoid.closure s) : Commute x y := by
  induction hx using Submonoid.closure_induction with
  | mem x hx =>
    induction hy using Submonoid.closure_induction with
    | mem y hy => exact hs x hx y hy
    | one => exact Commute.one_right _
    | mul y y' _ _ h h' => exact h.mul_right h'
  | one => exact Commute.one_left _
  | mul x x' _ _ h h' => exact h.mul_left h'

variable (deg f) in
omit hf in
/-- The monoid generated by the values on the even generators. -/
abbrev evenMonoid : Submonoid B := Submonoid.closure (Set.range fun e : EvenIx deg ↦ f e)

/-- It is commutative. -/
abbrev evenMonoidComm : CommMonoid (evenMonoid deg f) :=
  { (evenMonoid deg f).toMonoid with
    mul_comm := fun x y ↦ Subtype.ext (closure_comm (by
      rintro _ ⟨e, rfl⟩ _ ⟨e', rfl⟩
      exact hf.comm_of_even e.2 e') x.2 y.2) }

/-- The map on the monomials in the even generators, with values in the commutative monoid. -/
def evenLiftAux : Multiplicative (EvenIx deg →₀ ℕ) →* evenMonoid deg f :=
  letI := evenMonoidComm hf
  { toFun := fun m ↦ Finsupp.prod (N := evenMonoid deg f) m.toAdd fun (e : EvenIx deg) n ↦
        (⟨f e, Submonoid.subset_closure ⟨e, rfl⟩⟩ : evenMonoid deg f) ^ n
    map_one' := Finsupp.prod_zero_index
    map_mul' := fun _ _ ↦ Finsupp.prod_add_index'
      (h := fun (e : EvenIx deg) n ↦ (⟨f e, Submonoid.subset_closure ⟨e, rfl⟩⟩ : evenMonoid deg f) ^ n)
      (fun _ ↦ pow_zero _) (fun _ ↦ pow_add _) }

/-- The map on the monomials in the even generators. -/
def evenLift : Multiplicative (EvenIx deg →₀ ℕ) →* B :=
  (evenMonoid deg f).subtype.comp (evenLiftAux hf)

theorem evenLift_mem (m : Multiplicative (EvenIx deg →₀ ℕ)) :
    evenLift hf m ∈ evenMonoid deg f :=
  Subtype.property _

theorem evenLift_single (e : EvenIx deg) :
    evenLift hf (Multiplicative.ofAdd (Finsupp.single e 1)) = f e := by
  have h : evenLiftAux hf (Multiplicative.ofAdd (Finsupp.single e 1)) =
      ⟨f e, Submonoid.subset_closure ⟨e, rfl⟩⟩ := by
    let _ := evenMonoidComm hf
    exact (Finsupp.prod_single_index
      (h := fun (e : EvenIx deg) n ↦ (⟨f e, Submonoid.subset_closure ⟨e, rfl⟩⟩ : evenMonoid deg f) ^ n)
      (pow_zero _)).trans (pow_one _)
  exact congrArg Subtype.val h

theorem lift_commute (q : OddPart deg) (m : Multiplicative (EvenIx deg →₀ ℕ)) :
    Commute (oddLift hf q) (evenLift hf m) := by
  have key : ∀ b ∈ Submonoid.closure (Set.range fun e : EvenIx deg ↦ f e), ∀ j,
      Commute (f j) b := by
    intro b hb j
    induction hb using Submonoid.closure_induction with
    | mem x hx => obtain ⟨e, rfl⟩ := hx; exact (hf.comm_of_even e.2 j).symm
    | one => exact Commute.one_right _
    | mul x y _ _ hx hy => exact hx.mul_right hy
  have hm := evenLift_mem hf m
  induction q using ExteriorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commutes r _
  | ι x =>
    rw [oddLift, ExteriorAlgebra.lift_ι_apply]
    induction x using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact Commute.zero_left _
    | add a b ha hb => rw [map_add]; exact ha.add_left hb
    | single o c =>
      rw [Finsupp.linearCombination_single]
      exact (key _ hm o).smul_left c
  | mul a b ha hb => rw [map_mul]; exact ha.mul_left hb
  | add a b ha hb => rw [map_add]; exact ha.add_left hb

/-- **Universal property**: a family commuting in the graded sense extends to an algebra map. -/
def lift : FreeGC deg →ₐ[ℚ] B :=
  AddMonoidAlgebra.liftNCAlgHom (oddLift hf) (evenLift hf) (lift_commute hf)

theorem lift_mono (m : EvenIx deg →₀ ℕ) (q : OddPart deg) :
    lift hf (mono deg m q) = oddLift hf q * evenLift hf (Multiplicative.ofAdd m) :=
  AddMonoidAlgebra.liftNC_single _ _ _ _

@[simp] theorem lift_gen (i : ι) : lift hf (gen deg i) = f i := by
  by_cases h : Even (deg i)
  · rw [gen_even h, lift_mono, map_one, one_mul, evenLift_single]
  · rw [gen_odd h, lift_mono, ofAdd_zero, map_one, mul_one, oddLift, ExteriorAlgebra.lift_ι_apply,
      Finsupp.linearCombination_single, one_smul]

end Lift

theorem gen_gradedCommute : GradedCommute deg (gen deg) := by
  intro i j
  by_cases hi : Even (deg i)
  · rw [(hi.mul_right _).neg_one_pow, one_smul]
    by_cases hj : Even (deg j)
    · rw [gen_even hi, gen_even hj, mono_mul, mono_mul, add_comm]
    · rw [gen_even hi, gen_odd hj, mono_mul, mono_mul, add_comm, one_mul, mul_one]
  · by_cases hj : Even (deg j)
    · rw [(hj.mul_left _).neg_one_pow, one_smul]
      rw [gen_odd hi, gen_even hj, mono_mul, mono_mul, add_comm, one_mul, mul_one]
    · have hi' := Nat.not_even_iff_odd.1 hi
      have hj' := Nat.not_even_iff_odd.1 hj
      rw [(hi'.mul hj').neg_one_pow, gen_odd hi, gen_odd hj, mono_mul, mono_mul, ← mono_smul]
      congr 1
      rw [neg_smul, one_smul, eq_neg_iff_add_eq_zero]
      exact ExteriorAlgebra.ι_add_mul_swap _ _

/-! ### Words and the grading -/

variable (deg) in
/-- The product of a word in the generators. -/
def wprod (l : List ι) : FreeGC deg := (l.map (gen deg)).prod

variable (deg) in
/-- The degree of a word. -/
def wdeg (l : List ι) : ℕ := (l.map deg).sum

@[simp] theorem wprod_nil : wprod deg [] = 1 := rfl
@[simp] theorem wprod_cons (i : ι) (l : List ι) : wprod deg (i :: l) = gen deg i * wprod deg l := by
  simp [wprod]
theorem wprod_append (l l' : List ι) : wprod deg (l ++ l') = wprod deg l * wprod deg l' := by
  simp [wprod]
@[simp] theorem wdeg_nil : wdeg deg [] = 0 := rfl
@[simp] theorem wdeg_cons (i : ι) (l : List ι) : wdeg deg (i :: l) = deg i + wdeg deg l := by
  simp [wdeg]
theorem wdeg_append (l l' : List ι) : wdeg deg (l ++ l') = wdeg deg l + wdeg deg l' := by
  simp [wdeg]

variable (deg) in
/-- The elements of degree `j`: linear combinations of products of generators of total
degree `j`. -/
def homog (j : ℕ) : Submodule ℚ (FreeGC deg) :=
  Submodule.span ℚ {a | ∃ l : List ι, wdeg deg l = j ∧ wprod deg l = a}

theorem wprod_mem (l : List ι) : wprod deg l ∈ homog deg (wdeg deg l) :=
  Submodule.subset_span ⟨l, rfl, rfl⟩

theorem wprod_mem' {l : List ι} {j : ℕ} (h : wdeg deg l = j) : wprod deg l ∈ homog deg j :=
  h ▸ wprod_mem l

theorem one_mem_homog : (1 : FreeGC deg) ∈ homog deg 0 := wprod_mem (deg := deg) []

theorem gen_mem_homog (i : ι) : gen deg i ∈ homog deg (deg i) := by
  simpa using wprod_mem (deg := deg) [i]

theorem homog_induction {j : ℕ} {p : (a : FreeGC deg) → a ∈ homog deg j → Prop}
    (hw : ∀ l (hl : wdeg deg l = j), p (wprod deg l) (wprod_mem' hl))
    (h0 : p 0 (zero_mem _))
    (hadd : ∀ a b ha hb, p a ha → p b hb → p (a + b) (add_mem ha hb))
    (hs : ∀ (c : ℚ) a ha, p a ha → p (c • a) (Submodule.smul_mem _ c ha))
    {a : FreeGC deg} (ha : a ∈ homog deg j) : p a ha := by
  induction ha using Submodule.span_induction with
  | mem x hx => obtain ⟨l, hl, rfl⟩ := hx; exact hw l hl
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y _ _ hx hy
  | smul c x _ hx => exact hs c x _ hx

theorem mul_mem_homog {i j : ℕ} {a b : FreeGC deg} (ha : a ∈ homog deg i) (hb : b ∈ homog deg j) :
    a * b ∈ homog deg (i + j) := by
  induction ha using homog_induction with
  | hw l hl =>
    induction hb using homog_induction with
    | hw l' hl' =>
      rw [← wprod_append]
      exact wprod_mem' (by rw [wdeg_append, hl, hl'])
    | h0 => rw [mul_zero]; exact zero_mem _
    | hadd a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | hs c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
  | h0 => rw [zero_mul]; exact zero_mem _
  | hadd a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | hs c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha

theorem pow_mem_homog {i : ℕ} {a : FreeGC deg} (ha : a ∈ homog deg i) (n : ℕ) :
    a ^ n ∈ homog deg (i * n) := by
  induction n with
  | zero => exact one_mem_homog
  | succ n ih => rw [pow_succ]; exact mul_mem_homog ih ha

theorem word_comm (l l' : List ι) : wprod deg l * wprod deg l' =
    (-1 : ℚ) ^ (wdeg deg l * wdeg deg l') • (wprod deg l' * wprod deg l) := by
  have h1 : ∀ i, gen deg i * wprod deg l' =
      (-1 : ℚ) ^ (deg i * wdeg deg l') • (wprod deg l' * gen deg i) := by
    intro i
    induction l' with
    | nil => simp
    | cons j l' ih =>
      rw [wprod_cons, wdeg_cons, ← mul_assoc, gen_gradedCommute i j, smul_mul_assoc, mul_assoc, ih,
        mul_smul_comm, smul_smul, mul_add, pow_add, mul_assoc]
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [wprod_cons, wdeg_cons, mul_assoc, ih, mul_smul_comm, ← mul_assoc, h1, smul_mul_assoc,
      smul_smul, add_mul, pow_add, mul_assoc, mul_comm ((-1 : ℚ) ^ (deg i * _))]

/-- Homogeneous elements commute in the graded sense. -/
theorem homog_comm {i j : ℕ} {a b : FreeGC deg} (ha : a ∈ homog deg i) (hb : b ∈ homog deg j) :
    a * b = (-1 : ℚ) ^ (i * j) • (b * a) := by
  induction ha using homog_induction with
  | hw l hl =>
    induction hb using homog_induction with
    | hw l' hl' => rw [word_comm, hl, hl']
    | h0 => simp
    | hadd a b _ _ ha hb => rw [mul_add, ha, hb, add_mul, smul_add]
    | hs c a _ ha => rw [mul_smul_comm, ha, smul_mul_assoc, smul_comm]
  | h0 => simp
  | hadd a b _ _ ha hb => rw [add_mul, ha, hb, mul_add, smul_add]
  | hs c a _ ha => rw [smul_mul_assoc, ha, mul_smul_comm, smul_comm]

/-- Homogeneous values of the right degree extend to an algebra map. -/
theorem gradedCommute_of_homog {κ : Type} {deg' : κ → ℕ} {f : ι → FreeGC deg'}
    (h : ∀ i, f i ∈ homog deg' (deg i)) : GradedCommute deg f := fun i j ↦ homog_comm (h i) (h j)

theorem lift_homog {κ : Type} {deg' : κ → ℕ} {f : ι → FreeGC deg'} (hf : GradedCommute deg f)
    (h : ∀ i, f i ∈ homog deg' (deg i)) {j : ℕ} {a : FreeGC deg} (ha : a ∈ homog deg j) :
    lift hf a ∈ homog deg' j := by
  induction ha using homog_induction with
  | hw l hl =>
    subst hl
    induction l with
    | nil => simpa using one_mem_homog
    | cons i l ih =>
      rw [wprod_cons, map_mul, lift_gen, wdeg_cons]
      exact mul_mem_homog (h i) ih
  | h0 => rw [map_zero]; exact zero_mem _
  | hadd a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | hs c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

/-- Every element is a linear combination of words. -/
theorem word_induction {p : FreeGC deg → Prop} (hw : ∀ l, p (wprod deg l))
    (h0 : p 0) (hadd : ∀ a b, p a → p b → p (a + b)) (hs : ∀ (c : ℚ) a, p a → p (c • a))
    (a : FreeGC deg) : p a := by
  have key : a ∈ Submodule.span ℚ (Set.range (wprod deg)) := by
    induction a using alg_induction with
    | hc c =>
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], rfl⟩)
    | hg i => exact Submodule.subset_span ⟨[i], by simp⟩
    | hadd a b ha hb => exact add_mem ha hb
    | hmul a b ha hb =>
      have := Submodule.mul_mem_mul ha hb
      rw [Submodule.span_mul_span] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨_, ⟨l, rfl⟩, _, ⟨l', rfl⟩, rfl⟩
      exact ⟨l ++ l', wprod_append l l'⟩
  induction key using Submodule.span_induction with
  | mem x hx => obtain ⟨l, rfl⟩ := hx; exact hw l
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul c x _ hx => exact hs c x hx

/-- Finitely many words of each degree. -/
theorem finite_words (h1 : ∀ i, 1 ≤ deg i) (hfin : ∀ j, {i | deg i ≤ j}.Finite) (j : ℕ) :
    {l : List ι | wdeg deg l = j}.Finite := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    refine ((Set.finite_singleton ([] : List ι)).union
      (Set.Finite.biUnion (hfin j) (t := fun i ↦ {l | ∃ l', wdeg deg l' = j - deg i ∧ deg i ≤ j ∧
        l = i :: l'}) fun i hi ↦ ?_)).subset ?_
    · have := (ih (j - deg i) (by have := h1 i; have : deg i ≤ j := hi; omega)).image (List.cons i)
      refine this.subset ?_
      rintro _ ⟨l', h, _, rfl⟩
      exact ⟨l', h, rfl⟩
    · intro l hl
      cases l with
      | nil => exact .inl rfl
      | cons i l =>
        have hl' : deg i + wdeg deg l = j := by simpa using hl
        refine .inr (Set.mem_biUnion (x := i) (show deg i ≤ j by omega)
          ⟨l, by omega, by omega, rfl⟩)

theorem finite_homog (h1 : ∀ i, 1 ≤ deg i) (hfin : ∀ j, {i | deg i ≤ j}.Finite) (j : ℕ) :
    Module.Finite ℚ (homog deg j) := by
  refine Module.Finite.span_of_finite ℚ (((finite_words h1 hfin j).image (wprod deg)).subset ?_)
  rintro _ ⟨l, hl, rfl⟩
  exact ⟨l, hl, rfl⟩

/-! ### The parity involution and odd derivations -/

variable (deg) in
/-- The parity involution, `(-1)^j` in degree `j`. -/
def parity : FreeGC deg →ₐ[ℚ] FreeGC deg :=
  lift (deg := deg) (f := fun i ↦ (-1 : ℚ) ^ deg i • gen deg i)
    (gradedCommute_of_homog fun i ↦ Submodule.smul_mem _ _ (gen_mem_homog i))

theorem parity_homog {j : ℕ} {a : FreeGC deg} (ha : a ∈ homog deg j) :
    parity deg a = (-1 : ℚ) ^ j • a := by
  induction ha using homog_induction with
  | hw l hl =>
    subst hl
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [wprod_cons, map_mul, ih, parity, lift_gen, wdeg_cons, pow_add, smul_mul_assoc,
        mul_smul_comm, smul_smul]
  | h0 => simp
  | hadd a b _ _ ha hb => rw [map_add, ha, hb, smul_add]
  | hs c a _ ha => rw [map_smul, ha, smul_comm]

theorem parity_gen (i : ι) : parity deg (gen deg i) = (-1 : ℚ) ^ deg i • gen deg i :=
  parity_homog (gen_mem_homog i)

theorem parity_parity (a : FreeGC deg) : parity deg (parity deg a) = a := by
  have : (parity deg).comp (parity deg) = AlgHom.id ℚ _ := by
    refine algHom_ext fun i ↦ ?_
    rw [AlgHom.comp_apply, parity_gen, map_smul, parity_gen, smul_smul, ← pow_add,
      Even.neg_one_pow ⟨_, rfl⟩, one_smul]; rfl
  exact congrArg (fun φ : FreeGC deg →ₐ[ℚ] FreeGC deg ↦ φ a) this

/-- A derivation of odd degree: the graded Leibniz rule
`P(ab) = (-1)^|a| a P(b) + P(a) b`, together with oddness. -/
structure IsOddDer (P : FreeGC deg →ₗ[ℚ] FreeGC deg) : Prop where
  leib : ∀ a b, P (a * b) = parity deg a * P b + P a * b
  anti : ∀ a, P (parity deg a) = - parity deg (P a)

/-- Values on the generators which shift the degree by an odd number. -/
def OddShift (deg : ι → ℕ) (δ : ι → FreeGC deg) : Prop :=
  ∀ i, ∃ e, Odd (e + deg i) ∧ δ i ∈ homog deg e

theorem odd_of_add_even {e d : ℕ} (h : Odd (e + d)) (hd : Even d) : Odd e := by
  rcases Nat.even_or_odd e with q | q
  · exact absurd (q.add hd) (Nat.not_even_iff_odd.2 h)
  · exact q

theorem even_of_add_odd {e d : ℕ} (h : Odd (e + d)) (hd : Odd d) : Even e := by
  rcases Nat.even_or_odd e with q | q
  · exact q
  · exact absurd (q.add_odd hd) (Nat.not_even_iff_odd.2 h)

section Deriv

variable {δ : ι → FreeGC deg} (hδ : OddShift deg δ)
include hδ

theorem deriv_gradedCommute : GradedCommute (B := Matrix (Fin 2) (Fin 2) (FreeGC deg)) deg
    fun i ↦ !![(-1 : ℚ) ^ deg i • gen deg i, δ i; 0, gen deg i] := by
  intro i j
  obtain ⟨e, he, hi⟩ := hδ i
  obtain ⟨e', he', hj⟩ := hδ j
  have h1 := homog_comm hi (gen_mem_homog j)
  have h2 := homog_comm hj (gen_mem_homog i)
  have h3 := gen_gradedCommute (deg := deg) i j
  dsimp only
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two, h1, h2, h3]
  have hs : ∀ (c : ℚ) (a b c' d : FreeGC deg), c • !![a, b; c', d] = !![c • a, c • b; c • c', c • d] := by
    intro c a b c' d
    ext u v
    fin_cases u <;> fin_cases v <;> rfl
  rw [hs]
  rcases Nat.even_or_odd (deg i) with pi | pi <;> rcases Nat.even_or_odd (deg j) with pj | pj
  · simp [pi.neg_one_pow, pj.neg_one_pow, (pi.mul_right _).neg_one_pow, (pj.mul_left _).neg_one_pow,
      (pi.mul_left _).neg_one_pow, add_comm]
    simpa [(pi.mul_right _).neg_one_pow] using h3
  · simp [pi.neg_one_pow, pj.neg_one_pow, (pi.mul_right _).neg_one_pow,
      ((odd_of_add_even he pi).mul pj).neg_one_pow, (pi.mul_left _).neg_one_pow, add_comm]
    simpa [(pi.mul_right _).neg_one_pow] using h3
  · simp [pi.neg_one_pow, pj.neg_one_pow, ((odd_of_add_even he' pj).mul pi).neg_one_pow,
      (pj.mul_left _).neg_one_pow, add_comm]
    simpa [(pj.mul_left _).neg_one_pow] using h3
  · simp [pi.neg_one_pow, pj.neg_one_pow, (pi.mul pj).neg_one_pow,
      ((even_of_add_odd he pi).mul_right _).neg_one_pow,
      ((even_of_add_odd he' pj).mul_right _).neg_one_pow, add_comm]
    simpa [(pi.mul pj).neg_one_pow] using h3

/-- The algebra map `a ↦ (parity a, P a; 0, a)` which encodes the derivation. -/
def derivHom : FreeGC deg →ₐ[ℚ] Matrix (Fin 2) (Fin 2) (FreeGC deg) := lift (deriv_gradedCommute hδ)

/-- The derivation of odd degree with the given values on the generators. -/
def deriv : FreeGC deg →ₗ[ℚ] FreeGC deg where
  toFun a := derivHom hδ a 0 1
  map_add' a b := by rw [map_add]; rfl
  map_smul' c a := by rw [map_smul]; rfl

theorem derivHom_apply (a : FreeGC deg) :
    derivHom hδ a = !![parity deg a, deriv hδ a; 0, a] := by
  have key : derivHom hδ a 0 0 = parity deg a ∧ derivHom hδ a 1 0 = 0 ∧ derivHom hδ a 1 1 = a := by
    induction a using alg_induction with
    | hc c =>
      rw [AlgHom.commutes, AlgHom.commutes]
      simp [Matrix.algebraMap_matrix_apply]
    | hg i => rw [derivHom, lift_gen, parity_gen]; exact ⟨rfl, rfl, rfl⟩
    | hadd a b ha hb =>
      rw [map_add, map_add]
      exact ⟨congrArg₂ (· + ·) ha.1 hb.1, (congrArg₂ (· + ·) ha.2.1 hb.2.1).trans (add_zero _),
        congrArg₂ (· + ·) ha.2.2 hb.2.2⟩
    | hmul a b ha hb =>
      simp only [map_mul, Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1,
        hb.2.2, mul_zero, zero_mul, add_zero, zero_add, and_self]
  ext u v
  fin_cases u <;> fin_cases v
  · exact key.1
  · rfl
  · exact key.2.1
  · exact key.2.2

@[simp] theorem deriv_gen (i : ι) : deriv hδ (gen deg i) = δ i := by
  change derivHom hδ (gen deg i) 0 1 = _
  rw [derivHom, lift_gen]; rfl

theorem deriv_leib (a b : FreeGC deg) :
    deriv hδ (a * b) = parity deg a * deriv hδ b + deriv hδ a * b := by
  change derivHom hδ (a * b) 0 1 = _
  rw [map_mul, derivHom_apply, derivHom_apply, Matrix.mul_fin_two]; rfl

theorem deriv_isOddDer : IsOddDer (deriv hδ) := by
  refine ⟨deriv_leib hδ, fun a ↦ ?_⟩
  have h1 : deriv hδ 1 = 0 := by
    have := deriv_leib hδ 1 1
    rw [mul_one, _root_.map_one (parity deg), one_mul, mul_one] at this
    simpa using this
  induction a using alg_induction with
  | hc c => rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, h1]; simp
  | hg i =>
    obtain ⟨e, he, hi⟩ := hδ i
    rw [parity_gen, map_smul, deriv_gen, parity_homog hi, ← neg_smul]
    congr 1
    rcases Nat.even_or_odd (deg i) with pi | pi
    · rw [pi.neg_one_pow, (odd_of_add_even he pi).neg_one_pow, neg_neg]
    · rw [pi.neg_one_pow, (even_of_add_odd he pi).neg_one_pow]
  | hadd a b ha hb => simp only [map_add, ha, hb]; abel
  | hmul a b ha hb =>
    simp only [map_mul, map_add, deriv_leib, ha, hb]
    noncomm_ring

end Deriv

namespace IsOddDer

variable {P Q : FreeGC deg →ₗ[ℚ] FreeGC deg}

theorem map_one (hP : IsOddDer P) : P 1 = 0 := by
  have := hP.leib 1 1
  rw [mul_one, _root_.map_one (parity deg), one_mul, mul_one] at this
  simpa using this

theorem map_algebraMap (hP : IsOddDer P) (c : ℚ) : P (algebraMap ℚ _ c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hP.map_one, smul_zero]

/-- The anticommutator of two odd derivations vanishes when it does on the generators. -/
theorem anticomm (hP : IsOddDer P) (hQ : IsOddDer Q)
    (h : ∀ i, P (Q (gen deg i)) + Q (P (gen deg i)) = 0) (a : FreeGC deg) : P (Q a) + Q (P a) = 0 := by
  induction a using alg_induction with
  | hc c => rw [hP.map_algebraMap, hQ.map_algebraMap, map_zero, map_zero, add_zero]
  | hg i => exact h i
  | hadd a b ha hb =>
    rw [map_add, map_add, map_add, map_add, add_add_add_comm, ha, hb, add_zero]
  | hmul a b ha hb =>
    have : P (Q (a * b)) + Q (P (a * b)) =
        parity deg (parity deg a) * (P (Q b) + Q (P b)) + (P (Q a) + Q (P a)) * b := by
      rw [hQ.leib, hP.leib, map_add, map_add, hP.leib, hP.leib, hQ.leib, hQ.leib, hP.anti, hQ.anti]
      noncomm_ring
    rw [this, ha, hb, mul_zero, zero_mul, add_zero]

/-- An odd derivation squares to zero when it does on the generators. -/
theorem sq_zero (hP : IsOddDer P) (h : ∀ i, P (P (gen deg i)) = 0) (a : FreeGC deg) :
    P (P a) = 0 := by
  have := hP.anticomm hP (fun i ↦ by rw [h i, add_zero]) a
  rw [← two_smul ℚ] at this
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero

/-- A derivation which raises the degree of the generators by one raises every degree by one. -/
theorem raise (hP : IsOddDer P) (h : ∀ i, P (gen deg i) ∈ homog deg (deg i + 1)) {j : ℕ}
    {a : FreeGC deg} (ha : a ∈ homog deg j) : P a ∈ homog deg (j + 1) := by
  induction ha using homog_induction with
  | hw l hl =>
    subst hl
    induction l with
    | nil => rw [wprod_nil, hP.map_one]; exact zero_mem _
    | cons i l ih =>
      rw [wprod_cons, hP.leib, parity_gen, wdeg_cons]
      refine add_mem ?_ ?_
      · rw [add_assoc]
        exact mul_mem_homog (Submodule.smul_mem _ _ (gen_mem_homog i)) ih
      · rw [add_right_comm]
        exact mul_mem_homog (h i) (wprod_mem l)
  | h0 => rw [map_zero]; exact zero_mem _
  | hadd a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | hs c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

/-- A derivation which lowers the degree of the generators by one lowers every degree by one. -/
theorem lower (hP : IsOddDer P) (h1 : ∀ i, 1 ≤ deg i)
    (h : ∀ i, P (gen deg i) ∈ homog deg (deg i - 1)) {j : ℕ}
    {a : FreeGC deg} (ha : a ∈ homog deg (j + 1)) : P a ∈ homog deg j := by
  induction ha using homog_induction with
  | hw l hl =>
    induction l generalizing j with
    | nil => simp at hl
    | cons i l ih =>
      rw [wdeg_cons] at hl
      have hi := h1 i
      rw [wprod_cons, hP.leib, parity_gen]
      refine add_mem ?_ ?_
      · cases l with
        | nil => rw [wprod_nil, hP.map_one, mul_zero]; exact zero_mem _
        | cons i' l' =>
          obtain ⟨k, hk⟩ : ∃ k, wdeg deg (i' :: l') = k + 1 :=
            ⟨wdeg deg (i' :: l') - 1, by have := h1 i'; rw [wdeg_cons]; omega⟩
          have := mul_mem_homog (Submodule.smul_mem _ ((-1 : ℚ) ^ deg i) (gen_mem_homog (deg := deg) i))
            (ih hk)
          rwa [show deg i + k = j by omega] at this
      · have := mul_mem_homog (h i) (wprod_mem (deg := deg) l)
        rwa [show deg i - 1 + wdeg deg l = j by omega] at this
  | h0 => rw [map_zero]; exact zero_mem _
  | hadd a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | hs c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

end IsOddDer

end RecipLen.Lemma31
