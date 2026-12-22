-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Odd.System

/-!
Section 4 for one prime: from the level system and its geometry to the data of the final count.
-/

@[expose] public section

open scoped ENNReal

noncomputable section

namespace RecipLen.Odd

open GeodesicReciprocal GeodesicReciprocal.OddPrime DilationWeyl

/-! ### Crossings of one event -/

/-- The regular cuts `a < b` have exactly one event `c` between them. -/
structure Crossing {ι : Type*} (S : PrimeSpectrum ι) (a b c : ℝ) : Prop where
  left : IsRegular S a
  right : IsRegular S b
  lt_event : a < c
  event_lt : c < b
  event : c ∈ EventSet S
  only : ∀ x ∈ Set.Icc a b, x ≠ c → IsRegular S x

theorem Crossing.le {ι : Type*} {S : PrimeSpectrum ι} {a b c : ℝ} (h : Crossing S a b c) : a ≤ b :=
  (h.lt_event.trans h.event_lt).le

/-- Either there is no event between two regular cuts, or the last one is separated by a cut. -/
theorem last_crossing {ι : Type*} (S : PrimeSpectrum ι) (hconv : ReciprocalSumConverges S)
    {a b : ℝ} (ha : IsRegular S a) (hb : IsRegular S b) (hab : a ≤ b) :
    (∀ x ∈ Set.Icc a b, IsRegular S x) ∨ ∃ a' c, a ≤ a' ∧ Crossing S a' b c ∧
      {x ∈ EventSet S | a < x ∧ x < a'}.ncard < {x ∈ EventSet S | a < x ∧ x < b}.ncard := by
  classical
  have hfin : {x ∈ EventSet S | a < x ∧ x < b}.Finite :=
    (eventSet_Iic_finite S hconv b).subset fun x hx ↦ ⟨hx.1, hx.2.2.le⟩
  set F := hfin.toFinset with hF
  have hmem : ∀ x, x ∈ F ↔ x ∈ EventSet S ∧ a < x ∧ x < b := fun x ↦ by
    rw [hF, Set.Finite.mem_toFinset]; rfl
  have hreg : ∀ x ∈ Set.Icc a b, x ∉ F → IsRegular S x := by
    intro x hx hxF
    refine ⟨ha.1.trans_le hx.1, fun hev ↦ hxF ((hmem x).2 ⟨hev, ?_, ?_⟩)⟩
    · exact lt_of_le_of_ne hx.1 fun h ↦ ha.2 (h ▸ hev)
    · exact lt_of_le_of_ne hx.2 fun h ↦ hb.2 (h ▸ hev)
  rcases F.eq_empty_or_nonempty with hE | hE
  · exact .inl fun x hx ↦ hreg x hx (by simp [hE])
  · set c := F.max' hE
    have hcF : c ∈ F := F.max'_mem hE
    obtain ⟨hcev, hac, hcb⟩ := (hmem c).1 hcF
    let F' := insert a (F.erase c)
    have hF' : F'.Nonempty := Finset.insert_nonempty _ _
    set m := F'.max' hF'
    have ham : a ≤ m := F'.le_max' _ (Finset.mem_insert_self _ _)
    have hmc : m < c := by
      rw [Finset.max'_lt_iff]
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hac
      · obtain ⟨hyc, hyF⟩ := Finset.mem_erase.1 hy
        exact lt_of_le_of_ne (F.le_max' _ hyF) hyc
    have hother : ∀ x ∈ F, x ≠ c → x ≤ m := fun x hx hxc ↦
      F'.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hxc, hx⟩))
    set a' := (m + c) / 2 with ha'
    have h1 : m < a' := by linarith
    have h2 : a' < c := by linarith
    have ha'reg : IsRegular S a' :=
      hreg a' ⟨by linarith, by linarith⟩ fun h ↦ absurd (hother a' h h2.ne) (not_le.2 h1)
    refine .inr ⟨a', c, by linarith, ⟨ha'reg, hb, h2, hcb, hcev, fun x hx hxc ↦
      hreg x ⟨by linarith [hx.1], hx.2⟩ fun h ↦
        absurd (hother x h hxc) (not_le.2 (h1.trans_le hx.1))⟩, ?_⟩
    refine Set.ncard_lt_ncard ⟨fun x hx ↦ ⟨hx.1, hx.2.1, by linarith [hx.2.2]⟩, fun h ↦ ?_⟩ hfin
    exact lt_asymm h2 (h ⟨hcev, hac, hcb⟩).2.2

/-- A quantity which is constant on intervals without events and which differs at two regular cuts
changes at one crossing between them. -/
theorem exists_crossing {ι : Type*} (S : PrimeSpectrum ι) (hconv : ReciprocalSumConverges S)
    {α : Type*} (f : ℝ → α)
    (hf : ∀ a b, 0 < a → a ≤ b → (∀ x ∈ Set.Icc a b, IsRegular S x) → f a = f b)
    {a : ℝ} (ha : IsRegular S a) (N : ℕ) :
    ∀ b, IsRegular S b → a ≤ b → f b ≠ f a → {x ∈ EventSet S | a < x ∧ x < b}.ncard = N →
      ∃ a' b' c, a ≤ a' ∧ b' ≤ b ∧ Crossing S a' b' c ∧ f b' ≠ f a' := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro b hb hab hne hN
  rcases last_crossing S hconv ha hb hab with h | ⟨a', c, haa', hcross, hlt⟩
  · exact absurd (hf a b ha.1 hab h).symm hne
  · by_cases hch : f b = f a'
    · obtain ⟨a₁, b₁, c₁, h3, h4, h5, h6⟩ :=
        ih _ (hN ▸ hlt) a' hcross.left haa' (hch ▸ hne) rfl
      exact ⟨a₁, b₁, c₁, h3, h4.trans hcross.le, h5, h6⟩
    · exact ⟨a', b, c, haa', le_rfl, hcross, hch⟩

variable {ι : Type*} {k : Type} [Field k] {p : ℕ}

/-! ### The geometric input for one prime -/

/-- The properties of the level system which come from the geometry at finite cuts, from Lemma 4.1
and from the whole loop space. -/
structure Geometry (Q : OddSystem k p) (S : PrimeSpectrum ι) (n : ℕ) (I localRank : ι → ℕ → ℕ)
    (ε : ℕ) (C D E a0 : ℝ) : Prop where
  finite : ∀ a (ha : IsRegular S a) j, Module.Finite k (Q.B (Level.real a ha.1) j)
  vanish : ∀ a (ha : IsRegular S a), ∃ J, ∀ j ≥ J, Subsingleton (Q.B (Level.real a ha.1) j)
  const : ∀ a b (ha : 0 < a) (hab : a ≤ b), (∀ x ∈ Set.Icc a b, IsRegular S x) →
    ∀ j, Function.Bijective (Q.resB (Level.real_mono ha (ha.trans_le hab) hab) j)
  start_regular : IsRegular S a0
  start : ∀ j, Subsingleton (Q.B (Level.real a0 start_regular.1) j)
  localizes : ∀ a (ha : IsRegular S a), Q.Localizes (Level.real a ha.1)
  cross_trace : ∀ a b c (h : Crossing S a b c),
    (∀ j, Module.Finite k (Q.A (Level.real a h.left.1) j)) →
    (∀ j, Module.Finite k (Q.A (Level.real b h.right.1) j)) →
    (∀ j, Module.Finite k (Q.Y _ _ (Level.real_mono h.left.1 h.right.1 h.le) j)) →
    ∀ j, sig (Q.RY _ _ (Level.real_mono h.left.1 h.right.1 h.le) j) = 0
  cross_hit : ∀ a b c (h : Crossing S a b c) (j : ℕ),
    ¬ Function.Bijective (Q.resB (Level.real_mono h.left.1 h.right.1 h.le) j) →
    ∃ (i : ι) (m : ℕ), 1 ≤ m ∧ (m : ℝ) * S.ℓ i = c ∧ I i m ≤ j + 1 ∧ j ≤ I i m + 2 * n
  lift : ∀ j, j % 2 = ε % 2 → Function.Surjective (Q.inn Level.top j)
  onto : ∀ a (ha : IsRegular S a) (j : ℕ), C * j + E < a →
    Function.Injective (Q.resB (Level.real a ha.1).le_top j)
  strip : ∀ a (ha : IsRegular S a) (N : ℕ),
    ∑ j ∈ Finset.range N, Module.finrank k
      (Q.B (Level.real a ha.1) j ⧸ Q.ext (Level.real a ha.1) j) ≤ stripRankSum S localRank (D + 1) a

namespace OddSystem

variable (Q : OddSystem k p)

/-! ### Traces and codimensions -/

/-- `dim B_a^j / V_a^j`. -/
def codimAt (a : Level) (j : ℕ) : ℕ := Module.finrank k (Q.B a j ⧸ Q.ext a j)

open Classical in
/-- `dim B_a^j / V_a^j` at a regular cut, zero elsewhere. -/
def cd (S : PrimeSpectrum ι) (a : ℝ) (j : ℕ) : ℕ :=
  if h : IsRegular S a then Q.codimAt (Level.real a h.1) j else 0

theorem cd_of_regular {S : PrimeSpectrum ι} {a : ℝ} (h : IsRegular S a) (j : ℕ) :
    Q.cd S a j = Q.codimAt (Level.real a h.1) j := dite_eq_left h

/-- The full codimension. -/
def full (S : PrimeSpectrum ι) (a : ℝ) : ℕ := ∑ᶠ j, Q.cd S a j

/-- `T(a)`: the codimension in the degrees of the parity of `ε`. -/
def T (S : PrimeSpectrum ι) (ε : ℕ) (a : ℝ) : ℕ :=
  ∑ᶠ j, if j % 2 = ε % 2 then Q.cd S a j else 0

open Classical in
/-- The signed count of the reversal on `B_a^j`. -/
def tr (a : ℝ) (j : ℕ) : ℤ := if h : 0 < a then sig (Q.RB (Level.real a h) j) else 0

theorem tr_of_pos {a : ℝ} (h : 0 < a) (j : ℕ) : Q.tr a j = sig (Q.RB (Level.real a h) j) :=
  dite_eq_left h

/-- The difference `σ^q - σ^(q-1)` of a sequence. -/
def diff (σ : ℕ → ℤ) : ℕ → ℤ
  | 0 => σ 0
  | q + 1 => σ (q + 1) - σ q

theorem diff_congr {σ σ' : ℕ → ℤ} {q : ℕ} (h : σ q = σ' q) (h' : ∀ r, r + 1 = q → σ r = σ' r) :
    diff σ q = diff σ' q := by
  cases q with
  | zero => exact h
  | succ q => simp only [diff, h, h' q rfl]

/-- `J_a(q)`. -/
def J (a : ℝ) (q : ℕ) : ℤ := diff (Q.tr a) q

/-- `J_∞(q)`. -/
def Jtop (q : ℕ) : ℤ := diff (fun j ↦ sig (Q.RB Level.top j)) q

variable {Q}

theorem traceDiff_eq (a : Level) [∀ j, Module.Finite k (Q.B a j)] (q : ℕ) :
    traceDiff (Q.B a) (Q.RB a) q = diff (fun j ↦ sig (Q.RB a j)) q := by
  cases q <;> rfl

theorem J_of_pos {a : ℝ} (h : 0 < a) (q : ℕ) :
    Q.J a q = diff (fun j ↦ sig (Q.RB (Level.real a h) j)) q :=
  diff_congr (Q.tr_of_pos h _) fun _ _ ↦ Q.tr_of_pos h _

/-- Bijective restrictions preserve the signed count of the reversal. -/
theorem sig_RB_eq {a b : Level} (h : a ≤ b) {j : ℕ} (hb : Function.Bijective (Q.resB h j)) :
    sig (Q.RB b j) = sig (Q.RB a j) := sig_congr_of_bijective _ hb (Q.RB_resB h j)

/-- Bijective restrictions preserve the codimension. -/
theorem codimAt_eq {a b : Level} (h : a ≤ b) {j : ℕ} (hb : Function.Bijective (Q.resB h j)) :
    Q.codimAt b j = Q.codimAt a j := by
  let e := LinearEquiv.ofBijective _ hb
  refine (Submodule.Quotient.equiv (Q.ext b j) (Q.ext a j) e ?_).finrank_eq
  change Submodule.map (Q.resB h j) (LinearMap.range _) = _
  rw [← LinearMap.range_comp, Q.resB_comp]
  rfl

variable {S : PrimeSpectrum ι} {n : ℕ} {I localRank : ι → ℕ → ℕ} {ε : ℕ} {C D E a0 : ℝ}

/-- Above some degree the codimensions vanish. -/
theorem exists_cd_eq_zero (G : Geometry Q S n I localRank ε C D E a0) (a : ℝ) :
    ∃ N, ∀ j ≥ N, Q.cd S a j = 0 := by
  by_cases h : IsRegular S a
  · obtain ⟨N, hN⟩ := G.vanish a h
    refine ⟨N, fun j hj ↦ ?_⟩
    have := hN j hj
    rw [Q.cd_of_regular h]
    exact Module.finrank_zero_of_subsingleton
  · exact ⟨0, fun j _ ↦ dite_eq_right h⟩

theorem finsum_eq_range {f : ℕ → ℕ} {N : ℕ} (h : ∀ j ≥ N, f j = 0) :
    ∑ᶠ j, f j = ∑ j ∈ Finset.range N, f j :=
  finsum_eq_sum_of_support_subset f fun j hj ↦ by
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    exact hj (h j (not_lt.1 hlt))

theorem full_eq {a : ℝ} {N : ℕ} (h : ∀ j ≥ N, Q.cd S a j = 0) :
    Q.full S a = ∑ j ∈ Finset.range N, Q.cd S a j := finsum_eq_range h

theorem T_eq {a : ℝ} {N : ℕ} (h : ∀ j ≥ N, Q.cd S a j = 0) :
    Q.T S ε a = ∑ j ∈ (Finset.range N).filter (fun j ↦ j % 2 = ε % 2), Q.cd S a j := by
  rw [Finset.sum_filter]
  exact finsum_eq_range fun j hj ↦ by simp [h j hj]

theorem T_le_full (G : Geometry Q S n I localRank ε C D E a0) (a : ℝ) :
    Q.T S ε a ≤ Q.full S a := by
  obtain ⟨N, hN⟩ := exists_cd_eq_zero G a
  rw [T_eq hN, full_eq hN]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem cd_const (G : Geometry Q S n I localRank ε C D E a0) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ x ∈ Set.Icc a b, IsRegular S x) : Q.cd S a = Q.cd S b := by
  funext j
  rw [Q.cd_of_regular (h a ⟨le_rfl, hab⟩), Q.cd_of_regular (h b ⟨hab, le_rfl⟩)]
  exact (codimAt_eq _ (G.const a b ha hab h j)).symm

theorem J_const (G : Geometry Q S n I localRank ε C D E a0) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ x ∈ Set.Icc a b, IsRegular S x) : Q.J a = Q.J b := by
  funext q
  rw [J_of_pos ha, J_of_pos (ha.trans_le hab)]
  exact diff_congr (sig_RB_eq _ (G.const a b ha hab h _)).symm
    fun _ _ ↦ (sig_RB_eq _ (G.const a b ha hab h _)).symm

/-! ### Lemma 4.2 at a regular cut -/

/-- **Lemma 4.2**: `T(a) ≥ T(a/p)`, and equality makes the groups of the other parity free of
torsion. -/
theorem lemma_4_2 (hp : 0 < p) (G : Geometry Q S n I localRank ε C D E a0) {a : ℝ}
    (ha : IsRegular S a) : Q.T S ε (a / p) ≤ Q.T S ε a ∧
      (Q.T S ε a = Q.T S ε (a / p) → ∀ j, j % 2 = 1 - ε % 2 →
        LinearMap.ker (Q.u (Level.real a ha.1) j) = ⊥) := by
  have ha' : IsRegular S (a / p) := isRegular_div_nat S hp ha
  have hdiv := Level.real_div ha.1 hp
  obtain ⟨J₁, hJ₁⟩ := G.vanish a ha
  obtain ⟨J₂, hJ₂⟩ := G.vanish _ ha'
  set N := max J₁ J₂
  have hf := G.finite a ha
  have hf' : ∀ j, Module.Finite k (Q.B ((Level.real a ha.1).div p) j) := by
    rw [hdiv]; exact G.finite _ ha'
  have hz : ∀ j ≥ 2 * N, Subsingleton (Q.B (Level.real a ha.1) j) := fun j hj ↦
    hJ₁ j (by have := le_max_left J₁ J₂; omega)
  have hz' : ∀ j ≥ 2 * N, Subsingleton (Q.B ((Level.real a ha.1).div p) j) := by
    rw [hdiv]; exact fun j hj ↦ hJ₂ j (by have := le_max_right J₁ J₂; omega)
  let K := Q.cutData N ε hf hf' hz hz' (G.localizes a ha) G.lift
  have hsub : ∀ (l : Level) (j : ℕ) [Module.Finite k (Q.B l j)],
      Module.finrank k (Q.B l j) - Module.finrank k (Q.ext l j) = Q.codimAt l j := by
    intro l j _
    have := Submodule.finrank_quotient_add_finrank (Q.ext l j)
    unfold codimAt
    omega
  have h1 : Q.T S ε a = K.codimA := by
    rw [T_eq (N := 2 * N + 2) fun j hj ↦ ?_]
    · exact Finset.sum_congr rfl fun j _ ↦ (Q.cd_of_regular ha j).trans (hsub _ j).symm
    · have := hz j (by omega)
      rw [Q.cd_of_regular ha]
      exact Module.finrank_zero_of_subsingleton
  have h2 : Q.T S ε (a / p) = K.codimFixed := by
    rw [T_eq (N := 2 * N + 2) fun j hj ↦ ?_]
    · refine Finset.sum_congr rfl fun j _ ↦ (Q.cd_of_regular ha' j).trans ?_
      rw [← hdiv]
      exact (hsub _ j).symm
    · have := hz' j (by omega)
      rw [Q.cd_of_regular ha', ← hdiv]
      exact Module.finrank_zero_of_subsingleton
  have hmain := lemma_4_2_odd_codim_ineq_proof K
  rw [← h1, ← h2] at hmain
  refine ⟨by omega, fun heq j hj ↦ ?_⟩
  by_cases hjN : j < 2 * N
  · have h0 : K.torsionDim (1 - ε % 2) = 0 := by omega
    have h3 := (Finset.sum_eq_zero_iff.1 h0) j (Finset.mem_filter.2
      ⟨Finset.mem_range.2 hjN, by omega⟩)
    have := Q.finite_A hf j
    exact Submodule.finrank_eq_zero.1 h3
  · exact LinearMap.ker_eq_bot.2
      (Q.u_bijective (hz _ (by omega)) (hz _ (by omega))).1

/-! ### Lemma 4.3 -/

/-- The groups of a crossing are finite. -/
theorem finite_Y {a b : Level} (h : a ≤ b) (hA : ∀ j, Module.Finite k (Q.A a j))
    (hA' : ∀ j, Module.Finite k (Q.A b j)) : ∀ j, Module.Finite k (Q.Y a b h j)
  | 0 => Module.Finite.of_injective (Q.incl h 0) (LinearMap.ker_eq_bot.1 (Q.ker_incl_zero h))
  | j + 1 => finite_of_ker (Q.incl h (j + 1)) (by rw [Q.ker_incl]; infer_instance)

/-- The data of the good crossing. -/
def crossData (h2 : (2 : k) ≠ 0) {a b : Level} (h : a ≤ b) (ε : ℕ)
    (hB : ∀ j, Module.Finite k (Q.B a j)) (hB' : ∀ j, Module.Finite k (Q.B b j))
    (hA : ∀ j, Module.Finite k (Q.A a j)) (hA' : ∀ j, Module.Finite k (Q.A b j))
    (hY : ∀ j, Module.Finite k (Q.Y a b h j)) (htr : ∀ j, sig (Q.RY a b h j) = 0)
    (hg : ∀ j, j % 2 = 1 - ε % 2 → LinearMap.ker (Q.u a j) = ⊥)
    (hg' : ∀ j, j % 2 = 1 - ε % 2 → LinearMap.ker (Q.u b j) = ⊥)
    (htor : ∀ j (x : Q.A b j), x ∈ LinearMap.ker (Q.resA h j) → ∃ m, Q.pow b m j x = 0) :
    OddGoodCrossingData k ε where
  hchar := h2
  B_plus := Q.B b
  B_minus := Q.B a
  A_plus := Q.A b
  A_minus := Q.A a
  AY := Q.Y a b h
  B_plus_add := inferInstance
  B_plus_mod := inferInstance
  B_plus_fin := hB'
  B_minus_add := inferInstance
  B_minus_mod := inferInstance
  B_minus_fin := hB
  A_plus_add := inferInstance
  A_plus_mod := inferInstance
  A_plus_fin := hA'
  A_minus_add := inferInstance
  A_minus_mod := inferInstance
  A_minus_fin := hA
  AY_add := inferInstance
  AY_mod := inferInstance
  AY_fin := hY
  R_Bp := Q.RB b
  R_Bm := Q.RB a
  R_Ap := Q.RA b
  R_Am := Q.RA a
  R_AY := Q.RY a b h
  R_Bp_invol := Q.RB_sq b
  R_Bm_invol := Q.RB_sq a
  R_Ap_invol := Q.RA_sq b
  R_Am_invol := Q.RA_sq a
  R_AY_invol := Q.RY_sq a b h
  cp_trace_zero_0 := htr 0
  cp_trace_zero_succ j := by
    change sig _ - sig _ = 0
    rw [htr, htr, sub_zero]
  u_p := Q.u b
  u_m := Q.u a
  u_p_anti := Q.RA_u b
  u_m_anti := Q.RA_u a
  good_p := hg'
  good_m := hg
  gysin_in_p := Q.inn b
  gysin_out_p := Q.out b
  gysin_in_p_equiv := Q.RB_inn b
  gysin_out_p_anti := Q.RA_out b
  gysin_in_p_ker_0 := Q.ker_inn_zero b
  gysin_in_p_ker_1 := Q.ker_inn_one b
  gysin_in_p_surj_0 := Q.inn_zero_surjective b
  gysin_in_p_ker_succ := Q.ker_inn_succ b
  gysin_exact_p := Q.ker_out b
  gysin_out_p_range := Q.range_out b
  gysin_in_m := Q.inn a
  gysin_out_m := Q.out a
  gysin_in_m_equiv := Q.RB_inn a
  gysin_out_m_anti := Q.RA_out a
  gysin_in_m_ker_0 := Q.ker_inn_zero a
  gysin_in_m_ker_1 := Q.ker_inn_one a
  gysin_in_m_surj_0 := Q.inn_zero_surjective a
  gysin_in_m_ker_succ := Q.ker_inn_succ a
  gysin_exact_m := Q.ker_out a
  gysin_out_m_range := Q.range_out a
  res := Q.resA h
  conn := Q.conn h
  incl := Q.incl h
  res_equiv := Q.RA_resA h
  conn_equiv := Q.RY_conn h
  incl_equiv := Q.RA_incl h
  triple_incl_0_inj := Q.ker_incl_zero h
  triple_exact_Am := Q.ker_conn h
  triple_exact_AY := Q.ker_incl h
  triple_exact_Ap := Q.ker_resA h
  ker_res_torsion := htor

theorem resB_injective_div (G : Geometry Q S n I localRank ε C D E a0) (hp : 0 < p) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (h : ∀ x ∈ Set.Icc (a / p) (b / p), IsRegular S x) (j : ℕ) :
    Function.Injective (Q.resB (Level.div_mono (Level.real_mono ha (ha.trans_le hab) hab) p) j) := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have key : ∀ (l l' : Level) (_ : l = Level.real (a / p) (div_pos ha hp'))
      (_ : l' = Level.real (b / p) (div_pos (ha.trans_le hab) hp')) (h' : l ≤ l'),
      Function.Injective (Q.resB h' j) := by
    rintro _ _ rfl rfl h'
    exact (G.const _ _ (div_pos ha hp') (by gcongr) h j).1
  exact key _ _ (Level.real_div _ hp) (Level.real_div _ hp) _

/-- **Lemma 4.3**, first part: `J(q)` does not change at a good crossing `c` with `c / p`
regular. -/
theorem lemma_4_3_good (hp : 0 < p) (h2 : (2 : k) ≠ 0)
    (G : Geometry Q S n I localRank ε C D E a0) {a b c : ℝ} (h : Crossing S a b c)
    (hgood : IsGoodEvent S (Q.T S ε) p c) (hcp : c / p ∉ EventSet S) {q : ℕ}
    (hq : q % 2 = ε % 2) : Q.J b q = Q.J a q := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hle := Level.real_mono h.left.1 h.right.1 h.le
  have hB := G.finite a h.left
  have hB' := G.finite b h.right
  have hA := Q.finite_A hB
  have hA' := Q.finite_A hB'
  have hY := finite_Y hle hA hA'
  have hTa : Q.T S ε a = Q.T S ε (a / p) := hgood a h.left fun x hx ↦ by
    rw [min_eq_left h.lt_event.le, max_eq_right h.lt_event.le] at hx
    exact h.only x ⟨hx.1.le, (hx.2.trans h.event_lt).le⟩ hx.2.ne
  have hTb : Q.T S ε b = Q.T S ε (b / p) := hgood b h.right fun x hx ↦ by
    rw [min_eq_right h.event_lt.le, max_eq_left h.event_lt.le] at hx
    exact h.only x ⟨(h.lt_event.trans hx.1).le, hx.2.le⟩ hx.1.ne'
  have hreg : ∀ x ∈ Set.Icc (a / p) (b / p), IsRegular S x := by
    intro x hx
    have hx0 : 0 < x := (div_pos h.left.1 hp').trans_le hx.1
    refine ⟨hx0, fun hev ↦ ?_⟩
    have h1 : a ≤ x * p := (div_le_iff₀ hp').1 hx.1
    have h3 : x * p ≤ b := (le_div_iff₀ hp').1 hx.2
    have hxc : x * p = c := by
      by_contra hne
      refine (h.only (x * p) ⟨h1, h3⟩ hne).2 ?_
      obtain ⟨i, m, hm, rfl⟩ := hev
      exact ⟨i, m * p, Nat.mul_pos hm hp, by push_cast; ring⟩
    exact hcp (by rw [← hxc, mul_div_cancel_right₀ _ hp'.ne']; exact hev)
  have hinj := resB_injective_div G hp h.left.1 h.le hreg
  have main := lemma_4_3_odd_cross_good_proof (Q.crossData h2 hle ε hB hB' hA hA' hY
    (G.cross_trace a b c h hA hA' hY) ((lemma_4_2 hp G h.left).2 hTa)
    ((lemma_4_2 hp G h.right).2 hTb) (fun j x hx ↦ by
      refine (G.localizes b h.right).torsion j x fun i ↦ hinj i ?_
      have := LinearMap.congr_fun (Q.ρ_resA hle j i) x
      simp only [LinearMap.comp_apply] at this
      rw [← this, LinearMap.mem_ker.1 hx, map_zero, map_zero])) q hq
  rw [J_of_pos h.right.1, J_of_pos h.left.1, ← traceDiff_eq, ← traceDiff_eq]
  exact main

/-- **Lemma 4.3**, second part: a change of `J(q)` at a crossing is caused by a label whose window
meets `q`. -/
theorem lemma_4_3_hit (G : Geometry Q S n I localRank ε C D E a0) {a b c : ℝ}
    (h : Crossing S a b c) {q : ℕ} (hq : Q.J b q ≠ Q.J a q) :
    ∃ (i : ι) (m : ℕ), 1 ≤ m ∧ (m : ℝ) * S.ℓ i = c ∧ I i m ≤ q + 1 ∧ q ≤ I i m + 2 * n + 1 := by
  have hle := Level.real_mono h.left.1 h.right.1 h.le
  by_cases h1 : Function.Bijective (Q.resB hle q)
  · by_cases h2 : ∀ r, r + 1 = q → Function.Bijective (Q.resB hle r)
    · refine absurd ?_ hq
      rw [J_of_pos h.right.1, J_of_pos h.left.1]
      exact diff_congr (sig_RB_eq hle h1) fun r hr ↦ sig_RB_eq hle (h2 r hr)
    · push Not at h2
      obtain ⟨r, rfl, hr⟩ := h2
      obtain ⟨i, m, hm, hc, h3, h4⟩ := G.cross_hit a b c h r hr
      exact ⟨i, m, hm, hc, by omega, by omega⟩
  · obtain ⟨i, m, hm, hc, h3, h4⟩ := G.cross_hit a b c h q h1
    exact ⟨i, m, hm, hc, by omega, by omega⟩

/-! ### Comparison with the whole space -/

/-- Outside at most `full b` degrees of the parity `ε` the trace difference at the
cut `b` is the one of the whole space. -/
theorem exists_exceptional (hC : 0 ≤ C) (G : Geometry Q S n I localRank ε C D E a0) {b : ℝ}
    (hb : IsRegular S b) : ∃ bad : Finset ℕ, bad.card ≤ Q.full S b ∧
      ∀ q, q % 2 = ε % 2 → C * q + E < b → q ∉ bad → Q.J b q = Q.Jtop q := by
  classical
  obtain ⟨N, hN⟩ := exists_cd_eq_zero G b
  let P : ℕ → Prop := fun q ↦ Q.cd S b q ≠ 0
  let bad := (Finset.range (N + 1)).filter fun q ↦
    q % 2 = ε % 2 ∧ (P q ∨ ∃ r, r + 1 = q ∧ P r)
  refine ⟨bad, ?_, fun q hq hqb hqbad ↦ ?_⟩
  · let f : ℕ → ℕ := fun q ↦ if P q then q else q - 1
    have hf : ∀ q ∈ bad, P (f q) ∧ (f q = q ∨ f q + 1 = q) := by
      intro q hq
      obtain ⟨-, -, h⟩ := Finset.mem_filter.1 hq
      by_cases hPq : P q
      · have hfq : f q = q := ite_eq_left hPq
        rw [hfq]; exact ⟨hPq, .inl rfl⟩
      · obtain ⟨r, rfl, hr⟩ := h.resolve_left hPq
        have hfq : f (r + 1) = r := ite_eq_right hPq
        rw [hfq]; exact ⟨hr, .inr rfl⟩
    have hlt : ∀ r, P r → r < N := fun r hr ↦ by
      by_contra h
      exact hr (hN r (not_lt.1 h))
    calc bad.card ≤ ((Finset.range N).filter P).card := by
          refine Finset.card_le_card_of_injOn f (fun q hq ↦ ?_) fun q hq q' hq' h ↦ ?_
          · have h1 := (hf q hq).1
            exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (hlt _ h1), h1⟩)
          · have h1 := (hf q hq).2
            have h2 := (hf q' hq').2
            have h3 := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2.1
            have h4 := (Finset.mem_filter.1 (Finset.mem_coe.1 hq')).2.1
            omega
      _ = ∑ q ∈ (Finset.range N).filter P, 1 := (Finset.card_eq_sum_ones _)
      _ ≤ ∑ q ∈ (Finset.range N).filter P, Q.cd S b q :=
          Finset.sum_le_sum fun q hq ↦ Nat.one_le_iff_ne_zero.2 (Finset.mem_filter.1 hq).2
      _ ≤ ∑ q ∈ Finset.range N, Q.cd S b q := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = Q.full S b := (full_eq hN).symm
  · have hbij : ∀ r, Q.cd S b r = 0 → C * r + E < b →
        Function.Bijective (Q.resB (Level.real b hb.1).le_top r) := by
      intro r hr hrb
      have := G.finite b hb r
      refine ⟨G.onto b hb r hrb, ?_⟩
      rw [Q.cd_of_regular hb, codimAt, Module.finrank_zero_iff,
        Submodule.Quotient.subsingleton_iff] at hr
      exact LinearMap.range_eq_top.1 hr
    have h0 : ∀ r, P r → r < N + 1 := fun r hr ↦ by
      by_contra h
      exact hr (hN r (by omega))
    have hq0 : Q.cd S b q = 0 := by
      by_contra h
      exact hqbad (Finset.mem_filter.2 ⟨Finset.mem_range.2 (h0 q h), hq, .inl h⟩)
    have hq1 : ∀ r, r + 1 = q → Q.cd S b r = 0 := by
      intro r hr
      by_contra h
      have : r < N := by
        by_contra h'
        exact h (hN r (not_lt.1 h'))
      exact hqbad (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hq, .inr ⟨r, hr, h⟩⟩)
    rw [J_of_pos hb.1]
    refine diff_congr (sig_RB_eq _ (hbij q hq0 hqb)).symm fun r hr ↦
      (sig_RB_eq _ (hbij r (hq1 r hr) (lt_of_le_of_lt ?_ hqb))).symm
    have : (r : ℝ) ≤ q := by exact_mod_cast (by omega : r ≤ q)
    gcongr

/-! ### The data of the count -/

/-- Section 4 for one prime. -/
def primeData (hconv : ReciprocalSumConverges S) (hp : 0 < p) (h2 : (2 : k) ≠ 0) (hC : 0 ≤ C)
    (hD : 0 < D) (G : Geometry Q S n I localRank ε C D E a0)
    (hrank : ∀ i, ∃ R : ℕ, ∀ m, 1 ≤ m → localRank i m ≤ R) {g q0 : ℕ}
    (hq : ∀ j, (q0 + g * j) % 2 = ε % 2) (hJ : ∀ j, Q.Jtop (q0 + g * j) ≠ 0) :
    OddPrimeData S n g C p where
  I := I
  localRank := localRank
  rank_bounded_per_prime := hrank
  ε := ε
  q0 := q0
  hq0_parity := hq 0
  D := D
  E := E
  hD := hD
  fullCodim := Q.full S
  T := Q.T S ε
  J := Q.J
  J_inf := Q.Jtop
  T_le_full := T_le_full G
  T_const a b ha hab h := by
    unfold T
    rw [cd_const G a b ha hab h]
  T_dilation a ha := (lemma_4_2 hp G ha).1
  fullCodim_le_strip a ha := by
    obtain ⟨N, hN⟩ := exists_cd_eq_zero G a
    rw [full_eq hN]
    refine le_trans (le_of_eq ?_) (G.strip a ha N)
    exact Finset.sum_congr rfl fun j _ ↦ Q.cd_of_regular ha j
  J_inf_nonzero := hJ
  a0 := a0
  q_min := 0
  J_a0_zero q _ := by
    have := G.start
    rw [J_of_pos G.start_regular.1]
    cases q with
    | zero => exact sig_of_subsingleton _
    | succ q => simp only [diff, sig_of_subsingleton, sub_self]
  J_b_eq_inf_except b hb := by
    obtain ⟨bad, h1, h3⟩ := exists_exceptional hC G hb
    exact ⟨bad, h1, fun j _ hj hbad ↦ h3 _ (hq j) hj hbad⟩
  trace_change_hit b hb hab q hqε hne := by
    obtain ⟨a', b', c, h1, h3, h4, h5⟩ := exists_crossing S hconv (fun a ↦ Q.J a q)
      (fun a b ha hab h ↦ congrFun (J_const G a b ha hab h) q) G.start_regular _ b hb hab hne rfl
    obtain ⟨i, m, hm, rfl, h6, h7⟩ := lemma_4_3_hit G h4 h5
    refine ⟨i, m, hm, h1.trans_lt h4.lt_event, h4.event_lt.trans_le h3, ?_, h6, h7⟩
    by_contra hcon
    push Not at hcon
    exact h5 (lemma_4_3_good hp h2 G h4 hcon.1 hcon.2 hqε)

end OddSystem

end RecipLen.Odd
