-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Cuts.Basic
public import RecipLen.Cuts.Growth

/-!
From the two cuts to the uniform filling bound and the resonance bound of the based loop space
(end of the proof of Lemma 4.1), for any space with a length and a product.
-/

@[expose] public section

noncomputable section

namespace RecipLen.Cuts

variable (k : Type) [Field k] {G : Type} [TopologicalSpace G]

/-- The `0`-chain of a point. -/
def pt (g : G) : Chain k G 0 := Finsupp.single (ContinuousMap.const _ g) 1

/-- A product of chains for which the length is additive, with a unit up to homology. -/
structure LoopMul (ℓ : G → ℝ) (one : G) where
  mul : ∀ {p q n : ℕ}, p + q = n → Chain k G p →ₗ[k] Chain k G q →ₗ[k] Chain k G n
  mul_cyc : ∀ {p q n : ℕ} (h : p + q = n) {a b : ℝ} {x : Chain k G p} {y : Chain k G q},
    x ∈ cyc k (lev ℓ a) p → y ∈ cyc k (lev ℓ b) q → mul h x y ∈ cyc k (lev ℓ (a + b)) n
  mul_bds_left : ∀ {p q n : ℕ} (h : p + q = n) {a b : ℝ} {x : Chain k G p} {y : Chain k G q},
    x ∈ bds k (lev ℓ a) p → y ∈ cyc k (lev ℓ b) q → mul h x y ∈ bds k (lev ℓ (a + b)) n
  mul_bds_right : ∀ {p q n : ℕ} (h : p + q = n) {a b : ℝ} {x : Chain k G p} {y : Chain k G q},
    x ∈ cyc k (lev ℓ a) p → y ∈ bds k (lev ℓ b) q → mul h x y ∈ bds k (lev ℓ (a + b)) n
  one_mul : ∀ {q : ℕ} {a : ℝ} {y : Chain k G q}, y ∈ cyc k (lev ℓ a) q →
    mul (Nat.zero_add q) (pt k one) y - y ∈ bds k (lev ℓ a) q

/-- The homology algebra of the based loops for a cohomology ring with one generator, as a ring
[CDZ, Lemma 4.1 with (4.2)]: `K[y]`, or `Λ(v) ⊗ K[y]`. The generator `y` has degree `lam` and
`v = w 0` has degree `dv`; the class `w r` is `v y^r`. In the case `K[y]` the class `v` is the unit
and `dv = 0`. -/
structure LoopRing {k : Type} [Field k] {ℓ : G → ℝ} {one : G} (m : LoopMul k ℓ one) (n : ℕ) where
  lam : ℕ
  dv : ℕ
  lam_pos : 0 < lam
  dv_lt : dv < lam
  two_dv : dv = 0 ∨ 2 * dv < lam
  deg : n + dv = lam + 1
  y : ∀ r : ℕ, Chain k G (lam * r)
  w : ∀ r : ℕ, Chain k G (dv + lam * r)
  y_cyc : ∀ r, y r ∈ cyc k Set.univ (lam * r)
  w_cyc : ∀ r, w r ∈ cyc k Set.univ (dv + lam * r)
  y_zero : y 0 = pt k one
  y_ne : ∀ r, y r ∉ bds k Set.univ (lam * r)
  w_ne : ∀ r, w r ∉ bds k Set.univ (dv + lam * r)
  y_span : ∀ r, ∀ z ∈ cyc k (Set.univ : Set G) (lam * r), ∃ c : k, z - c • y r ∈ bds k Set.univ _
  w_span : ∀ r, ∀ z ∈ cyc k (Set.univ : Set G) (dv + lam * r),
    ∃ c : k, z - c • w r ∈ bds k Set.univ _
  other : ∀ j, (∀ r, j ≠ lam * r) → (∀ r, j ≠ dv + lam * r) →
    cyc k (Set.univ : Set G) j ≤ bds k Set.univ j
  y_mul : ∀ r s, m.mul (Nat.mul_add lam r s).symm (y r) (y s) - y (r + s) ∈ bds k Set.univ _
  w_mul : ∀ r, m.mul (p := dv) (q := lam * r) (n := dv + lam * r) rfl (w 0) (y r) - w r ∈
    bds k Set.univ _

/-- The homology algebra together with a cocycle `α` dual to `v`, whose cap product takes `v y^r` to
`y^r`. The cocycle is constructed from the ring structure in `Primitive`. -/
structure LoopAlgebra {k : Type} [Field k] {ℓ : G → ℝ} {one : G} (m : LoopMul k ℓ one) (n : ℕ)
    extends LoopRing m n where
  α : Cochain k G dv
  α_cocycle : coboundary α = 0
  α_cap : ∀ r, cap (m := dv) (q := lam * r) (n := dv + lam * r) rfl α (w r) - y r ∈
    bds k Set.univ _

/-- What the two cuts give: for `z_(q+1) = w q` and a level `t` below which every cycle of its
degree bounds, a cycle `Y` representing `y^(q+1)` can be cut to a `0`-cycle `u` (the cut `C_R Y`)
with nonzero augmentation, and every cycle `X` to a cycle `X'` (the cut `C_L X`), such that
`u X` and a nonzero multiple of `Y X'` are homologous below the stated level. -/
def CutProperty {ℓ : G → ℝ} {one : G} {m : LoopMul k ℓ one} {n : ℕ} (L : LoopAlgebra m n)
    (κ : ℝ) : Prop :=
  ∀ (q : ℕ) (t : ℝ), 1 ≤ q →
    cyc k (lev ℓ t) (L.dv + L.lam * q) ≤ bds k Set.univ (L.dv + L.lam * q) →
    ∀ (b : ℝ), ∀ Y ∈ cyc k (lev ℓ b) (L.lam * (q + 1)), Y - L.y (q + 1) ∈ bds k Set.univ _ →
    ∃ u ∈ chainsIn k (lev ℓ (b - t + κ)) 0, aug k G u ≠ 0 ∧
      ∀ (a : ℝ) (i j : ℕ) (h : L.lam * (q + 1) + i = j), ∀ X ∈ cyc k (lev ℓ a) j,
        ∃ X' ∈ cyc k (lev ℓ (a - t + κ)) i, (X ∈ bds k Set.univ j → X' ∈ bds k Set.univ i) ∧
          ∃ s : k, s ≠ 0 ∧ m.mul (Nat.zero_add j) u X - s • m.mul h Y X' ∈
            bds k (lev ℓ (a + b - t + κ)) j

variable {k}

theorem cyc_zero {A : Set G} {z : Chain k G 0} (hz : z ∈ chainsIn k A 0) : z ∈ cyc k A 0 :=
  ⟨hz, rfl⟩

section

variable {ℓ : G → ℝ} {one : G} {m : LoopMul k ℓ one} {n : ℕ} (L : LoopAlgebra m n)

/-- The cycle `y₀` can be represented below level `a`. -/
def Rep {j : ℕ} (ℓ : G → ℝ) (y₀ : Chain k G j) (a : ℝ) : Prop :=
  ∃ z ∈ cyc k (lev ℓ a) j, z - y₀ ∈ bds k Set.univ j

theorem Rep.mono {j : ℕ} {y₀ : Chain k G j} {a b : ℝ} (h : Rep ℓ y₀ a) (hab : a ≤ b) :
    Rep ℓ y₀ b := by
  obtain ⟨z, hz, hz'⟩ := h
  exact ⟨z, cyc_mono (lev_mono hab) j hz, hz'⟩

/-- The critical level of a class. -/
def crit {j : ℕ} (ℓ : G → ℝ) (y₀ : Chain k G j) : ℝ := sInf {a | Rep ℓ y₀ a}

variable (hℓ : Continuous ℓ) (h0 : ∀ g, 0 ≤ ℓ g)

include h0 in
theorem Rep.pos {j : ℕ} {y₀ : Chain k G j} (hy : y₀ ∉ bds k Set.univ j) {a : ℝ}
    (h : Rep ℓ y₀ a) : 0 < a := by
  by_contra! ha
  obtain ⟨z, hz, hz'⟩ := h
  rw [chainsIn_lev_zero h0 ha hz.1, zero_sub] at hz'
  exact hy ((Submodule.neg_mem_iff _).1 hz')

include h0 in
theorem crit_nonneg {j : ℕ} {y₀ : Chain k G j} (hy : y₀ ∉ bds k Set.univ j) : 0 ≤ crit ℓ y₀ :=
  Real.sInf_nonneg fun _ ha ↦ (Rep.pos h0 hy ha).le

include h0 in
theorem crit_le {j : ℕ} {y₀ : Chain k G j} (hy : y₀ ∉ bds k Set.univ j) {a : ℝ}
    (h : Rep ℓ y₀ a) : crit ℓ y₀ ≤ a :=
  csInf_le ⟨0, fun _ hb ↦ (Rep.pos h0 hy hb).le⟩ h

include hℓ in
theorem rep_of_lt {j : ℕ} {y₀ : Chain k G j} (hy : y₀ ∈ cyc k Set.univ j) {a : ℝ}
    (h : crit ℓ y₀ < a) : Rep ℓ y₀ a := by
  obtain ⟨b, hb⟩ := exists_lev hℓ y₀
  have hne : {a | Rep ℓ y₀ a}.Nonempty := ⟨b, y₀, ⟨hb, hy.2⟩, by simp⟩
  obtain ⟨c, hc, hca⟩ := exists_lt_of_csInf_lt hne h
  exact Rep.mono hc hca.le

theorem rep_of_ne {j : ℕ} {y₀ : Chain k G j} {a : ℝ} {z : Chain k G j}
    (hz : z ∈ cyc k (lev ℓ a) j) {c : k} (hc : c ≠ 0) (h : z - c • y₀ ∈ bds k Set.univ j) :
    Rep ℓ y₀ a := by
  refine ⟨c⁻¹ • z, Submodule.smul_mem _ _ hz, ?_⟩
  have := Submodule.smul_mem _ c⁻¹ h
  rwa [smul_sub, smul_smul, inv_mul_cancel₀ hc, one_smul] at this

/-- Below the critical level of a spanning class everything bounds. -/
theorem dead_of_not_rep {j : ℕ} {y₀ : Chain k G j}
    (hs : ∀ z ∈ cyc k (Set.univ : Set G) j, ∃ c : k, z - c • y₀ ∈ bds k Set.univ j) {a : ℝ}
    (h : ¬ Rep ℓ y₀ a) : cyc k (lev ℓ a) j ≤ bds k Set.univ j := by
  intro z hz
  obtain ⟨c, hc⟩ := hs z (cyc_mono (Set.subset_univ _) j hz)
  rcases eq_or_ne c 0 with rfl | hc0
  · simpa using hc
  · exact absurd (rep_of_ne hz hc0 hc) h

include hℓ in
theorem mul_bds_left_univ (m : LoopMul k ℓ one) {p q n : ℕ} (h : p + q = n) {x : Chain k G p}
    {y : Chain k G q} (hx : x ∈ bds k Set.univ p) (hy : y ∈ cyc k Set.univ q) :
    m.mul h x y ∈ bds k Set.univ n := by
  obtain ⟨w, -, rfl⟩ := hx
  obtain ⟨a, ha⟩ := exists_lev hℓ w
  obtain ⟨b, hb⟩ := exists_lev hℓ y
  exact bds_mono (Set.subset_univ _) n (m.mul_bds_left h ⟨w, ha, rfl⟩ ⟨hb, hy.2⟩)

include hℓ in
theorem mul_bds_right_univ (m : LoopMul k ℓ one) {p q n : ℕ} (h : p + q = n) {x : Chain k G p}
    {y : Chain k G q} (hx : x ∈ cyc k Set.univ p) (hy : y ∈ bds k Set.univ q) :
    m.mul h x y ∈ bds k Set.univ n := by
  obtain ⟨w, -, rfl⟩ := hy
  obtain ⟨a, ha⟩ := exists_lev hℓ x
  obtain ⟨b, hb⟩ := exists_lev hℓ w
  exact bds_mono (Set.subset_univ _) n (m.mul_bds_right h ⟨ha, hx.2⟩ ⟨w, hb, rfl⟩)

include hℓ in
/-- A product of represented classes is represented below the sum of the levels. -/
theorem Rep.mul {p q n : ℕ} (h : p + q = n) {x : Chain k G p} {y : Chain k G q} {z : Chain k G n}
    (hx : x ∈ cyc k Set.univ p) (hz : m.mul h x y - z ∈ bds k Set.univ n) {a b : ℝ}
    (ha : Rep ℓ x a) (hb : Rep ℓ y b) : Rep ℓ z (a + b) := by
  obtain ⟨x', hx', ex⟩ := ha
  obtain ⟨y', hy', ey⟩ := hb
  refine ⟨m.mul h x' y', m.mul_cyc h hx' hy', ?_⟩
  have e1 := mul_bds_left_univ hℓ m h ex (cyc_mono (Set.subset_univ _) q hy')
  have e2 := mul_bds_right_univ hℓ m h hx ey
  have e : m.mul h x' y' - z = m.mul h (x' - x) y' + m.mul h x (y' - y) + (m.mul h x y - z) := by
    simp only [map_sub, LinearMap.sub_apply]
    abel
  rw [e]
  exact add_mem (add_mem e1 e2) hz

theorem cap_bds {p q n : ℕ} (h : p + q = n) (c : Cochain k G p) (hc : coboundary c = 0)
    {A : Set G} {z : Chain k G n} (hz : z ∈ bds k A n) : cap h c z ∈ bds k A q := by
  obtain ⟨w, hw, rfl⟩ := hz
  refine ⟨(-1 : k) ^ p • cap (show p + (q + 1) = n + 1 by omega) c w,
    Submodule.smul_mem _ _ (cap_mem_chainsIn _ c hw), ?_⟩
  rw [map_smul, bdry_cap_of_cocycle h c hc, smul_smul, ← mul_pow]
  simp

theorem cap_cyc {p q n : ℕ} (h : p + q = n) (c : Cochain k G p) (hc : coboundary c = 0)
    {A : Set G} {z : Chain k G n} (hz : z ∈ cyc k A n) : cap h c z ∈ cyc k A q := by
  refine ⟨cap_mem_chainsIn _ c hz.1, ?_⟩
  cases q with
  | zero => rfl
  | succ q =>
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨p + q, by omega⟩
    have h2 : bdry k G n z = 0 := hz.2
    change bdry k G q _ = 0
    rw [bdry_cap_of_cocycle (by omega) c hc, h2, map_zero, smul_zero]

/-- A class `v y^r` below a level gives `y^r` below the same level. -/
theorem LoopAlgebra.rep_y_of_rep_w {r : ℕ} {a : ℝ} (h : Rep ℓ (L.w r) a) : Rep ℓ (L.y r) a := by
  obtain ⟨z, hz, hz'⟩ := h
  refine ⟨cap rfl L.α z, cap_cyc rfl _ L.α_cocycle hz, ?_⟩
  have e := cap_bds (q := L.lam * r) rfl L.α L.α_cocycle hz'
  rw [map_sub] at e
  have := add_mem e (L.α_cap r)
  rwa [sub_add_sub_cancel] at this

/-- `c_r`. -/
def LoopAlgebra.c (r : ℕ) : ℝ := crit ℓ (L.y r)

/-- `t_(r+1)`, the critical level of `v y^r`. -/
def LoopAlgebra.tt (r : ℕ) : ℝ := crit ℓ (L.w r)

include h0 in
theorem LoopAlgebra.c_nonneg (r : ℕ) : 0 ≤ L.c r := crit_nonneg h0 (L.y_ne r)

include hℓ h0 in
theorem LoopAlgebra.c_add (r s : ℕ) : L.c (r + s) ≤ L.c r + L.c s := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h1 := rep_of_lt hℓ (L.y_cyc r) (show L.c r < L.c r + ε / 2 by linarith)
  have h2 := rep_of_lt hℓ (L.y_cyc s) (show L.c s < L.c s + ε / 2 by linarith)
  have := crit_le h0 (L.y_ne (r + s)) (Rep.mul hℓ _ (L.y_cyc r) (L.y_mul r s) h1 h2)
  have e : crit ℓ (L.y (r + s)) = L.c (r + s) := rfl
  linarith

include h0 in
theorem LoopAlgebra.c_zero (hone : ℓ one = 0) : L.c 0 ≤ 0 := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  refine crit_le h0 (L.y_ne 0) ⟨L.y 0, ⟨?_, (L.y_cyc 0).2⟩, by simp⟩
  rw [L.y_zero]
  exact single_mem_chainsIn (σ := ContinuousMap.const _ one) (A := lev ℓ ε)
    (fun _ ↦ by change ℓ one < ε; rw [hone]; exact hε) 1

include hℓ h0 in
theorem LoopAlgebra.c_le_tt (r : ℕ) : L.c r ≤ L.tt r := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  exact crit_le h0 (L.y_ne r) (L.rep_y_of_rep_w (rep_of_lt hℓ (L.w_cyc r)
    (show L.tt r < L.tt r + ε by linarith)))

include hℓ h0 in
theorem LoopAlgebra.tt_le (r : ℕ) : L.tt r ≤ L.c r + L.tt 0 := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h1 := rep_of_lt hℓ (L.y_cyc r) (show L.c r < L.c r + ε / 2 by linarith)
  have h2 := rep_of_lt hℓ (L.w_cyc 0) (show L.tt 0 < L.tt 0 + ε / 2 by linarith)
  have := crit_le h0 (L.w_ne r) (Rep.mul hℓ _ (L.w_cyc 0) (L.w_mul r) h2 h1)
  have e : crit ℓ (L.w r) = L.tt r := rfl
  linarith

include hℓ h0 in
/-- The second inequality of (4.2). -/
theorem LoopAlgebra.c_succ_le (q : ℕ) : L.c (q + 1) ≤ L.tt q + L.c 1 :=
  (L.c_add hℓ h0 q 1).trans (add_le_add_left (L.c_le_tt hℓ h0 q) _)

/-- Below the critical level of `v y^q` every cycle of its degree bounds. -/
theorem LoopAlgebra.dead (h0 : ∀ g, 0 ≤ ℓ g) {q : ℕ} {t : ℝ} (ht : t < L.tt q) :
    cyc k (lev ℓ t) (L.dv + L.lam * q) ≤ bds k Set.univ (L.dv + L.lam * q) :=
  dead_of_not_rep (L.w_span q) fun h ↦ absurd (crit_le h0 (L.w_ne q) h) (not_le.2 ht)

include L in
/-- A `0`-chain is homologous to its augmentation times the unit. -/
theorem LoopAlgebra.zero_chain (u : Chain k G 0) :
    u - aug k G u • pt k one ∈ bds k Set.univ 0 := by
  obtain ⟨c, hc⟩ := L.y_span 0 u ⟨by simp, rfl⟩
  have hc' : u - c • pt k one ∈ bds k (Set.univ : Set G) 0 := by rw [← L.y_zero]; exact hc
  obtain ⟨w, -, hw⟩ := hc'
  have h1 := aug_bdry w
  rw [hw, map_sub, map_smul, pt, aug_single, smul_eq_mul, mul_one, sub_eq_zero] at h1
  rw [h1]
  exact ⟨w, by simp, hw⟩

variable {L} {κ : ℝ} (hcut : CutProperty k L κ) (hκ : 0 < κ) (hone : ℓ one = 0)

include hcut hκ hone hℓ h0 in
/-- Claim 7.1: a filling bound which does not depend on the degree. -/
theorem LoopAlgebra.uniform_filling (hfill : ∀ b, ∃ β ≥ (0 : ℝ), FillsIn k ℓ b β) :
    ∃ D ≥ (0 : ℝ), ChainFilling k ℓ D := by
  choose β hβ0 hβ using hfill
  set B := ∑ b ∈ Finset.range (2 * L.lam), β b with hB
  have hBle : ∀ b < 2 * L.lam, β b ≤ B := fun b hb ↦
    Finset.single_le_sum (f := β) (fun i _ ↦ hβ0 i) (Finset.mem_range.2 hb)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ hβ0 i
  have hc1 := L.c_nonneg h0 1
  refine ⟨L.c 1 + κ + 1 + B, by linarith, fun j a X hX hXb ↦ ?_⟩
  rcases Nat.lt_or_ge j (2 * L.lam) with hj | hj
  · exact (hβ j).mono (by linarith [hBle j hj]) a X hX hXb
  -- write `j = (q + 1) λ + i` with `q ≥ 1` and `i < λ`
  have hlam := L.lam_pos
  obtain ⟨q, i, hq, hi, hji⟩ : ∃ q i, 1 ≤ q ∧ i < L.lam ∧ L.lam * (q + 1) + i = j := by
    have h2 : 2 ≤ j / L.lam := (Nat.le_div_iff_mul_le hlam).2 hj
    refine ⟨j / L.lam - 1, j % L.lam, by omega, Nat.mod_lt _ hlam, ?_⟩
    rw [Nat.sub_add_cancel (by omega)]
    exact Nat.div_add_mod j L.lam
  set t := L.tt q - 1 / 4 with ht
  obtain ⟨Y, hY, hYy⟩ := rep_of_lt hℓ (L.y_cyc (q + 1))
    (show L.c (q + 1) < L.c (q + 1) + 1 / 4 by linarith)
  obtain ⟨u, hu, hu0, hsq⟩ := hcut q t hq (L.dead h0 (by linarith)) _ Y hY hYy
  obtain ⟨X', hX', hXX', s, hs, hdiff⟩ := hsq a i j hji X hX
  have h42 := L.c_succ_le hℓ h0 q
  -- the left cut of `X` bounds, by filling in the fixed degree `i`
  have e1 : s • m.mul hji Y X' ∈ bds k (lev ℓ (a + (L.c 1 + κ + 1 + B))) j := by
    refine Submodule.smul_mem _ _ (bds_mono (lev_mono ?_) j
      (m.mul_bds_right hji hY (hβ i _ X' hX' (hXX' hXb))))
    linarith [hBle i (by omega)]
  have e2 : m.mul (Nat.zero_add j) u X ∈ bds k (lev ℓ (a + (L.c 1 + κ + 1 + B))) j := by
    have := add_mem (bds_mono (lev_mono (b := a + (L.c 1 + κ + 1 + B)) (by linarith)) j hdiff) e1
    rwa [sub_add_cancel] at this
  -- the `0`-cycle `u` is a nonzero multiple of the unit below a bounded level
  have hlev : (0 : ℝ) < L.c 1 + κ + 1 / 2 := by linarith
  have hptm : pt k one ∈ chainsIn k (lev ℓ (L.c 1 + κ + 1 / 2)) 0 :=
    single_mem_chainsIn (σ := ContinuousMap.const _ one) (A := lev ℓ (L.c 1 + κ + 1 / 2))
      (fun _ ↦ by change ℓ one < _; rw [hone]; exact hlev) 1
  have e3 := hβ 0 (L.c 1 + κ + 1 / 2) (u - aug k G u • pt k one)
    (cyc_zero (sub_mem (chainsIn_mono (lev_mono (by linarith)) _ hu)
      (Submodule.smul_mem _ _ hptm))) (L.zero_chain u)
  have e4 := bds_mono (lev_mono (b := a + (L.c 1 + κ + 1 + B)) (by linarith [hBle 0 (by omega)])) j
    (m.mul_bds_left (Nat.zero_add j) e3 hX)
  have e5 := Submodule.smul_mem _ (aug k G u) (bds_mono
    (lev_mono (b := a + (L.c 1 + κ + 1 + B)) (by linarith)) j (m.one_mul hX))
  have e6 : aug k G u • X ∈ bds k (lev ℓ (a + (L.c 1 + κ + 1 + B))) j := by
    have := sub_mem (sub_mem e2 e4) e5
    convert this using 1
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_sub]
    abel
  have := Submodule.smul_mem _ (aug k G u)⁻¹ e6
  rwa [smul_smul, inv_mul_cancel₀ hu0, one_smul] at this

include hcut hℓ h0 in
/-- The middle inequality of (7.1): `t_(q+1) + c_s - κ ≤ c_(q+1+s)`. -/
theorem LoopAlgebra.c_super {q s : ℕ} (hq : 1 ≤ q) :
    L.tt q + L.c s - κ ≤ L.c (q + 1 + s) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨Y, hY, hYy⟩ := rep_of_lt hℓ (L.y_cyc (q + 1))
    (show L.c (q + 1) < L.c (q + 1) + 1 by linarith)
  obtain ⟨X, hX, hXy⟩ := rep_of_lt hℓ (L.y_cyc (q + 1 + s))
    (show L.c (q + 1 + s) < L.c (q + 1 + s) + ε / 2 by linarith)
  obtain ⟨u, hu, hu0, hsq⟩ := hcut q (L.tt q - ε / 2) hq (L.dead h0 (by linarith)) _ Y hY hYy
  obtain ⟨X', hX', -, σ, hσ, hdiff⟩ := hsq _ (L.lam * s) _ (Nat.mul_add L.lam (q + 1) s).symm X hX
  have huniv : ∀ {j : ℕ} {a : ℝ} {z : Chain k G j}, z ∈ cyc k (lev ℓ a) j →
    z ∈ cyc k Set.univ j := fun hz ↦ cyc_mono (Set.subset_univ _) _ hz
  obtain ⟨c, hc⟩ := L.y_span s X' (huniv hX')
  set h := (Nat.mul_add L.lam (q + 1) s).symm with hh
  have e0 := bds_mono (Set.subset_univ _) _ hdiff
  -- `u X` is `aug u` times `y^(q+1+s)`
  have e1 := mul_bds_left_univ hℓ m (Nat.zero_add _) (L.zero_chain u) (huniv hX)
  have e2 := Submodule.smul_mem _ (aug k G u) (bds_mono (Set.subset_univ _) _ (m.one_mul hX))
  have e3 := Submodule.smul_mem _ (aug k G u) hXy
  -- `Y X'` is `c` times `y^(q+1+s)`
  have f1 := mul_bds_right_univ hℓ m h (huniv hY) hc
  have f2 := Submodule.smul_mem _ c (mul_bds_left_univ hℓ m h hYy (L.y_cyc s))
  have f3 := Submodule.smul_mem _ c (L.y_mul (q + 1) s)
  have key : (aug k G u - σ * c) • L.y (q + 1 + s) ∈ bds k (Set.univ : Set G) _ := by
    have := add_mem (sub_mem (sub_mem (sub_mem e0 e1) e2) e3)
      (Submodule.smul_mem _ σ (add_mem (add_mem f1 f2) f3))
    convert this using 1
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_sub, smul_add,
      sub_smul, mul_smul]
    abel
  have hzero : aug k G u - σ * c = 0 := by
    by_contra hne
    apply L.y_ne (q + 1 + s)
    have := Submodule.smul_mem _ (aug k G u - σ * c)⁻¹ key
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero, sub_zero] at hzero
    exact hu0 hzero
  have := crit_le h0 (L.y_ne s) (rep_of_ne hX' hc0 hc)
  have e : crit ℓ (L.y s) = L.c s := rfl
  linarith

include hcut hκ hone hℓ h0 in
/-- Claim 7.2: the resonance bound, with a slope at most `(level of y) / λ`. -/
theorem LoopAlgebra.resonance (hbd : ChainBounded k ℓ) :
    ∃ χ > (0 : ℝ), χ ≤ L.c 1 / L.lam ∧ ∃ E ≥ (0 : ℝ), ChainResonance k ℓ χ E := by
  have hlam : (0 : ℝ) < L.lam := by exact_mod_cast L.lam_pos
  have hc0 := L.c_nonneg h0
  have hc00 := L.c_zero h0 hone
  set K := L.c 1 + κ with hK
  have hup := le_mul_rate (K := K) hc0 hc00 (L.c_add hℓ h0) (by linarith) (by
    intro r s hr _
    obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
    have h1 := LoopAlgebra.c_super hℓ h0 hcut (q := q) (s := s) (by omega)
    have h2 := L.c_succ_le hℓ h0 q
    linarith)
  have hlow := mul_rate_le hc0
  set μ := rate L.c with hμ
  have hμ1 : μ ≤ L.c 1 := by simpa using hlow 1
  have hμ0 : 0 < μ := by
    refine lt_of_le_of_ne (rate_nonneg hc0) fun h ↦ ?_
    obtain ⟨J, hJ⟩ := hbd (K + 1)
    have hr : L.c J < K + 1 := by
      have := hup J
      rw [← h] at this
      linarith
    obtain ⟨z, hz, hz'⟩ := rep_of_lt hℓ (L.y_cyc J) hr
    have := sub_mem (hJ (L.lam * J) (Nat.le_mul_of_pos_left J L.lam_pos) hz) hz'
    rw [sub_sub_cancel] at this
    exact L.y_ne J this
  have hW0 : 0 ≤ L.tt 0 := crit_nonneg h0 (L.w_ne 0)
  have hχ : 0 < μ / L.lam := div_pos hμ0 hlam
  have hmul : ∀ r : ℕ, μ / L.lam * ((L.lam * r : ℕ) : ℝ) = r * μ := fun r ↦ by
    push_cast; field_simp
  have hdv0 : 0 ≤ μ / L.lam * L.dv := by positivity
  refine ⟨μ / L.lam, hχ, by gcongr, K + L.tt 0 + μ / L.lam * L.dv, by linarith [hc0 1],
    fun j a ↦ ?_⟩
  by_cases h1 : ∃ r, j = L.lam * r
  · obtain ⟨r, rfl⟩ := h1
    rw [hmul r]
    refine ⟨fun ha ↦ dead_of_not_rep (L.y_span r) fun hrep ↦ ?_, fun ha z hz ↦ ?_⟩
    · have := crit_le h0 (L.y_ne r) hrep
      have e : crit ℓ (L.y r) = L.c r := rfl
      linarith [hlow r, hc0 1]
    · obtain ⟨c, hc⟩ := L.y_span r z hz
      obtain ⟨z', hz', e⟩ := rep_of_lt hℓ (L.y_cyc r) (show L.c r < a by linarith [hup r])
      refine ⟨c • z', Submodule.smul_mem _ _ hz', ?_⟩
      have := sub_mem hc (Submodule.smul_mem _ c e)
      convert this using 1
      rw [smul_sub]; abel
  by_cases h2 : ∃ r, j = L.dv + L.lam * r
  · obtain ⟨r, rfl⟩ := h2
    have hj : μ / L.lam * ((L.dv + L.lam * r : ℕ) : ℝ) = r * μ + μ / L.lam * L.dv := by
      rw [← hmul r]; push_cast; ring
    rw [hj]
    refine ⟨fun ha ↦ dead_of_not_rep (L.w_span r) fun hrep ↦ ?_, fun ha z hz ↦ ?_⟩
    · have := crit_le h0 (L.y_ne r) (L.rep_y_of_rep_w hrep)
      have e : crit ℓ (L.y r) = L.c r := rfl
      linarith [hlow r, hc0 1]
    · obtain ⟨c, hc⟩ := L.w_span r z hz
      obtain ⟨z', hz', e⟩ := rep_of_lt hℓ (L.w_cyc r)
        (show L.tt r < a by linarith [hup r, L.tt_le hℓ h0 r])
      refine ⟨c • z', Submodule.smul_mem _ _ hz', ?_⟩
      have := sub_mem hc (Submodule.smul_mem _ c e)
      convert this using 1
      rw [smul_sub]; abel
  · have h3 := L.other j (fun r hr ↦ h1 ⟨r, hr⟩) (fun r hr ↦ h2 ⟨r, hr⟩)
    refine ⟨fun _ ↦ (cyc_mono (Set.subset_univ _) j).trans h3, fun _ z hz ↦
      ⟨0, zero_mem _, by rw [sub_zero]; exact h3 hz⟩⟩

end

end RecipLen.Cuts
