-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Geometry.Inputs
public import RecipLen.Reparam
public import RecipLen.Section3
public import RecipLen.Chains
public import RecipLen.Cover
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
Proposition 2.1, ordinary part, from the printed theorems in `Inputs.lean`.

Proved here: from closed to open sublevels (compact supports), the exact sequence of a triple, the
energy of a closed geodesic, the critical circles as orbits of the representatives, isolated circles,
finitely many values of the total rank over all iterates, finite homology by induction over the events.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology
open GeodesicReciprocal

noncomputable section

namespace RecipLen

/-! ### Relative homology: vanishing, triples, compact support -/

section Algebra

open CategoryTheory

variable {X : Type} [TopologicalSpace X] (k : Type) [Field k]

/-- An inclusion which is a homotopy equivalence has no relative homology. -/
theorem subsingleton_of_homotopyEquiv {A B : Set X} (h : A ⊆ B) (e : ContinuousMap.HomotopyEquiv A B)
    (he : ∀ x : A, (e x : X) = x) (j : ℕ) : Subsingleton (relHomology k h j) := by
  let R := ModuleCat.of k k
  let i : TopCat.of A ⟶ TopCat.of B := subsetIncl h
  let r : TopCat.of B ⟶ TopCat.of A := TopCat.ofHom e.invFun
  have hi : i = TopCat.ofHom e.toFun := by
    ext x; exact (he x).symm
  obtain ⟨H1⟩ := e.left_inv
  obtain ⟨H2⟩ := e.right_inv
  have H1' : TopCat.Homotopy (i ≫ r) (𝟙 _) := by rw [hi]; exact H1
  have H2' : TopCat.Homotopy (r ≫ i) (𝟙 _) := by rw [hi]; exact H2
  let S := (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} k)).obj R
  let E : HomotopyEquiv (S.obj (TopCat.of A)) (S.obj (TopCat.of B)) :=
    { hom := S.map i
      inv := S.map r
      homotopyHomInvId := (Homotopy.ofEq (S.map_comp i r).symm).trans
        ((H1'.singularChainComplexFunctorObjMap R).trans (Homotopy.ofEq (S.map_id _)))
      homotopyInvHomId := (Homotopy.ofEq (S.map_comp r i).symm).trans
        ((H2'.singularChainComplexFunctorObjMap R).trans (Homotopy.ofEq (S.map_id _))) }
  have hq : QuasiIso (S.map i) := E.quasiIso_hom
  have hac := ((subsetPair h).shortExact_chainComplexShortComplex R).acyclic_X₃ hq
  exact ModuleCat.subsingleton_of_isZero
    ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (hac j))

/-- A deformation retraction of `B` to a subset `A` kills the relative homology. -/
theorem subsingleton_of_deformation {A B : Set X} (h : A ⊆ B) (H : C(unitInterval × B, B))
    (h0 : ∀ x, H (0, x) = x) (h1 : ∀ x, (H (1, x) : X) ∈ A)
    (hA : ∀ (s : unitInterval) (x : B), (x : X) ∈ A → H (s, x) = x) (j : ℕ) :
    Subsingleton (relHomology k h j) := by
  let i : C(A, B) := ⟨Set.inclusion h, continuous_inclusion h⟩
  let r : C(B, A) := ⟨fun x ↦ ⟨H (1, x), h1 x⟩, by fun_prop⟩
  have hri : r.comp i = ContinuousMap.id A := by
    ext x
    exact congrArg (fun y : B ↦ (y : X)) (hA 1 (i x) x.2)
  refine subsingleton_of_homotopyEquiv k h
    { toFun := i
      invFun := r
      left_inv := by rw [hri]
      right_inv := ContinuousMap.Homotopic.symm
        ⟨{ toContinuousMap := H, map_zero_left := h0, map_one_left := fun x ↦ rfl }⟩ }
    (fun x ↦ rfl) j

variable {k}

theorem mem_boundariesMod_of_subsingleton {A B : Set X} (h : A ⊆ B) {j : ℕ}
    (hs : Subsingleton (relHomology k h j)) {z : Chain k X j}
    (hz : z ∈ cyclesMod (chainsIn k A) (chainsIn k B) j) :
    z ∈ boundariesMod (chainsIn k A) (chainsIn k B) j := by
  have : Subsingleton (ExplicitRelHomology k A B j) :=
    (relHomologyEquiv k h j).symm.injective.subsingleton
  exact HomologyMod.mk_eq_zero.1 (Subsingleton.elim (HomologyMod.mk ⟨z, hz⟩) 0)

theorem subsingleton_of_boundaries {A B : Set X} (h : A ⊆ B) {j : ℕ}
    (H : ∀ z ∈ cyclesMod (chainsIn k A) (chainsIn k B) j,
      z ∈ boundariesMod (chainsIn k A) (chainsIn k B) j) : Subsingleton (relHomology k h j) := by
  have : Subsingleton (ExplicitRelHomology k A B j) := by
    refine subsingleton_of_forall_eq 0 fun y ↦ ?_
    obtain ⟨z, rfl⟩ := HomologyMod.mk_surjective y
    exact HomologyMod.mk_eq_zero.2 (H z.1 z.2)
  exact (relHomologyEquiv k h j).injective.subsingleton

variable (k)

/-- In a triple `A ⊆ B ⊆ C` with `H_*(C, B) = 0` the map `H_j(B, A) → H_j(C, A)` is bijective. -/
theorem bijective_of_subsingleton_top {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C)
    (h : ∀ j, Subsingleton (relHomology k hBC j)) (j : ℕ) :
    Function.Bijective (relHomologyMap k hAB (hAB.trans hBC) subset_rfl hBC j) := by
  constructor
  · obtain ⟨w, hw⟩ := triple_shortExact k hAB hBC
    have hex := hw.homology_exact₁ (j + 1) j rfl
    have hz : Limits.IsZero (relHomology k hBC (j + 1)) := by
      have := h (j + 1)
      exact ModuleCat.isZero_of_subsingleton _
    have hm := hex.mono_g (hz.eq_of_src _ _)
    exact (ModuleCat.mono_iff_injective _).1 hm
  · have hs := h j
    rw [← LinearMap.range_eq_top, relHomology_triple_exact k hAB hBC j, LinearMap.ker_eq_top]
    exact LinearMap.ext fun x ↦ Subsingleton.elim _ _

/-- In a triple `A ⊆ B ⊆ C` with `H_*(B, A) = 0` the map `H_j(C, A) → H_j(C, B)` is bijective. -/
theorem bijective_of_subsingleton_bot {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C)
    (h : ∀ j, Subsingleton (relHomology k hAB j)) (j : ℕ) :
    Function.Bijective (relHomologyMap k (hAB.trans hBC) hBC hAB subset_rfl j) := by
  have hj := h j
  refine ⟨relHomologyMap_injective_of_subsingleton k hAB hBC j, ?_⟩
  obtain ⟨w, hw⟩ := triple_shortExact k hAB hBC
  rcases j with _ | j
  · have := hw.epi_g
    have := HomologicalComplex.epi_homologyMap_of_epi_of_not_rel (SSetPair.chainComplexMap
      (subsetPairMap (hAB.trans hBC) hBC hAB subset_rfl) (ModuleCat.of k k)) 0 (by simp)
    exact (ModuleCat.epi_iff_surjective _).1 this
  · have hex := hw.homology_exact₃ (j + 1) j rfl
    have hz : Limits.IsZero (relHomology k hAB j) := by
      have := h j
      exact ModuleCat.isZero_of_subsingleton _
    have hm := hex.epi_f (hz.eq_of_tgt _ _)
    exact (ModuleCat.epi_iff_surjective _).1 hm

variable {k}

/-- A chain in the open sublevel `{f < β}` lies in some closed sublevel below it. -/
theorem exists_closed_level {f : X → ℝ≥0∞} (hf : Continuous f) {α β : ℝ≥0∞} (hαβ : α < β) {q : ℕ}
    {z : Chain k X q} (hz : z ∈ chainsIn k {x | f x < β} q) :
    ∃ ε, α ≤ ε ∧ ε < β ∧ z ∈ chainsIn k {x | f x ≤ ε} q := by
  classical
  have hsup : ∀ σ ∈ z.support, ∀ t, f (σ t) < β := fun σ hσ ↦ (Finsupp.mem_supported k z).1 hz hσ
  have hmax : ∀ σ ∈ z.support, ∃ ε < β, ∀ t, f (σ t) ≤ ε := by
    intro σ hσ
    obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      ((hf.comp σ.continuous).continuousOn)
    exact ⟨f (σ t₀), hsup σ hσ t₀, fun t ↦ ht₀ (Set.mem_univ t)⟩
  choose! ε hε hle using hmax
  refine ⟨α ⊔ z.support.sup ε, le_sup_left, sup_lt_iff.2 ⟨hαβ, ?_⟩, ?_⟩
  · exact (Finset.sup_lt_iff (bot_le.trans_lt hαβ)).2 hε
  · refine (Finsupp.mem_supported k z).2 fun σ hσ t ↦ ?_
    exact (hle σ hσ t).trans ((Finset.le_sup (f := ε) hσ).trans le_sup_right)

/-- If `H_j({f ≤ ε}, {f ≤ α}) = 0` for all levels `ε` below `β`, then
`H_j({f < β}, {f ≤ α}) = 0`. -/
theorem subsingleton_open_level {f : X → ℝ≥0∞} (hf : Continuous f) {α β : ℝ≥0∞} (hαβ : α < β)
    {j : ℕ} (h : ∀ ε, ∀ hε : α ≤ ε, ε < β → Subsingleton (relHomology k
      (fun _ hx ↦ le_trans hx hε : {x | f x ≤ α} ⊆ {x | f x ≤ ε}) j)) :
    Subsingleton (relHomology k
      (fun _ hx ↦ lt_of_le_of_lt hx hαβ : {x | f x ≤ α} ⊆ {x | f x < β}) j) := by
  refine subsingleton_of_boundaries _ fun z hz ↦ ?_
  obtain ⟨ε, hαε, hεβ, hzε⟩ := exists_closed_level hf hαβ hz.1
  obtain ⟨s, hs, w, hw, e⟩ := mem_boundariesMod.1
    (mem_boundariesMod_of_subsingleton _ (h ε hαε hεβ) ⟨hzε, hz.2⟩)
  exact mem_boundariesMod.2 ⟨s, hs, w, chainsIn_mono (fun x hx ↦ lt_of_le_of_lt hx hεβ) _ hw, e⟩

theorem edim_eq_of_bijective {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (f : V →ₗ[k] W) (hf : Function.Bijective f) : edim k V = edim k W :=
  le_antisymm (edim_mono_of_injective f hf.1) (edim_mono_of_surjective f hf.2)

end Algebra

namespace FinslerMetric

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {F : FinslerMetric n M}

/-! ### The energy of a closed geodesic -/

open Partition in
/-- A curve which preserves distances up to the factor `L` on an interval has energy `L² (b - a)`
there. -/
theorem V_small {f : ℝ → M} {L : ℝ} (hL : 0 < L) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x y, a ≤ x → x ≤ y → y ≤ b → F.dist (f x) (f y) = ENNReal.ofReal (L * (y - x))) :
    V (ce F.dist f) a b = ENNReal.ofReal (L ^ 2 * (b - a)) := by
  have hc : ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      ce F.dist f x y = ENNReal.ofReal (L ^ 2 * (y - x)) := by
    intro x y hx hxy hy
    unfold ce
    rw [h x y hx hxy hy]
    rcases hxy.eq_or_lt with rfl | hlt
    · simp
    · have h1 : 0 < y - x := by linarith
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_div_of_pos h1]
      congr 1
      field_simp
  refine le_antisymm ?_ ?_
  · refine V_le (W := fun y ↦ ENNReal.ofReal (L ^ 2 * (y - a))) fun x y hx hxy hy ↦ ?_
    rw [hc x y hx hxy hy, ← ENNReal.ofReal_add (mul_nonneg (sq_nonneg L) (by linarith))
      (mul_nonneg (sq_nonneg L) (by linarith))]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [← hc a b le_rfl hab le_rfl]
    exact le_V hab

/-- A unit speed geodesic preserves distances on all short intervals in `[0, T]`. -/
theorem IsUnitGeodesic.exists_uniform {g : ℝ → M} (hg : F.IsUnitGeodesic g) (T : ℝ) :
    ∃ δ > 0, ∀ s ∈ Set.Icc 0 T, ∀ s' ∈ Set.Icc 0 T, |s - s'| < δ →
      F.dist (g s) (g s') = ENNReal.ofReal |s - s'| := by
  choose ε hε H using hg
  obtain ⟨δ, hδ, hcov⟩ := lebesgue_number_lemma_of_metric (s := Set.Icc 0 T)
    (c := fun t : ℝ ↦ Set.Ioo (t - ε t) (t + ε t)) isCompact_Icc (fun t ↦ isOpen_Ioo)
    (fun t _ ↦ Set.mem_iUnion.2 ⟨t, by linarith [hε t], by linarith [hε t]⟩)
  refine ⟨δ, hδ, fun s hs s' _ hss' ↦ ?_⟩
  obtain ⟨t, ht⟩ := hcov s hs
  exact H t s (ht (Metric.mem_ball_self hδ)) s' (ht (by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]; exact hss'))

open Partition in
/-- A closed geodesic of length `L` has energy `L²`. -/
theorem IsClosedGeodesic.energy_eq {γ : C(ParamCircle, M)} {L : ℝ} (h : F.IsClosedGeodesic γ L) :
    F.energy γ = ENNReal.ofReal L ^ 2 := by
  obtain ⟨hL, g, hg, hγ⟩ := h
  obtain ⟨δ, hδ, H⟩ := hg.exists_uniform L
  obtain ⟨N, hN⟩ := exists_nat_gt (L / δ)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hstep : L / N < δ := by
    rw [div_lt_iff₀ hN0]
    rwa [div_lt_iff₀ hδ, mul_comm] at hN
  have key : ∀ j : ℕ, j ≤ N → V (ce F.dist (curve γ)) 0 (j / N) =
      ENNReal.ofReal (L ^ 2 * (j / N)) := by
    intro j
    induction j with
    | zero => intro _; simp [V_self (ce_self F.dist_self' (curve γ) 0)]
    | succ j ih =>
      intro hj
      have h1 : (0 : ℝ) ≤ (j : ℝ) / N := by positivity
      have h2 : ((j + 1 : ℕ) : ℝ) / N = j / N + 1 / N := by push_cast; ring
      have h3 : (0 : ℝ) < 1 / N := by positivity
      have h4 : ((j + 1 : ℕ) : ℝ) / N ≤ 1 := by
        rw [div_le_one hN0]; exact_mod_cast hj
      have h6 : (j : ℝ) / N ≤ ((j + 1 : ℕ) : ℝ) / N := by linarith
      have hs : V (ce F.dist (curve γ)) ((j : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N) =
          ENNReal.ofReal (L ^ 2 * (((j + 1 : ℕ) : ℝ) / N - j / N)) := by
        refine V_small hL h6 fun x y hx hxy hy ↦ ?_
        have hx0 : 0 ≤ x := h1.trans hx
        have e1 : L * (y - x) = |L * x - L * y| := by
          rw [abs_sub_comm, ← mul_sub, abs_of_nonneg (mul_nonneg hL.le (by linarith))]
        have h5 : L * (y - x) ≤ L / N := by
          have : y - x ≤ 1 / N := by linarith
          calc L * (y - x) ≤ L * (1 / N) := mul_le_mul_of_nonneg_left this hL.le
            _ = L / N := by ring
        rw [curve, curve, hγ, hγ, e1]
        refine H _ ⟨by positivity, ?_⟩ _ ⟨mul_nonneg hL.le (hx0.trans hxy), ?_⟩ (by
          rw [← e1]; linarith)
        · exact (mul_le_mul_of_nonneg_left (hxy.trans (hy.trans h4)) hL.le).trans_eq (mul_one L)
        · exact (mul_le_mul_of_nonneg_left (hy.trans h4) hL.le).trans_eq (mul_one L)
      rw [← energy_add F.dist_triangle' (curve γ) h1 h6, ih (by omega), hs,
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg (sq_nonneg L) (by linarith))]
      congr 1; ring
  have := key N le_rfl
  rw [div_self hN0.ne', mul_one] at this
  rw [F.energy_eq_V, this, ENNReal.ofReal_pow hL.le]

/-! ### The loops of a prime closed geodesic -/

/-- The loop `t ↦ c(σ m ℓ t)`, for a continuous curve `c`. -/
def PrimeClosedGeodesic.loop (c : F.PrimeClosedGeodesic) (hc : Continuous c.curve) (m : ℕ)
    (σ : ℤˣ) : C(ParamCircle, M) where
  toFun := Function.Periodic.lift (f := fun t : ℝ ↦ c.curve (((σ : ℤ) : ℝ) * (m * c.length * t)))
    (c := (1 : ℝ)) fun t ↦ by
      have h := c.periodic.int_mul ((σ : ℤ) * m) (((σ : ℤ) : ℝ) * (m * c.length * t))
      change c.curve _ = c.curve _
      rw [← h]
      congr 1
      push_cast
      ring
  continuous_toFun := continuous_coinduced_dom.2 (hc.comp (by fun_prop))

theorem PrimeClosedGeodesic.loop_apply (c : F.PrimeClosedGeodesic) (hc : Continuous c.curve) (m : ℕ)
    (σ : ℤˣ) (t : ℝ) : c.loop hc m σ (t : ParamCircle) =
      c.curve (((σ : ℤ) : ℝ) * (m * c.length * t)) := rfl

theorem PrimeClosedGeodesic.isClosedGeodesic_loop (c : F.PrimeClosedGeodesic)
    (hc : Continuous c.curve) {m : ℕ} (hm : 1 ≤ m) (σ : ℤˣ) :
    F.IsClosedGeodesic (c.loop hc m σ) (m * c.length) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨mul_pos hm' c.length_pos, fun t ↦ c.curve (((σ : ℤ) : ℝ) * t), ?_, fun t ↦ ?_⟩
  · rcases Int.units_eq_one_or σ with rfl | rfl
    · simpa using c.isGeodesic.shift 0
    · simpa using c.isGeodesic.reflect 0
  · rw [c.loop_apply]

theorem PrimeClosedGeodesic.iterate_loop (c : F.PrimeClosedGeodesic) (hc : Continuous c.curve)
    (m d : ℕ) (σ : ℤˣ) : loopIterate m (c.loop hc d σ) = c.loop hc (d * m) σ := by
  ext t
  induction t using QuotientAddGroup.induction_on with
  | H t =>
    change c.loop hc d σ (m • (t : ParamCircle)) = c.loop hc (d * m) σ (t : ParamCircle)
    have : m • (t : ParamCircle) = ((m * t : ℝ) : ParamCircle) := by
      rw [← nsmul_eq_mul]; rfl
    rw [this, c.loop_apply, c.loop_apply]
    congr 1
    push_cast
    ring

/-- The oriented circle of the definitions is the critical orbit of the loop. -/
theorem PrimeClosedGeodesic.circle_loop (c : F.PrimeClosedGeodesic) (hc : Continuous c.curve)
    {m : ℕ} (hm : 1 ≤ m) (σ : ℤˣ) : F.circle (c.loop hc m σ) = F.orbit c m σ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hσ : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  ext δ
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨((σ : ℤ) : ℝ) * (m * c.length * s), fun t ↦ ?_⟩
    rw [hs, c.loop_apply]
    congr 1; ring
  · rintro ⟨s, hs⟩
    refine ⟨((σ : ℤ) : ℝ) * s / (m * c.length), fun t ↦ ?_⟩
    have hne : (m : ℝ) * c.length ≠ 0 := (mul_pos hm' c.length_pos).ne'
    rw [hs, c.loop_apply]
    congr 1
    have e : (m : ℝ) * c.length * (((σ : ℤ) : ℝ) * s / (m * c.length) + t) =
        ((σ : ℤ) : ℝ) * s + m * c.length * t := by
      rw [mul_add, mul_div_cancel₀ _ hne]
    rw [e]
    linear_combination (-s) * hσ

/-- All loops of the circle of a closed geodesic are closed geodesics of the same length. -/
theorem IsClosedGeodesic.of_mem_circle {γ : C(ParamCircle, M)} {L : ℝ} (h : F.IsClosedGeodesic γ L)
    {δ : F.LoopSpace} (hδ : δ ∈ F.circle γ) : F.IsClosedGeodesic δ.1 L := by
  obtain ⟨hL, g, hg, hγ⟩ := h
  obtain ⟨s, hs⟩ := hδ
  refine ⟨hL, fun t ↦ g (L * s + t), hg.shift _, fun t ↦ ?_⟩
  rw [hs, hγ]
  congr 1; ring

/-- A period of the curve of a prime closed geodesic is a multiple of its length. -/
theorem PrimeClosedGeodesic.exists_nat_mul (c : F.PrimeClosedGeodesic) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic c.curve T) : ∃ m : ℕ, 1 ≤ m ∧ T = m * c.length := by
  have h0 := c.length_pos
  let m := ⌊T / c.length⌋₊
  have h1 : (m : ℝ) * c.length ≤ T := by
    have := Nat.floor_le (div_nonneg hT.le h0.le)
    rwa [le_div_iff₀ h0] at this
  have h2 : T < (m + 1) * c.length := by
    have := Nat.lt_floor_add_one (T / c.length)
    rwa [div_lt_iff₀ h0] at this
  have h3 : T = m * c.length := by
    by_contra hne
    have h4 : 0 < T - m * c.length := sub_pos.2 (lt_of_le_of_ne h1 (Ne.symm hne))
    have := c.traversed_once _ h4 (hper.sub_period (c.periodic.nat_mul m))
    linarith
  refine ⟨m, ?_, h3⟩
  rcases Nat.eq_zero_or_pos m with h | h
  · rw [h] at h3; simp at h3; exact absurd h3 hT.ne'
  · exact h

/-- Every closed geodesic lies on one of the circles of the chosen representatives. -/
theorem IsClosedGeodesic.exists_label [T2Space M] (hU : F.UniqueContinuation)
    (hd : F.DistInducesTopology) (r : F.Representatives) {γ : F.LoopSpace} {L : ℝ}
    (h : F.IsClosedGeodesic γ.1 L) : ∃ (S : F.primeImages) (m : ℕ) (σ : ℤˣ), 1 ≤ m ∧
      L = m * (r.geodesic S).length ∧ γ ∈ F.orbit (r.geodesic S) m σ := by
  obtain ⟨hL, g, hg, hγ⟩ := h
  have hper : Function.Periodic g L := by
    intro x
    have h1 := hγ (x / L)
    have h2 := hγ (x / L + 1)
    have h3 : ((x / L + 1 : ℝ) : ParamCircle) = ((x / L : ℝ) : ParamCircle) := by
      rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
    rw [h3, h1] at h2
    have e1 : L * (x / L) = x := by field_simp
    have e2 : L * (x / L + 1) = x + L := by field_simp
    rw [e1, e2] at h2
    exact h2.symm
  obtain ⟨c, rfl, -⟩ := hg.exists_prime hL hper
  let S : F.primeImages := ⟨Set.range c.curve, c, rfl⟩
  have hcont : ∀ γ : ℝ → M, F.IsUnitGeodesic γ → Continuous γ := fun _ h ↦ hd.continuous h
  have hrange : Set.range (r.geodesic S).curve = Set.range c.curve := r.range_eq S
  have hlen := F.length_eq_of_range_eq hU hcont _ _ hrange
  obtain ⟨m, hm1, hm⟩ := c.exists_nat_mul hL hper
  obtain ⟨s, H | H⟩ := F.eq_up_to_phase_of_range_eq hU hcont _ _ hrange
  · refine ⟨S, m, 1, hm1, by rw [hm, hlen], s, fun t ↦ ?_⟩
    rw [hγ, H, hm, hlen]
    simp
  · refine ⟨S, m, -1, hm1, by rw [hm, hlen], s, fun t ↦ ?_⟩
    rw [hγ, H, hm, hlen]
    congr 1
    push_cast
    ring

/-- Different labels have different circles. -/
theorem orbit_injective (r : F.Representatives) {S S' : F.primeImages} {m m' : ℕ} {σ σ' : ℤˣ} (hm : 1 ≤ m) (hm' : 1 ≤ m')
    (hlen : (m : ℝ) * (r.geodesic S).length = m' * (r.geodesic S').length)
    {γ : F.LoopSpace} (h : γ ∈ F.orbit (r.geodesic S) m σ) (h' : γ ∈ F.orbit (r.geodesic S') m' σ') :
    S = S' ∧ m = m' ∧ σ = σ' := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨s', hs'⟩ := h'
  have hrange : ∀ (T : F.primeImages) (p : ℕ) (τ : ℤˣ) (u : ℝ), 1 ≤ p →
      Set.range (fun t : ℝ ↦ (r.geodesic T).curve (u + ((τ : ℤ) : ℝ) * (p * (r.geodesic T).length * t)))
        = T := by
    intro T p τ u hp
    rw [← r.range_eq T]
    have hne : (p : ℝ) * (r.geodesic T).length ≠ 0 :=
      (mul_pos (by exact_mod_cast hp) (r.geodesic T).length_pos).ne'
    have hτ : ((τ : ℤ) : ℝ) * ((τ : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or τ with rfl | rfl <;> simp
    ext x
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨t, rfl⟩
      refine ⟨((τ : ℤ) : ℝ) * (t - u) / (p * (r.geodesic T).length), ?_⟩
      change (r.geodesic T).curve _ = _
      congr 1
      rw [mul_div_cancel₀ _ hne, ← mul_assoc, hτ, one_mul]
      ring
  have hS : S = S' := by
    apply Subtype.ext
    rw [← hrange S m σ s hm, ← hrange S' m' σ' s' hm']
    congr 1
    funext t
    rw [← hs, ← hs']
  subst hS
  have hℓ := (r.geodesic S).length_pos
  have hmm : m = m' := by exact_mod_cast mul_right_cancel₀ hℓ.ne' hlen
  subst hmm
  refine ⟨rfl, rfl, ?_⟩
  by_contra hne
  have hpos : (0 : ℝ) < m * (r.geodesic S).length := mul_pos (by exact_mod_cast hm) hℓ
  have key : ∀ (u u' : ℝ), (∀ t : ℝ, (r.geodesic S).curve (u + m * (r.geodesic S).length * t) =
      (r.geodesic S).curve (u' - m * (r.geodesic S).length * t)) → False := by
    intro u u' H
    refine not_self_reverse F (r.geodesic S).isGeodesic (u + u') fun t ↦ ?_
    have := H ((t - u) / (m * (r.geodesic S).length))
    rw [mul_div_cancel₀ _ hpos.ne'] at this
    rw [show u + (t - u) = t by ring, show u' - (t - u) = u + u' - t by ring] at this
    exact this.symm
  rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or σ' with rfl | rfl
  · exact hne rfl
  · refine key s s' fun t ↦ ?_
    have h1 := hs t
    rw [hs' t] at h1
    simp only [Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, neg_mul] at h1
    rw [← h1, sub_eq_add_neg]
  · refine key s' s fun t ↦ ?_
    have h1 := hs t
    rw [hs' t] at h1
    simp only [Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, neg_mul] at h1
    rw [h1, sub_eq_add_neg]
  · exact hne rfl

/-- The circle of a loop, as the image of the parameter circle, is compact. -/
theorem isCompact_circle {γ : C(ParamCircle, M)} {L : ℝ} (h : F.IsClosedGeodesic γ L) :
    IsCompact (F.circle γ) := by
  have hrot : ∀ s : ParamCircle, F.energy (γ.comp ⟨fun t ↦ s + t, by fun_prop⟩) =
      ENNReal.ofReal L ^ 2 := by
    intro s
    induction s using QuotientAddGroup.induction_on with
    | H s =>
      obtain ⟨hL, g, hg, hγ⟩ := h
      refine IsClosedGeodesic.energy_eq ⟨hL, fun t ↦ g (L * s + t), hg.shift _, fun t ↦ ?_⟩
      change γ ((s + t : ℝ) : ParamCircle) = _
      rw [hγ]
      congr 1; ring
  let R : ParamCircle → F.LoopSpace := fun s ↦ ⟨γ.comp ⟨fun t ↦ s + t, by fun_prop⟩, by
    rw [hrot s]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top⟩
  have hR : Continuous R := by
    refine continuous_induced_rng.2 ?_
    refine Continuous.prodMk ?_ ?_
    · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      change Continuous fun p : ParamCircle × ParamCircle ↦ γ (p.1 + p.2)
      fun_prop
    · have : (fun s ↦ F.energy (R s).1) = fun _ ↦ ENNReal.ofReal L ^ 2 := funext hrot
      change Continuous fun s ↦ F.energy (R s).1
      rw [this]; exact continuous_const
  have himg : F.circle γ = Set.range R := by
    ext δ
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨(s : ParamCircle), Subtype.ext (ContinuousMap.ext fun t ↦ ?_)⟩
      induction t using QuotientAddGroup.induction_on with
      | H t => exact (hs t).symm
    · rintro ⟨s, rfl⟩
      induction s using QuotientAddGroup.induction_on with
      | H s => exact ⟨s, fun t ↦ rfl⟩
  rw [himg]
  exact isCompact_range hR


/-! ### Levels without closed geodesics -/

theorem lengthDeterminedByImage [T2Space M] (hU : F.UniqueContinuation)
    (hd : F.DistInducesTopology) : F.LengthDeterminedByImage :=
  fun c c' h ↦ F.length_eq_of_range_eq hU (fun _ h ↦ hd.continuous h) c c' h

/-- The length of a closed geodesic is not a regular cut. -/
theorem IsClosedGeodesic.not_isRegularCut [T2Space M] (hU : F.UniqueContinuation)
    (hd : F.DistInducesTopology) (r : F.Representatives) {γ : F.LoopSpace} {L : ℝ}
    (h : F.IsClosedGeodesic γ.1 L) : ¬ F.IsRegularCut (ENNReal.ofReal L) := by
  obtain ⟨S, m, σ, hm, hL, -⟩ := h.exists_label hU hd r
  exact fun hreg ↦ hreg.2.2 (r.geodesic S) m hm (by rw [hL])

/-- No closed geodesic with energy in `[κ, β)`: the pair `({energy < β}, {energy ≤ κ})` has no
homology. This is the step from closed to open sublevels. -/
theorem subsingleton_closed_open (hN : F.NoCriticalLevel) (k : Type) [Field k] {κ β : ℝ≥0∞}
    (hκ : 0 < κ) (hβ : κ < β)
    (h : ∀ (γ : F.LoopSpace) (L : ℝ), F.IsClosedGeodesic γ.1 L → κ ≤ F.energy γ.1 →
      ¬ F.energy γ.1 < β) (j : ℕ) :
    Subsingleton (relHomology k
      (fun _ hx ↦ lt_of_le_of_lt hx hβ : F.closedLevel κ ⊆ {γ | F.energy γ.1 < β}) j) := by
  refine subsingleton_open_level F.continuous_energy hβ fun ε hε hεβ ↦ ?_
  obtain ⟨H, h0, h1, hA⟩ := hN κ ε hκ hε (hεβ.trans_le le_top)
    fun γ L hγ hmem ↦ h γ L hγ hmem.1 (lt_of_le_of_lt hmem.2 hεβ)
  exact subsingleton_of_deformation k _ H h0 h1 hA j

/-- Just below a regular cut there are only regular cuts. -/
theorem exists_regular_below (hlen : F.LengthDeterminedByImage) (r : F.Representatives)
    (hconv : ReciprocalSumConverges (F.spectrum r)) {a lo : ℝ≥0∞} (ha : F.IsRegularCut a)
    (hlo : lo < a) : ∃ a', lo < a' ∧ a' < a ∧ 0 < a' ∧ ∀ x ∈ Set.Icc a' a, F.IsRegularCut x := by
  classical
  have hatop : a ≠ ⊤ := ha.2.1.ne
  have ha0 : 0 < a.toReal := ENNReal.toReal_pos ha.1.ne' hatop
  have hae : ENNReal.ofReal a.toReal = a := ENNReal.ofReal_toReal hatop
  have hlotop : lo ≠ ⊤ := hlo.ne_top
  let E := insert 0 (insert lo.toReal (eventsBelow r hconv a.toReal))
  have hE : E.Nonempty := Finset.insert_nonempty _ _
  set c := E.max' hE
  have hc : c < a.toReal := by
    rw [Finset.max'_lt_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact ha0
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact (ENNReal.toReal_lt_toReal hlotop hatop).2 hlo
    · exact (mem_eventsBelow.1 hy).2
  have hc0 : 0 ≤ c := E.le_max' _ (Finset.mem_insert_self _ _)
  have hclo : lo.toReal ≤ c := E.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hpos : 0 < (c + a.toReal) / 2 := by linarith
  refine ⟨ENNReal.ofReal ((c + a.toReal) / 2), ?_, ?_, ENNReal.ofReal_pos.2 hpos, fun x hx ↦ ?_⟩
  · rw [ENNReal.lt_ofReal_iff_toReal_lt hlotop]; linarith
  · rw [ENNReal.ofReal_lt_iff_lt_toReal hpos.le hatop]; linarith
  · have hx0 : 0 < x := lt_of_lt_of_le (ENNReal.ofReal_pos.2 hpos) hx.1
    have hxtop : x ≠ ⊤ := ne_top_of_le_ne_top hatop hx.2
    refine isRegularCut_of_le hlen r hconv (by rwa [hae]) hx0 (by rw [hae]; exact hx.2) fun hxE ↦ ?_
    have h1 : x.toReal ≤ c := E.le_max' _
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxE))
    have h2 := (ENNReal.ofReal_le_iff_le_toReal hxtop).1 hx.1
    linarith

theorem ennreal_sq_lt {x y : ℝ≥0∞} : x ^ 2 < y ^ 2 ↔ x < y :=
  ⟨lt_of_pow_lt_pow_left' 2, fun h ↦ by rw [sq, sq]; exact ENNReal.mul_lt_mul h h⟩

theorem ennreal_sq_le {x y : ℝ≥0∞} : x ^ 2 ≤ y ^ 2 ↔ x ≤ y := by
  rw [← not_lt, ← not_lt, ennreal_sq_lt]

theorem ennreal_sq_inj {x y : ℝ≥0∞} (h : x ^ 2 = y ^ 2) : x = y :=
  le_antisymm (ennreal_sq_le.1 h.le) (ennreal_sq_le.1 h.ge)

theorem sq_mem_Icc {L : ℝ} {a b : ℝ≥0∞} (h1 : a ^ 2 ≤ ENNReal.ofReal L ^ 2)
    (h2 : ENNReal.ofReal L ^ 2 ≤ b ^ 2) : ENNReal.ofReal L ∈ Set.Icc a b :=
  ⟨ennreal_sq_le.1 h1, ennreal_sq_le.1 h2⟩

/-- Between regular cuts without an event the pair of open sublevels has no homology. -/
theorem subsingleton_of_regular [T2Space M] (hU : F.UniqueContinuation)
    (hd : F.DistInducesTopology) (r : F.Representatives)
    (hconv : ReciprocalSumConverges (F.spectrum r)) (hN : F.NoCriticalLevel) (k : Type) [Field k]
    {a b : ℝ≥0∞} (hab : a ≤ b) (h : ∀ x ∈ Set.Icc a b, F.IsRegularCut x) (j : ℕ) :
    Subsingleton (relHomology k (F.sublevel_mono hab) j) := by
  have ha := h a ⟨le_rfl, hab⟩
  obtain ⟨a', -, ha'a, ha'0, hreg⟩ := exists_regular_below (lengthDeterminedByImage hU hd) r hconv ha
    (lo := 0) ha.1
  have hκ : 0 < a' ^ 2 := pos_iff_ne_zero.2 (pow_ne_zero 2 ha'0.ne')
  have hno : ∀ (γ : F.LoopSpace) (L : ℝ), F.IsClosedGeodesic γ.1 L → a' ^ 2 ≤ F.energy γ.1 →
      ¬ F.energy γ.1 < b ^ 2 := by
    intro γ L hγ h1 h2
    rw [hγ.energy_eq] at h1 h2
    obtain ⟨h3, h4⟩ := sq_mem_Icc h1 h2.le
    refine hγ.not_isRegularCut hU hd r ?_
    rcases le_total (ENNReal.ofReal L) a with h5 | h5
    · exact hreg _ ⟨h3, h5⟩
    · exact h _ ⟨h5, h4⟩
  have hsq : ∀ {x y : ℝ≥0∞}, x < y → x ^ 2 < y ^ 2 := fun h ↦ ennreal_sq_lt.2 h
  have h1 := fun j ↦ subsingleton_closed_open hN k hκ (hsq (ha'a.trans_le hab)) hno j
  have h2 := fun j ↦ subsingleton_closed_open hN k hκ (hsq ha'a)
    (fun γ L hγ h1 h2 ↦ hno γ L hγ h1 (h2.trans_le (pow_le_pow_left' hab 2))) j
  have hbij := bijective_of_subsingleton_bot k
    (fun _ hx ↦ lt_of_le_of_lt hx (hsq ha'a) : F.closedLevel (a' ^ 2) ⊆ F.sublevel a)
    (F.sublevel_mono hab) h2 j
  exact @Function.Surjective.subsingleton _ _ _ (h1 j) hbij.2

/-- The local groups depend only on the two sets. -/
theorem edim_local_congr (k : Type) [Field k] {X : Type} [TopologicalSpace X] {A A' O O' : Set X}
    (hA : A = A') (hO : O = O') (j : ℕ) :
    edim k (relHomology k (Set.subset_union_left : A ⊆ A ∪ O) j) =
      edim k (relHomology k (Set.subset_union_left : A' ⊆ A' ∪ O') j) := by
  subst hA hO; rfl

/-- The loop of a representative as a point of the loop space. -/
def PrimeClosedGeodesic.point (c : F.PrimeClosedGeodesic) (hc : Continuous c.curve) (m : ℕ)
    (hm : 1 ≤ m) (σ : ℤˣ) : F.LoopSpace :=
  ⟨c.loop hc m σ, by
    rw [(c.isClosedGeodesic_loop hc hm σ).energy_eq]
    exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top⟩

/-- **The field `splitting`.** -/
theorem splitting_of_oneCriticalLevel [T2Space M] (hU : F.UniqueContinuation)
    (hd : F.DistInducesTopology) (r : F.Representatives)
    (hconv : ReciprocalSumConverges (F.spectrum r)) (k : Type) [Field k] (hN : F.NoCriticalLevel)
    (hO : F.OneCriticalLevel k)
    (hiso : ∀ (γ : F.LoopSpace) (L : ℝ), F.IsClosedGeodesic γ.1 L → F.IsIsolated γ.1)
    (a b : ℝ≥0∞) (hab : a ≤ b) (c : ℝ≥0∞) (hac : a < c) (hcb : c < b)
    (ha : F.IsRegularCut a) (hb : F.IsRegularCut b)
    (hreg : ∀ x ∈ Set.Icc a b, x ≠ c → F.IsRegularCut x) (j : ℕ) :
    edim k (relHomology k (F.sublevel_mono hab) j) =
      ∑' q : {q : F.primeImages × ℕ × ℤˣ //
          1 ≤ q.2.1 ∧ ENNReal.ofReal (q.2.1 * (r.geodesic q.1).length) = c},
        edim k (F.localHomology k (r.geodesic q.1.1) q.1.2.1 q.1.2.2 j) := by
  classical
  have hlen := lengthDeterminedByImage hU hd
  have hcont : ∀ c : F.PrimeClosedGeodesic, Continuous c.curve := fun c ↦ hd.continuous c.isGeodesic
  have hsq : ∀ {x y : ℝ≥0∞}, x < y → x ^ 2 < y ^ 2 := fun h ↦ ennreal_sq_lt.2 h
  have hctop : c ≠ ⊤ := (hcb.trans_le le_top).ne
  let Q : Set (F.primeImages × ℕ × ℤˣ) :=
    {q | 1 ≤ q.2.1 ∧ ENNReal.ofReal (q.2.1 * (r.geodesic q.1).length) = c}
  have hQfin : Q.Finite := by
    refine (((finite_labels r hconv c.toReal).prod (Set.finite_univ (α := ℤˣ))).image
      (Equiv.prodAssoc _ _ _)).subset ?_
    rintro ⟨S, m, σ⟩ ⟨hm, he⟩
    refine ⟨((S, m), σ), ⟨⟨hm, ?_⟩, trivial⟩, rfl⟩
    have h0 : (0 : ℝ) ≤ m * (r.geodesic S).length :=
      mul_nonneg (Nat.cast_nonneg m) (r.geodesic S).length_pos.le
    rw [← he, ENNReal.toReal_ofReal h0]
    exact le_rfl
  rcases Q.eq_empty_or_nonempty with hQ | hQ
  · -- no event at all
    have hcreg : F.IsRegularCut c := by
      have hc0 : 0 < c.toReal := ENNReal.toReal_pos (ha.1.trans hac).ne' hctop
      rw [← ENNReal.ofReal_toReal hctop]
      refine isRegularCut_of_notMem hlen r hc0 ?_
      rintro ⟨S, m, hm, he⟩
      have : (S, m, (1 : ℤˣ)) ∈ Q := ⟨hm, by
        rw [← ENNReal.ofReal_toReal hctop, he]; rfl⟩
      rw [hQ] at this
      exact this
    have hs := subsingleton_of_regular hU hd r hconv hN k hab (fun x hx ↦ by
      rcases eq_or_ne x c with rfl | hxc
      · exact hcreg
      · exact hreg x hx hxc) j
    have he : IsEmpty {q : F.primeImages × ℕ × ℤˣ //
        1 ≤ q.2.1 ∧ ENNReal.ofReal (q.2.1 * (r.geodesic q.1).length) = c} :=
      ⟨fun q ↦ by have : q.1 ∈ Q := q.2; rw [hQ] at this; exact this⟩
    rw [tsum_empty]
    exact edim_eq_zero_of_subsingleton _ _
  · -- levels just below the two cuts
    obtain ⟨a', -, ha'a, ha'0, hrega⟩ := exists_regular_below hlen r hconv ha (lo := 0) ha.1
    obtain ⟨b', hcb', hb'b, -, hregb⟩ := exists_regular_below hlen r hconv hb hcb
    have hκ : 0 < a' ^ 2 := pos_iff_ne_zero.2 (pow_ne_zero 2 ha'0.ne')
    have hκυ : a' ^ 2 < c ^ 2 := hsq (ha'a.trans hac)
    have hυμ : c ^ 2 < b' ^ 2 := hsq hcb'
    have hab' : a < b' := hac.trans hcb'
    have hLc : ∀ (γ : F.LoopSpace) (L : ℝ), F.IsClosedGeodesic γ.1 L →
        F.energy γ.1 ∈ Set.Icc (a' ^ 2) (b ^ 2) → ENNReal.ofReal L = c := by
      intro γ L hγ hmem
      rw [hγ.energy_eq] at hmem
      obtain ⟨h3, h4⟩ := sq_mem_Icc hmem.1 hmem.2
      by_contra hne
      refine hγ.not_isRegularCut hU hd r ?_
      rcases le_total (ENNReal.ofReal L) a with h5 | h5
      · exact hrega _ ⟨h3, h5⟩
      · exact hreg _ ⟨h5, h4⟩ hne
    have hA : F.closedLevel (a' ^ 2) ⊆ F.sublevel a := fun _ hx ↦ lt_of_le_of_lt hx (hsq ha'a)
    have hB : F.closedLevel (b' ^ 2) ⊆ F.sublevel b := fun _ hx ↦ lt_of_le_of_lt hx (hsq hb'b)
    -- from open to closed sublevels
    have e1 := edim_eq_of_bijective _ (bijective_of_subsingleton_bot k hA (F.sublevel_mono hab)
      (fun j ↦ subsingleton_closed_open hN k hκ (hsq ha'a) (fun γ L hγ h1 h2 ↦ by
        have := hLc γ L hγ ⟨h1, (h2.trans_le (pow_le_pow_left' hab 2)).le⟩
        rw [hγ.energy_eq, this] at h2
        exact lt_asymm h2 (hsq hac)) j) j)
    have e2 := edim_eq_of_bijective _ (bijective_of_subsingleton_top k
      (F.closedLevel_mono (hκυ.trans hυμ).le) hB
      (fun j ↦ subsingleton_closed_open hN k (hκ.trans (hκυ.trans hυμ)) (hsq hb'b)
        (fun γ L hγ h1 h2 ↦ by
          have := hLc γ L hγ ⟨(hκυ.trans hυμ).le.trans h1, h2.le⟩
          rw [hγ.energy_eq, this] at h1
          exact not_le.2 hυμ h1) j) j)
    -- the critical circles
    let orb : F.primeImages × ℕ × ℤˣ → Set F.LoopSpace := fun q ↦ F.orbit (r.geodesic q.1) q.2.1 q.2.2
    have hpt : ∀ q ∈ Q, ∃ (γ : F.LoopSpace) (L : ℝ), F.IsClosedGeodesic γ.1 L ∧
        F.energy γ.1 = c ^ 2 ∧ F.circle γ.1 = orb q ∧ γ ∈ orb q := by
      rintro ⟨S, m, σ⟩ ⟨hm, he⟩
      have hg := (r.geodesic S).isClosedGeodesic_loop (hcont _) hm σ
      have hcirc := (r.geodesic S).circle_loop (hcont _) hm σ
      refine ⟨(r.geodesic S).point (hcont _) m hm σ, _, hg, ?_, hcirc, ?_⟩
      · exact hg.energy_eq.trans (congrArg (· ^ 2) he)
      · change _ ∈ F.orbit (r.geodesic S) m σ
        rw [← hcirc]
        exact ⟨0, fun t ↦ by rw [zero_add]; rfl⟩
    have hinj : Set.InjOn orb Q := by
      rintro ⟨S, m, σ⟩ hq ⟨S', m', σ'⟩ hq' heq
      obtain ⟨γ, -, -, -, -, hmem⟩ := hpt _ hq
      have hpos : ∀ (T : F.primeImages) (p : ℕ), (0 : ℝ) ≤ p * (r.geodesic T).length := fun T p ↦
        mul_nonneg (Nat.cast_nonneg p) (r.geodesic T).length_pos.le
      have h1 := (ENNReal.ofReal_eq_ofReal_iff (hpos _ _) (hpos _ _)).1 (hq.2.trans hq'.2.symm)
      obtain ⟨rfl, rfl, rfl⟩ := orbit_injective r hq.1 hq'.1 h1 hmem (heq ▸ hmem)
      rfl
    have key := hO hiso (a' ^ 2) (c ^ 2) (b' ^ 2) hκυ hυμ hκ
      (ENNReal.pow_lt_top (hb'b.trans_le le_top))
      (fun γ L hγ hmem ↦ by
        rw [hγ.energy_eq, hLc γ L hγ ⟨hmem.1, hmem.2.trans (pow_le_pow_left' hb'b.le 2)⟩])
      (hQfin.toFinset.image orb) (by simpa using hQ)
      (fun O hO ↦ by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hO
        obtain ⟨γ, L, h1, h2, h3, -⟩ := hpt q (hQfin.mem_toFinset.1 hq)
        exact ⟨γ, L, h1, h2, h3⟩)
      (fun γ L hγ he ↦ by
        obtain ⟨S, m, σ, hm, hL, hmem⟩ := hγ.exists_label hU hd r
        refine ⟨orb (S, m, σ), Finset.mem_image_of_mem _ (hQfin.mem_toFinset.2 ⟨hm, ?_⟩), hmem⟩
        rw [hγ.energy_eq, hL] at he
        exact ennreal_sq_inj he) j
    rw [Finset.sum_image (fun q hq q' hq' h ↦ hinj (hQfin.mem_toFinset.1 hq)
      (hQfin.mem_toFinset.1 hq') h)] at key
    refine (e1.symm.trans e2.symm).trans (key.symm.trans ?_)
    let f : F.primeImages × ℕ × ℤˣ → ℕ∞ :=
      fun q ↦ edim k (F.localHomology k (r.geodesic q.1) q.2.1 q.2.2 j)
    calc _ = ∑ q ∈ hQfin.toFinset, f q := Finset.sum_congr rfl fun q hq ↦ by
          have hq' := hQfin.mem_toFinset.1 hq
          refine edim_local_congr k ?_ rfl j
          rw [hq'.2]; rfl
      _ = ∑' q : (↑hQfin.toFinset : Set (F.primeImages × ℕ × ℤˣ)), f q :=
          (Finset.tsum_subtype' _ f).symm
      _ = ∑' q : Q, f q := tsum_congr_set_coe f hQfin.coe_toFinset
      _ = _ := rfl

/-! ### Isolated circles -/

/-- When the reciprocal sum converges, the circles of the representatives are isolated. -/
theorem isIsolated_loop [T2Space M] (hU : F.UniqueContinuation) (hd : F.DistInducesTopology)
    (r : F.Representatives) (hconv : ReciprocalSumConverges (F.spectrum r)) (S : F.primeImages)
    (hc : Continuous (r.geodesic S).curve) {m : ℕ} (hm : 1 ≤ m) (σ : ℤˣ) :
    F.IsIsolated ((r.geodesic S).loop hc m σ) := by
  classical
  have : T2Space F.LoopSpace := T2Space.of_injective_continuous Subtype.val_injective F.continuous_val
  have hcont : ∀ c : F.PrimeClosedGeodesic, Continuous c.curve := fun c ↦ hd.continuous c.isGeodesic
  set L : ℝ := m * (r.geodesic S).length
  have hL0 : 0 < L := mul_pos (by exact_mod_cast hm) (r.geodesic S).length_pos
  have hcirc := (r.geodesic S).circle_loop hc hm σ
  let T : Set (F.primeImages × ℕ × ℤˣ) :=
    {q | 1 ≤ q.2.1 ∧ q.2.1 * (r.geodesic q.1).length ≤ L + 1 ∧ q ≠ (S, m, σ)}
  have hT : T.Finite := by
    refine (((finite_labels r hconv (L + 1)).prod (Set.finite_univ (α := ℤˣ))).image
      (Equiv.prodAssoc _ _ _)).subset ?_
    rintro ⟨S', m', σ'⟩ ⟨h1, h2, -⟩
    exact ⟨((S', m'), σ'), ⟨⟨h1, h2⟩, trivial⟩, rfl⟩
  have hclosed : IsClosed (⋃ q ∈ T, F.orbit (r.geodesic q.1) q.2.1 q.2.2) := by
    refine hT.isClosed_biUnion fun q hq ↦ ?_
    rw [← (r.geodesic q.1).circle_loop (hcont _) hq.1 q.2.2]
    exact (isCompact_circle ((r.geodesic q.1).isClosedGeodesic_loop (hcont _) hq.1 q.2.2)).isClosed
  refine ⟨{δ | F.energy δ.1 < ENNReal.ofReal (L + 1) ^ 2} ∩
    (⋃ q ∈ T, F.orbit (r.geodesic q.1) q.2.1 q.2.2)ᶜ,
    (isOpen_lt F.continuous_energy continuous_const).inter hclosed.isOpen_compl, ?_, ?_⟩
  · intro δ hδ
    have hg := ((r.geodesic S).isClosedGeodesic_loop hc hm σ).of_mem_circle hδ
    refine ⟨?_, ?_⟩
    · change F.energy δ.1 < _
      rw [hg.energy_eq]
      exact ennreal_sq_lt.2
        ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
    · intro hmem
      obtain ⟨⟨S', m', σ'⟩, hq, hδ'⟩ := Set.mem_iUnion₂.1 hmem
      have hg' := ((r.geodesic S').isClosedGeodesic_loop (hcont _) hq.1 σ').of_mem_circle
        (δ := δ) (by rw [(r.geodesic S').circle_loop (hcont _) hq.1 σ']; exact hδ')
      have he : (m : ℝ) * (r.geodesic S).length = m' * (r.geodesic S').length := by
        have h1 := hg.energy_eq.symm.trans hg'.energy_eq
        exact (ENNReal.ofReal_eq_ofReal_iff hg.1.le hg'.1.le).1
          (ennreal_sq_inj h1)
      rw [hcirc] at hδ
      obtain ⟨rfl, rfl, rfl⟩ := orbit_injective r hm hq.1 he hδ hδ'
      exact hq.2.2 rfl
  · rintro δ ⟨h1, h2⟩ ⟨L', hg⟩
    obtain ⟨S', m', σ', hm', hL', hmem⟩ := hg.exists_label hU hd r
    rw [hcirc]
    by_contra hne
    refine h2 (Set.mem_iUnion₂.2 ⟨(S', m', σ'), ⟨hm', ?_, fun he ↦ hne ?_⟩, hmem⟩)
    · change F.energy δ.1 < _ at h1
      rw [hg.energy_eq, ennreal_sq_lt,
        ENNReal.ofReal_lt_ofReal_iff (by linarith)] at h1
      change (m' : ℝ) * (r.geodesic S').length ≤ _
      rw [← hL']; exact h1.le
    · obtain ⟨rfl, rfl, rfl⟩ : S' = S ∧ m' = m ∧ σ' = σ := by simpa using he
      exact hmem

/-- When the reciprocal sum converges, every closed geodesic lies on an isolated critical orbit. -/
theorem isIsolated_of_converges [T2Space M] (hU : F.UniqueContinuation)
    (hd : F.DistInducesTopology) (r : F.Representatives)
    (hconv : ReciprocalSumConverges (F.spectrum r)) (γ : F.LoopSpace) (L : ℝ)
    (hγ : F.IsClosedGeodesic γ.1 L) : F.IsIsolated γ.1 := by
  obtain ⟨S, m, τ, hm, -, hmem⟩ := hγ.exists_label hU hd r
  have hc : Continuous (r.geodesic S).curve := hd.continuous (r.geodesic S).isGeodesic
  have hcirc := (r.geodesic S).circle_loop hc hm τ
  rw [← hcirc] at hmem
  have e : F.circle γ.1 = F.circle ((r.geodesic S).loop hc m τ) := by
    obtain ⟨s, hs⟩ := hmem
    ext ε
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨s + u, fun t ↦ by rw [hu, hs]; congr 2; ring⟩
    · rintro ⟨u, hu⟩
      exact ⟨u - s, fun t ↦ by rw [hu, hs]; congr 2; ring⟩
  obtain ⟨U, h1, h2, h3⟩ := isIsolated_loop hU hd r hconv S hc hm τ
  exact ⟨U, h1, e ▸ h2, fun δ h4 h5 ↦ e ▸ h3 δ h4 h5⟩

theorem subsingleton_of_edim_eq_zero {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (h : edim k V = 0) : Subsingleton V :=
  rank_zero_iff.1 (Cardinal.toENat_eq_zero.1 h)

theorem finite_of_edim_lt_top {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (h : edim k V < ⊤) : Module.Finite k V :=
  Module.rank_lt_aleph0_iff.1 (Cardinal.toENat_lt_top.1 h)

/-- The loop run backwards. -/
def revLoop {M : Type} [TopologicalSpace M] (γ : C(ParamCircle, M)) : C(ParamCircle, M) :=
  γ.comp ⟨fun t ↦ -t, continuous_neg⟩

theorem revLoop_revLoop {M : Type} [TopologicalSpace M] (γ : C(ParamCircle, M)) :
    revLoop (revLoop γ) = γ :=
  ContinuousMap.ext fun t ↦ congrArg γ (neg_neg t)


/-! ### The index does not depend on the direction -/

open Partition in
theorem energy_revLoop_le (γ : C(ParamCircle, M)) : F.energy (revLoop γ) ≤ F.energy γ := by
  rw [F.energy_eq_V, F.energy_eq_V]
  have h := V_le (c := ce F.dist (curve (revLoop γ))) (a := 0) (b := 1)
    (W := fun y ↦ V (ce F.dist (curve γ)) (1 - y) 1) (fun x y hx hxy hy ↦ by
      have e : ∀ t : ℝ, curve (revLoop γ) t = curve γ (1 - t) := fun t ↦ by
        change γ (-(t : ParamCircle)) = γ ((1 - t : ℝ) : ParamCircle)
        rw [AddCircle.coe_sub, AddCircle.coe_period, zero_sub]
      have h1 : ce F.dist (curve (revLoop γ)) x y = ce F.dist (curve γ) (1 - y) (1 - x) := by
        unfold ce
        rw [e, e, F.dist_comm', show 1 - x - (1 - y) = y - x by ring]
      rw [h1, add_comm]
      exact (add_le_add_left (le_V (c := ce F.dist (curve γ)) (by linarith)) _).trans
        (V_add_le (by linarith) (by linarith)))
  simpa using h

theorem energy_revLoop (γ : C(ParamCircle, M)) : F.energy (revLoop γ) = F.energy γ :=
  le_antisymm (energy_revLoop_le γ) (by
    simpa [revLoop_revLoop] using energy_revLoop_le (F := F) (revLoop γ))

theorem morseIndex_le_revLoop (γ : C(ParamCircle, M)) : F.morseIndex γ ≤ F.morseIndex (revLoop γ) := by
  refine iSup₂_le fun k hk ↦ ?_
  obtain ⟨Φ, hΦ, hneg⟩ := hk
  refine le_iSup₂_of_le k ⟨fun v ↦ revLoop (Φ v), ⟨?_, by rw [hΦ.base]⟩, fun v hv ↦ ?_⟩ le_rfl
  · have h : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × ℝ) ∞
        fun p : EuclideanSpace ℝ (Fin k) × ℝ ↦ (p.1, -p.2) :=
      (contDiff_fst.prodMk contDiff_snd.neg).contMDiff
    exact hΦ.smooth.comp h
  · have h : F.secondVariation (fun v ↦ revLoop (Φ v)) v = F.secondVariation Φ v := by
      unfold secondVariation
      congr 1
      funext s
      rw [energy_revLoop]
    rw [h]; exact hneg v hv

theorem morseIndex_revLoop (γ : C(ParamCircle, M)) : F.morseIndex (revLoop γ) = F.morseIndex γ :=
  le_antisymm (by simpa [revLoop_revLoop] using morseIndex_le_revLoop (F := F) (revLoop γ))
    (morseIndex_le_revLoop γ)

theorem PrimeClosedGeodesic.morseIndex_loop (c : F.PrimeClosedGeodesic) (hc : Continuous c.curve)
    (m : ℕ) (σ : ℤˣ) : F.morseIndex (c.loop hc m σ) = F.morseIndex (c.loop hc m 1) := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  · rfl
  · have h : c.loop hc m (-1) = revLoop (c.loop hc m 1) := by
      ext t
      induction t using QuotientAddGroup.induction_on with
      | H t =>
        change c.loop hc m (-1) (t : ParamCircle) = c.loop hc m 1 ((-t : ℝ) : ParamCircle)
        rw [c.loop_apply, c.loop_apply]
        congr 1
        push_cast
        ring
    rw [h, morseIndex_revLoop]

/-! ### Support and rank of the local groups -/

theorem PrimeClosedGeodesic.edim_localHomology (c : F.PrimeClosedGeodesic) (hc : Continuous c.curve)
    (k : Type) [Field k] {m : ℕ} (hm : 1 ≤ m) (σ : ℤˣ) (j : ℕ) :
    edim k (F.localHomology k c m σ j) = edim k (relHomology k (Set.subset_union_left :
      F.belowLoop (c.loop hc m σ) ⊆ F.belowLoop (c.loop hc m σ) ∪ F.circle (c.loop hc m σ)) j) := by
  refine edim_local_congr k ?_ (c.circle_loop hc hm σ).symm j
  ext δ
  change F.energy δ.1 < ENNReal.ofReal (m * c.length) ^ 2 ↔ F.energy δ.1 < F.energy _
  rw [(c.isClosedGeodesic_loop hc hm σ).energy_eq]

/-- The total rank at the point. -/
def totalRank (n : ℕ) (ρ : C(ParamCircle, M) → ℕ → ℕ∞) (γ : C(ParamCircle, M)) : ℕ∞ :=
  ∑ q ∈ Finset.range (2 * n - 1), ρ γ q

theorem IsPointRank.le_totalRank {k : Type} [Field k] {ρ : C(ParamCircle, M) → ℕ → ℕ∞}
    (hρ : F.IsPointRank k ρ) {γ : C(ParamCircle, M)} {L : ℝ} (hγ : F.IsClosedGeodesic γ L)
    (hi : F.IsIsolated γ) (q : ℕ) : ρ γ q ≤ totalRank n ρ γ := by
  rcases lt_or_ge q (2 * n - 1) with h | h
  · exact Finset.single_le_sum (f := ρ γ) (fun _ _ ↦ zero_le) (Finset.mem_range.2 h)
  · rw [hρ.eq_zero γ L hγ hi q h]; exact zero_le

/-- The groups of a circle of index `I` vanish outside of `[I, I + 2n - 1]`. -/
theorem IsPointRank.edim_eq_zero {k : Type} [Field k] {ρ : C(ParamCircle, M) → ℕ → ℕ∞}
    (hρ : F.IsPointRank k ρ) {γ : C(ParamCircle, M)} {L : ℝ} (hγ : F.IsClosedGeodesic γ L)
    (hi : F.IsIsolated γ) (hn : 1 ≤ n) {I : ℕ} (hI : F.morseIndex γ = I) {q : ℕ}
    (hq : ¬ (I ≤ q ∧ q ≤ I + (2 * n - 1))) :
    edim k (relHomology k (Set.subset_union_left :
      F.belowLoop γ ⊆ F.belowLoop γ ∪ F.circle γ) q) = 0 := by
  have h := hρ.circle_le γ L I hγ hi hI q
  rw [Finset.sum_eq_zero, mul_zero] at h
  · exact le_antisymm h zero_le
  · intro i hi'
    have := Finset.mem_range.1 hi'
    split_ifs with h'
    · exact hρ.eq_zero γ L hγ hi _ (by omega)
    · rfl

theorem IsPointRank.edim_le {k : Type} [Field k] {ρ : C(ParamCircle, M) → ℕ → ℕ∞}
    (hρ : F.IsPointRank k ρ) {γ : C(ParamCircle, M)} {L : ℝ} (hγ : F.IsClosedGeodesic γ L)
    (hi : F.IsIsolated γ) {I : ℕ} (hI : F.morseIndex γ = I) (q : ℕ) :
    edim k (relHomology k (Set.subset_union_left :
      F.belowLoop γ ⊆ F.belowLoop γ ∪ F.circle γ) q) ≤
        2 * (totalRank n ρ γ + totalRank n ρ γ) := by
  refine (hρ.circle_le γ L I hγ hi hI q).trans ?_
  gcongr
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  refine add_le_add ?_ ?_ <;> split_ifs
  · exact hρ.le_totalRank hγ hi _
  · exact zero_le
  · exact hρ.le_totalRank hγ hi _
  · exact zero_le

/-- Over the iterates of one closed geodesic the total rank at the point takes finitely many
values: the nullity of `γ^m` is that of `γ^d`, for the least common multiple `d` of the orders of
those roots of unity in the support of `N` which count for `m`. -/
theorem exists_totalRank_le {k : Type} [Field k] {ρ : C(ParamCircle, M) → ℕ → ℕ∞}
    (hρ : F.IsPointRank k ρ) (hN : F.NullityOfIterates) (c : F.PrimeClosedGeodesic)
    (hc : Continuous c.curve) (σ : ℤˣ) (hiso : ∀ m, 1 ≤ m → F.IsIsolated (c.loop hc m σ)) :
    ∃ u : ℕ, ∀ m, 1 ≤ m → totalRank n ρ (c.loop hc m σ) ≤ u := by
  classical
  obtain ⟨N, hfin, hnull⟩ := hN _ _ (c.isClosedGeodesic_loop hc le_rfl σ)
  have hit : ∀ m, loopIterate m (c.loop hc 1 σ) = c.loop hc m σ := fun m ↦ by
    rw [c.iterate_loop, one_mul]
  simp only [hit] at hnull
  let D : Finset ℕ := (hfin.toFinset.powerset.image fun T ↦ T.lcm orderOf).filter (1 ≤ ·)
  have hU : ∑ d ∈ D, totalRank n ρ (c.loop hc d σ) < ⊤ := by
    refine WithTop.sum_lt_top.2 fun d hd ↦ WithTop.sum_lt_top.2 fun q _ ↦ ?_
    have hd1 := (Finset.mem_filter.1 hd).2
    exact hρ.finite _ _ (c.isClosedGeodesic_loop hc hd1 σ) (hiso d hd1) q
  obtain ⟨u, hu⟩ := ENat.ne_top_iff_exists.1 hU.ne
  refine ⟨u, fun m hm ↦ ?_⟩
  let T := hfin.toFinset.filter fun z ↦ z ^ m = 1
  let d := T.lcm orderOf
  have hdm : d ∣ m := Finset.lcm_dvd fun z hz ↦
    orderOf_dvd_of_pow_eq_one (Finset.mem_filter.1 hz).2
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdm hm
  have hdD : d ∈ D := Finset.mem_filter.2 ⟨Finset.mem_image.2
    ⟨T, Finset.mem_powerset.2 (Finset.filter_subset _ _), rfl⟩, hd1⟩
  have hmd : loopIterate (m / d) (c.loop hc d σ) = c.loop hc m σ := by
    rw [c.iterate_loop, Nat.mul_div_cancel' hdm]
  have hnul : F.nullity (c.loop hc d σ) = F.nullity (c.loop hc m σ) := by
    rw [hnull d hd1, hnull m hm]
    refine Finset.sum_subset (fun z hz ↦ ?_) fun z hz hz' ↦ ?_
    · rw [Polynomial.mem_nthRootsFinset hd1] at hz
      rw [Polynomial.mem_nthRootsFinset hm]
      obtain ⟨e, he⟩ := hdm
      rw [he, pow_mul, hz, one_pow]
    · rw [Polynomial.mem_nthRootsFinset hm] at hz
      rw [Polynomial.mem_nthRootsFinset hd1] at hz'
      by_contra hne
      have hzN : N z ≠ 0 := fun h ↦ hne (by rw [h]; rfl)
      have hzT : z ∈ T := Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hzN, hz⟩
      exact hz' (orderOf_dvd_iff_pow_eq_one.1 (Finset.dvd_lcm hzT))
  have heq : totalRank n ρ (c.loop hc m σ) = totalRank n ρ (c.loop hc d σ) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have := hρ.iterate _ _ (m / d) (c.isClosedGeodesic_loop hc hd1 σ)
      (Nat.div_pos (Nat.le_of_dvd hm hdm) hd1) (hiso d hd1) (by rw [hmd]; exact hiso m hm)
      (by rw [hmd]; exact hnul) q
    rw [hmd] at this
    exact this.symm
  rw [heq, hu]
  exact Finset.single_le_sum (f := fun d ↦ totalRank n ρ (c.loop hc d σ)) (fun _ _ ↦ zero_le) hdD

/-! ### Finite homology at a regular cut -/

/-- The dimension of `H_j(X_x, M)` at a regular cut is at most the total local rank of the labels
below the cut. The proof is that of `edim_levelHomology_le`, from three fields only. -/
theorem edim_levelHomology_le_of {k : Type} [Field k] (hlen : F.LengthDeterminedByImage)
    (r : F.Representatives) (hconv : ReciprocalSumConverges (F.spectrum r))
    (small : ∃ a₀ > 0, ∀ a (ha : 0 < a), a ≤ a₀ → ∀ j, Subsingleton (F.levelHomology k ha j))
    (constant : ∀ a b (ha : 0 < a) (hab : a ≤ b), (∀ x ∈ Set.Icc a b, F.IsRegularCut x) →
      ∀ j, Function.Bijective (F.levelMap k ha hab j))
    (splitting : ∀ a b (hab : a ≤ b) (c : ℝ≥0∞), a < c → c < b → F.IsRegularCut a →
      F.IsRegularCut b → (∀ x ∈ Set.Icc a b, x ≠ c → F.IsRegularCut x) →
      ∀ j, edim k (relHomology k (F.sublevel_mono hab) j) =
        ∑' q : {q : F.primeImages × ℕ × ℤˣ //
            1 ≤ q.2.1 ∧ ENNReal.ofReal (q.2.1 * (r.geodesic q.1).length) = c},
          edim k (F.localHomology k (r.geodesic q.1.1) q.1.2.1 q.1.2.2 j))
    (j : ℕ) (N : ℕ) :
    ∀ (x : ℝ) (hx : F.IsRegularCut (ENNReal.ofReal x)), (eventsBelow r hconv x).card = N →
      edim k (F.levelHomology k hx.1 j) ≤ ∑ q ∈ labelsBelow r hconv x, labelRank k r q.1 q.2 j := by
  classical
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro x hx hN
  have hx0 : 0 < x := ENNReal.ofReal_pos.1 hx.1
  rcases (eventsBelow r hconv x).eq_empty_or_nonempty with hE | hE
  · obtain ⟨a₀, ha₀, hsmall⟩ := small
    have hb : 0 < min a₀ (ENNReal.ofReal x) := lt_min ha₀ hx.1
    have hsub := hsmall _ hb (min_le_left _ _) j
    have hbij := constant _ (ENNReal.ofReal x) hb (min_le_right _ _)
      (fun z hz ↦ isRegularCut_of_le hlen r hconv hx (hb.trans_le hz.1) hz.2 (by simp [hE])) j
    have h0 := edim_mono_of_surjective _ hbij.2
    rw [@edim_eq_zero_of_subsingleton k _ _ _ _ hsub] at h0
    exact h0.trans zero_le
  · -- the last event `c` and a cut `a` just below it
    set c := (eventsBelow r hconv x).max' hE
    have hcE : c ∈ eventsBelow r hconv x := Finset.max'_mem _ hE
    obtain ⟨hcev, hcx⟩ := mem_eventsBelow.1 hcE
    have hc0 : 0 < c := by
      obtain ⟨S, m, hm, he⟩ := hcev
      rw [he]
      exact mul_pos (by exact_mod_cast hm) ((F.spectrum r).pos S)
    obtain ⟨c', hc'0, hc'c, hc'⟩ : ∃ c', 0 ≤ c' ∧ c' < c ∧
        ∀ y ∈ eventsBelow r hconv x, y ≠ c → y ≤ c' := by
      let E' := insert 0 ((eventsBelow r hconv x).erase c)
      have hE' : E'.Nonempty := Finset.insert_nonempty _ _
      refine ⟨E'.max' hE', E'.le_max' _ (Finset.mem_insert_self _ _), ?_, fun y hy hyc ↦
        E'.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hyc, hy⟩))⟩
      rw [Finset.max'_lt_iff]
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hc0
      · obtain ⟨hyc, hyE⟩ := Finset.mem_erase.1 hy
        exact lt_of_le_of_ne (Finset.le_max' _ _ hyE) hyc
    set a := (c + c') / 2 with hadef
    have ha0 : 0 < a := by linarith
    have hac : a < c := by linarith
    have hc'a : c' < a := by linarith
    have hax : a ≤ x := (hac.trans hcx).le
    have hareg : F.IsRegularCut (ENNReal.ofReal a) := by
      refine isRegularCut_of_notMem hlen r ha0 fun hev ↦ ?_
      exact absurd (hc' a (mem_eventsBelow.2 ⟨hev, hac.trans hcx⟩) hac.ne) (not_le.2 hc'a)
    have hcard : (eventsBelow r hconv a).card < N := by
      rw [← hN]
      refine Finset.card_lt_card ⟨fun y hy ↦ ?_, fun hsub ↦ ?_⟩
      · obtain ⟨h1, h2⟩ := mem_eventsBelow.1 hy
        exact mem_eventsBelow.2 ⟨h1, h2.trans_le hax⟩
      · exact lt_asymm hac (mem_eventsBelow.1 (hsub hcE)).2
    have hab : ENNReal.ofReal a ≤ ENNReal.ofReal x := ENNReal.ofReal_le_ofReal hax
    have hsplit := splitting (ENNReal.ofReal a) (ENNReal.ofReal x) hab (ENNReal.ofReal c)
      ((ENNReal.ofReal_lt_ofReal_iff hc0).2 hac) ((ENNReal.ofReal_lt_ofReal_iff hx0).2 hcx)
      hareg hx (fun z hz hzc ↦ by
        have hztop : z ≠ ⊤ := (hz.2.trans_lt ENNReal.ofReal_lt_top).ne
        refine isRegularCut_of_le hlen r hconv hx (hareg.1.trans_le hz.1) hz.2 fun hzE ↦ ?_
        have h1 : z.toReal ≤ c' := hc' _ hzE fun h ↦
          hzc (by rw [← h, ENNReal.ofReal_toReal hztop])
        have h2 : a ≤ z.toReal := (ENNReal.ofReal_le_iff_le_toReal hztop).1 hz.1
        linarith) j
    rw [tsum_event_eq k r hconv hc0 j] at hsplit
    have htri := edim_triple_le k (F.constantLoops_subset hareg.1) (F.sublevel_mono hab) j
    rw [hsplit] at htri
    refine htri.trans ((add_le_add_left (ih _ hcard a hareg rfl) _).trans ?_)
    have hdisj : Disjoint (labelsBelow r hconv a) (labelsAt r hconv c) := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      have h3 := (mem_labelsBelow.1 h1).2
      rw [(mem_labelsAt.1 h2).2] at h3
      exact lt_asymm hac h3
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_le_sum_of_subset fun q hq ↦ ?_
    rcases Finset.mem_union.1 hq with h | h
    · obtain ⟨h1, h2⟩ := mem_labelsBelow.1 h
      exact mem_labelsBelow.2 ⟨h1, h2.trans_le hax⟩
    · obtain ⟨h1, h2⟩ := mem_labelsAt.1 h
      exact mem_labelsBelow.2 ⟨h1, h2 ▸ hcx⟩

/-- **The field `finite`**, from the other fields. -/
theorem finite_of_local {k : Type} [Field k] (hlen : F.LengthDeterminedByImage)
    (r : F.Representatives) (hconv : ReciprocalSumConverges (F.spectrum r))
    (small : ∃ a₀ > 0, ∀ a (ha : 0 < a), a ≤ a₀ → ∀ j, Subsingleton (F.levelHomology k ha j))
    (constant : ∀ a b (ha : 0 < a) (hab : a ≤ b), (∀ x ∈ Set.Icc a b, F.IsRegularCut x) →
      ∀ j, Function.Bijective (F.levelMap k ha hab j))
    (splitting : ∀ a b (hab : a ≤ b) (c : ℝ≥0∞), a < c → c < b → F.IsRegularCut a →
      F.IsRegularCut b → (∀ x ∈ Set.Icc a b, x ≠ c → F.IsRegularCut x) →
      ∀ j, edim k (relHomology k (F.sublevel_mono hab) j) =
        ∑' q : {q : F.primeImages × ℕ × ℤˣ //
            1 ≤ q.2.1 ∧ ENNReal.ofReal (q.2.1 * (r.geodesic q.1).length) = c},
          edim k (F.localHomology k (r.geodesic q.1.1) q.1.2.1 q.1.2.2 j))
    (I : F.primeImages → ℕ → ℕ) (w : ℕ)
    (hsupp : ∀ S m σ j, 1 ≤ m → ¬ (I S m ≤ j ∧ j ≤ I S m + w) →
      Subsingleton (F.localHomology k (r.geodesic S) m σ j))
    (hrank : ∀ S : F.primeImages, ∃ R : ℕ, ∀ m σ, 1 ≤ m →
      ∑' j, edim k (F.localHomology k (r.geodesic S) m σ j) ≤ R)
    (a : ℝ≥0∞) (ha : F.IsRegularCut a) :
    (∀ j, Module.Finite k (F.levelHomology k ha.1 j)) ∧
      ∃ J : ℕ, ∀ j > J, Subsingleton (F.levelHomology k ha.1 j) := by
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, a = ENNReal.ofReal x :=
    ⟨a.toReal, (ENNReal.ofReal_toReal ha.2.1.ne).symm⟩
  have hle := fun j ↦ edim_levelHomology_le_of hlen r hconv small constant splitting j _ x ha rfl
  refine ⟨fun j ↦ finite_of_edim_lt_top (k := k) ((hle j).trans_lt ?_), ?_⟩
  · refine WithTop.sum_lt_top.2 fun q hq ↦ WithTop.sum_lt_top.2 fun σ _ ↦ ?_
    obtain ⟨R, hR⟩ := hrank q.1
    exact ((enat_le_tsum _ j).trans (hR q.2 σ (mem_labelsBelow.1 hq).1)).trans_lt
      (ENat.natCast_lt_top R)
  · refine ⟨(labelsBelow r hconv x).sup fun q ↦ I q.1 q.2 + w, fun j hj ↦ ?_⟩
    refine subsingleton_of_edim_eq_zero (k := k) (le_antisymm ((hle j).trans_eq ?_) zero_le)
    refine Finset.sum_eq_zero fun q hq ↦ Finset.sum_eq_zero fun σ _ ↦ ?_
    have h1 : I q.1 q.2 + w < j :=
      (Finset.le_sup (f := fun q : F.primeImages × ℕ ↦ I q.1 q.2 + w) hq).trans_lt hj
    have := hsupp q.1 q.2 σ j (mem_labelsBelow.1 hq).1 (fun h ↦ absurd h.2 (not_le.2 h1))
    exact edim_eq_zero_of_subsingleton _ _

/-! ### Proposition 2.1, ordinary part -/

/-- **Proposition 2.1**, ordinary part, from the printed theorems in `Inputs.lean`. -/
theorem geometryAtFiniteCuts_of_inputs [T2Space M] (hn : 2 ≤ n) (hU : F.UniqueContinuation)
    (hd : F.DistInducesTopology) (r : F.Representatives) (hS : F.reciprocalSum r ≠ ⊤)
    (k : Type) [Field k] (hI : F.GeometryInputs k) : F.GeometryAtFiniteCuts r k := by
  classical
  have hconv : ReciprocalSumConverges (F.spectrum r) :=
    not_not.1 (mt (F.reciprocalSum_eq_top_iff r).2 hS)
  have hlen := lengthDeterminedByImage hU hd
  have hc : ∀ S : F.primeImages, Continuous (r.geodesic S).curve :=
    fun S ↦ hd.continuous (r.geodesic S).isGeodesic
  have hgeo : ∀ (S : F.primeImages) (m : ℕ) (σ : ℤˣ), 1 ≤ m →
      F.IsClosedGeodesic ((r.geodesic S).loop (hc S) m σ) (m * (r.geodesic S).length) :=
    fun S m σ hm ↦ (r.geodesic S).isClosedGeodesic_loop (hc S) hm σ
  have hiso : ∀ (S : F.primeImages) (m : ℕ) (σ : ℤˣ), 1 ≤ m →
      F.IsIsolated ((r.geodesic S).loop (hc S) m σ) :=
    fun S m σ hm ↦ isIsolated_loop hU hd r hconv S (hc S) hm σ
  have hit : ∀ (S : F.primeImages) (m : ℕ),
      loopIterate m ((r.geodesic S).loop (hc S) 1 1) = (r.geodesic S).loop (hc S) m 1 :=
    fun S m ↦ by rw [(r.geodesic S).iterate_loop, one_mul]
  -- the index as a natural number, and the mean index
  let I : F.primeImages → ℕ → ℕ := fun S m ↦ (F.morseIndex ((r.geodesic S).loop (hc S) m 1)).toNat
  have hmean : ∀ S : F.primeImages, ∃ α : ℝ, 0 ≤ α ∧
      F.IsMeanIndex ((r.geodesic S).loop (hc S) 1 1) α ∧ ∀ m : ℕ, 1 ≤ m →
        F.morseIndex ((r.geodesic S).loop (hc S) m 1) = (I S m : ℕ∞) ∧
          |(I S m : ℝ) - m * α| ≤ n - 1 := by
    intro S
    obtain ⟨α, h0, h1, h2⟩ := hI.meanIndex _ _ (hgeo S 1 1 le_rfl)
    refine ⟨α, h0, h1, fun m hm ↦ ?_⟩
    obtain ⟨i, hi, hi'⟩ := h2 m hm
    rw [hit] at hi
    have : I S m = i := by change ENat.toNat _ = i; rw [hi]; rfl
    exact ⟨by rw [this]; exact hi, by rw [this]; exact hi'⟩
  choose Δ hΔ0 hΔlim hΔ using hmean
  have hind : ∀ (S : F.primeImages) (m : ℕ) (σ : ℤˣ), 1 ≤ m →
      F.morseIndex ((r.geodesic S).loop (hc S) m σ) = (I S m : ℕ∞) := fun S m σ hm ↦ by
    rw [(r.geodesic S).morseIndex_loop, (hΔ S m hm).1]
  obtain ⟨ρ, hρ⟩ := hI.pointRanks
  obtain ⟨K, hK0, hK⟩ := hI.frequency
  -- the fields
  have hsupp : ∀ S m σ j, 1 ≤ m → ¬ (I S m ≤ j ∧ j ≤ I S m + (2 * n - 1)) →
      Subsingleton (F.localHomology k (r.geodesic S) m σ j) := by
    intro S m σ j hm hj
    refine subsingleton_of_edim_eq_zero (k := k) ?_
    rw [(r.geodesic S).edim_localHomology (hc S) k hm σ j]
    exact hρ.edim_eq_zero (hgeo S m σ hm) (hiso S m σ hm) (by omega) (hind S m σ hm) hj
  have hrank : ∀ S : F.primeImages, ∃ R : ℕ, ∀ m σ, 1 ≤ m →
      ∑' j, edim k (F.localHomology k (r.geodesic S) m σ j) ≤ R := by
    intro S
    choose u hu using fun σ ↦ exists_totalRank_le hρ hI.nullity (r.geodesic S) (hc S) σ
      (fun m hm ↦ hiso S m σ hm)
    refine ⟨∑ σ, 2 * n * (2 * (u σ + u σ)), fun m σ hm ↦ ?_⟩
    rw [tsum_eq_sum (s := Finset.Icc (I S m) (I S m + (2 * n - 1))) fun j hj ↦ by
      have := hsupp S m σ j hm (by simpa using hj)
      exact edim_eq_zero_of_subsingleton _ _]
    have h1 : ∀ j ∈ Finset.Icc (I S m) (I S m + (2 * n - 1)),
        edim k (F.localHomology k (r.geodesic S) m σ j) ≤ ((2 * (u σ + u σ) : ℕ) : ℕ∞) := by
      intro j _
      rw [(r.geodesic S).edim_localHomology (hc S) k hm σ j]
      refine (hρ.edim_le (hgeo S m σ hm) (hiso S m σ hm) (hind S m σ hm) j).trans ?_
      push_cast
      gcongr <;> exact hu σ m hm
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
    have hcard : (Finset.Icc (I S m) (I S m + (2 * n - 1))).card = 2 * n := by
      rw [Nat.card_Icc]; omega
    rw [hcard, nsmul_eq_mul, ← Nat.cast_mul]
    exact Nat.cast_le.2 (Finset.single_le_sum (f := fun σ : ℤˣ ↦ 2 * n * (2 * (u σ + u σ)))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ σ))
  have hsmall : ∃ a₀ > 0, ∀ a (ha : 0 < a), a ≤ a₀ → ∀ j,
      Subsingleton (F.levelHomology k ha j) := by
    obtain ⟨ρ₀, hρ₀, h⟩ := hI.small
    obtain ⟨a₀, h0, h1⟩ := exists_between hρ₀
    refine ⟨a₀, h0, fun a ha haa j ↦ ?_⟩
    obtain ⟨e, he⟩ := h a ha (haa.trans_lt h1)
    exact subsingleton_of_homotopyEquiv k _ e he j
  have hconst : ∀ a b (ha : 0 < a) (hab : a ≤ b), (∀ x ∈ Set.Icc a b, F.IsRegularCut x) →
      ∀ j, Function.Bijective (F.levelMap k ha hab j) := fun a b ha hab hreg j ↦
    bijective_of_subsingleton_top k (F.constantLoops_subset ha) (F.sublevel_mono hab)
      (fun j ↦ subsingleton_of_regular hU hd r hconv hI.noCritical k hab hreg j) j
  have hsplit := splitting_of_oneCriticalLevel hU hd r hconv k hI.noCritical hI.oneCritical
    (isIsolated_of_converges hU hd r hconv)
  refine
    { finite := ?_
      small := hsmall
      constant := hconst
      splitting := hsplit
      index := ?_
      rank_bounded := hrank }
  · exact finite_of_local hlen r hconv hsmall hconst hsplit I (2 * n - 1) hsupp hrank
  · refine ⟨I, fun _ _ ↦ 2 * n - 1, Δ, (n - 1) * K / Real.pi, fun S m _ ↦
      ⟨show 1 ≤ 2 * n - 1 by omega, show 2 * n - 1 ≤ 2 * n by omega⟩,
      hsupp, fun S ↦ ⟨hΔ0 S, ?_⟩, fun S m hm ↦ ?_, fun S m hm ↦ ⟨?_, ?_⟩⟩
    · have h := hK _ _ _ (hgeo S 1 1 le_rfl) (hΔlim S)
      rw [Nat.cast_one, one_mul, div_le_iff₀ (r.geodesic S).length_pos] at h
      exact h
    · exact (hΔ S m hm).2.trans (by linarith)
    · -- the bound by the mean index, for `m` and for `2m`
      have h1 := abs_le.1 (hΔ S m hm).2
      have h2 := abs_le.1 (hΔ S (2 * m) (by omega)).2
      push_cast at h2
      exact abs_le.2 ⟨by linarith [h1.1, h1.2, h2.1, h2.2], by linarith [h1.1, h1.2, h2.1, h2.2]⟩
    · have h := hI.monotone _ _ (hgeo S m 1 hm) 2 (by norm_num)
      rw [(r.geodesic S).iterate_loop, mul_comm m 2, (hΔ S m hm).1,
        (hΔ S (2 * m) (by omega)).1] at h
      exact_mod_cast h

end FinslerMetric

/-- **Proposition 2.1**, ordinary part, in the form of `Local.lean`, from the printed theorems. -/
theorem proposition_2_1_of_printed (hP : PrintedGeometry) {n : ℕ} {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M) (hn : 2 ≤ n) (hU : F.UniqueContinuation)
    (hd : F.DistInducesTopology) (r : F.Representatives) (hS : F.reciprocalSum r ≠ ⊤) (k : Type)
    [Field k] : F.GeometryAtFiniteCuts r k :=
  FinslerMetric.geometryAtFiniteCuts_of_inputs hn hU hd r hS k (hP n M F k hn)

end RecipLen
