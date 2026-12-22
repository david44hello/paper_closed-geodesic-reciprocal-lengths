-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Cap
public import RecipLen.Lemma31.Inputs

/-!
One rational generator on a closed simply connected manifold means a truncated polynomial ring
`k[x]/(x^(h+1))` whose top degree is the dimension.
-/

@[expose] public section

open scoped BigOperators Manifold ContDiff

noncomputable section

namespace RecipLen

variable {k : Type} [Field k] {X : Type} [TopologicalSpace X]

/-! ### Coboundaries in every degree -/

/-- `z` is a coboundary. In degree `0` this means `z = 0`. -/
def IsCoboundary : {j : ℕ} → Cochain k X j → Prop
  | 0, z => z = 0
  | _ + 1, z => ∃ b, z = coboundary b

theorem isCoboundary_cast {i j : ℕ} (h : i = j) (z : Cochain k X i) :
    IsCoboundary (h ▸ z : Cochain k X j) ↔ IsCoboundary z := by
  subst h; rfl

theorem coboundary_add {j : ℕ} (a b : Cochain k X j) :
    coboundary (a + b) = coboundary a + coboundary b :=
  funext fun σ ↦ by simp [coboundary, mul_add, Finset.sum_add_distrib]

theorem coboundary_smul {j : ℕ} (c : k) (a : Cochain k X j) :
    coboundary (c • a) = c • coboundary a := funext fun σ ↦ by
  simp only [coboundary, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem isCoboundary_zero : ∀ {j : ℕ}, IsCoboundary (0 : Cochain k X j)
  | 0 => rfl
  | _ + 1 => ⟨0, funext fun σ ↦ by simp [coboundary]⟩

theorem isCoboundary_iff_mem {j : ℕ} (z : Cochain ℚ X j) :
    IsCoboundary z ↔ z ∈ Lemma31.bdCochain X j := by
  cases j with
  | zero => exact Iff.rfl
  | succ j => exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, hb.symm⟩, fun ⟨b, hb⟩ ↦ ⟨b, hb.symm⟩⟩

/-! ### The product rule for a cocycle on the right -/

omit [Field k] in
theorem cochain_cast_apply {i j : ℕ} (h : i = j) (c : Cochain k X i) (σ : C(TopSimplex j, X)) :
    (h ▸ c : Cochain k X j) σ = c (σ.comp (simplexMap (Fin.cast (by rw [h])))) := by
  subst h
  exact congrArg c (comp_simplexMap_id σ _ fun _ ↦ rfl).symm

omit [Field k] in
theorem face_congr {i j : ℕ} (c : Cochain k X i) (σ : C(TopSimplex j, X))
    {f g : Fin (i + 1) → Fin (j + 1)} (h : ∀ t, (f t).1 = (g t).1) :
    c (σ.comp (simplexMap f)) = c (σ.comp (simplexMap g)) := by
  rw [show f = g from funext fun t ↦ Fin.ext (h t)]

/-- `δ(b ⌣ x) = δb ⌣ x` for a cocycle `x`. The degrees `(p + 1) + d` and `(p + d) + 1` differ by a
cast. -/
theorem coboundary_cup {p d : ℕ} (b : Cochain k X p) {x : Cochain k X d}
    (hx : coboundary x = 0) :
    coboundary (cup b x) =
      ((by omega : p + 1 + d = p + d + 1) ▸ cup (coboundary b) x : Cochain k X (p + d + 1)) := by
  funext σ
  rw [cochain_cast_apply]
  have h0 := congrFun hx (σ.comp (simplexMap (backMap (show p + (d + 1) = p + d + 1 by omega))))
  simp only [coboundary, comp_simplexMap_comp, Pi.zero_apply] at h0
  rw [Fin.sum_univ_succ] at h0
  simp only [coboundary, cup, comp_simplexMap_comp]
  rw [← Fin.sum_congr' _ (show (p + 1) + (d + 1) = p + d + 2 by omega), Fin.sum_univ_add,
    Fin.sum_univ_castSucc (n := p + 1), add_mul, Finset.sum_mul]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) ?_
  · rw [mul_assoc]
    refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) (face_congr b σ fun t ↦ ?_)
      (face_congr x σ fun t ↦ ?_))
    · simp only [Function.comp, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_cast,
        Fin.val_castAdd]
      split_ifs <;> simp
    · have := i.2
      simp only [Function.comp, Fin.succAbove, Fin.lt_def]
      split_ifs <;> simp_all <;> omega
  · have hB : x (σ.comp (simplexMap (backMap (show p + (d + 1) = p + d + 1 by omega) ∘
        Fin.succAbove 0))) = x (σ.comp (simplexMap (Fin.cast (by omega) ∘
          fun i : Fin (d + 1) ↦ (⟨p + 1 + i.1, by omega⟩ : Fin (p + 1 + d + 1))))) :=
      face_congr x σ fun t ↦ by simp [backMap]; omega
    rw [hB] at h0
    have hF : ∀ j : Fin (d + 1), (-1 : k) ^ ((Fin.natAdd (p + 1) j).cast
          (show (p + 1) + (d + 1) = p + d + 2 by omega) : ℕ) *
        (b (σ.comp (simplexMap (Fin.succAbove ((Fin.natAdd (p + 1) j).cast (by omega)) ∘
            fun i : Fin (p + 1) ↦ (⟨i.1, by omega⟩ : Fin (p + d + 1))))) *
          x (σ.comp (simplexMap (Fin.succAbove ((Fin.natAdd (p + 1) j).cast (by omega)) ∘
            fun i : Fin (d + 1) ↦ (⟨p + i.1, by omega⟩ : Fin (p + d + 1)))))) =
        (-1) ^ p * b (σ.comp (simplexMap fun i : Fin (p + 1) ↦ ⟨i.1, by omega⟩)) *
          ((-1) ^ (j.succ : ℕ) * x (σ.comp (simplexMap
            (backMap (show p + (d + 1) = p + d + 1 by omega) ∘ Fin.succAbove j.succ)))) := by
      intro j
      rw [face_congr b σ (g := fun i : Fin (p + 1) ↦ ⟨i.1, by omega⟩) fun t ↦ ?_,
        face_congr x σ (g := backMap (show p + (d + 1) = p + d + 1 by omega) ∘
          Fin.succAbove j.succ) fun t ↦ ?_]
      · simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ]
        ring
      · simp only [Function.comp, Fin.succAbove, Fin.lt_def, backMap]
        split_ifs <;> simp_all <;> omega
      · have := t.2
        simp only [Function.comp, Fin.succAbove, Fin.lt_def]
        split_ifs <;> simp_all
        omega
    rw [Finset.sum_congr rfl fun j _ ↦ hF j, ← Finset.mul_sum]
    have hL : b (σ.comp (simplexMap ((Fin.cast (by omega) ∘
          fun i : Fin (p + 1 + 1) ↦ (⟨i.1, by omega⟩ : Fin (p + 1 + d + 1))) ∘
          Fin.succAbove (Fin.last (p + 1))))) =
        b (σ.comp (simplexMap fun i : Fin (p + 1) ↦ ⟨i.1, by omega⟩)) :=
      face_congr b σ fun t ↦ by simp
    rw [hL]
    simp only [Fin.val_zero, pow_zero, one_mul] at h0
    rw [eq_neg_of_add_eq_zero_right h0, Fin.val_last]
    ring

/-- The product of a coboundary with a cocycle is a coboundary. -/
theorem IsCoboundary.cup {p d : ℕ} {c : Cochain k X p} (hc : IsCoboundary c) {x : Cochain k X d}
    (hx : coboundary x = 0) : IsCoboundary (RecipLen.cup c x) := by
  cases p with
  | zero =>
    rw [show c = 0 from hc, show RecipLen.cup (0 : Cochain k X 0) x = 0 from
      funext fun σ ↦ by simp [RecipLen.cup]]
    exact isCoboundary_zero
  | succ p =>
    obtain ⟨b, rfl⟩ := hc
    exact (isCoboundary_cast (by omega : p + 1 + d = p + d + 1) _).1 ⟨_, (coboundary_cup b hx).symm⟩

/-- If one power of a cocycle is a coboundary, then so are all higher powers. -/
theorem IsCoboundary.cupPow_mono {d : ℕ} {x : Cochain k X d} (hx : coboundary x = 0) {m h : ℕ}
    (hmh : m ≤ h) (hm : IsCoboundary (cupPow x m)) : IsCoboundary (cupPow x h) := by
  induction h, hmh using Nat.le_induction with
  | base => exact hm
  | succ h _ ih => exact ih.cup hx

/-! ### The truncated polynomial ring -/

variable (k X) in
/-- In positive degrees the cohomology ring of `X` over `k` is `k[x]/(x^(h+1))`, with one generator
`x` of degree `d ≥ 2`, `h ≥ 1`, and its top degree `d h` is `n`: every cocycle of positive degree is
a coboundary or cohomologous to a multiple of a power `x^m` with `m ≤ h`, none of the powers
`1, x, …, x^h` is a coboundary, and every cocycle of degree above `n` (so also `x^(h+1)`) is a
coboundary. If `X` is path connected, then the cocycles of degree `0` are the multiples of `x^0 = 1`
(`cocycle_zero_eq_smul_one`), so that the whole cohomology ring is `k[x]/(x^(h+1))`. -/
def TruncatedPolynomial (n : ℕ) : Prop :=
  ∃ (d h : ℕ) (x : Cochain k X d), 2 ≤ d ∧ 1 ≤ h ∧ d * h = n ∧ coboundary x = 0 ∧
    (∀ (j : ℕ) (z : Cochain k X (j + 1)), coboundary z = 0 → IsCoboundary z ∨
      ∃ (m : ℕ) (e : d * m = j + 1) (b : Cochain k X j) (c : k),
        m ≤ h ∧ z = coboundary b + c • (e ▸ cupPow x m)) ∧
    (∀ m ≤ h, ¬ IsCoboundary (cupPow x m)) ∧
    ∀ j > n, ∀ z : Cochain k X j, coboundary z = 0 → IsCoboundary z

/-- On a path connected space every cocycle of degree `0` is a multiple of `x^0 = 1`. -/
theorem cocycle_zero_eq_smul_one [PathConnectedSpace X] {d : ℕ} (x : Cochain k X d)
    (z : Cochain k X 0) (hz : coboundary z = 0) : ∃ c : k, z = c • cupPow x 0 := by
  have : Subsingleton (TopSimplex 0) :=
    inferInstanceAs (Subsingleton (Convexity.StdSimplex ℝ (Fin 1)))
  have key : ∀ σ τ : C(TopSimplex 0, X), z σ = z τ := by
    intro σ τ
    let v : TopSimplex 0 := default
    let γ : Path (σ v) (τ v) := PathConnectedSpace.somePath _ _
    let e : C(TopSimplex 1, X) := γ.toContinuousMap.comp
      ⟨Convexity.StdSimplex.homeomorphI, Convexity.StdSimplex.homeomorphI.continuous⟩
    have hv : v = Convexity.StdSimplex.single 0 := Subsingleton.elim _ _
    have h1 : e.comp (simplexMap (Fin.succAbove 1)) = σ := by
      ext t
      rw [Subsingleton.elim t v]
      have hs : Convexity.StdSimplex.homeomorphI
          (Convexity.StdSimplex.map (Fin.succAbove (n := 1) 1) v) = 0 := by
        rw [hv, Convexity.StdSimplex.map_single]
        exact Convexity.StdSimplex.homeomorphI_single_zero
      exact (congrArg γ hs).trans γ.source
    have h2 : e.comp (simplexMap (Fin.succAbove 0)) = τ := by
      ext t
      rw [Subsingleton.elim t v]
      have hs : Convexity.StdSimplex.homeomorphI
          (Convexity.StdSimplex.map (Fin.succAbove (n := 1) 0) v) = 1 := by
        rw [hv, Convexity.StdSimplex.map_single]
        exact Convexity.StdSimplex.homeomorphI_single_one
      exact (congrArg γ hs).trans γ.target
    have h : ∑ i : Fin 2, (-1 : k) ^ (i : ℕ) *
        z (e.comp (simplexMap (i := 0) (j := 1) (Fin.succAbove i))) = 0 := congrFun hz e
    rw [Fin.sum_univ_two, h1, h2] at h
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_one_mul] at h
    exact (sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact h)).symm
  refine ⟨z (ContinuousMap.const _ (Classical.arbitrary X)), funext fun σ ↦ ?_⟩
  simpa [cupPow] using key σ _

/-- **[Hatcher, *Algebraic Topology*, Theorem 3.26 with Proposition 3.25 and the universal
coefficient theorem over `ℚ`]**: a closed simply connected `n`-manifold, `n ≥ 1`, is orientable, so
it has a rational cocycle of degree `n` which is not a coboundary. -/
def TopClass : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [SimplyConnectedSpace M],
    1 ≤ n → ∃ z : Cochain ℚ M n, coboundary z = 0 ∧ ¬ IsCoboundary z

/-- For a closed simply connected `n`-manifold with one rational generator the rational cohomology
ring is the truncated polynomial ring `ℚ[x]/(x^(h+1))` with `h |x| = n`. -/
theorem truncated_of_oneGenerator (hV : Lemma31.ClosedManifoldVanishing) (hT : TopClass)
    {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [SimplyConnectedSpace M]
    (hn : 2 ≤ n) (hM : OneGenerator ℚ M) : TruncatedPolynomial ℚ M n := by
  have hvan : ∀ j > n, ∀ z : Cochain ℚ M j, coboundary z = 0 → IsCoboundary z :=
    fun j hj z hz ↦ (isCoboundary_iff_mem z).2 (hV n M j hj z hz)
  obtain ⟨d, x, hd, hx, hgen⟩ := hM
  obtain ⟨z, hz, hz0⟩ := hT n M (by omega)
  obtain ⟨h, hh, hxh⟩ : ∃ h, d * h = n ∧ ¬ IsCoboundary (cupPow x h) := by
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    obtain ⟨b, c, m, ⟨e, hbm⟩ | hb⟩ := hgen j z hz
    · refine ⟨m, e, fun hm ↦ hz0 ?_⟩
      obtain ⟨b', hb'⟩ := (isCoboundary_cast e _).2 hm
      exact ⟨b + c • b', by rw [hbm, hb', coboundary_add, coboundary_smul]⟩
    · exact absurd ⟨b, hb⟩ hz0
  refine ⟨d, h, x, hd, Nat.one_le_iff_ne_zero.2 ?_, hh, hx, fun j z hz ↦ ?_,
    fun m hm hc ↦ hxh (hc.cupPow_mono hx hm), hvan⟩
  · rintro rfl
    omega
  · obtain ⟨b, c, m, ⟨e, hbm⟩ | hb⟩ := hgen j z hz
    · by_cases hm : m ≤ h
      · exact .inr ⟨m, e, b, c, hm, hbm⟩
      · refine .inl (hvan _ ?_ z hz)
        rw [← e, ← hh]
        exact Nat.mul_lt_mul_of_pos_left (not_le.1 hm) (by omega)
    · exact .inl ⟨b, hb⟩

/-- The converse, for every space and every field. -/
theorem TruncatedPolynomial.oneGenerator {n : ℕ} (hX : TruncatedPolynomial k X n) :
    OneGenerator k X := by
  obtain ⟨d, h, x, hd, -, -, hx, hgen, -, -⟩ := hX
  refine ⟨d, x, hd, hx, fun j z hz ↦ ?_⟩
  obtain ⟨b, hb⟩ | ⟨m, e, b, c, -, hbm⟩ := hgen j z hz
  · exact ⟨b, 0, 0, .inr hb⟩
  · exact ⟨b, c, m, .inl ⟨e, hbm⟩⟩

end RecipLen
