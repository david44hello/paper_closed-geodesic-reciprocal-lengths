-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Odd.Real
public import RecipLen.Odd.Ordinary

/-!
The trace of the reversal at one crossing. The equivariant groups split over the oriented circles;
the reversal exchanges the two circles of a label; so its signed count is zero, as an integer.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal
open GeodesicReciprocal

noncomputable section

namespace RecipLen

namespace Odd

/-! ### Linear algebra -/

/-- Let `f` be an involution of `V` which maps each of the independent subspaces `N i` with sum `V`
into the subspace `N (τ i)`, where `τ` exchanges the indices of sign `1` and `-1`. Then the dual of
`V` is the direct sum of a subspace and its image under the dual of `f`. -/
theorem exists_isCompl_dual {k V : Type} [Field k] [AddCommGroup V] [Module k V] {ι : Type}
    (N : ι → Submodule k V) (hind : iSupIndep N) (hsup : iSup N = ⊤) {f : V →ₗ[k] V}
    (hf : ∀ x, f (f x) = x) (τ : ι → ι) (sg : ι → Prop) (hτ : ∀ i, sg (τ i) ↔ ¬ sg i)
    (hN : ∀ i, ∀ x ∈ N i, f x ∈ N (τ i)) :
    ∃ W : Submodule k (Module.Dual k V), IsCompl W (W.map f.dualMap) := by
  let P : Submodule k V := ⨆ i ∈ {i | sg i}, N i
  let Q : Submodule k V := ⨆ i ∈ {i | ¬ sg i}, N i
  have hdisj : Disjoint P Q := hind.disjoint_biSup_biSup
    (Set.disjoint_left.2 fun i (h : sg i) (h' : ¬ sg i) ↦ h' h)
  have htop : P ⊔ Q = ⊤ := by
    rw [eq_top_iff, ← hsup]
    refine iSup_le fun i ↦ ?_
    by_cases hi : sg i
    · exact le_sup_of_le_left (le_iSup₂_of_le (f := fun i (_ : i ∈ {i | sg i}) ↦ N i) i hi le_rfl)
    · exact le_sup_of_le_right
        (le_iSup₂_of_le (f := fun i (_ : i ∈ {i | ¬ sg i}) ↦ N i) i hi le_rfl)
  have hPQ : P ≤ Q.comap f := iSup₂_le fun i (hi : sg i) x hx ↦
    (le_iSup₂_of_le (f := fun i (_ : i ∈ {i | ¬ sg i}) ↦ N i) (τ i)
      (fun h ↦ (hτ i).1 h hi) le_rfl : N (τ i) ≤ Q) (hN i x hx)
  have hQP : Q ≤ P.comap f := iSup₂_le fun i (hi : ¬ sg i) x hx ↦
    (le_iSup₂_of_le (f := fun i (_ : i ∈ {i | sg i}) ↦ N i) (τ i)
      ((hτ i).2 hi) le_rfl : N (τ i) ≤ P) (hN i x hx)
  have hmap : Q.dualAnnihilator.map f.dualMap = P.dualAnnihilator := by
    ext φ
    constructor
    · rintro ⟨ψ, hψ, rfl⟩
      rw [Submodule.mem_dualAnnihilator]
      exact fun x hx ↦ (Submodule.mem_dualAnnihilator ψ).1 hψ _ (hPQ hx)
    · intro hφ
      refine ⟨f.dualMap φ, (Submodule.mem_dualAnnihilator _).2 fun x hx ↦
        (Submodule.mem_dualAnnihilator φ).1 hφ _ (hQP hx), LinearMap.ext fun x ↦ ?_⟩
      exact congrArg φ (hf x)
  refine ⟨Q.dualAnnihilator, ?_⟩
  rw [hmap]
  constructor
  · rw [Submodule.disjoint_def]
    intro φ h1 h2
    refine LinearMap.ext fun x ↦ ?_
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (htop ▸ Submodule.mem_top : x ∈ P ⊔ Q)
    rw [map_add, (Submodule.mem_dualAnnihilator φ).1 h2 y hy,
      (Submodule.mem_dualAnnihilator φ).1 h1 z hz, add_zero, LinearMap.zero_apply]
  · rw [codisjoint_iff, ← Subspace.dualAnnihilator_inf_eq, disjoint_iff.1 hdisj.symm,
      Submodule.dualAnnihilator_bot]

/-- A decomposition `W ⊕ R W` passes along an equivariant isomorphism. -/
theorem exists_isCompl_of_bijective {k V V' : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup V'] [Module k V'] {R : V →ₗ[k] V} {R' : V' →ₗ[k] V'} (e : V →ₗ[k] V')
    (he : Function.Bijective e) (h : ∀ x, R' (e x) = e (R x))
    (hW : ∃ W : Submodule k V, IsCompl W (W.map R)) :
    ∃ W : Submodule k V', IsCompl W (W.map R') := by
  obtain ⟨W, hW⟩ := hW
  refine ⟨W.map e, ?_⟩
  have h1 : (W.map e).map R' = (W.map R).map e := by
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    exact LinearMap.ext h
  rw [h1]
  exact (Submodule.orderIsoMapComapOfBijective e he).isCompl_iff.1 hW

/-- The groups of the pieces inside the group of the whole. -/
theorem Splits.independent {k : Type} [Field k] {X : Type} [TopologicalSpace X] {ι : Type}
    [Fintype ι] {A C : Set X} {P : ι → Set X} {hAP : ∀ i, A ⊆ P i} {hAC : A ⊆ C}
    {hPC : ∀ i, P i ⊆ C} {j : ℕ} (h : Splits k P hAP hAC hPC j) :
    iSupIndep (fun i ↦ LinearMap.range (relHomologyMap k (hAP i) hAC subset_rfl (hPC i) j)) ∧
      ⨆ i, LinearMap.range (relHomologyMap k (hAP i) hAC subset_rfl (hPC i) j) = ⊤ := by
  classical
  constructor
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv h0 i hi
    have hv' : ∀ i, ∃ w : relHomology k (hAP i) j,
        relHomologyMap k (hAP i) hAC subset_rfl (hPC i) j w = if i ∈ s then v i else 0 := by
      intro i
      by_cases hi : i ∈ s
      · obtain ⟨w, hw⟩ := hv i hi
        exact ⟨w, by rw [hw]; simp [hi]⟩
      · exact ⟨0, by simp [hi]⟩
    choose w hw using hv'
    have hsum : ∑ i, relHomologyMap k (hAP i) hAC subset_rfl (hPC i) j (w i) = 0 := by
      simp only [hw]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
      exact h0
    have := hw i
    rw [h.1 w hsum i, map_zero] at this
    simpa [hi] using this.symm
  · refine eq_top_iff.2 fun z _ ↦ ?_
    obtain ⟨v, rfl⟩ := h.2 z
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ⟨v i, rfl⟩

end Odd

namespace FinslerMetric

open RecipLen.Odd

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {F : FinslerMetric n M} {k : Type} [Field k]

/-- **The reversal exchanges the two oriented circles of a label.** -/
theorem rev_smul_mem_orbit {c : F.PrimeClosedGeodesic} {m : ℕ} {σ : ℤˣ} {γ : F.LoopSpace}
    (h : γ ∈ F.orbit c m σ) : rev • γ ∈ F.orbit c m (-σ) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s, fun t ↦ ?_⟩
  have h1 : (rev • γ).1 (t : ParamCircle) = γ.1 ((-t : ℝ) : ParamCircle) := by
    rw [smul_apply, rev_inv, app_rev, AddCircle.coe_neg]
  rw [h1, hs]
  congr 1
  push_cast
  ring

/-- The other orientation of a circle. -/
def flip {r : F.Representatives} {c : ℝ≥0∞} (i : F.CirclesAt r c) : F.CirclesAt r c :=
  ⟨(i.1.1, i.1.2.1, -i.1.2.2), i.2⟩

theorem finite_circlesAt (r : F.Representatives) (hconv : ReciprocalSumConverges (F.spectrum r))
    {c : ℝ} (hc : 0 < c) : Finite (F.CirclesAt r (ENNReal.ofReal c)) := by
  refine Set.Finite.to_subtype (((labelsAt r hconv c).finite_toSet.prod
    (Set.finite_univ (α := ℤˣ))).preimage (f := fun q : F.primeImages × ℕ × ℤˣ ↦
      ((q.1, q.2.1), q.2.2)) (fun _ _ _ _ h ↦ ?_) |>.subset ?_)
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2)
  · rintro ⟨S, m, σ⟩ ⟨h1, h2⟩
    have hpos : (0 : ℝ) ≤ m * (r.geodesic S).length :=
      mul_nonneg (Nat.cast_nonneg m) (r.geodesic S).length_pos.le
    exact ⟨mem_labelsAt.2 ⟨h1, (ENNReal.ofReal_eq_ofReal_iff hpos hc.le).1 h2⟩, trivial⟩

/-- At a crossing the cohomology of the cyclic group is `W ⊕ R W`. -/
theorem exists_isCompl_crossing {p : ℕ} (r : F.Representatives) (hcross : F.CrossingPieces r p k)
    {a b c : Level} (hac : a < c) (hcb : c < b) [Finite (F.CirclesAt r c.1)]
    (ha : F.IsRegularCut a.1) (hb : F.IsRegularCut b.1)
    (hc : ∀ x ∈ Set.Icc a.1 b.1, x ≠ c.1 → F.IsRegularCut x) (j : ℕ) :
    ∃ W : Submodule k ((F.crossPair (hac.trans hcb).le).H (cyc p) k j),
      IsCompl W (W.map ((F.crossPair (hac.trans hcb).le).turn k j (rev_mem_normalizer_cyc p))) := by
  have := Fintype.ofFinite (F.CirclesAt r c.1)
  obtain ⟨hbij, hsplit⟩ := hcross a b c hac.le hcb.le hac hcb ha hb hc j
  obtain ⟨hPC, hsplit⟩ := hsplit
  obtain ⟨hind, hsup⟩ := hsplit.independent
  let P := F.crossPair hcb.le
  have hmap : ∀ {S T : Set F.LoopSpace}, (∀ γ ∈ S, rev • γ ∈ T) →
      Set.MapsTo (Borel.turn (cyc p) rev (rev_mem_normalizer_cyc p)) (Borel.above (cyc p) S)
        (Borel.above (cyc p) T) := by
    rintro S T h _ ⟨e, γ, hγ, rfl⟩
    exact ⟨rev • e, rev • γ, h γ hγ, rfl⟩
  let f := relHomologyMapOf k (Borel.turn (cyc p) rev (rev_mem_normalizer_cyc p))
    (Borel.above_mono (cyc p) P.le) (Borel.above_mono (cyc p) P.le) (hmap (P.invA rev))
    (hmap (P.invB rev)) j
  have hff : ∀ x, f (f x) = x := fun x ↦ by
    have h1 := mapOf_mapOf k (Borel.turn (Y := F.LoopSpace) (cyc p) rev (rev_mem_normalizer_cyc p))
      (Borel.turn (cyc p) rev (rev_mem_normalizer_cyc p)) (Borel.above_mono (cyc p) P.le)
      (Borel.above_mono (cyc p) P.le) (Borel.above_mono (cyc p) P.le) (hmap (P.invA rev))
      (hmap (P.invB rev)) (hmap (P.invA rev)) (hmap (P.invB rev)) j x
    refine h1.trans ?_
    exact LinearMap.congr_fun (relHomologyMapOf_of_eq_id k (Borel.hom_ext (cyc p) fun e y ↦ by
      simp [smul_smul, rev_mul_self]) _ _ _ j) x
  have h1 := exists_isCompl_dual _ hind hsup (f := f) hff flip (fun i ↦ i.1.2.2 = 1)
    (fun i ↦ by
      change -i.1.2.2 = 1 ↔ ¬ i.1.2.2 = 1
      rcases Int.units_eq_one_or i.1.2.2 with h | h <;> rw [h] <;> decide)
    (by
      rintro i _ ⟨x, rfl⟩
      refine ⟨relHomologyMapOf k (Borel.turn (cyc p) rev (rev_mem_normalizer_cyc p)) _ _
        (hmap (P.invA rev)) (hmap fun γ hγ ↦ hγ.imp (P.invA rev γ) rev_smul_mem_orbit) j x, ?_⟩
      exact LinearMap.congr_fun (relHomologyMapOf_square k
        (f := Borel.turn (cyc p) rev (rev_mem_normalizer_cyc p)) (g := ContinuousMap.id _)
        (f' := ContinuousMap.id _) (g' := Borel.turn (cyc p) rev (rev_mem_normalizer_cyc p)) rfl
        _ _ _ _ _ _ (mapsTo_id_of_subset subset_rfl) (mapsTo_id_of_subset (hPC (flip i)))
        (mapsTo_id_of_subset subset_rfl) (mapsTo_id_of_subset (hPC i)) _ _ j) x)
  have h2 : ∃ W : Submodule k (P.H (cyc p) k j),
      IsCompl W (W.map (P.turn k j (rev_mem_normalizer_cyc p))) := by
    have h3 : P.turn k j (rev_mem_normalizer_cyc p) = f.dualMap := by
      unfold InvPair.turn borelTurn
      rw [relCohomologyMapOf_eq]
    rw [h3]
    exact h1
  exact exists_isCompl_of_bijective
    (InvPair.res (P := F.crossPair (hac.trans hcb).le) (P' := P) (cyc p) k j
      (F.sublevel_mono hac.le) subset_rfl)
    ⟨LinearMap.dualMap_injective_of_surjective hbij.2,
      LinearMap.dualMap_surjective_of_injective hbij.1⟩
    (LinearMap.congr_fun (InvPair.turn_res k j _ _ _)) h2

/-- **The trace at one crossing**: the signed count of the reversal on the circle
cohomology of one crossing is zero. -/
theorem sig_crossing {p : ℕ} (hlen : F.LengthDeterminedByImage) (r : F.Representatives)
    (hconv : ReciprocalSumConverges (F.spectrum r)) (K : CyclicData p k F.LoopSpace)
    (hcross : F.CrossingPieces r p k) {a b c : ℝ} (h : Crossing (F.spectrum r) a b c)
    (hf : ∀ j, Module.Finite k
      ((F.crossPair (Level.real_mono h.left.1 h.right.1 h.le)).H circleT k j)) (j : ℕ) :
    sig ((F.crossPair (Level.real_mono h.left.1 h.right.1 h.le)).turn k j
      rev_mem_normalizer_circleT) = 0 := by
  have hc : 0 < c := h.left.1.trans h.lt_event
  have hac : Level.real a h.left.1 < Level.real c hc :=
    (ENNReal.ofReal_lt_ofReal_iff hc).2 h.lt_event
  have hcb : Level.real c hc < Level.real b h.right.1 :=
    (ENNReal.ofReal_lt_ofReal_iff h.right.1).2 h.event_lt
  have hfin : Finite (F.CirclesAt r (Level.real c hc).1) := finite_circlesAt r hconv hc
  let P := F.crossPair (Level.real_mono h.left.1 h.right.1 h.le)
  have hz : ∀ j, sig (P.turn k j (rev_mem_normalizer_cyc p)) = 0 := fun j ↦ by
    obtain ⟨W, hW⟩ := exists_isCompl_crossing r hcross hac hcb (isRegularCut_ofReal hlen r h.left)
      (isRegularCut_ofReal hlen r h.right) (isRegularCut_crossing hlen r h) j
    exact sig_eq_zero_of_swap (InvPair.turn_turn k j _) W hW
  change sig (P.turn k j rev_mem_normalizer_circleT) = 0
  induction j with
  | zero =>
    rw [← hz 0]
    exact sig_congr_of_bijective _ (K.zero_bijective P) (InvPair.turn_restr k 0 _ _ _)
  | succ j ih =>
    have h2 := sig_congr_of_bijective
      (R := (P.turn k (j + 1) rev_mem_normalizer_circleT).prodMap
        (-P.turn k j rev_mem_normalizer_circleT))
      (R' := P.turn k (j + 1) (rev_mem_normalizer_cyc p)) _ (K.succ_bijective P j) (by
        refine LinearMap.ext fun x ↦ ?_
        have h3 := LinearMap.congr_fun (InvPair.turn_restr (P := P) k (j + 1)
          (rev_mem_normalizer_cyc p) rev_mem_normalizer_circleT (cyc_le p)) x.1
        have h4 := LinearMap.congr_fun (K.turn_s P j) x.2
        simp only [LinearMap.comp_apply, LinearMap.neg_apply] at h3 h4
        simp only [LinearMap.comp_apply, LinearMap.coprod_apply, LinearMap.prodMap_apply, map_add,
          LinearMap.neg_apply, map_neg, h3, h4])
    have := hf j
    have := hf (j + 1)
    rw [hz, sig_prodMap, sig_neg, ih, neg_zero, add_zero] at h2
    exact h2

end FinslerMetric

end RecipLen
