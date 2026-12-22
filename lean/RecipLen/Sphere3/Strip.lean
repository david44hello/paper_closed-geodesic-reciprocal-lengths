-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Sphere3.Base

/-!
Ordinary cohomology at a cut whose strip meets only finitely many primes: a uniform bound of the
ranks, and the comparison with the whole loop space away from finitely many lines.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal
open GeodesicReciprocal

noncomputable section

namespace RecipLen

/-! ### Exactness in homology -/

section Homology

variable {X : Type} [TopologicalSpace X] (k : Type) [Field k]

theorem relHomology_self_subsingleton {A : Set X} (h : A ⊆ A) (j : ℕ) :
    Subsingleton (relHomology k h j) := by
  have e := relHomology_triple_exact k h h j
  have key : ∀ x : relHomology k h j, x = 0 := by
    intro x
    have h1 : x ∈ LinearMap.range (relHomologyMap k h (h.trans h) subset_rfl h j) :=
      ⟨x, relHomologyMap_id' k h _ _ j x⟩
    rw [e, LinearMap.mem_ker] at h1
    exact (relHomologyMap_id' k h _ _ j x).symm.trans h1
  exact ⟨fun x y ↦ by rw [key x, key y]⟩

theorem subsingleton_of_dual {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (h : Subsingleton (Module.Dual k V)) : Subsingleton V := by
  refine ⟨fun x y ↦ sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k (x - y)).1 fun f ↦ ?_)⟩
  rw [Subsingleton.elim f 0, LinearMap.zero_apply]

theorem edim_le_ker_add {k V W : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (f : V →ₗ[k] W) : edim k V ≤ edim k (LinearMap.ker f) + edim k W := by
  unfold edim
  rw [← map_add]
  apply OrderHomClass.mono Cardinal.toENat
  rw [← LinearMap.rank_range_add_rank_ker f, add_comm]
  gcongr
  exact Submodule.rank_le _

end Homology

namespace FinslerMetric

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {F : FinslerMetric 3 M}

namespace CutData

variable {r : F.Representatives} {C : ReflectionCalculus F.reflectionGroups} (hs : CutData r C)
  {I : F.primeImages → ℕ → ℕ} {Δ : F.primeImages → ℝ} {B : ℝ} {R : F.primeImages → ℕ}

/-- The labels with length in `[a, x)`. -/
def stripLabels (a x : ℝ) : Finset (F.primeImages × ℕ) :=
  open Classical in labelsBelow r hs.hconv x \ labelsBelow r hs.hconv a

theorem mem_stripLabels {a x : ℝ} {q : F.primeImages × ℕ} : q ∈ hs.stripLabels a x ↔
    1 ≤ q.2 ∧ a ≤ q.2 * (r.geodesic q.1).length ∧ q.2 * (r.geodesic q.1).length < x := by
  classical
  unfold stripLabels
  rw [Finset.mem_sdiff, mem_labelsBelow, mem_labelsBelow]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, not_lt.1 fun h ↦ h3 ⟨h1, h⟩, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h3⟩, fun h ↦ absurd h.2 (not_lt.2 h2)⟩

include hs

/-- The homology of a strip is bounded by the local ranks of its labels. -/
theorem edim_strip_le {a : ℝ} (ha : IsRegular (F.spectrum r) a) (i : ℕ) :
    ∀ x, a ≤ x → IsRegular (F.spectrum r) x → ∀ hax : a ≤ x,
      edim (ZMod 2) (relHomology (ZMod 2) (F.sublevel_mono (ENNReal.ofReal_le_ofReal hax)) i) ≤
        ∑ q ∈ hs.stripLabels a x, labelRank (ZMod 2) r q.1 q.2 i := by
  classical
  refine climb _ hs.hconv ha (fun x ↦ ∀ hax : a ≤ x,
      edim (ZMod 2) (relHomology (ZMod 2) (F.sublevel_mono (ENNReal.ofReal_le_ofReal hax)) i) ≤
        ∑ q ∈ hs.stripLabels a x, labelRank (ZMod 2) r q.1 q.2 i) ?_ ?_ ?_
  · intro hax
    have := relHomology_self_subsingleton (ZMod 2)
      (F.sublevel_mono (ENNReal.ofReal_le_ofReal hax)) i
    rw [edim_eq_zero_of_subsingleton]
    exact zero_le
  · intro u v hau huv hreg ih hav
    have hu0 := ha.1.trans_le hau
    have hz : Subsingleton (relHomology (ZMod 2)
        (F.sublevel_mono (ENNReal.ofReal_le_ofReal huv)) i) := by
      have h1 := hs.E_zero_reg hu0 huv hreg i
      have h2 : ∀ (A B : Set F.LoopSpace) (eA : (F.lev u).1 = A) (eB : (F.lev v).1 = B)
          (h : A ⊆ B), Subsingleton (relHomology (ZMod 2) h i) := by
        rintro _ _ rfl rfl h
        exact subsingleton_of_dual h1
      exact h2 _ _ (F.lev_val hu0) (F.lev_val (hu0.trans_le huv)) _
    have htri := edim_triple_le (ZMod 2) (F.sublevel_mono (ENNReal.ofReal_le_ofReal hau))
      (F.sublevel_mono (ENNReal.ofReal_le_ofReal huv)) i
    rw [edim_eq_zero_of_subsingleton (ZMod 2) (relHomology (ZMod 2)
      (F.sublevel_mono (ENNReal.ofReal_le_ofReal huv)) i), add_zero] at htri
    refine (htri.trans (ih hau)).trans (Finset.sum_le_sum_of_subset fun q hq ↦ ?_)
    obtain ⟨h1, h2, h3⟩ := hs.mem_stripLabels.1 hq
    exact hs.mem_stripLabels.2 ⟨h1, h2, h3.trans_le huv⟩
  · intro u c v hau huc hcv _ hreg ih hav
    have hu0 := ha.1.trans_le hau
    have hc0 := hu0.trans huc
    have hv0 := hc0.trans hcv
    have huv := (huc.trans hcv).le
    have hsplit := hs.geom.splitting (ENNReal.ofReal u) (ENNReal.ofReal v)
      (ENNReal.ofReal_le_ofReal huv) (ENNReal.ofReal c)
      ((ENNReal.ofReal_lt_ofReal_iff hc0).2 huc) ((ENNReal.ofReal_lt_ofReal_iff hv0).2 hcv)
      (hs.reg (hreg u ⟨le_rfl, huv⟩ huc.ne)) (hs.reg (hreg v ⟨huv, le_rfl⟩ hcv.ne'))
      (fun z hz hzc ↦ by
        have hztop : z ≠ ⊤ := (hz.2.trans_lt ENNReal.ofReal_lt_top).ne
        rw [← ENNReal.ofReal_toReal hztop]
        refine hs.reg (hreg _ ⟨(ENNReal.ofReal_le_iff_le_toReal hztop).1 hz.1,
          ENNReal.toReal_le_of_le_ofReal hv0.le hz.2⟩ fun h ↦ hzc ?_)
        rw [← h, ENNReal.ofReal_toReal hztop]) i
    rw [tsum_event_eq (ZMod 2) r hs.hconv hc0 i] at hsplit
    have htri := edim_triple_le (ZMod 2) (F.sublevel_mono (ENNReal.ofReal_le_ofReal hau))
      (F.sublevel_mono (ENNReal.ofReal_le_ofReal huv)) i
    rw [hsplit] at htri
    refine htri.trans ((add_le_add_left (ih hau) _).trans ?_)
    have hdisj : Disjoint (hs.stripLabels a u) (labelsAt r hs.hconv c) := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      have h3 := (hs.mem_stripLabels.1 h1).2.2
      have h4 : (q.2 : ℝ) * (r.geodesic q.1).length = c := (mem_labelsAt.1 h2).2
      rw [h4] at h3
      exact lt_asymm huc h3
    rw [← Finset.sum_union hdisj]
    refine Finset.sum_le_sum_of_subset fun q hq ↦ ?_
    rcases Finset.mem_union.1 hq with h | h
    · obtain ⟨h1, h2, h3⟩ := hs.mem_stripLabels.1 h
      exact hs.mem_stripLabels.2 ⟨h1, h2, h3.trans_le huv⟩
    · obtain ⟨h1, h2⟩ := mem_labelsAt.1 h
      have h4 : (q.2 : ℝ) * (r.geodesic q.1).length = c := h2
      exact hs.mem_stripLabels.2 ⟨h1, by rw [h4]; linarith, by rw [h4]; exact hcv⟩

/-- **Comparison at a clean cut**. `H` is a finite set of primes. There are a
radius `b` and a bound `K` such that at every regular cut `a` whose strip `[a - D - 1, a + D + 1]`
meets only labels of `H`: the ordinary ranks at `a` are at most `K`; and for every degree `j` whose
distance from the resonance line `a / χ` and from the lines `β_S a`, `S ∈ H`, exceeds `b`, the
ordinary groups of the whole space relative to `X_a` vanish near `j` when `j` is below the resonance
line, and those of `X_a` relative to `M` vanish near `j` when `j` is above it. -/
theorem comparison (hI : IndexData r I Δ B R) {D Csp χ : ℝ} (hD : 0 ≤ D) (hCsp : 0 ≤ Csp)
    (hχ : 0 < χ)
    (hdeath : ∀ (j : ℕ) (a : ℝ≥0∞) (ha : 0 < a), LinearMap.ker (F.levelMap (ZMod 2) ha le_top j) ≤
      LinearMap.ker (F.levelMap (ZMod 2) ha (le_self_add : a ≤ a + ENNReal.ofReal D) j))
    (hzero : ∀ (j : ℕ) (a : ℝ) (ha : 0 < a), a < χ * j - Csp →
      F.levelMap (ZMod 2) (ENNReal.ofReal_pos.2 ha) le_top j = 0)
    (honto : ∀ (j : ℕ) (a : ℝ) (ha : 0 < a), χ * j + Csp < a →
      Function.Surjective (F.levelMap (ZMod 2) (ENNReal.ofReal_pos.2 ha) le_top j))
    {N : ℕ} (hN : ∀ j, edim (ZMod 2) (F.levelHomology (ZMod 2) ENNReal.zero_lt_top j) ≤ N)
    (H : Finset F.primeImages) : ∃ b K : ℕ, 9 ≤ b ∧ ∀ a, IsRegular (F.spectrum r) a →
      (∀ S (m : ℕ), S ∉ H → 1 ≤ m → D + 1 < |a - m * (r.geodesic S).length|) →
      (∀ j, Module.Finite (ZMod 2) (F.reflectionGroups.E.H (F.base_le a) j) ∧
        Module.finrank (ZMod 2) (F.reflectionGroups.E.H (F.base_le a) j) ≤ K) ∧
      ∀ j : ℕ, (∀ S ∈ H, (b : ℝ) < |(j : ℝ) - Δ S / (r.geodesic S).length * a|) →
        (b : ℝ) < |(j : ℝ) - χ⁻¹ * a| →
        ((j : ℝ) < χ⁻¹ * a → ∀ i, j ≤ i + 5 → i ≤ j + 5 →
          Subsingleton (F.reflectionGroups.E.H (F.lev_le_whole a) i)) ∧
        (χ⁻¹ * a < j → ∀ i, j ≤ i + 5 → i ≤ j + 5 →
          Subsingleton (F.reflectionGroups.E.H (F.base_le a) i)) := by
  classical
  set K₁ : ℕ := ∑ S ∈ H, (⌊(D + 1) / (r.geodesic S).length⌋₊ + 1) * (2 * R S) with hK₁
  refine ⟨⌈30 + B * (D + 1) + Csp / χ⌉₊, K₁ + N, ?_, fun a ha hclean ↦ ?_⟩
  · have h1 : 0 ≤ B * (D + 1) := mul_nonneg hI.bound_nonneg (by linarith)
    have h2 : 0 ≤ Csp / χ := div_nonneg hCsp hχ.le
    refine Nat.cast_le (α := ℝ).1 (le_trans ?_ (Nat.le_ceil _))
    push_cast
    linarith
  set b := ⌈30 + B * (D + 1) + Csp / χ⌉₊ with hb
  have hbR : 30 + B * (D + 1) + Csp / χ ≤ b := Nat.le_ceil _
  have hBD : 0 ≤ B * (D + 1) := mul_nonneg hI.bound_nonneg (by linarith)
  have hCχ : 0 ≤ Csp / χ := div_nonneg hCsp hχ.le
  obtain ⟨â, ⟨hâ1, hâ2⟩, hâ⟩ := exists_isRegular_mem_Ioo _ hs.hconv
    (show 0 ≤ a + D by linarith [ha.1]) (show a + D < a + D + 1 by linarith)
  have haâ : a ≤ â := by linarith
  have ha' : 0 < ENNReal.ofReal a := ENNReal.ofReal_pos.2 ha.1
  -- the labels of the strip belong to `H`
  have hlab : ∀ q ∈ hs.stripLabels a â, q.1 ∈ H := by
    intro q hq
    obtain ⟨h1, h2, h3⟩ := hs.mem_stripLabels.1 hq
    by_contra hqH
    have h4 := hclean q.1 q.2 hqH h1
    rw [abs_sub_comm, abs_of_nonneg (by linarith)] at h4
    linarith
  -- the kernel into the whole space comes from the strip
  have hker : ∀ i, LinearMap.ker (F.levelMap (ZMod 2) ha' le_top i) ≤
      LinearMap.range (tripleConn (ZMod 2) (F.constantLoops_subset ha')
        (F.sublevel_mono (ENNReal.ofReal_le_ofReal haâ)) i) := by
    intro i x hx
    rw [range_tripleConn]
    have h1 := hdeath i _ ha' hx
    have h2 : ENNReal.ofReal a + ENNReal.ofReal D ≤ ENNReal.ofReal â := by
      rw [← ENNReal.ofReal_add ha.1.le hD]
      exact ENNReal.ofReal_le_ofReal hâ1.le
    have h3 := relHomologyMap_comp' (ZMod 2) (F.constantLoops_subset ha')
      (F.constantLoops_subset (ha'.trans_le le_self_add))
      (F.constantLoops_subset (ha'.trans_le (ENNReal.ofReal_le_ofReal haâ))) subset_rfl
      (F.sublevel_mono (le_self_add : ENNReal.ofReal a ≤ ENNReal.ofReal a + ENNReal.ofReal D))
      subset_rfl (F.sublevel_mono h2) i x
    have h4 : relHomologyMap (ZMod 2) (F.constantLoops_subset ha')
      (F.constantLoops_subset (ha'.trans_le le_self_add)) subset_rfl
      (F.sublevel_mono (le_self_add : ENNReal.ofReal a ≤ ENNReal.ofReal a + ENNReal.ofReal D)) i
      x = 0 := h1
    rw [h4, map_zero] at h3
    exact h3.symm
  have hstrip := fun i ↦ hs.edim_strip_le ha i â haâ hâ haâ
  -- the rank of the strip
  have hK : ∀ i, edim (ZMod 2) (relHomology (ZMod 2)
      (F.sublevel_mono (ENNReal.ofReal_le_ofReal haâ)) i) ≤ K₁ := by
    intro i
    refine (hstrip i).trans ?_
    have h1 : ∀ q ∈ hs.stripLabels a â, labelRank (ZMod 2) r q.1 q.2 i ≤ ((2 * R q.1 : ℕ) : ℕ∞) := by
      intro q hq
      have h2 := (hs.mem_stripLabels.1 hq).1
      calc labelRank (ZMod 2) r q.1 q.2 i ≤ ∑ _σ : ℤˣ, (R q.1 : ℕ∞) :=
            Finset.sum_le_sum fun σ _ ↦ (enat_le_tsum _ i).trans (hI.rank q.1 q.2 σ h2)
        _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
          push_cast
          rfl
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Nat.cast_sum]
    have h3 : ∑ q ∈ hs.stripLabels a â, 2 * R q.1 =
        ∑ S ∈ H, ∑ q ∈ hs.stripLabels a â with q.1 = S, 2 * R q.1 :=
      (Finset.sum_fiberwise_of_maps_to hlab _).symm
    rw [h3]
    refine Nat.cast_le.2 (Finset.sum_le_sum fun S _ ↦ ?_)
    have hℓ := (r.geodesic S).length_pos
    rw [Finset.sum_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.1 hq).2], Finset.sum_const,
      smul_eq_mul]
    refine Nat.mul_le_mul_right _ ?_
    -- the multiplicities lie in an interval of bounded length
    have hinj : Set.InjOn Prod.snd
        (((hs.stripLabels a â).filter fun q ↦ q.1 = S : Finset _) : Set (F.primeImages × ℕ)) := by
      intro q hq q' hq' h
      exact Prod.ext (((Finset.mem_filter.1 hq).2).trans (Finset.mem_filter.1 hq').2.symm) h
    rw [← Finset.card_image_of_injOn hinj]
    set m₀ := ⌈a / (r.geodesic S).length⌉₊ with hm₀
    refine (Finset.card_le_card (t := Finset.Icc m₀ (m₀ + ⌊(D + 1) / (r.geodesic S).length⌋₊))
      fun m hm ↦ ?_).trans (by rw [Nat.card_Icc]; omega)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨hq1, rfl⟩ := Finset.mem_filter.1 hq
    obtain ⟨-, h5, h6⟩ := hs.mem_stripLabels.1 hq1
    have h7 : m₀ ≤ q.2 := Nat.ceil_le.2 ((div_le_iff₀ hℓ).2 h5)
    refine Finset.mem_Icc.2 ⟨h7, ?_⟩
    have h8 : a / (r.geodesic q.1).length ≤ m₀ := Nat.le_ceil _
    have h9 : ((q.2 - m₀ : ℕ) : ℝ) ≤ (D + 1) / (r.geodesic q.1).length := by
      rw [Nat.cast_sub h7, le_div_iff₀ hℓ]
      have := (div_le_iff₀ hℓ).1 h8
      nlinarith
    have := Nat.le_floor h9
    omega
  constructor
  · intro j
    have h1 : edim (ZMod 2) (F.levelHomology (ZMod 2) ha' j) ≤ ((K₁ + N : ℕ) : ℕ∞) := by
      refine (edim_le_ker_add (F.levelMap (ZMod 2) ha' le_top j)).trans ?_
      push_cast
      refine add_le_add (le_trans ?_ (hK (j + 1))) (hN j)
      refine (edim_mono_of_injective (Submodule.inclusion (hker j))
        (Submodule.inclusion_injective _)).trans ?_
      exact edim_mono_of_surjective (LinearMap.rangeRestrict _) (LinearMap.surjective_rangeRestrict _)
    obtain ⟨h2, h3⟩ := finite_of_edim_le h1
    have h4 : ∀ (A B : Set F.LoopSpace) (eA : (F.lev 0).1 = A) (eB : (F.lev a).1 = B)
        (h : A ⊆ B), Module.Finite (ZMod 2) (relHomology (ZMod 2) h j) →
          Module.finrank (ZMod 2) (relHomology (ZMod 2) h j) ≤ K₁ + N →
          Module.Finite (ZMod 2) (F.reflectionGroups.E.H (F.base_le a) j) ∧
            Module.finrank (ZMod 2) (F.reflectionGroups.E.H (F.base_le a) j) ≤ K₁ + N := by
      rintro _ _ rfl rfl h i1 i2
      refine ⟨inferInstanceAs (Module.Finite (ZMod 2) (Module.Dual (ZMod 2) _)), ?_⟩
      exact (Subspace.dual_finrank_eq (K := ZMod 2)).trans_le i2
    exact h4 _ _ F.lev_zero_val (F.lev_val ha.1) _ h2 h3
  · intro j hj hjχ
    -- the strip has no homology near `j`
    have hz : ∀ i, j ≤ i + 7 → i ≤ j + 7 → Subsingleton (relHomology (ZMod 2)
        (F.sublevel_mono (ENNReal.ofReal_le_ofReal haâ)) i) := by
      intro i hi1 hi2
      refine subsingleton_of_edim_zero (k := ZMod 2) (le_antisymm ((hstrip i).trans ?_) zero_le)
      refine (Finset.sum_eq_zero fun q hq ↦ Finset.sum_eq_zero fun σ _ ↦ ?_).le
      obtain ⟨h1, h2, h3⟩ := hs.mem_stripLabels.1 hq
      have : Subsingleton (F.localHomology (ZMod 2) (r.geodesic q.1) q.2 σ i) := by
        refine hI.supp q.1 q.2 i h1 (fun ⟨h4, h5⟩ ↦ ?_) σ
        have h6 := hj q.1 (hlab q hq)
        have hℓ := (r.geodesic q.1).length_pos
        obtain ⟨h7, h8⟩ := hI.mean q.1
        obtain ⟨h9, h10⟩ := abs_le.1 (hI.near q.1 q.2 h1)
        set β := Δ q.1 / (r.geodesic q.1).length with hβ
        have hβ0 : 0 ≤ β := div_nonneg h7 hℓ.le
        have hβB : β ≤ B := (div_le_iff₀ hℓ).2 h8
        have h11 : (q.2 : ℝ) * Δ q.1 = β * (q.2 * (r.geodesic q.1).length) := by
          rw [hβ]; field_simp
        have h12 : β * a ≤ q.2 * Δ q.1 := by
          rw [h11]; exact mul_le_mul_of_nonneg_left h2 hβ0
        have h13 : (q.2 : ℝ) * Δ q.1 ≤ β * a + B * (D + 1) := by
          rw [h11]
          have e1 := mul_le_mul_of_nonneg_left (show (q.2 : ℝ) * (r.geodesic q.1).length ≤
            a + (D + 1) by linarith) hβ0
          have e2 := mul_le_mul_of_nonneg_right hβB (show 0 ≤ D + 1 by linarith)
          linarith
        have c1 : (I q.1 q.2 : ℝ) ≤ i := by exact_mod_cast h4
        have c2 : (i : ℝ) ≤ I q.1 q.2 + 6 := by exact_mod_cast h5
        have c3 : (j : ℝ) ≤ i + 7 := by exact_mod_cast hi1
        have c4 : (i : ℝ) ≤ j + 7 := by exact_mod_cast hi2
        rcases lt_abs.1 h6 with h14 | h14 <;> linarith
      exact edim_eq_zero_of_subsingleton _ _
    have hinj : ∀ i, j ≤ i + 6 → i ≤ j + 6 →
        LinearMap.ker (F.levelMap (ZMod 2) ha' le_top i) = ⊥ := by
      intro i hi1 hi2
      have := hz (i + 1) (by omega) (by omega)
      rw [eq_bot_iff]
      refine (hker i).trans ?_
      rw [range_eq_bot_of_subsingleton]
    constructor
    · intro hjlt i hi1 hi2
      have h1 : χ * i + Csp < a := by
        have c4 : (i : ℝ) ≤ j + 5 := by exact_mod_cast hi2
        rw [abs_sub_comm, abs_of_pos (by linarith)] at hjχ
        have c5 : (i : ℝ) + Csp / χ < χ⁻¹ * a := by linarith
        have c6 := mul_lt_mul_of_pos_left c5 hχ
        rw [mul_inv_cancel_left₀ hχ.ne', mul_add, mul_div_cancel₀ _ hχ.ne'] at c6
        exact c6
      have h2 := relHomology_subsingleton_of (ZMod 2) (F.constantLoops_subset ha')
        (F.sublevel_mono (le_top : ENNReal.ofReal a ≤ ⊤)) i (honto i a ha.1 h1)
        (fun i' hi' ↦ hinj i' (by omega) (by omega))
      exact subsingleton_dual_congr (F.lev_val ha.1) (sublevel_top (F := F)).symm _ _ i h2
    · intro hjgt i hi1 hi2
      have h1 : a < χ * i - Csp := by
        have c4 : (j : ℝ) ≤ i + 5 := by exact_mod_cast hi1
        rw [abs_of_pos (by linarith)] at hjχ
        have c5 : χ⁻¹ * a < (i : ℝ) - Csp / χ := by linarith
        have c6 := mul_lt_mul_of_pos_left c5 hχ
        rw [mul_inv_cancel_left₀ hχ.ne', mul_sub, mul_div_cancel₀ _ hχ.ne'] at c6
        exact c6
      have h2 := hinj i (by omega) (by omega)
      rw [hzero i a ha.1 h1, LinearMap.ker_zero] at h2
      have h3 : Subsingleton (F.levelHomology (ZMod 2) ha' i) :=
        (Submodule.subsingleton_iff (ZMod 2)).1 (subsingleton_of_bot_eq_top h2.symm)
      exact subsingleton_dual_congr F.lev_zero_val (F.lev_val ha.1) _ _ i h3

end CutData

end FinslerMetric

end RecipLen
