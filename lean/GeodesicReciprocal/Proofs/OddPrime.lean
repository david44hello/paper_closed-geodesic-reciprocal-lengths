-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import GeodesicReciprocal.Defs.OddPrime
public import GeodesicReciprocal.Proofs.DilationWeyl
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity

@[expose] public section

namespace GeodesicReciprocal

namespace OddPrime

open MeasureTheory Set Filter DilationWeyl

section StripHelpers

/-- Lemma 2.2 (measure bound) helper for local use. -/
lemma strip_measure_aux {ι : Type*} (S : PrimeSpectrum ι)
    (hconv : ReciprocalSumConverges S) (H : Finset ι) (D X : ℝ)
    (hD : 0 < D) (hX : 0 ≤ X) :
    volume (StripBadCutSet S H D X) ≤
      ENNReal.ofReal (2 * D * (2 * X + D) * tailRecipSum S H) := by
  classical
  have hTail := tail_label_bound_aux S hconv H (2 * X + D) (by linarith)
  let F := hTail.1.toFinset
  have hsub : StripBadCutSet S H D X ⊆
      ⋃ q ∈ F, Set.Icc ((q.2 : ℝ) * S.ℓ q.1 - D) ((q.2 : ℝ) * S.ℓ q.1 + D) := by
    intro a ⟨⟨_, ha2X⟩, i, m, hiH, hm1, hdist⟩
    rw [Set.mem_iUnion₂]
    have hle : (m : ℝ) * S.ℓ i ≤ 2 * X + D := by
      have := (abs_le.mp hdist).1
      linarith
    have hmem : (i, m) ∈ F := hTail.1.mem_toFinset.mpr ⟨hiH, hm1, hle⟩
    refine ⟨(i, m), hmem, ?_, ?_⟩
    · linarith [(abs_le.mp hdist).1]
    · linarith [(abs_le.mp hdist).2]
  calc volume (StripBadCutSet S H D X)
      ≤ volume (⋃ q ∈ F, Set.Icc ((q.2 : ℝ) * S.ℓ q.1 - D) ((q.2 : ℝ) * S.ℓ q.1 + D)) :=
        measure_mono hsub
    _ ≤ ∑ q ∈ F, volume (Set.Icc ((q.2 : ℝ) * S.ℓ q.1 - D) ((q.2 : ℝ) * S.ℓ q.1 + D)) :=
        measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal ((F.card : ℝ) * (2 * D)) := by
        have hvol : ∀ q ∈ F,
            volume (Set.Icc ((q.2 : ℝ) * S.ℓ q.1 - D) ((q.2 : ℝ) * S.ℓ q.1 + D)) =
              ENNReal.ofReal (2 * D) := by
          intro q _
          rw [Real.volume_Icc]
          congr 1; ring
        rw [Finset.sum_congr rfl hvol, Finset.sum_const, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (2 * D * (2 * X + D) * tailRecipSum S H) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hFcard : (F.card : ℝ) = (Set.ncard (TailLabelSetUpTo S H (2 * X + D)) : ℝ) := by
          rw [← Set.ncard_coe_finset F, Set.Finite.coe_toFinset]
        rw [hFcard]
        nlinarith [hTail.2, hD]

/-- Lemma 2.2 (tightness) helper: on cuts outside `StripBadCutSet`, `stripRankSum` is bounded
by a constant depending only on `H` and `D`. -/
lemma strip_rank_bounded_outside {ι : Type*} (S : PrimeSpectrum ι)
    (localRank : ι → ℕ → ℕ)
    (hbound : ∀ i : ι, ∃ R : ℕ, ∀ m : ℕ, 1 ≤ m → localRank i m ≤ R)
    (H : Finset ι) (D : ℝ) (_hD : 0 < D) :
    ∃ K : ℕ, ∀ X : ℝ, 0 ≤ X → ∀ a : ℝ, a ∈ Set.Icc X (2 * X) →
      a ∉ StripBadCutSet S H D X → stripRankSum S localRank D a ≤ K := by
  classical
  choose R hR using hbound
  refine ⟨∑ i ∈ H, (Nat.floor (2 * D / S.ℓ i) + 1) * R i, ?_⟩
  intro X _ a haI haClean
  unfold stripRankSum
  let M_hi : ι → ℕ := fun i => Nat.floor ((a + D) / S.ℓ i) + 1
  let S_i : ι → Finset ℕ := fun i =>
    (Finset.Icc 1 (M_hi i)).filter (fun m : ℕ => |a - (m : ℝ) * S.ℓ i| ≤ D)
  let FinSupp : Finset (ι × ℕ) :=
    H.biUnion (fun i => (S_i i).map ⟨fun m => (i, m), fun _ _ h => (Prod.mk.inj h).2⟩)
  have htsum_eq :
      (∑' q : ι × ℕ, if 1 ≤ q.2 ∧ |a - (q.2 : ℝ) * S.ℓ q.1| ≤ D then localRank q.1 q.2 else 0) =
      ∑ q ∈ FinSupp, if 1 ≤ q.2 ∧ |a - (q.2 : ℝ) * S.ℓ q.1| ≤ D then localRank q.1 q.2 else 0 := by
    refine tsum_eq_sum (s := FinSupp) ?_
    intro ⟨i, m⟩ hnot
    split_ifs with hcond
    · exfalso
      apply hnot
      have hiH : i ∈ H := by
        by_contra hi
        exact haClean ⟨haI, i, m, hi, hcond.1, hcond.2⟩
      rw [Finset.mem_biUnion]
      refine ⟨i, hiH, ?_⟩
      rw [Finset.mem_map]
      refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hcond.1, ?_⟩, hcond.2⟩, rfl⟩
      have hmle : (m : ℝ) * S.ℓ i ≤ a + D := by linarith [(abs_le.mp hcond.2).1]
      have hdiv : (m : ℝ) ≤ (a + D) / S.ℓ i := (le_div_iff₀ (S.pos i)).mpr hmle
      have hfl : m ≤ Nat.floor ((a + D) / S.ℓ i) := Nat.le_floor hdiv
      dsimp only [M_hi]; omega
    · rfl
  rw [htsum_eq]
  have hdisj : Set.PairwiseDisjoint (H : Set ι)
      (fun i => (S_i i).map ⟨fun m => (i, m), fun _ _ h => (Prod.mk.inj h).2⟩) := by
    intro i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro q h1 h2
    rw [Finset.mem_map] at h1 h2
    obtain ⟨m₁, _, rfl⟩ := h1
    obtain ⟨m₂, _, heq⟩ := h2
    exact hne (Prod.mk.inj heq).1.symm
  have hle1 : (∑ q ∈ FinSupp,
      if 1 ≤ q.2 ∧ |a - (q.2 : ℝ) * S.ℓ q.1| ≤ D then localRank q.1 q.2 else 0) =
      ∑ i ∈ H, ∑ m ∈ S_i i, localRank i m := by
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hmd : |a - (m : ℝ) * S.ℓ i| ≤ D := (Finset.mem_filter.mp hm).2
    exact ite_eq_left ⟨hm1, hmd⟩
  rw [hle1]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have hcard_i : (S_i i).card ≤ Nat.floor (2 * D / S.ℓ i) + 1 := by
    by_cases hne : (S_i i).Nonempty
    · let m₀ : ℕ := (S_i i).min' hne
      have hm₀_mem : m₀ ∈ S_i i := Finset.min'_mem _ hne
      have hm₀_d : |a - (m₀ : ℝ) * S.ℓ i| ≤ D := (Finset.mem_filter.mp hm₀_mem).2
      have hsub_i : S_i i ⊆ Finset.Icc m₀ (m₀ + Nat.floor (2 * D / S.ℓ i)) := by
        intro m hm
        have hm_ge : m₀ ≤ m := Finset.min'_le _ m hm
        have hm_d : |a - (m : ℝ) * S.ℓ i| ≤ D := (Finset.mem_filter.mp hm).2
        have hdiff : ((m - m₀ : ℕ) : ℝ) * S.ℓ i ≤ 2 * D := by
          rw [Nat.cast_sub hm_ge]
          linarith [(abs_le.mp hm₀_d).2, (abs_le.mp hm_d).1]
        have hdiv : ((m - m₀ : ℕ) : ℝ) ≤ 2 * D / S.ℓ i := (le_div_iff₀ (S.pos i)).mpr hdiff
        have hfl : m - m₀ ≤ Nat.floor (2 * D / S.ℓ i) := Nat.le_floor hdiv
        exact Finset.mem_Icc.mpr ⟨hm_ge, by omega⟩
      calc (S_i i).card
          ≤ (Finset.Icc m₀ (m₀ + Nat.floor (2 * D / S.ℓ i))).card := Finset.card_le_card hsub_i
        _ = Nat.floor (2 * D / S.ℓ i) + 1 := by simp [Nat.card_Icc]; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  calc ∑ m ∈ S_i i, localRank i m
      ≤ ∑ _m ∈ S_i i, R i := Finset.sum_le_sum (fun m hm =>
          hR i m (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1)
    _ = (S_i i).card * R i := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (Nat.floor (2 * D / S.ℓ i) + 1) * R i := Nat.mul_le_mul_right _ hcard_i

end StripHelpers

section LinearHelpers

/-- Rank-nullity helper: `finrank (range f) + finrank (ker f) = finrank M`. -/
lemma finrank_range_add_ker {k M N : Type*} [Field k]
    [AddCommGroup M] [Module k M] [Module.Finite k M]
    [AddCommGroup N] [Module k N] [Module.Finite k N]
    (f : M →ₗ[k] N) :
    Module.finrank k (LinearMap.range f) + Module.finrank k (LinearMap.ker f) =
      Module.finrank k M :=
  LinearMap.finrank_range_add_finrank_ker f

/-- For a subspace `W ≤ M` and linear map `f : M → N`,
`finrank (W.map f) + finrank (W ⊓ ker f) = finrank W`. -/
lemma finrank_map_add_inf_ker {k M N : Type*} [Field k]
    [AddCommGroup M] [Module k M] [Module.Finite k M]
    [AddCommGroup N] [Module k N] [Module.Finite k N]
    (f : M →ₗ[k] N) (W : Submodule k M) :
    Module.finrank k (W.map f) + Module.finrank k (W ⊓ LinearMap.ker f : Submodule k M) =
      Module.finrank k W := by
  let g : W →ₗ[k] N := f.domRestrict W
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  have hrange : LinearMap.range g = W.map f := by
    ext y
    simp [g, Submodule.mem_map]
  have hker_eq : Module.finrank k (LinearMap.ker g) =
      Module.finrank k (W ⊓ LinearMap.ker f : Submodule k M) := by
    let e : LinearMap.ker g ≃ₗ[k] (W ⊓ LinearMap.ker f : Submodule k M) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    exact e.finrank_eq
  rw [hrange, hker_eq] at h1
  exact h1

/-- Restriction of an involution `R` to an `R`-invariant submodule `S`. -/
def restrictInvol {k E : Type*} [Field k] [AddCommGroup E] [Module k E]
    (R : E →ₗ[k] E) (S : Submodule k E) (hS : ∀ x ∈ S, R x ∈ S) : S →ₗ[k] S :=
  R.restrict hS

lemma invTrace_neg {k E : Type*} [Field k] [AddCommGroup E] [Module k E] [Module.Finite k E]
    (R : E →ₗ[k] E) : invTrace (-R) = -invTrace R := by
  unfold invTrace
  have h1 : LinearMap.ker (-R - LinearMap.id) = LinearMap.ker (R + LinearMap.id) := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.add_apply, LinearMap.id_apply]
    constructor <;> intro h
    · have : -(R x + x) = 0 := by rw [neg_add, ← sub_eq_add_neg]; exact h
      exact neg_eq_zero.mp this
    · rw [sub_eq_add_neg, ← neg_add, h, neg_zero]
  have h2 : LinearMap.ker (-R + LinearMap.id) = LinearMap.ker (R - LinearMap.id) := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.add_apply, LinearMap.id_apply]
    constructor <;> intro h
    · have : -(R x - x) = 0 := by rw [neg_sub, sub_eq_add_neg, add_comm]; exact h
      exact neg_eq_zero.mp this
    · have : -R x + x = -(R x - x) := by rw [neg_sub, sub_eq_add_neg, add_comm]
      rw [this, h, neg_zero]
  rw [h1, h2]
  ring

/-- Core additivity of `invTrace` for an equivariant linear map `f : E₁ →ₗ[k] E₂`
when `char k ≠ 2`: `σ(E₁) = σ(ker f) + σ(range f)`. -/
lemma invTrace_ker_add_range {k E₁ E₂ : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    [AddCommGroup E₁] [Module k E₁] [Module.Finite k E₁]
    [AddCommGroup E₂] [Module k E₂] [Module.Finite k E₂]
    {R₁ : E₁ →ₗ[k] E₁} {R₂ : E₂ →ₗ[k] E₂}
    (hR₁ : R₁.comp R₁ = LinearMap.id) (_hR₂ : R₂.comp R₂ = LinearMap.id)
    (f : E₁ →ₗ[k] E₂) (hf : R₂.comp f = f.comp R₁)
    (hker : ∀ x ∈ LinearMap.ker f, R₁ x ∈ LinearMap.ker f)
    (hrange : ∀ y ∈ LinearMap.range f, R₂ y ∈ LinearMap.range f) :
    invTrace R₁ =
      invTrace (restrictInvol R₁ (LinearMap.ker f) hker) +
      invTrace (restrictInvol R₂ (LinearMap.range f) hrange) := by
  have heigen : ∀ (s : k), s * s = 1 →
      Module.finrank k (LinearMap.ker (R₁ - s • LinearMap.id)) =
        Module.finrank k (LinearMap.ker (restrictInvol R₁ (LinearMap.ker f) hker - s • LinearMap.id)) +
        Module.finrank k (LinearMap.ker (restrictInvol R₂ (LinearMap.range f) hrange - s • LinearMap.id)) := by
    intro s hs
    let E1s := LinearMap.ker (R₁ - s • LinearMap.id)
    let E2s := LinearMap.ker (restrictInvol R₂ (LinearMap.range f) hrange - s • LinearMap.id)
    have hmap_mem : ∀ x : E1s, (⟨f x.1, ⟨x.1, rfl⟩⟩ : LinearMap.range f) ∈ E2s := by
      intro ⟨x, hx⟩
      rw [LinearMap.mem_ker] at hx ⊢
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero] at hx ⊢
      ext
      change R₂ (f x) = s • f x
      have hcomm := LinearMap.congr_fun hf x
      simp only [LinearMap.comp_apply] at hcomm
      rw [hcomm, hx, map_smul]
    let g : E1s →ₗ[k] E2s :=
      { toFun := fun x => ⟨⟨f x.1, ⟨x.1, rfl⟩⟩, hmap_mem x⟩
        map_add' := fun x y => by ext; exact map_add f x.1 y.1
        map_smul' := fun c x => by ext; exact map_smul f c x.1 }
    have hg_surj : Function.Surjective g := by
      rintro ⟨⟨y, ⟨x, rfl⟩⟩, hy⟩
      rw [LinearMap.mem_ker] at hy
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero] at hy
      have hR2fx : R₂ (f x) = s • f x := congrArg Subtype.val hy
      let x' : E₁ := (2 : k)⁻¹ • (x + s • R₁ x)
      have hx' : x' ∈ E1s := by
        rw [LinearMap.mem_ker]
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
        have hR1sq : R₁ (R₁ x) = x := LinearMap.congr_fun hR₁ x
        dsimp only [x']
        rw [map_smul, map_add, map_smul, hR1sq, smul_add, smul_smul, smul_smul,
          smul_add, smul_smul, mul_assoc s (2 : k)⁻¹ s, mul_comm (2 : k)⁻¹ s,
          ← mul_assoc s s (2 : k)⁻¹, hs, one_mul, mul_comm s (2 : k)⁻¹, add_comm]
      refine ⟨⟨x', hx'⟩, ?_⟩
      ext
      change f x' = f x
      dsimp only [x']
      have hcomm := LinearMap.congr_fun hf x
      simp only [LinearMap.comp_apply] at hcomm
      rw [map_smul, map_add, map_smul, ← hcomm, hR2fx, smul_smul, hs, one_smul,
        ← two_smul k (f x), smul_smul, inv_mul_cancel₀ h2, one_smul]
    have hker_g : Module.finrank k (LinearMap.ker g) =
        Module.finrank k (LinearMap.ker (restrictInvol R₁ (LinearMap.ker f) hker - s • LinearMap.id)) := by
      let e : LinearMap.ker g ≃ₗ[k]
          LinearMap.ker (restrictInvol R₁ (LinearMap.ker f) hker - s • LinearMap.id) :=
        { toFun := fun ⟨⟨x, hx⟩, hxg⟩ =>
            ⟨⟨x, by
              rw [LinearMap.mem_ker] at hxg ⊢
              exact congrArg (fun z => z.1.1) hxg⟩,
             by
              rw [LinearMap.mem_ker] at hx ⊢
              simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
                sub_eq_zero] at hx ⊢
              exact Subtype.ext hx⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun ⟨⟨x, hxf⟩, hxr⟩ =>
            ⟨⟨x, by
              rw [LinearMap.mem_ker] at hxr ⊢
              simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
                sub_eq_zero] at hxr ⊢
              exact congrArg Subtype.val hxr⟩,
             by
              rw [LinearMap.mem_ker]
              ext
              exact hxf⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      exact e.finrank_eq
    have hrn := LinearMap.finrank_range_add_finrank_ker g
    rw [LinearMap.range_eq_top.mpr hg_surj, finrank_top, hker_g] at hrn
    dsimp only [E1s, E2s] at hrn
    omega
  have hp := heigen 1 (mul_one 1)
  have hm := heigen (-1) (by ring)
  rw [one_smul, one_smul, one_smul] at hp
  have hneg_eq1 : R₁ - (-1 : k) • LinearMap.id = R₁ + LinearMap.id := by
    ext v; simp [sub_eq_add_neg]
  have hneg_eq2 : restrictInvol R₁ (LinearMap.ker f) hker - (-1 : k) • LinearMap.id =
      restrictInvol R₁ (LinearMap.ker f) hker + LinearMap.id := by
    ext v; simp [sub_eq_add_neg]
  have hneg_eq3 : restrictInvol R₂ (LinearMap.range f) hrange - (-1 : k) • LinearMap.id =
      restrictInvol R₂ (LinearMap.range f) hrange + LinearMap.id := by
    ext v; simp [sub_eq_add_neg]
  rw [hneg_eq1, hneg_eq2, hneg_eq3] at hm
  unfold invTrace
  omega

/-- Anti-commuting version of `invTrace_ker_add_range`: `σ(E₁) = σ(ker f) - σ(range f)`. -/
lemma invTrace_ker_sub_range_of_anti {k E₁ E₂ : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    [AddCommGroup E₁] [Module k E₁] [Module.Finite k E₁]
    [AddCommGroup E₂] [Module k E₂] [Module.Finite k E₂]
    {R₁ : E₁ →ₗ[k] E₁} {R₂ : E₂ →ₗ[k] E₂}
    (hR₁ : R₁.comp R₁ = LinearMap.id) (hR₂ : R₂.comp R₂ = LinearMap.id)
    (f : E₁ →ₗ[k] E₂) (hf : R₂.comp f = -(f.comp R₁))
    (hker : ∀ x ∈ LinearMap.ker f, R₁ x ∈ LinearMap.ker f)
    (hrange : ∀ y ∈ LinearMap.range f, R₂ y ∈ LinearMap.range f) :
    invTrace R₁ =
      invTrace (restrictInvol R₁ (LinearMap.ker f) hker) -
      invTrace (restrictInvol R₂ (LinearMap.range f) hrange) := by
  have hR2neg : (-R₂).comp (-R₂) = LinearMap.id := by
    ext x
    have := LinearMap.congr_fun hR₂ x
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, map_neg, neg_neg, LinearMap.id_apply] at this ⊢
    exact this
  have hfneg : (-R₂).comp f = f.comp R₁ := by
    ext x
    have := LinearMap.congr_fun hf x
    simp only [LinearMap.comp_apply, LinearMap.neg_apply] at this ⊢
    rw [this, neg_neg]
  have hrange' : ∀ y ∈ LinearMap.range f, (-R₂) y ∈ LinearMap.range f := by
    rintro y ⟨x, rfl⟩; refine ⟨R₁ x, ?_⟩; exact (LinearMap.congr_fun hfneg x).symm
  have hmain := invTrace_ker_add_range h2 hR₁ hR2neg f hfneg hker hrange'
  have hneg_eq : restrictInvol (-R₂) (LinearMap.range f) hrange' =
      -(restrictInvol R₂ (LinearMap.range f) hrange) := by
    ext ⟨y, hy⟩; rfl
  rw [hneg_eq, invTrace_neg] at hmain
  linarith

lemma invTrace_restrict_congr {k E : Type*} [Field k]
    [AddCommGroup E] [Module k E] [Module.Finite k E]
    (R : E →ₗ[k] E) {S₁ S₂ : Submodule k E} (heq : S₁ = S₂)
    (hS₁ : ∀ x ∈ S₁, R x ∈ S₁) (hS₂ : ∀ x ∈ S₂, R x ∈ S₂) :
    invTrace (restrictInvol R S₁ hS₁) = invTrace (restrictInvol R S₂ hS₂) := by
  subst heq; rfl

lemma invTrace_bot {k E : Type*} [Field k]
    [AddCommGroup E] [Module k E] [Module.Finite k E]
    (R : E →ₗ[k] E) (hbot : ∀ x ∈ (⊥ : Submodule k E), R x ∈ (⊥ : Submodule k E)) :
    invTrace (restrictInvol R ⊥ hbot) = 0 := by
  unfold invTrace
  have : Subsingleton (⊥ : Submodule k E) :=
    ⟨fun a b => Subtype.ext (by
      have ha : a.1 = 0 := a.2
      have hb : b.1 = 0 := b.2
      rw [ha, hb])⟩
  have h1 : Module.finrank k (LinearMap.ker (restrictInvol R ⊥ hbot - LinearMap.id)) = 0 :=
    Module.finrank_zero_of_subsingleton
  have h2 : Module.finrank k (LinearMap.ker (restrictInvol R ⊥ hbot + LinearMap.id)) = 0 :=
    Module.finrank_zero_of_subsingleton
  rw [h1, h2]; ring

lemma invTrace_top {k E : Type*} [Field k]
    [AddCommGroup E] [Module k E] [Module.Finite k E]
    (R : E →ₗ[k] E) (htop : ∀ x ∈ (⊤ : Submodule k E), R x ∈ (⊤ : Submodule k E)) :
    invTrace (restrictInvol R ⊤ htop) = invTrace R := by
  unfold invTrace
  have heq_sub : ∀ (s : k),
      Module.finrank k (LinearMap.ker (restrictInvol R ⊤ htop - s • LinearMap.id)) =
      Module.finrank k (LinearMap.ker (R - s • LinearMap.id)) := by
    intro s
    let e : LinearMap.ker (restrictInvol R ⊤ htop - s • LinearMap.id) ≃ₗ[k]
        LinearMap.ker (R - s • LinearMap.id) :=
      { toFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, by
          rw [LinearMap.mem_ker] at hx ⊢
          exact congrArg Subtype.val hx⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun ⟨x, hx⟩ => ⟨⟨x, trivial⟩, by
          rw [LinearMap.mem_ker] at hx ⊢
          exact Subtype.ext hx⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    exact e.finrank_eq
  have h1 := heq_sub 1
  have h2 := heq_sub (-1)
  rw [one_smul, one_smul] at h1
  have hneg1 : restrictInvol R ⊤ htop - (-1 : k) • LinearMap.id =
      restrictInvol R ⊤ htop + LinearMap.id := by
    ext v; simp [sub_eq_add_neg]
  have hneg2 : R - (-1 : k) • LinearMap.id = R + LinearMap.id := by
    ext v; simp [sub_eq_add_neg]
  rw [hneg1, hneg2] at h2
  rw [h1, h2]

end LinearHelpers

end OddPrime

open MeasureTheory Set Filter DilationWeyl OddPrime

/-- Lemma 4.2 (part 1, tightness): Full codimension is tight on `[X, 2X]`. -/
theorem lemma_4_2_odd_codim_tight_proof {ι : Type*} (S : PrimeSpectrum ι)
    (hconv : ReciprocalSumConverges S) (localRank : ι → ℕ → ℕ)
    (hbound : ∀ i : ι, ∃ R : ℕ, ∀ m : ℕ, 1 ≤ m → localRank i m ≤ R)
    (D_p : ℝ) (hD_p : 0 < D_p) (fullCodim : ℝ → ℕ)
    (hle : ∀ a : ℝ, IsRegular S a → fullCodim a ≤ stripRankSum S localRank (D_p + 1) a) :
    IsTight fullCodim := by
  intro ε hε
  have hD1 : 0 < D_p + 1 := by linarith
  obtain ⟨H, hH⟩ := exists_head_tailRecipSum_lt S hconv (by positivity : 0 < ε / (8 * (D_p + 1)))
  obtain ⟨K, hK⟩ := strip_rank_bounded_outside S localRank hbound H (D_p + 1) hD1
  refine ⟨K, max 1 (D_p + 1), ?_⟩
  intro X hX
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hX
  have hXD : D_p + 1 ≤ X := le_trans (le_max_right _ _) hX
  have hsub : {a : ℝ | a ∈ Set.Icc X (2 * X) ∧ K < fullCodim a} ⊆
      StripBadCutSet S H (D_p + 1) X ∪ EventSet S := by
    intro a ⟨haI, haK⟩
    by_cases hEv : a ∈ EventSet S
    · exact Or.inr hEv
    · left
      by_contra hClean
      have hreg : IsRegular S a := ⟨by linarith [haI.1, hX1], hEv⟩
      have h1 : fullCodim a ≤ stripRankSum S localRank (D_p + 1) a := hle a hreg
      have h2 : stripRankSum S localRank (D_p + 1) a ≤ K := hK X (by linarith) a haI hClean
      omega
  have hEv0 : volume (EventSet S) = 0 := (eventSet_countable S hconv).measure_zero volume
  calc volume {a : ℝ | a ∈ Set.Icc X (2 * X) ∧ K < fullCodim a}
      ≤ volume (StripBadCutSet S H (D_p + 1) X) + volume (EventSet S) :=
        le_trans (measure_mono hsub) (measure_union_le _ _)
    _ = volume (StripBadCutSet S H (D_p + 1) X) := by rw [hEv0, add_zero]
    _ ≤ ENNReal.ofReal (2 * (D_p + 1) * (2 * X + (D_p + 1)) * tailRecipSum S H) :=
        strip_measure_aux S hconv H (D_p + 1) X hD1 (by linarith)
    _ ≤ ENNReal.ofReal (ε * X) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hSnn := tailRecipSum_nonneg S H
        have h1 : 2 * (D_p + 1) * (2 * X + (D_p + 1)) ≤ 6 * (D_p + 1) * X := by nlinarith
        have h2 : 8 * (D_p + 1) * tailRecipSum S H < ε := by
          have := (lt_div_iff₀ (by positivity : 0 < 8 * (D_p + 1))).mp hH
          linarith
        nlinarith

/-- Lemma 4.2 (part 2, dilation-torsion inequality): `T(a) ≥ T(a/p) + t_{a, barε}`. -/
theorem lemma_4_2_odd_codim_ineq_proof {k : Type*} [Field k] {ε : ℕ}
    (D : OddGysinCutData k ε) :
    D.codimFixed + D.torsionDim (1 - ε % 2) ≤ D.codimA := by
  have hB0 : Module.finrank k (D.B_a 0) = Module.finrank k (D.A_a 0) := by
    have h := finrank_range_add_ker (D.gysin_in 0)
    rw [D.gysin_in_ker_zero, LinearMap.range_eq_top.mpr D.gysin_in_surj_zero,
      finrank_bot, finrank_top, add_zero] at h
    exact h
  have hB1 : Module.finrank k (D.B_a 1) =
      Module.finrank k (D.A_a 1) + Module.finrank k (LinearMap.ker (D.u 0)) := by
    have h1 := finrank_range_add_ker (D.gysin_out 0)
    rw [D.gysin_out_range 0, D.gysin_exact_mid 0] at h1
    change Module.finrank k (LinearMap.ker (D.u 0)) +
      Module.finrank k (LinearMap.range (D.gysin_in 1)) = Module.finrank k (D.B_a 1) at h1
    have h2 := finrank_range_add_ker (D.gysin_in 1)
    rw [D.gysin_in_ker_one, finrank_bot, add_zero] at h2
    omega
  have hB_succ2 : ∀ j : ℕ,
      Module.finrank k (D.B_a (j + 2)) + Module.finrank k (D.A_a j) =
        Module.finrank k (D.A_a (j + 2)) +
        Module.finrank k (LinearMap.ker (D.u j)) +
        Module.finrank k (LinearMap.ker (D.u (j + 1))) := by
    intro j
    have h1 := finrank_range_add_ker (D.gysin_out (j + 1))
    rw [D.gysin_out_range (j + 1), D.gysin_exact_mid (j + 1)] at h1
    have h2 := finrank_range_add_ker (D.gysin_in (j + 2))
    rw [D.gysin_in_ker_succ j] at h2
    have h3 := finrank_range_add_ker (D.u j)
    have h1' : Module.finrank k (LinearMap.ker (D.u (j + 1))) +
        Module.finrank k (LinearMap.range (D.gysin_in (j + 2))) =
        Module.finrank k (D.B_a (j + 2)) := h1
    omega
  have hV_le_map : ∀ j : ℕ, j % 2 = ε % 2 →
      Module.finrank k (D.V_a j) ≤ Module.finrank k ((D.W j).map (D.gysin_in j)) := by
    intro j hj
    exact Submodule.finrank_mono (D.global_lift_onto j hj)
  have hV0 : 0 % 2 = ε % 2 → Module.finrank k (D.V_a 0) ≤ Module.finrank k (D.W 0) := by
    intro hpar
    have h1 := hV_le_map 0 hpar
    have h2 := finrank_map_add_inf_ker (D.gysin_in 0) (D.W 0)
    omega
  have hV1 : 1 % 2 = ε % 2 → Module.finrank k (D.V_a 1) ≤ Module.finrank k (D.W 1) := by
    intro hpar
    have h1 := hV_le_map 1 hpar
    have h2 := finrank_map_add_inf_ker (D.gysin_in 1) (D.W 1)
    omega
  have hV_succ2 : ∀ j : ℕ, (j + 2) % 2 = ε % 2 →
      Module.finrank k (D.V_a (j + 2)) + Module.finrank k (D.W j) ≤
        Module.finrank k (D.W (j + 2)) + Module.finrank k (LinearMap.ker (D.u j)) := by
    intro j hpar
    have h1 := hV_le_map (j + 2) hpar
    have h2 := finrank_map_add_inf_ker (D.gysin_in (j + 2)) (D.W (j + 2))
    rw [D.gysin_in_ker_succ j] at h2
    have hsub : (D.W j).map (D.u j) ≤ (D.W (j + 2) ⊓ LinearMap.range (D.u j) : Submodule k _) := by
      rintro y ⟨x, hxW, rfl⟩
      exact ⟨D.u_preserves_W j x hxW, ⟨x, rfl⟩⟩
    have hmono := Submodule.finrank_mono hsub
    have h3 := finrank_map_add_inf_ker (D.u j) (D.W j)
    have h4 : Module.finrank k (D.W j ⊓ LinearMap.ker (D.u j) : Submodule k _) ≤
        Module.finrank k (LinearMap.ker (D.u j)) :=
      Submodule.finrank_mono inf_le_right
    omega
  have hsum_even : ∀ (M : ℕ) (f : ℕ → ℕ),
      ∑ j ∈ (Finset.range (2 * M)).filter (fun j => j % 2 = 0), f j =
        ∑ m ∈ Finset.range M, f (2 * m) := by
    intro M f
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 2 * (M + 1) = (2 * M + 1) + 1 by omega, Finset.range_add_one,
        Finset.filter_insert, ite_eq_right (by omega), Finset.range_add_one,
        Finset.filter_insert, ite_eq_left (by omega), Finset.sum_insert (by simp),
        Finset.sum_range_succ, ih, add_comm]
  have hsum_odd : ∀ (M : ℕ) (f : ℕ → ℕ),
      ∑ j ∈ (Finset.range (2 * M)).filter (fun j => j % 2 = 1), f j =
        ∑ m ∈ Finset.range M, f (2 * m + 1) := by
    intro M f
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 2 * (M + 1) = (2 * M + 1) + 1 by omega, Finset.range_add_one,
        Finset.filter_insert, ite_eq_left (by omega), Finset.sum_insert (by simp),
        Finset.range_add_one, Finset.filter_insert, ite_eq_right (by omega),
        Finset.sum_range_succ, ih, add_comm]
  have hsum_sub : ∀ (S : Finset ℕ) (a b : ℕ → ℕ), (∀ j ∈ S, b j ≤ a j) →
      (∑ j ∈ S, (a j - b j)) + (∑ j ∈ S, b j) = ∑ j ∈ S, a j := by
    intro S a b hle
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j hj => Nat.sub_add_cancel (hle j hj))
  have hcodA_add : D.codimA +
      (∑ j ∈ (Finset.range (2 * D.N_top + 2)).filter (fun j => j % 2 = ε % 2),
        Module.finrank k (D.V_a j)) =
      ∑ j ∈ (Finset.range (2 * D.N_top + 2)).filter (fun j => j % 2 = ε % 2),
        Module.finrank k (D.B_a j) :=
    hsum_sub _ _ _ (fun j _ => Submodule.finrank_le _)
  have hcodF_add : D.codimFixed +
      (∑ j ∈ (Finset.range (2 * D.N_top + 2)).filter (fun j => j % 2 = ε % 2),
        Module.finrank k (D.V_fixed j)) =
      ∑ j ∈ (Finset.range (2 * D.N_top + 2)).filter (fun j => j % 2 = ε % 2),
        Module.finrank k (D.B_fixed j) :=
    hsum_sub _ _ _ (fun j _ => Submodule.finrank_le _)
  rcases Nat.mod_two_eq_zero_or_one ε with hε0 | hε1
  · have hB_tele : ∀ M : ℕ,
        ∑ m ∈ Finset.range (M + 1), Module.finrank k (D.B_a (2 * m)) =
          Module.finrank k (D.A_a (2 * M)) +
          (∑ m ∈ Finset.range M, Module.finrank k (LinearMap.ker (D.u (2 * m)))) +
          (∑ m ∈ Finset.range M, Module.finrank k (LinearMap.ker (D.u (2 * m + 1)))) := by
      intro M
      induction M with
      | zero => simpa using hB0
      | succ M ih =>
        rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := M),
          Finset.sum_range_succ (n := M)]
        have hstep := hB_succ2 (2 * M)
        rw [show 2 * (M + 1) = 2 * M + 2 by omega]
        omega
    have hV_tele : ∀ M : ℕ,
        ∑ m ∈ Finset.range (M + 1), Module.finrank k (D.V_a (2 * m)) ≤
          Module.finrank k (D.W (2 * M)) +
          ∑ m ∈ Finset.range M, Module.finrank k (LinearMap.ker (D.u (2 * m))) := by
      intro M
      induction M with
      | zero => simpa using hV0 hε0.symm
      | succ M ih =>
        rw [Finset.sum_range_succ (f := fun m => Module.finrank k (D.V_a (2 * m))) (M + 1),
          Finset.sum_range_succ (f := fun m => Module.finrank k (LinearMap.ker (D.u (2 * m)))) M]
        have hstep := hV_succ2 (2 * M) (by omega)
        rw [show 2 * (M + 1) = 2 * M + 2 by omega]
        omega
    have hB_eq := hB_tele D.N_top
    have hV_le := hV_tele D.N_top
    have hlocT := D.loc_total
    have hlocW := D.loc_W
    rw [hε0, add_zero] at hlocT hlocW
    have h2N : 2 * D.N_top + 2 = 2 * (D.N_top + 1) := by omega
    have hBA_sum : ∑ j ∈ (Finset.range (2 * D.N_top + 2)).filter (fun j => j % 2 = ε % 2),
        Module.finrank k (D.B_a j) =
        ∑ m ∈ Finset.range (D.N_top + 1), Module.finrank k (D.B_a (2 * m)) := by
      rw [hε0, h2N]; exact hsum_even (D.N_top + 1) _
    have hVA_sum : ∑ j ∈ (Finset.range (2 * D.N_top + 2)).filter (fun j => j % 2 = ε % 2),
        Module.finrank k (D.V_a j) =
        ∑ m ∈ Finset.range (D.N_top + 1), Module.finrank k (D.V_a (2 * m)) := by
      rw [hε0, h2N]; exact hsum_even (D.N_top + 1) _
    have ht1 : D.torsionDim (1 - ε % 2) =
        ∑ m ∈ Finset.range D.N_top, Module.finrank k (LinearMap.ker (D.u (2 * m + 1))) := by
      unfold OddGysinCutData.torsionDim
      rw [hε0]
      simpa using hsum_odd D.N_top (fun j => Module.finrank k (LinearMap.ker (D.u j)))
    rw [hBA_sum, hVA_sum] at hcodA_add
    rw [hε0] at hcodF_add
    rw [← hlocT] at hcodF_add
    omega
  · have hker_top : Module.finrank k (LinearMap.ker (D.u (2 * D.N_top))) = 0 := by
      have hinj := (D.u_bij_high (2 * D.N_top) le_rfl).1
      rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot]
    have hB_tele : ∀ M : ℕ,
        ∑ m ∈ Finset.range (M + 1), Module.finrank k (D.B_a (2 * m + 1)) =
          Module.finrank k (D.A_a (2 * M + 1)) +
          (∑ m ∈ Finset.range M, Module.finrank k (LinearMap.ker (D.u (2 * m + 1)))) +
          (∑ m ∈ Finset.range (M + 1), Module.finrank k (LinearMap.ker (D.u (2 * m)))) := by
      intro M
      induction M with
      | zero => simpa using hB1
      | succ M ih =>
        rw [Finset.sum_range_succ (n := M + 1), ih,
          Finset.sum_range_succ (f := fun m => Module.finrank k (LinearMap.ker (D.u (2 * m + 1)))) M,
          Finset.sum_range_succ (f := fun m => Module.finrank k (LinearMap.ker (D.u (2 * m)))) (M + 1)]
        have hstep := hB_succ2 (2 * M + 1)
        have hEq1 : 2 * (M + 1) + 1 = (2 * M + 1) + 2 := by omega
        have hEq2 : 2 * (M + 1) = (2 * M + 1) + 1 := by omega
        rw [hEq1, hEq2]
        omega
    have hV_tele : ∀ M : ℕ,
        ∑ m ∈ Finset.range (M + 1), Module.finrank k (D.V_a (2 * m + 1)) ≤
          Module.finrank k (D.W (2 * M + 1)) +
          ∑ m ∈ Finset.range M, Module.finrank k (LinearMap.ker (D.u (2 * m + 1))) := by
      intro M
      induction M with
      | zero => simpa using hV1 hε1.symm
      | succ M ih =>
        rw [Finset.sum_range_succ (f := fun m => Module.finrank k (D.V_a (2 * m + 1))) (M + 1),
          Finset.sum_range_succ (f := fun m => Module.finrank k (LinearMap.ker (D.u (2 * m + 1)))) M]
        have hstep := hV_succ2 (2 * M + 1) (by omega)
        rw [show 2 * (M + 1) + 1 = (2 * M + 1) + 2 by omega]
        omega
    have hB_eq := hB_tele D.N_top
    rw [Finset.sum_range_succ (f := fun m => Module.finrank k (LinearMap.ker (D.u (2 * m)))) D.N_top,
      hker_top, add_zero] at hB_eq
    have hV_le := hV_tele D.N_top
    have hlocT := D.loc_total
    have hlocW := D.loc_W
    rw [hε1] at hlocT hlocW
    have h2N : 2 * D.N_top + 2 = 2 * (D.N_top + 1) := by omega
    have hBA_sum : ∑ j ∈ (Finset.range (2 * D.N_top + 2)).filter (fun j => j % 2 = ε % 2),
        Module.finrank k (D.B_a j) =
        ∑ m ∈ Finset.range (D.N_top + 1), Module.finrank k (D.B_a (2 * m + 1)) := by
      rw [hε1, h2N]; exact hsum_odd (D.N_top + 1) _
    have hVA_sum : ∑ j ∈ (Finset.range (2 * D.N_top + 2)).filter (fun j => j % 2 = ε % 2),
        Module.finrank k (D.V_a j) =
        ∑ m ∈ Finset.range (D.N_top + 1), Module.finrank k (D.V_a (2 * m + 1)) := by
      rw [hε1, h2N]; exact hsum_odd (D.N_top + 1) _
    have ht0 : D.torsionDim (1 - ε % 2) =
        ∑ m ∈ Finset.range D.N_top, Module.finrank k (LinearMap.ker (D.u (2 * m))) := by
      unfold OddGysinCutData.torsionDim
      rw [hε1]
      simpa using hsum_even D.N_top (fun j => Module.finrank k (LinearMap.ker (D.u j)))
    rw [hBA_sum, hVA_sum] at hcodA_add
    rw [hε1] at hcodF_add
    rw [← hlocT] at hcodF_add
    omega

/-- Lemma 4.3 (part 1, good crossing): At a good crossing with `c/p` regular,
`J_+(q) = J_-(q)` for all `q : ℕ` with `q % 2 = ε % 2`. -/
theorem lemma_4_3_odd_cross_good_proof {k : Type*} [Field k] {ε : ℕ}
    (D : OddGoodCrossingData k ε) (q : ℕ) (hqpar : q % 2 = ε % 2) :
    traceDiff D.B_plus D.R_Bp q = traceDiff D.B_minus D.R_Bm q := by
  -- Step 1: invTrace (R_AY j) = 0 for all j
  have hAY_zero : ∀ j : ℕ, invTrace (D.R_AY j) = 0 := by
    intro j
    induction j with
    | zero => exact D.cp_trace_zero_0
    | succ j ih =>
      have := D.cp_trace_zero_succ j
      linarith
  -- Invariant submodule helpers for ker u_p, ker u_m, and ker res
  have hku_p_inv : ∀ j, ∀ x ∈ LinearMap.ker (D.u_p j), D.R_Ap j x ∈ LinearMap.ker (D.u_p j) := by
    intro j x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have := LinearMap.congr_fun (D.u_p_anti j) x
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, hx, map_zero] at this
    exact neg_eq_zero.mp this.symm
  have hku_m_inv : ∀ j, ∀ x ∈ LinearMap.ker (D.u_m j), D.R_Am j x ∈ LinearMap.ker (D.u_m j) := by
    intro j x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have := LinearMap.congr_fun (D.u_m_anti j) x
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, hx, map_zero] at this
    exact neg_eq_zero.mp this.symm
  have hK_inv : ∀ j, ∀ x ∈ LinearMap.ker (D.res j), D.R_Ap j x ∈ LinearMap.ker (D.res j) := by
    intro j x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have := LinearMap.congr_fun (D.res_equiv j) x
    simp only [LinearMap.comp_apply, hx, map_zero] at this
    exact this.symm
  let σup : ℕ → ℤ := fun j => invTrace (restrictInvol (D.R_Ap j) (LinearMap.ker (D.u_p j)) (hku_p_inv j))
  let σum : ℕ → ℤ := fun j => invTrace (restrictInvol (D.R_Am j) (LinearMap.ker (D.u_m j)) (hku_m_inv j))
  let σK : ℕ → ℤ := fun j => invTrace (restrictInvol (D.R_Ap j) (LinearMap.ker (D.res j)) (hK_inv j))
  have hσup_zero : ∀ j, j % 2 = 1 - ε % 2 → σup j = 0 := by
    intro j hj
    dsimp only [σup]
    rw [invTrace_restrict_congr (D.R_Ap j) (D.good_p j hj) (hku_p_inv j) (by simp)]
    exact invTrace_bot _ _
  have hσum_zero : ∀ j, j % 2 = 1 - ε % 2 → σum j = 0 := by
    intro j hj
    dsimp only [σum]
    rw [invTrace_restrict_congr (D.R_Am j) (D.good_m j hj) (hku_m_inv j) (by simp)]
    exact invTrace_bot _ _
  -- Step 2: B_± trace formulas in degrees 0, 1, and j + 2
  have hBp0 : invTrace (D.R_Bp 0) = invTrace (D.R_Ap 0) := by
    have hin := invTrace_ker_add_range D.hchar (D.R_Ap_invol 0) (D.R_Bp_invol 0)
      (D.gysin_in_p 0) (D.gysin_in_p_equiv 0)
      (by intro x hx; rw [D.gysin_in_p_ker_0, Submodule.mem_bot] at hx ⊢; rw [hx, map_zero])
      (by rintro y ⟨x, rfl⟩; exact ⟨D.R_Ap 0 x, (LinearMap.congr_fun (D.gysin_in_p_equiv 0) x).symm⟩)
    rw [invTrace_restrict_congr (D.R_Ap 0) D.gysin_in_p_ker_0 _ (by simp), invTrace_bot, zero_add,
      invTrace_restrict_congr (D.R_Bp 0) (LinearMap.range_eq_top.mpr D.gysin_in_p_surj_0) _ (by simp),
      invTrace_top] at hin
    exact hin.symm
  have hBm0 : invTrace (D.R_Bm 0) = invTrace (D.R_Am 0) := by
    have hin := invTrace_ker_add_range D.hchar (D.R_Am_invol 0) (D.R_Bm_invol 0)
      (D.gysin_in_m 0) (D.gysin_in_m_equiv 0)
      (by intro x hx; rw [D.gysin_in_m_ker_0, Submodule.mem_bot] at hx ⊢; rw [hx, map_zero])
      (by rintro y ⟨x, rfl⟩; exact ⟨D.R_Am 0 x, (LinearMap.congr_fun (D.gysin_in_m_equiv 0) x).symm⟩)
    rw [invTrace_restrict_congr (D.R_Am 0) D.gysin_in_m_ker_0 _ (by simp), invTrace_bot, zero_add,
      invTrace_restrict_congr (D.R_Bm 0) (LinearMap.range_eq_top.mpr D.gysin_in_m_surj_0) _ (by simp),
      invTrace_top] at hin
    exact hin.symm
  have hBp1 : invTrace (D.R_Bp 1) = invTrace (D.R_Ap 1) - σup 0 := by
    have hin_range_inv : ∀ y ∈ LinearMap.range (D.gysin_in_p 1), D.R_Bp 1 y ∈ LinearMap.range (D.gysin_in_p 1) := by
      rintro y ⟨x, rfl⟩; exact ⟨D.R_Ap 1 x, (LinearMap.congr_fun (D.gysin_in_p_equiv 1) x).symm⟩
    have hout_ker_inv : ∀ x ∈ LinearMap.ker (D.gysin_out_p 0), D.R_Bp 1 x ∈ LinearMap.ker (D.gysin_out_p 0) := by
      intro x hx; rw [D.gysin_exact_p 0] at hx ⊢; exact hin_range_inv x hx
    have hout_range_inv : ∀ y ∈ LinearMap.range (D.gysin_out_p 0), D.R_Ap 0 y ∈ LinearMap.range (D.gysin_out_p 0) := by
      intro y hy; rw [D.gysin_out_p_range 0] at hy ⊢; exact hku_p_inv 0 y hy
    have hin := invTrace_ker_add_range D.hchar (D.R_Ap_invol 1) (D.R_Bp_invol 1)
      (D.gysin_in_p 1) (D.gysin_in_p_equiv 1)
      (by intro x hx; rw [D.gysin_in_p_ker_1, Submodule.mem_bot] at hx ⊢; rw [hx, map_zero])
      hin_range_inv
    rw [invTrace_restrict_congr (D.R_Ap 1) D.gysin_in_p_ker_1 _ (by simp), invTrace_bot, zero_add] at hin
    have hout := invTrace_ker_sub_range_of_anti D.hchar (D.R_Bp_invol 1) (D.R_Ap_invol 0)
      (D.gysin_out_p 0) (D.gysin_out_p_anti 0) hout_ker_inv hout_range_inv
    have hc1 := invTrace_restrict_congr (D.R_Bp 1) (D.gysin_exact_p 0) hout_ker_inv hin_range_inv
    have hc2 := invTrace_restrict_congr (D.R_Ap 0) (D.gysin_out_p_range 0) hout_range_inv (hku_p_inv 0)
    dsimp only [σup]; linarith
  have hBm1 : invTrace (D.R_Bm 1) = invTrace (D.R_Am 1) - σum 0 := by
    have hin_range_inv : ∀ y ∈ LinearMap.range (D.gysin_in_m 1), D.R_Bm 1 y ∈ LinearMap.range (D.gysin_in_m 1) := by
      rintro y ⟨x, rfl⟩; exact ⟨D.R_Am 1 x, (LinearMap.congr_fun (D.gysin_in_m_equiv 1) x).symm⟩
    have hout_ker_inv : ∀ x ∈ LinearMap.ker (D.gysin_out_m 0), D.R_Bm 1 x ∈ LinearMap.ker (D.gysin_out_m 0) := by
      intro x hx; rw [D.gysin_exact_m 0] at hx ⊢; exact hin_range_inv x hx
    have hout_range_inv : ∀ y ∈ LinearMap.range (D.gysin_out_m 0), D.R_Am 0 y ∈ LinearMap.range (D.gysin_out_m 0) := by
      intro y hy; rw [D.gysin_out_m_range 0] at hy ⊢; exact hku_m_inv 0 y hy
    have hin := invTrace_ker_add_range D.hchar (D.R_Am_invol 1) (D.R_Bm_invol 1)
      (D.gysin_in_m 1) (D.gysin_in_m_equiv 1)
      (by intro x hx; rw [D.gysin_in_m_ker_1, Submodule.mem_bot] at hx ⊢; rw [hx, map_zero])
      hin_range_inv
    rw [invTrace_restrict_congr (D.R_Am 1) D.gysin_in_m_ker_1 _ (by simp), invTrace_bot, zero_add] at hin
    have hout := invTrace_ker_sub_range_of_anti D.hchar (D.R_Bm_invol 1) (D.R_Am_invol 0)
      (D.gysin_out_m 0) (D.gysin_out_m_anti 0) hout_ker_inv hout_range_inv
    have hc1 := invTrace_restrict_congr (D.R_Bm 1) (D.gysin_exact_m 0) hout_ker_inv hin_range_inv
    have hc2 := invTrace_restrict_congr (D.R_Am 0) (D.gysin_out_m_range 0) hout_range_inv (hku_m_inv 0)
    dsimp only [σum]; linarith
  have hBp_succ2 : ∀ j : ℕ,
      invTrace (D.R_Bp (j + 2)) =
        invTrace (D.R_Ap (j + 2)) + invTrace (D.R_Ap j) - σup j - σup (j + 1) := by
    intro j
    have hu_r : ∀ y ∈ LinearMap.range (D.u_p j), D.R_Ap (j + 2) y ∈ LinearMap.range (D.u_p j) := by
      rintro y ⟨x, rfl⟩
      refine ⟨-D.R_Ap j x, ?_⟩
      have := LinearMap.congr_fun (D.u_p_anti j) x
      simp only [LinearMap.comp_apply, LinearMap.neg_apply] at this
      rw [map_neg, ← this]
    have hin_k : ∀ x ∈ LinearMap.ker (D.gysin_in_p (j + 2)), D.R_Ap (j + 2) x ∈ LinearMap.ker (D.gysin_in_p (j + 2)) := by
      intro x hx; rw [D.gysin_in_p_ker_succ j] at hx ⊢; exact hu_r x hx
    have hin_r : ∀ y ∈ LinearMap.range (D.gysin_in_p (j + 2)), D.R_Bp (j + 2) y ∈ LinearMap.range (D.gysin_in_p (j + 2)) := by
      rintro y ⟨x, rfl⟩; exact ⟨D.R_Ap (j + 2) x, (LinearMap.congr_fun (D.gysin_in_p_equiv (j + 2)) x).symm⟩
    have hout_k : ∀ x ∈ LinearMap.ker (D.gysin_out_p (j + 1)), D.R_Bp (j + 2) x ∈ LinearMap.ker (D.gysin_out_p (j + 1)) := by
      intro x hx; rw [D.gysin_exact_p (j + 1)] at hx ⊢; exact hin_r x hx
    have hout_r : ∀ y ∈ LinearMap.range (D.gysin_out_p (j + 1)), D.R_Ap (j + 1) y ∈ LinearMap.range (D.gysin_out_p (j + 1)) := by
      intro y hy; rw [D.gysin_out_p_range (j + 1)] at hy ⊢; exact hku_p_inv (j + 1) y hy
    have hu := invTrace_ker_sub_range_of_anti D.hchar (D.R_Ap_invol j) (D.R_Ap_invol (j + 2))
      (D.u_p j) (D.u_p_anti j) (hku_p_inv j) hu_r
    have hin := invTrace_ker_add_range D.hchar (D.R_Ap_invol (j + 2)) (D.R_Bp_invol (j + 2))
      (D.gysin_in_p (j + 2)) (D.gysin_in_p_equiv (j + 2)) hin_k hin_r
    have hout := invTrace_ker_sub_range_of_anti D.hchar (D.R_Bp_invol (j + 2)) (D.R_Ap_invol (j + 1))
      (D.gysin_out_p (j + 1)) (D.gysin_out_p_anti (j + 1)) hout_k hout_r
    have hc1 := invTrace_restrict_congr (D.R_Ap (j + 2)) (D.gysin_in_p_ker_succ j) hin_k hu_r
    have hc2 := invTrace_restrict_congr (D.R_Bp (j + 2)) (D.gysin_exact_p (j + 1)) hout_k hin_r
    have hc3 := invTrace_restrict_congr (D.R_Ap (j + 1)) (D.gysin_out_p_range (j + 1)) hout_r (hku_p_inv (j + 1))
    dsimp only [σup]; linarith
  have hBm_succ2 : ∀ j : ℕ,
      invTrace (D.R_Bm (j + 2)) =
        invTrace (D.R_Am (j + 2)) + invTrace (D.R_Am j) - σum j - σum (j + 1) := by
    intro j
    have hu_r : ∀ y ∈ LinearMap.range (D.u_m j), D.R_Am (j + 2) y ∈ LinearMap.range (D.u_m j) := by
      rintro y ⟨x, rfl⟩
      refine ⟨-D.R_Am j x, ?_⟩
      have := LinearMap.congr_fun (D.u_m_anti j) x
      simp only [LinearMap.comp_apply, LinearMap.neg_apply] at this
      rw [map_neg, ← this]
    have hin_k : ∀ x ∈ LinearMap.ker (D.gysin_in_m (j + 2)), D.R_Am (j + 2) x ∈ LinearMap.ker (D.gysin_in_m (j + 2)) := by
      intro x hx; rw [D.gysin_in_m_ker_succ j] at hx ⊢; exact hu_r x hx
    have hin_r : ∀ y ∈ LinearMap.range (D.gysin_in_m (j + 2)), D.R_Bm (j + 2) y ∈ LinearMap.range (D.gysin_in_m (j + 2)) := by
      rintro y ⟨x, rfl⟩; exact ⟨D.R_Am (j + 2) x, (LinearMap.congr_fun (D.gysin_in_m_equiv (j + 2)) x).symm⟩
    have hout_k : ∀ x ∈ LinearMap.ker (D.gysin_out_m (j + 1)), D.R_Bm (j + 2) x ∈ LinearMap.ker (D.gysin_out_m (j + 1)) := by
      intro x hx; rw [D.gysin_exact_m (j + 1)] at hx ⊢; exact hin_r x hx
    have hout_r : ∀ y ∈ LinearMap.range (D.gysin_out_m (j + 1)), D.R_Am (j + 1) y ∈ LinearMap.range (D.gysin_out_m (j + 1)) := by
      intro y hy; rw [D.gysin_out_m_range (j + 1)] at hy ⊢; exact hku_m_inv (j + 1) y hy
    have hu := invTrace_ker_sub_range_of_anti D.hchar (D.R_Am_invol j) (D.R_Am_invol (j + 2))
      (D.u_m j) (D.u_m_anti j) (hku_m_inv j) hu_r
    have hin := invTrace_ker_add_range D.hchar (D.R_Am_invol (j + 2)) (D.R_Bm_invol (j + 2))
      (D.gysin_in_m (j + 2)) (D.gysin_in_m_equiv (j + 2)) hin_k hin_r
    have hout := invTrace_ker_sub_range_of_anti D.hchar (D.R_Bm_invol (j + 2)) (D.R_Am_invol (j + 1))
      (D.gysin_out_m (j + 1)) (D.gysin_out_m_anti (j + 1)) hout_k hout_r
    have hc1 := invTrace_restrict_congr (D.R_Am (j + 2)) (D.gysin_in_m_ker_succ j) hin_k hu_r
    have hc2 := invTrace_restrict_congr (D.R_Bm (j + 2)) (D.gysin_exact_m (j + 1)) hout_k hin_r
    have hc3 := invTrace_restrict_congr (D.R_Am (j + 1)) (D.gysin_out_m_range (j + 1)) hout_r (hku_m_inv (j + 1))
    dsimp only [σum]; linarith
  -- Step 3: Triple sequence gives τ_+(j) - τ_-(j) = σK j + σK (j + 1), AND σK 0 = 0!
  have hσK0 : σK 0 = 0 := by
    have hi0_k : ∀ x ∈ LinearMap.ker (D.incl 0), D.R_AY 0 x ∈ LinearMap.ker (D.incl 0) := by
      intro x hx; rw [D.triple_incl_0_inj, Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]
    have hi0_r : ∀ y ∈ LinearMap.range (D.incl 0), D.R_Ap 0 y ∈ LinearMap.range (D.incl 0) := by
      intro y hy; rw [← D.triple_exact_Ap 0] at hy ⊢; exact hK_inv 0 y hy
    have hi0 := invTrace_ker_add_range D.hchar (D.R_AY_invol 0) (D.R_Ap_invol 0)
      (D.incl 0) (D.incl_equiv 0) hi0_k hi0_r
    rw [hAY_zero 0, invTrace_restrict_congr (D.R_AY 0) D.triple_incl_0_inj hi0_k (by simp),
      invTrace_bot, zero_add] at hi0
    have hc := invTrace_restrict_congr (D.R_Ap 0) (D.triple_exact_Ap 0).symm hi0_r (hK_inv 0)
    dsimp only [σK]; linarith
  have htau_diff : ∀ j : ℕ,
      invTrace (D.R_Ap j) - invTrace (D.R_Am j) = σK j + σK (j + 1) := by
    intro j
    have hres_r : ∀ y ∈ LinearMap.range (D.res j), D.R_Am j y ∈ LinearMap.range (D.res j) := by
      rintro y ⟨x, rfl⟩; exact ⟨D.R_Ap j x, (LinearMap.congr_fun (D.res_equiv j) x).symm⟩
    have hconn_k : ∀ x ∈ LinearMap.ker (D.conn j), D.R_Am j x ∈ LinearMap.ker (D.conn j) := by
      intro x hx; rw [D.triple_exact_Am j] at hx ⊢; exact hres_r x hx
    have hconn_r : ∀ y ∈ LinearMap.range (D.conn j), D.R_AY (j + 1) y ∈ LinearMap.range (D.conn j) := by
      rintro y ⟨x, rfl⟩; exact ⟨D.R_Am j x, (LinearMap.congr_fun (D.conn_equiv j) x).symm⟩
    have hincl_k : ∀ x ∈ LinearMap.ker (D.incl (j + 1)), D.R_AY (j + 1) x ∈ LinearMap.ker (D.incl (j + 1)) := by
      intro x hx; rw [D.triple_exact_AY j] at hx ⊢; exact hconn_r x hx
    have hincl_r : ∀ y ∈ LinearMap.range (D.incl (j + 1)), D.R_Ap (j + 1) y ∈ LinearMap.range (D.incl (j + 1)) := by
      intro y hy; rw [← D.triple_exact_Ap (j + 1)] at hy ⊢; exact hK_inv (j + 1) y hy
    have hres := invTrace_ker_add_range D.hchar (D.R_Ap_invol j) (D.R_Am_invol j)
      (D.res j) (D.res_equiv j) (hK_inv j) hres_r
    have hconn := invTrace_ker_add_range D.hchar (D.R_Am_invol j) (D.R_AY_invol (j + 1))
      (D.conn j) (D.conn_equiv j) hconn_k hconn_r
    have hincl := invTrace_ker_add_range D.hchar (D.R_AY_invol (j + 1)) (D.R_Ap_invol (j + 1))
      (D.incl (j + 1)) (D.incl_equiv (j + 1)) hincl_k hincl_r
    have hc1 := invTrace_restrict_congr (D.R_Am j) (D.triple_exact_Am j) hconn_k hres_r
    have hc2 := invTrace_restrict_congr (D.R_AY (j + 1)) (D.triple_exact_AY j) hincl_k hconn_r
    have hc3 := invTrace_restrict_congr (D.R_Ap (j + 1)) (D.triple_exact_Ap (j + 1)).symm hincl_r (hK_inv (j + 1))
    have hAY0 := hAY_zero (j + 1)
    dsimp only [σK]; linarith
  -- Step 4: σK j = 0 whenever j % 2 = 1 - ε % 2
  have hσK_zero_bar : ∀ j : ℕ, j % 2 = 1 - ε % 2 → σK j = 0 := by
    intro j hpar
    have hbot : LinearMap.ker (D.res j) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      obtain ⟨m, hm⟩ := D.ker_res_torsion j x hx
      have hinj : ∀ n : ℕ, Function.Injective (iterU D.A_plus D.u_p n j) := by
        intro n
        induction n with
        | zero => exact Function.injective_id
        | succ n ih =>
          have hpar_n : (j + 2 * n) % 2 = 1 - ε % 2 := by omega
          have hu_inj : Function.Injective (D.u_p (j + 2 * n)) :=
            LinearMap.ker_eq_bot.mp (D.good_p (j + 2 * n) hpar_n)
          exact hu_inj.comp ih
      exact hinj m (by rw [hm, map_zero])
    dsimp only [σK]
    rw [invTrace_restrict_congr (D.R_Ap j) hbot (hK_inv j) (by simp)]
    exact invTrace_bot _ _
  -- Step 5: Split q = 0, 1, 2, or r + 3!
  match q with
  | 0 =>
    simp only [traceDiff]
    have htd := htau_diff 0
    have hz1 := hσK_zero_bar 1 (by omega)
    linarith [hBp0, hBm0, htd, hσK0, hz1]
  | 1 =>
    simp only [traceDiff]
    have htd0 := htau_diff 0
    have htd1 := htau_diff 1
    have hup0 := hσup_zero 0 (by omega)
    have hum0 := hσum_zero 0 (by omega)
    have hz2 := hσK_zero_bar 2 (by omega)
    linarith [hBp0, hBm0, hBp1, hBm1, htd0, htd1, hup0, hum0, hσK0, hz2]
  | 2 =>
    simp only [traceDiff]
    have htd0 := htau_diff 0
    have htd1 := htau_diff 1
    have htd2 := htau_diff 2
    have hup1 := hσup_zero 1 (by omega)
    have hum1 := hσum_zero 1 (by omega)
    have hz3 := hσK_zero_bar 3 (by omega)
    linarith [hBp1, hBm1, hBp_succ2 0, hBm_succ2 0, htd0, htd1, htd2, hup1, hum1, hσK0, hz3]
  | r + 3 =>
    simp only [traceDiff]
    have htd0 := htau_diff r
    have htd1 := htau_diff (r + 1)
    have htd2 := htau_diff (r + 2)
    have htd3 := htau_diff (r + 3)
    have hup_r := hσup_zero r (by omega)
    have hup_r2 := hσup_zero (r + 2) (by omega)
    have hum_r := hσum_zero r (by omega)
    have hum_r2 := hσum_zero (r + 2) (by omega)
    have hz_r := hσK_zero_bar r (by omega)
    have hz_r4 := hσK_zero_bar (r + 4) (by omega)
    have hp1 := hBp_succ2 r
    have hp2 := hBp_succ2 (r + 1)
    have hm1 := hBm_succ2 r
    have hm2 := hBm_succ2 (r + 1)
    linarith

/-- Lemma 4.3 (part 2, general crossing): each label affects at most `2n + 3` degrees. -/
theorem lemma_4_3_odd_cross_general_proof (n m_c : ℕ) (I : Fin m_c → ℕ)
    (changed : Set ℕ)
    (hsupp : ∀ q ∈ changed, ∃ r : Fin m_c, I r ≤ q + 1 ∧ q ≤ I r + 2 * n + 1) :
    changed.Finite ∧ Set.ncard changed ≤ (2 * n + 3) * m_c := by
  classical
  let U : Finset ℕ := (Finset.univ : Finset (Fin m_c)).biUnion
    (fun r => Finset.Icc (I r - 1) (I r + 2 * n + 1))
  have hsub : changed ⊆ (U : Set ℕ) := by
    intro q hq
    obtain ⟨r, h1, h2⟩ := hsupp q hq
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨r, Finset.mem_univ r, Finset.mem_Icc.mpr ⟨by omega, h2⟩⟩
  refine ⟨U.finite_toSet.subset hsub, ?_⟩
  calc Set.ncard changed
      ≤ Set.ncard (U : Set ℕ) := Set.ncard_le_ncard hsub U.finite_toSet
    _ = U.card := Set.ncard_coe_finset U
    _ ≤ ∑ r : Fin m_c, (Finset.Icc (I r - 1) (I r + 2 * n + 1)).card := Finset.card_biUnion_le
    _ ≤ ∑ _r : Fin m_c, (2 * n + 3) := by
        refine Finset.sum_le_sum (fun r _ => ?_)
        simp only [Nat.card_Icc]
        omega
    _ = (2 * n + 3) * m_c := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Helper: bound on head labels `(i, m)` (`i ∈ H`) up to `2X` whose event divided by `p`
is also an event. -/
private lemma odd_head_p_labels_card {ι : Type*} (S : PrimeSpectrum ι)
    (hconv : ReciprocalSumConverges S) (H : Finset ι) (p : ℕ) (hp : 1 ≤ p)
    (X : ℝ) (hX : 0 ≤ X) :
    let L_head_p : Set (ι × ℕ) :=
      {q : ι × ℕ | q.1 ∈ H ∧ 1 ≤ q.2 ∧ (q.2 : ℝ) * S.ℓ q.1 ≤ 2 * X ∧
        ((q.2 : ℝ) * S.ℓ q.1) / (p : ℝ) ∈ EventSet S}
    L_head_p.Finite ∧
      (Set.ncard L_head_p : ℝ) ≤ (H.card : ℝ) * ((2 * X / (p : ℝ)) * totalRecipSum S) := by
  classical
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hp)
  let L_head_p : Set (ι × ℕ) :=
    {q : ι × ℕ | q.1 ∈ H ∧ 1 ≤ q.2 ∧ (q.2 : ℝ) * S.ℓ q.1 ≤ 2 * X ∧
      ((q.2 : ℝ) * S.ℓ q.1) / (p : ℝ) ∈ EventSet S}
  have hLabP := labelSet_bound_aux S hconv (2 * X / (p : ℝ)) (by positivity)
  have hEvP_fin : (EventSet S ∩ Set.Iic (2 * X / (p : ℝ))).Finite :=
    eventSet_Iic_finite S hconv (2 * X / (p : ℝ))
  have hEvP_card : (Set.ncard (EventSet S ∩ Set.Iic (2 * X / (p : ℝ))) : ℝ) ≤
      (2 * X / (p : ℝ)) * totalRecipSum S := by
    have hsub : EventSet S ∩ Set.Iic (2 * X / (p : ℝ)) ⊆
        (fun q : ι × ℕ => (q.2 : ℝ) * S.ℓ q.1) '' LabelSetUpTo S (2 * X / (p : ℝ)) := by
      rintro c ⟨⟨i, m, hm, rfl⟩, hc⟩
      exact ⟨(i, m), ⟨hm, hc⟩, rfl⟩
    have h1 : Set.ncard (EventSet S ∩ Set.Iic (2 * X / (p : ℝ))) ≤
        Set.ncard (LabelSetUpTo S (2 * X / (p : ℝ))) :=
      le_trans (Set.ncard_le_ncard hsub (hLabP.1.image _)) (Set.ncard_image_le hLabP.1)
    exact le_trans (by exact_mod_cast h1) hLabP.2
  have hHeadP_fin : L_head_p.Finite :=
    (labelSet_bound_aux S hconv (2 * X) (by linarith)).1.subset (fun _ h => ⟨h.2.1, h.2.2.1⟩)
  refine ⟨hHeadP_fin, ?_⟩
  let f : ι × ℕ → ι × ℝ := fun q => (q.1, ((q.2 : ℝ) * S.ℓ q.1) / (p : ℝ))
  have hinj : Set.InjOn f L_head_p := by
    intro q₁ _ q₂ _ heq
    have h1 : q₁.1 = q₂.1 := (Prod.mk.inj heq).1
    have h2 : ((q₁.2 : ℝ) * S.ℓ q₁.1) / (p : ℝ) = ((q₂.2 : ℝ) * S.ℓ q₂.1) / (p : ℝ) :=
      (Prod.mk.inj heq).2
    rw [h1] at h2
    have h3 : (q₁.2 : ℝ) * S.ℓ q₂.1 = (q₂.2 : ℝ) * S.ℓ q₂.1 :=
      (div_left_inj' (ne_of_gt hpR)).mp h2
    have hm : (q₁.2 : ℝ) = (q₂.2 : ℝ) := mul_right_cancel₀ (ne_of_gt (S.pos q₂.1)) h3
    exact Prod.ext h1 (Nat.cast_injective hm)
  have himg : f '' L_head_p ⊆ (H : Set ι) ×ˢ (EventSet S ∩ Set.Iic (2 * X / (p : ℝ))) := by
    rintro _ ⟨⟨i, m⟩, ⟨hiH, _, hm2X, hEv⟩, rfl⟩
    exact ⟨hiH, hEv, div_le_div_of_nonneg_right hm2X hpR.le⟩
  have hnat : Set.ncard L_head_p ≤ H.card * Set.ncard (EventSet S ∩ Set.Iic (2 * X / (p : ℝ))) := by
    calc Set.ncard L_head_p
        = hHeadP_fin.toFinset.card := by
            rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      _ = (hHeadP_fin.toFinset.image f).card := by
            refine (Finset.card_image_of_injOn ?_).symm
            intro a ha b hb h
            exact hinj (hHeadP_fin.mem_toFinset.mp ha) (hHeadP_fin.mem_toFinset.mp hb) h
      _ = Set.ncard (f '' L_head_p) := by
            rw [← Set.ncard_coe_finset, Finset.coe_image, Set.Finite.coe_toFinset]
      _ ≤ Set.ncard ((H : Set ι) ×ˢ (EventSet S ∩ Set.Iic (2 * X / (p : ℝ)))) :=
          Set.ncard_le_ncard himg (H.finite_toSet.prod hEvP_fin)
      _ = H.card * Set.ncard (EventSet S ∩ Set.Iic (2 * X / (p : ℝ))) := by
          rw [Set.ncard_prod, Set.ncard_coe_finset]
  calc (Set.ncard L_head_p : ℝ)
      ≤ (H.card : ℝ) * (Set.ncard (EventSet S ∩ Set.Iic (2 * X / (p : ℝ))) : ℝ) := by
        exact_mod_cast hnat
    _ ≤ (H.card : ℝ) * ((2 * X / (p : ℝ)) * totalRecipSum S) :=
        mul_le_mul_of_nonneg_left hEvP_card (Nat.cast_nonneg _)

/-- Helper: existence of a large finite set of changed degrees in `𝒟` below `b`. -/
private lemma odd_changed_degrees_lower {ι : Type*} (M : OddPrimeManifoldData ι)
    (hconv : ReciprocalSumConverges M.idxData.S) (p : ℕ) (hp_prime : Nat.Prime p) (hp0 : M.p0 ≤ p)
    (K_codim : ℕ) (X b : ℝ) (hb_ge : X ≤ b) (hb_reg : IsRegular M.idxData.S b)
    (hb_codim : M.fullCodim p b ≤ K_codim)
    (O_const : ℝ)
    (hO_def : O_const = (M.q0 : ℝ) / (M.g : ℝ) + (M.q_min : ℝ) / (M.g : ℝ) +
      |M.E_p p| / ((M.g : ℝ) * M.C) + (K_codim : ℝ) + 5)
    (hX_big : 8 * (M.g : ℝ) * M.C * (O_const + 1) ≤ X) :
    ∃ Q_cand : Finset ℕ,
      (∀ q ∈ Q_cand, q % 2 = M.ε % 2 ∧ M.J_p p b q ≠ M.J_p p M.a0 q) ∧
      X / ((M.g : ℝ) * M.C) - O_const ≤ (Q_cand.card : ℝ) := by
  classical
  have hg_pos : (0 : ℝ) < (M.g : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one M.hg)
  have hC_pos : 0 < M.C := M.hC
  have hO_nn : 0 ≤ O_const := by rw [hO_def]; positivity
  obtain ⟨badQ, hbadQ_card, hbadQ_prop⟩ := M.J_b_eq_inf_except hconv p hp_prime hp0 b hb_reg
  let numX : ℝ := (X - M.E_p p - M.C * (M.q0 : ℝ)) / (M.C * (M.g : ℝ))
  have hnumX_ge2 : 2 ≤ numX := by
    dsimp only [numX]
    rw [le_div_iff₀ (by positivity)]
    have h1 : M.E_p p ≤ |M.E_p p| := le_abs_self _
    have hq0_eq : M.C * (M.q0 : ℝ) = (M.g : ℝ) * M.C * ((M.q0 : ℝ) / (M.g : ℝ)) := by
      field_simp [ne_of_gt hg_pos]
    have hE_eq : |M.E_p p| = (M.g : ℝ) * M.C * (|M.E_p p| / ((M.g : ℝ) * M.C)) := by
      field_simp [ne_of_gt hg_pos, ne_of_gt hC_pos]
    have hO_ge : (M.g : ℝ) * M.C * O_const ≥
        M.C * (M.q0 : ℝ) + |M.E_p p| + 5 * ((M.g : ℝ) * M.C) := by
      rw [hO_def]
      have h1' : 0 ≤ (M.g : ℝ) * M.C * ((M.q_min : ℝ) / (M.g : ℝ) + (K_codim : ℝ)) := by positivity
      linarith
    have hgC : 0 < (M.g : ℝ) * M.C := mul_pos hg_pos hC_pos
    nlinarith [hX_big, hO_ge, hO_nn, hgC, h1]
  let k_min : ℕ := M.q_min / M.g + 1
  let k_max : ℕ := Nat.floor numX - 1
  let Q_cand : Finset ℕ := ((Finset.Icc k_min k_max).image (fun k => M.q0 + M.g * k)) \ badQ
  have hfl_ge2 : 2 ≤ Nat.floor numX := Nat.le_floor hnumX_ge2
  refine ⟨Q_cand, ?_, ?_⟩
  · intro q hq
    rw [Finset.mem_sdiff, Finset.mem_image] at hq
    obtain ⟨⟨k, hkI, rfl⟩, hq_not_bad⟩ := hq
    have hpar : (M.q0 + M.g * k) % 2 = M.ε % 2 := by
      have h1 := M.hq0_parity
      have hgk : (M.g * k) % 2 = 0 := by rw [Nat.mul_mod, M.hg_even, zero_mul, Nat.zero_mod]
      omega
    refine ⟨hpar, ?_⟩
    have hq_ge : M.q_min ≤ M.q0 + M.g * k := by
      have hk_ge : M.q_min / M.g + 1 ≤ k := (Finset.mem_Icc.mp hkI).1
      have hg_pos_nat : 0 < M.g := lt_of_lt_of_le Nat.zero_lt_one M.hg
      have hdiv := Nat.div_add_mod M.q_min M.g
      have hmod := Nat.mod_lt M.q_min hg_pos_nat
      have hmul : M.g * (M.q_min / M.g + 1) ≤ M.g * k := Nat.mul_le_mul_left M.g hk_ge
      rw [mul_add, mul_one] at hmul
      omega
    have hq_lt_b : M.C * ((M.q0 + M.g * k : ℕ) : ℝ) + M.E_p p < b := by
      have hk_le : k ≤ k_max := (Finset.mem_Icc.mp hkI).2
      have hk_lt_num : (k : ℝ) < numX := by
        have h1 : (k : ℝ) + 1 ≤ (Nat.floor numX : ℝ) := by
          exact_mod_cast (show k + 1 ≤ Nat.floor numX by dsimp only [k_max] at hk_le; omega)
        have h2 := Nat.floor_le (by linarith : 0 ≤ numX)
        linarith
      have hmul : (k : ℝ) * (M.C * (M.g : ℝ)) < X - M.E_p p - M.C * (M.q0 : ℝ) :=
        (lt_div_iff₀ (by positivity : 0 < M.C * (M.g : ℝ))).mp hk_lt_num
      push_cast
      linarith [hb_ge]
    have hEq := hbadQ_prop k hq_ge hq_lt_b hq_not_bad
    rw [hEq, M.J_a0_zero p hp_prime hp0 _ hq_ge]
    exact M.J_inf_nonzero p hp_prime hp0 k
  · have hinj : Function.Injective (fun k : ℕ => M.q0 + M.g * k) := by
      intro k₁ k₂ h
      exact Nat.eq_of_mul_eq_mul_left (lt_of_lt_of_le Nat.zero_lt_one M.hg) (Nat.add_left_cancel h)
    have hcard_img : ((Finset.Icc k_min k_max).image (fun k => M.q0 + M.g * k)).card =
        (Finset.Icc k_min k_max).card := Finset.card_image_of_injective _ hinj
    have hsdiff : (Finset.Icc k_min k_max).card - badQ.card ≤ Q_cand.card := by
      rw [← hcard_img]
      exact Finset.le_card_sdiff badQ _
    have hIcc_card : (k_max : ℝ) - (k_min : ℝ) ≤ ((Finset.Icc k_min k_max).card : ℝ) := by
      rw [Nat.card_Icc]
      by_cases hle : k_min ≤ k_max
      · rw [show k_max + 1 - k_min = (k_max - k_min) + 1 by omega]
        push_cast [hle]
        linarith
      · push Not at hle
        have : (k_max : ℝ) < (k_min : ℝ) := by exact_mod_cast hle
        linarith [Nat.cast_nonneg (α := ℝ) (k_max + 1 - k_min)]
    have hfl_gt : numX - 1 < (Nat.floor numX : ℝ) := Nat.sub_one_lt_floor numX
    have hkmax_R : (k_max : ℝ) = (Nat.floor numX : ℝ) - 1 := by
      dsimp only [k_max]
      rw [Nat.cast_sub (by omega : 1 ≤ Nat.floor numX)]
      norm_num
    have hbad_le : (badQ.card : ℝ) ≤ (K_codim : ℝ) := by
      exact_mod_cast le_trans hbadQ_card hb_codim
    have hQ_ge_sub : ((Finset.Icc k_min k_max).card : ℝ) - (badQ.card : ℝ) ≤ (Q_cand.card : ℝ) := by
      by_cases hle : badQ.card ≤ (Finset.Icc k_min k_max).card
      · have : (((Finset.Icc k_min k_max).card - badQ.card : ℕ) : ℝ) ≤ (Q_cand.card : ℝ) := by
          exact_mod_cast hsdiff
        rwa [Nat.cast_sub hle] at this
      · push Not at hle
        have : ((Finset.Icc k_min k_max).card : ℝ) < (badQ.card : ℝ) := by exact_mod_cast hle
        linarith [Nat.cast_nonneg (α := ℝ) Q_cand.card]
    have hfrac : numX =
        X / ((M.g : ℝ) * M.C) - M.E_p p / ((M.g : ℝ) * M.C) - (M.q0 : ℝ) / (M.g : ℝ) := by
      dsimp only [numX]
      field_simp [ne_of_gt hg_pos, ne_of_gt hC_pos]
    have hE_abs : M.E_p p / ((M.g : ℝ) * M.C) ≤ |M.E_p p| / ((M.g : ℝ) * M.C) :=
      div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
    have hkmin_le : (k_min : ℝ) ≤ (M.q_min : ℝ) / (M.g : ℝ) + 1 := by
      dsimp only [k_min]
      push_cast
      gcongr
      exact Nat.cast_div_le
    rw [hO_def]
    linarith

/-- Proposition 4.4: In the one rational generator case with `n ≥ 4`,
the sum of reciprocal prime lengths diverges. -/
theorem proposition_4_4_odd_conclusion_proof {ι : Type*}
    (M : OddPrimeManifoldData ι) :
    ¬ ReciprocalSumConverges M.idxData.S := by
  classical
  intro hconv
  let S := M.idxData.S
  let n := M.idxData.n
  let S_tot := totalRecipSum S
  have hStot_nn : 0 ≤ S_tot := totalRecipSum_nonneg S
  have hg_pos : (0 : ℝ) < (M.g : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one M.hg)
  have hC_pos : 0 < M.C := M.hC
  have h2n3_pos : (0 : ℝ) < 2 * (n : ℝ) + 3 := by positivity
  obtain ⟨H, hH⟩ := exists_head_tailRecipSum_lt S hconv
    (by positivity : 0 < 1 / (8 * (2 * (n : ℝ) + 3) * (M.g : ℝ) * M.C))
  obtain ⟨P_min, hP_min⟩ := exists_nat_gt
    (8 * (2 * (n : ℝ) + 3) * (M.g : ℝ) * M.C * ((H.card : ℝ) * S_tot + 1))
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max (max 3 M.p0) P_min)
  have hp2 : 2 ≤ p := by
    have := le_trans (le_trans (le_max_left 3 M.p0) (le_max_left _ P_min)) hp_ge; omega
  have hp0 : M.p0 ≤ p := le_trans (le_trans (le_max_right 3 M.p0) (le_max_left _ P_min)) hp_ge
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 1 ≤ p) (by omega))
  have hp_bound : 2 * (2 * (n : ℝ) + 3) * ((H.card : ℝ) * S_tot / (p : ℝ)) <
      1 / (4 * (M.g : ℝ) * M.C) := by
    have hPgt : 8 * (2 * (n : ℝ) + 3) * (M.g : ℝ) * M.C * ((H.card : ℝ) * S_tot + 1) < (p : ℝ) :=
      lt_of_lt_of_le hP_min (by exact_mod_cast (le_trans (le_max_right _ P_min) hp_ge))
    rw [lt_div_iff₀ (by positivity : 0 < 4 * (M.g : ℝ) * M.C)]
    have h1 : 2 * (2 * (n : ℝ) + 3) * ((H.card : ℝ) * S_tot / (p : ℝ)) *
        (4 * (M.g : ℝ) * M.C) =
        (8 * (2 * (n : ℝ) + 3) * (M.g : ℝ) * M.C * ((H.card : ℝ) * S_tot)) / (p : ℝ) := by ring
    rw [h1, div_lt_one hpR]
    have h2 : 0 ≤ 8 * (2 * (n : ℝ) + 3) * (M.g : ℝ) * M.C := by positivity
    nlinarith
  have hH_bound : 2 * (2 * (n : ℝ) + 3) * tailRecipSum S H < 1 / (4 * (M.g : ℝ) * M.C) := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < 8 * (2 * (n : ℝ) + 3) * (M.g : ℝ) * M.C)).mp hH
    rw [lt_div_iff₀ (by positivity : 0 < 4 * (M.g : ℝ) * M.C)]
    nlinarith
  have hfull_tight : IsTight (M.fullCodim p) :=
    lemma_4_2_odd_codim_tight_proof S hconv M.localRank M.rank_bounded_per_prime
      (M.D_p p) (M.hD_p p hp_prime hp0) (M.fullCodim p) (M.fullCodim_le_strip hconv p hp_prime hp0)
  have hT_tight : IsTight (M.T_p p) := by
    intro ε hε
    obtain ⟨K, X₀, hKX⟩ := hfull_tight ε hε
    refine ⟨K, X₀, fun X hX => le_trans (measure_mono ?_) (hKX X hX)⟩
    intro a ⟨haI, haK⟩
    exact ⟨haI, lt_of_lt_of_le haK (M.T_le_full p hp_prime hp0 a)⟩
  obtain ⟨K_codim, X_tight, hK_tight⟩ := hfull_tight (1 / 2) (by norm_num)
  let ε_dil : ℝ := 1 / (8 * (2 * (n : ℝ) + 3) * (M.g : ℝ) * M.C)
  have hε_dil : 0 < ε_dil := by positivity
  obtain ⟨X_dil, hX_dil⟩ := lemma_2_3_dilation_proof S hconv (M.T_p p) p hp2
    (M.T_const hconv p hp_prime hp0) hT_tight (M.T_dilation hconv p hp_prime hp0) ε_dil hε_dil
  let O_const : ℝ := (M.q0 : ℝ) / (M.g : ℝ) + (M.q_min : ℝ) / (M.g : ℝ) +
    |M.E_p p| / ((M.g : ℝ) * M.C) + (K_codim : ℝ) + 5
  obtain ⟨X, hX_tight, hX_dil2, hX_a0, hX1, hX_big⟩ :
      ∃ X : ℝ, X_tight ≤ X ∧ X_dil ≤ 2 * X ∧ M.a0 ≤ X ∧ 1 ≤ X ∧
        8 * (M.g : ℝ) * M.C * (O_const + 1) ≤ X := by
    refine ⟨max (max (max X_tight (X_dil / 2)) (max M.a0 1)) (8 * (M.g : ℝ) * M.C * (O_const + 1)),
      ?_, ?_, ?_, ?_, le_max_right _ _⟩
    · exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    · have : X_dil / 2 ≤ max (max (max X_tight (X_dil / 2)) (max M.a0 1))
          (8 * (M.g : ℝ) * M.C * (O_const + 1)) :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
      linarith
    · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
    · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  obtain ⟨b, hbI, hb_reg, hb_codim⟩ :
      ∃ b : ℝ, b ∈ Set.Icc X (2 * X) ∧ IsRegular S b ∧ M.fullCodim p b ≤ K_codim := by
    by_contra hnone
    push Not at hnone
    have hsub : Set.Icc X (2 * X) ⊆
        {a : ℝ | a ∈ Set.Icc X (2 * X) ∧ K_codim < M.fullCodim p a} ∪ EventSet S := by
      intro a haI
      by_cases hEv : a ∈ EventSet S
      · exact Or.inr hEv
      · left
        have hreg : IsRegular S a := ⟨by linarith [haI.1, hX1], hEv⟩
        exact ⟨haI, hnone a haI hreg⟩
    have hEv0 : volume (EventSet S) = 0 := (eventSet_countable S hconv).measure_zero volume
    have hvol_le : volume (Set.Icc X (2 * X)) ≤ ENNReal.ofReal ((1 / 2) * X) := by
      calc volume (Set.Icc X (2 * X))
          ≤ volume {a : ℝ | a ∈ Set.Icc X (2 * X) ∧ K_codim < M.fullCodim p a} +
              volume (EventSet S) :=
            le_trans (measure_mono hsub) (measure_union_le _ _)
        _ ≤ ENNReal.ofReal ((1 / 2) * X) := by rw [hEv0, add_zero]; exact hK_tight X hX_tight
    rw [Real.volume_Icc, show 2 * X - X = X by ring] at hvol_le
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hvol_le
    linarith
  obtain ⟨Q_cand, hQ_changed, hQ_lower⟩ :=
    odd_changed_degrees_lower M hconv p hp_prime hp0 K_codim X b hbI.1 hb_reg hb_codim
      O_const rfl hX_big
  have hBad := hX_dil (2 * X) hX_dil2
  have hTail := tail_label_bound_aux S hconv H (2 * X) (by linarith)
  obtain ⟨hHeadP_fin, hHeadP_card⟩ :=
    odd_head_p_labels_card S hconv H p (by omega) X (by linarith)
  let L_all : Finset (ι × ℕ) := hBad.1.toFinset ∪ hTail.1.toFinset ∪ hHeadP_fin.toFinset
  have hQ_sub : Q_cand ⊆ L_all.biUnion (fun q => Finset.Icc (M.idxData.I q.1 q.2 - 1)
      (M.idxData.I q.1 q.2 + 2 * n + 1)) := by
    intro q hq
    obtain ⟨hpar, hne⟩ := hQ_changed q hq
    obtain ⟨i, m, hm1, _, hmb, hbad_or_p, hI1, hI2⟩ :=
      M.trace_change_hit hconv p hp_prime hp0 b hb_reg (le_trans hX_a0 hbI.1) q hpar hne
    have hm2X : (m : ℝ) * S.ℓ i ≤ 2 * X := le_trans hmb.le hbI.2
    have hmem_all : (i, m) ∈ L_all := by
      rcases hbad_or_p with hbad | hp_ev
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (hBad.1.mem_toFinset.mpr ⟨hm1, hm2X, hbad⟩))
      · by_cases hiH : i ∈ H
        · exact Finset.mem_union_right _
            (hHeadP_fin.mem_toFinset.mpr ⟨hiH, hm1, hm2X, hp_ev⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (hTail.1.mem_toFinset.mpr ⟨hiH, hm1, hm2X⟩))
    rw [Finset.mem_biUnion]
    refine ⟨(i, m), hmem_all, ?_⟩
    dsimp only
    exact Finset.mem_Icc.mpr ⟨by omega, hI2⟩
  have hQ_upper_nat : Q_cand.card ≤ (2 * n + 3) * L_all.card := by
    calc Q_cand.card
        ≤ (L_all.biUnion (fun q => Finset.Icc (M.idxData.I q.1 q.2 - 1)
            (M.idxData.I q.1 q.2 + 2 * n + 1))).card := Finset.card_le_card hQ_sub
      _ ≤ ∑ q ∈ L_all, (Finset.Icc (M.idxData.I q.1 q.2 - 1)
            (M.idxData.I q.1 q.2 + 2 * n + 1)).card := Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ L_all, (2 * n + 3) := by
          refine Finset.sum_le_sum (fun q _ => ?_)
          rw [Nat.card_Icc]; omega
      _ = (2 * n + 3) * L_all.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hLall_card : (L_all.card : ℝ) ≤
      ε_dil * (2 * X) + 2 * X * tailRecipSum S H + (H.card : ℝ) * ((2 * X / (p : ℝ)) * S_tot) := by
    have hnat : L_all.card ≤
        hBad.1.toFinset.card + hTail.1.toFinset.card + hHeadP_fin.toFinset.card :=
      le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h1 : (hBad.1.toFinset.card : ℝ) ≤ ε_dil * (2 * X) := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; exact hBad.2
    have h2 : (hTail.1.toFinset.card : ℝ) ≤ 2 * X * tailRecipSum S H := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; exact hTail.2
    have h3 : (hHeadP_fin.toFinset.card : ℝ) ≤ (H.card : ℝ) * ((2 * X / (p : ℝ)) * S_tot) := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; exact hHeadP_card
    have hR : (L_all.card : ℝ) ≤
        (hBad.1.toFinset.card : ℝ) + (hTail.1.toFinset.card : ℝ) + (hHeadP_fin.toFinset.card : ℝ) := by
      exact_mod_cast hnat
    linarith [hR, h1, h2, h3]
  have hQ_upper : (Q_cand.card : ℝ) ≤ (2 * (n : ℝ) + 3) *
      (ε_dil * (2 * X) + 2 * X * tailRecipSum S H + (H.card : ℝ) * ((2 * X / (p : ℝ)) * S_tot)) := by
    have h1 : (Q_cand.card : ℝ) ≤ (2 * (n : ℝ) + 3) * (L_all.card : ℝ) := by
      exact_mod_cast hQ_upper_nat
    exact le_trans h1 (mul_le_mul_of_nonneg_left hLall_card (by positivity))
  have hXpos : 0 < X := by linarith
  have hterm1 : (2 * (n : ℝ) + 3) * (ε_dil * (2 * X)) = X / (4 * (M.g : ℝ) * M.C) := by
    dsimp only [ε_dil]
    field_simp [ne_of_gt hg_pos, ne_of_gt hC_pos, ne_of_gt h2n3_pos]
    ring
  have hterm2 : (2 * (n : ℝ) + 3) * (2 * X * tailRecipSum S H) < X / (4 * (M.g : ℝ) * M.C) := by
    have hmul := mul_lt_mul_of_pos_right hH_bound hXpos
    have hlhs : (2 * (n : ℝ) + 3) * (2 * X * tailRecipSum S H) =
        2 * (2 * (n : ℝ) + 3) * tailRecipSum S H * X := by ring
    have hrhs : 1 / (4 * (M.g : ℝ) * M.C) * X = X / (4 * (M.g : ℝ) * M.C) := by ring
    linarith [hmul, hlhs, hrhs]
  have hterm3 : (2 * (n : ℝ) + 3) * ((H.card : ℝ) * ((2 * X / (p : ℝ)) * S_tot)) <
      X / (4 * (M.g : ℝ) * M.C) := by
    have hmul := mul_lt_mul_of_pos_right hp_bound hXpos
    have hlhs : (2 * (n : ℝ) + 3) * ((H.card : ℝ) * ((2 * X / (p : ℝ)) * S_tot)) =
        2 * (2 * (n : ℝ) + 3) * ((H.card : ℝ) * S_tot / (p : ℝ)) * X := by ring
    have hrhs : 1 / (4 * (M.g : ℝ) * M.C) * X = X / (4 * (M.g : ℝ) * M.C) := by ring
    linarith [hmul, hlhs, hrhs]
  have hO_lt : O_const < X / (8 * (M.g : ℝ) * M.C) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [hX_big, hg_pos, hC_pos]
  have hQ_upper_strict : (Q_cand.card : ℝ) < 3 * X / (4 * (M.g : ℝ) * M.C) := by
    have h1 : (2 * (n : ℝ) + 3) *
        (ε_dil * (2 * X) + 2 * X * tailRecipSum S H + (H.card : ℝ) * ((2 * X / (p : ℝ)) * S_tot)) =
        (2 * (n : ℝ) + 3) * (ε_dil * (2 * X)) +
        (2 * (n : ℝ) + 3) * (2 * X * tailRecipSum S H) +
        (2 * (n : ℝ) + 3) * ((H.card : ℝ) * ((2 * X / (p : ℝ)) * S_tot)) := by ring
    have h3 : X / (4 * (M.g : ℝ) * M.C) + X / (4 * (M.g : ℝ) * M.C) + X / (4 * (M.g : ℝ) * M.C) =
        3 * X / (4 * (M.g : ℝ) * M.C) := by ring
    linarith [hQ_upper, h1, h3, hterm1, hterm2, hterm3]
  have hQ_lower_strict : 7 * X / (8 * (M.g : ℝ) * M.C) < (Q_cand.card : ℝ) := by
    have h4 : X / ((M.g : ℝ) * M.C) - X / (8 * (M.g : ℝ) * M.C) = 7 * X / (8 * (M.g : ℝ) * M.C) := by
      ring
    linarith [hQ_lower, hO_lt, h4]
  have hfinal : 3 * X / (4 * (M.g : ℝ) * M.C) < 7 * X / (8 * (M.g : ℝ) * M.C) := by
    have h5 : 7 * X / (8 * (M.g : ℝ) * M.C) - 3 * X / (4 * (M.g : ℝ) * M.C) =
        X / (8 * (M.g : ℝ) * M.C) := by ring
    have h6 : 0 < X / (8 * (M.g : ℝ) * M.C) := by positivity
    linarith [h5, h6]
  exact absurd (lt_trans hQ_upper_strict (lt_trans hfinal hQ_lower_strict)) (lt_irrefl _)

end GeodesicReciprocal
