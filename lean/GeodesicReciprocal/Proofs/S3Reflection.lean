-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import GeodesicReciprocal.Defs.S3Reflection
public import GeodesicReciprocal.Proofs.DilationWeyl
public import GeodesicReciprocal.Proofs.OddPrime
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

namespace GeodesicReciprocal

open MeasureTheory Set Filter DilationWeyl OddPrime

section S3FarCrossing

/-- Lemma 5.1 (far-event monotonicity): At a far crossing, `Φ_j^+ ≤ Φ_j^-`. -/
theorem lemma_5_1_far_crossing_mono_proof (D : S3FarCrossingData) :
    D.phiPlus ≤ D.phiMinus := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  -- Define the key dimensions
  let c := Module.finrank (ZMod 2) D.Cf
  let r := Module.finrank (ZMod 2) (LinearMap.range D.dL)
  let rJ := Module.finrank (ZMod 2) (LinearMap.range (D.dL.comp D.pi_m_J))
  let rJ1 := Module.finrank (ZMod 2) (LinearMap.range (D.dL.comp D.pi_m_J1))
  let lM := Module.finrank (ZMod 2) D.L_minus
  let lP := Module.finrank (ZMod 2) D.L_plus
  let eMJ := Module.finrank (ZMod 2) (LinearMap.range D.pi_m_J)
  let ePJ := Module.finrank (ZMod 2) (LinearMap.range D.pi_p_J)
  let eMJ1 := Module.finrank (ZMod 2) (LinearMap.range D.pi_m_J1)
  let ePJ1 := Module.finrank (ZMod 2) (LinearMap.range D.pi_p_J1)
  let aMJ := Module.finrank (ZMod 2) D.A_minus_J
  let aPJ := Module.finrank (ZMod 2) D.A_plus_J
  let kMJ := Module.finrank (ZMod 2) (LinearMap.ker D.pi_m_J)
  let kPJ := Module.finrank (ZMod 2) (LinearMap.ker D.pi_p_J)
  -- 1. Lower triple exact sequence: lP + 2 * r = lM + c
  have hιL := finrank_range_add_ker (k := ZMod 2) D.ιL
  rw [D.exact_Cf] at hιL
  have hρL := finrank_range_add_ker (k := ZMod 2) D.ρL
  rw [D.exact_L_plus] at hρL
  have hdL := finrank_range_add_ker (k := ZMod 2) D.dL
  rw [D.exact_L_minus] at hdL
  -- 2. Projected image identity for q = J: ePJ + r + rJ = eMJ + c
  have hprojJ : ePJ + r + rJ = eMJ + c := by
    have h1 := finrank_map_add_inf_ker (k := ZMod 2) D.ρL (LinearMap.range D.pi_p_J)
    rw [D.proj_img_J, D.exact_L_plus, inf_eq_right.mpr D.lift_Cf_J] at h1
    have h2 := finrank_map_add_inf_ker (k := ZMod 2) D.dL (LinearMap.range D.pi_m_J)
    have hmap : (LinearMap.range D.pi_m_J).map D.dL = LinearMap.range (D.dL.comp D.pi_m_J) := by
      ext y; simp [Submodule.mem_map, LinearMap.mem_range]
    rw [hmap] at h2
    change Module.finrank (ZMod 2) (LinearMap.range D.pi_m_J ⊓ LinearMap.ker D.dL : Submodule _ _) +
        Module.finrank (ZMod 2) (LinearMap.range D.ιL) = ePJ at h1
    change rJ + Module.finrank (ZMod 2) (LinearMap.range D.pi_m_J ⊓ LinearMap.ker D.dL : Submodule _ _) =
        eMJ at h2
    omega
  -- 3. Projected image identity for q = J - 1: ePJ1 + r + rJ1 = eMJ1 + c
  have hprojJ1 : ePJ1 + r + rJ1 = eMJ1 + c := by
    have h1 := finrank_map_add_inf_ker (k := ZMod 2) D.ρL (LinearMap.range D.pi_p_J1)
    rw [D.proj_img_J1, D.exact_L_plus, inf_eq_right.mpr D.lift_Cf_J1] at h1
    have h2 := finrank_map_add_inf_ker (k := ZMod 2) D.dL (LinearMap.range D.pi_m_J1)
    have hmap : (LinearMap.range D.pi_m_J1).map D.dL = LinearMap.range (D.dL.comp D.pi_m_J1) := by
      ext y; simp [Submodule.mem_map, LinearMap.mem_range]
    rw [hmap] at h2
    change Module.finrank (ZMod 2) (LinearMap.range D.pi_m_J1 ⊓ LinearMap.ker D.dL : Submodule _ _) +
        Module.finrank (ZMod 2) (LinearMap.range D.ιL) = ePJ1 at h1
    change rJ1 + Module.finrank (ZMod 2) (LinearMap.range D.pi_m_J1 ⊓ LinearMap.ker D.dL : Submodule _ _) =
        eMJ1 at h2
    omega
  -- 4. Upper triple sequence at J: aPJ + rJ1 + rJ = aMJ + c
  have hιAJ := finrank_range_add_ker (k := ZMod 2) D.ιA_J
  rw [D.exact_Cf_J] at hιAJ
  have hρAJ := finrank_range_add_ker (k := ZMod 2) D.ρA_J
  rw [D.exact_Ap_J] at hρAJ
  have hdAJ := finrank_range_add_ker (k := ZMod 2) (D.dL.comp D.pi_m_J)
  rw [D.exact_Am_J] at hdAJ
  -- 5. Rank-nullity for pi_m_J and pi_p_J
  have hpiM := finrank_range_add_ker (k := ZMod 2) D.pi_m_J
  have hpiP := finrank_range_add_ker (k := ZMod 2) D.pi_p_J
  -- 6. Subspace monotonicity bounds: eMJ ≤ lM, ePJ ≤ lP, eMJ1 ≤ lM, ePJ1 ≤ lP, rJ ≤ r
  have heMJ_le : eMJ ≤ lM := Submodule.finrank_le _
  have hePJ_le : ePJ ≤ lP := Submodule.finrank_le _
  have heMJ1_le : eMJ1 ≤ lM := Submodule.finrank_le _
  have hePJ1_le : ePJ1 ≤ lP := Submodule.finrank_le _
  have hrJ_le : rJ ≤ r := by
    refine Submodule.finrank_mono ?_
    rintro y ⟨x, rfl⟩
    exact ⟨D.pi_m_J x, rfl⟩
  unfold S3FarCrossingData.phiPlus S3FarCrossingData.phiMinus
  change (lP - ePJ) + (lP - ePJ1) + kPJ ≤ (lM - eMJ) + (lM - eMJ1) + kMJ
  omega

end S3FarCrossing

section S3SparseDefect

namespace S3Reflection

/-- Near degrees for a single index `I`: all `j ≥ 1` with `|2j - I| ≤ 21`. -/
def s3NearDegs (I : ℕ) : Finset ℕ :=
  (Finset.Icc ((I - 20) / 2) ((I + 21) / 2)).filter
    (fun j : ℕ => 1 ≤ j ∧ |(2 * (j : ℤ)) - (I : ℤ)| ≤ 21)

lemma mem_s3NearDegs {I j : ℕ} (hj1 : 1 ≤ j) (hdist : |(2 * (j : ℤ)) - (I : ℤ)| ≤ 21) :
    j ∈ s3NearDegs I := by
  unfold s3NearDegs
  rw [Finset.mem_filter, Finset.mem_Icc]
  have h1 : (I : ℤ) - 21 ≤ 2 * (j : ℤ) := by linarith [(abs_le.mp hdist).1]
  have h2 : 2 * (j : ℤ) ≤ (I : ℤ) + 21 := by linarith [(abs_le.mp hdist).2]
  exact ⟨⟨by omega, by omega⟩, hj1, hdist⟩

lemma card_s3NearDegs_le (I : ℕ) : (s3NearDegs I).card ≤ 22 := by
  unfold s3NearDegs
  calc ((Finset.Icc ((I - 20) / 2) ((I + 21) / 2)).filter _).card
      ≤ (Finset.Icc ((I - 20) / 2) ((I + 21) / 2)).card := Finset.card_filter_le _ _
    _ = (I + 21) / 2 + 1 - (I - 20) / 2 := Nat.card_Icc _ _
    _ ≤ 22 := by omega

end S3Reflection

open S3Reflection

/-- Lemma 5.1 (sparse degree defect bound). -/
theorem lemma_5_1_s3_sparse_proof {ι : Type*} (D : S3SparseData ι)
    (hconv : ReciprocalSumConverges D.S) :
    ∀ η : ℝ, 0 < η → ∃ C_η : ℝ, 0 ≤ C_η ∧
      ∀ X : ℝ, 1 ≤ X →
        ∃ Z : Finset ℕ, (Z.card : ℝ) ≤ η * X ∧
          ∀ a : ℝ, IsRegular D.S (2 * a) → 2 * a ≤ 4 * X →
            ∀ N : ℕ,
              (∑ j ∈ (Finset.range N).filter (fun j => 1 ≤ j ∧ j ∉ Z), (D.Φ j a : ℝ)) ≤
                C_η * X := by
  classical
  intro η hη
  -- Choose A so 88 * S_A ≤ η / 2, then B ⊇ A so 88 * A.card * S_B ≤ η / 2
  obtain ⟨A, hA⟩ := exists_head_tailRecipSum_lt D.S hconv (by positivity : 0 < η / 176)
  obtain ⟨B₀, hB₀⟩ := exists_head_tailRecipSum_lt D.S hconv
    (by positivity : 0 < η / (176 * ((A.card : ℝ) + 1)))
  let B : Finset ι := A ∪ B₀
  have hAB : A ⊆ B := Finset.subset_union_left
  have hS_B_le : tailRecipSum D.S B ≤ tailRecipSum D.S B₀ := by
    unfold tailRecipSum
    have hs1 : Summable (fun i : ι => if i ∈ B then (0 : ℝ) else (D.S.ℓ i)⁻¹) := by
      refine Summable.of_nonneg_of_le (fun i => by split_ifs <;> [exact le_rfl; exact (inv_pos.mpr (D.S.pos i)).le]) ?_ hconv
      intro i; split_ifs
      · exact (inv_pos.mpr (D.S.pos i)).le
      · exact le_rfl
    have hs2 : Summable (fun i : ι => if i ∈ B₀ then (0 : ℝ) else (D.S.ℓ i)⁻¹) := by
      refine Summable.of_nonneg_of_le (fun i => by split_ifs <;> [exact le_rfl; exact (inv_pos.mpr (D.S.pos i)).le]) ?_ hconv
      intro i; split_ifs
      · exact (inv_pos.mpr (D.S.pos i)).le
      · exact le_rfl
    refine hs1.tsum_le_tsum ?_ hs2
    intro i
    by_cases hiB₀ : i ∈ B₀
    · have hiB : i ∈ B := Finset.mem_union_right _ hiB₀
      simp [hiB, hiB₀]
    · by_cases hiB : i ∈ B
      · simp [hiB, hiB₀, (inv_pos.mpr (D.S.pos i)).le]
      · simp [hiB, hiB₀]
  obtain ⟨C_B, hC_B⟩ := D.head_step_bound B
  let S_tot := totalRecipSum D.S
  have hStot_nn : 0 ≤ S_tot := totalRecipSum_nonneg D.S
  refine ⟨88 * (C_B : ℝ) * S_tot, by positivity, ?_⟩
  intro X hX
  have h4X0 : 0 ≤ 4 * X := by linarith
  have hTailA := tail_label_bound_aux D.S hconv A (4 * X) h4X0
  have hTailB := tail_label_bound_aux D.S hconv B (4 * X) h4X0
  have hAllLab := labelSet_bound_aux D.S hconv (4 * X) h4X0
  -- Events up to 4X that have at least one label with i ∉ B
  let E_tailB : Set ℝ := (fun q : ι × ℕ => (q.2 : ℝ) * D.S.ℓ q.1) '' TailLabelSetUpTo D.S B (4 * X)
  have hE_tailB_fin : E_tailB.Finite := hTailB.1.image _
  have hE_tailB_card : (Set.ncard E_tailB : ℝ) ≤ 4 * X * tailRecipSum D.S B :=
    le_trans (by exact_mod_cast Set.ncard_image_le hTailB.1) hTailB.2
  -- Head-A labels up to 4X lying on an event in E_tailB
  let L_A_on_B : Set (ι × ℕ) :=
    {q ∈ LabelSetUpTo D.S (4 * X) | q.1 ∈ A ∧ (q.2 : ℝ) * D.S.ℓ q.1 ∈ E_tailB}
  have hLAB_fin : L_A_on_B.Finite := hAllLab.1.subset (fun _ h => h.1)
  have hLAB_card : (Set.ncard L_A_on_B : ℝ) ≤ (A.card : ℝ) * (4 * X * tailRecipSum D.S B) := by
    let f : ι × ℕ → ι × ℝ := fun q => (q.1, (q.2 : ℝ) * D.S.ℓ q.1)
    have hinj : Set.InjOn f L_A_on_B := by
      intro q₁ _ q₂ _ heq
      have h1 : q₁.1 = q₂.1 := (Prod.mk.inj heq).1
      have h2 : (q₁.2 : ℝ) * D.S.ℓ q₁.1 = (q₂.2 : ℝ) * D.S.ℓ q₂.1 := (Prod.mk.inj heq).2
      rw [h1] at h2
      have hm : (q₁.2 : ℝ) = (q₂.2 : ℝ) := mul_right_cancel₀ (ne_of_gt (D.S.pos q₂.1)) h2
      exact Prod.ext h1 (Nat.cast_injective hm)
    have himg : f '' L_A_on_B ⊆ (A : Set ι) ×ˢ E_tailB := by
      rintro _ ⟨q, ⟨_, hqA, hqE⟩, rfl⟩
      exact ⟨hqA, hqE⟩
    have hnat : Set.ncard L_A_on_B ≤ A.card * Set.ncard E_tailB := by
      calc Set.ncard L_A_on_B
          = hLAB_fin.toFinset.card := by
              rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
        _ = (hLAB_fin.toFinset.image f).card := by
              refine (Finset.card_image_of_injOn ?_).symm
              intro x hx y hy h
              exact hinj (hLAB_fin.mem_toFinset.mp hx) (hLAB_fin.mem_toFinset.mp hy) h
        _ = Set.ncard (f '' L_A_on_B) := by
              rw [← Set.ncard_coe_finset, Finset.coe_image, Set.Finite.coe_toFinset]
        _ ≤ Set.ncard ((A : Set ι) ×ˢ E_tailB) :=
              Set.ncard_le_ncard himg (A.finite_toSet.prod hE_tailB_fin)
        _ = A.card * Set.ncard E_tailB := by rw [Set.ncard_prod, Set.ncard_coe_finset]
    calc (Set.ncard L_A_on_B : ℝ)
        ≤ (A.card : ℝ) * (Set.ncard E_tailB : ℝ) := by exact_mod_cast hnat
      _ ≤ (A.card : ℝ) * (4 * X * tailRecipSum D.S B) :=
          mul_le_mul_of_nonneg_left hE_tailB_card (Nat.cast_nonneg _)
  -- Build Z = Z₁ ∪ Z₂
  let Z₁ : Finset ℕ := hTailA.1.toFinset.biUnion (fun q => s3NearDegs (D.I q.1 q.2))
  let Z₂ : Finset ℕ := hLAB_fin.toFinset.biUnion (fun q => s3NearDegs (D.I q.1 q.2))
  let Z : Finset ℕ := Z₁ ∪ Z₂
  have hZ1_card : (Z₁.card : ℝ) ≤ 88 * X * tailRecipSum D.S A := by
    have h1 : Z₁.card ≤ 22 * hTailA.1.toFinset.card := by
      calc Z₁.card
          ≤ ∑ q ∈ hTailA.1.toFinset, (s3NearDegs (D.I q.1 q.2)).card := Finset.card_biUnion_le
        _ ≤ ∑ _q ∈ hTailA.1.toFinset, 22 := Finset.sum_le_sum (fun q _ => card_s3NearDegs_le _)
        _ = 22 * hTailA.1.toFinset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : (hTailA.1.toFinset.card : ℝ) ≤ 4 * X * tailRecipSum D.S A := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      exact hTailA.2
    have h3 : (Z₁.card : ℝ) ≤ 22 * (hTailA.1.toFinset.card : ℝ) := by exact_mod_cast h1
    linarith
  have hZ2_card : (Z₂.card : ℝ) ≤ 88 * (A.card : ℝ) * X * tailRecipSum D.S B := by
    have h1 : Z₂.card ≤ 22 * hLAB_fin.toFinset.card := by
      calc Z₂.card
          ≤ ∑ q ∈ hLAB_fin.toFinset, (s3NearDegs (D.I q.1 q.2)).card := Finset.card_biUnion_le
        _ ≤ ∑ _q ∈ hLAB_fin.toFinset, 22 := Finset.sum_le_sum (fun q _ => card_s3NearDegs_le _)
        _ = 22 * hLAB_fin.toFinset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : (hLAB_fin.toFinset.card : ℝ) ≤ (A.card : ℝ) * (4 * X * tailRecipSum D.S B) := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      exact hLAB_card
    have h3 : (Z₂.card : ℝ) ≤ 22 * (hLAB_fin.toFinset.card : ℝ) := by exact_mod_cast h1
    linarith
  have hZ_card : (Z.card : ℝ) ≤ η * X := by
    have hnat : Z.card ≤ Z₁.card + Z₂.card := Finset.card_union_le Z₁ Z₂
    have hR : (Z.card : ℝ) ≤ (Z₁.card : ℝ) + (Z₂.card : ℝ) := by exact_mod_cast hnat
    have h1 : 88 * tailRecipSum D.S A ≤ η / 2 := by linarith
    have h2 : 88 * (A.card : ℝ) * tailRecipSum D.S B ≤ η / 2 := by
      have hB_pos : 0 < (A.card : ℝ) + 1 := by positivity
      have hB_lt : 176 * ((A.card : ℝ) + 1) * tailRecipSum D.S B₀ < η := by
        have := (lt_div_iff₀ (by positivity : 0 < 176 * ((A.card : ℝ) + 1))).mp hB₀
        linarith
      have hSnn := tailRecipSum_nonneg D.S B
      nlinarith [hS_B_le, hSnn]
    nlinarith [hZ1_card, hZ2_card, hX]
  refine ⟨Z, hZ_card, ?_⟩
  -- Now bound ∑_{j ∈ range N, 1 ≤ j ∧ j ∉ Z} Φ j a for any regular 2a ≤ 4X!
  intro a ha_reg h2a_le N
  let J : Finset ℕ := (Finset.range N).filter (fun j => 1 ≤ j ∧ j ∉ Z)
  -- Enumerate the finitely many events strictly below 2a
  have hEvFin : (EventSet D.S ∩ Set.Iic (2 * a)).Finite := eventSet_Iic_finite D.S hconv (2 * a)
  let evSet : Finset ℝ := hEvFin.toFinset.filter (fun c => c < 2 * a)
  -- Prove by strong induction on evSet.card (generalized over regular x ≤ 4X)!
  have hstep_ind : ∀ (m : ℕ) (x : ℝ), IsRegular D.S x → x ≤ 4 * X →
      ((eventSet_Iic_finite D.S hconv x).toFinset.filter (fun c => c < x)).card = m →
      (∑ j ∈ J, D.Φ j (x / 2)) ≤
        22 * C_B * (hAllLab.1.toFinset.filter (fun q => (q.2 : ℝ) * D.S.ℓ q.1 < x)).card := by
    intro m
    induction m with
    | zero =>
      intro x hx_reg _ hcard0
      have hno : ∀ c ∈ EventSet D.S, x < c := by
        intro c hc
        by_contra hle; push Not at hle
        have hlt : c < x := lt_of_le_of_ne hle (fun h => hx_reg.2 (h ▸ hc))
        have hmem : c ∈ (eventSet_Iic_finite D.S hconv x).toFinset.filter (fun c => c < x) :=
          Finset.mem_filter.mpr ⟨(eventSet_Iic_finite D.S hconv x).mem_toFinset.mpr ⟨hc, hle⟩, hlt⟩
        have hpos : 0 < ((eventSet_Iic_finite D.S hconv x).toFinset.filter (fun c => c < x)).card :=
          Finset.card_pos.mpr ⟨c, hmem⟩
        omega
      have hzero : ∀ j ∈ J, D.Φ j (x / 2) = 0 := fun j _ => D.Φ_zero_small j x hx_reg.1 hno
      rw [Finset.sum_eq_zero hzero]
      exact Nat.zero_le _
    | succ m ih =>
      intro x hx_reg hx_le hcard
      let evX := (eventSet_Iic_finite D.S hconv x).toFinset.filter (fun c => c < x)
      have hevX_card : evX.card = m + 1 := hcard
      have hne : evX.Nonempty := Finset.card_pos.mp (by omega)
      let c := evX.max' hne
      have hc_mem : c ∈ evX := Finset.max'_mem evX hne
      have hc_ev : c ∈ EventSet D.S :=
        ((eventSet_Iic_finite D.S hconv x).mem_toFinset.mp (Finset.mem_filter.mp hc_mem).1).1
      have hc_lt : c < x := (Finset.mem_filter.mp hc_mem).2
      have hc_pos : 0 < c := by
        rcases hc_ev with ⟨i, r, hr, hcr⟩
        rw [hcr]
        exact mul_pos (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)) (D.S.pos i)
      -- Choose a regular cut x₁ strictly below c and above all events < c
      let ev_below := evX.erase c
      obtain ⟨x₁, hx1_pos, hx1_lt_c, hx1_above⟩ :
          ∃ x₁ : ℝ, 0 < x₁ ∧ x₁ < c ∧ ∀ c' ∈ ev_below, c' < x₁ := by
        by_cases hbe : ev_below.Nonempty
        · let c_prev := ev_below.max' hbe
          have hcp_mem : c_prev ∈ ev_below := Finset.max'_mem _ hbe
          have hcp_lt : c_prev < c := by
            have hle := Finset.le_max' evX c_prev (Finset.mem_of_mem_erase hcp_mem)
            exact lt_of_le_of_ne hle (Finset.ne_of_mem_erase hcp_mem)
          have hcp_pos : 0 < c_prev := by
            have hev := ((eventSet_Iic_finite D.S hconv x).mem_toFinset.mp
              (Finset.mem_filter.mp (Finset.mem_of_mem_erase hcp_mem)).1).1
            rcases hev with ⟨i, r, hr, hcr⟩
            rw [hcr]
            exact mul_pos (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)) (D.S.pos i)
          refine ⟨(c_prev + c) / 2, by linarith, by linarith, fun c' hc' => ?_⟩
          have := Finset.le_max' ev_below c' hc'
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hbe
          exact ⟨c / 2, half_pos hc_pos, half_lt_self hc_pos, fun c' hc' => by
            rw [hbe] at hc'; exact absurd hc' (Finset.notMem_empty _)⟩
      have hx1_gap : ∀ y ∈ Set.Ioo x₁ c, IsRegular D.S y := by
        intro y hy
        refine ⟨by linarith [hy.1], ?_⟩
        intro hye
        have hy_evX : y ∈ evX := Finset.mem_filter.mpr
          ⟨(eventSet_Iic_finite D.S hconv x).mem_toFinset.mpr ⟨hye, le_of_lt (lt_trans hy.2 hc_lt)⟩,
           lt_trans hy.2 hc_lt⟩
        have hy_bel : y ∈ ev_below := Finset.mem_erase.mpr ⟨ne_of_lt hy.2, hy_evX⟩
        linarith [hx1_above y hy_bel, hy.1]
      have hx2_gap : ∀ y ∈ Set.Ioo c x, IsRegular D.S y := by
        intro y hy
        refine ⟨by linarith [hy.1], ?_⟩
        intro hye
        have hy_evX : y ∈ evX := Finset.mem_filter.mpr
          ⟨(eventSet_Iic_finite D.S hconv x).mem_toFinset.mpr ⟨hye, le_of_lt hy.2⟩, hy.2⟩
        linarith [Finset.le_max' evX y hy_evX, hy.1]
      have hx1_reg : IsRegular D.S x₁ := by
        refine ⟨hx1_pos, ?_⟩
        intro hxe
        have hx1_evX : x₁ ∈ evX := Finset.mem_filter.mpr
          ⟨(eventSet_Iic_finite D.S hconv x).mem_toFinset.mpr ⟨hxe, le_of_lt (lt_trans hx1_lt_c hc_lt)⟩,
           lt_trans hx1_lt_c hc_lt⟩
        have hx1_bel : x₁ ∈ ev_below := Finset.mem_erase.mpr ⟨ne_of_lt hx1_lt_c, hx1_evX⟩
        linarith [hx1_above x₁ hx1_bel]
      -- Verify evX1 = ev_below so its card is m!
      have hev1_eq : ((eventSet_Iic_finite D.S hconv x₁).toFinset.filter (fun c' => c' < x₁)) =
          ev_below := by
        ext c'
        simp only [ev_below, evX, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff,
          Set.mem_Iic, Finset.mem_erase]
        constructor
        · rintro ⟨⟨hc'e, _⟩, hc'lt⟩
          exact ⟨ne_of_lt (lt_trans hc'lt hx1_lt_c), ⟨hc'e, le_of_lt (lt_trans (lt_trans hc'lt hx1_lt_c) hc_lt)⟩,
            lt_trans (lt_trans hc'lt hx1_lt_c) hc_lt⟩
        · rintro ⟨hne', ⟨hc'e, _⟩, hc'ltx⟩
          have hmem_bel : c' ∈ ev_below := Finset.mem_erase.mpr
            ⟨hne', Finset.mem_filter.mpr ⟨(eventSet_Iic_finite D.S hconv x).mem_toFinset.mpr
              ⟨hc'e, le_of_lt hc'ltx⟩, hc'ltx⟩⟩
          have hlt := hx1_above c' hmem_bel
          exact ⟨⟨hc'e, le_of_lt hlt⟩, hlt⟩
      have hcard1 : ((eventSet_Iic_finite D.S hconv x₁).toFinset.filter (fun c' => c' < x₁)).card = m := by
        rw [hev1_eq, Finset.card_erase_of_mem hc_mem, hevX_card]
        omega
      have hIH := ih x₁ hx1_reg (le_trans (le_of_lt (lt_trans hx1_lt_c hc_lt)) hx_le) hcard1
      -- Split labels strictly below x into those < x₁ and those at c!
      let L_at_c := hAllLab.1.toFinset.filter (fun q => (q.2 : ℝ) * D.S.ℓ q.1 = c)
      let L_lt_x1 := hAllLab.1.toFinset.filter (fun q => (q.2 : ℝ) * D.S.ℓ q.1 < x₁)
      let L_lt_x := hAllLab.1.toFinset.filter (fun q => (q.2 : ℝ) * D.S.ℓ q.1 < x)
      have hdisj : Disjoint L_lt_x1 L_at_c := by
        rw [Finset.disjoint_left]
        intro q h1 h2
        have hlt := (Finset.mem_filter.mp h1).2
        have heq := (Finset.mem_filter.mp h2).2
        linarith
      have hsub_L : L_lt_x1 ∪ L_at_c ⊆ L_lt_x := by
        intro q hq
        rcases Finset.mem_union.mp hq with h1 | h2
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1,
            lt_trans (lt_trans (Finset.mem_filter.mp h1).2 hx1_lt_c) hc_lt⟩
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h2).1,
            by rw [(Finset.mem_filter.mp h2).2]; exact hc_lt⟩
      have hL_card_add : L_lt_x1.card + L_at_c.card ≤ L_lt_x.card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card hsub_L
      -- Case split on whether c ∈ E_tailB!
      by_cases hc_tailB : c ∈ E_tailB
      · -- Every j ∈ J is FAR from c, so Φ j (x/2) ≤ Φ j (x₁/2)!
        have hle_j : ∀ j ∈ J, D.Φ j (x / 2) ≤ D.Φ j (x₁ / 2) := by
          intro j hj
          have hj1 : 1 ≤ j := (Finset.mem_filter.mp hj).2.1
          have hjZ : j ∉ Z := (Finset.mem_filter.mp hj).2.2
          refine D.Φ_far_mono j c x₁ x hj1 hc_ev hx1_reg hx_reg hx1_lt_c hc_lt hx1_gap hx2_gap ?_
          intro i r hr hrc
          by_contra hnear; push Not at hnear
          have hmem_near : j ∈ s3NearDegs (D.I i r) := mem_s3NearDegs hj1 hnear
          have hle4X : (r : ℝ) * D.S.ℓ i ≤ 4 * X := by rw [hrc]; linarith
          by_cases hiA : i ∈ A
          · -- Then (i, r) ∈ L_A_on_B, so j ∈ Z₂ ⊆ Z!
            apply hjZ
            refine Finset.mem_union_right _ ?_
            rw [Finset.mem_biUnion]
            exact ⟨(i, r), hLAB_fin.mem_toFinset.mpr ⟨⟨hr, hle4X⟩, hiA, hrc.symm ▸ hc_tailB⟩, hmem_near⟩
          · -- Then (i, r) ∈ TailLabelSetUpTo D.S A (4 * X), so j ∈ Z₁ ⊆ Z!
            apply hjZ
            refine Finset.mem_union_left _ ?_
            rw [Finset.mem_biUnion]
            exact ⟨(i, r), hTailA.1.mem_toFinset.mpr ⟨hiA, hr, hle4X⟩, hmem_near⟩
        calc ∑ j ∈ J, D.Φ j (x / 2)
            ≤ ∑ j ∈ J, D.Φ j (x₁ / 2) := Finset.sum_le_sum hle_j
          _ ≤ 22 * C_B * L_lt_x1.card := hIH
          _ ≤ 22 * C_B * L_lt_x.card := Nat.mul_le_mul_left _ (by omega)
      · -- All labels at c belong to B!
        have hallB : ∀ (i : ι) (r : ℕ), 1 ≤ r → (r : ℝ) * D.S.ℓ i = c → i ∈ B := by
          intro i r hr hrc
          by_contra hiB
          apply hc_tailB
          exact ⟨(i, r), ⟨hiB, hr, by rw [hrc]; linarith⟩, hrc⟩
        let nearC : Finset ℕ := L_at_c.biUnion (fun q => s3NearDegs (D.I q.1 q.2))
        have hnearC_card : nearC.card ≤ 22 * L_at_c.card := by
          calc nearC.card
              ≤ ∑ q ∈ L_at_c, (s3NearDegs (D.I q.1 q.2)).card := Finset.card_biUnion_le
            _ ≤ ∑ _q ∈ L_at_c, 22 := Finset.sum_le_sum (fun _ _ => card_s3NearDegs_le _)
            _ = 22 * L_at_c.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        have hle_j : ∀ j ∈ J, D.Φ j (x / 2) ≤ D.Φ j (x₁ / 2) + if j ∈ nearC then C_B else 0 := by
          intro j hj
          have hj1 : 1 ≤ j := (Finset.mem_filter.mp hj).2.1
          by_cases hjn : j ∈ nearC
          · rw [ite_eq_left hjn]
            exact hC_B j c x₁ x hj1 hc_ev hx1_reg hx_reg hx1_lt_c hc_lt hx1_gap hx2_gap hallB
          · rw [ite_eq_right hjn, add_zero]
            refine D.Φ_far_mono j c x₁ x hj1 hc_ev hx1_reg hx_reg hx1_lt_c hc_lt hx1_gap hx2_gap ?_
            intro i r hr hrc
            by_contra hnear; push Not at hnear
            apply hjn
            rw [Finset.mem_biUnion]
            refine ⟨(i, r), Finset.mem_filter.mpr
              ⟨hAllLab.1.mem_toFinset.mpr ⟨hr, by rw [hrc]; linarith⟩, hrc⟩,
              mem_s3NearDegs hj1 hnear⟩
        have hsum_step : ∑ j ∈ J, D.Φ j (x / 2) ≤
            (∑ j ∈ J, D.Φ j (x₁ / 2)) + C_B * nearC.card := by
          calc ∑ j ∈ J, D.Φ j (x / 2)
              ≤ ∑ j ∈ J, (D.Φ j (x₁ / 2) + if j ∈ nearC then C_B else 0) :=
                Finset.sum_le_sum hle_j
            _ = (∑ j ∈ J, D.Φ j (x₁ / 2)) + ∑ j ∈ J, (if j ∈ nearC then C_B else 0) :=
                Finset.sum_add_distrib
            _ ≤ (∑ j ∈ J, D.Φ j (x₁ / 2)) + C_B * nearC.card := by
                gcongr
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
                  mul_comm]
                exact Nat.mul_le_mul_left C_B (Finset.card_le_card (fun y hy => (Finset.mem_filter.mp hy).2))
        have hbound_nat : ∑ j ∈ J, D.Φ j (x / 2) ≤ 22 * C_B * L_lt_x.card := by
          calc ∑ j ∈ J, D.Φ j (x / 2)
              ≤ 22 * C_B * L_lt_x1.card + C_B * (22 * L_at_c.card) := by
                calc ∑ j ∈ J, D.Φ j (x / 2)
                    ≤ (∑ j ∈ J, D.Φ j (x₁ / 2)) + C_B * nearC.card := hsum_step
                  _ ≤ 22 * C_B * L_lt_x1.card + C_B * (22 * L_at_c.card) :=
                      Nat.add_le_add hIH (Nat.mul_le_mul_left C_B hnearC_card)
            _ = 22 * C_B * (L_lt_x1.card + L_at_c.card) := by ring
            _ ≤ 22 * C_B * L_lt_x.card := Nat.mul_le_mul_left _ hL_card_add
        exact hbound_nat
  -- Apply hstep_ind to x = 2 * a!
  have hmain := hstep_ind
    ((eventSet_Iic_finite D.S hconv (2 * a)).toFinset.filter (fun c => c < 2 * a)).card
    (2 * a) ha_reg h2a_le rfl
  have hhalf : (2 * a) / 2 = a := by ring
  rw [hhalf] at hmain
  have hcard_le_all :
      (hAllLab.1.toFinset.filter (fun q => (q.2 : ℝ) * D.S.ℓ q.1 < 2 * a)).card ≤
      hAllLab.1.toFinset.card := Finset.card_filter_le _ _
  have hnat_bound : ∑ j ∈ J, D.Φ j a ≤ 22 * C_B * hAllLab.1.toFinset.card :=
    le_trans hmain (Nat.mul_le_mul_left _ hcard_le_all)
  have hAllR : (hAllLab.1.toFinset.card : ℝ) ≤ 4 * X * S_tot := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact hAllLab.2
  calc (∑ j ∈ J, (D.Φ j a : ℝ))
      = ((∑ j ∈ J, D.Φ j a : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ((22 * C_B * hAllLab.1.toFinset.card : ℕ) : ℝ) := by exact_mod_cast hnat_bound
    _ = 22 * (C_B : ℝ) * (hAllLab.1.toFinset.card : ℝ) := by push_cast; rfl
    _ ≤ 22 * (C_B : ℝ) * (4 * X * S_tot) :=
        mul_le_mul_of_nonneg_left hAllR (by positivity)
    _ = 88 * (C_B : ℝ) * S_tot * X := by ring

end S3SparseDefect

section S3GapAndTightness

/-- Lemma 5.2 (gap quadratic-vs-linear contradiction). -/
theorem lemma_5_2_gap_no_transient_proof (δ η C_η : ℝ) (hδ : 0 < δ)
    (hη_pos : 0 < η) (hη_small : η < δ / 200) (hC_η : 0 ≤ C_η) :
    ∃ X₀ : ℝ, ∀ G : S3GapData,
      G.δ = δ → G.η = η → G.C_η = C_η → X₀ ≤ G.X → False := by
  -- Choose X₀ large enough for all asymptotic inequalities
  let X₀ : ℝ := max (1000 / δ) (10000 * (C_η + 1) / (δ ^ 2))
  refine ⟨X₀, ?_⟩
  intro G hδ_eq hη_eq hC_eq hX_ge
  subst hδ_eq hη_eq hC_eq
  have hX1 : 1000 / G.δ ≤ G.X := le_trans (le_max_left _ _) hX_ge
  have hX2 : 10000 * (G.C_η + 1) / (G.δ ^ 2) ≤ G.X := le_trans (le_max_right _ _) hX_ge
  have hω_1000 : 1000 ≤ G.ω := by
    have h1 : 1000 ≤ G.X * G.δ := (div_le_iff₀ hδ).mp hX1
    nlinarith [G.hω_ge]
  have hZ_ω : (G.Z.card : ℝ) ≤ 0.005 * G.ω := by
    have h1 : G.η * G.X ≤ (G.δ / 200) * G.X := by
      have : 0 ≤ G.X := by linarith [G.hX]
      nlinarith [hη_small]
    nlinarith [G.hZ_card, G.hω_ge]
  let TopSet := (Finset.range (Nat.ceil (G.d + G.ω) + 2)).filter (fun j => 1 ≤ j ∧ j ∉ G.Z)
  -- Interval I1 = [⌈d + 0.30 ω⌉, ⌊d + 0.35 ω⌋] \ Z
  let a1 : ℕ := Nat.ceil (G.d + 0.30 * G.ω)
  let b1 : ℕ := Nat.floor (G.d + 0.35 * G.ω)
  let K1 : Finset ℕ := (Finset.Icc a1 b1).filter (fun k => k ∉ G.Z)
  -- Interval I2 = [⌈d + 0.61 ω⌉, ⌊d + 0.64 ω⌋] \ Z
  let a2 : ℕ := Nat.ceil (G.d + 0.61 * G.ω)
  let b2 : ℕ := Nat.floor (G.d + 0.64 * G.ω)
  let K2 : Finset ℕ := (Finset.Icc a2 b2).filter (fun k => k ∉ G.Z)
  have hK1_sub : K1 ⊆ TopSet := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    have hk_ge : G.d + 0.30 * G.ω ≤ (k : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hk.1.1)
    have hk_le : (k : ℝ) ≤ G.d + 0.35 * G.ω :=
      le_trans (by exact_mod_cast hk.1.2) (Nat.floor_le (by linarith [G.hd, G.hω]))
    have hk1 : 1 ≤ k := by
      have : (1 : ℝ) ≤ (k : ℝ) := by linarith [G.hd]
      exact_mod_cast this
    have hk_lt : k < Nat.ceil (G.d + G.ω) + 2 := by
      have hceil : G.d + G.ω ≤ (Nat.ceil (G.d + G.ω) : ℝ) := Nat.le_ceil _
      have : (k : ℝ) < (Nat.ceil (G.d + G.ω) : ℝ) + 2 := by linarith [G.hω]
      exact_mod_cast this
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hk1, hk.2⟩
  have hK2_sub : K2 ⊆ TopSet := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    have hk_ge : G.d + 0.61 * G.ω ≤ (k : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hk.1.1)
    have hk_le : (k : ℝ) ≤ G.d + 0.64 * G.ω :=
      le_trans (by exact_mod_cast hk.1.2) (Nat.floor_le (by linarith [G.hd, G.hω]))
    have hk1 : 1 ≤ k := by
      have : (1 : ℝ) ≤ (k : ℝ) := by linarith [G.hd]
      exact_mod_cast this
    have hk_lt : k < Nat.ceil (G.d + G.ω) + 2 := by
      have hceil : G.d + G.ω ≤ (Nat.ceil (G.d + G.ω) : ℝ) := Nat.le_ceil _
      have : (k : ℝ) < (Nat.ceil (G.d + G.ω) : ℝ) + 2 := by linarith [G.hω]
      exact_mod_cast this
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hk1, hk.2⟩
  -- Cardinality lower bounds on K1 and K2
  have hK1_card : 0.04 * G.ω ≤ (K1.card : ℝ) := by
    have ha1 : (a1 : ℝ) < G.d + 0.30 * G.ω + 1 := Nat.ceil_lt_add_one (by linarith [G.hd, G.hω])
    have hb1 : G.d + 0.35 * G.ω - 1 < (b1 : ℝ) := Nat.sub_one_lt_floor _
    have hab : a1 ≤ b1 := by
      have : (a1 : ℝ) < (b1 : ℝ) := by linarith
      exact_mod_cast this.le
    have hIcc : 0.05 * G.ω - 2 ≤ ((Finset.Icc a1 b1).card : ℝ) := by
      rw [Nat.card_Icc, show b1 + 1 - a1 = (b1 - a1) + 1 by omega]
      push_cast [hab]
      linarith
    have hcard_ge : (Finset.Icc a1 b1).card - G.Z.card ≤ K1.card := by
      have h1 : (Finset.Icc a1 b1) ⊆ K1 ∪ G.Z := by
        intro x hx; by_cases h : x ∈ G.Z
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
      have h2 := le_trans (Finset.card_le_card h1) (Finset.card_union_le K1 G.Z)
      omega
    have hR : ((Finset.Icc a1 b1).card : ℝ) - (G.Z.card : ℝ) ≤ (K1.card : ℝ) := by
      by_cases hle : G.Z.card ≤ (Finset.Icc a1 b1).card
      · have : (((Finset.Icc a1 b1).card - G.Z.card : ℕ) : ℝ) ≤ (K1.card : ℝ) := by
          exact_mod_cast hcard_ge
        rwa [Nat.cast_sub hle] at this
      · push Not at hle
        have : ((Finset.Icc a1 b1).card : ℝ) < (G.Z.card : ℝ) := by exact_mod_cast hle
        linarith [Nat.cast_nonneg (α := ℝ) K1.card]
    linarith
  have hK2_card : 0.02 * G.ω ≤ (K2.card : ℝ) := by
    have ha2 : (a2 : ℝ) < G.d + 0.61 * G.ω + 1 := Nat.ceil_lt_add_one (by linarith [G.hd, G.hω])
    have hb2 : G.d + 0.64 * G.ω - 1 < (b2 : ℝ) := Nat.sub_one_lt_floor _
    have hab : a2 ≤ b2 := by
      have : (a2 : ℝ) < (b2 : ℝ) := by linarith
      exact_mod_cast this.le
    have hIcc : 0.03 * G.ω - 2 ≤ ((Finset.Icc a2 b2).card : ℝ) := by
      rw [Nat.card_Icc, show b2 + 1 - a2 = (b2 - a2) + 1 by omega]
      push_cast [hab]
      linarith
    have hcard_ge : (Finset.Icc a2 b2).card - G.Z.card ≤ K2.card := by
      have h1 : (Finset.Icc a2 b2) ⊆ K2 ∪ G.Z := by
        intro x hx; by_cases h : x ∈ G.Z
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
      have h2 := le_trans (Finset.card_le_card h1) (Finset.card_union_le K2 G.Z)
      omega
    have hR : ((Finset.Icc a2 b2).card : ℝ) - (G.Z.card : ℝ) ≤ (K2.card : ℝ) := by
      by_cases hle : G.Z.card ≤ (Finset.Icc a2 b2).card
      · have : (((Finset.Icc a2 b2).card - G.Z.card : ℕ) : ℝ) ≤ (K2.card : ℝ) := by
          exact_mod_cast hcard_ge
        rwa [Nat.cast_sub hle] at this
      · push Not at hle
        have : ((Finset.Icc a2 b2).card : ℝ) < (G.Z.card : ℝ) := by exact_mod_cast hle
        linarith [Nat.cast_nonneg (α := ℝ) K2.card]
    linarith
  -- Find k ∈ K1 with Φ k ≤ C_η * X / (0.04 * ω)
  have hK1_ne : K1.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hK1_card
    linarith
  obtain ⟨k0, hk0_mem, hk0_min⟩ := Finset.exists_min_image K1 (fun k => (G.Φ k : ℝ)) hK1_ne
  have hsum_K1 : ∑ k ∈ K1, (G.Φ k : ℝ) ≤ G.C_η * G.X := by
    calc ∑ k ∈ K1, (G.Φ k : ℝ)
        ≤ ∑ j ∈ TopSet, (G.Φ j : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hK1_sub (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ G.C_η * G.X := G.hΦ_sum
  have hΦk0_le : (G.Φ k0 : ℝ) ≤ G.C_η * G.X / (0.04 * G.ω) := by
    have hmul : (K1.card : ℝ) * (G.Φ k0 : ℝ) ≤ ∑ k ∈ K1, (G.Φ k : ℝ) := by
      calc (K1.card : ℝ) * (G.Φ k0 : ℝ)
          = ∑ _k ∈ K1, (G.Φ k0 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ K1, (G.Φ k : ℝ) := Finset.sum_le_sum hk0_min
    have h1 : (0.04 * G.ω) * (G.Φ k0 : ℝ) ≤ G.C_η * G.X := by
      have : 0 ≤ (G.Φ k0 : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact (le_div_iff₀ (by positivity : 0 < 0.04 * G.ω)).mpr (by linarith)
  -- Show Φ k0 ≤ 0.005 * ω so m_Y - Φ k0 ≥ 0.04 * ω!
  have hCX_small : G.C_η * G.X ≤ G.ω ^ 2 / 10000 := by
    have h2 : 10000 * (G.C_η + 1) ≤ G.X * G.δ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hδ)).mp hX2
    have h3 : G.C_η * G.X ≤ (G.δ ^ 2 * G.X ^ 2) / 10000 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)]
      have hXpos : 0 < G.X := by linarith [G.hX]
      nlinarith [h2, hXpos]
    have h4 : G.δ ^ 2 * G.X ^ 2 ≤ G.ω ^ 2 := by
      have h0 : 0 ≤ G.δ * G.X := mul_nonneg hδ.le (by linarith [G.hX])
      nlinarith [G.hω_ge]
    linarith
  have hΦk0_small : (G.Φ k0 : ℝ) ≤ 0.005 * G.ω := by
    have h6 : G.C_η * G.X / (0.04 * G.ω) ≤ 0.0025 * G.ω := by
      rw [div_le_iff₀ (mul_pos (by norm_num) G.hω)]
      nlinarith [hCX_small]
    linarith [hΦk0_le, h6, G.hω]
  -- Every k' ∈ K2 has Φ k' ≥ 0.04 * ω!
  have hk0_bounds : G.d + 0.30 * G.ω ≤ (k0 : ℝ) ∧ (k0 : ℝ) ≤ G.d + 0.35 * G.ω := by
    have hmem := (Finset.mem_filter.mp hk0_mem).1
    rw [Finset.mem_Icc] at hmem
    exact ⟨le_trans (Nat.le_ceil _) (by exact_mod_cast hmem.1),
      le_trans (by exact_mod_cast hmem.2) (Nat.floor_le (by linarith [G.hd, G.hω]))⟩
  have hK2_lower : ∀ k' ∈ K2, 0.04 * G.ω ≤ (G.Φ k' : ℝ) := by
    intro k' hk'
    have hmem := (Finset.mem_filter.mp hk').1
    rw [Finset.mem_Icc] at hmem
    have h1 : G.d + 0.61 * G.ω ≤ (k' : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hmem.1)
    have h2 : (k' : ℝ) ≤ G.d + 0.64 * G.ω :=
      le_trans (by exact_mod_cast hmem.2) (Nat.floor_le (by linarith [G.hd, G.hω]))
    have hgap := G.gap_kernel_lower k0 k' hk0_bounds.1 hk0_bounds.2 h1 h2
    have hle_mY : G.Φ k0 ≤ G.m_Y := by
      have : (G.Φ k0 : ℝ) ≤ (G.m_Y : ℝ) := by linarith [G.hm_Y, hΦk0_small]
      exact_mod_cast this
    have hR : ((G.m_Y - G.Φ k0 : ℕ) : ℝ) ≤ (G.Φ k' : ℝ) := by exact_mod_cast hgap
    rw [Nat.cast_sub hle_mY] at hR
    linarith [G.hm_Y, hΦk0_small]
  -- Sum over K2 gives 0.0008 * ω^2 ≤ C_η * X, contradiction!
  have hquad : 0.0008 * G.ω ^ 2 ≤ G.C_η * G.X := by
    calc 0.0008 * G.ω ^ 2
        = (0.02 * G.ω) * (0.04 * G.ω) := by ring
      _ ≤ (K2.card : ℝ) * (0.04 * G.ω) :=
          mul_le_mul_of_nonneg_right hK2_card (by positivity)
      _ = ∑ _k' ∈ K2, (0.04 * G.ω) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k' ∈ K2, (G.Φ k' : ℝ) := Finset.sum_le_sum hK2_lower
      _ ≤ ∑ j ∈ TopSet, (G.Φ j : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hK2_sub (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ G.C_η * G.X := G.hΦ_sum
  have hω_sq_pos : 0 < G.ω ^ 2 := sq_pos_of_pos G.hω
  linarith [hquad, hCX_small, hω_sq_pos]

/-- Lemma 5.2 (tightness on `S³`): `T(a)` is tight on `[X, 2X]`. -/
theorem lemma_5_2_s3_tight_proof {ι : Type*} (D : S3BandTightData ι)
    (hconv : ReciprocalSumConverges D.S) :
    IsTight D.T := by
  classical
  intro ε hε
  have hD1 : 0 < D.D_fill + 1 := by linarith [D.hD_fill]
  obtain ⟨H, hH⟩ := exists_head_tailRecipSum_lt D.S hconv (by positivity : 0 < ε / (8 * (D.D_fill + 1)))
  obtain ⟨m, b, M_H, X₀, hband⟩ := D.band_decomp hconv H
  let K : ℕ := m * (2 * b + 1) * (2 + (2 * b + 1) * M_H)
  refine ⟨K, max (max X₀ 1) (D.D_fill + 1), ?_⟩
  intro X hX
  have hX0 : X₀ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX1 : 1 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXD : D.D_fill + 1 ≤ X := le_trans (le_max_right _ _) hX
  let HalfEv : Set ℝ := (fun a : ℝ => (2 : ℝ) * a) ⁻¹' EventSet D.S
  have hsub : {a : ℝ | a ∈ Set.Icc X (2 * X) ∧ K < D.T a} ⊆
      StripBadCutSet D.S H (D.D_fill + 1) X ∪ (EventSet D.S ∪ HalfEv) := by
    intro a ⟨haI, haK⟩
    by_cases hEv : a ∈ EventSet D.S ∨ (2 : ℝ) * a ∈ EventSet D.S
    · exact Or.inr hEv
    · push Not at hEv
      left
      by_contra hClean
      have ha_reg : IsRegular D.S a := ⟨by linarith [haI.1, hX1], hEv.1⟩
      have h2a_reg : IsRegular D.S (2 * a) := ⟨by linarith [haI.1, hX1], hEv.2⟩
      obtain ⟨N_top, centers, hTa, hQ0, hBpre, hBstep, hB0⟩ :=
        hband X hX0 a haI ha_reg h2a_reg hClean
      -- Induction helper: dimB a (j₀ + k) ≤ dimB a j₀ + k * M_H
      have hB_ind : ∀ j₀ k : ℕ, D.dimB a (j₀ + k) ≤ D.dimB a j₀ + k * M_H := by
        intro j₀ k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [show j₀ + (k + 1) = (j₀ + k) + 1 by omega]
          have := hBstep (j₀ + k)
          have hmul : (k + 1) * M_H = k * M_H + M_H := by ring
          omega
      -- Every j inside band r has dimB a j ≤ 2 + (2*b + 1) * M_H
      have hB_band : ∀ (r : Fin m) (j : ℕ),
          Int.natAbs ((j : ℤ) - (centers r : ℤ)) ≤ b →
          D.dimB a j ≤ 2 + (2 * b + 1) * M_H := by
        intro r j hj
        by_cases hpos : 0 < centers r - b
        · have hpre := hBpre r hpos
          have hj_ge : centers r - b - 1 ≤ j := by omega
          have hj_diff : j - (centers r - b - 1) ≤ 2 * b + 1 := by omega
          have h1 := hB_ind (centers r - b - 1) (j - (centers r - b - 1))
          rw [Nat.add_sub_cancel' hj_ge] at h1
          have hmul : (j - (centers r - b - 1)) * M_H ≤ (2 * b + 1) * M_H :=
            Nat.mul_le_mul_right M_H hj_diff
          omega
        · have hj_le : j ≤ 2 * b := by omega
          have h1 := hB_ind 0 j
          rw [zero_add] at h1
          have hmul : j * M_H ≤ 2 * b * M_H := Nat.mul_le_mul_right M_H hj_le
          have hmul2 : 2 * b * M_H + M_H = (2 * b + 1) * M_H := by ring
          omega
      -- Union of the m bands
      let Bands : Finset ℕ := (Finset.univ : Finset (Fin m)).biUnion
        (fun r => Finset.Icc (centers r - b) (centers r + b))
      have hBands_card : Bands.card ≤ m * (2 * b + 1) := by
        calc Bands.card
            ≤ ∑ r : Fin m, (Finset.Icc (centers r - b) (centers r + b)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _r : Fin m, (2 * b + 1) := by
              refine Finset.sum_le_sum (fun r _ => ?_)
              simp only [Nat.card_Icc]; omega
          _ = m * (2 * b + 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hTa_le : D.T a ≤ K := by
        rw [hTa]
        calc ∑ j ∈ Finset.range N_top, D.dimQ a j
            = ∑ j ∈ (Finset.range N_top).filter (fun j => j ∈ Bands), D.dimQ a j := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl (fun j hj => ?_)
                by_cases hjB : j ∈ Bands
                · simp [hjB]
                · rw [ite_eq_right hjB]
                  refine hQ0 j (Finset.mem_range.mp hj) (fun r => ?_)
                  by_contra hle; push Not at hle
                  apply hjB
                  rw [Finset.mem_biUnion]
                  exact ⟨r, Finset.mem_univ r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
          _ ≤ ∑ _j ∈ (Finset.range N_top).filter (fun j => j ∈ Bands),
                (2 + (2 * b + 1) * M_H) := by
                refine Finset.sum_le_sum (fun j hj => ?_)
                have hjB : j ∈ Bands := (Finset.mem_filter.mp hj).2
                rw [Finset.mem_biUnion] at hjB
                obtain ⟨r, _, hrI⟩ := hjB
                rw [Finset.mem_Icc] at hrI
                have habs : Int.natAbs ((j : ℤ) - (centers r : ℤ)) ≤ b := by omega
                exact le_trans (D.dimQ_le_dimB a j) (hB_band r j habs)
          _ = ((Finset.range N_top).filter (fun j => j ∈ Bands)).card * (2 + (2 * b + 1) * M_H) := by
                rw [Finset.sum_const, smul_eq_mul]
          _ ≤ Bands.card * (2 + (2 * b + 1) * M_H) := by
                refine Nat.mul_le_mul_right _ (Finset.card_le_card ?_)
                intro j hj; exact (Finset.mem_filter.mp hj).2
          _ ≤ m * (2 * b + 1) * (2 + (2 * b + 1) * M_H) :=
                Nat.mul_le_mul_right _ hBands_card
      omega
  have hEv0 : volume (EventSet D.S) = 0 := (eventSet_countable D.S hconv).measure_zero volume
  have hHalfEv0 : volume HalfEv = 0 := by
    dsimp only [HalfEv]
    rw [volume_preimage_mul_pos (by norm_num : (0 : ℝ) < 2), hEv0, mul_zero]
  calc volume {a : ℝ | a ∈ Set.Icc X (2 * X) ∧ K < D.T a}
      ≤ volume (StripBadCutSet D.S H (D.D_fill + 1) X) + volume (EventSet D.S ∪ HalfEv) :=
        le_trans (measure_mono hsub) (measure_union_le _ _)
    _ ≤ volume (StripBadCutSet D.S H (D.D_fill + 1) X) + (volume (EventSet D.S) + volume HalfEv) := by
        gcongr; exact measure_union_le _ _
    _ = volume (StripBadCutSet D.S H (D.D_fill + 1) X) := by rw [hEv0, hHalfEv0, add_zero, add_zero]
    _ ≤ ENNReal.ofReal (2 * (D.D_fill + 1) * (2 * X + (D.D_fill + 1)) * tailRecipSum D.S H) :=
        strip_measure_aux D.S hconv H (D.D_fill + 1) X hD1 (by linarith)
    _ ≤ ENNReal.ofReal (ε * X) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hSnn := tailRecipSum_nonneg D.S H
        have h1 : 2 * (D.D_fill + 1) * (2 * X + (D.D_fill + 1)) ≤ 6 * (D.D_fill + 1) * X := by
          nlinarith
        have h2 : 8 * (D.D_fill + 1) * tailRecipSum D.S H < ε := by
          have := (lt_div_iff₀ (by positivity : 0 < 8 * (D.D_fill + 1))).mp hH
          linarith
        nlinarith

end S3GapAndTightness

section S3DoublingAndConclusion

/-- Equation (7) (Section 5.5): `T(2a) ≥ T(a)`, and equality forces `h` to act
injectively on `O = im(W → B_{2a})`. -/
theorem eq_5_7_s3_doubling_proof (D : S3DoublingCutData) :
    D.T_a ≤ D.T_2a ∧
    (D.T_2a = D.T_a → ∀ x : D.O, D.h_map x.1 = 0 → x = 0) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let d := Module.finrank (ZMod 2) D.O
  let dhO := Module.finrank (ZMod 2) (D.O.map D.h_map)
  let s := Module.finrank (ZMod 2) (D.O ⊔ D.O.map D.h_map : Submodule (ZMod 2) D.B_2a)
  let v2a := Module.finrank (ZMod 2) D.V_2a
  let va := Module.finrank (ZMod 2) D.V_a
  have hv2a_le : v2a ≤ Module.finrank (ZMod 2) D.B_2a := Submodule.finrank_le _
  have hva_le : va ≤ Module.finrank (ZMod 2) D.B_a := Submodule.finrank_le _
  have hs_le_v2a : s ≤ v2a := Submodule.finrank_mono (sup_le D.O_le_V2a D.hO_le_V2a)
  have hsup_eq := Submodule.finrank_sup_add_finrank_inf_eq D.O (D.O.map D.h_map)
  have hmap_rn := finrank_map_add_inf_ker (k := ZMod 2) D.h_map D.O
  have hdhO_le : dhO ≤ d := by omega
  have hs_le_2d : s ≤ d + dhO := by omega
  have hB2a := D.dim_B2a_eq
  have hf := D.f_eq_dim_Ba
  have ht := D.t_ge_d
  have hVa := D.dim_Va_ge
  unfold S3DoublingCutData.T_a S3DoublingCutData.T_2a
  constructor
  · omega
  · intro heq x hx0
    have hdhO_eq_d : dhO = d := by omega
    have hker_zero : Module.finrank (ZMod 2) (D.O ⊓ LinearMap.ker D.h_map : Submodule (ZMod 2) D.B_2a) = 0 := by
      omega
    have hker_bot : (D.O ⊓ LinearMap.ker D.h_map : Submodule (ZMod 2) D.B_2a) = ⊥ :=
      Submodule.finrank_eq_zero.mp hker_zero
    have hmem : x.1 ∈ (D.O ⊓ LinearMap.ker D.h_map : Submodule (ZMod 2) D.B_2a) :=
      ⟨x.2, hx0⟩
    rw [hker_bot, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem

/-- Section 5 conclusion: On `S³`, the sum of reciprocal prime lengths diverges. -/
theorem section_5_s3_divergence_proof {ι : Type*} (M : S3ManifoldData ι) :
    ¬ ReciprocalSumConverges M.idxData.S := by
  classical
  intro hconv
  let S := M.idxData.S
  have hD1 : 0 < M.D_fill + 1 := by linarith [M.hD_fill]
  -- Choose H so strip bad set has measure ≤ X / 8 for large X
  obtain ⟨H, hH⟩ := exists_head_tailRecipSum_lt S hconv (by positivity : 0 < 1 / (64 * (M.D_fill + 1)))
  -- Get c > 0 and X_bot from bottom_appearances H
  obtain ⟨c, X_bot, hc_pos, hbot⟩ := M.bottom_appearances hconv H
  -- Apply Lemma 2.3 (dilation) with p = 2 and ε = c / 4!
  have hmono2 : ∀ a : ℝ, IsRegular S a → M.T (a / (2 : ℝ)) ≤ M.T a := by
    intro a ha
    have h2 : 2 * (a / 2) = a := by ring
    have h := M.T_doubling hconv (a / 2) (by rwa [h2])
    rwa [h2] at h
  obtain ⟨X_dil, hX_dil⟩ := lemma_2_3_dilation_proof S hconv M.T 2 le_rfl
    (M.T_const hconv) (M.T_tight hconv) hmono2 (c / 4) (by positivity)
  -- Pick X large enough (opaque variable to avoid `let` unfolding blowup)
  obtain ⟨X, hX_bot, hX_dil2, hXD, hX1⟩ :
      ∃ X : ℝ, X_bot ≤ X ∧ X_dil ≤ 2 * X ∧ M.D_fill + 1 ≤ X ∧ 1 ≤ X := by
    refine ⟨max (max (max X_bot (X_dil / 2)) (M.D_fill + 1)) 1, ?_, ?_, ?_, le_max_right _ _⟩
    · exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    · have : X_dil / 2 ≤ max (max (max X_bot (X_dil / 2)) (M.D_fill + 1)) 1 :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
      linarith
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
  -- Measure of StripBadCutSet S H (D_fill + 1) X ∪ EventSet S is ≤ X / 8 < X / 4!
  have hBadMeas : volume (StripBadCutSet S H (M.D_fill + 1) X ∪ EventSet S) <
      ENNReal.ofReal (X / 4) := by
    have hEv0 : volume (EventSet S) = 0 := (eventSet_countable S hconv).measure_zero volume
    have hSnn := tailRecipSum_nonneg S H
    calc volume (StripBadCutSet S H (M.D_fill + 1) X ∪ EventSet S)
        ≤ volume (StripBadCutSet S H (M.D_fill + 1) X) + volume (EventSet S) := measure_union_le _ _
      _ = volume (StripBadCutSet S H (M.D_fill + 1) X) := by rw [hEv0, add_zero]
      _ ≤ ENNReal.ofReal (2 * (M.D_fill + 1) * (2 * X + (M.D_fill + 1)) * tailRecipSum S H) :=
          strip_measure_aux S hconv H (M.D_fill + 1) X hD1 (by linarith)
      _ < ENNReal.ofReal (X / 4) := by
          refine (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr ?_
          have h1 : 2 * (M.D_fill + 1) * (2 * X + (M.D_fill + 1)) ≤ 6 * (M.D_fill + 1) * X := by
            nlinarith
          have h2 : 64 * (M.D_fill + 1) * tailRecipSum S H < 1 := by
            have := (lt_div_iff₀ (by positivity : 0 < 64 * (M.D_fill + 1))).mp hH
            linarith
          nlinarith
  -- Find strip-clean regular x₁ ∈ [X, 5X/4] and x₂ ∈ [7X/4, 2X]
  obtain ⟨x₁, hx1I, hx1_reg, hx1_clean⟩ :
      ∃ x₁ : ℝ, x₁ ∈ Set.Icc X (5 * X / 4) ∧ IsRegular S x₁ ∧
        x₁ ∉ StripBadCutSet S H (M.D_fill + 1) X := by
    by_contra hnone; push Not at hnone
    have hsub : Set.Icc X (5 * X / 4) ⊆ StripBadCutSet S H (M.D_fill + 1) X ∪ EventSet S := by
      intro x hx
      by_cases hEv : x ∈ EventSet S
      · exact Or.inr hEv
      · left; exact hnone x hx ⟨by linarith [hx.1, hX1], hEv⟩
    have hle : volume (Set.Icc X (5 * X / 4)) ≤
        volume (StripBadCutSet S H (M.D_fill + 1) X ∪ EventSet S) := measure_mono hsub
    rw [Real.volume_Icc, show 5 * X / 4 - X = X / 4 by ring] at hle
    exact not_lt_of_ge hle hBadMeas
  obtain ⟨x₂, hx2I, hx2_reg, hx2_clean⟩ :
      ∃ x₂ : ℝ, x₂ ∈ Set.Icc (7 * X / 4) (2 * X) ∧ IsRegular S x₂ ∧
        x₂ ∉ StripBadCutSet S H (M.D_fill + 1) X := by
    by_contra hnone; push Not at hnone
    have hsub : Set.Icc (7 * X / 4) (2 * X) ⊆ StripBadCutSet S H (M.D_fill + 1) X ∪ EventSet S := by
      intro x hx
      by_cases hEv : x ∈ EventSet S
      · exact Or.inr hEv
      · left; exact hnone x hx ⟨by linarith [hx.1, hX1], hEv⟩
    have hle : volume (Set.Icc (7 * X / 4) (2 * X)) ≤
        volume (StripBadCutSet S H (M.D_fill + 1) X ∪ EventSet S) := measure_mono hsub
    rw [Real.volume_Icc, show 2 * X - 7 * X / 4 = X / 4 by ring] at hle
    exact not_lt_of_ge hle hBadMeas
  -- Apply M.bottom_appearances H
  obtain ⟨Q, hQ_card, hQ_mod8, hQ_hit⟩ :=
    hbot X hX_bot x₁ x₂ hx1_reg hx1I hx1_clean hx2_reg hx2I hx2_clean
  -- Choose for each q ∈ Q a hitting bad label f(q) ∈ BadLabelSetUpTo S M.T 2 (2 * X)
  have hchoose : ∀ q : Q, ∃ lab : ι × ℕ,
      lab ∈ BadLabelSetUpTo S M.T 2 (2 * X) ∧
      M.idxData.I lab.1 lab.2 ≤ q.1 ∧ q.1 ≤ M.idxData.I lab.1 lab.2 + 6 := by
    intro ⟨q, hq⟩
    obtain ⟨i, m, hm1, _, hmx2, hbad, hI1, hI2⟩ := hQ_hit q hq
    exact ⟨(i, m), ⟨hm1, le_trans hmx2.le hx2I.2, hbad⟩, hI1, hI2⟩
  choose f hf_mem hf_I1 hf_I2 using hchoose
  -- f is INJECTIVE because [I, I + 6] contains at most one integer ≡ 2 (mod 8)!
  have hinj : Function.Injective f := by
    intro q₁ q₂ heq
    have h1 := hf_I1 q₁
    have h2 := hf_I2 q₁
    have h3 := hf_I1 q₂
    have h4 := hf_I2 q₂
    rw [heq] at h1 h2
    have hm1 := hQ_mod8 q₁.1 q₁.2
    have hm2 := hQ_mod8 q₂.1 q₂.2
    exact Subtype.ext (by omega)
  have hBad := hX_dil (2 * X) hX_dil2
  have hQ_le_bad : Q.card ≤ Set.ncard (BadLabelSetUpTo S M.T 2 (2 * X)) := by
    have : Finite (BadLabelSetUpTo S M.T 2 (2 * X)) := hBad.1.to_subtype
    let f' : Q → BadLabelSetUpTo S M.T 2 (2 * X) := fun q => ⟨f q, hf_mem q⟩
    have hinj' : Function.Injective f' := fun a b h => hinj (congrArg Subtype.val h)
    have h1 := Nat.card_le_card_of_injective f' hinj'
    simpa [Set.ncard_def, Nat.card_coe_set_eq] using h1
  have hQ_le_R : (Q.card : ℝ) ≤ (c / 4) * (2 * X) :=
    le_trans (by exact_mod_cast hQ_le_bad) hBad.2
  nlinarith [hQ_card, hQ_le_R, hc_pos, hX1]

end S3DoublingAndConclusion

end GeodesicReciprocal
