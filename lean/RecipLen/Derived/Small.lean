-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Cuts.Transfer
public import RecipLen.Textbook

/-!
Excision and the Mayer-Vietoris sequence from the theorem on small simplices, on explicit chains.
-/

@[expose] public section

noncomputable section

namespace RecipLen.Cuts

variable {k : Type} [Field k] {X : Type} [TopologicalSpace X] {A B : Set X}

/-! ### Chains in two open sets -/

theorem chainsIn_inter_mem {q : ℕ} {z : Chain k X q} (hA : z ∈ chainsIn k A q)
    (hB : z ∈ chainsIn k B q) : z ∈ chainsIn k (A ∩ B) q :=
  (Finsupp.mem_supported k z).2 fun _ hσ t ↦
    ⟨(Finsupp.mem_supported k z).1 hA hσ t, (Finsupp.mem_supported k z).1 hB hσ t⟩

theorem bdryFrom_mem_chainsIn {q : ℕ} {z : Chain k X q} (hz : z ∈ chainsIn k A q) :
    bdryFrom k X q z ∈ chainsIn k A (q - 1) := by
  cases q with
  | zero => exact zero_mem _
  | succ q => exact bdry_mem_chainsIn hz

/-- A chain which is small for two sets is the sum of a chain in each of them. -/
theorem two_split {q : ℕ} {z : Chain k X q} (hz : z ∈ smallChains k {A, B} q) :
    ∃ a ∈ chainsIn k A q, ∃ b ∈ chainsIn k B q, a + b = z := by
  obtain ⟨s, hs, w, hw, t, ht, e⟩ := mem_small3.1
    (small3_of_small (S := A) (W := B) (T := B) (by rintro U (rfl | rfl) <;> simp) hz)
  exact ⟨s, hs, w + t, add_mem hw ht, by rw [← e, add_assoc]⟩

/-- A chain in the union of two open sets, whose boundary is a sum of chains in the two sets, is
such a sum up to a boundary. -/
theorem exists_two_split (hsm : SmallSimplices k) (hA : IsOpen A) (hB : IsOpen B) :
    ∀ (q : ℕ) {z : Chain k X q}, z ∈ chainsIn k (A ∪ B) q →
      bdryFrom k X q z ∈ chainsIn k A (q - 1) ⊔ chainsIn k B (q - 1) →
      ∃ a ∈ chainsIn k A q, ∃ b ∈ chainsIn k B q, ∃ w ∈ chainsIn k (A ∪ B) (q + 1),
        a + b + bdry k X q w = z
  | 0, z, hz, _ => by
    obtain ⟨a, ha, b, hb, e⟩ := two_split (k := k) (A := A) (B := B) (z := z)
      ((Finsupp.mem_supported k z).2 fun σ hσ ↦ by
        have h := (Finsupp.mem_supported k z).1 hz hσ
        have hs : Subsingleton (TopSimplex 0) :=
          inferInstanceAs (Subsingleton (Convexity.StdSimplex ℝ (Fin 1)))
        have hsub : ∀ s t : TopSimplex 0, s = t := fun s t ↦ hs.elim s t
        let t₀ : TopSimplex 0 := Convexity.StdSimplex.single 0
        rcases h t₀ with h0 | h0
        · exact ⟨A, by simp, fun t ↦ hsub t₀ t ▸ h0⟩
        · exact ⟨B, by simp, fun t ↦ hsub t₀ t ▸ h0⟩)
    exact ⟨a, ha, b, hb, 0, zero_mem _, by rw [map_zero, add_zero, e]⟩
  | q + 1, z, hz, hb => by
    obtain ⟨a', ha', b', hb', e⟩ := Submodule.mem_sup.1 hb
    have hbd : bdry k ↥(A ∪ B) q (rho (A ∪ B) (q + 1) z) = rho (A ∪ B) q (a' + b') := by
      have e' : a' + b' = bdry k X q z := e
      rw [e']
      conv_rhs => rw [← push_rho hz, bdry_push, rho_push]
    obtain ⟨w, hw⟩ := hsm ↥(A ∪ B) {Subtype.val ⁻¹' A, Subtype.val ⁻¹' B}
      (by
        rintro U (rfl | rfl)
        exacts [hA.preimage continuous_subtype_val, hB.preimage continuous_subtype_val])
      (by
        refine Set.eq_univ_of_forall fun x ↦ ?_
        rcases x.2 with h | h
        · exact ⟨_, .inl rfl, h⟩
        · exact ⟨_, .inr rfl, h⟩) q (rho (A ∪ B) (q + 1) z) (by
          rw [hbd, map_add]
          exact add_mem (small_of_chainsIn (.inl rfl) (rho_mem ha'))
            (small_of_chainsIn (.inr rfl) (rho_mem hb')))
    obtain ⟨a, ha, b, hb, e2⟩ := two_split hw
    refine ⟨push k (inc (A ∪ B)) _ a, push_mem_chainsIn (f := inc (A ∪ B)) (fun x hx ↦ hx) ha,
      push k (inc (A ∪ B)) _ b, push_mem_chainsIn (f := inc (A ∪ B)) (fun x hx ↦ hx) hb,
      push k (inc (A ∪ B)) _ w, push_mem_chainsIn (f := inc (A ∪ B)) (A := Set.univ)
        (fun x _ ↦ x.2) (by simp), ?_⟩
    rw [bdry_push, ← map_add, ← map_add, e2, sub_add_cancel, push_rho hz]

theorem mk_eq_mk {S T : ∀ q, Submodule k (Chain k X q)} {q : ℕ} {z z' : cyclesMod S T q} :
    HomologyMod.mk z = HomologyMod.mk z' ↔ (z : Chain k X q) - z' ∈ boundariesMod S T q := by
  unfold HomologyMod.mk
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  rfl

/-- The map of an inclusion of pairs keeps the chain. -/
theorem explicit_push_mk {A' B' : Set X} (h : Set.MapsTo (ContinuousMap.id X) A A')
    (h' : Set.MapsTo (ContinuousMap.id X) B B') {q : ℕ} {z : Chain k X q}
    (hz : z ∈ cyclesMod (chainsIn k A) (chainsIn k B) q)
    (hz' : z ∈ cyclesMod (chainsIn k A') (chainsIn k B') q) :
    ExplicitRelHomology.push k (ContinuousMap.id X) h h' q (HomologyMod.mk ⟨z, hz⟩) =
      HomologyMod.mk ⟨z, hz'⟩ :=
  congrArg HomologyMod.mk (Subtype.ext (push_id q z))

theorem mem_cyc_zero {a : Chain k X 0} (ha : a ∈ chainsIn k A 0) : a ∈ cyc k A 0 :=
  ⟨ha, by change bdryFrom k X 0 a = 0; rfl⟩

/-! ### Excision -/

/-- Excision on explicit chains. -/
theorem excision_explicit (hsm : SmallSimplices k) (hA : IsOpen A) (hB : IsOpen B) (j : ℕ) :
    Function.Bijective (ExplicitRelHomology.push k (ContinuousMap.id X) (A := A ∩ B) (B := B)
      (A' := A) (B' := A ∪ B) Set.inter_subset_left Set.subset_union_right j) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
    obtain ⟨⟨z, hz⟩, rfl⟩ := HomologyMod.mk_surjective y
    have hy' : push k (ContinuousMap.id X) j z ∈ boundariesMod (chainsIn k A) (chainsIn k (A ∪ B)) j :=
      HomologyMod.mk_eq_zero.1 hy
    rw [push_id] at hy'
    obtain ⟨s, hs, w, hw, e⟩ := mem_boundariesMod.1 hy'
    obtain ⟨a, ha, b, hb, v, -, e2⟩ := exists_two_split hsm hA hB (j + 1) hw (by
      change bdry k X j w ∈ _
      rw [← add_sub_cancel_left s (bdry k X j w), e, sub_eq_neg_add]
      exact Submodule.add_mem_sup (Submodule.neg_mem _ hs) hz.1)
    have e3 : bdry k X j w = bdry k X j a + bdry k X j b := by
      rw [← e2, map_add, map_add, bdry_bdry, add_zero]
    refine HomologyMod.mk_eq_zero.2 (mem_boundariesMod.2 ⟨z - bdry k X j b,
      chainsIn_inter_mem ?_ (sub_mem hz.1 (bdry_mem_chainsIn hb)), b, hb, sub_add_cancel _ _⟩)
    have e4 : z - bdry k X j b = s + bdry k X j a := by rw [← e, e3]; abel
    rw [e4]
    exact add_mem hs (bdry_mem_chainsIn ha)
  · intro y
    obtain ⟨⟨z, hz⟩, rfl⟩ := HomologyMod.mk_surjective y
    obtain ⟨a, ha, b, hb, w, hw, e⟩ := exists_two_split hsm hA hB j hz.1
      (Submodule.mem_sup_left hz.2)
    have hbc : b ∈ cyclesMod (chainsIn k (A ∩ B)) (chainsIn k B) j := by
      refine ⟨hb, chainsIn_inter_mem ?_ (bdryFrom_mem_chainsIn hb)⟩
      have e1 : bdryFrom k X j b = bdryFrom k X j z - bdryFrom k X j a := by
        rw [← e, map_add, map_add, bdryFrom_bdry]; abel
      rw [e1]
      exact sub_mem hz.2 (bdryFrom_mem_chainsIn ha)
    refine ⟨HomologyMod.mk ⟨b, hbc⟩, ?_⟩
    have hbc' : b ∈ cyclesMod (chainsIn k A) (chainsIn k (A ∪ B)) j :=
      ⟨chainsIn_mono Set.subset_union_right _ hb, chainsIn_mono Set.inter_subset_left _ hbc.2⟩
    rw [explicit_push_mk Set.inter_subset_left Set.subset_union_right hbc hbc', mk_eq_mk]
    exact mem_boundariesMod.2 ⟨-a, neg_mem ha, -w, neg_mem hw, by
      change -a + bdry k X j (-w) = b - z
      rw [← e, map_neg]; abel⟩

/-- **Excision** [Hatcher, Theorem 2.20] from small simplices [Hatcher, Proposition 2.21]. -/
theorem excision_of_smallSimplices (hsm : SmallSimplices k) : Excision k := by
  intro X _ A B hA hB j
  have key := ((relHomologyEquiv k (Set.subset_union_left : A ⊆ A ∪ B) j).symm.bijective.comp
    (excision_explicit hsm hA hB j)).comp
      (relHomologyEquiv k (Set.inter_subset_right : A ∩ B ⊆ B) j).bijective
  convert key using 1
  funext y
  exact (((relHomologyEquiv k (Set.subset_union_left : A ⊆ A ∪ B) j).symm_apply_eq).2
    (relHomologyEquiv_relHomologyMap k _ _ Set.inter_subset_left Set.subset_union_right j y).symm).symm

/-! ### Classes of cycles -/

/-- The class of a cycle in the homology of a subset. -/
def cycClass (A : Set X) (j : ℕ) (c : Chain k X j) (hc : c ∈ cyc k A j) : setHomology k A j :=
  (setEquiv k A j).symm (HomologyMod.mk ⟨c, mem_cyclesMod_empty.2 hc⟩)

theorem exists_cycClass {j : ℕ} (z : setHomology k A j) : ∃ c hc, z = cycClass A j c hc := by
  obtain ⟨c, hc⟩ := HomologyMod.mk_surjective (setEquiv k A j z)
  refine ⟨c.1, mem_cyclesMod_empty.1 c.2, ?_⟩
  rw [cycClass, LinearEquiv.eq_symm_apply]
  exact hc.symm

theorem cycClass_eq_zero {j : ℕ} {c : Chain k X j} {hc : c ∈ cyc k A j} :
    cycClass A j c hc = 0 ↔ c ∈ bds k A j := by
  rw [cycClass, LinearEquiv.map_eq_zero_iff, HomologyMod.mk_eq_zero, boundariesMod_empty_eq]

theorem cycClass_add {j : ℕ} {c c' : Chain k X j} (hc : c ∈ cyc k A j) (hc' : c' ∈ cyc k A j) :
    cycClass A j c hc + cycClass A j c' hc' = cycClass A j (c + c') (add_mem hc hc') := by
  unfold cycClass
  rw [← map_add, ← map_add]
  rfl

theorem cycClass_neg {j : ℕ} {c : Chain k X j} (hc : c ∈ cyc k A j) :
    -cycClass A j c hc = cycClass A j (-c) (neg_mem hc) := by
  unfold cycClass
  rw [← map_neg, ← map_neg]
  rfl

theorem cycClass_congr {j : ℕ} {c c' : Chain k X j} {hc : c ∈ cyc k A j} {hc' : c' ∈ cyc k A j}
    (h : c - c' ∈ bds k A j) : cycClass A j c hc = cycClass A j c' hc' := by
  rw [← sub_eq_zero, sub_eq_add_neg, cycClass_neg, cycClass_add, cycClass_eq_zero, ← sub_eq_add_neg]
  exact h

theorem map_cycClass (h : A ⊆ B) {j : ℕ} {c : Chain k X j} (hc : c ∈ cyc k A j) :
    setHomologyMap k h j (cycClass A j c hc) = cycClass B j c (cyc_mono h j hc) := by
  rw [cycClass, cycClass, LinearEquiv.eq_symm_apply, setEquiv_map, LinearEquiv.apply_symm_apply, push_id_mk]

/-! ### The connecting map -/

/-- The connecting map on explicit chains: the boundary. -/
def bdryClass (A B : Set X) (j : ℕ) : ExplicitRelHomology k (A ∩ B) B (j + 1) →ₗ[k]
    ExplicitRelHomology k ∅ (A ∩ B) j :=
  HomologyMod.map (bdry k X j)
    (fun z hz ↦ mem_cyclesMod_empty.2 ⟨hz.2, bdryFrom_bdry j z⟩)
    (fun z hz ↦ by
      obtain ⟨s, hs, w, -, rfl⟩ := mem_boundariesMod.1 hz
      rw [map_add, bdry_bdry, add_zero, boundariesMod_empty_eq]
      exact ⟨s, hs, rfl⟩)

variable (hsm : SmallSimplices k) (hA : IsOpen A) (hB : IsOpen B)

/-- The connecting map of the Mayer-Vietoris sequence: `[a + b] ↦ [∂b]`. -/
def mvMap (j : ℕ) : setHomology k (A ∪ B) (j + 1) →ₗ[k] setHomology k (A ∩ B) j :=
  (setEquiv k (A ∩ B) j).symm.toLinearMap ∘ₗ bdryClass A B j ∘ₗ
    (LinearEquiv.ofBijective _ (excision_explicit hsm hA hB (j + 1))).symm.toLinearMap ∘ₗ
      ExplicitRelHomology.push k (ContinuousMap.id X) (A := ∅) (B := A ∪ B) (A' := A)
        (B' := A ∪ B) (Set.mapsTo_empty _ _) (Set.mapsTo_id _) (j + 1) ∘ₗ
        (setEquiv k (A ∪ B) (j + 1)).toLinearMap

theorem add_mem_cyc {j : ℕ} {a b : Chain k X (j + 1)} (ha : a ∈ chainsIn k A (j + 1))
    (hb : b ∈ chainsIn k B (j + 1)) (h : bdry k X j a + bdry k X j b = 0) :
    a + b ∈ cyc k (A ∪ B) (j + 1) :=
  ⟨add_mem (chainsIn_mono Set.subset_union_left _ ha) (chainsIn_mono Set.subset_union_right _ hb),
    (map_add (bdry k X j) a b).trans h⟩

theorem bdry_mem_cyc_inter {j : ℕ} {a b : Chain k X (j + 1)} (ha : a ∈ chainsIn k A (j + 1))
    (hb : b ∈ chainsIn k B (j + 1)) (h : bdry k X j a + bdry k X j b = 0) :
    bdry k X j b ∈ cyc k (A ∩ B) j := by
  refine ⟨chainsIn_inter_mem ?_ (bdry_mem_chainsIn hb), bdryFrom_bdry j b⟩
  rw [eq_neg_of_add_eq_zero_right h]
  exact neg_mem (bdry_mem_chainsIn ha)

theorem mvMap_cycClass {j : ℕ} {a b : Chain k X (j + 1)} (ha : a ∈ chainsIn k A (j + 1))
    (hb : b ∈ chainsIn k B (j + 1)) (h : bdry k X j a + bdry k X j b = 0) :
    mvMap hsm hA hB j (cycClass (A ∪ B) (j + 1) (a + b) (add_mem_cyc ha hb h)) =
      cycClass (A ∩ B) j (bdry k X j b) (bdry_mem_cyc_inter ha hb h) := by
  have hbc : b ∈ cyclesMod (chainsIn k (A ∩ B)) (chainsIn k B) (j + 1) :=
    ⟨hb, (bdry_mem_cyc_inter ha hb h).1⟩
  have key : (LinearEquiv.ofBijective _ (excision_explicit hsm hA hB (j + 1))).symm
      (ExplicitRelHomology.push k (ContinuousMap.id X) (A := ∅) (B := A ∪ B) (A' := A)
        (B' := A ∪ B) (Set.mapsTo_empty _ _) (Set.mapsTo_id _) (j + 1)
        (HomologyMod.mk ⟨a + b, mem_cyclesMod_empty.2 (add_mem_cyc ha hb h)⟩)) =
      HomologyMod.mk ⟨b, hbc⟩ := by
    have h1 : a + b ∈ cyclesMod (chainsIn k A) (chainsIn k (A ∪ B)) (j + 1) :=
      ⟨(add_mem_cyc ha hb h).1, by
        change bdry k X j (a + b) ∈ chainsIn k A j
        rw [map_add, h]; exact zero_mem _⟩
    have h2 : b ∈ cyclesMod (chainsIn k A) (chainsIn k (A ∪ B)) (j + 1) :=
      ⟨chainsIn_mono Set.subset_union_right _ hb, chainsIn_mono Set.inter_subset_left _ hbc.2⟩
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply,
      explicit_push_mk (Set.mapsTo_empty _ _) (Set.mapsTo_id _) _ h1,
      explicit_push_mk Set.inter_subset_left Set.subset_union_right hbc h2, mk_eq_mk]
    change a + b - b ∈ _
    rw [add_sub_cancel_right]
    exact Submodule.mem_sup_left ha
  unfold mvMap cycClass
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [key]
  rfl

include hsm hA hB in
/-- Every class of positive degree in the union is the class of a sum `a + b`. -/
theorem exists_cycClass_add {j : ℕ} (z : setHomology k (A ∪ B) (j + 1)) :
    ∃ (a b : Chain k X (j + 1)) (ha : a ∈ chainsIn k A (j + 1)) (hb : b ∈ chainsIn k B (j + 1))
      (h : bdry k X j a + bdry k X j b = 0),
      z = cycClass (A ∪ B) (j + 1) (a + b) (add_mem_cyc ha hb h) := by
  obtain ⟨c, hc, rfl⟩ := exists_cycClass z
  have hc0 : bdry k X j c = 0 := hc.2
  obtain ⟨a, ha, b, hb, w, hw, e⟩ := exists_two_split hsm hA hB (j + 1) hc.1 (by
    change bdry k X j c ∈ _
    rw [hc0]; exact zero_mem _)
  have h : bdry k X j a + bdry k X j b = 0 := by
    rw [← e, map_add, map_add, bdry_bdry, add_zero] at hc0; exact hc0
  exact ⟨a, b, ha, hb, h, cycClass_congr ⟨w, hw, by rw [← e, add_sub_cancel_left]⟩⟩

variable (X) in
/-- **The Mayer-Vietoris sequence** [Hatcher, Section 2.2] from small simplices. -/
def mayerVietoris (hsm : SmallSimplices k) : MayerVietoris k X where
  δ hA hB j := mvMap hsm hA hB j
  exact_union := by
    intro A B hA hB j z
    constructor
    · intro hz
      obtain ⟨a, b, ha, hb, h, rfl⟩ := exists_cycClass_add hsm hA hB z
      rw [mvMap_cycClass hsm hA hB ha hb h, cycClass_eq_zero] at hz
      obtain ⟨c, hc, e⟩ := hz
      have h1 : a + c ∈ cyc k A (j + 1) :=
        ⟨add_mem ha (chainsIn_mono Set.inter_subset_left _ hc), by
          change bdry k X j (a + c) = 0
          rw [map_add, e, h]⟩
      have h2 : b - c ∈ cyc k B (j + 1) :=
        ⟨sub_mem hb (chainsIn_mono Set.inter_subset_right _ hc), by
          change bdry k X j (b - c) = 0
          rw [map_sub, e, sub_self]⟩
      refine ⟨cycClass A (j + 1) _ h1, cycClass B (j + 1) _ h2, ?_⟩
      rw [map_cycClass, map_cycClass, cycClass_add]
      exact cycClass_congr (by rw [show a + b - (a + c + (b - c)) = 0 by abel]; exact zero_mem _)
    · rintro ⟨x, y, rfl⟩
      obtain ⟨a, ha, rfl⟩ := exists_cycClass x
      obtain ⟨b, hb, rfl⟩ := exists_cycClass y
      have ha0 : bdry k X j a = 0 := ha.2
      have hb0 : bdry k X j b = 0 := hb.2
      rw [map_cycClass, map_cycClass, cycClass_add,
        mvMap_cycClass hsm hA hB ha.1 hb.1 (by rw [ha0, hb0, add_zero]), cycClass_eq_zero, hb0]
      exact zero_mem _
  exact_inter := by
    intro A B hA hB j w
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨a, b, ha, hb, h, rfl⟩ := exists_cycClass_add hsm hA hB z
      rw [mvMap_cycClass hsm hA hB ha hb h, map_cycClass, map_cycClass, cycClass_eq_zero, cycClass_eq_zero]
      exact ⟨⟨-a, neg_mem ha, by rw [map_neg, eq_neg_of_add_eq_zero_right h]⟩, ⟨b, hb, rfl⟩⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨c, hc, rfl⟩ := exists_cycClass w
      rw [map_cycClass, cycClass_eq_zero] at h1 h2
      obtain ⟨a, ha, e1⟩ := h1
      obtain ⟨b, hb, e2⟩ := h2
      have h : bdry k X j (-a) + bdry k X j b = 0 := by rw [map_neg, e1, e2, neg_add_cancel]
      refine ⟨_, (mvMap_cycClass hsm hA hB (neg_mem ha) hb h).trans (cycClass_congr ?_)⟩
      rw [e2, sub_self]
      exact zero_mem _
  exact_sum := by
    intro A B hA hB j x y
    constructor
    · intro hxy
      obtain ⟨a, ha, rfl⟩ := exists_cycClass x
      obtain ⟨b, hb, rfl⟩ := exists_cycClass y
      rw [map_cycClass, map_cycClass, cycClass_add, cycClass_eq_zero] at hxy
      obtain ⟨w, hw, e⟩ := hxy
      obtain ⟨a', ha', b', hb', v, -, e2⟩ := exists_two_split hsm hA hB (j + 1) hw (by
        change bdry k X j w ∈ _
        rw [e]; exact Submodule.add_mem_sup ha.1 hb.1)
      have e3 : bdry k X j a' + bdry k X j b' = a + b := by
        rw [← e, ← e2, map_add, map_add, bdry_bdry, add_zero]
      have e4 : a - bdry k X j a' = bdry k X j b' - b := by
        rw [sub_eq_sub_iff_add_eq_add, ← e3, add_comm]
      have hc : a - bdry k X j a' ∈ cyc k (A ∩ B) j := by
        refine ⟨chainsIn_inter_mem (sub_mem ha.1 (bdry_mem_chainsIn ha')) ?_,
          (sub_mem ha (bds_le_cyc A j ⟨a', ha', rfl⟩)).2⟩
        rw [e4]
        exact sub_mem (bdry_mem_chainsIn hb') hb.1
      refine ⟨cycClass (A ∩ B) j _ hc, ?_, ?_⟩
      · rw [map_cycClass]
        exact cycClass_congr ⟨-a', neg_mem ha', by rw [map_neg]; abel⟩
      · rw [map_cycClass, cycClass_neg]
        exact cycClass_congr ⟨b', hb', by rw [e4]; abel⟩
    · rintro ⟨w, rfl, hy⟩
      have hy' : y = -setHomologyMap k (Set.inter_subset_right : A ∩ B ⊆ B) j w := by
        rw [hy, neg_neg]
      obtain ⟨c, hc, rfl⟩ := exists_cycClass w
      rw [hy', map_neg, map_cycClass, map_cycClass, map_cycClass, map_cycClass, add_neg_cancel]
  surjective_zero := by
    intro A B hA hB z
    obtain ⟨c, hc, rfl⟩ := exists_cycClass z
    obtain ⟨a, ha, b, hb, w, hw, e⟩ := exists_two_split hsm hA hB 0 hc.1 (zero_mem _)
    refine ⟨cycClass A 0 a (mem_cyc_zero ha), cycClass B 0 b (mem_cyc_zero hb), ?_⟩
    rw [map_cycClass, map_cycClass, cycClass_add]
    exact cycClass_congr ⟨w, hw, by rw [← e, add_sub_cancel_left]⟩
  natural := by
    intro A B A' B' hA hB hA' hB' h h' j z
    obtain ⟨a, b, ha, hb, h0, rfl⟩ := exists_cycClass_add hsm hA hB z
    rw [map_cycClass, mvMap_cycClass hsm hA hB ha hb h0, map_cycClass]
    exact mvMap_cycClass hsm hA' hB' (chainsIn_mono h _ ha) (chainsIn_mono h' _ hb) h0

/-- The Mayer-Vietoris sequence exists for every space. -/
theorem mayerVietoris_of_smallSimplices (hsm : SmallSimplices k) (X : Type) [TopologicalSpace X] :
    Nonempty (MayerVietoris k X) := ⟨mayerVietoris X hsm⟩

end RecipLen.Cuts
