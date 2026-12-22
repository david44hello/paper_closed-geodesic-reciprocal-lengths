-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import GeodesicReciprocal.Defs.MultiGen
public import GeodesicReciprocal.Proofs.AnalyticCore
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace GeodesicReciprocal

/-- Coboundary submodule inside `ker (G.d j)`. -/
private def coboundaries (G : GradedQComplex) : ∀ j : ℕ, Submodule ℚ (LinearMap.ker (G.d j))
  | 0 => ⊥
  | j' + 1 => (LinearMap.range (G.d j')).comap (LinearMap.ker (G.d (j' + 1))).subtype

private lemma betti_eq_finrank_quot (G : GradedQComplex) (j : ℕ) :
    G.betti j = Module.finrank ℚ (LinearMap.ker (G.d j) ⧸ coboundaries G j) := by
  cases j with
  | zero =>
    dsimp [GradedQComplex.betti, coboundaries]
    exact (LinearEquiv.finrank_eq (Submodule.quotEquivOfEqBot ⊥ rfl)).symm
  | succ j' => rfl

private lemma finrank_comap_subtype_eq {V : Type*} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    (W : Submodule ℚ V) (S : Submodule ℚ V) (hSW : S ≤ W) :
    Module.finrank ℚ (S.comap W.subtype) = Module.finrank ℚ S := by
  have hmap : (S.comap W.subtype).map W.subtype = S :=
    Submodule.map_comap_eq_of_le (by simpa [Submodule.range_subtype] using hSW)
  have heq := LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective W.subtype (Submodule.injective_subtype W) (S.comap W.subtype))
  rwa [hmap] at heq

private lemma finrank_le_of_ker_le_surj {U V W : Type*}
    [AddCommGroup U] [Module ℚ U] [Module.Finite ℚ U]
    [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    [AddCommGroup W] [Module ℚ W] [Module.Finite ℚ W]
    (f : U →ₗ[ℚ] V) (g : U →ₗ[ℚ] W)
    (hsurj : Function.Surjective g) (hker : LinearMap.ker f ≤ LinearMap.ker g) :
    Module.finrank ℚ W ≤ Module.finrank ℚ V := by
  have hrf := LinearMap.finrank_range_add_finrank_ker f
  have hrg := LinearMap.finrank_range_add_finrank_ker g
  have hker_le : Module.finrank ℚ (LinearMap.ker f) ≤ Module.finrank ℚ (LinearMap.ker g) :=
    Submodule.finrank_mono hker
  have hrng_g : Module.finrank ℚ (LinearMap.range g) = Module.finrank ℚ W := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
  have hrng_f : Module.finrank ℚ (LinearMap.range f) ≤ Module.finrank ℚ V :=
    Submodule.finrank_le (LinearMap.range f)
  omega

/-- Cast-transport helpers to avoid dependent elimination on arithmetic equalities. -/
private lemma cast_add_C (G : GradedQComplex) {a b : ℕ} (h : a = b) (x y : G.C a) :
    cast (congrArg G.C h) (x + y) = cast (congrArg G.C h) x + cast (congrArg G.C h) y := by
  subst h; rfl

private lemma cast_smul_C (G : GradedQComplex) {a b : ℕ} (h : a = b) (r : ℚ) (x : G.C a) :
    cast (congrArg G.C h) (r • x) = r • cast (congrArg G.C h) x := by
  subst h; rfl

private lemma cast_zero_C (G : GradedQComplex) {a b : ℕ} (h : a = b) :
    cast (congrArg G.C h) (0 : G.C a) = (0 : G.C b) := by
  subst h; rfl

private lemma cast_d_C (G : GradedQComplex) {a b : ℕ} (h : a = b) (x : G.C a) :
    G.d b (cast (congrArg G.C h) x) = cast (congrArg G.C (congrArg (· + 1) h)) (G.d a x) := by
  subst h; rfl

private lemma cast_proj_C {B B' : GradedQComplex} {k : ℕ} (step : ClosedNonZeroDivisorStep B B' k)
    {a b : ℕ} (h : a = b) (x : B.C a) :
    step.proj b (cast (congrArg B.C h) x) = cast (congrArg B'.C h) (step.proj a x) := by
  subst h; rfl

private lemma cast_eq_zero_iff (G : GradedQComplex) {a b : ℕ} (h : a = b) (x : G.C a) :
    cast (congrArg G.C h) x = 0 ↔ x = 0 := by
  subst h; rfl

private lemma coboundaries_zero_eq_bot (G : GradedQComplex) {m : ℕ} (h : m = 0) :
    coboundaries G m = ⊥ := by
  subst h; rfl

private lemma mem_coboundaries_succ (G : GradedQComplex) {m m' : ℕ} (h : m = m' + 1)
    (z : LinearMap.ker (G.d m)) (hz : z ∈ coboundaries G m) :
    ∃ u : G.C m', G.d m' u = cast (congrArg G.C h) z.1 := by
  subst h; exact hz

private lemma cast_mulX {B B' : GradedQComplex} {k : ℕ} (step : ClosedNonZeroDivisorStep B B' k)
    {a b : ℕ} (h : a = b) (x : B.C a) :
    step.mulX b (cast (congrArg B.C h) x) = cast (congrArg B.C (congrArg (k + ·) h)) (step.mulX a x) := by
  subst h; rfl

private lemma cast_projZero_eq_zero (D : SullivanMultiGenData) {a b : ℕ} (h : a = b)
    (x : (D.stage (Fin.last D.r)).C a) (hx : D.projZero a x = 0) :
    D.projZero b (cast (congrArg (D.stage (Fin.last D.r)).C h) x) = 0 := by
  subst h; exact hx

/-- Proof of Lemma 3.1 quotient step.
For a quotient `B → B/(x)` by a closed non-zero-divisor `x` of degree `k ≥ 2`,
`b_j(B/(x)) ≤ b_j(B) + b_{j+1-k}(B)`. -/
theorem lemma_3_1_quotient_betti_step_proof {B B' : GradedQComplex} {k : ℕ}
    (step : ClosedNonZeroDivisorStep B B' k) (j : ℕ) :
    B'.betti j ≤ B.betti j + (if k ≤ j + 1 then B.betti (j + 1 - k) else 0) := by
  rw [betti_eq_finrank_quot B' j]
  set Z' := LinearMap.ker (B'.d j)
  set Bnd' : Submodule ℚ Z' := coboundaries B' j
  let φ : LinearMap.ker (B.d j) →ₗ[ℚ] Z' :=
    { toFun := fun z => ⟨step.proj j z.1, by
        change B'.d j (step.proj j z.1) = 0
        have hc := congrArg (fun f => f z.1) (step.proj_comm_d j)
        dsimp at hc
        rw [hc, z.2, map_zero]⟩
      map_add' := fun x y => by ext; exact map_add _ _ _
      map_smul' := fun r x => by ext; exact map_smul _ _ _ }
  set W : Submodule ℚ Z' := LinearMap.range φ ⊔ Bnd'
  have hBnd_le_W : Bnd' ≤ W := le_sup_right
  have hdecomp : Module.finrank ℚ (Z' ⧸ Bnd') =
      Module.finrank ℚ (W.map Bnd'.mkQ) + Module.finrank ℚ (Z' ⧸ W) := by
    have h1 := Submodule.finrank_quotient_add_finrank Bnd'
    have h2 := Submodule.finrank_quotient_add_finrank W
    have h3 : Module.finrank ℚ (W.map Bnd'.mkQ) + Module.finrank ℚ Bnd' = Module.finrank ℚ W := by
      have hker : LinearMap.ker (Bnd'.mkQ.domRestrict W) = Bnd'.comap W.subtype := by
        ext ⟨w, hw⟩; simp [Submodule.mkQ_apply]
      have hrf := LinearMap.finrank_range_add_finrank_ker (Bnd'.mkQ.domRestrict W)
      have hrng : LinearMap.range (Bnd'.mkQ.domRestrict W) = W.map Bnd'.mkQ := by
        ext x; simp [Submodule.mem_map]
      have hcomap := finrank_comap_subtype_eq W Bnd' hBnd_le_W
      rw [hrng, hker, hcomap] at hrf
      exact hrf
    omega
  -- Part 1: `dim(W.map Bnd'.mkQ) ≤ B.betti j`.
  have hpart1 : Module.finrank ℚ (W.map Bnd'.mkQ) ≤ B.betti j := by
    set f : LinearMap.ker (B.d j) →ₗ[ℚ] (Z' ⧸ Bnd') := Bnd'.mkQ.comp φ
    have hrange_f : LinearMap.range f = W.map Bnd'.mkQ := by
      ext q
      simp only [f, LinearMap.mem_range, LinearMap.comp_apply, Submodule.mem_map]
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨φ z, Submodule.mem_sup_left ⟨z, rfl⟩, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        rcases Submodule.mem_sup.mp hw with ⟨u, ⟨z, rfl⟩, v, hv, rfl⟩
        refine ⟨z, ?_⟩
        rw [map_add, Submodule.mkQ_apply, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero Bnd').mpr hv, add_zero]
    rw [← hrange_f, betti_eq_finrank_quot B j]
    have hcb_le : coboundaries B j ≤ LinearMap.ker f := by
      cases j with
      | zero => exact bot_le
      | succ j' =>
        rintro ⟨z, hz⟩ ⟨x, hx⟩
        change Bnd'.mkQ (φ ⟨z, hz⟩) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        change step.proj (j' + 1) z ∈ LinearMap.range (B'.d j')
        refine ⟨step.proj j' x, ?_⟩
        have hc := congrArg (fun g => g x) (step.proj_comm_d j')
        dsimp at hc
        have hzx : B.d j' x = z := hx
        rw [hc, hzx]
    have hrf := LinearMap.finrank_range_add_finrank_ker f
    have hmono : Module.finrank ℚ (coboundaries B j) ≤ Module.finrank ℚ (LinearMap.ker f) :=
      Submodule.finrank_mono hcb_le
    have hqB := Submodule.finrank_quotient_add_finrank (coboundaries B j)
    omega
  -- Part 2: `dim(Z' / W) ≤ if k ≤ j + 1 then B.betti (j + 1 - k) else 0`.
  have hpart2 : Module.finrank ℚ (Z' ⧸ W) ≤
      if k ≤ j + 1 then B.betti (j + 1 - k) else 0 := by
    split_ifs with hkj
    · set m : ℕ := j + 1 - k
      have hkm : j + 1 = k + m := by omega
      set U := LinearMap.ker ((B'.d j).comp (step.proj j))
      let g : U →ₗ[ℚ] (Z' ⧸ W) :=
        { toFun := fun y => W.mkQ ⟨step.proj j y.1, y.2⟩
          map_add' := fun x y => by
            change W.mkQ ⟨step.proj j (x.1 + y.1), _⟩ =
              W.mkQ ⟨step.proj j x.1, x.2⟩ + W.mkQ ⟨step.proj j y.1, y.2⟩
            rw [← map_add]
            congr 1; ext; exact map_add (step.proj j) x.1 y.1
          map_smul' := fun r x => by
            change W.mkQ ⟨step.proj j (r • x.1), _⟩ = r • W.mkQ ⟨step.proj j x.1, x.2⟩
            rw [← map_smul]
            congr 1; ext; exact map_smul (step.proj j) r x.1 }
      have hg_surj : Function.Surjective g := by
        intro q
        obtain ⟨z', rfl⟩ := Quotient.exists_rep q
        obtain ⟨y, hy⟩ := step.proj_surj j z'.1
        refine ⟨⟨y, ?_⟩, ?_⟩
        · change B'.d j (step.proj j y) = 0
          rw [hy]; exact z'.2
        · change W.mkQ ⟨step.proj j y, _⟩ = W.mkQ z'
          congr 1; ext; exact hy
      have hex_lift : ∀ y : U, ∃ w : B.C m,
          step.mulX m w = cast (congrArg B.C hkm) (B.d j y.1) := by
        intro y
        have hpy : step.proj (j + 1) (B.d j y.1) = 0 := by
          have hc := congrArg (fun f => f y.1) (step.proj_comm_d j)
          dsimp at hc
          rw [← hc]; exact y.2
        have hker : cast (congrArg B.C hkm) (B.d j y.1) ∈ LinearMap.ker (step.proj (k + m)) := by
          change step.proj (k + m) (cast (congrArg B.C hkm) (B.d j y.1)) = 0
          rw [cast_proj_C step hkm, hpy, cast_zero_C B' hkm]
        rw [step.exact_above m] at hker
        exact hker
      let liftFun : U → B.C m := fun y => Classical.choose (hex_lift y)
      have hlift_spec : ∀ y : U,
          step.mulX m (liftFun y) = cast (congrArg B.C hkm) (B.d j y.1) :=
        fun y => Classical.choose_spec (hex_lift y)
      have hlift_closed : ∀ y : U, B.d m (liftFun y) = 0 := by
        intro y
        apply step.mulX_inj (m + 1)
        rw [map_zero]
        have hc := congrArg (fun f => f (liftFun y)) (step.mulX_comm_d m)
        dsimp at hc
        rw [← hc, hlift_spec y, cast_d_C B hkm]
        have hdd : B.d (j + 1) (B.d j y.1) = 0 := by
          have := congrArg (fun f => f y.1) (B.d_comp_d j)
          simpa using this
        rw [hdd, cast_zero_C B (congrArg (· + 1) hkm)]
      let Lker : U →ₗ[ℚ] LinearMap.ker (B.d m) :=
        { toFun := fun y => ⟨liftFun y, hlift_closed y⟩
          map_add' := fun x y => by
            ext
            apply step.mulX_inj m
            change step.mulX m (liftFun (x + y)) = step.mulX m (liftFun x + liftFun y)
            rw [map_add, hlift_spec, hlift_spec, hlift_spec, ← cast_add_C B hkm]
            exact congrArg (cast (congrArg B.C hkm)) (map_add (B.d j) x.1 y.1)
          map_smul' := fun r x => by
            ext
            apply step.mulX_inj m
            change step.mulX m (liftFun (r • x)) = step.mulX m (r • liftFun x)
            rw [map_smul, hlift_spec, hlift_spec, ← cast_smul_C B hkm]
            exact congrArg (cast (congrArg B.C hkm)) (map_smul (B.d j) r x.1) }
      rw [betti_eq_finrank_quot B m]
      set Ψ : U →ₗ[ℚ] (LinearMap.ker (B.d m) ⧸ coboundaries B m) := (coboundaries B m).mkQ.comp Lker
      have hker_le : LinearMap.ker Ψ ≤ LinearMap.ker g := by
        intro y hy
        have hmem : Lker y ∈ coboundaries B m :=
          (Submodule.Quotient.mk_eq_zero (coboundaries B m)).mp hy
        change W.mkQ ⟨step.proj j y.1, y.2⟩ = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        by_cases hm0 : m = 0
        · have hly : liftFun y = 0 := by
            have h0 : Lker y = 0 := by
              rw [coboundaries_zero_eq_bot B hm0] at hmem
              exact hmem
            exact congrArg Subtype.val h0
          have hdy : B.d j y.1 = 0 := by
            have hs := hlift_spec y
            rw [hly, map_zero] at hs
            exact (cast_eq_zero_iff B hkm (B.d j y.1)).mp hs.symm
          exact Submodule.mem_sup_left ⟨⟨y.1, hdy⟩, rfl⟩
        · have hmpos : 1 ≤ m := Nat.pos_of_ne_zero hm0
          set m' : ℕ := m - 1
          have hm_succ : m = m' + 1 := by omega
          have hkm' : k + m' = j := by omega
          obtain ⟨u, hu⟩ := mem_coboundaries_succ B hm_succ (Lker y) hmem
          set x0 : B.C j := cast (congrArg B.C hkm') (step.mulX m' u)
          have hdx0 : B.d j x0 = B.d j y.1 := by
            have h1 : B.d j x0 = cast (congrArg B.C (congrArg (· + 1) hkm')) (B.d (k + m') (step.mulX m' u)) :=
              cast_d_C B hkm' (step.mulX m' u)
            have hc := congrArg (fun f => f u) (step.mulX_comm_d m')
            dsimp at hc
            rw [hc, hu, cast_mulX step hm_succ (Lker y).1] at h1
            have hspec' : step.mulX m (Lker y).1 = cast (congrArg B.C hkm) (B.d j y.1) := hlift_spec y
            rw [hspec'] at h1
            have hcc : ∀ {a b c d : ℕ} (hab : a = b) (hbc : b = c) (hcd : c = d) (v : B.C a),
                cast (congrArg B.C hcd) (cast (congrArg B.C hbc) (cast (congrArg B.C hab) v)) =
                  cast (congrArg B.C (hab.trans (hbc.trans hcd))) v := by
              intro a b c d hab hbc hcd v; subst hab; subst hbc; subst hcd; rfl
            exact h1.trans (hcc hkm (congrArg (k + ·) hm_succ) (congrArg (· + 1) hkm') (B.d j y.1))
          have hclosed : B.d j (y.1 - x0) = 0 := by rw [map_sub, hdx0, sub_self]
          have hpx0 : step.proj j x0 = 0 := by
            dsimp [x0]
            rw [cast_proj_C step hkm']
            have hmemker : step.mulX m' u ∈ LinearMap.ker (step.proj (k + m')) := by
              rw [step.exact_above m']; exact ⟨u, rfl⟩
            change cast (congrArg B'.C hkm') (step.proj (k + m') (step.mulX m' u)) = 0
            rw [hmemker, cast_zero_C B' hkm']
          refine Submodule.mem_sup_left ⟨⟨y.1 - x0, hclosed⟩, ?_⟩
          ext; change step.proj j (y.1 - x0) = step.proj j y.1
          rw [map_sub, hpx0, sub_zero]
      exact finrank_le_of_ker_le_surj Ψ g hg_surj hker_le
    · have hW_top : W = ⊤ := by
        rw [eq_top_iff]
        intro z' _
        obtain ⟨y, hy⟩ := step.proj_surj j z'.1
        have hpy : step.proj (j + 1) (B.d j y) = 0 := by
          have hc := congrArg (fun f => f y) (step.proj_comm_d j)
          dsimp at hc
          rw [← hc, hy]; exact z'.2
        have hdy : B.d j y = 0 := by
          have hker : B.d j y ∈ LinearMap.ker (step.proj (j + 1)) := hpy
          rw [step.exact_below (j + 1) (by omega)] at hker
          exact hker
        refine Submodule.mem_sup_left ⟨⟨y, hdy⟩, ?_⟩
        ext; exact hy
      rw [hW_top]
      have : Subsingleton (Z' ⧸ (⊤ : Submodule ℚ Z')) :=
        Submodule.Quotient.subsingleton_iff.mpr rfl
      exact (Module.finrank_zero_of_subsingleton (R := ℚ) (M := Z' ⧸ (⊤ : Submodule ℚ Z'))).le
  calc Module.finrank ℚ (Z' ⧸ Bnd')
      = Module.finrank ℚ (W.map Bnd'.mkQ) + Module.finrank ℚ (Z' ⧸ W) := hdecomp
    _ ≤ B.betti j + (if k ≤ j + 1 then B.betti (j + 1 - k) else 0) := Nat.add_le_add hpart1 hpart2

/-- Iterated Betti bound across `r` successive closed non-zero-divisor quotients. -/
private lemma betti_iterated_quotient (D : SullivanMultiGenData) :
    ∀ (s : ℕ) (hs : s ≤ D.r) (m : ℕ),
      (∑ i : Fin s, (D.xDeg ⟨i.1, Nat.lt_of_lt_of_le i.2 hs⟩ - 1)) ≤ m →
      (D.stage ⟨s, Nat.lt_succ_of_le hs⟩).betti m ≤
        ∑ S : Finset (Fin s),
          (D.stage 0).betti (m - ∑ i ∈ S, (D.xDeg ⟨i.1, Nat.lt_of_lt_of_le i.2 hs⟩ - 1)) := by
  intro s
  induction s with
  | zero =>
    intro hs m _
    have h0 : (⟨0, Nat.lt_succ_of_le hs⟩ : Fin (D.r + 1)) = 0 := rfl
    rw [h0]
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Finset.eq_empty_of_isEmpty S
    rw [huniv, Finset.sum_singleton, Finset.sum_empty, Nat.sub_zero]
  | succ s ih =>
    intro hs m hm
    have hs' : s ≤ D.r := Nat.le_of_succ_le hs
    set i0 : Fin D.r := ⟨s, hs⟩
    have hstep := lemma_3_1_quotient_betti_step_proof (D.step i0) m
    have hk_ge : 2 ≤ D.xDeg i0 := D.hxDeg_ge i0
    have hsum_split :
        (∑ i : Fin (s + 1), (D.xDeg ⟨i.1, Nat.lt_of_lt_of_le i.2 hs⟩ - 1)) =
        (∑ i : Fin s, (D.xDeg ⟨i.1, Nat.lt_of_lt_of_le i.2 hs'⟩ - 1)) + (D.xDeg i0 - 1) := by
      rw [Fin.sum_univ_castSucc]; rfl
    have hm1 : (∑ i : Fin s, (D.xDeg ⟨i.1, Nat.lt_of_lt_of_le i.2 hs'⟩ - 1)) ≤ m := by omega
    have hkj : D.xDeg i0 ≤ m + 1 := by omega
    have hm2 : (∑ i : Fin s, (D.xDeg ⟨i.1, Nat.lt_of_lt_of_le i.2 hs'⟩ - 1)) ≤ m - (D.xDeg i0 - 1) := by
      omega
    have hsub_eq : m + 1 - D.xDeg i0 = m - (D.xDeg i0 - 1) := by omega
    simp only [hkj, ↓reduceIte, hsub_eq] at hstep
    have hih1 := ih hs' m hm1
    have hih2 := ih hs' (m - (D.xDeg i0 - 1)) hm2
    have hsucc_eq : i0.succ = ⟨s + 1, Nat.lt_succ_of_le hs⟩ := rfl
    have hcast_eq : i0.castSucc = ⟨s, Nat.lt_succ_of_le hs'⟩ := rfl
    rw [hsucc_eq, hcast_eq] at hstep
    -- Partition `Finset (Fin (s + 1))` by membership of `Fin.last s`.
    let f_out : Finset (Fin s) → Finset (Fin (s + 1)) := fun S => S.map Fin.castSuccEmb
    let f_in : Finset (Fin s) → Finset (Fin (s + 1)) := fun S => insert (Fin.last s) (S.map Fin.castSuccEmb)
    have hf_out_inj : Function.Injective f_out := fun _ _ h => Finset.map_injective Fin.castSuccEmb h
    have hf_in_inj : Function.Injective f_in := by
      intro S1 S2 h
      have h1 : Fin.last s ∉ S1.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
      have h2 : Fin.last s ∉ S2.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
      have he : S1.map Fin.castSuccEmb = S2.map Fin.castSuccEmb := by
        have := congrArg (fun T => T.erase (Fin.last s)) h
        simpa [f_in, Finset.erase_insert h1, Finset.erase_insert h2] using this
      exact Finset.map_injective Fin.castSuccEmb he
    set A0 : Finset (Finset (Fin (s + 1))) := Finset.univ.filter (fun T => Fin.last s ∉ T)
    set A1 : Finset (Finset (Fin (s + 1))) := Finset.univ.filter (fun T => Fin.last s ∈ T)
    have hA0_eq : A0 = Finset.univ.image f_out := by
      ext T
      simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f_out]
      constructor
      · intro hnot
        refine ⟨Finset.univ.filter (fun y : Fin s => y.castSucc ∈ T), ?_⟩
        ext x
        refine Fin.lastCases ?_ ?_ x
        · simp [hnot, Fin.castSucc_ne_last]
        · intro y
          simp only [Finset.mem_map, Fin.castSuccEmb_apply, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨a, ha, hya⟩
            rwa [← Fin.castSucc_inj.mp hya]
          · intro hy
            exact ⟨y, hy, rfl⟩
      · rintro ⟨S, rfl⟩; simp [Fin.castSucc_ne_last]
    have hA1_eq : A1 = Finset.univ.image f_in := by
      ext T
      simp only [A1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f_in]
      constructor
      · intro hmem
        refine ⟨Finset.univ.filter (fun y : Fin s => y.castSucc ∈ T), ?_⟩
        ext x
        refine Fin.lastCases ?_ ?_ x
        · simp [hmem]
        · intro y
          simp only [Finset.mem_insert, Fin.castSucc_ne_last, false_or, Finset.mem_map,
            Fin.castSuccEmb_apply, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨a, ha, hya⟩
            rwa [← Fin.castSucc_inj.mp hya]
          · intro hy
            exact ⟨y, hy, rfl⟩
      · rintro ⟨S, rfl⟩; exact Finset.mem_insert_self _ _
    let term : Finset (Fin (s + 1)) → ℕ :=
      fun S => (D.stage 0).betti (m - ∑ i ∈ S, (D.xDeg ⟨i.1, Nat.lt_of_lt_of_le i.2 hs⟩ - 1))
    have hsplit_sum : (∑ S : Finset (Fin (s + 1)), term S) = (∑ S ∈ A1, term S) + ∑ S ∈ A0, term S := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset (Fin (s + 1)) => Fin.last s ∈ T)]
    have hsum_A0 : ∑ S ∈ A0, term S =
        ∑ S : Finset (Fin s), (D.stage 0).betti (m - ∑ i ∈ S, (D.xDeg ⟨i.1, Nat.lt_of_lt_of_le i.2 hs'⟩ - 1)) := by
      rw [hA0_eq, Finset.sum_image (fun _ _ _ _ h => hf_out_inj h)]
      refine Finset.sum_congr rfl (fun S _ => ?_)
      dsimp [term, f_out]
      rw [Finset.sum_map]
      rfl
    have hsum_A1 : ∑ S ∈ A1, term S =
        ∑ S : Finset (Fin s), (D.stage 0).betti ((m - (D.xDeg i0 - 1)) -
          ∑ i ∈ S, (D.xDeg ⟨i.1, Nat.lt_of_lt_of_le i.2 hs'⟩ - 1)) := by
      rw [hA1_eq, Finset.sum_image (fun _ _ _ _ h => hf_in_inj h)]
      refine Finset.sum_congr rfl (fun S _ => ?_)
      dsimp [term, f_in]
      have hnot : Fin.last s ∉ S.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
      rw [Finset.sum_insert hnot, Finset.sum_map, Nat.sub_sub]
      rfl
    have hrhs : (∑ S : Finset (Fin (s + 1)), term S) =
        (∑ S : Finset (Fin s), (D.stage 0).betti (m - ∑ i ∈ S, (D.xDeg ⟨i.1, Nat.lt_of_lt_of_le i.2 hs'⟩ - 1))) +
        (∑ S : Finset (Fin s), (D.stage 0).betti ((m - (D.xDeg i0 - 1)) -
          ∑ i ∈ S, (D.xDeg ⟨i.1, Nat.lt_of_lt_of_le i.2 hs'⟩ - 1))) := by
      rw [hsplit_sum, hsum_A0, hsum_A1, add_comm]
    change (D.stage ⟨s + 1, Nat.lt_succ_of_le hs⟩).betti m ≤ ∑ S : Finset (Fin (s + 1)), term S
    omega

/-- Helper: `t + 1` cocycles in degree `deg` whose images under a coboundary-killing map `p`
are linearly independent force `t + 1 ≤ G.betti deg`. -/
private lemma betti_ge_of_projZero_indep (G : GradedQComplex) (deg t : ℕ)
    (target : Type) [AddCommGroup target] [Module ℚ target]
    (p : G.C deg →ₗ[ℚ] target)
    (hp_zero : ∀ d' : ℕ, (h : deg = d' + 1) → ∀ w : G.C d',
      p (cast (congrArg G.C h.symm) (G.d d' w)) = 0)
    (cyc : Fin (t + 1) → LinearMap.ker (G.d deg))
    (hindep : ∀ f : Fin (t + 1) → ℚ, (∑ u : Fin (t + 1), f u • p (cyc u).1) = 0 → ∀ u, f u = 0) :
    t + 1 ≤ G.betti deg := by
  rw [betti_eq_finrank_quot G deg]
  let F : (Fin (t + 1) → ℚ) →ₗ[ℚ] (LinearMap.ker (G.d deg) ⧸ coboundaries G deg) :=
    { toFun := fun f => (coboundaries G deg).mkQ (∑ u : Fin (t + 1), f u • cyc u)
      map_add' := fun f1 f2 => by simp [add_smul, Finset.sum_add_distrib, map_add]
      map_smul' := fun r f => by simp [Finset.smul_sum, mul_smul, map_smul] }
  have hFinj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    ext u
    apply hindep f
    have hmem : (∑ v : Fin (t + 1), f v • cyc v) ∈ coboundaries G deg :=
      (Submodule.Quotient.mk_eq_zero (coboundaries G deg)).mp hf
    have hp_sum : p (∑ v : Fin (t + 1), f v • (cyc v).1) = 0 := by
      cases deg with
      | zero =>
        have h0 : (∑ v : Fin (t + 1), f v • cyc v) = 0 := hmem
        have hv : (∑ v : Fin (t + 1), f v • (cyc v).1) = 0 := by
          have := congrArg Subtype.val h0
          simpa using this
        rw [hv, map_zero]
      | succ d' =>
        rcases hmem with ⟨w, hw⟩
        have hv : (∑ v : Fin (t + 1), f v • (cyc v).1) = G.d d' w := by
          have : (∑ v : Fin (t + 1), f v • cyc v).1 = G.d d' w := hw.symm
          simpa using this
        rw [hv]
        exact hp_zero d' rfl w
    rw [map_sum] at hp_sum
    simpa [map_smul] using hp_sum
  have hle := LinearMap.finrank_le_finrank_of_injective hFinj
  rw [Module.finrank_pi] at hle
  simpa using hle

/-- Proof of Lemma 3.1 for `SullivanMultiGenData`: positive density of large free-loop Betti numbers. -/
theorem lemma_3_1_many_betti_proof (D : SullivanMultiGenData) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      c * X ≤ (((Finset.Icc (Nat.ceil X) (Nat.floor (2 * X))).filter
        (fun j : ℕ => c * X ≤ ((D.stage 0).betti j : ℝ))).card : ℝ) := by
  classical
  set e : ℕ := ∑ i : Fin D.r, (D.xDeg i - 1)
  set l : ℕ := Nat.lcm (D.yDeg - 1) (D.zDeg - 1)
  have hl_pos : 1 ≤ l := by
    have h1 : 0 < D.yDeg - 1 := by have := D.hyDeg; omega
    have h2 : 0 < D.zDeg - 1 := by have := D.hzDeg; omega
    exact Nat.lcm_pos h1 h2
  have hbetti_final : ∀ t : ℕ, t + 1 ≤ (D.stage (Fin.last D.r)).betti (e + t * l) := by
    intro t
    set G := D.stage (Fin.last D.r)
    set deg := e + t * l
    let cyc : Fin (t + 1) → LinearMap.ker (G.d deg) := fun u =>
      ⟨cast (congrArg G.C (monomialDeg_lcm_eq e D.yDeg D.zDeg t u.1 (Nat.le_of_lt_succ u.2)))
        (D.monomialCycle (u.1 * l / (D.yDeg - 1)) ((t - u.1) * l / (D.zDeg - 1))), by
        change G.d deg _ = 0
        rw [cast_d_C G (monomialDeg_lcm_eq e D.yDeg D.zDeg t u.1 (Nat.le_of_lt_succ u.2)),
          D.monomialCycle_closed,
          cast_zero_C G (congrArg (· + 1) (monomialDeg_lcm_eq e D.yDeg D.zDeg t u.1 (Nat.le_of_lt_succ u.2)))]⟩
    refine betti_ge_of_projZero_indep G deg t (D.target deg) (D.projZero deg) ?_ cyc ?_
    · intro d' hd' w
      have h0 : D.projZero (d' + 1) (G.d d' w) = 0 := by
        have := congrArg (fun f => f w) (D.projZero_comp_d d')
        simpa using this
      exact cast_projZero_eq_zero D hd'.symm (G.d d' w) h0
    · intro f hf
      exact D.monomial_proj_indep t f hf
  set p2 : ℕ := 2 ^ D.r
  have hp2_pos : 0 < p2 := Nat.pos_of_ne_zero (by positivity)
  set c : ℝ := 1 / (8 * (l : ℝ) * (p2 : ℝ))
  have hc_pos : 0 < c := by positivity
  set X₀ : ℝ := max (8 * (e : ℝ) + 8 * (l : ℝ)) 16
  refine ⟨c, hc_pos, X₀, fun X hX => ?_⟩
  have hX_e : 8 * (e : ℝ) + 8 * (l : ℝ) ≤ X := le_trans (le_max_left _ _) hX
  have hX16 : 16 ≤ X := le_trans (le_max_right _ _) hX
  set tMin : ℕ := Nat.ceil ((5 * X / 4 - (e : ℝ)) / (l : ℝ))
  set tMax : ℕ := Nat.floor ((7 * X / 4 - (e : ℝ)) / (l : ℝ))
  set Ts : Finset ℕ := Finset.Icc tMin tMax
  have hl_rpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl_pos
  have hTs_card : X / (4 * (l : ℝ)) ≤ (Ts.card : ℝ) := by
    have ht1 : (tMin : ℝ) < (5 * X / 4 - (e : ℝ)) / (l : ℝ) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (by linarith) hl_rpos.le)
    have ht2 : (7 * X / 4 - (e : ℝ)) / (l : ℝ) - 1 < (tMax : ℝ) := by
      have := Nat.lt_floor_add_one ((7 * X / 4 - (e : ℝ)) / (l : ℝ))
      linarith
    have hle_t : tMin ≤ tMax := by
      have : (tMin : ℝ) ≤ (tMax : ℝ) := by
        have hdiff : ((7 * X / 4 - (e : ℝ)) / (l : ℝ) - 1) - ((5 * X / 4 - (e : ℝ)) / (l : ℝ) + 1) =
            X / (2 * (l : ℝ)) - 2 := by field_simp [hl_rpos.ne']; ring
        have hge2 : 2 ≤ X / (2 * (l : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        linarith
      exact_mod_cast this
    have hcard : Ts.card = tMax + 1 - tMin := by rw [Nat.card_Icc]
    rw [hcard, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    have hdiff : (7 * X / 4 - (e : ℝ)) / (l : ℝ) - (5 * X / 4 - (e : ℝ)) / (l : ℝ) =
        X / (2 * (l : ℝ)) := by field_simp [hl_rpos.ne']; ring
    have hX4 : X / (4 * (l : ℝ)) ≤ X / (2 * (l : ℝ)) - 1 := by
      have h1 : 1 ≤ X / (4 * (l : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have h2 : X / (2 * (l : ℝ)) = 2 * (X / (4 * (l : ℝ))) := by field_simp [hl_rpos.ne']; ring
      linarith
    linarith
  have hex_shift : ∀ t ∈ Ts, ∃ S : Finset (Fin D.r),
      let j := e + t * l - ∑ i ∈ S, (D.xDeg i - 1)
      j ∈ Finset.Icc (Nat.ceil X) (Nat.floor (2 * X)) ∧
      c * X ≤ ((D.stage 0).betti j : ℝ) := by
    intro t ht
    have ht_ge : (5 * X / 4 - (e : ℝ)) / (l : ℝ) ≤ (t : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (Finset.mem_Icc.mp ht).1)
    have ht_le : (t : ℝ) ≤ (7 * X / 4 - (e : ℝ)) / (l : ℝ) :=
      le_trans (by exact_mod_cast (Finset.mem_Icc.mp ht).2)
        (Nat.floor_le (div_nonneg (by linarith) hl_rpos.le))
    have hdeg_ge : 5 * X / 4 ≤ ((e + t * l : ℕ) : ℝ) := by
      have := (div_le_iff₀ hl_rpos).mp ht_ge
      push_cast; linarith
    have hdeg_le : ((e + t * l : ℕ) : ℝ) ≤ 7 * X / 4 := by
      have := (le_div_iff₀ hl_rpos).mp ht_le
      push_cast; linarith
    have hsum_betti := betti_iterated_quotient D D.r le_rfl (e + t * l) (Nat.le_add_right e (t * l))
    have hfin_ge := hbetti_final t
    have hcomb : t + 1 ≤ ∑ S : Finset (Fin D.r),
        (D.stage 0).betti (e + t * l - ∑ i ∈ S, (D.xDeg i - 1)) := le_trans hfin_ge hsum_betti
    have hpig : ∃ S : Finset (Fin D.r),
        ((t + 1 : ℝ) / (p2 : ℝ)) ≤ ((D.stage 0).betti (e + t * l - ∑ i ∈ S, (D.xDeg i - 1)) : ℝ) := by
      by_contra hno
      push Not at hno
      have hlt : (∑ S : Finset (Fin D.r),
          ((D.stage 0).betti (e + t * l - ∑ i ∈ S, (D.xDeg i - 1)) : ℝ)) <
          ∑ _S : Finset (Fin D.r), ((t + 1 : ℝ) / (p2 : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun S _ => hno S)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul] at hlt
      have hcard_eq : ((2 ^ D.r : ℕ) : ℝ) = (p2 : ℝ) := rfl
      rw [hcard_eq] at hlt
      have hmul : (p2 : ℝ) * ((t + 1 : ℝ) / (p2 : ℝ)) = (t + 1 : ℝ) := by
        field_simp [(by exact_mod_cast hp2_pos : (0 : ℝ) < (p2 : ℝ)).ne']
      rw [hmul] at hlt
      have hcombR : (t + 1 : ℝ) ≤ ∑ S : Finset (Fin D.r),
          ((D.stage 0).betti (e + t * l - ∑ i ∈ S, (D.xDeg i - 1)) : ℝ) := by
        exact_mod_cast hcomb
      linarith
    obtain ⟨S, hS⟩ := hpig
    refine ⟨S, ?_, ?_⟩
    · set sh := ∑ i ∈ S, (D.xDeg i - 1)
      have hsh_le_e : sh ≤ e := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      have hsh_le_deg : sh ≤ e + t * l := le_trans hsh_le_e (Nat.le_add_right _ _)
      rw [Finset.mem_Icc]
      constructor
      · rw [Nat.ceil_le, Nat.cast_sub hsh_le_deg]
        have hshR : (sh : ℝ) ≤ (e : ℝ) := by exact_mod_cast hsh_le_e
        linarith
      · rw [Nat.le_floor_iff (by linarith), Nat.cast_sub hsh_le_deg]
        have hsh_nn : (0 : ℝ) ≤ (sh : ℝ) := Nat.cast_nonneg _
        linarith
    · have htl_ge : X ≤ (t : ℝ) * (l : ℝ) := by
        have := (div_le_iff₀ hl_rpos).mp ht_ge
        linarith
      have hp2R : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast hp2_pos
      have hcX_le : c * X ≤ ((t + 1 : ℝ) / (p2 : ℝ)) := by
        have hcx : c * X = X / (8 * (l : ℝ) * (p2 : ℝ)) := by dsimp [c]; ring
        rw [hcx]
        have h1 : X / (8 * (l : ℝ) * (p2 : ℝ)) ≤ (t : ℝ) / (p2 : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hp2R]
          nlinarith
        have h2 : (t : ℝ) / (p2 : ℝ) ≤ (t + 1 : ℝ) / (p2 : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hp2R.le
        linarith
      exact le_trans hcX_le hS
  choose S_of hS_mem hS_betti using hex_shift
  set goodJ : Finset ℕ := (Finset.Icc (Nat.ceil X) (Nat.floor (2 * X))).filter
    (fun j : ℕ => c * X ≤ ((D.stage 0).betti j : ℝ))
  let mapJ : ℕ → ℕ := fun t =>
    if h : t ∈ Ts then e + t * l - ∑ i ∈ S_of t h, (D.xDeg i - 1) else 0
  have hmaps : ∀ t ∈ Ts, mapJ t ∈ goodJ := by
    intro t ht
    dsimp [mapJ, goodJ]
    simp only [ht, ↓reduceDIte, Finset.mem_filter]
    exact ⟨hS_mem t ht, hS_betti t ht⟩
  have hfiber : ∀ j ∈ goodJ, (Ts.filter (fun t => mapJ t = j)).card ≤ p2 := by
    intro j _
    set fib := Ts.filter (fun t => mapJ t = j)
    let toSub : {t // t ∈ fib} → Finset (Fin D.r) :=
      fun ⟨t, ht⟩ => S_of t (Finset.mem_filter.mp ht).1
    have hinj : Function.Injective toSub := by
      rintro ⟨t1, ht1⟩ ⟨t2, ht2⟩ hEq
      have ht1T : t1 ∈ Ts := (Finset.mem_filter.mp ht1).1
      have ht2T : t2 ∈ Ts := (Finset.mem_filter.mp ht2).1
      have hj1 : e + t1 * l - ∑ i ∈ S_of t1 ht1T, (D.xDeg i - 1) = j := by
        simpa [mapJ, ht1T] using (Finset.mem_filter.mp ht1).2
      have hj2 : e + t2 * l - ∑ i ∈ S_of t2 ht2T, (D.xDeg i - 1) = j := by
        simpa [mapJ, ht2T] using (Finset.mem_filter.mp ht2).2
      have hS_eq : S_of t1 ht1T = S_of t2 ht2T := hEq
      rw [hS_eq] at hj1
      set sh := ∑ i ∈ S_of t2 ht2T, (D.xDeg i - 1)
      have hsh_le_e : sh ≤ e := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      have heq_t : t1 * l = t2 * l := by omega
      have : t1 = t2 := Nat.eq_of_mul_eq_mul_right hl_pos heq_t
      exact Subtype.ext this
    have hcard_le := Fintype.card_le_of_injective toSub hinj
    simpa [Fintype.card_coe, Fintype.card_finset, Fintype.card_fin, p2] using hcard_le
  have hcard_Ts : Ts.card ≤ goodJ.card * p2 := by
    calc Ts.card = ∑ j ∈ goodJ, (Ts.filter (fun t => mapJ t = j)).card := by
          rw [← Finset.card_eq_sum_card_fiberwise hmaps]
      _ ≤ ∑ _j ∈ goodJ, p2 := Finset.sum_le_sum hfiber
      _ = goodJ.card * p2 := by rw [Finset.sum_const, smul_eq_mul]
  have hcard_TsR : (Ts.card : ℝ) ≤ (goodJ.card : ℝ) * (p2 : ℝ) := by exact_mod_cast hcard_Ts
  have hp2R : (0 : ℝ) < (p2 : ℝ) := by exact_mod_cast hp2_pos
  have hgood_ge : X / (4 * (l : ℝ) * (p2 : ℝ)) ≤ (goodJ.card : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h2 : X / (4 * (l : ℝ)) ≤ (goodJ.card : ℝ) * (p2 : ℝ) := le_trans hTs_card hcard_TsR
    have h3 : X ≤ (goodJ.card : ℝ) * (p2 : ℝ) * (4 * (l : ℝ)) := (div_le_iff₀ (by positivity)).mp h2
    linarith
  have hc_le : c * X ≤ X / (4 * (l : ℝ) * (p2 : ℝ)) := by
    have hcx : c * X = X / (8 * (l : ℝ) * (p2 : ℝ)) := by dsimp [c]; ring
    rw [hcx]
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith)
  exact le_trans hc_le hgood_ge

/-- Proof of Section 3 multi-generator divergence for `MultiGenContradictionData`. -/
theorem section_3_multi_generator_divergence_proof {ι : Type*}
    (M : MultiGenContradictionData ι) :
    ¬ ReciprocalSumConverges M.idxData.S := by
  classical
  intro hconv
  set S := M.idxData.S
  set n := M.idxData.n
  set C := M.gromovC
  have hC_pos : 0 < C := M.hgromovC
  obtain ⟨c, hc_pos, X₀, hmany⟩ := lemma_3_1_many_betti_proof M.sullivan
  obtain ⟨Δ, _, hΔ_nn, hΔ_err, _, _, _⟩ := proposition_2_1_index_iteration_proof M.idxData
  choose R hR using M.rank_bounded_per_prime
  set epsTail : ℝ := c / (6 * ((2 * n + 1 : ℕ) : ℝ) * C)
  have hepsTail_pos : 0 < epsTail := by positivity
  obtain ⟨H, hH⟩ := exists_finset_tailRecipSum_lt S hconv hepsTail_pos
  set M_H : ℝ := ∑ i ∈ H,
    if 0 < Δ i then ((Nat.floor (6 * (n : ℝ) / Δ i) + 1 : ℕ) : ℝ) * (R i : ℝ) else 0
  set X : ℝ := max (max X₀ 1) (max (3 * (n : ℝ) + 2) (max ((C + 1) / C) ((M_H + 1) / c)))
  have hX_ge_X0 : X₀ ≤ X := le_trans (le_max_left _ _) (le_max_left _ _)
  have hX_ge_1 : 1 ≤ X := le_trans (le_max_right _ _) (le_max_left _ _)
  have hX_ge_3n : 3 * (n : ℝ) + 2 ≤ X := le_trans (le_max_left _ _) (le_max_right _ _)
  have hX_ge_C : (C + 1) / C ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hX_ge_MH : (M_H + 1) / c ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hcut_le : C * (2 * X + 1) + 1 ≤ 3 * C * X := by
    have h1 : C + 1 ≤ X * C := (div_le_iff₀ hC_pos).mp hX_ge_C
    linarith
  have hcX_gt_MH : M_H < c * X := by
    have h1 : M_H + 1 ≤ X * c := (div_le_iff₀ hc_pos).mp hX_ge_MH
    linarith
  set cut : ℝ := C * (2 * X + 1) + 1
  have hcut_nn : 0 ≤ cut := by positivity
  obtain ⟨htail_fin, htail_card⟩ := eq_2_3_tail_bound_proof S hconv H cut hcut_nn
  set tailF : Finset (ι × ℕ) := htail_fin.toFinset
  set tailDegs : Finset ℕ :=
    tailF.biUnion (fun q => Finset.Icc (M.idxData.I q.1 q.2) (M.idxData.I q.1 q.2 + 2 * n))
  have htailDegs_card : (tailDegs.card : ℝ) < (c / 2) * X := by
    have h1 : tailDegs.card ≤ (2 * n + 1) * tailF.card := by
      calc tailDegs.card
          ≤ ∑ q ∈ tailF, (Finset.Icc (M.idxData.I q.1 q.2) (M.idxData.I q.1 q.2 + 2 * n)).card :=
            Finset.card_biUnion_le
        _ = ∑ _q ∈ tailF, (2 * n + 1) := by
            refine Finset.sum_congr rfl (fun q _ => ?_)
            rw [Nat.card_Icc]; omega
        _ = tailF.card * (2 * n + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ = (2 * n + 1) * tailF.card := Nat.mul_comm _ _
    have hF_eq : tailF.card = Set.ncard (TailLabelSetUpTo S H cut) :=
      (Set.ncard_eq_toFinset_card _ htail_fin).symm
    have htail_nn : 0 ≤ tailRecipSum S H :=
      tsum_nonneg (fun i => by split_ifs <;> [exact le_rfl; exact inv_nonneg.mpr (S.pos i).le])
    have hX_pos : 0 < X := by linarith
    have h2 : (tailDegs.card : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) * (cut * tailRecipSum S H) := by
      calc (tailDegs.card : ℝ) ≤ ((2 * n + 1 : ℕ) : ℝ) * (tailF.card : ℝ) := by exact_mod_cast h1
        _ = ((2 * n + 1 : ℕ) : ℝ) * (Set.ncard (TailLabelSetUpTo S H cut) : ℝ) := by rw [hF_eq]
        _ ≤ ((2 * n + 1 : ℕ) : ℝ) * (cut * tailRecipSum S H) :=
            mul_le_mul_of_nonneg_left htail_card (Nat.cast_nonneg _)
    have h3 : ((2 * n + 1 : ℕ) : ℝ) * (cut * tailRecipSum S H) ≤
        ((2 * n + 1 : ℕ) : ℝ) * ((3 * C * X) * tailRecipSum S H) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcut_le htail_nn) (Nat.cast_nonneg _)
    have h4 : ((2 * n + 1 : ℕ) : ℝ) * ((3 * C * X) * tailRecipSum S H) <
        ((2 * n + 1 : ℕ) : ℝ) * ((3 * C * X) * epsTail) := by
      have hpos : 0 < ((2 * n + 1 : ℕ) : ℝ) * (3 * C * X) := by positivity
      have := mul_lt_mul_of_pos_left hH hpos
      linarith
    have h5 : ((2 * n + 1 : ℕ) : ℝ) * ((3 * C * X) * epsTail) = (c / 2) * X := by
      dsimp [epsTail]
      have h2n1 : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [h2n1, hC_pos.ne']
      ring
    linarith
  set bigDegs : Finset ℕ := (Finset.Icc (Nat.ceil X) (Nat.floor (2 * X))).filter
    (fun j : ℕ => c * X ≤ ((M.sullivan.stage 0).betti j : ℝ))
  have hbig_ge : c * X ≤ (bigDegs.card : ℝ) := hmany X hX_ge_X0
  have hex_j : ∃ j ∈ bigDegs, j ∉ tailDegs := by
    by_contra hsub
    push Not at hsub
    have hle : bigDegs.card ≤ tailDegs.card := Finset.card_le_card (fun j hj => hsub j hj)
    have hleR : (bigDegs.card : ℝ) ≤ (tailDegs.card : ℝ) := by exact_mod_cast hle
    have hX_pos : 0 < X := by linarith
    linarith
  obtain ⟨j, hj_big, hj_not_tail⟩ := hex_j
  have hj_Icc : j ∈ Finset.Icc (Nat.ceil X) (Nat.floor (2 * X)) := (Finset.mem_filter.mp hj_big).1
  have hj_betti : c * X ≤ ((M.sullivan.stage 0).betti j : ℝ) := (Finset.mem_filter.mp hj_big).2
  have hj_ge_X : X ≤ (j : ℝ) := le_trans (Nat.le_ceil X) (by exact_mod_cast (Finset.mem_Icc.mp hj_Icc).1)
  have hj_le_2X : (j : ℝ) ≤ 2 * X :=
    le_trans (by exact_mod_cast (Finset.mem_Icc.mp hj_Icc).2) (Nat.floor_le (by linarith))
  have hj_gt_n : n < j := by
    have : (n : ℝ) < (j : ℝ) := by linarith
    exact_mod_cast this
  have hcross := M.betti_le_crossing_ranks hconv X hX_ge_1 j hj_gt_n hj_le_2X
  have honlyH : ∀ q : ι × ℕ,
      1 ≤ q.2 → (q.2 : ℝ) * S.ℓ q.1 ≤ cut → M.idxData.I q.1 q.2 ≤ j → j ≤ M.idxData.I q.1 q.2 + 2 * n →
      q.1 ∈ H := by
    intro ⟨i, m⟩ hm1 hlen hI1 hI2
    by_contra hiH
    apply hj_not_tail
    rw [Finset.mem_biUnion]
    refine ⟨(i, m), htail_fin.mem_toFinset.mpr ⟨hiH, hm1, hlen⟩, Finset.mem_Icc.mpr ⟨hI1, hI2⟩⟩
  set supp : Finset (ι × ℕ) :=
    H.biUnion (fun i =>
      ((Finset.Icc (1 : ℕ) (Nat.floor (cut / S.ℓ i))).filter
        (fun (m : ℕ) => M.idxData.I i m ≤ j ∧ j ≤ M.idxData.I i m + 2 * n)).map
        ⟨fun (m : ℕ) => (i, m), fun _ _ h => (Prod.mk.inj h).2⟩)
  have htsum_eq :
      (∑' q : ι × ℕ,
        if 1 ≤ q.2 ∧ (q.2 : ℝ) * S.ℓ q.1 ≤ cut ∧ M.idxData.I q.1 q.2 ≤ j ∧ j ≤ M.idxData.I q.1 q.2 + 2 * n
        then (M.localRank q.1 q.2 : ℝ) else 0) =
      ∑ q ∈ supp,
        if 1 ≤ q.2 ∧ (q.2 : ℝ) * S.ℓ q.1 ≤ cut ∧ M.idxData.I q.1 q.2 ≤ j ∧ j ≤ M.idxData.I q.1 q.2 + 2 * n
        then (M.localRank q.1 q.2 : ℝ) else 0 := by
    refine tsum_eq_sum ?_
    intro ⟨i, m⟩ hq
    split_ifs with hc
    · exfalso
      apply hq
      have hiH := honlyH (i, m) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
      have hmle : m ≤ Nat.floor (cut / S.ℓ i) := by
        rw [Nat.le_floor_iff (div_nonneg hcut_nn (S.pos i).le)]
        exact (le_div_iff₀ (S.pos i)).mpr hc.2.1
      rw [Finset.mem_biUnion]
      refine ⟨i, hiH, ?_⟩
      rw [Finset.mem_map]
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc.1, hmle⟩, hc.2.2.1, hc.2.2.2⟩, rfl⟩
    · rfl
  have hbiU_le : ∀ (s : Finset ι) (f : ι → Finset (ι × ℕ)) (g : ι × ℕ → ℝ),
      (∀ q, 0 ≤ g q) → ∑ q ∈ s.biUnion f, g q ≤ ∑ i ∈ s, ∑ q ∈ f i, g q := by
    intro s f g hg
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hi]
      have hunion_le : ∑ q ∈ f i ∪ s.biUnion f, g q ≤ (∑ q ∈ f i, g q) + ∑ q ∈ s.biUnion f, g q := by
        have := Finset.sum_union_inter (s₁ := f i) (s₂ := s.biUnion f) (f := g)
        have hinter : 0 ≤ ∑ q ∈ f i ∩ s.biUnion f, g q := Finset.sum_nonneg (fun q _ => hg q)
        linarith
      linarith
  have hsum_le_MH :
      (∑ q ∈ supp,
        if 1 ≤ q.2 ∧ (q.2 : ℝ) * S.ℓ q.1 ≤ cut ∧ M.idxData.I q.1 q.2 ≤ j ∧ j ≤ M.idxData.I q.1 q.2 + 2 * n
        then (M.localRank q.1 q.2 : ℝ) else 0) ≤ M_H := by
    calc _ ≤ ∑ i ∈ H, ∑ q ∈ ((Finset.Icc (1 : ℕ) (Nat.floor (cut / S.ℓ i))).filter
              (fun (m : ℕ) => M.idxData.I i m ≤ j ∧ j ≤ M.idxData.I i m + 2 * n)).map
              ⟨fun (m : ℕ) => (i, m), fun _ _ h => (Prod.mk.inj h).2⟩,
              (if 1 ≤ q.2 ∧ (q.2 : ℝ) * S.ℓ q.1 ≤ cut ∧ M.idxData.I q.1 q.2 ≤ j ∧ j ≤ M.idxData.I q.1 q.2 + 2 * n
               then (M.localRank q.1 q.2 : ℝ) else 0) :=
          hbiU_le H _ _ (fun q => by split_ifs <;> positivity)
      _ ≤ M_H := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          rw [Finset.sum_map]
          set Ms : Finset ℕ := (Finset.Icc (1 : ℕ) (Nat.floor (cut / S.ℓ i))).filter
            (fun (m : ℕ) => M.idxData.I i m ≤ j ∧ j ≤ M.idxData.I i m + 2 * n)
          by_cases hΔpos : 0 < Δ i
          · simp only [hΔpos, ↓reduceIte]
            have hMs_card : Ms.card ≤ Nat.floor (6 * (n : ℝ) / Δ i) + 1 := by
              by_cases hne : Ms.Nonempty
              · set m0 : ℕ := Ms.min' hne
                have hm0_mem := Finset.min'_mem Ms hne
                have hm0_1 : 1 ≤ m0 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm0_mem).1).1
                have hm0_I := (Finset.mem_filter.mp hm0_mem).2
                have hm0_err := abs_le.mp (hΔ_err i m0 hm0_1)
                have hMs_sub : Ms ⊆ Finset.Icc m0 (m0 + Nat.floor (6 * (n : ℝ) / Δ i)) := by
                  intro m hm
                  rw [Finset.mem_Icc]
                  refine ⟨Finset.min'_le Ms m hm, ?_⟩
                  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
                  have hmI := (Finset.mem_filter.mp hm).2
                  have hm_err := abs_le.mp (hΔ_err i m hm1)
                  have hge : m0 ≤ m := Finset.min'_le Ms m hm
                  have hdiff : ((m - m0 : ℕ) : ℝ) * Δ i ≤ 6 * (n : ℝ) := by
                    rw [Nat.cast_sub hge]
                    have hI1 : (M.idxData.I i m : ℝ) ≤ (j : ℝ) := by exact_mod_cast hmI.1
                    have hI2 : (j : ℝ) ≤ (M.idxData.I i m0 : ℝ) + 2 * (n : ℝ) := by exact_mod_cast hm0_I.2
                    linarith
                  have hsub_le : m - m0 ≤ Nat.floor (6 * (n : ℝ) / Δ i) := by
                    rw [Nat.le_floor_iff (div_nonneg (by positivity) hΔpos.le)]
                    exact (le_div_iff₀ hΔpos).mpr hdiff
                  omega
                calc Ms.card ≤ (Finset.Icc m0 (m0 + Nat.floor (6 * (n : ℝ) / Δ i))).card :=
                      Finset.card_le_card hMs_sub
                  _ = Nat.floor (6 * (n : ℝ) / Δ i) + 1 := by rw [Nat.card_Icc]; omega
              · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
                exact Nat.zero_le _
            calc ∑ m ∈ Ms, (if 1 ≤ m ∧ (m : ℝ) * S.ℓ i ≤ cut ∧ M.idxData.I i m ≤ j ∧ j ≤ M.idxData.I i m + 2 * n
                    then (M.localRank i m : ℝ) else 0)
                ≤ ∑ _m ∈ Ms, (R i : ℝ) := by
                  refine Finset.sum_le_sum (fun m hm => ?_)
                  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
                  split_ifs
                  · exact_mod_cast hR i m hm1
                  · exact Nat.cast_nonneg _
              _ = (Ms.card : ℝ) * (R i : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ((Nat.floor (6 * (n : ℝ) / Δ i) + 1 : ℕ) : ℝ) * (R i : ℝ) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hMs_card) (Nat.cast_nonneg _)
          · simp only [hΔpos, ↓reduceIte]
            have hΔ0 : Δ i = 0 := le_antisymm (not_lt.mp hΔpos) (hΔ_nn i)
            have hMs_emp : Ms = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro m hm
              have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
              have hmI := (Finset.mem_filter.mp hm).2
              have herr := (abs_le.mp (hΔ_err i m hm1)).2
              rw [hΔ0, mul_zero, sub_zero] at herr
              have hj_le : (j : ℝ) ≤ (M.idxData.I i m : ℝ) + 2 * (n : ℝ) := by exact_mod_cast hmI.2
              linarith
            rw [hMs_emp, Finset.sum_empty]
  linarith

end GeodesicReciprocal
