-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Cuts.Augment

/-!
A cocycle dual to the exterior generator `v` of the homology algebra of the based loops. In the
lowest positive degree every class is primitive; so the cap product with the cocycle takes `v y^r`
to `y^r`. This is used for the first inequality of (4.2).
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace RecipLen.Cuts

variable {k : Type} [Field k] {G : Type} [TopologicalSpace G]

theorem simplex_nonempty (m : ℕ) : Nonempty (TopSimplex m) := ⟨Convexity.StdSimplex.single 0⟩

theorem vanishingOn_empty {X : Type} [TopologicalSpace X] (m : ℕ) (c : Cochain k X m) :
    c ∈ vanishingOn k (∅ : Set X) m := fun _ hσ ↦ by
  obtain ⟨t⟩ := simplex_nonempty m
  exact (hσ t).elim

/-- A cocycle which vanishes on all cycles is a coboundary. -/
theorem exists_coboundary {X : Type} [TopologicalSpace X] {m : ℕ} (c : Cochain k X (m + 1))
    (h : ∀ z : Chain k X (m + 1), bdry k X m z = 0 → evalCochain c z = 0) :
    ∃ b : Cochain k X m, coboundary b = c := by
  have h1 : evalCochain c ∈ LinearMap.range (bdry k X m).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun z hz ↦ h z hz
  obtain ⟨g, hg⟩ := h1
  let b : Cochain k X m := fun σ ↦ g (Finsupp.single σ 1)
  have hev : ∀ z, evalCochain b z = g z := fun z ↦ by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | single σ a =>
      rw [evalCochain_single]
      change g (Finsupp.single σ 1) * a = _
      rw [mul_comm, ← smul_eq_mul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  refine ⟨b, funext fun σ ↦ ?_⟩
  have h2 := evalCochain_coboundary b (Finsupp.single σ (1 : k))
  have h3 : evalCochain c (Finsupp.single σ (1 : k)) = g (bdry k X m (Finsupp.single σ 1)) :=
    (LinearMap.congr_fun hg _).symm
  rw [evalCochain_single, mul_one] at h2 h3
  rw [h2, hev, ← h3]

/-- The cap product of a cycle with a cocycle which vanishes on all cycles is a boundary. -/
theorem cap_of_eval_zero {X : Type} [TopologicalSpace X] {m q n : ℕ} (hm : 0 < m) (h : m + q = n)
    (c : Cochain k X m)
    (hc : ∀ z : Chain k X m, bdryFrom k X m z = 0 → evalCochain c z = 0)
    {z : Chain k X n} (hz : bdryFrom k X n z = 0) : cap h c z ∈ bds k Set.univ q := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨b, rfl⟩ := exists_coboundary c hc
  have h1 : coboundary b ∈ relCoboundaries k (∅ : Set X) (m + 1) :=
    ⟨b, vanishingOn_empty m b, rfl⟩
  have h2 : z ∈ cyclesMod (fun q ↦ chainsIn k (∅ : Set X) q ⊔ chainsIn k (∅ : Set X) q)
      (chainsIn k Set.univ) n := by
    refine ⟨by simp, ?_⟩
    rw [Submodule.comap_coe, Set.mem_preimage, hz]
    exact zero_mem _
  exact boundariesMod_empty rfl (cap_coboundary_mem h h1 h2)

variable {ℓ : G → ℝ} (hℓ : Continuous ℓ) (cp : CrossProduct k) (μ : C(G × G, G)) (one : G) {n : ℕ}

include hℓ in
/-- The case `dv = 0`: the class `v` is a multiple of the unit. -/
theorem alpha_zero (m : LoopMul k ℓ one) (hzero : ∀ u : Chain k G 0,
    u - aug k G u • pt k one ∈ bds k Set.univ 0) {e : ℕ} (he : e = 0) {v : Chain k G e}
    (hv : v ∉ bds k Set.univ e) : ∃ α : Cochain k G e, coboundary α = 0 ∧
      ∀ {N N' : ℕ} (h : e + N = N') (y : Chain k G N) (w : Chain k G N'), y ∈ cyc k Set.univ N →
        m.mul h v y - w ∈ bds k Set.univ N' → cap h α w - y ∈ bds k Set.univ N := by
  subst he
  set c := aug k G v with hc
  have hc0 : c ≠ 0 := fun h ↦ hv (by have := hzero v; rwa [← hc, h, zero_smul, sub_zero] at this)
  refine ⟨fun _ ↦ c⁻¹, funext fun σ ↦ by simp [coboundary, Fin.sum_univ_two], ?_⟩
  intro N N' h y w hy hw
  obtain rfl : N' = N := by omega
  have e1 : ∀ w : Chain k G N', cap h (fun _ ↦ c⁻¹ : Cochain k G 0) w = c⁻¹ • w := by
    intro w
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add z w hz hw => rw [map_add, hz, hw, smul_add]
    | single σ a =>
      rw [cap_single, comp_simplexMap_id σ (backMap h) fun i ↦ Fin.ext (Nat.zero_add _)]
  rw [e1]
  have a1 := mul_bds_left_univ hℓ m h (hzero v) hy
  obtain ⟨a, ha⟩ := exists_lev hℓ y
  have a2 := bds_mono (Set.subset_univ _) _ (m.one_mul (⟨ha, hy.2⟩ : y ∈ cyc k (lev ℓ a) N'))
  have := Submodule.smul_mem _ c⁻¹ (add_mem (sub_mem a1 hw) (Submodule.smul_mem _ c a2))
  convert this using 1
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, ← hc]
  rw [show c⁻¹ • w - y = c⁻¹ • w - (c⁻¹ * c) • y by rw [inv_mul_cancel₀ hc0, one_smul]]
  module

include hℓ in
/-- **The dual cocycle**: the ring structure and the Künneth theorem give the cocycle `α`. -/
theorem LoopRing.exists_algebra (hK : Kunneth k cp) {m : LoopMul k ℓ one}
    (hmul : ∀ {p q N : ℕ} (h : p + q = N) (x : Chain k G p) (y : Chain k G q),
      m.mul h x y = push k μ N (cp.cross h x y)) (R : LoopRing m n) :
    ∃ L : LoopAlgebra m n, L.toLoopRing = R := by
  have hzero : ∀ u : Chain k G 0, u - aug k G u • pt k one ∈ bds k Set.univ 0 := by
    intro u
    obtain ⟨c, hc⟩ := R.y_span 0 u ⟨by simp, rfl⟩
    have hc' : u - c • pt k one ∈ bds k (Set.univ : Set G) 0 := by rw [← R.y_zero]; exact hc
    obtain ⟨w, -, hw⟩ := hc'
    have h1 := aug_bdry w
    rw [hw, map_sub, map_smul, pt, aug_single, smul_eq_mul, mul_one, sub_eq_zero] at h1
    rw [h1]
    exact ⟨w, by simp, hw⟩
  suffices h : ∃ α : Cochain k G R.dv, coboundary α = 0 ∧ ∀ r,
      cap (m := R.dv) (q := R.lam * r) (n := R.dv + R.lam * r) rfl α (R.w r) - R.y r ∈
        bds k Set.univ _ by
    obtain ⟨α, h1, h2⟩ := h
    exact ⟨{ R with α := α, α_cocycle := h1, α_cap := h2 }, rfl⟩
  set v : Chain k G R.dv := R.w 0 with hv
  have hvc : v ∈ cyc k Set.univ R.dv := R.w_cyc 0
  have hvn : v ∉ bds k Set.univ R.dv := R.w_ne 0
  rcases R.two_dv with hdv | hdv
  · obtain ⟨α, h1, h2⟩ := alpha_zero hℓ one m hzero hdv hvn
    exact ⟨α, h1, fun r ↦ h2 rfl (R.y r) (R.w r) (R.y_cyc r) (R.w_mul r)⟩
  rcases Nat.eq_zero_or_pos R.dv with hdv0 | hpos
  · obtain ⟨α, h1, h2⟩ := alpha_zero hℓ one m hzero hdv0 hvn
    exact ⟨α, h1, fun r ↦ h2 rfl (R.y r) (R.w r) (R.y_cyc r) (R.w_mul r)⟩
  -- a cocycle with value one on `v`
  obtain ⟨Θ, hΘ, hΘv⟩ := exists_theta (A := ∅) hvc hvn (fun z hz ↦ by
    have : z = 0 := by have h := hz.1; rw [chainsIn_empty] at h; exact h
    rw [this]; exact zero_mem _)
  set α : Cochain k G R.dv := (evalCochain Θ v)⁻¹ • Θ with hα
  have hαc : coboundary α = 0 := by
    have h : coboundaryHom (k := k) (X := G) R.dv α = 0 := by
      rw [hα, map_smul]
      have h' : coboundaryHom (k := k) (X := G) R.dv Θ = 0 := hΘ.2
      rw [h', smul_zero]
    exact h
  have hαv : evalCochain α v = 1 := by
    rw [hα, map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hΘv]
  clear_value α
  -- constant maps kill `v`
  have hconst : evalCochain α (push k (ContinuousMap.const G one) R.dv v) = 0 := by
    have h : ∀ {e : ℕ} (_ : 0 < e) {x : Chain k G e} (_ : bdryFrom k G e x = 0),
        push k (ContinuousMap.const G one) e x ∈ bds k (Set.univ : Set G) e := by
      intro e he x hx
      obtain ⟨p, rfl⟩ : ∃ p, e = p + 1 := ⟨e - 1, by omega⟩
      exact push_const_bds one hx
    exact eval_bds hαc (h hpos hvc.2)
  -- the defect of primitivity
  set F₁ : C(G × G, G) := ContinuousMap.fst
  set F₂ : C(G × G, G) := ContinuousMap.snd
  set c : Cochain k (G × G) R.dv := pullCochain k μ R.dv α - pullCochain k F₁ R.dv α -
    pullCochain k F₂ R.dv α with hcdef
  have hcc : coboundary c = 0 := by
    have h : ∀ f : C(G × G, G), coboundaryHom (k := k) R.dv (pullCochain k f R.dv α) = 0 := by
      intro f
      change coboundary (pullCochain k f R.dv α) = 0
      rw [← pullCochain_coboundary, hαc, map_zero]
    change coboundaryHom (k := k) R.dv c = 0
    rw [hcdef, map_sub, map_sub, h, h, h, sub_zero, sub_zero]
  have hev : ∀ z, evalCochain c z = evalCochain α (push k μ _ z) - evalCochain α (push k F₁ _ z) -
      evalCochain α (push k F₂ _ z) := fun z ↦ by
    rw [hcdef, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, eval_pull, eval_pull,
      eval_pull]
  clear_value c
  have hvlev : ∃ a, v ∈ cyc k (lev ℓ a) R.dv := by
    obtain ⟨a, ha⟩ := exists_lev hℓ v
    exact ⟨a, ha, hvc.2⟩
  have P1 : evalCochain c (cp.cross (Nat.zero_add R.dv) (pt k one) v) = 0 := by
    obtain ⟨a, ha⟩ := hvlev
    have e1 := eval_bds hαc (m.one_mul ha)
    rw [map_sub, hmul, sub_eq_zero] at e1
    rw [hev, e1, cp.pt_left, push_push, push_push]
    have e2 : F₁.comp ((ContinuousMap.const G one).prodMk (ContinuousMap.id G)) =
      ContinuousMap.const G one := rfl
    have e3 : F₂.comp ((ContinuousMap.const G one).prodMk (ContinuousMap.id G)) =
      ContinuousMap.id G := rfl
    rw [e2, e3, hconst, push_id]; ring
  have P2 : evalCochain c (cp.cross (Nat.add_zero R.dv) v (pt k one)) = 0 := by
    have e1 : evalCochain α (push k μ R.dv (cp.cross (Nat.add_zero R.dv) v (pt k one))) =
        evalCochain α v := by
      have h := eval_bds hαc (R.w_mul 0)
      rw [map_sub, sub_eq_zero] at h
      rw [← R.y_zero]
      exact (congrArg (evalCochain α) (hmul (p := R.dv) (q := R.lam * 0) (N := R.dv)
        (Nat.add_zero R.dv) v (R.y 0))).symm.trans h
    rw [hev, e1, cp.pt_right, push_push, push_push]
    have e2 : F₁.comp ((ContinuousMap.id G).prodMk (ContinuousMap.const G one)) =
      ContinuousMap.id G := rfl
    have e3 : F₂.comp ((ContinuousMap.id G).prodMk (ContinuousMap.const G one)) =
      ContinuousMap.const G one := rfl
    rw [e2, e3, hconst, push_id]; ring
  -- it vanishes on all cycles, by the Künneth theorem
  have hlow : ∀ i, 0 < i → i < R.dv → cyc k (Set.univ : Set G) i ≤ bds k Set.univ i := by
    intro i hi hi'
    refine R.other i (fun r hr ↦ ?_) (fun r hr ↦ by omega)
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · omega
    · have := Nat.le_mul_of_pos_right R.lam hr0
      omega
  have hcz : ∀ z : Chain k (G × G) R.dv, bdryFrom k _ R.dv z = 0 → evalCochain c z = 0 := by
    intro z hz
    have hleft : ∀ {p q : ℕ} (h : p + q = R.dv) {x : Chain k G p} {y : Chain k G q},
        x ∈ bds k (Set.univ : Set G) p → bdryFrom k G q y = 0 →
          evalCochain c (cp.cross h x y) = 0 := by
      intro p q h x y hx hy
      exact eval_bds hcc (boundariesMod_empty (by simp) (cross_nul_left cp h (W := ∅)
        (bds_le_nul _ _ _ hx) hy))
    have hright : ∀ {p q : ℕ} (h : p + q = R.dv) {x : Chain k G p} {y : Chain k G q},
        bdryFrom k G p x = 0 → y ∈ bds k (Set.univ : Set G) q →
          evalCochain c (cp.cross h x y) = 0 := by
      intro p q h x y hx hy
      exact eval_bds hcc (boundariesMod_empty (by simp) (cross_nul_right cp h (W := ∅) hx
        (bds_le_nul _ _ _ hy)))
    have hk := hK G G ∅ R.dv z (by rw [hz]; exact zero_mem _)
    have hle : nul k ((∅ : Set G) ×ˢ (Set.univ : Set G)) R.dv ⊔ Submodule.span k
        {v | ∃ (p q : ℕ) (h : p + q = R.dv) (x : Chain k G p) (y : Chain k G q),
          bdryFrom k G p x ∈ chainsIn k (∅ : Set G) (p - 1) ∧ bdryFrom k G q y = 0 ∧
            v = cp.cross h x y} ≤ LinearMap.ker (evalCochain c) := by
      refine sup_le (fun u hu ↦ eval_bds hcc (boundariesMod_empty (by simp) hu))
        (Submodule.span_le.2 ?_)
      rintro _ ⟨p, q, h, x, y, hx, hy, rfl⟩
      rw [chainsIn_empty] at hx
      have hx0 : bdryFrom k G p x = 0 := hx
      change evalCochain c (cp.cross h x y) = 0
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · obtain rfl : q = R.dv := by omega
        obtain ⟨b, hb⟩ := R.w_span 0 y ⟨by simp, hy⟩
        have a1 := hleft h (hzero x) hy
        have a2 := hright h (x := pt k one) rfl hb
        rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul,
          sub_eq_zero] at a1
        rw [map_sub, map_smul, map_sub, map_smul, sub_eq_zero] at a2
        rw [a1, a2]
        change _ • _ • evalCochain c (cp.cross h (pt k one) v) = 0
        rw [P1, smul_zero, smul_zero]
      rcases Nat.eq_zero_or_pos q with rfl | hq
      · obtain rfl : p = R.dv := by omega
        obtain ⟨b, hb⟩ := R.w_span 0 x ⟨by simp, hx0⟩
        have a1 := hright h hx0 (hzero y)
        have a2 := hleft h hb (y := pt k one) rfl
        rw [map_sub, map_smul, map_sub, map_smul, sub_eq_zero] at a1
        rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul,
          sub_eq_zero] at a2
        rw [a1, a2]
        change _ • _ • evalCochain c (cp.cross h v (pt k one)) = 0
        rw [P2, smul_zero, smul_zero]
      · exact hleft h (hlow p hp (by omega) ⟨by simp, hx0⟩) hy
    exact hle hk
  -- the cap product with `v y^r`
  have hαrel : α ∈ relCocycles k (∅ : Set G) R.dv := ⟨vanishingOn_empty _ α, hαc⟩
  have key : ∀ r, cap (m := R.dv) (q := R.lam * r) (n := R.dv + R.lam * r) rfl α
      (m.mul (p := R.dv) (q := R.lam * r) (n := R.dv + R.lam * r) rfl v (R.y r)) - R.y r ∈
        bds k Set.univ _ := by
    intro r
    have hyc := R.y_cyc r
    set z := cp.cross (p := R.dv) (q := R.lam * r) (n := R.dv + R.lam * r) rfl v (R.y r) with hz
    have hzc : bdryFrom k _ _ z = 0 := cross_cyc cp rfl hvc.2 hyc.2
    rw [hmul, ← push_cap]
    have e : pullCochain k μ R.dv α = c + pullCochain k F₁ R.dv α + pullCochain k F₂ R.dv α := by
      rw [hcdef]; abel
    rw [e, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, map_add]
    have t0 := push_mem_bds (f := μ) (A' := Set.univ) (fun _ _ ↦ trivial)
      (cap_of_eval_zero hpos (q := R.lam * r) rfl c hcz hzc)
    -- the first projection
    have t1 : push k μ _ (cap (q := R.lam * r) rfl (pullCochain k F₁ R.dv α) z) - R.y r ∈
        bds k (Set.univ : Set G) _ := by
      have b1 := boundariesMod_empty (by simp) (cp.cap_left (T := ∅) (Nat.add_zero R.dv) rfl
        (Nat.zero_add (R.lam * r)) rfl α hαrel v (by
          have : bdryFrom k G R.dv v = 0 := hvc.2
          rw [this]; exact zero_mem _) (R.y r) hyc.2)
      have b2 := push_mem_bds (f := μ) (A' := Set.univ) (fun _ _ ↦ trivial) b1
      rw [map_sub] at b2
      have b3 := mul_bds_left_univ hℓ m (Nat.zero_add (R.lam * r))
        (hzero (cap (Nat.add_zero R.dv) α v)) hyc
      rw [aug_cap, hαv, one_smul, map_sub, LinearMap.sub_apply] at b3
      obtain ⟨a, ha⟩ := exists_lev hℓ (R.y r)
      have b4 := bds_mono (Set.subset_univ _) _
        (m.one_mul (⟨ha, hyc.2⟩ : R.y r ∈ cyc k (lev ℓ a) _))
      have := add_mem (add_mem b2 b3) b4
      convert this using 1
      rw [hmul (Nat.zero_add (R.lam * r)) (cap (Nat.add_zero R.dv) α v)]
      abel
    -- the second projection
    have t2 : push k μ _ (cap (q := R.lam * r) rfl (pullCochain k F₂ R.dv α) z) ∈
        bds k (Set.univ : Set G) _ := by
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · -- `y^0` is the unit, and `α` vanishes on a point in positive degree
        have hzp : z = push k ((ContinuousMap.id G).prodMk (ContinuousMap.const G one)) R.dv v := by
          rw [← cp.pt_right, hz, R.y_zero]
        have b1 : cap (q := R.lam * 0) (n := R.dv + R.lam * 0) rfl (pullCochain k F₂ R.dv α) z =
            push k ((ContinuousMap.id G).prodMk (ContinuousMap.const G one)) 0
              (cap (Nat.add_zero R.dv) (pullCochain k (ContinuousMap.const G one) R.dv α) v) := by
          rw [hzp]
          exact (push_cap ((ContinuousMap.id G).prodMk (ContinuousMap.const G one))
            (Nat.add_zero R.dv) (pullCochain k F₂ R.dv α) v).symm
        have b2 : aug k G (cap (Nat.add_zero R.dv)
            (pullCochain k (ContinuousMap.const G one) R.dv α) v) = 0 := by
          rw [aug_cap, eval_pull, hconst]
        have b3 := hzero (cap (Nat.add_zero R.dv)
          (pullCochain k (ContinuousMap.const G one) R.dv α) v)
        rw [b2, zero_smul, sub_zero] at b3
        rw [b1]
        exact push_mem_bds (f := μ) (A := Set.univ) (A' := Set.univ) (fun _ _ ↦ trivial)
          (push_mem_bds (f := (ContinuousMap.id G).prodMk (ContinuousMap.const G one))
            (A' := Set.univ) (fun _ _ ↦ trivial) b3)
      · have hlr := Nat.le_mul_of_pos_right R.lam hr
        have hq : R.dv + (R.lam * r - R.dv) = R.lam * r := by omega
        have b1 := boundariesMod_empty (by simp) (cp.cap_right (T := ∅) hq rfl hq rfl α hαrel
          (R.y r) (by
            have : bdryFrom k G _ (R.y r) = 0 := hyc.2
            rw [this]; exact zero_mem _) v hvc.2)
        have b2 := push_mem_bds (f := μ) (A' := Set.univ) (fun _ _ ↦ trivial) b1
        have b3 : cap hq α (R.y r) ∈ bds k (Set.univ : Set G) _ := by
          refine R.other _ (fun s hs ↦ ?_) (fun s hs ↦ ?_) (cap_cyc hq α hαc hyc)
          · rcases Nat.lt_or_ge s r with h | h
            · have := Nat.mul_le_mul_left R.lam (show s + 1 ≤ r from h)
              rw [Nat.mul_succ] at this
              have h2 := R.dv_lt
              rcases Nat.lt_or_ge (s + 1) r with h' | h'
              · have := Nat.mul_le_mul_left R.lam (show s + 1 + 1 ≤ r from h')
                rw [Nat.mul_succ, Nat.mul_succ] at this
                omega
              · obtain rfl : r = s + 1 := by omega
                rw [Nat.mul_succ] at hs
                omega
            · have := Nat.mul_le_mul_left R.lam h
              omega
          · rcases Nat.lt_or_ge s r with h | h
            · have := Nat.mul_le_mul_left R.lam (show s + 1 ≤ r from h)
              rw [Nat.mul_succ] at this
              omega
            · have := Nat.mul_le_mul_left R.lam h
              omega
        have b4 := Submodule.smul_mem _ ((-1 : k) ^ (R.dv * R.dv))
          (mul_bds_right_univ hℓ m hq hvc b3)
        have := add_mem b2 b4
        rw [map_sub, map_smul, hmul, sub_add_cancel] at this
        exact this
    have := add_mem (add_mem t0 t1) t2
    convert this using 1
    abel
  refine ⟨α, hαc, fun r ↦ ?_⟩
  have h2 := cap_bds (q := R.lam * r) rfl α hαc (R.w_mul r)
  rw [map_sub] at h2
  have := sub_mem (key r) h2
  convert this using 1
  abel

end RecipLen.Cuts
