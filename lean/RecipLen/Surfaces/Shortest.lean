-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Surfaces.LoopClass
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Tactic

/-!
Shortest loops of a given class in a compact length space are locally isometric to the line.
-/

@[expose] public section

open scoped unitInterval NNReal Topology

noncomputable section

namespace RecipLen

namespace LoopClass

variable {X : Type} [MetricSpace X] [PathConnectedSpace X] {x₀ : X} {A : Type}
  [CommGroup A] (φ : FundamentalGroup X x₀ →* A)

/-- Uniformly close loops are freely homotopic. -/
def CloseHomotopic (X : Type) [MetricSpace X] (ε : ℝ) : Prop :=
  ∀ γ₀ γ₁ : C(AddCircle (1 : ℝ), X), (∀ t, dist (γ₀ t) (γ₁ t) < ε) → γ₀.Homotopic γ₁

/-- Points at distance less than `r` are joined by a path of speed at most one in time `r`. -/
def LengthSpace (X : Type) [MetricSpace X] : Prop :=
  ∀ (x y : X) (r : ℝ), dist x y < r → ∃ c : ℝ → X, LipschitzWith 1 c ∧ c 0 = x ∧ c r = y

omit [PathConnectedSpace X] in
theorem dist_le_of_lipschitz_one {f : ℝ → X} (hf : LipschitzWith 1 f) {s t : ℝ} (h : s ≤ t) :
    dist (f s) (f t) ≤ t - s := by
  have := hf.dist_le_mul s t
  rwa [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)] at this

omit [PathConnectedSpace X] in
theorem lipschitz_of_le {L : ℝ≥0} {f : ℝ → X}
    (h : ∀ s t, s ≤ t → dist (f s) (f t) ≤ L * (t - s)) : LipschitzWith L f := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  rcases le_total s t with hst | hst
  · rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]; exact h s t hst
  · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hst), dist_comm]; exact h t s hst

section Close

variable {ε : ℝ} (hH : CloseHomotopic X ε)

include hH in
/-- Uniformly close loops have the same class. -/
theorem W_eq_of_close {f g : C(ℝ, X)} (hf : Function.Periodic f 1) (hg : Function.Periodic g 1)
    (h : ∀ t, dist (f t) (g t) < ε) : W φ f 0 1 = W φ g 0 1 := by
  let F : C(AddCircle (1 : ℝ), X) := ⟨hf.lift, continuous_coinduced_dom.2 f.continuous⟩
  let G : C(AddCircle (1 : ℝ), X) := ⟨hg.lift, continuous_coinduced_dom.2 g.continuous⟩
  have key := W_eq_of_homotopic φ (hH F G fun t ↦ by
    induction t using QuotientAddGroup.induction_on with
    | H t => exact h t)
  exact key

include hH in
/-- A loop which stays near its starting point has trivial class. -/
theorem cl_eq_one_of_small {x : X} (p : Path x x) (h : ∀ t, dist x (p t) < ε) :
    cl φ p = 1 := by
  have h01 : p.extend 0 = p.extend 1 := by simp
  let G : C(AddCircle (1 : ℝ), X) := ⟨AddCircle.liftIco 1 0 p.extend,
    AddCircle.liftIco_zero_continuous h01 p.continuous_extend.continuousOn⟩
  have hG : ∀ t : I, G (toCircle t) = p t := by
    intro t
    rcases t.2.2.eq_or_lt with h1 | h1
    · have ht : t = 1 := Subtype.ext h1
      rw [ht]
      change G (toCircle 1) = p 1
      rw [← toCircle_zero]
      change AddCircle.liftIco 1 0 p.extend ((0 : ℝ) : AddCircle (1 : ℝ)) = _
      rw [AddCircle.liftIco_coe_apply (by simp)]
      simp
    · change AddCircle.liftIco 1 0 p.extend ((t : ℝ) : AddCircle (1 : ℝ)) = _
      rw [AddCircle.liftIco_coe_apply ⟨t.2.1, by simpa using h1⟩]
      exact p.extend_apply t.2
  have key := W_eq_of_homotopic φ (hH (ContinuousMap.const _ x) G fun t ↦ h _)
  let q : Path (0 : ℝ) 1 := ⟨⟨fun t : I ↦ (t : ℝ), continuous_subtype_val⟩, rfl, rfl⟩
  rw [W_eq φ (G.comp toCircle) q] at key
  have h2 : cl φ (q.map (G.comp toCircle).continuous) = cl φ p := cl_ext φ _ _ hG
  rw [← h2, ← key]
  exact W_const φ x 0 1

/-- the straight path of times -/
def seg (a b : ℝ) : Path a b :=
  ⟨⟨fun t : I ↦ a + t * (b - a), by fun_prop⟩, by simp, by simp⟩

theorem seg_mem {a b : ℝ} (h : a ≤ b) (t : I) : seg a b t ∈ Set.Icc a b := by
  change a + t * (b - a) ∈ Set.Icc a b
  have h1 := t.2.1
  have h2 := t.2.2
  constructor <;> nlinarith

include hH in
/-- Two short paths with the same end points have the same class. -/
theorem W_eq_of_small {f g : C(ℝ, X)} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h1 : f a = g c) (h2 : f b = g d) (hf : ∀ t ∈ Set.Icc a b, dist (f a) (f t) < ε)
    (hg : ∀ t ∈ Set.Icc c d, dist (g c) (g t) < ε) : W φ f a b = W φ g c d := by
  let p := (seg a b).map f.continuous
  let q := ((seg c d).map g.continuous).cast h1 h2
  have hp : ∀ t, dist (f a) (p t) < ε := fun t ↦ hf _ (seg_mem hab t)
  have hq : ∀ t, dist (f a) (q t) < ε := fun t ↦ by
    change dist (f a) (g (seg c d t)) < ε
    rw [h1]
    exact hg _ (seg_mem hcd t)
  have h3 : cl φ (p.trans q.symm) = 1 := by
    refine cl_eq_one_of_small φ hH _ fun t ↦ ?_
    rw [Path.trans_apply]
    split_ifs
    · exact hp _
    · exact hq _
  have h4 : cl φ (q.trans q.symm) = 1 := by
    refine cl_eq_one_of_small φ hH _ fun t ↦ ?_
    rw [Path.trans_apply]
    split_ifs
    · exact hq _
    · exact hq _
  rw [cl_trans, ← h4, cl_trans] at h3
  rw [W_eq φ f (seg a b), W_eq φ g (seg c d)]
  exact (mul_right_cancel h3).trans (cl_ext φ _ _ fun _ ↦ rfl)

end Close

/-! ### Curves of speed at most one with a given class -/

/-- Some curve of speed at most one runs from `x` to `y` in time `T` and has class `v`. -/
def Reach (x y : X) (T : ℝ) (v : A) : Prop :=
  ∃ (f : ℝ → X) (hf : LipschitzWith 1 f), f 0 = x ∧ f T = y ∧ W φ ⟨f, hf.continuous⟩ 0 T = v

theorem reach_refl (x : X) : Reach φ x x 0 1 :=
  ⟨fun _ ↦ x, LipschitzWith.const' x, rfl, rfl, W_self φ _ _⟩

variable {φ}

theorem Reach.trans {x y z : X} {T T' : ℝ} {v v' : A} (hT : 0 ≤ T) (hT' : 0 ≤ T')
    (h : Reach φ x y T v) (h' : Reach φ y z T' v') : Reach φ x z (T + T') (v * v') := by
  obtain ⟨f, hf, rfl, rfl, rfl⟩ := h
  obtain ⟨g, hg, h0, rfl, rfl⟩ := h'
  let k : ℝ → X := fun t ↦ if t ≤ T then f t else g (t - T)
  have k1 : ∀ t, t ≤ T → k t = f t := fun t ht ↦ by simp [k, ht]
  have k2 : ∀ t, T ≤ t → k t = g (t - T) := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | ht
    · simp [k, h0]
    · simp [k, not_le.2 ht]
  have hk : LipschitzWith 1 k := by
    refine lipschitz_of_le fun s t hst ↦ ?_
    rw [NNReal.coe_one, one_mul]
    rcases le_total t T with ht | ht
    · rw [k1 t ht, k1 s (hst.trans ht)]; exact dist_le_of_lipschitz_one hf hst
    rcases le_total T s with hs | hs
    · rw [k2 t ht, k2 s hs]
      have := dist_le_of_lipschitz_one hg (show s - T ≤ t - T by linarith)
      linarith
    · rw [k2 t ht, k1 s hs]
      have h1 := dist_le_of_lipschitz_one hf hs
      have h2 := dist_le_of_lipschitz_one hg (show 0 ≤ t - T by linarith)
      rw [h0] at h2
      linarith [dist_triangle (f s) (f T) (g (t - T))]
  refine ⟨k, hk, k1 0 hT, ?_, ?_⟩
  · rw [k2 _ (by linarith), add_sub_cancel_left]
  · rw [← W_mul φ _ 0 T (T + T')]
    congr 1
    · exact W_congr φ hT fun t ht ↦ k1 t ht.2
    · have h1 := W_comp φ (⟨g, hg.continuous⟩ : C(ℝ, X)) ⟨fun t ↦ t - T, by fun_prop⟩ T (T + T')
      change _ = W φ (⟨g, hg.continuous⟩ : C(ℝ, X)) (T - T) (T + T' - T) at h1
      rw [sub_self, add_sub_cancel_left] at h1
      rw [← h1]
      exact W_congr φ (by linarith) fun t ht ↦ k2 t ht.1

theorem reach_of_lipschitz {f : ℝ → X} (hf : LipschitzWith 1 f) (a b : ℝ) :
    Reach φ (f a) (f b) (b - a) (W φ ⟨f, hf.continuous⟩ a b) := by
  have hg : LipschitzWith 1 fun t ↦ f (a + t) := by
    refine lipschitz_of_le fun s t hst ↦ ?_
    have := dist_le_of_lipschitz_one hf (show a + s ≤ a + t by linarith)
    rw [NNReal.coe_one, one_mul]
    linarith
  refine ⟨_, hg, by simp, by simp, ?_⟩
  rw [W_shift φ ⟨f, hf.continuous⟩ a 0 (b - a) ⟨_, hg.continuous⟩ fun _ ↦ rfl]
  simp

theorem Reach.iterate {x : X} {T : ℝ} {v : A} (hT : 0 ≤ T) (h : Reach φ x x T v) (m : ℕ) :
    Reach φ x x (m * T) (v ^ m) := by
  induction m with
  | zero => simpa using reach_refl φ x
  | succ m ih =>
    have := ih.trans (by positivity) hT h
    rw [pow_succ]
    convert this using 1
    push_cast; ring

/-- Every continuous path has the class of some curve of speed at most one. -/
theorem exists_reach {ε : ℝ} (hε : 0 < ε) (hH : CloseHomotopic X ε) (hL : LengthSpace X)
    (f : C(ℝ, X)) : ∃ T, 0 ≤ T ∧ Reach φ (f 0) (f 1) T (W φ f 0 1) := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (f.continuous.continuousOn (s := Set.Icc (0 : ℝ) 1))
  obtain ⟨η, hη, H⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / 2) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
  have hN0 : (0 : ℝ) < N + 1 := by positivity
  have key : ∀ j : ℕ, j ≤ N + 1 → ∃ T, 0 ≤ T ∧
      Reach φ (f 0) (f (j / (N + 1))) T (W φ f 0 (j / (N + 1))) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨0, le_rfl, ?_⟩
      simpa [W_self] using reach_refl φ (f 0)
    | succ j ih =>
      intro hj
      obtain ⟨T, hT, h⟩ := ih (by omega)
      set a : ℝ := j / (N + 1) with ha
      set b : ℝ := (j + 1 : ℕ) / (N + 1) with hb
      have hab : b - a = 1 / (N + 1) := by rw [ha, hb]; push_cast; field_simp; ring
      have hd : (0 : ℝ) < 1 / (N + 1) := by positivity
      have ha0 : 0 ≤ a := by positivity
      have hb1 : b ≤ 1 := by
        rw [hb, div_le_one hN0]; exact_mod_cast hj
      have hsm : ∀ t ∈ Set.Icc a b, dist (f a) (f t) < ε / 2 := fun t ht ↦
        H a ⟨ha0, by linarith⟩ t ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [ht.1])]
          linarith [ht.2])
      obtain ⟨c, hc, hc0, hc1⟩ := hL (f a) (f b) (ε / 2) (hsm b ⟨by linarith, le_rfl⟩)
      refine ⟨T + ε / 2, by linarith, ?_⟩
      rw [← W_mul φ f 0 a b]
      refine h.trans hT (by linarith) ⟨c, hc, hc0, hc1, ?_⟩
      refine W_eq_of_small φ hH (by linarith) (by linarith) hc0 hc1 (fun t ht ↦ ?_)
        fun t ht ↦ (hsm t ht).trans (by linarith)
      have := dist_le_of_lipschitz_one hc ht.1
      change dist (c 0) (c t) < ε
      linarith [ht.2]
  obtain ⟨T, hT, h⟩ := key (N + 1) le_rfl
  refine ⟨T, hT, ?_⟩
  have : ((N + 1 : ℕ) : ℝ) / (N + 1) = 1 := by push_cast; exact div_self hN0.ne'
  rwa [this] at h

variable (φ)

/-! ### Loops with a given Lipschitz constant -/

/-- The loops with Lipschitz constant `L` and class `v`, as periodic functions. -/
def Loops (v : A) (L : ℝ≥0) : Set (ℝ → X) :=
  {g | ∃ hg : LipschitzWith L g, Function.Periodic g 1 ∧ W φ ⟨g, hg.continuous⟩ 0 1 = v}

variable {φ}

theorem Reach.loops {x : X} {T : ℝ} {v : A} (hT : 0 ≤ T) (h : Reach φ x x T v) :
    (Loops φ v T.toNNReal).Nonempty := by
  obtain ⟨f, hf, h0, h1, rfl⟩ := h
  have hfT : f 0 = f T := h0.trans h1.symm
  let g : ℝ → X := fun t ↦ f (T * Int.fract t)
  have hg : LipschitzWith T.toNNReal g := by
    refine lipschitz_of_le fun s t hst ↦ ?_
    rw [Real.coe_toNNReal T hT]
    have hs := Int.fract_add_floor s
    have ht := Int.fract_add_floor t
    rcases (Int.floor_mono hst).eq_or_lt with h | h
    · have e : Int.fract t - Int.fract s = t - s := by
        rw [h] at hs; linarith
      have h2 : T * Int.fract s ≤ T * Int.fract t :=
        mul_le_mul_of_nonneg_left (by linarith) hT
      refine (dist_le_of_lipschitz_one hf h2).trans (le_of_eq ?_)
      rw [← mul_sub, e]
    · have h' : (⌊s⌋ : ℝ) + 1 ≤ ⌊t⌋ := by exact_mod_cast h
      have a1 := dist_le_of_lipschitz_one hf
        (mul_le_of_le_one_right hT (Int.fract_lt_one s).le)
      have a2 := dist_le_of_lipschitz_one hf (mul_nonneg hT (Int.fract_nonneg t))
      rw [hfT] at a2
      have a3 := dist_triangle (f (T * Int.fract s)) (f T) (f (T * Int.fract t))
      have a4 : T * (1 - Int.fract s + Int.fract t) ≤ T * (t - s) :=
        mul_le_mul_of_nonneg_left (by linarith) hT
      change dist (f (T * Int.fract s)) (f (T * Int.fract t)) ≤ _
      linarith
  refine ⟨g, hg, fun t ↦ ?_, ?_⟩
  · change f (T * Int.fract (t + 1)) = f (T * Int.fract t)
    rw [Int.fract_add_one]
  · have h2 := W_comp φ (⟨f, hf.continuous⟩ : C(ℝ, X)) ⟨fun t ↦ T * t, by fun_prop⟩ 0 1
    change _ = W φ (⟨f, hf.continuous⟩ : C(ℝ, X)) (T * 0) (T * 1) at h2
    rw [mul_zero, mul_one] at h2
    rw [← h2]
    refine W_congr φ zero_le_one fun t ht ↦ ?_
    change f (T * Int.fract t) = f (T * t)
    rcases ht.2.eq_or_lt with rfl | h3
    · simp [hfT]
    · rw [Int.fract_eq_self.2 ⟨ht.1, h3⟩]

theorem isClosed_loops {ε : ℝ} (hε : 0 < ε) (hH : CloseHomotopic X ε) (v : A) (L : ℝ≥0) :
    IsClosed (Loops φ v L) := by
  refine isClosed_of_closure_subset fun g hg ↦ ?_
  have hgL : LipschitzWith L g := by
    have hc : IsClosed {g : ℝ → X | LipschitzWith L g} := isClosed_setOfPred_lipschitzWith L
    exact closure_minimal (fun g hg ↦ hg.1) hc hg
  have hgP : Function.Periodic g 1 := by
    have hc : IsClosed {g : ℝ → X | ∀ t, g (t + 1) = g t} := by
      have : {g : ℝ → X | ∀ t, g (t + 1) = g t} = ⋂ t, {g : ℝ → X | g (t + 1) = g t} := by
        ext; simp
      rw [this]
      exact isClosed_iInter fun t ↦ isClosed_eq (continuous_apply _) (continuous_apply _)
    exact closure_minimal (fun g hg ↦ hg.2.1) hc hg
  refine ⟨hgL, hgP, ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (3 * (L : ℝ) / ε)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hLN : (L : ℝ) / N < ε / 3 := by
    rw [div_lt_iff₀ hε] at hN
    rw [div_lt_iff₀ hN0]
    linarith
  let U : Set (ℝ → X) := ⋂ j ∈ Finset.range (N + 1), {k | dist (k (j / N)) (g (j / N)) < ε / 3}
  have hU : IsOpen U := isOpen_biInter_finset fun j _ ↦
    isOpen_lt ((continuous_apply _).dist continuous_const) continuous_const
  have hgU : g ∈ U := Set.mem_iInter₂.2 fun j _ ↦ by
    change dist (g _) (g _) < _
    rw [dist_self]; linarith
  obtain ⟨k, hkU, hkL, hkP, hkv⟩ := mem_closure_iff.1 hg U hU hgU
  rw [← hkv]
  refine W_eq_of_close φ hH hgP hkP fun t ↦ ?_
  change dist (g t) (k t) < ε
  have e1 : g t = g (Int.fract t) := by
    have := hgP.sub_int_mul_eq ⌊t⌋ (x := t)
    rw [mul_one] at this
    exact this.symm
  have e2 : k t = k (Int.fract t) := by
    have := hkP.sub_int_mul_eq ⌊t⌋ (x := t)
    rw [mul_one] at this
    exact this.symm
  rw [e1, e2]
  have h0 := Int.fract_nonneg t
  have h1 := (Int.fract_lt_one t).le
  generalize Int.fract t = u at h0 h1
  have b1 : (⌊u * N⌋₊ : ℝ) ≤ u * N := Nat.floor_le (by positivity)
  have b2 : u * N < ⌊u * N⌋₊ + 1 := Nat.lt_floor_add_one _
  set j := ⌊u * N⌋₊ with hj
  have hjN : j ≤ N := by
    have : (j : ℝ) ≤ N := b1.trans (mul_le_of_le_one_left hN0.le h1)
    exact_mod_cast this
  have hd : dist u (j / N) ≤ 1 / N := by
    have : u - j / N = (u * N - j) / N := by field_simp
    rw [Real.dist_eq, this, abs_of_nonneg (div_nonneg (by linarith) hN0.le)]
    gcongr
    linarith
  have c1 : dist (g u) (g (j / N)) ≤ L / N := (hgL.dist_le_mul _ _).trans (by
    calc (L : ℝ) * dist u (j / N) ≤ L * (1 / N) := by gcongr
      _ = L / N := by ring)
  have c2 : dist (k (j / N)) (k u) ≤ L / N := (hkL.dist_le_mul _ _).trans (by
    rw [dist_comm]
    calc (L : ℝ) * dist u (j / N) ≤ L * (1 / N) := by gcongr
      _ = L / N := by ring)
  have c3 : dist (k (j / N)) (g (j / N)) < ε / 3 :=
    Set.mem_iInter₂.1 hkU j (Finset.mem_range.2 (by omega))
  rw [dist_comm] at c3
  linarith [dist_triangle4 (g u) (g (j / N)) (k (j / N)) (k u)]

/-- Among the loops of a class there is one with the least Lipschitz constant. -/
theorem exists_least [CompactSpace X] {ε : ℝ} (hε : 0 < ε) (hH : CloseHomotopic X ε) {v : A}
    {L₀ : ℝ≥0} (h : (Loops φ v L₀).Nonempty) :
    ∃ L : ℝ≥0, (Loops φ v L).Nonempty ∧ ∀ L', (Loops φ v L').Nonempty → L ≤ L' := by
  let S : Set ℝ≥0 := {L | (Loops φ v L).Nonempty}
  have hS : S.Nonempty := ⟨L₀, h⟩
  have : Nonempty S := hS.to_subtype
  have hmono : ∀ {L L' : ℝ≥0}, L ≤ L' → Loops φ v L ⊆ Loops φ v L' := fun hLL g hg ↦
    ⟨hg.1.weaken hLL, hg.2⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun L : S ↦ Loops φ v L)
    (fun L L' ↦ ⟨min L L', by
      rcases le_total L L' with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h]; exact hmono h, by
      rcases le_total L L' with h | h
      · rw [min_eq_left h]; exact hmono h
      · rw [min_eq_right h]⟩)
    (fun L ↦ L.2) (fun L ↦ (isClosed_loops hε hH v L).isCompact) (fun L ↦ isClosed_loops hε hH v L)
  rw [Set.mem_iInter] at hg
  refine ⟨sInf S, ⟨g, ?_, (hg ⟨L₀, h⟩).2⟩, fun L' h' ↦ csInf_le (OrderBot.bddBelow S) h'⟩
  intro s t
  have h1 : ∀ L ∈ S, nndist (g s) (g t) ≤ L * nndist s t := fun L hL ↦
    (hg ⟨L, hL⟩).1.nndist_le s t
  have h2 : nndist (g s) (g t) ≤ sInf S * nndist s t := by
    rcases eq_or_ne (nndist s t) 0 with h0 | h0
    · simpa [h0] using h1 L₀ h
    · rw [← div_le_iff₀ (pos_iff_ne_zero.2 h0)]
      exact le_csInf hS fun L hL ↦ (div_le_iff₀ (pos_iff_ne_zero.2 h0)).2 (h1 L hL)
  rw [edist_nndist, edist_nndist, ← ENNReal.coe_mul]
  exact ENNReal.coe_le_coe.2 h2

/-- A shortest loop of a nontrivial class, run at unit speed, is locally isometric to the line. -/
theorem exists_local_isometry [CompactSpace X] {ε : ℝ} (hε : 0 < ε) (hH : CloseHomotopic X ε)
    (hL : LengthSpace X) {v : A} (hv : v ≠ 1) {x : X} {T₀ : ℝ} (hT₀ : 0 ≤ T₀)
    (h : Reach φ x x T₀ v) :
    ∃ (F : C(ℝ, X)) (T : ℝ), 0 < T ∧ T ≤ T₀ ∧ Function.Periodic F T ∧ W φ F 0 T = v ∧
      ∃ η > 0, ∀ s t, |s - t| < η → dist (F s) (F t) = |s - t| := by
  obtain ⟨L, ⟨g, hgL, hgP, hgv⟩, hmin⟩ := exists_least hε hH (h.loops hT₀)
  have hL0 : 0 < L := by
    rcases eq_or_ne L 0 with rfl | h0
    · refine absurd ?_ hv
      rw [← hgv, ← W_const φ (g 0) (0 : ℝ) 1]
      congr 1
      ext t
      have := hgL.dist_le_mul t 0
      simpa using this
    · exact pos_iff_ne_zero.2 h0
  have hL0' : (0 : ℝ) < L := hL0
  let F : ℝ → X := fun t ↦ g (t / L)
  have hF : LipschitzWith 1 F := by
    refine lipschitz_of_le fun s t hst ↦ (hgL.dist_le_mul _ _).trans (le_of_eq ?_)
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hL0', abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 hst), NNReal.coe_one, one_mul, mul_div_cancel₀ _ hL0'.ne']
  have hFP : Function.Periodic F L := fun t ↦ by
    change g ((t + L) / L) = g (t / L)
    rw [add_div, div_self hL0'.ne']
    exact hgP _
  have hFv : W φ ⟨F, hF.continuous⟩ 0 L = v := by
    have h2 := W_comp φ (⟨g, hgL.continuous⟩ : C(ℝ, X)) ⟨fun t ↦ t / L, by fun_prop⟩ 0 L
    change W φ ⟨F, hF.continuous⟩ 0 L = W φ (⟨g, hgL.continuous⟩ : C(ℝ, X)) (0 / L) (L / L) at h2
    rw [h2, zero_div, div_self hL0'.ne', hgv]
  have key : ∀ a b, a < b → b - a < min ε L → dist (F a) (F b) = b - a := by
    intro a b hab hb
    have hb1 := hb.trans_le (min_le_left _ _)
    have hb2 := hb.trans_le (min_le_right _ _)
    by_contra hne
    have hlt := lt_of_le_of_ne (dist_le_of_lipschitz_one hF hab.le) hne
    obtain ⟨r, hr1, hr2⟩ := exists_between hlt
    have hr0 : 0 < r := dist_nonneg.trans_lt hr1
    obtain ⟨c, hc, hc0, hc1⟩ := hL _ _ r hr1
    have hcW : W φ ⟨c, hc.continuous⟩ 0 r = W φ ⟨F, hF.continuous⟩ a b := by
      refine W_eq_of_small φ hH hr0.le hab.le hc0 hc1 (fun t ht ↦ ?_) fun t ht ↦ ?_
      · have := dist_le_of_lipschitz_one hc ht.1
        change dist (c 0) (c t) < ε
        linarith [ht.2]
      · have := dist_le_of_lipschitz_one hF ht.1
        change dist (F a) (F t) < ε
        linarith [ht.2]
    have h1 : Reach φ (F a) (F b) r (W φ ⟨F, hF.continuous⟩ a b) := ⟨c, hc, hc0, hc1, hcW⟩
    have h2 := reach_of_lipschitz (φ := φ) hF b (a + L)
    have h3 := h1.trans hr0.le (by linarith) h2
    rw [W_mul, W_period φ (f := ⟨F, hF.continuous⟩) hFP a, hFv, hFP a] at h3
    have h4 := hmin _ (h3.loops (by linarith))
    have h5 : (L : ℝ) ≤ r + (a + L - b) := by
      have := NNReal.coe_le_coe.2 h4
      rwa [Real.coe_toNNReal _ (by linarith)] at this
    linarith
  refine ⟨⟨F, hF.continuous⟩, L, hL0', ?_, hFP, hFv, min ε L, lt_min hε hL0', fun s t hst ↦ ?_⟩
  · have := NNReal.coe_le_coe.2 (hmin _ (h.loops hT₀))
    rwa [Real.coe_toNNReal _ hT₀] at this
  · change dist (F s) (F t) = |s - t|
    rcases lt_trichotomy s t with h | rfl | h
    · rw [abs_sub_comm, abs_of_pos (sub_pos.2 h)] at hst ⊢
      exact key s t h hst
    · simp
    · rw [abs_of_pos (sub_pos.2 h)] at hst ⊢
      rw [dist_comm]
      exact key t s h hst

end LoopClass

end RecipLen
