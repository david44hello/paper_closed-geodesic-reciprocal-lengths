-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.LoopSpace
public import RecipLen.Cover.Distance
public import Mathlib.Tactic

/-!
The energy-nonincreasing reparametrization of loops, continuous on the free loop space.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology unitInterval

noncomputable section

namespace RecipLen

/-! ### Suprema of partition sums of an interval function -/

namespace Partition

/-- `Chain c a b S`: some partition of `[a, b]` has sum `S` for the interval function `c`. -/
inductive Chain (c : ℝ → ℝ → ℝ≥0∞) (a : ℝ) : ℝ → ℝ≥0∞ → Prop
  | nil : Chain c a a 0
  | snoc {x y : ℝ} {S : ℝ≥0∞} : Chain c a x S → x ≤ y → Chain c a y (S + c x y)

variable {c c' : ℝ → ℝ → ℝ≥0∞} {a b m : ℝ} {S T : ℝ≥0∞}

/-- The supremum of the partition sums over `[a, b]`. -/
def V (c : ℝ → ℝ → ℝ≥0∞) (a b : ℝ) : ℝ≥0∞ := ⨆ S : {S // Chain c a b S}, S.1

theorem Chain.le (h : Chain c a b S) : a ≤ b := by
  induction h with
  | nil => exact le_rfl
  | snoc _ hxy ih => exact ih.trans hxy

theorem Chain.le_V (h : Chain c a b S) : S ≤ V c a b :=
  le_iSup (fun S : {S // Chain c a b S} ↦ S.1) ⟨S, h⟩

theorem Chain.trans (h : Chain c a m S) (h' : Chain c m b T) : Chain c a b (S + T) := by
  induction h' with
  | nil => simpa using h
  | snoc _ hxy ih => rw [← add_assoc]; exact ih.snoc hxy

theorem chain_single (h : a ≤ b) : Chain c a b (c a b) := by
  simpa using (Chain.nil (c := c) (a := a)).snoc h

theorem le_V (h : a ≤ b) : c a b ≤ V c a b := (chain_single h).le_V

theorem V_add_le (h : a ≤ m) (h' : m ≤ b) : V c a m + V c m b ≤ V c a b := by
  have : Nonempty {S // Chain c a m S} := ⟨⟨_, chain_single h⟩⟩
  have : Nonempty {S // Chain c m b S} := ⟨⟨_, chain_single h'⟩⟩
  exact ENNReal.iSup_add_iSup_le fun i j ↦ (i.2.trans j.2).le_V

theorem V_mono_right (h : a ≤ m) (h' : m ≤ b) : V c a m ≤ V c a b :=
  le_self_add.trans (V_add_le h h')

theorem V_mono_left (h : a ≤ m) (h' : m ≤ b) : V c m b ≤ V c a b :=
  le_add_self.trans (V_add_le h h')

/-- Bounding all partition sums by a potential. -/
theorem V_le {W : ℝ → ℝ≥0∞}
    (hs : ∀ x y, a ≤ x → x ≤ y → y ≤ b → W x + c x y ≤ W y) : V c a b ≤ W b := by
  have key : ∀ x S, Chain c a x S → x ≤ b → S ≤ W x := by
    intro x S h
    induction h with
    | nil => intro _; exact zero_le
    | snoc h hxy ih =>
      intro hy
      exact (add_le_add_left (ih (hxy.trans hy)) _).trans (hs _ _ h.le hxy hy)
  exact iSup_le fun S ↦ key b S.1 S.2 le_rfl

/-- Bounding all partition sums by a real potential. -/
theorem V_le_ofReal {K : ℝ → ℝ} (h0 : 0 ≤ K a)
    (hs : ∀ x y, a ≤ x → x ≤ y → y ≤ b → 0 ≤ K x →
      ∃ r, 0 ≤ r ∧ c x y ≤ ENNReal.ofReal r ∧ K x + r ≤ K y) :
    V c a b ≤ ENNReal.ofReal (K b) := by
  have key : ∀ x S, Chain c a x S → x ≤ b → 0 ≤ K x ∧ S ≤ ENNReal.ofReal (K x) := by
    intro x S h
    induction h with
    | nil => intro _; exact ⟨h0, zero_le⟩
    | snoc h hxy ih =>
      intro hy
      obtain ⟨h1, h2⟩ := ih (hxy.trans hy)
      obtain ⟨r, hr, hc, hK⟩ := hs _ _ h.le hxy hy h1
      refine ⟨by linarith, (add_le_add h2 hc).trans ?_⟩
      rw [← ENNReal.ofReal_add h1 hr]
      exact ENNReal.ofReal_le_ofReal hK
  exact iSup_le fun S ↦ (key b S.1 S.2 le_rfl).2

theorem V_le_V (hs : ∀ x y, a ≤ x → x ≤ y → y ≤ b → c x y ≤ V c' x y) :
    V c a b ≤ V c' a b :=
  V_le fun x y hx hxy hy ↦ (add_le_add_right (hs x y hx hxy hy) _).trans (V_add_le hx hxy)

/-- If refining a partition increases its sum, the supremum is additive over intervals. -/
theorem V_add (hc : ∀ x y z, x ≤ y → y ≤ z → c x z ≤ c x y + c y z) (h : a ≤ m) (h' : m ≤ b) :
    V c a m + V c m b = V c a b := by
  refine le_antisymm (V_add_le h h') ?_
  have := V_le (c := c) (a := a) (b := b)
    (W := fun y ↦ if y ≤ m then V c a y else V c a m + V c m y) (by
      intro x y hx hxy hy
      by_cases hym : y ≤ m
      · have hxm := hxy.trans hym
        simp only [hym, hxm, ite_true]
        exact (add_le_add_right (le_V hxy) _).trans (V_add_le hx hxy)
      · by_cases hxm : x ≤ m
        · simp only [hym, hxm, ite_true, ite_false]
          have hmy := (not_le.1 hym).le
          calc V c a x + c x y ≤ V c a x + (c x m + c m y) := by gcongr; exact hc _ _ _ hxm hmy
            _ = (V c a x + c x m) + c m y := by rw [add_assoc]
            _ ≤ V c a m + V c m y := add_le_add
              ((add_le_add_right (le_V hxm) _).trans (V_add_le hx hxm)) (le_V hmy)
        · simp only [hym, hxm, ite_false]
          rw [add_assoc]
          exact add_le_add_right
            ((add_le_add_right (le_V hxy) _).trans (V_add_le (not_le.1 hxm).le hxy)) _)
  refine this.trans ?_
  by_cases hbm : b ≤ m
  · obtain rfl := le_antisymm h' hbm
    simp
  · simp [hbm]

theorem chain_of_monotone {t : ℕ → ℝ} (ht : Monotone t) (N : ℕ) :
    Chain c (t 0) (t N) (∑ j ∈ Finset.range N, c (t j) (t (j + 1))) := by
  induction N with
  | zero => simpa using Chain.nil
  | succ N ih => rw [Finset.sum_range_succ]; exact ih.snoc (ht N.le_succ)

theorem Chain.exists_strict (h0 : ∀ x, c x x = 0) (h : Chain c a b S) :
    ∃ (N : ℕ) (t : ℕ → ℝ), StrictMono t ∧ t 0 = a ∧ t N = b ∧
      S = ∑ j ∈ Finset.range N, c (t j) (t (j + 1)) := by
  induction h with
  | nil =>
    refine ⟨0, fun j ↦ a + j, fun i j hij ↦ ?_, by simp, by simp, by simp⟩
    have : (i : ℝ) < j := by exact_mod_cast hij
    simpa using this
  | @snoc x y S h hxy ih =>
    obtain ⟨N, t, ht, hta, htb, hS⟩ := ih
    rcases hxy.eq_or_lt with rfl | hlt
    · exact ⟨N, t, ht, hta, htb, by rw [h0, add_zero, hS]⟩
    · refine ⟨N + 1, fun j ↦ if j ≤ N then t j else y + (j - (N + 1)), ?_, by simpa using hta,
        by simp, ?_⟩
      · refine strictMono_nat_of_lt_succ fun j ↦ ?_
        rcases lt_trichotomy j N with hj | rfl | hj
        · have h1 : j ≤ N := hj.le
          have h2 : j + 1 ≤ N := hj
          simp only [h1, h2, ite_true]
          exact ht j.lt_succ_self
        · simp [htb, hlt]
        · have h1 : ¬ j ≤ N := by omega
          have h2 : ¬ j + 1 ≤ N := by omega
          simp only [h1, h2, ite_false]
          push_cast
          linarith
      · rw [Finset.sum_range_succ, hS]
        congr 1
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj' := Finset.mem_range.1 hj
          have h1 : j ≤ N := hj'.le
          have h2 : j + 1 ≤ N := hj'
          simp [h1, h2]
        · simp [htb]

theorem iSup_strict_eq_V (h0 : ∀ x, c x x = 0) :
    (⨆ (N : ℕ) (t : ℕ → ℝ) (_ : StrictMono t) (_ : 0 ≤ t 0 ∧ t N ≤ 1),
      ∑ j ∈ Finset.range N, c (t j) (t (j + 1))) = V c 0 1 := by
  apply le_antisymm
  · refine iSup_le fun N ↦ iSup_le fun t ↦ iSup_le fun ht ↦ iSup_le fun h ↦ ?_
    refine (chain_of_monotone ht.monotone N).le_V.trans ?_
    have h1 : t 0 ≤ t N := ht.monotone N.zero_le
    exact (V_mono_right h1 h.2).trans (V_mono_left h.1 (h1.trans h.2))
  · refine iSup_le fun S ↦ ?_
    obtain ⟨N, t, ht, hta, htb, hS⟩ := S.2.exists_strict h0
    rw [hS]
    exact le_iSup_of_le N (le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le ⟨hta.ge, htb.le⟩ le_rfl)))

/-- Below the supremum there is a partition sum, over a strict partition from `a` to `b`. -/
theorem exists_strict_of_lt_V (h0 : ∀ x, c x x = 0) {y : ℝ≥0∞} (h : y < V c a b) :
    ∃ (N : ℕ) (t : ℕ → ℝ), StrictMono t ∧ t 0 = a ∧ t N = b ∧
      y < ∑ j ∈ Finset.range N, c (t j) (t (j + 1)) := by
  obtain ⟨S, hS⟩ := lt_iSup_iff.1 h
  obtain ⟨N, t, ht, hta, htb, hS'⟩ := S.2.exists_strict h0
  exact ⟨N, t, ht, hta, htb, hS' ▸ hS⟩

/-! ### Length and energy of a curve in a space with a distance function -/

theorem sq_add_div_le (x y : ℝ≥0∞) {u v : ℝ≥0∞} (hu : u ≠ ⊤) (hv : v ≠ ⊤) :
    (x + y) ^ 2 / (u + v) ≤ x ^ 2 / u + y ^ 2 / v := by
  rcases eq_or_ne x ⊤ with rfl | hx
  · simp [ENNReal.top_div_of_ne_top hu]
  rcases eq_or_ne y ⊤ with rfl | hy
  · simp [ENNReal.top_div_of_ne_top hv]
  rcases eq_or_ne u 0 with rfl | hu0
  · rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · simp [ENNReal.div_zero (pow_ne_zero 2 hx0)]
  rcases eq_or_ne v 0 with rfl | hv0
  · rcases eq_or_ne y 0 with rfl | hy0
    · simp
    · simp [ENNReal.div_zero (pow_ne_zero 2 hy0)]
  lift x to NNReal using hx
  lift y to NNReal using hy
  lift u to NNReal using hu
  lift v to NNReal using hv
  have hu' : u ≠ 0 := by simpa using hu0
  have hv' : v ≠ 0 := by simpa using hv0
  have huv : u + v ≠ 0 := by simp [hu']
  rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_pow, ← ENNReal.coe_pow,
    ← ENNReal.coe_pow, ← ENNReal.coe_div hu', ← ENNReal.coe_div hv', ← ENNReal.coe_div huv,
    ← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast
  have hu'' : (0 : ℝ) < u := by exact_mod_cast pos_iff_ne_zero.2 hu'
  have hv'' : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv'
  rw [div_add_div _ _ hu''.ne' hv''.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg ((x : ℝ) * v - y * u), mul_pos hu'' hv'']

variable {X : Type} (d : X → X → ℝ≥0∞)

/-- distance between two points of a curve -/
def cd (f : ℝ → X) (x y : ℝ) : ℝ≥0∞ := d (f x) (f y)

/-- squared distance over elapsed time -/
def ce (f : ℝ → X) (x y : ℝ) : ℝ≥0∞ := d (f x) (f y) ^ 2 / ENNReal.ofReal (y - x)

variable {d} (d0 : ∀ x, d x x = 0) (dt : ∀ x y z, d x z ≤ d x y + d y z) (f : ℝ → X)

include d0 in
theorem cd_self (x : ℝ) : cd d f x x = 0 := d0 _

include d0 in
theorem ce_self (x : ℝ) : ce d f x x = 0 := by simp [ce, d0]

theorem ofReal_sub_add {x y z : ℝ} (h : x ≤ y) (h' : y ≤ z) :
    ENNReal.ofReal (z - x) = ENNReal.ofReal (y - x) + ENNReal.ofReal (z - y) := by
  rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring

include dt in
theorem ce_sub (x y z : ℝ) (h : x ≤ y) (h' : y ≤ z) : ce d f x z ≤ ce d f x y + ce d f y z := by
  unfold ce
  rw [ofReal_sub_add h h']
  refine le_trans ?_ (sq_add_div_le _ _ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  gcongr
  exact dt _ _ _

include dt in
theorem length_add (h : a ≤ m) (h' : m ≤ b) :
    V (cd d f) a m + V (cd d f) m b = V (cd d f) a b :=
  V_add (fun _ _ _ _ _ ↦ dt _ _ _) h h'

include dt in
theorem energy_add (h : a ≤ m) (h' : m ≤ b) :
    V (ce d f) a m + V (ce d f) m b = V (ce d f) a b :=
  V_add (ce_sub dt f) h h'

/-- Cauchy-Schwarz: squared length over elapsed time is at most the energy. -/
theorem sq_length_div_le (a b : ℝ) :
    V (cd d f) a b ^ 2 / ENNReal.ofReal (b - a) ≤ V (ce d f) a b := by
  have key : ∀ x S, Chain (cd d f) a x S → S ^ 2 / ENNReal.ofReal (x - a) ≤ V (ce d f) a x := by
    intro x S h
    induction h with
    | nil => simp
    | @snoc x y S h hxy ih =>
      rw [ofReal_sub_add h.le hxy]
      refine (sq_add_div_le _ _ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top).trans ?_
      exact (add_le_add ih (le_V (c := ce d f) hxy)).trans (V_add_le h.le hxy)
  rw [V, ENNReal.iSup_pow_of_ne_zero two_ne_zero, div_eq_mul_inv, ENNReal.iSup_mul]
  exact iSup_le fun S ↦ key b S.1 S.2

/-- A monotone change of parameter does not increase the length. -/
theorem length_comp_le {g : ℝ → X} {τ : ℝ → ℝ} (hg : ∀ u ∈ Set.Icc (0 : ℝ) 1, g u = f (τ u))
    (hτ : MonotoneOn τ (Set.Icc 0 1)) (ha : 0 ≤ a) (hb : b ≤ 1) :
    V (cd d g) a b ≤ V (cd d f) (τ a) (τ b) := by
  refine V_le (W := fun u ↦ V (cd d f) (τ a) (τ u)) fun x y hx hxy hy ↦ ?_
  have hx' : x ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.trans hx, (hxy.trans hy).trans hb⟩
  have hy' : y ∈ Set.Icc (0 : ℝ) 1 := ⟨(ha.trans hx).trans hxy, hy.trans hb⟩
  have ha' : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, hx.trans hx'.2⟩
  have h1 : cd d g x y = cd d f (τ x) (τ y) := by simp [cd, hg x hx', hg y hy']
  rw [h1]
  have h2 := hτ hx' hy' hxy
  exact (add_le_add_right (le_V h2) _).trans (V_add_le (hτ ha' hx' hx) h2)

/-! ### The real length and energy functions of a curve of finite energy -/

variable (d) in
/-- length of the curve on `[0, t]`, as a real number -/
def lam (f : ℝ → X) (t : ℝ) : ℝ := (V (cd d f) 0 t).toReal

variable (d) in
/-- energy of the curve on `[0, t]`, as a real number -/
def en (f : ℝ → X) (t : ℝ) : ℝ := (V (ce d f) 0 t).toReal

theorem V_self (h0 : c a a = 0) : V c a a = 0 := by
  refine le_antisymm (V_le (W := fun _ ↦ 0) fun x y hx hxy hy ↦ ?_) zero_le
  obtain rfl : x = a := le_antisymm (hxy.trans hy) hx
  obtain rfl : y = x := le_antisymm hy hxy
  simp [h0]

include d0 in
theorem lam_zero : lam d f 0 = 0 := by simp [lam, V_self (cd_self d0 f 0)]

include d0 in
theorem en_zero : en d f 0 = 0 := by simp [en, V_self (ce_self d0 f 0)]

theorem lam_nonneg (t : ℝ) : 0 ≤ lam d f t := ENNReal.toReal_nonneg

variable {f} (hE : V (ce d f) 0 1 ≠ ⊤)

include hE in
theorem energy_ne_top (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : V (ce d f) a b ≠ ⊤ :=
  ne_top_of_le_ne_top hE ((V_mono_right hab hb).trans (V_mono_left ha (hab.trans hb)))

include hE in
theorem length_ne_top (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : V (cd d f) a b ≠ ⊤ := by
  intro h
  have h1 := sq_length_div_le (d := d) f a b
  rw [h, ENNReal.top_pow two_ne_zero, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at h1
  exact energy_ne_top hE ha hab hb (top_le_iff.1 h1)

include dt hE in
theorem length_eq (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    lam d f a + (V (cd d f) a b).toReal = lam d f b := by
  rw [lam, lam, ← length_add dt f ha hab, ENNReal.toReal_add
    (length_ne_top hE le_rfl ha (hab.trans hb)) (length_ne_top hE ha hab hb)]

include dt hE in
theorem energy_eq (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    en d f a + (V (ce d f) a b).toReal = en d f b := by
  rw [en, en, ← energy_add dt f ha hab, ENNReal.toReal_add
    (energy_ne_top hE le_rfl ha (hab.trans hb)) (energy_ne_top hE ha hab hb)]

include dt hE in
theorem lam_mono (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : lam d f a ≤ lam d f b := by
  rw [← length_eq dt hE ha hab hb]; exact le_add_of_nonneg_right ENNReal.toReal_nonneg

include dt hE in
theorem length_eq_ofReal (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    V (cd d f) a b = ENNReal.ofReal (lam d f b - lam d f a) := by
  rw [← length_eq dt hE ha hab hb, add_sub_cancel_left,
    ENNReal.ofReal_toReal (length_ne_top hE ha hab hb)]

include dt hE in
theorem energy_eq_ofReal (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    V (ce d f) a b = ENNReal.ofReal (en d f b - en d f a) := by
  rw [← energy_eq dt hE ha hab hb, add_sub_cancel_left,
    ENNReal.ofReal_toReal (energy_ne_top hE ha hab hb)]

include dt hE in
/-- Cauchy-Schwarz on an interval. -/
theorem sq_lam_div_le (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (lam d f b - lam d f a) ^ 2 / (b - a) ≤ en d f b - en d f a := by
  have h0 := lam_mono dt hE ha hab hb
  have h2 : 0 ≤ en d f b - en d f a := by
    rw [← energy_eq dt hE ha hab hb, add_sub_cancel_left]; exact ENNReal.toReal_nonneg
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have h1 := sq_length_div_le (d := d) f a b
  rw [length_eq_ofReal dt hE ha hab hb, energy_eq_ofReal dt hE ha hab hb,
    ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_div_of_pos (by linarith)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff h2).1 h1

include dt hE in
theorem sq_lam_le (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (lam d f b - lam d f a) ^ 2 ≤ (en d f b - en d f a) * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · exact (div_le_iff₀ (by linarith)).1 (sq_lam_div_le dt hE ha hab hb)

include dt hE in
theorem dist_le_lam (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    d (f a) (f b) ≤ ENNReal.ofReal (lam d f b - lam d f a) := by
  rw [← length_eq_ofReal dt hE ha hab hb]; exact le_V (c := cd d f) hab

/-! ### Real inequalities -/

theorem ineq_total {A B L w l e : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hL : 0 ≤ L) (h1 : A + B * L = 1)
    (hw : 0 ≤ w) (hl : 0 ≤ l) (he : l ^ 2 ≤ e * w) (he' : l ^ 2 / w ≤ e) :
    l ^ 2 / (A * w + B * l) ≤ e + B * L ^ 3 * w - B * L ^ 2 * l := by
  rcases hw.eq_or_lt with rfl | hw
  · have : l = 0 := by
      have : l ^ 2 = 0 := le_antisymm (by simpa using he) (sq_nonneg l)
      simpa using this
    subst this
    simpa using he'
  have hD : 0 < A * w + B * l := by positivity
  have key : l ^ 2 / w + B * L ^ 3 * w - B * L ^ 2 * l - l ^ 2 / (A * w + B * l) =
      B * (l - L * w) ^ 2 * (l + A * L * w) / (w * (A * w + B * l)) := by
    obtain rfl : A = 1 - B * L := by linarith
    field_simp
    ring
  have : 0 ≤ B * (l - L * w) ^ 2 * (l + A * L * w) / (w * (A * w + B * l)) := by positivity
  linarith

theorem defect_eq {x y u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    x ^ 2 / u + y ^ 2 / v - (x + y) ^ 2 / (u + v) = (x * v - y * u) ^ 2 / (u * v * (u + v)) := by
  field_simp
  ring

theorem ineq_two {A B w l w' l' : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hw : 0 ≤ w) (hl : 0 ≤ l)
    (hw' : 0 ≤ w') (hl' : 0 ≤ l') (h0 : w = 0 → l = 0) (h0' : w' = 0 → l' = 0) :
    l ^ 2 / (A * w + B * l) + l' ^ 2 / (A * w' + B * l') -
        (l + l') ^ 2 / (A * (w + w') + B * (l + l')) ≤
      (l ^ 2 / w + l' ^ 2 / w' - (l + l') ^ 2 / (w + w')) / A := by
  rcases hw.eq_or_lt with rfl | hw
  · simp [h0 rfl]
  rcases hw'.eq_or_lt with rfl | hw'
  · simp [h0' rfl]
  have hD : 0 < A * w + B * l := by positivity
  have hD' : 0 < A * w' + B * l' := by positivity
  have hs : A * (w + w') + B * (l + l') = (A * w + B * l) + (A * w' + B * l') := by ring
  rw [hs, defect_eq hD hD', defect_eq hw hw']
  have h1 : l * (A * w' + B * l') - l' * (A * w + B * l) = A * (l * w' - l' * w) := by ring
  rw [h1, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : (A * w) * (A * w') * (A * w + A * w') ≤
      (A * w + B * l) * (A * w' + B * l') * (A * w + B * l + (A * w' + B * l')) := by
    have : 0 ≤ B * l := by positivity
    have : 0 ≤ B * l' := by positivity
    gcongr <;> linarith
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (l * w' - l' * w))]

/-! ### The reparametrized curve -/

variable (d f) in
/-- the new parameter -/
def sig (A B : ℝ) (t : ℝ) : ℝ := A * t + B * lam d f t

section Reparam

variable {A B : ℝ} {g : ℝ → X} {τ : ℝ → ℝ} (hA : 0 < A) (hB : 0 ≤ B)
  (h1 : A + B * lam d f 1 = 1)
  (hg : ∀ u ∈ Set.Icc (0 : ℝ) 1, g u = f (τ u))
  (hτ : ∀ u ∈ Set.Icc (0 : ℝ) 1, τ u ∈ Set.Icc (0 : ℝ) 1)
  (hσ : ∀ u ∈ Set.Icc (0 : ℝ) 1, sig d f A B (τ u) = u)

include dt hE hB in
theorem sig_sub_le (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    A * (b - a) ≤ sig d f A B b - sig d f A B a := by
  have := mul_le_mul_of_nonneg_left (lam_mono dt hE ha hab hb) hB
  unfold sig
  linarith

include dt hE hA hB in
theorem sig_mono (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    sig d f A B a ≤ sig d f A B b := by
  have := sig_sub_le dt hE hB (A := A) ha hab hb
  have : 0 ≤ A * (b - a) := mul_nonneg hA.le (by linarith)
  linarith

include d0 in
theorem sig_zero : sig d f A B 0 = 0 := by simp [sig, lam_zero d0]

include dt d0 hE hA hB h1 in
theorem sig_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : sig d f A B t ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · rw [← sig_zero (d := d) (f := f) (A := A) (B := B) d0]
    exact sig_mono dt hE hA hB le_rfl ht.1 ht.2
  · have := sig_mono dt hE hA hB ht.1 ht.2 le_rfl
    simpa [sig, h1] using this

include dt hE hA hB hτ hσ in
theorem tau_mono : MonotoneOn τ (Set.Icc 0 1) := by
  intro u hu v hv huv
  by_contra! h
  have h2 := sig_sub_le dt hE hB (A := A) (hτ v hv).1 h.le (hτ u hu).2
  have h3 : 0 < A * (τ u - τ v) := mul_pos hA (by linarith)
  linarith [hσ u hu, hσ v hv]

include dt hE hA hB hτ hσ d0 h1 in
theorem tau_sig {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : τ (sig d f A B t) = t := by
  have hs := sig_mem d0 dt hE hA hB h1 ht
  have h4 : sig d f A B (τ (sig d f A B t)) = sig d f A B t := hσ _ hs
  rcases le_total (τ (sig d f A B t)) t with h | h
  · have := sig_sub_le dt hE hB (A := A) (hτ _ hs).1 h ht.2
    nlinarith
  · have := sig_sub_le dt hE hB (A := A) ht.1 h (hτ _ hs).2
    nlinarith

include dt hE hA hB hτ hσ d0 h1 hg in
/-- A bound for the energy of the reparametrized curve by a potential in the old time. -/
theorem energy_comp_le {K : ℝ → ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hK0 : 0 ≤ K a)
    (hK : ∀ x y, a ≤ x → x ≤ y → y ≤ b →
      K x + (lam d f y - lam d f x) ^ 2 / (A * (y - x) + B * (lam d f y - lam d f x)) ≤ K y) :
    V (ce d g) (sig d f A B a) (sig d f A B b) ≤ ENNReal.ofReal (K b) := by
  have hts := fun {t} ↦ tau_sig (t := t) d0 dt hE hA hB h1 hτ hσ
  have hmem := fun {t} ↦ sig_mem (t := t) d0 dt hE hA hB h1
  have hm := tau_mono dt hE hA hB hτ hσ
  have ha' : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, hab.trans hb⟩
  have hb' : b ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.trans hab, hb⟩
  have := V_le_ofReal (c := ce d g) (a := sig d f A B a) (b := sig d f A B b)
    (K := fun u ↦ K (τ u)) (by simpa [hts ha'] using hK0) (by
      intro u v hu huv hv _
      have hu' : u ∈ Set.Icc (0 : ℝ) 1 := ⟨(hmem ha').1.trans hu, (huv.trans hv).trans (hmem hb').2⟩
      have hv' : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hu'.1.trans huv, hv.trans (hmem hb').2⟩
      have hx : a ≤ τ u := by simpa [hts ha'] using hm (hmem ha') hu' hu
      have hy : τ v ≤ b := by simpa [hts hb'] using hm hv' (hmem hb') hv
      have hxy := hm hu' hv' huv
      have hs : A * (τ v - τ u) + B * (lam d f (τ v) - lam d f (τ u)) = v - u := by
        have h2 := hσ u hu'
        have h3 := hσ v hv'
        unfold sig at h2 h3
        linarith
      have hl := lam_mono dt hE (hτ u hu').1 hxy (hτ v hv').2
      refine ⟨(lam d f (τ v) - lam d f (τ u)) ^ 2 / (v - u),
        div_nonneg (sq_nonneg _) (by linarith), ?_, ?_⟩
      · rcases huv.eq_or_lt with rfl | hlt
        · simp [ce_self d0]
        · rw [ENNReal.ofReal_div_of_pos (by linarith), ENNReal.ofReal_pow (by linarith), ce,
            hg u hu', hg v hv']
          gcongr
          exact dist_le_lam dt hE (hτ u hu').1 hxy (hτ v hv').2
      · have := hK _ _ hx hxy hy
        rwa [hs] at this)
  simpa [hts hb'] using this

include dt hE hA hB hτ hσ d0 h1 hg in
/-- The reparametrization does not increase the energy. -/
theorem energy_reparam_le : V (ce d g) 0 1 ≤ V (ce d f) 0 1 := by
  have h := energy_comp_le d0 dt hE hA hB h1 hg hτ hσ (a := 0) (b := 1)
    (K := fun t ↦ en d f t + B * lam d f 1 ^ 3 * t - B * lam d f 1 ^ 2 * lam d f t)
    le_rfl zero_le_one le_rfl (by simp [en_zero d0, lam_zero d0]) (by
      intro x y hx hxy hy
      have := ineq_total hA hB (lam_nonneg (d := d) f 1) h1 (sub_nonneg.2 hxy)
        (sub_nonneg.2 (lam_mono dt hE hx hxy hy)) (sq_lam_le dt hE hx hxy hy)
        (sq_lam_div_le dt hE hx hxy hy)
      linarith)
  have hs1 : sig d f A B 1 = 1 := by simpa [sig] using h1
  rw [sig_zero d0, hs1] at h
  refine h.trans ?_
  rw [energy_eq_ofReal dt hE le_rfl zero_le_one le_rfl, en_zero d0]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq
  ring

include dt hE hA hB hτ hσ d0 h1 hg in
/-- The energy of the reparametrized curve is at most `length / B`. -/
theorem energy_reparam_le_div (hB' : 0 < B) :
    V (ce d g) 0 1 ≤ ENNReal.ofReal (lam d f 1 / B) := by
  have h := energy_comp_le d0 dt hE hA hB h1 hg hτ hσ (a := 0) (b := 1)
    (K := fun t ↦ lam d f t / B)
    le_rfl zero_le_one le_rfl (by simp [lam_zero d0]) (by
      intro x y hx hxy hy
      have hl := sub_nonneg.2 (lam_mono dt hE hx hxy hy)
      have hw := mul_nonneg hA.le (sub_nonneg.2 hxy)
      have : (lam d f y - lam d f x) ^ 2 / (A * (y - x) + B * (lam d f y - lam d f x)) ≤
          (lam d f y - lam d f x) / B := by
        rcases hl.eq_or_lt with h0 | h0
        · simp [← h0]
        · rw [div_le_div_iff₀ (by positivity) hB']
          nlinarith [mul_nonneg hl hw]
      rw [sub_div] at this
      linarith)
  have hs1 : sig d f A B 1 = 1 := by simpa [sig] using h1
  rwa [sig_zero d0, hs1] at h

include dt hE hA hB hτ hσ d0 h1 hg in
/-- On one interval, the energy defect of the reparametrized curve is controlled by the energy
defect of the original one. -/
theorem energy_comp_interval (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    V (ce d g) (sig d f A B a) (sig d f A B b) ≤
      ENNReal.ofReal ((en d f b - en d f a - (lam d f b - lam d f a) ^ 2 / (b - a)) / A +
        (lam d f b - lam d f a) ^ 2 / (A * (b - a) + B * (lam d f b - lam d f a))) := by
  refine energy_comp_le d0 dt hE hA hB h1 hg hτ hσ
    (K := fun y ↦ (en d f y - en d f a - (lam d f y - lam d f a) ^ 2 / (y - a)) / A +
      (lam d f y - lam d f a) ^ 2 / (A * (y - a) + B * (lam d f y - lam d f a)))
    ha hab hb (by simp) ?_
  intro x y hx hxy hy
  have h2 := ineq_two hA hB (sub_nonneg.2 hx)
    (sub_nonneg.2 (lam_mono dt hE ha hx (hxy.trans (hy.trans hb)))) (sub_nonneg.2 hxy)
    (sub_nonneg.2 (lam_mono dt hE (ha.trans hx) hxy (hy.trans hb)))
    (fun h ↦ by rw [sub_eq_zero.1 h, sub_self]) (fun h ↦ by rw [sub_eq_zero.1 h, sub_self])
  have h3 := sq_lam_div_le dt hE (ha.trans hx) hxy (hy.trans hb)
  have h4 := div_le_div_of_nonneg_right h3 hA.le
  have e1 : x - a + (y - x) = y - a := by ring
  have e2 : lam d f x - lam d f a + (lam d f y - lam d f x) = lam d f y - lam d f a := by ring
  rw [e1, e2] at h2
  simp only [sub_div, add_div] at h2 h4 ⊢
  linarith

include dt hE hA hB hτ hσ d0 h1 hg in
/-- The reparametrization keeps the length function. -/
theorem lam_comp {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    V (cd d g) 0 u = V (cd d f) 0 (τ u) := by
  have hs0 := sig_zero (d := d) (f := f) (A := A) (B := B) d0
  have hts := fun {t} ↦ tau_sig (t := t) d0 dt hE hA hB h1 hτ hσ
  have h0 : τ 0 = 0 := by simpa [hs0] using hts (t := 0) ⟨le_rfl, zero_le_one⟩
  apply le_antisymm
  · have := length_comp_le (d := d) f hg (tau_mono dt hE hA hB hτ hσ) (a := 0) (b := u) le_rfl hu.2
    rwa [h0] at this
  · have := length_comp_le (d := d) g (g := f) (τ := sig d f A B) (a := 0) (b := τ u)
      (fun t ht ↦ by rw [hg _ (sig_mem d0 dt hE hA hB h1 ht), hts ht])
      (fun x hx y hy hxy ↦ sig_mono dt hE hA hB hx.1 hxy hy.2) le_rfl (hτ u hu).2
    rwa [hs0, hσ u hu] at this

end Reparam

/-! ### Partitions of `[0, 1]` -/

section Sums

variable {t : ℕ → ℝ} {N : ℕ} (ht : StrictMono t) (ht0 : t 0 = 0) (htN : t N = 1)

include ht ht0 htN in
theorem part_mem {j : ℕ} (hj : j ≤ N) : t j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨ht0 ▸ ht.monotone j.zero_le, htN ▸ ht.monotone hj⟩

include dt in
theorem energy_sum_le (g : ℝ → X) {u : ℕ → ℝ} (hu : ∀ j < N, u j ≤ u (j + 1)) :
    V (ce d g) (u 0) (u N) ≤
      V (ce d g) (u 0) (u 0) + ∑ j ∈ Finset.range N, V (ce d g) (u j) (u (j + 1)) := by
  have key : ∀ n ≤ N, u 0 ≤ u n ∧ V (ce d g) (u 0) (u n) ≤
      V (ce d g) (u 0) (u 0) + ∑ j ∈ Finset.range n, V (ce d g) (u j) (u (j + 1)) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h3 := hu n (by omega)
      refine ⟨h1.trans h3, ?_⟩
      rw [← energy_add dt g h1 h3, Finset.sum_range_succ, ← add_assoc]
      gcongr
  exact (key N le_rfl).2

variable (d f) in
/-- lower bound for the energy of the reparametrized curve on a partition -/
def lowSum (t : ℕ → ℝ) (N : ℕ) (A B : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, (lam d f (t (j + 1)) - lam d f (t j)) ^ 2 /
    (A * (t (j + 1) - t j) + B * (lam d f (t (j + 1)) - lam d f (t j)))

variable (d f) in
/-- lower bound for the energy on a partition -/
def eSum (t : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, (lam d f (t (j + 1)) - lam d f (t j)) ^ 2 / (t (j + 1) - t j)

variable {A B : ℝ} {g : ℝ → X} {τ : ℝ → ℝ} (hA : 0 < A) (hB : 0 ≤ B)
  (h1 : A + B * lam d f 1 = 1)
  (hg : ∀ u ∈ Set.Icc (0 : ℝ) 1, g u = f (τ u))
  (hτ : ∀ u ∈ Set.Icc (0 : ℝ) 1, τ u ∈ Set.Icc (0 : ℝ) 1)
  (hσ : ∀ u ∈ Set.Icc (0 : ℝ) 1, sig d f A B (τ u) = u)

include dt hE hA hB hτ hσ d0 h1 hg ht ht0 htN in
theorem energy_reparam_upper :
    V (ce d g) 0 1 ≤ ENNReal.ofReal ((en d f 1 - eSum d f t N) / A + lowSum d f t N A B) := by
  have hm := fun {j} ↦ part_mem ht ht0 htN (j := j)
  have h := energy_sum_le dt g (N := N) (u := fun j ↦ sig d f A B (t j)) (fun j hj ↦
    sig_mono dt hE hA hB (hm hj.le).1 (ht.monotone j.le_succ) (hm hj).2)
  have hs1 : sig d f A B 1 = 1 := by simpa [sig] using h1
  simp only [ht0, htN, sig_zero d0, hs1, V_self (ce_self d0 g 0), zero_add] at h
  refine h.trans ?_
  refine (Finset.sum_le_sum fun j hj ↦ energy_comp_interval d0 dt hE hA hB h1 hg hτ hσ
    (hm (Finset.mem_range.1 hj).le).1 (ht.monotone j.le_succ) (hm (Finset.mem_range.1 hj)).2).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · apply ENNReal.ofReal_le_ofReal
    apply le_of_eq
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun j ↦ en d f (t j)), ht0, htN, en_zero d0, sub_zero]
    rfl
  · intro j hj
    have hj' := Finset.mem_range.1 hj
    have hjj : t j ≤ t (j + 1) := ht.monotone j.le_succ
    have h2 := sq_lam_div_le dt hE (hm hj'.le).1 hjj (hm hj').2
    have h3 := lam_mono dt hE (hm hj'.le).1 hjj (hm hj').2
    have h4 : 0 ≤ A * (t (j + 1) - t j) := mul_nonneg hA.le (sub_nonneg.2 hjj)
    have h5 : 0 ≤ B * (lam d f (t (j + 1)) - lam d f (t j)) := mul_nonneg hB (sub_nonneg.2 h3)
    exact add_nonneg (div_nonneg (sub_nonneg.2 h2) hA.le)
      (div_nonneg (sq_nonneg _) (add_nonneg h4 h5))

include dt hE hA hB hτ hσ d0 h1 hg ht ht0 htN in
theorem energy_reparam_lower : lowSum d f t N A B ≤ (V (ce d g) 0 1).toReal := by
  have hm := fun {j} ↦ part_mem ht ht0 htN (j := j)
  have hEg : V (ce d g) 0 1 ≠ ⊤ :=
    ne_top_of_le_ne_top hE (energy_reparam_le d0 dt hE hA hB h1 hg hτ hσ)
  have hs1 : sig d f A B 1 = 1 := by simpa [sig] using h1
  have hlam : ∀ {s}, s ∈ Set.Icc (0 : ℝ) 1 → lam d g (sig d f A B s) = lam d f s := by
    intro s hs
    rw [lam, lam_comp d0 dt hE hA hB h1 hg hτ hσ (sig_mem d0 dt hE hA hB h1 hs),
      tau_sig d0 dt hE hA hB h1 hτ hσ hs, lam]
  calc lowSum d f t N A B
      ≤ ∑ j ∈ Finset.range N, (en d g (sig d f A B (t (j + 1))) - en d g (sig d f A B (t j))) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj' := Finset.mem_range.1 hj
        have hjj : t j ≤ t (j + 1) := ht.monotone j.le_succ
        have := sq_lam_div_le dt hEg (sig_mem d0 dt hE hA hB h1 (hm hj'.le)).1
          (sig_mono dt hE hA hB (hm hj'.le).1 hjj (hm hj').2) (sig_mem d0 dt hE hA hB h1 (hm hj')).2
        rw [hlam (hm hj'.le), hlam (hm hj')] at this
        refine le_trans (le_of_eq ?_) this
        congr 1
        unfold sig
        ring
    _ = (V (ce d g) 0 1).toReal := by
        rw [Finset.sum_range_sub (fun j ↦ en d g (sig d f A B (t j))), ht0, htN, sig_zero d0, hs1,
          en_zero d0, sub_zero, en]

variable (d) in
/-- the sum of the distances over a partition -/
def dSum (f : ℝ → X) (t : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, (d (f (t j)) (f (t (j + 1)))).toReal

variable (d) in
/-- the energy sum of the distances over a partition -/
def dESum (f : ℝ → X) (t : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, (d (f (t j)) (f (t (j + 1)))).toReal ^ 2 / (t (j + 1) - t j)

include dt hE ht ht0 htN in
theorem toReal_dist_le {j : ℕ} (hj : j < N) :
    (d (f (t j)) (f (t (j + 1)))).toReal ≤ lam d f (t (j + 1)) - lam d f (t j) := by
  have hm := fun {j} ↦ part_mem ht ht0 htN (j := j)
  have hjj : t j ≤ t (j + 1) := ht.monotone j.le_succ
  exact ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 (lam_mono dt hE (hm hj.le).1 hjj (hm hj).2))
    (dist_le_lam dt hE (hm hj.le).1 hjj (hm hj).2)

include dt hE ht ht0 htN in
theorem dESum_le_eSum : dESum d f t N ≤ eSum d f t N := by
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have := ht j.lt_succ_self
  have h2 := toReal_dist_le dt hE ht ht0 htN (Finset.mem_range.1 hj)
  have h3 : 0 ≤ t (j + 1) - t j := by linarith
  gcongr

include dt hE ht ht0 htN d0 in
theorem eSum_le : eSum d f t N ≤ en d f 1 := by
  have hm := fun {j} ↦ part_mem ht ht0 htN (j := j)
  calc eSum d f t N ≤ ∑ j ∈ Finset.range N, (en d f (t (j + 1)) - en d f (t j)) :=
        Finset.sum_le_sum fun j hj ↦ sq_lam_div_le dt hE (hm (Finset.mem_range.1 hj).le).1
          (ht.monotone j.le_succ) (hm (Finset.mem_range.1 hj)).2
    _ = en d f 1 := by
        rw [Finset.sum_range_sub (fun j ↦ en d f (t j)), ht0, htN, en_zero d0, sub_zero]

include dt hE ht ht0 htN d0 in
/-- The length defect of a partition is controlled by its energy defect. -/
theorem length_defect : (lam d f 1 - dSum d f t N) ^ 2 ≤ en d f 1 - dESum d f t N := by
  have hw : ∀ j ∈ Finset.range N, 0 < t (j + 1) - t j := fun j _ ↦ sub_pos.2 (ht j.lt_succ_self)
  have e1 : lam d f 1 - dSum d f t N = ∑ j ∈ Finset.range N,
      ((lam d f (t (j + 1)) - lam d f (t j)) - (d (f (t j)) (f (t (j + 1)))).toReal) := by
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun j ↦ lam d f (t j)), ht0, htN,
      lam_zero d0, sub_zero, dSum]
  have e2 : ∑ j ∈ Finset.range N, (t (j + 1) - t j) = 1 := by
    rw [Finset.sum_range_sub t, ht0, htN, sub_zero]
  have h := Finset.sq_sum_div_le_sum_sq_div (Finset.range N)
    (fun j ↦ (lam d f (t (j + 1)) - lam d f (t j)) - (d (f (t j)) (f (t (j + 1)))).toReal) hw
  rw [e2, div_one, ← e1] at h
  refine h.trans (le_trans ?_ (sub_le_sub_right (eSum_le d0 dt hE ht ht0 htN) _))
  rw [eSum, dESum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have h2 := toReal_dist_le dt hE ht ht0 htN (Finset.mem_range.1 hj)
  have h3 := (hw j hj).le
  rw [← sub_div]
  gcongr
  nlinarith [ENNReal.toReal_nonneg (a := d (f (t j)) (f (t (j + 1))))]

end Sums

end Partition

namespace Partition

/-- A finite supremum of partition sums is approximated by a strict partition from `a` to `b`. -/
theorem exists_strict_approx {c : ℝ → ℝ → ℝ≥0∞} {a b : ℝ} (h0 : ∀ x, c x x = 0) (hab : a ≤ b)
    (hV : V c a b ≠ ⊤) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ (N : ℕ) (t : ℕ → ℝ), StrictMono t ∧ t 0 = a ∧ t N = b ∧
      V c a b ≤ ∑ j ∈ Finset.range N, c (t j) (t (j + 1)) + δ := by
  rcases eq_or_ne (V c a b) 0 with hz | hz
  · obtain ⟨N, t, ht, hta, htb, -⟩ := (chain_single (c := c) hab).exists_strict h0
    exact ⟨N, t, ht, hta, htb, by rw [hz]; exact zero_le⟩
  · obtain ⟨N, t, ht, hta, htb, hlt⟩ := exists_strict_of_lt_V h0 (ENNReal.sub_lt_self hV hz hδ)
    exact ⟨N, t, ht, hta, htb, tsub_le_iff_right.1 hlt.le⟩

/-- `t ↦ lam t` is continuous on `[0, 1]` for a curve of finite energy. -/
theorem continuousOn_lam {X : Type} {d : X → X → ℝ≥0∞} (dt : ∀ x y z, d x z ≤ d x y + d y z)
    {f : ℝ → X} (hE : V (ce d f) 0 1 ≠ ⊤) : ContinuousOn (lam d f) (Set.Icc 0 1) := by
  have key : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, a ≤ b →
      |lam d f b - lam d f a| ≤ √(en d f 1 * |b - a|) := by
    intro a ha b hb hab
    apply Real.abs_le_sqrt
    rw [abs_of_nonneg (sub_nonneg.2 hab)]
    refine (sq_lam_le dt hE ha.1 hab hb.2).trans ?_
    have h1 := energy_eq dt hE hb.1 hb.2 le_rfl
    have h2 : 0 ≤ (V (ce d f) b 1).toReal := ENNReal.toReal_nonneg
    have h3 : 0 ≤ en d f a := ENNReal.toReal_nonneg
    exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.2 hab)
  intro x hx
  have h0 : Filter.Tendsto (fun y ↦ √(en d f 1 * |y - x|)) (𝓝[Set.Icc 0 1] x) (𝓝 0) := by
    have : Continuous fun y ↦ √(en d f 1 * |y - x|) := by fun_prop
    simpa using (this.tendsto x).mono_left nhdsWithin_le_nhds
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_ h0)
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [Real.dist_eq]
  rcases le_total x y with h | h
  · exact key x hx y hy h
  · rw [abs_sub_comm, abs_sub_comm y x]; exact key y hy x hx h

end Partition

namespace FinslerMetric

open Partition

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

/-- The Finsler length of a loop: the supremum over partitions of `∑ d(γ tⱼ, γ tⱼ₊₁)`. -/
def length (γ : C(ParamCircle, M)) : ℝ≥0∞ :=
  ⨆ (N : ℕ) (t : ℕ → ℝ) (_ : StrictMono t) (_ : 0 ≤ t 0 ∧ t N ≤ 1),
    ∑ j ∈ Finset.range N, F.dist (γ (t j : ParamCircle)) (γ (t (j + 1) : ParamCircle))

/-! ### The Finsler distance as a distance function -/

theorem dist_axioms : (∀ x, F.dist x x = 0) ∧ (∀ x y, F.dist x y = F.dist y x) ∧
    ∀ x y z, F.dist x z ≤ F.dist x y + F.dist y z := by
  unfold dist
  let _ : ∀ z : M, ENorm (TangentSpace (𝓡 n) z) :=
    fun z ↦ ⟨fun v ↦ ENNReal.ofReal (F.norm z v)⟩
  have : ∀ z : M, ENormSMulClass ℝ (TangentSpace (𝓡 n) z) := fun z ↦ ⟨fun c v ↦ by
    change ENNReal.ofReal (F.norm z (c • v)) = ‖c‖ₑ * ENNReal.ofReal (F.norm z v)
    rw [F.homogeneous, ENNReal.ofReal_mul (abs_nonneg c), Real.enorm_eq_ofReal_abs]⟩
  exact ⟨fun _ ↦ Manifold.riemannianEDist_self, fun _ _ ↦ Manifold.riemannianEDist_comm,
    fun _ _ _ ↦ Manifold.riemannianEDist_triangle⟩

theorem dist_self' (x : M) : F.dist x x = 0 := F.dist_axioms.1 x

theorem dist_comm' (x y : M) : F.dist x y = F.dist y x := F.dist_axioms.2.1 x y

theorem dist_triangle' (x y z : M) : F.dist x z ≤ F.dist x y + F.dist y z :=
  F.dist_axioms.2.2 x y z

theorem continuous_dist' (hd : F.DistInducesTopology) :
    Continuous fun p : M × M ↦ F.dist p.1 p.2 := by
  let m : PseudoEMetricSpace M :=
    { edist := F.dist
      edist_self := F.dist_self'
      edist_comm := F.dist_comm'
      edist_triangle := F.dist_triangle' }
  have key : m.toUniformSpace.toTopologicalSpace = ‹TopologicalSpace M› := by
    refine TopologicalSpace.ext_nhds fun x ↦ Filter.ext fun U ↦ ?_
    rw [hd x U, (@Metric.nhds_basis_eball M x m).mem_iff]
    refine exists_congr fun r ↦ and_congr Iff.rfl ?_
    have : @Metric.eball M m.toWeakPseudoEMetricSpace.toEDist x r = {y | F.dist x y < r} := by
      ext y
      change F.dist y x < r ↔ F.dist x y < r
      rw [F.dist_comm']
    rw [this]
  have h : @Continuous (M × M) ℝ≥0∞ (@instTopologicalSpaceProd M M
      m.toUniformSpace.toTopologicalSpace m.toUniformSpace.toTopologicalSpace) _
      (fun p ↦ F.dist p.1 p.2) := @continuous_edist M m
  rw [key] at h
  exact h

/-! ### Loops as curves on `[0, 1]` -/

/-- A loop as a curve on the line. -/
def curve (γ : C(ParamCircle, M)) (t : ℝ) : M := γ (t : ParamCircle)

theorem energy_eq_V (γ : C(ParamCircle, M)) : F.energy γ = V (ce F.dist (curve γ)) 0 1 :=
  iSup_strict_eq_V (c := ce F.dist (curve γ)) (ce_self F.dist_self' (curve γ))

theorem length_eq_V (γ : C(ParamCircle, M)) : F.length γ = V (cd F.dist (curve γ)) 0 1 :=
  iSup_strict_eq_V (c := cd F.dist (curve γ)) (cd_self F.dist_self' (curve γ))

/-- length function of a loop -/
def ll (γ : F.LoopSpace) (t : ℝ) : ℝ := lam F.dist (curve γ.1) t

theorem finite_energy (γ : F.LoopSpace) : V (ce F.dist (curve γ.1)) 0 1 ≠ ⊤ := by
  rw [← F.energy_eq_V]; exact γ.2.ne

theorem continuous_pair : Continuous fun γ : F.LoopSpace ↦ (γ.1, F.energy γ.1) :=
  continuous_induced_dom

theorem continuous_val : Continuous fun γ : F.LoopSpace ↦ γ.1 :=
  continuous_fst.comp F.continuous_pair

theorem continuous_energy : Continuous fun γ : F.LoopSpace ↦ F.energy γ.1 :=
  continuous_snd.comp F.continuous_pair

theorem continuous_en : Continuous fun γ : F.LoopSpace ↦ en F.dist (curve γ.1) 1 := by
  have : (fun γ : F.LoopSpace ↦ en F.dist (curve γ.1) 1) = fun γ ↦ (F.energy γ.1).toReal := by
    funext γ; rw [en, F.energy_eq_V]
  rw [this, continuous_iff_continuousAt]
  intro γ
  exact (ENNReal.tendsto_toReal γ.2.ne).comp (F.continuous_energy.tendsto γ)

section Continuity

variable (hd : F.DistInducesTopology)

include hd in
theorem continuous_dist_loop (a b : ℝ) :
    Continuous fun γ : C(ParamCircle, M) ↦ F.dist (curve γ a) (curve γ b) :=
  (F.continuous_dist' hd).comp
    ((continuous_eval_const (a : ParamCircle)).prodMk (continuous_eval_const (b : ParamCircle)))

include hd in
theorem continuous_toReal_dist {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Continuous fun γ : F.LoopSpace ↦ (F.dist (curve γ.1 a) (curve γ.1 b)).toReal := by
  rw [continuous_iff_continuousAt]
  intro γ
  have : F.dist (curve γ.1 a) (curve γ.1 b) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (dist_le_lam F.dist_triangle' (F.finite_energy γ) ha hab hb)
  exact (ENNReal.tendsto_toReal this).comp
    (((F.continuous_dist_loop hd a b).comp F.continuous_val).tendsto γ)

include hd in
theorem lsc_ll {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (γ : F.LoopSpace) {y : ℝ}
    (hy : y < F.ll γ b - F.ll γ a) : ∀ᶠ γ' in 𝓝 γ, y < F.ll γ' b - F.ll γ' a := by
  have hdiff : ∀ γ' : F.LoopSpace,
      F.ll γ' b - F.ll γ' a = (V (cd F.dist (curve γ'.1)) a b).toReal := fun γ' ↦ by
    unfold ll
    rw [← length_eq F.dist_triangle' (F.finite_energy γ') ha hab hb, add_sub_cancel_left]
  have hfin := fun γ' : F.LoopSpace ↦ length_ne_top (F.finite_energy γ') ha hab hb
  simp only [hdiff] at hy ⊢
  rcases lt_or_ge y 0 with h0 | h0
  · exact .of_forall fun _ ↦ h0.trans_le ENNReal.toReal_nonneg
  have h1 := (ENNReal.ofReal_lt_iff_lt_toReal h0 (hfin γ)).2 hy
  obtain ⟨N, t, ht, hta, htb, hlt⟩ := exists_strict_of_lt_V (cd_self F.dist_self' _) h1
  have hc : Continuous fun γ' : F.LoopSpace ↦
      ∑ j ∈ Finset.range N, cd F.dist (curve γ'.1) (t j) (t (j + 1)) :=
    continuous_finsetSum _ fun j _ ↦ (F.continuous_dist_loop hd _ _).comp F.continuous_val
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hlt)] with γ' h
  refine (ENNReal.ofReal_lt_iff_lt_toReal h0 (hfin γ')).1 (h.trans_le ?_)
  have := (chain_of_monotone (c := cd F.dist (curve γ'.1)) ht.monotone N).le_V
  rwa [hta, htb] at this

/-- A strict partition of `[0, 1]` which almost realizes the energy. -/
theorem exists_partition (γ : F.LoopSpace) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (t : ℕ → ℝ), StrictMono t ∧ t 0 = 0 ∧ t N = 1 ∧
      en F.dist (curve γ.1) 1 ≤ dESum F.dist (curve γ.1) t N + δ := by
  obtain ⟨N, t, ht, h0, hN, h⟩ := exists_strict_approx (ce_self F.dist_self' (curve γ.1))
    zero_le_one (F.finite_energy γ) (δ := ENNReal.ofReal δ) (by simpa using hδ)
  refine ⟨N, t, ht, h0, hN, ?_⟩
  have hsum : ∑ j ∈ Finset.range N, ce F.dist (curve γ.1) (t j) (t (j + 1)) =
      ENNReal.ofReal (dESum F.dist (curve γ.1) t N) := by
    rw [dESum, ENNReal.ofReal_sum_of_nonneg fun j _ ↦
      div_nonneg (sq_nonneg _) (sub_nonneg.2 (ht.monotone j.le_succ))]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.1 hj
    have hfin : F.dist (curve γ.1 (t j)) (curve γ.1 (t (j + 1))) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (dist_le_lam F.dist_triangle' (F.finite_energy γ) (part_mem ht h0 hN hj'.le).1
          (ht.monotone j.le_succ) (part_mem ht h0 hN hj').2)
    rw [ENNReal.ofReal_div_of_pos (sub_pos.2 (ht j.lt_succ_self)),
      ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin, ce]
  have hnn : 0 ≤ dESum F.dist (curve γ.1) t N := Finset.sum_nonneg fun j _ ↦
    div_nonneg (sq_nonneg _) (sub_nonneg.2 (ht.monotone j.le_succ))
  rw [hsum, ← ENNReal.ofReal_add hnn hδ.le] at h
  exact ENNReal.toReal_le_of_le_ofReal (by linarith) h

include hd in
/-- The length is continuous on the loop space. -/
theorem continuous_ll_one : Continuous fun γ : F.LoopSpace ↦ F.ll γ 1 := by
  have hz : ∀ γ, F.ll γ 0 = 0 := fun γ ↦ lam_zero F.dist_self' _
  rw [continuous_iff_continuousAt]
  refine fun γ ↦ tendsto_order.2 ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · simpa [hz] using F.lsc_ll hd le_rfl zero_le_one le_rfl γ (y := y) (by simpa [hz] using hy)
  · set δ := (y - F.ll γ 1) / 2 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    obtain ⟨N, t, ht, h0, hN, h⟩ := F.exists_partition γ (δ := δ ^ 2 / 2) (by positivity)
    have hm := fun {j} ↦ part_mem ht h0 hN (j := j)
    have hc1 : Continuous fun γ' : F.LoopSpace ↦ dSum F.dist (curve γ'.1) t N :=
      continuous_finsetSum _ fun j hj ↦ F.continuous_toReal_dist hd
        (hm (Finset.mem_range.1 hj).le).1 (ht.monotone j.le_succ) (hm (Finset.mem_range.1 hj)).2
    have hc2 : Continuous fun γ' : F.LoopSpace ↦ dESum F.dist (curve γ'.1) t N :=
      continuous_finsetSum _ fun j hj ↦ ((F.continuous_toReal_dist hd
        (hm (Finset.mem_range.1 hj).le).1 (ht.monotone j.le_succ)
        (hm (Finset.mem_range.1 hj)).2).pow 2).div_const _
    have hle : dSum F.dist (curve γ.1) t N ≤ F.ll γ 1 := by
      have := Finset.sum_le_sum fun j hj ↦ toReal_dist_le F.dist_triangle' (F.finite_energy γ)
        ht h0 hN (Finset.mem_range.1 hj)
      rw [Finset.sum_range_sub (fun j ↦ lam F.dist (curve γ.1) (t j)), h0, hN,
        lam_zero F.dist_self', sub_zero] at this
      exact this
    have ev1 := hc1.continuousAt.eventually
      (gt_mem_nhds (show dSum F.dist (curve γ.1) t N < F.ll γ 1 + δ by linarith))
    have ev2 := (F.continuous_en.sub hc2).continuousAt.eventually
      (gt_mem_nhds (show en F.dist (curve γ.1) 1 - dESum F.dist (curve γ.1) t N < δ ^ 2 by
        have : 0 < δ ^ 2 := by positivity
        linarith))
    filter_upwards [ev1, ev2] with γ' h1 h2
    have h3 := length_defect F.dist_self' F.dist_triangle' (F.finite_energy γ') ht h0 hN
    have h4 := (abs_lt_of_sq_lt_sq (h3.trans_lt h2) hδ0.le)
    have h5 := (abs_lt.1 h4).2
    change lam F.dist (curve γ'.1) 1 < y
    linarith

include hd in
/-- The length up to time `t` is continuous on the loop space. -/
theorem continuous_ll {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Continuous fun γ : F.LoopSpace ↦ F.ll γ t := by
  have hz : ∀ γ, F.ll γ 0 = 0 := fun γ ↦ lam_zero F.dist_self' _
  rw [continuous_iff_continuousAt]
  refine fun γ ↦ tendsto_order.2 ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · simpa [hz] using F.lsc_ll hd le_rfl ht.1 ht.2 γ (y := y) (by simpa [hz] using hy)
  · set δ := (y - F.ll γ t) / 2 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    have ev1 := (F.continuous_ll_one hd).continuousAt.eventually
      (gt_mem_nhds (show F.ll γ 1 < F.ll γ 1 + δ by linarith))
    have ev2 := F.lsc_ll hd ht.1 ht.2 le_rfl γ (y := F.ll γ 1 - F.ll γ t - δ) (by linarith)
    filter_upwards [ev1, ev2] with γ' h1 h2
    linarith

include hd in
/-- The energy is lower semicontinuous for uniform convergence. -/
theorem lsc_energy : LowerSemicontinuous fun γ : C(ParamCircle, M) ↦ F.energy γ := by
  unfold energy
  refine lowerSemicontinuous_iSup fun N ↦ lowerSemicontinuous_iSup fun t ↦
    lowerSemicontinuous_iSup fun ht ↦ lowerSemicontinuous_iSup fun _ ↦
    Continuous.lowerSemicontinuous ?_
  refine continuous_finsetSum _ fun j _ ↦ ?_
  have h1 : ENNReal.ofReal (t (j + 1) - t j) ≠ 0 := by
    simpa using ht j.lt_succ_self
  exact (ENNReal.continuous_div_const _ h1).comp
    ((ENNReal.continuous_pow 2).comp (F.continuous_dist_loop hd (t j) (t (j + 1))))

end Continuity

/-! ### The change of parameter -/

section Change

variable (e : ℝ)

/-- first coefficient of the change of parameter -/
def cA (z : I × F.LoopSpace) : ℝ := 1 - z.1 * (F.ll z.2 1 / (e + F.ll z.2 1))

/-- second coefficient of the change of parameter -/
def cB (z : I × F.LoopSpace) : ℝ := z.1 / (e + F.ll z.2 1)

/-- the change of parameter `t ↦ (1 - s) t + s (e t + L(t)) / (e + L(1))` -/
def sg (z : I × F.LoopSpace) (t : ℝ) : ℝ :=
  sig F.dist (curve z.2.1) (F.cA e z) (F.cB e z) t

open Classical in
/-- the inverse change of parameter -/
def tau (z : I × F.LoopSpace) (u : ℝ) : ℝ :=
  if h : ∃ t ∈ Set.Icc (0 : ℝ) 1, F.sg e z t = u then h.choose else 0

variable {e} (he : 0 < e)

theorem ll_nonneg (γ : F.LoopSpace) (t : ℝ) : 0 ≤ F.ll γ t := lam_nonneg _ _

include he in
theorem cA_pos (z : I × F.LoopSpace) : 0 < F.cA e z := by
  have hL := F.ll_nonneg z.2 1
  have h1 : F.ll z.2 1 / (e + F.ll z.2 1) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have h2 : 0 ≤ F.ll z.2 1 / (e + F.ll z.2 1) := by positivity
  have h3 := z.1.2.1
  have h4 := z.1.2.2
  unfold cA
  nlinarith

include he in
theorem cB_nonneg (z : I × F.LoopSpace) : 0 ≤ F.cB e z :=
  div_nonneg z.1.2.1 (add_nonneg he.le (F.ll_nonneg z.2 1))

theorem cAB (z : I × F.LoopSpace) :
    F.cA e z + F.cB e z * lam F.dist (curve z.2.1) 1 = 1 := by
  change F.cA e z + F.cB e z * F.ll z.2 1 = 1
  unfold cA cB
  ring

theorem tau_spec (z : I × F.LoopSpace) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    F.tau e z u ∈ Set.Icc (0 : ℝ) 1 ∧ F.sg e z (F.tau e z u) = u := by
  have h : ∃ t ∈ Set.Icc (0 : ℝ) 1, F.sg e z t = u := by
    have hc : ContinuousOn (F.sg e z) (Set.Icc 0 1) :=
      (continuousOn_const.mul continuousOn_id).add
        (continuousOn_const.mul (continuousOn_lam F.dist_triangle' (F.finite_energy z.2)))
    have h0 : F.sg e z 0 = 0 := sig_zero F.dist_self'
    have h1 : F.sg e z 1 = 1 := by
      have := F.cAB (e := e) z
      unfold sg sig
      linarith
    have := intermediate_value_Icc zero_le_one hc
    rw [h0, h1] at this
    exact this hu
  rw [tau, dite_eq_left h]
  exact h.choose_spec

theorem tau_mem (z : I × F.LoopSpace) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    F.tau e z u ∈ Set.Icc (0 : ℝ) 1 := (F.tau_spec z hu).1

theorem sg_tau (z : I × F.LoopSpace) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    sig F.dist (curve z.2.1) (F.cA e z) (F.cB e z) (F.tau e z u) = u := (F.tau_spec z hu).2

include he in
theorem tau_sg (z : I × F.LoopSpace) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    F.tau e z (F.sg e z t) = t :=
  tau_sig F.dist_self' F.dist_triangle' (F.finite_energy z.2) (F.cA_pos he z) (F.cB_nonneg he z)
    (F.cAB z) (F.tau_mem z) (F.sg_tau z) ht

include he in
theorem tau_zero (z : I × F.LoopSpace) : F.tau e z 0 = 0 := by
  have h := F.tau_sg he z (t := 0) ⟨le_rfl, zero_le_one⟩
  rwa [show F.sg e z 0 = 0 from sig_zero F.dist_self'] at h

include he in
theorem tau_one (z : I × F.LoopSpace) : F.tau e z 1 = 1 := by
  have h := F.tau_sg he z (t := 1) ⟨zero_le_one, le_rfl⟩
  have h1 : F.sg e z 1 = 1 := by
    have := F.cAB (e := e) z
    unfold sg sig
    linarith
  rwa [h1] at h

variable (hd : F.DistInducesTopology)

include he hd in
theorem continuous_cA : Continuous (F.cA e) := by
  have h1 : Continuous fun z : I × F.LoopSpace ↦ F.ll z.2 1 :=
    (F.continuous_ll_one hd).comp continuous_snd
  have h2 : Continuous fun z : I × F.LoopSpace ↦ (z.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  exact continuous_const.sub (h2.mul (h1.div (continuous_const.add h1) fun z ↦
    (add_pos_of_pos_of_nonneg he (F.ll_nonneg z.2 1)).ne'))

include he hd in
theorem continuous_cB : Continuous (F.cB e) := by
  have h1 : Continuous fun z : I × F.LoopSpace ↦ F.ll z.2 1 :=
    (F.continuous_ll_one hd).comp continuous_snd
  have h2 : Continuous fun z : I × F.LoopSpace ↦ (z.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  exact h2.div (continuous_const.add h1) fun z ↦
    (add_pos_of_pos_of_nonneg he (F.ll_nonneg z.2 1)).ne'

include he hd in
theorem continuous_sg {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : Continuous fun z ↦ F.sg e z t :=
  ((F.continuous_cA he hd).mul continuous_const).add
    ((F.continuous_cB he hd).mul ((F.continuous_ll hd ht).comp continuous_snd))

include he hd in
/-- The inverse change of parameter is jointly continuous. -/
theorem continuous_tau :
    Continuous fun p : (I × F.LoopSpace) × I ↦ F.tau e p.1 (p.2 : ℝ) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨z, u⟩
  obtain ⟨hx, hsx⟩ := F.tau_spec z u.2
  set x := F.tau e z u with hxdef
  have hc : Continuous fun p : (I × F.LoopSpace) × I ↦
      |(p.2 : ℝ) - F.sg e p.1 x| / F.cA e p.1 :=
    (((continuous_subtype_val.comp continuous_snd).sub
      ((F.continuous_sg he hd hx).comp continuous_fst)).abs).div
      ((F.continuous_cA he hd).comp continuous_fst) fun p ↦ (F.cA_pos he p.1).ne'
  have h0 : Filter.Tendsto (fun p : (I × F.LoopSpace) × I ↦
      |(p.2 : ℝ) - F.sg e p.1 x| / F.cA e p.1) (𝓝 (z, u)) (𝓝 0) := by
    have := hc.tendsto (z, u)
    simpa [hsx] using this
  refine tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ ↦ dist_nonneg) (fun p ↦ ?_) h0)
  obtain ⟨hy, hsy⟩ := F.tau_spec p.1 p.2.2
  change |F.tau e p.1 p.2 - x| ≤ _
  rw [le_div_iff₀ (F.cA_pos he p.1)]
  have hsub := fun {a b : ℝ} ↦ sig_sub_le (a := a) (b := b) F.dist_triangle'
    (F.finite_energy p.1.2) (F.cB_nonneg he p.1) (A := F.cA e p.1)
  rcases le_total x (F.tau e p.1 p.2) with h | h
  · have h1 := hsub hx.1 h hy.2
    rw [abs_of_nonneg (sub_nonneg.2 h)]
    refine le_trans ?_ (le_abs_self _)
    unfold sg at hsy ⊢
    linarith
  · have h1 := hsub hy.1 h hx.2
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    refine le_trans ?_ (neg_le_abs _)
    unfold sg at hsy ⊢
    linarith

variable (e) in
/-- the inverse change of parameter as a map of the circle -/
def turn (p : (I × F.LoopSpace) × ParamCircle) : ParamCircle :=
  (F.tau e p.1 (AddCircle.equivIco 1 0 p.2 : ℝ) : ParamCircle)

include he in
theorem turn_coe (z : I × F.LoopSpace) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    F.turn e (z, (u : ParamCircle)) = (F.tau e z u : ParamCircle) := by
  unfold turn
  rcases hu.2.eq_or_lt with rfl | hlt
  · have h1 : ((1 : ℝ) : ParamCircle) = ((0 : ℝ) : ParamCircle) := by
      simp
    rw [h1, AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := 0) (x := 0) (by simp), F.tau_zero he,
      F.tau_one he, h1]
  · rw [AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := 0) (x := u) (by simp [hu.1, hlt])]

include he hd in
theorem continuous_turn : Continuous (F.turn e) := by
  let q : I → ParamCircle := fun u ↦ ((u : ℝ) : ParamCircle)
  have hq : Continuous q := (AddCircle.continuous_mk' 1).comp continuous_subtype_val
  have hqs : Function.Surjective q := by
    intro x
    have h := (AddCircle.equivIco (1 : ℝ) 0 x).2
    refine ⟨⟨(AddCircle.equivIco (1 : ℝ) 0 x : ℝ), h.1, by simpa using h.2.le⟩, ?_⟩
    exact AddCircle.coe_equivIco
  have hprop : IsProperMap (Prod.map (id : I × F.LoopSpace → I × F.LoopSpace) q) :=
    (Homeomorph.refl _).isProperMap.prodMap hq.isProperMap
  have hquot := hprop.isClosedMap.isQuotientMap hprop.continuous
    (Function.surjective_id.prodMap hqs)
  rw [hquot.continuous_iff]
  have : F.turn e ∘ Prod.map id q = fun p ↦ (F.tau e p.1 (p.2 : ℝ) : ParamCircle) := by
    funext p
    exact F.turn_coe he p.1 p.2.2
  rw [this]
  exact (AddCircle.continuous_mk' 1).comp (F.continuous_tau he hd)

/-- the reparametrized loop -/
def newLoop (z : I × F.LoopSpace) : C(ParamCircle, M) :=
  ⟨fun x ↦ z.2.1 (F.turn e (z, x)),
    z.2.1.continuous.comp ((F.continuous_turn he hd).comp (.prodMk_right z))⟩

theorem curve_newLoop (z : I × F.LoopSpace) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    curve (F.newLoop he hd z) u = curve z.2.1 (F.tau e z u) := by
  change z.2.1 (F.turn e (z, (u : ParamCircle))) = _
  rw [F.turn_coe he z hu]
  rfl

theorem continuous_newLoop : Continuous (F.newLoop he hd) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h1 : Continuous fun p : (I × F.LoopSpace) × ParamCircle ↦ (p.1.2.1, F.turn e p) :=
    (F.continuous_val.comp (continuous_snd.comp continuous_fst)).prodMk (F.continuous_turn he hd)
  exact ContinuousEval.continuous_eval.comp h1

theorem energy_newLoop_le (z : I × F.LoopSpace) :
    F.energy (F.newLoop he hd z) ≤ F.energy z.2.1 := by
  rw [F.energy_eq_V, F.energy_eq_V]
  exact energy_reparam_le F.dist_self' F.dist_triangle' (F.finite_energy z.2) (F.cA_pos he z)
    (F.cB_nonneg he z) (F.cAB z) (F.curve_newLoop he hd z) (F.tau_mem z) (F.sg_tau z)

theorem length_newLoop (z : I × F.LoopSpace) :
    F.length (F.newLoop he hd z) = F.length z.2.1 := by
  have h := lam_comp F.dist_self' F.dist_triangle' (F.finite_energy z.2) (F.cA_pos he z)
    (F.cB_nonneg he z) (F.cAB z) (F.curve_newLoop he hd z) (F.tau_mem z) (F.sg_tau z)
    (u := 1) ⟨zero_le_one, le_rfl⟩
  rw [F.length_eq_V, F.length_eq_V, h, F.tau_one he]

/-- The energy of the reparametrized loop depends continuously on the loop and the parameter. -/
theorem continuous_energy_newLoop : Continuous fun z ↦ F.energy (F.newLoop he hd z) := by
  rw [continuous_iff_continuousAt]
  refine fun z ↦ tendsto_order.2 ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · exact (F.continuous_newLoop he hd).continuousAt.eventually (F.lsc_energy hd _ y hy)
  obtain ⟨r, hr0, hr1, hr2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hy
  have hfin : F.energy (F.newLoop he hd z) ≠ ⊤ := hy.ne_top
  have hlt : (F.energy (F.newLoop he hd z)).toReal < r := by
    rwa [ENNReal.lt_ofReal_iff_toReal_lt hfin] at hr1
  have hA := F.cA_pos he z
  set δ := (r - (F.energy (F.newLoop he hd z)).toReal) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨N, t, ht, h0, hN, h⟩ := F.exists_partition z.2 (δ := F.cA e z * δ) (by positivity)
  have hm := fun {j} ↦ part_mem ht h0 hN (j := j)
  have hlow := energy_reparam_lower F.dist_self' F.dist_triangle' (F.finite_energy z.2) ht h0 hN
    hA (F.cB_nonneg he z) (F.cAB z) (F.curve_newLoop he hd z) (F.tau_mem z) (F.sg_tau z)
  rw [← F.energy_eq_V] at hlow
  have hdE := dESum_le_eSum F.dist_triangle' (F.finite_energy z.2) ht h0 hN
  -- the upper bound attached to the partition, a continuous function
  have hll : ∀ j ≤ N, Continuous fun w : I × F.LoopSpace ↦ lam F.dist (curve w.2.1) (t j) :=
    fun j hj ↦ (F.continuous_ll hd (hm hj)).comp continuous_snd
  have hcE : Continuous fun w : I × F.LoopSpace ↦ eSum F.dist (curve w.2.1) t N :=
    continuous_finsetSum _ fun j hj ↦
      (((hll _ (Finset.mem_range.1 hj)).sub (hll _ (Finset.mem_range.1 hj).le)).pow 2).div_const _
  have hcL : Continuous fun w : I × F.LoopSpace ↦
      lowSum F.dist (curve w.2.1) t N (F.cA e w) (F.cB e w) := by
    refine continuous_finsetSum _ fun j hj ↦ ?_
    have hj' := Finset.mem_range.1 hj
    have hdif := (hll _ hj').sub (hll _ hj'.le)
    refine (hdif.pow 2).div (((F.continuous_cA he hd).mul continuous_const).add
      ((F.continuous_cB he hd).mul hdif)) fun w ↦ ?_
    have h1 := mul_pos (F.cA_pos he w) (sub_pos.2 (ht j.lt_succ_self))
    have h2 := mul_nonneg (F.cB_nonneg he w) (sub_nonneg.2 (lam_mono F.dist_triangle'
      (F.finite_energy w.2) (hm hj'.le).1 (ht.monotone j.le_succ) (hm hj').2))
    exact (add_pos_of_pos_of_nonneg h1 h2).ne'
  have hcU : Continuous fun w : I × F.LoopSpace ↦
      (en F.dist (curve w.2.1) 1 - eSum F.dist (curve w.2.1) t N) / F.cA e w +
        lowSum F.dist (curve w.2.1) t N (F.cA e w) (F.cB e w) :=
    (((F.continuous_en.comp continuous_snd).sub hcE).div (F.continuous_cA he hd)
      fun w ↦ (F.cA_pos he w).ne').add hcL
  have hval : (en F.dist (curve z.2.1) 1 - eSum F.dist (curve z.2.1) t N) / F.cA e z +
      lowSum F.dist (curve z.2.1) t N (F.cA e z) (F.cB e z) < r := by
    have h1 : (en F.dist (curve z.2.1) 1 - eSum F.dist (curve z.2.1) t N) / F.cA e z ≤ δ := by
      rw [div_le_iff₀ hA]; linarith
    linarith
  filter_upwards [hcU.continuousAt.eventually (gt_mem_nhds hval)] with w hw
  have hup := energy_reparam_upper F.dist_self' F.dist_triangle' (F.finite_energy w.2) ht h0 hN
    (F.cA_pos he w) (F.cB_nonneg he w) (F.cAB w) (F.curve_newLoop he hd w) (F.tau_mem w)
    (F.sg_tau w)
  rw [← F.energy_eq_V] at hup
  exact (hup.trans (ENNReal.ofReal_le_ofReal hw.le)).trans_lt hr2

/-- The deformation of the free loop space. -/
def reparam : C(I × F.LoopSpace, F.LoopSpace) where
  toFun z := ⟨F.newLoop he hd z, (F.energy_newLoop_le he hd z).trans_lt z.2.2⟩
  continuous_toFun := continuous_induced_rng.2
    ((F.continuous_newLoop he hd).prodMk (F.continuous_energy_newLoop he hd))

theorem reparam_zero (γ : F.LoopSpace) : F.reparam he hd (0, γ) = γ := by
  apply Subtype.ext
  ext x
  change γ.1 (F.turn e ((0, γ), x)) = γ.1 x
  congr 1
  have hx := (AddCircle.equivIco (1 : ℝ) 0 x).2
  have hx' : (AddCircle.equivIco (1 : ℝ) 0 x : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hx.1, by simpa using hx.2.le⟩
  have h := F.sg_tau (e := e) (0, γ) _ hx'
  simp only [sig, cA, cB, Set.Icc.coe_zero, zero_mul, sub_zero, one_mul, zero_div, add_zero] at h
  unfold turn
  rw [h]
  exact AddCircle.coe_equivIco

theorem energy_reparam_one (γ : F.LoopSpace) :
    F.energy (F.reparam he hd (1, γ)).1 ≤ (F.length γ.1 + ENNReal.ofReal e) ^ 2 := by
  have hL := F.ll_nonneg γ 1
  have hB : F.cB e (1, γ) = 1 / (e + F.ll γ 1) := by simp [cB]
  have hB' : 0 < F.cB e (1, γ) := by rw [hB]; positivity
  have h := energy_reparam_le_div F.dist_self' F.dist_triangle' (F.finite_energy γ)
    (F.cA_pos he (1, γ)) (F.cB_nonneg he (1, γ)) (F.cAB (1, γ)) (F.curve_newLoop he hd (1, γ))
    (F.tau_mem (1, γ)) (F.sg_tau (1, γ)) hB'
  have hlen : F.length γ.1 = ENNReal.ofReal (F.ll γ 1) := by
    rw [F.length_eq_V, ll, lam, ENNReal.ofReal_toReal
      (length_ne_top (F.finite_energy γ) le_rfl zero_le_one le_rfl)]
  change F.energy (F.newLoop he hd (1, γ)) ≤ _
  rw [F.energy_eq_V, hlen, ← ENNReal.ofReal_add hL he.le, ← ENNReal.ofReal_pow (by positivity)]
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  change F.ll γ 1 / F.cB e (1, γ) ≤ _
  rw [hB, div_div_eq_mul_div, div_one]
  nlinarith

end Change

/-- First step in the proof of Lemma 4.1: for `η > 0` there is a deformation of the free loop
space which never increases the energy, keeps the length, fixes the constant loops, and ends with
energy at most `(length + η)²`. -/
theorem exists_reparametrization [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (hd : F.DistInducesTopology) {η : ℝ≥0∞} (hη : 0 < η) (hη' : η < ⊤) :
    ∃ Φ : C(I × F.LoopSpace, F.LoopSpace),
      (∀ γ, Φ (0, γ) = γ) ∧
      (∀ s γ, F.energy (Φ (s, γ)).1 ≤ F.energy γ.1) ∧
      (∀ s γ, F.length (Φ (s, γ)).1 = F.length γ.1) ∧
      (∀ γ, F.energy (Φ (1, γ)).1 ≤ (F.length γ.1 + η) ^ 2) ∧
      (∀ s, ∀ γ ∈ F.constantLoops, Φ (s, γ) = γ) := by
  have he : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hη'.ne
  refine ⟨F.reparam he hd, F.reparam_zero he hd, fun s γ ↦ F.energy_newLoop_le he hd (s, γ),
    fun s γ ↦ F.length_newLoop he hd (s, γ), fun γ ↦ ?_, ?_⟩
  · have h := F.energy_reparam_one he hd γ
    rwa [ENNReal.ofReal_toReal hη'.ne] at h
  · rintro s γ ⟨x, hx⟩
    apply Subtype.ext
    ext u
    exact (hx _).trans (hx u).symm

end FinslerMetric

end RecipLen
