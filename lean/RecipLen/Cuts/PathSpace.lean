-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Reparam
public import RecipLen.Cuts.Relative

/-!
The space of paths of finite energy on `[0, 1]`, its topology (uniform convergence together with
convergence of the energy), and two operations which are continuous in this topology: affine
segments, possibly run backwards, and concatenation at the time `1/2`.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace RecipLen.Partition

variable {c c' : ℝ → ℝ → ℝ≥0∞}

/-- Comparison of partition sums under an increasing change of parameter. -/
theorem V_le_mono {κ : ℝ≥0∞} {α : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hα : ∀ x y, s ≤ x → x ≤ y → y ≤ t → α x ≤ α y)
    (h : ∀ x y, s ≤ x → x ≤ y → y ≤ t → c x y ≤ κ * c' (α x) (α y)) :
    V c s t ≤ κ * V c' (α s) (α t) := by
  refine V_le (W := fun y ↦ κ * V c' (α s) (α y)) fun x y hx hxy hy ↦ ?_
  refine (add_le_add_right (h x y hx hxy hy) _).trans ?_
  rw [← mul_add]
  gcongr
  exact (add_le_add_right (le_V (hα x y hx hxy hy)) _).trans
    (V_add_le (hα s x le_rfl hx (hxy.trans hy)) (hα x y hx hxy hy))

/-- Comparison of partition sums under a decreasing change of parameter. -/
theorem V_le_anti {κ : ℝ≥0∞} {α : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hα : ∀ x y, s ≤ x → x ≤ y → y ≤ t → α y ≤ α x)
    (h : ∀ x y, s ≤ x → x ≤ y → y ≤ t → c x y ≤ κ * c' (α y) (α x)) :
    V c s t ≤ κ * V c' (α t) (α s) := by
  refine V_le (W := fun y ↦ κ * V c' (α y) (α s)) fun x y hx hxy hy ↦ ?_
  refine (add_le_add_right (h x y hx hxy hy) _).trans ?_
  rw [← mul_add, add_comm]
  gcongr
  exact (add_le_add_left (le_V (hα x y hx hxy hy)) _).trans
    (V_add_le (hα x y hx hxy hy) (hα s x le_rfl hx (hxy.trans hy)))

end RecipLen.Partition

namespace RecipLen.FinslerMetric

open Partition Cuts

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

/-- A path as a curve on the line, constant outside `[0, 1]`. -/
def ext (c : C(Iv, M)) (t : ℝ) : M := c (Set.projIcc 0 1 zero_le_one t)

theorem ext_of_mem (c : C(Iv, M)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : ext c t = c ⟨t, ht⟩ := by
  rw [ext, Set.projIcc_of_mem _ ht]

/-- The energy of a path. -/
def pathE (c : C(Iv, M)) : ℝ≥0∞ := V (ce F.dist (ext c)) 0 1

/-- The length of a path. -/
def pL (c : C(Iv, M)) : ℝ≥0∞ := V (cd F.dist (ext c)) 0 1

/-- The paths of finite energy. -/
def PathSp : Type := {c : C(Iv, M) // F.pathE c < ⊤}

instance : TopologicalSpace F.PathSp :=
  TopologicalSpace.induced (fun c : F.PathSp ↦ (c.1, F.pathE c.1)) inferInstance

theorem continuous_pathPair : Continuous fun c : F.PathSp ↦ (c.1, F.pathE c.1) :=
  continuous_induced_dom

theorem continuous_pathVal : Continuous fun c : F.PathSp ↦ c.1 :=
  continuous_fst.comp F.continuous_pathPair

theorem continuous_pathE : Continuous fun c : F.PathSp ↦ F.pathE c.1 :=
  continuous_snd.comp F.continuous_pathPair

variable {F} {X : Type} [TopologicalSpace X]

theorem continuous_toPathSp {f : X → F.PathSp} (h1 : Continuous fun x ↦ (f x).1)
    (h2 : Continuous fun x ↦ F.pathE (f x).1) : Continuous f :=
  continuous_induced_rng.2 (h1.prodMk h2)

variable (hd : F.DistInducesTopology)

include hd in
/-- The energy between two times is lower semicontinuous in the path and in the times. -/
theorem lsc_energy_between {c : X → C(Iv, M)} (hc : Continuous c) {a b : X → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hab : ∀ x, a x ≤ b x) (x₀ : X) {y : ℝ≥0∞}
    (hy : y < V (ce F.dist (ext (c x₀))) (a x₀) (b x₀)) :
    ∀ᶠ x in 𝓝 x₀, y < V (ce F.dist (ext (c x))) (a x) (b x) := by
  rcases (hab x₀).eq_or_lt with h | h
  · rw [← h, V_self (ce_self F.dist_self' _ _)] at hy
    exact absurd hy not_lt_zero
  obtain ⟨N, t, ht, hta, htb, hlt⟩ := exists_strict_of_lt_V (ce_self F.dist_self' _) hy
  set L := b x₀ - a x₀ with hL
  have hL0 : 0 < L := sub_pos.2 h
  let τ : ℕ → ℝ := fun j ↦ (t j - a x₀) / L
  have hτ : Monotone τ := fun i j hij ↦ by
    have := ht.monotone hij
    change (t i - a x₀) / L ≤ (t j - a x₀) / L
    gcongr
  have hτs : ∀ j, τ j < τ (j + 1) := fun j ↦ by
    have := ht j.lt_succ_self
    change (t j - a x₀) / L < (t (j + 1) - a x₀) / L
    gcongr
  let u : ℕ → X → ℝ := fun j x ↦ a x + τ j * (b x - a x)
  have hu : ∀ j, Continuous (u j) := fun j ↦ ha.add (continuous_const.mul (hb.sub ha))
  have hu0 : ∀ j, u j x₀ = t j := fun j ↦ by
    change a x₀ + (t j - a x₀) / L * L = t j
    rw [div_mul_cancel₀ _ hL0.ne']; ring
  have hext : ∀ j, Continuous fun x ↦ ext (c x) (u j x) := fun j ↦
    hc.eval (continuous_projIcc.comp (hu j))
  have hsum : Filter.Tendsto (fun x ↦ ∑ j ∈ Finset.range N,
      ce F.dist (ext (c x)) (u j x) (u (j + 1) x)) (𝓝 x₀)
      (𝓝 (∑ j ∈ Finset.range N, ce F.dist (ext (c x₀)) (t j) (t (j + 1)))) := by
    refine tendsto_finsetSum _ fun j _ ↦ ?_
    have h1 : Filter.Tendsto (fun x ↦ F.dist (ext (c x) (u j x)) (ext (c x) (u (j + 1) x)) ^ 2)
        (𝓝 x₀) (𝓝 (F.dist (ext (c x₀) (t j)) (ext (c x₀) (t (j + 1))) ^ 2)) := by
      have := ((ENNReal.continuous_pow 2).comp ((F.continuous_dist' hd).comp
        ((hext j).prodMk (hext (j + 1))))).tendsto x₀
      simpa only [Function.comp_def, hu0] using this
    have h2 : Filter.Tendsto (fun x ↦ ENNReal.ofReal (u (j + 1) x - u j x)) (𝓝 x₀)
        (𝓝 (ENNReal.ofReal (t (j + 1) - t j))) := by
      have := (ENNReal.continuous_ofReal.comp ((hu (j + 1)).sub (hu j))).tendsto x₀
      rw [show t (j + 1) - t j = u (j + 1) x₀ - u j x₀ by rw [hu0, hu0]]
      exact this
    exact ENNReal.Tendsto.div h1 (.inr (by simpa using ht j.lt_succ_self)) h2
      (.inl ENNReal.ofReal_ne_top)
  filter_upwards [hsum.eventually (lt_mem_nhds hlt)] with x hx
  refine hx.trans_le ?_
  have hmono : Monotone fun j ↦ u j x := fun i j hij ↦ by
    have h1 := hτ hij
    have h2 := sub_nonneg.2 (hab x)
    change a x + τ i * (b x - a x) ≤ a x + τ j * (b x - a x)
    gcongr
  have h3 := (chain_of_monotone (c := ce F.dist (ext (c x))) hmono N).le_V
  have e0 : u 0 x = a x := by
    change a x + (t 0 - a x₀) / L * (b x - a x) = a x
    rw [hta]; simp
  have eN : u N x = b x := by
    change a x + (t N - a x₀) / L * (b x - a x) = b x
    rw [htb, div_self hL0.ne']; ring
  rwa [e0, eN] at h3

/-- The energy up to a time, as a real number. -/
def ee (F : FinslerMetric n M) (c : F.PathSp) (t : ℝ) : ℝ := en F.dist (ext c.1) t

/-- The length up to a time, as a real number. -/
def le' (F : FinslerMetric n M) (c : F.PathSp) (t : ℝ) : ℝ := lam F.dist (ext c.1) t

theorem fin (c : F.PathSp) : V (ce F.dist (ext c.1)) 0 1 ≠ ⊤ := c.2.ne

include hd in
/-- **The energy up to a time depends continuously on the path and the time.** -/
theorem continuous_ee {c : X → F.PathSp} (hc : Continuous c) {a : X → Iv} (ha : Continuous a) :
    Continuous fun x ↦ F.ee (c x) (a x) := by
  have hc1 : Continuous fun x ↦ (c x).1 := F.continuous_pathVal.comp hc
  have ha1 : Continuous fun x ↦ (a x : ℝ) := continuous_subtype_val.comp ha
  have hS : Continuous fun x ↦ F.ee (c x) 1 := by
    rw [continuous_iff_continuousAt]
    exact fun x ↦ (ENNReal.tendsto_toReal (c x).2.ne).comp
      ((F.continuous_pathE.comp hc).tendsto x)
  have hg : ∀ x, F.ee (c x) 1 - F.ee (c x) (a x) =
      (V (ce F.dist (ext (c x).1)) (a x) 1).toReal := fun x ↦ by
    unfold ee
    rw [← energy_eq F.dist_triangle' (fin (c x)) (a x).2.1 (a x).2.2 le_rfl, add_sub_cancel_left]
  have lsc : ∀ {a b : X → ℝ}, Continuous a → Continuous b → (∀ x, 0 ≤ a x) → (∀ x, a x ≤ b x) →
      (∀ x, b x ≤ 1) → ∀ x₀ (y : ℝ), y < (V (ce F.dist (ext (c x₀).1)) (a x₀) (b x₀)).toReal →
      ∀ᶠ x in 𝓝 x₀, y < (V (ce F.dist (ext (c x).1)) (a x) (b x)).toReal := by
    intro a b ha hb h0 hab h1 x₀ y hy
    have hfin := fun x ↦ energy_ne_top (fin (c x)) (h0 x) (hab x) (h1 x)
    rcases lt_or_ge y 0 with hy0 | hy0
    · exact .of_forall fun _ ↦ hy0.trans_le ENNReal.toReal_nonneg
    filter_upwards [lsc_energy_between hd hc1 ha hb hab x₀
      ((ENNReal.ofReal_lt_iff_lt_toReal hy0 (hfin x₀)).2 hy)] with x hx
    exact (ENNReal.ofReal_lt_iff_lt_toReal hy0 (hfin x)).1 hx
  rw [continuous_iff_continuousAt]
  refine fun x₀ ↦ tendsto_order.2 ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · exact lsc continuous_const ha1 (fun _ ↦ le_rfl) (fun x ↦ (a x).2.1) (fun x ↦ (a x).2.2) x₀ y hy
  · set δ := (y - F.ee (c x₀) (a x₀)) / 2 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    have ev1 := hS.continuousAt.eventually
      (gt_mem_nhds (show F.ee (c x₀) 1 < F.ee (c x₀) 1 + δ by linarith))
    have ev2 := lsc ha1 continuous_const (fun x ↦ (a x).2.1) (fun x ↦ (a x).2.2)
      (fun _ ↦ le_rfl) x₀ (F.ee (c x₀) 1 - F.ee (c x₀) (a x₀) - δ) (by rw [← hg]; linarith)
    filter_upwards [ev1, ev2] with x h1 h2
    rw [← hg] at h2
    linarith

/-! ### Segments -/

/-- The point `(1 - u) a + u b`. -/
def aff (a b u : Iv) : Iv :=
  ⟨(1 - u) * a + u * b, by
    have := a.2.1; have := b.2.1; have := u.2.1; have := u.2.2
    have h : 0 ≤ 1 - (u : ℝ) := by linarith
    positivity, by
    have ha := a.2.2; have hb := b.2.2; have h1 := u.2.1; have h2 := u.2.2
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 ha), mul_nonneg h1 (sub_nonneg.2 hb)]⟩

theorem continuous_aff : Continuous fun p : Iv × Iv × Iv ↦ aff p.1 p.2.1 p.2.2 := by
  unfold aff
  fun_prop

/-- The segment of a curve from the time `a` to the time `b`, on `[0, 1]`. -/
def segC (c : C(Iv, M)) (a b : Iv) : C(Iv, M) :=
  ⟨fun u ↦ c (aff a b u), c.continuous.comp (continuous_aff.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id)))⟩

theorem ext_segC (c : C(Iv, M)) (a b : Iv) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ext (segC c a b) u = ext c ((1 - u) * a + u * b) := by
  rw [ext_of_mem _ hu]; exact (ext_of_mem c (aff a b ⟨u, hu⟩).2).symm

section Scale

variable (c : C(Iv, M)) (a b : Iv)

theorem pL_segC_of_le (hab : a ≤ b) : F.pL (segC c a b) = V (cd F.dist (ext c)) a b := by
  have hab' : (a : ℝ) ≤ b := hab
  have hseg : ∀ u ∈ Set.Icc (0 : ℝ) 1, ext (segC c a b) u = ext c ((1 - u) * a + u * b) :=
    fun u hu ↦ ext_segC c a b hu
  apply le_antisymm
  · have := V_le_mono (c := cd F.dist (ext (segC c a b))) (c' := cd F.dist (ext c)) (κ := 1)
      (α := fun u ↦ (1 - u) * a + u * b) zero_le_one (fun x y _ hxy _ ↦ by
        change (1 - x) * (a : ℝ) + x * b ≤ (1 - y) * a + y * b; nlinarith)
      (fun x y hx hxy hy ↦ by
        rw [one_mul, cd, cd, hseg x ⟨hx, hxy.trans hy⟩, hseg y ⟨hx.trans hxy, hy⟩])
    simpa [pL] using this
  · rcases hab'.eq_or_lt with h | h
    · rw [h, V_self (cd_self F.dist_self' _ _)]; exact zero_le
    have h0 : 0 < (b : ℝ) - a := sub_pos.2 h
    have := V_le_mono (c := cd F.dist (ext c)) (c' := cd F.dist (ext (segC c a b))) (κ := 1)
      (α := fun t ↦ (t - a) / (b - a)) hab' (fun x y _ hxy _ ↦ by
        change (x - (a : ℝ)) / (b - a) ≤ (y - a) / (b - a); gcongr)
      (fun x y hx hxy hy ↦ by
        have m1 : (x - (a : ℝ)) / (b - a) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith) h0.le, by rw [div_le_one h0]; linarith⟩
        have m2 : (y - (a : ℝ)) / (b - a) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith) h0.le, by rw [div_le_one h0]; linarith⟩
        rw [one_mul, cd, cd, hseg _ m1, hseg _ m2]
        apply le_of_eq
        congr 2 <;> field_simp <;> ring)
    simpa [pL, div_self h0.ne'] using this

theorem pE_segC_of_le (hab : a ≤ b) :
    F.pathE (segC c a b) = ENNReal.ofReal (b - a) * V (ce F.dist (ext c)) a b := by
  have hab' : (a : ℝ) ≤ b := hab
  have hseg : ∀ u ∈ Set.Icc (0 : ℝ) 1, ext (segC c a b) u = ext c ((1 - u) * a + u * b) :=
    fun u hu ↦ ext_segC c a b hu
  rcases hab'.eq_or_lt with h | h
  · have h0 : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → ce F.dist (ext (segC c a b)) x y = 0 := by
      intro x y hx hxy hy
      rw [ce, hseg x ⟨hx, hxy.trans hy⟩, hseg y ⟨hx.trans hxy, hy⟩, ← h]
      have e : ∀ u : ℝ, (1 - u) * (a : ℝ) + u * a = a := fun u ↦ by ring
      rw [e, e, F.dist_self']; simp
    rw [← h, sub_self, ENNReal.ofReal_zero, zero_mul]
    refine le_antisymm (V_le (W := fun _ ↦ 0) fun x y hx hxy hy ↦ ?_) zero_le
    rw [h0 x y hx hxy hy, add_zero]
  have h0 : 0 < (b : ℝ) - a := sub_pos.2 h
  have hs : ∀ (A : ℝ≥0∞) (r : ℝ), 0 ≤ r → A / ENNReal.ofReal r =
      ENNReal.ofReal (b - a) * (A / ENNReal.ofReal ((b - a) * r)) := fun A r _ ↦ by
    have e1 : ENNReal.ofReal ((b : ℝ) - a) ≠ 0 := by simpa using h
    rw [ENNReal.ofReal_mul h0.le, ← mul_div_assoc,
      ENNReal.mul_div_mul_left _ _ e1 ENNReal.ofReal_ne_top]
  apply le_antisymm
  · have := V_le_mono (c := ce F.dist (ext (segC c a b))) (c' := ce F.dist (ext c))
      (κ := ENNReal.ofReal (b - a))
      (α := fun u ↦ (1 - u) * a + u * b) zero_le_one (fun x y _ hxy _ ↦ by
        change (1 - x) * (a : ℝ) + x * b ≤ (1 - y) * a + y * b; nlinarith)
      (fun x y hx hxy hy ↦ by
        rw [ce, ce, hseg x ⟨hx, hxy.trans hy⟩, hseg y ⟨hx.trans hxy, hy⟩,
          hs _ _ (sub_nonneg.2 hxy)]
        apply le_of_eq
        congr 3
        ring)
    simpa [pathE] using this
  · have := V_le_mono (c := ce F.dist (ext c)) (c' := ce F.dist (ext (segC c a b)))
      (κ := (ENNReal.ofReal (b - a))⁻¹)
      (α := fun t ↦ (t - a) / (b - a)) hab' (fun x y _ hxy _ ↦ by
        change (x - (a : ℝ)) / (b - a) ≤ (y - a) / (b - a); gcongr)
      (fun x y hx hxy hy ↦ by
        have m1 : (x - (a : ℝ)) / (b - a) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith) h0.le, by rw [div_le_one h0]; linarith⟩
        have m2 : (y - (a : ℝ)) / (b - a) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith) h0.le, by rw [div_le_one h0]; linarith⟩
        rw [ce, ce, hseg _ m1, hseg _ m2, hs _ ((y - (a : ℝ)) / (b - a) - (x - a) / (b - a))
          (sub_nonneg.2 (by gcongr)), ← mul_assoc,
          ENNReal.inv_mul_cancel (by simpa using h) ENNReal.ofReal_ne_top, one_mul]
        apply le_of_eq
        congr 4 <;> field_simp <;> ring)
    simp only [sub_self, zero_div, div_self h0.ne'] at this
    calc ENNReal.ofReal (b - a) * V (ce F.dist (ext c)) a b
        ≤ ENNReal.ofReal (b - a) * ((ENNReal.ofReal (b - a))⁻¹ * F.pathE (segC c a b)) := by
          gcongr; exact this
      _ = F.pathE (segC c a b) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (by simpa using h) ENNReal.ofReal_ne_top, one_mul]

/-- The reversed path has the same energy and length. -/
theorem reverse_le (g f : C(Iv, M)) (hg : ∀ u : Iv, g u = f (unitInterval.symm u)) :
    F.pathE g ≤ F.pathE f ∧ F.pL g ≤ F.pL f := by
  have hgf : ∀ u ∈ Set.Icc (0 : ℝ) 1, ext g u = ext f (1 - u) := fun u hu ↦ by
    rw [ext_of_mem _ hu, hg]; exact (ext_of_mem f (unitInterval.symm ⟨u, hu⟩).2).symm
  constructor
  · have := V_le_anti (c := ce F.dist (ext g)) (c' := ce F.dist (ext f)) (κ := 1)
      (α := fun u ↦ 1 - u) zero_le_one (fun x y _ hxy _ ↦ by
        change 1 - y ≤ 1 - x; linarith)
      (fun x y hx hxy hy ↦ by
        rw [one_mul, ce, ce, hgf x ⟨hx, hxy.trans hy⟩, hgf y ⟨hx.trans hxy, hy⟩, F.dist_comm']
        apply le_of_eq
        congr 2; ring)
    simpa [pathE] using this
  · have := V_le_anti (c := cd F.dist (ext g)) (c' := cd F.dist (ext f)) (κ := 1)
      (α := fun u ↦ 1 - u) zero_le_one (fun x y _ hxy _ ↦ by
        change 1 - y ≤ 1 - x; linarith)
      (fun x y hx hxy hy ↦ by
        rw [one_mul, cd, cd, hgf x ⟨hx, hxy.trans hy⟩, hgf y ⟨hx.trans hxy, hy⟩, F.dist_comm'])
    simpa [pL] using this

theorem reverse_eq (g f : C(Iv, M)) (hg : ∀ u : Iv, g u = f (unitInterval.symm u)) :
    F.pathE g = F.pathE f ∧ F.pL g = F.pL f := by
  have h1 := reverse_le (F := F) g f hg
  have h2 := reverse_le (F := F) f g (fun u ↦ by rw [hg, unitInterval.symm_symm])
  exact ⟨le_antisymm h1.1 h2.1, le_antisymm h1.2 h2.2⟩

theorem segC_symm (u : Iv) : segC c a b u = segC c b a (unitInterval.symm u) := by
  change c _ = c _
  congr 1
  apply Subtype.ext
  change (1 - (u : ℝ)) * a + u * b = (1 - (1 - (u : ℝ))) * b + (1 - u) * a
  ring

end Scale

/-- The energy of a segment. -/
theorem pE_segC (c : F.PathSp) (a b : Iv) :
    F.pathE (segC c.1 a b) = ENNReal.ofReal (|(b : ℝ) - a| * |F.ee c b - F.ee c a|) := by
  have key : ∀ a b : Iv, a ≤ b →
      F.pathE (segC c.1 a b) = ENNReal.ofReal (|(b : ℝ) - a| * |F.ee c b - F.ee c a|) := by
    intro a b hab
    have hab' : (a : ℝ) ≤ b := hab
    have h1 := energy_eq_ofReal F.dist_triangle' (fin c) a.2.1 hab' b.2.2
    have h2 : 0 ≤ F.ee c b - F.ee c a := by
      have := energy_eq F.dist_triangle' (fin c) a.2.1 hab' b.2.2
      unfold ee
      rw [← this, add_sub_cancel_left]; exact ENNReal.toReal_nonneg
    rw [pE_segC_of_le c.1 a b hab, h1, abs_of_nonneg (sub_nonneg.2 hab'), abs_of_nonneg h2,
      ENNReal.ofReal_mul (sub_nonneg.2 hab')]
    rfl
  rcases le_total a b with h | h
  · exact key a b h
  · rw [(reverse_eq _ _ (segC_symm c.1 a b)).1, key b a h, abs_sub_comm (a : ℝ),
      abs_sub_comm (F.ee c a)]

theorem le'_mono (c : F.PathSp) {a b : Iv} (h : a ≤ b) : F.le' c a ≤ F.le' c b :=
  lam_mono F.dist_triangle' (fin c) a.2.1 h b.2.2

/-- The length of a segment. -/
theorem pL_segC (c : F.PathSp) (a b : Iv) :
    F.pL (segC c.1 a b) = ENNReal.ofReal |F.le' c b - F.le' c a| := by
  have key : ∀ a b : Iv, a ≤ b →
      F.pL (segC c.1 a b) = ENNReal.ofReal |F.le' c b - F.le' c a| := by
    intro a b hab
    rw [pL_segC_of_le c.1 a b hab, length_eq_ofReal F.dist_triangle' (fin c) a.2.1 hab b.2.2,
      abs_of_nonneg (sub_nonneg.2 (le'_mono c hab))]
    rfl
  rcases le_total a b with h | h
  · exact key a b h
  · rw [(reverse_eq _ _ (segC_symm c.1 a b)).2, key b a h, abs_sub_comm (F.le' c a)]

/-- The segment of a path from the time `a` to the time `b`. -/
def pathSeg (c : F.PathSp) (a b : Iv) : F.PathSp :=
  ⟨segC c.1 a b, by rw [pE_segC]; exact ENNReal.ofReal_lt_top⟩

include hd in
theorem continuous_seg {c : X → F.PathSp} (hc : Continuous c) {a b : X → Iv} (ha : Continuous a)
    (hb : Continuous b) : Continuous fun x ↦ pathSeg (c x) (a x) (b x) := by
  refine continuous_toPathSp ?_ ?_
  · apply ContinuousMap.continuous_of_continuous_uncurry
    have h1 : Continuous fun p : X × Iv ↦ (c p.1).1 (aff (a p.1) (b p.1) p.2) :=
      ((F.continuous_pathVal.comp hc).comp continuous_fst).eval (continuous_aff.comp
        ((ha.comp continuous_fst).prodMk ((hb.comp continuous_fst).prodMk continuous_snd)))
    exact h1
  · have h1 : ∀ x, F.pathE (pathSeg (c x) (a x) (b x)).1 = _ := fun x ↦ pE_segC (c x) (a x) (b x)
    simp only [h1]
    exact ENNReal.continuous_ofReal.comp
      (((continuous_subtype_val.comp hb).sub (continuous_subtype_val.comp ha)).abs.mul
        ((continuous_ee hd hc hb).sub (continuous_ee hd hc ha)).abs)

/-! ### Concatenation -/

/-- The time `2 u`, cut off at `1`. -/
def dbl (u : Iv) : Iv := Set.projIcc 0 1 zero_le_one (2 * (u : ℝ))

/-- The time `2 u - 1`, cut off at `0`. -/
def dbl' (u : Iv) : Iv := Set.projIcc 0 1 zero_le_one (2 * (u : ℝ) - 1)

theorem continuous_dbl : Continuous dbl := continuous_projIcc.comp (by fun_prop)

theorem continuous_dbl' : Continuous dbl' := continuous_projIcc.comp (by fun_prop)

theorem dbl_coe {u : Iv} (h : (u : ℝ) ≤ 1 / 2) : (dbl u : ℝ) = 2 * u := by
  rw [dbl, Set.projIcc_of_mem _ (show 2 * (u : ℝ) ∈ Set.Icc (0 : ℝ) 1 from
    ⟨by linarith [u.2.1], by linarith⟩)]

theorem dbl'_coe {u : Iv} (h : 1 / 2 ≤ (u : ℝ)) : (dbl' u : ℝ) = 2 * u - 1 := by
  rw [dbl', Set.projIcc_of_mem _ (show 2 * (u : ℝ) - 1 ∈ Set.Icc (0 : ℝ) 1 from
    ⟨by linarith, by linarith [u.2.2]⟩)]

theorem dbl_half {u : Iv} (h : (u : ℝ) = 1 / 2) : dbl u = 1 ∧ dbl' u = 0 := by
  constructor <;> apply Subtype.ext
  · rw [dbl_coe h.le, h]; norm_num
  · rw [dbl'_coe h.ge, h]; norm_num

open Classical in
/-- The value of the concatenation. -/
def concFun (c c' : C(Iv, M)) (u : Iv) : M := if (u : ℝ) ≤ 1 / 2 then c (dbl u) else c' (dbl' u)

theorem continuous_concFun {c c' : X → C(Iv, M)} (hc : Continuous c) (hc' : Continuous c')
    (h : ∀ x, c x 1 = c' x 0) : Continuous fun p : X × Iv ↦ concFun (c p.1) (c' p.1) p.2 := by
  classical
  refine Continuous.if_le ((hc.comp continuous_fst).eval (continuous_dbl.comp continuous_snd))
    ((hc'.comp continuous_fst).eval (continuous_dbl'.comp continuous_snd))
    (continuous_subtype_val.comp continuous_snd) continuous_const fun p hp ↦ ?_
  change c p.1 (dbl p.2) = c' p.1 (dbl' p.2)
  rw [(dbl_half hp).1, (dbl_half hp).2, h]

/-- The concatenation of two curves. -/
def concC (c c' : C(Iv, M)) (h : c 1 = c' 0) : C(Iv, M) :=
  ⟨concFun c c', (continuous_concFun (X := Unit) (c := fun _ ↦ c) (c' := fun _ ↦ c')
    continuous_const continuous_const fun _ ↦ h).comp (Continuous.prodMk_right ())⟩

theorem concC_left (c c' : C(Iv, M)) (h : c 1 = c' 0) {u : Iv} (hu : (u : ℝ) ≤ 1 / 2) :
    concC c c' h u = c (dbl u) := by
  change concFun c c' u = _
  rw [concFun, if_pos hu]

theorem concC_right (c c' : C(Iv, M)) (h : c 1 = c' 0) {u : Iv} (hu : 1 / 2 ≤ (u : ℝ)) :
    concC c c' h u = c' (dbl' u) := by
  change concFun c c' u = _
  rcases hu.eq_or_lt with e | e
  · rw [concFun, if_pos e.ge, (dbl_half e.symm).1, (dbl_half e.symm).2, h]
  · rw [concFun, if_neg (not_le.2 e)]

/-- The point `1/2`. -/
def half : Iv := ⟨1 / 2, by norm_num, by norm_num⟩

theorem segC_conc_left (c c' : C(Iv, M)) (h : c 1 = c' 0) : segC (concC c c' h) 0 half = c := by
  ext u
  change concC c c' h (aff 0 half u) = c u
  have e : (aff 0 half u : ℝ) = u / 2 := by
    change (1 - (u : ℝ)) * 0 + u * (1 / 2) = _; ring
  have h1 : (aff 0 half u : ℝ) ≤ 1 / 2 := by rw [e]; linarith [u.2.2]
  rw [concC_left _ _ _ h1]
  congr 1
  apply Subtype.ext
  rw [dbl_coe h1, e]; ring

theorem segC_conc_right (c c' : C(Iv, M)) (h : c 1 = c' 0) : segC (concC c c' h) half 1 = c' := by
  ext u
  change concC c c' h (aff half 1 u) = c' u
  have e : (aff half 1 u : ℝ) = (1 + u) / 2 := by
    change (1 - (u : ℝ)) * (1 / 2) + u * 1 = _; ring
  have h1 : 1 / 2 ≤ (aff half 1 u : ℝ) := by rw [e]; linarith [u.2.1]
  rw [concC_right _ _ _ h1]
  congr 1
  apply Subtype.ext
  rw [dbl'_coe h1, e]; ring

theorem pE_concC (c c' : C(Iv, M)) (h : c 1 = c' 0) :
    F.pathE (concC c c' h) = 2 * F.pathE c + 2 * F.pathE c' := by
  have h1 := pE_segC_of_le (F := F) (concC c c' h) 0 half (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have h2 := pE_segC_of_le (F := F) (concC c c' h) half 1 (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  rw [segC_conc_left] at h1
  rw [segC_conc_right] at h2
  have e2 : (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 1 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have a1 : ((half : Iv) : ℝ) - ((0 : Iv) : ℝ) = 1 / 2 := by change (1 / 2 : ℝ) - 0 = _; norm_num
  have a2 : ((1 : Iv) : ℝ) - ((half : Iv) : ℝ) = 1 / 2 := by change (1 : ℝ) - 1 / 2 = _; norm_num
  rw [h1, h2, a1, a2, ← mul_assoc, ← mul_assoc, e2, one_mul, one_mul]
  exact (energy_add F.dist_triangle' _ (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) ≤ 1 by norm_num)).symm

theorem pL_concC (c c' : C(Iv, M)) (h : c 1 = c' 0) :
    F.pL (concC c c' h) = F.pL c + F.pL c' := by
  have h1 := pL_segC_of_le (F := F) (concC c c' h) 0 half (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have h2 := pL_segC_of_le (F := F) (concC c c' h) half 1 (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  rw [segC_conc_left] at h1
  rw [segC_conc_right] at h2
  rw [h1, h2]
  exact (length_add F.dist_triangle' _ (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) ≤ 1 by norm_num)).symm

/-- The concatenation of two paths. -/
def conc (c c' : F.PathSp) (h : c.1 1 = c'.1 0) : F.PathSp :=
  ⟨concC c.1 c'.1 h, by
    rw [pE_concC]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by simp) c.2, ENNReal.mul_lt_top (by simp) c'.2⟩⟩

theorem continuous_conc {c c' : X → F.PathSp} (hc : Continuous c) (hc' : Continuous c')
    (h : ∀ x, (c x).1 1 = (c' x).1 0) : Continuous fun x ↦ conc (c x) (c' x) (h x) := by
  refine continuous_toPathSp ?_ ?_
  · apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_concFun (F.continuous_pathVal.comp hc) (F.continuous_pathVal.comp hc') h
  · have h1 : ∀ x, F.pathE (conc (c x) (c' x) (h x)).1 = _ := fun x ↦ pE_concC _ _ (h x)
    simp only [h1]
    exact ((ENNReal.continuous_const_mul (by simp)).comp (F.continuous_pathE.comp hc)).add
      ((ENNReal.continuous_const_mul (by simp)).comp (F.continuous_pathE.comp hc'))

/-- The real length of a path. -/
def rL (c : F.PathSp) : ℝ := (F.pL c.1).toReal

theorem pL_ne_top (c : F.PathSp) : F.pL c.1 ≠ ⊤ := length_ne_top (fin c) le_rfl zero_le_one le_rfl

theorem rL_conc (c c' : F.PathSp) (h : c.1 1 = c'.1 0) : rL (conc c c' h) = rL c + rL c' := by
  change (F.pL (concC c.1 c'.1 h)).toReal = _
  rw [pL_concC, ENNReal.toReal_add (pL_ne_top c) (pL_ne_top c')]; rfl

theorem rL_seg (c : F.PathSp) (a b : Iv) : rL (pathSeg c a b) = |F.le' c b - F.le' c a| := by
  change (F.pL (segC c.1 a b)).toReal = _
  rw [pL_segC, ENNReal.toReal_ofReal (abs_nonneg _)]

theorem rL_eq (c : F.PathSp) : rL c = F.le' c 1 := rfl

theorem le'_zero (c : F.PathSp) : F.le' c 0 = 0 := lam_zero F.dist_self' _

end RecipLen.FinslerMetric
