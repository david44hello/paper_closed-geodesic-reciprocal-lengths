-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Cuts.BasedLoops
public import RecipLen.Cuts.Augment

/-!
The geometric data of the two cuts for the based loops of a Finsler manifold: the loops
`γ|[0,s] # [γ(s), η(h)] # η|[h,1]` and `η|[0,h] # [η(h), γ(s)] # γ|[s,1]`, built from segments,
concatenations and short geodesics.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace RecipLen.FinslerMetric

open Partition Cuts

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- Short geodesics: for points at distance less than `ρ` a path from the first to the second whose
length is the distance, and which depends continuously on the end points in the topology of the
space of paths, also across the diagonal; the reversed path belongs to the reversed pair. -/
structure ShortChords (F : FinslerMetric n M) where
  ρ : ℝ
  ρ_pos : 0 < ρ
  chord : ∀ p : {p : M × M // F.dist p.1 p.2 < ENNReal.ofReal ρ}, F.PathSp
  cont : Continuous chord
  source : ∀ p, (chord p).1 0 = p.1.1
  target : ∀ p, (chord p).1 1 = p.1.2
  len : ∀ p, F.pL (chord p).1 = F.dist p.1.1 p.1.2
  const : ∀ p, p.1.1 = p.1.2 → ∀ u, (chord p).1 u = p.1.1
  symm : ∀ p q, p.1.1 = q.1.2 → p.1.2 = q.1.1 → ∀ u, (chord p).1 u = (chord q).1 (unitInterval.symm u)

/-- [Bao-Chern-Shen, An Introduction to Riemann-Finsler Geometry, Chapter 6; Goel, Section 3, an
earlier paper of the same author]: on
a closed manifold with a reversible Finsler metric there are short geodesics. -/
def ShortGeodesicsExist : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] (F : FinslerMetric n M),
    F.DistInducesTopology → Nonempty (ShortChords F)

variable {F : FinslerMetric n M} (hd : F.DistInducesTopology) (sg : ShortChords F)

namespace ShortChords

/-- The short geodesic from `x` to `y`. -/
def ch (x y : M) (h : F.dist x y < ENNReal.ofReal sg.ρ) : F.PathSp := sg.chord ⟨(x, y), h⟩

@[simp] theorem ch_zero (x y : M) (h) : (sg.ch x y h).1 0 = x := sg.source _

@[simp] theorem ch_one (x y : M) (h) : (sg.ch x y h).1 1 = y := sg.target _

theorem ch_congr {x y x' y' : M} (hx : x = x') (hy : y = y') (h) (h') :
    sg.ch x y h = sg.ch x' y' h' := by subst hx; subst hy; rfl

theorem rL_ch (x y : M) (h) : rL (sg.ch x y h) ≤ sg.ρ := by
  change (F.pL (sg.chord _).1).toReal ≤ _
  rw [sg.len]
  exact ENNReal.toReal_le_of_le_ofReal sg.ρ_pos.le h.le

theorem continuous_ch {X : Type} [TopologicalSpace X] {x y : X → M} (hx : Continuous x)
    (hy : Continuous y) (h : ∀ a, F.dist (x a) (y a) < ENNReal.ofReal sg.ρ) :
    Continuous fun a ↦ sg.ch (x a) (y a) (h a) :=
  sg.cont.comp ((hx.prodMk hy).subtype_mk _)

theorem dist_symm {x y : M} (h : F.dist x y < ENNReal.ofReal sg.ρ) :
    F.dist y x < ENNReal.ofReal sg.ρ := by rwa [F.dist_comm']

end ShortChords

/-- The pairs of points joined by a short geodesic. -/
def closePairs : Set (M × M) := {p | F.dist p.1 p.2 < ENNReal.ofReal sg.ρ}

include hd in
theorem closePairs_mem : closePairs sg ∈ 𝓝ˢ (Set.diagonal M) := by
  have h1 : IsOpen (closePairs sg) := isOpen_lt (F.continuous_dist' hd) continuous_const
  refine h1.mem_nhdsSet.2 ?_
  rintro ⟨x, y⟩ h
  obtain rfl : x = y := h
  change F.dist x x < _
  rw [F.dist_self']; simpa using sg.ρ_pos

section Loops

variable {o : M}

/-- Evaluation of a loop. -/
def evL (o : M) : C(F.Bl o × Iv, M) :=
  ⟨fun x ↦ (toPathSp x.1).1 x.2, (F.continuous_pathVal.comp (continuous_toP.comp continuous_fst)).eval
    continuous_snd⟩

theorem evL_apply (γ : F.Bl o) (s : Iv) : evL o (γ, s) = (toPathSp γ).1 s := rfl

/-- Concatenation of loops, as a path. -/
def muP (γ η : F.Bl o) : F.PathSp := conc (toPathSp γ) (toPathSp η) ((toP_one γ).trans (toP_zero η).symm)

@[simp] theorem muP_zero (γ η : F.Bl o) : (muP γ η).1 0 = o :=
  (conc_zero _ _ _).trans (toP_zero γ)

@[simp] theorem muP_one (γ η : F.Bl o) : (muP γ η).1 1 = o := (conc_one _ _ _).trans (toP_one η)

/-- Concatenation of loops. -/
def muL (o : M) : C(F.Bl o × F.Bl o, F.Bl o) :=
  ⟨fun p ↦ ofP (muP p.1 p.2) (muP_zero _ _) (muP_one _ _),
    continuous_ofP (continuous_conc (continuous_toP.comp continuous_fst)
      (continuous_toP.comp continuous_snd) fun p ↦ (toP_one p.1).trans (toP_zero p.2).symm) _ _⟩

theorem toP_muL (γ η : F.Bl o) : toPathSp (muL o (γ, η)) = muP γ η :=
  toP_ofP (muP γ η) (muP_zero γ η) (muP_one γ η)

theorem bL_muL (p : F.Bl o × F.Bl o) : bL (muL o p) = bL p.1 + bL p.2 := by
  have h : bL (muL o p) = rL (muP p.1 p.2) :=
    bL_ofP (muP p.1 p.2) (muP_zero _ _) (muP_one _ _)
  rw [h, muP, rL_conc, rL_toP, rL_toP]; rfl

/-- The constant loop. -/
def oneL (F : FinslerMetric n M) (o : M) : F.Bl o :=
  ofP (cst F o) (cst_apply o 0) (cst_apply o 1)

@[simp] theorem toP_oneL : toPathSp (oneL F o) = cst F o := toP_ofP _ _ _

theorem bL_oneL : bL (oneL F o) = 0 := by
  have h := rL_seg (cst F o) 0 0
  rw [seg_self, sub_self, abs_zero] at h
  rw [oneL, bL_ofP]
  exact h

/-- The time `s / 2`. -/
def hlf (s : Iv) : Iv := ⟨(s : ℝ) / 2, by linarith [s.2.1], by linarith [s.2.2]⟩

theorem continuous_hlf : Continuous hlf := by unfold hlf; fun_prop

/-- The loop `γ`, run through up to the time `s / 2` in the first half of the time. -/
def phiP (g : F.Bl o) (s : Iv) : F.PathSp :=
  conc (pathSeg (toPathSp g) 0 (hlf s)) (pathSeg (toPathSp g) (hlf s) 1) (by rw [seg_one, seg_zero])

theorem phiP_zero (g : F.Bl o) (s : Iv) : (phiP g s).1 0 = o :=
  (conc_zero _ _ _).trans ((seg_zero _ _ _).trans (toP_zero g))

theorem phiP_one (g : F.Bl o) (s : Iv) : (phiP g s).1 1 = o :=
  (conc_one _ _ _).trans ((seg_one _ _ _).trans (toP_one g))

include hd in
/-- The homotopy which removes the constant initial piece of `one # γ`. -/
theorem exists_unit_homotopy : ∃ Φ : C(F.Bl o × Iv, F.Bl o),
    (∀ g, Φ (g, 0) = muL o (oneL F o, g)) ∧ (∀ g, Φ (g, 1) = g) ∧ ∀ g s, bL (Φ (g, s)) ≤ bL g := by
  have hc1 : Continuous fun x : F.Bl o × Iv ↦ toPathSp x.1 := continuous_toP.comp continuous_fst
  have hc2 : Continuous fun x : F.Bl o × Iv ↦ hlf x.2 := continuous_hlf.comp continuous_snd
  refine ⟨⟨fun x ↦ ofP (phiP x.1 x.2) (phiP_zero _ _) (phiP_one _ _), continuous_ofP (continuous_conc (continuous_seg hd hc1 continuous_const hc2)
      (continuous_seg hd hc1 hc2 continuous_const) _) _ _⟩, fun g ↦ ?_, fun g ↦ ?_, fun g s ↦ ?_⟩
  · have e : hlf 0 = 0 := Subtype.ext (by change (0 : ℝ) / 2 = 0; norm_num)
    apply toP_injective
    refine ((toP_ofP (phiP g 0) (phiP_zero _ _) (phiP_one _ _)).trans ?_).trans (toP_muL _ _).symm
    refine conc_congr ?_ ?_ _ _
    · change pathSeg (toPathSp g) 0 (hlf 0) = _
      rw [e, seg_self, toP_zero, toP_oneL]
    · change pathSeg (toPathSp g) (hlf 0) 1 = _
      rw [e, seg_full]
  · apply toP_injective
    refine (toP_ofP (phiP g 1) (phiP_zero _ _) (phiP_one _ _)).trans ?_
    refine (conc_seg (toPathSp g) 0 (hlf 1) 1 ?_ (by simp)).trans (seg_full _)
    change (1 : ℝ) / 2 = (0 + 1) / 2; norm_num
  · have h1 : (0 : Iv) ≤ hlf s := (hlf s).2.1
    have h2 : hlf s ≤ 1 := (hlf s).2.2
    refine (bL_ofP (phiP g s) (phiP_zero _ _) (phiP_one _ _)).trans_le ?_
    rw [phiP, rL_conc]
    change rL (pathSeg (toPathSp g) 0 (hlf s)) + rL (pathSeg (toPathSp g) (hlf s) 1) ≤ _
    rw [rL_seg_of_le _ h1, rL_seg_of_le _ h2, bL, ← rL_toP, rL_eq]
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one, le'_zero]
    apply le_of_eq; ring

variable (V₀ : Set (M × M)) (hV : V₀ ⊆ closePairs sg)

/-! The two loops, as functions of `((η, h), (γ, s))`. -/

variable (o) in
/-- The evaluation pair `(γ(s), η(h))`. -/
def eD : C((F.Bl o × Iv) × (F.Bl o × Iv), M × M) :=
  ((evL o).comp ContinuousMap.snd).prodMk ((evL o).comp ContinuousMap.fst)

/-- The tested loop, as a path. -/
def pathA (γ η : F.Bl o) (s h : Iv) (hc : F.dist ((toPathSp γ).1 s) ((toPathSp η).1 h) < ENNReal.ofReal sg.ρ) :
    F.PathSp :=
  conc (conc (pathSeg (toPathSp γ) 0 s) (sg.ch _ _ hc) (by simp)) (pathSeg (toPathSp η) h 1) (by simp)

/-- The retained loop before the change of parameter, as a path. -/
def pathK (γ η : F.Bl o) (s h : Iv) (hc : F.dist ((toPathSp γ).1 s) ((toPathSp η).1 h) < ENNReal.ofReal sg.ρ) :
    F.PathSp :=
  conc (conc (pathSeg (toPathSp η) 0 h) (sg.ch _ _ (sg.dist_symm hc)) (by simp)) (pathSeg (toPathSp γ) s 1) (by simp)

/-- A path with four affine pieces cut out of a path. -/
def four (c : F.PathSp) (p₀ p₁ p₂ p₃ p₄ : Iv) : F.PathSp :=
  conc (conc (pathSeg c p₀ p₁) (pathSeg c p₁ p₂) (by simp)) (conc (pathSeg c p₂ p₃) (pathSeg c p₃ p₄) (by simp))
    (by simp)

/-- The time `x / 8`, for `x` at most `8`. -/
def eig (x : ℕ) (h : x ≤ 8) : Iv := ⟨(x : ℝ) / 8, by positivity, by
  have : (x : ℝ) ≤ 8 := by exact_mod_cast h
  linarith⟩

theorem four_zero (c : F.PathSp) (p₀ p₁ p₂ p₃ p₄ : Iv) : (four c p₀ p₁ p₂ p₃ p₄).1 0 = c.1 p₀ := by
  simp [four]

theorem four_one (c : F.PathSp) (p₀ p₁ p₂ p₃ p₄ : Iv) : (four c p₀ p₁ p₂ p₃ p₄).1 1 = c.1 p₄ := by
  simp [four]

include hd in
theorem continuous_four {X : Type} [TopologicalSpace X] {c : X → F.PathSp} (hc : Continuous c)
    {p₀ p₁ p₂ p₃ p₄ : X → Iv} (h₀ : Continuous p₀) (h₁ : Continuous p₁) (h₂ : Continuous p₂)
    (h₃ : Continuous p₃) (h₄ : Continuous p₄) :
    Continuous fun x ↦ four (c x) (p₀ x) (p₁ x) (p₂ x) (p₃ x) (p₄ x) :=
  continuous_conc (continuous_conc (continuous_seg hd hc h₀ h₁) (continuous_seg hd hc h₁ h₂) _)
    (continuous_conc (continuous_seg hd hc h₂ h₃) (continuous_seg hd hc h₃ h₄) _) _

theorem rL_four (c : F.PathSp) {p₁ p₂ p₃ : Iv} (h1 : p₁ ≤ p₂) (h2 : p₂ ≤ p₃) :
    rL (four c 0 p₁ p₂ p₃ 1) = rL c := by
  rw [four, rL_conc, rL_conc, rL_conc, rL_seg_of_le _ p₁.2.1, rL_seg_of_le _ h1,
    rL_seg_of_le _ h2, rL_seg_of_le _ p₃.2.2, rL_eq]
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one, le'_zero]
  ring

/-- The three middle times of the change of parameter which moves the bracket. -/
def n₁ (l : Iv) : Iv := aff (eig 2 (by norm_num)) (eig 1 (by norm_num)) l
def n₂ (l : Iv) : Iv := aff (eig 4 (by norm_num)) (eig 2 (by norm_num)) l
def n₃ (l : Iv) : Iv := aff (eig 6 (by norm_num)) (eig 4 (by norm_num)) l

theorem continuous_n₁ : Continuous n₁ :=
  continuous_aff.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
theorem continuous_n₂ : Continuous n₂ :=
  continuous_aff.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
theorem continuous_n₃ : Continuous n₃ :=
  continuous_aff.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))

theorem n₁_le (l : Iv) : n₁ l ≤ n₂ l := by
  change (1 - (l : ℝ)) * ((2 : ℕ) / 8) + l * ((1 : ℕ) / 8) ≤
    (1 - (l : ℝ)) * ((4 : ℕ) / 8) + l * ((2 : ℕ) / 8)
  push_cast; linarith [l.2.1, l.2.2]

theorem n₂_le (l : Iv) : n₂ l ≤ n₃ l := by
  change (1 - (l : ℝ)) * ((4 : ℕ) / 8) + l * ((2 : ℕ) / 8) ≤
    (1 - (l : ℝ)) * ((6 : ℕ) / 8) + l * ((4 : ℕ) / 8)
  push_cast; linarith [l.2.1, l.2.2]

/-- At the start the change of parameter is the identity. -/
theorem four_start (c : F.PathSp) : four c 0 (n₁ 0) (n₂ 0) (n₃ 0) 1 = c := by
  have e1 : n₁ 0 = eig 2 (by norm_num) := aff_zero _ _
  have e2 : n₂ 0 = eig 4 (by norm_num) := aff_zero _ _
  have e3 : n₃ 0 = eig 6 (by norm_num) := aff_zero _ _
  rw [e1, e2, e3]
  have h1 := conc_seg c 0 (eig 2 (by norm_num)) (eig 4 (by norm_num))
    (by change ((2 : ℕ) : ℝ) / 8 = (0 + ((4 : ℕ) : ℝ) / 8) / 2; norm_num) (by simp)
  have h2 := conc_seg c (eig 4 (by norm_num)) (eig 6 (by norm_num)) 1
    (by change ((6 : ℕ) : ℝ) / 8 = (((4 : ℕ) : ℝ) / 8 + 1) / 2; norm_num) (by simp)
  have h3 := conc_seg c 0 (eig 4 (by norm_num)) 1
    (by change ((4 : ℕ) : ℝ) / 8 = (0 + 1) / 2; norm_num) (by simp)
  exact ((conc_congr h1 h2 _ _).trans h3).trans (seg_full c)

/-- At the end the change of parameter moves the bracket: `(a # b) # c` becomes `a # (b # c)`. -/
theorem four_end (a b c : F.PathSp) (h : a.1 1 = b.1 0) (h' : (conc a b h).1 1 = c.1 0) :
    four (conc (conc a b h) c h') 0 (n₁ 1) (n₂ 1) (n₃ 1) 1 =
      conc a (conc b c (by simpa using h')) (by simpa using h) := by
  have e1 : n₁ 1 = eig 1 (by norm_num) := aff_one _ _
  have e2 : n₂ 1 = eig 2 (by norm_num) := aff_one _ _
  have e3 : n₃ 1 = eig 4 (by norm_num) := aff_one _ _
  rw [e1, e2, e3]
  set K := conc (conc a b h) c h' with hK
  refine conc_congr ?_ (conc_congr ?_ ?_ _ _) _ _
  · rw [conc_seg K 0 (eig 1 (by norm_num)) (eig 2 (by norm_num))
      (by change ((1 : ℕ) : ℝ) / 8 = (0 + ((2 : ℕ) : ℝ) / 8) / 2; norm_num),
      hK, seg_conc_left _ _ _ 0 _ 0 (eig 4 (by norm_num)) (by change (0 : ℝ) = 0 / 2; norm_num)
      (by change ((2 : ℕ) : ℝ) / 8 = (((4 : ℕ) : ℝ) / 8) / 2; norm_num),
      seg_conc_left _ _ _ 0 _ 0 1 (by change (0 : ℝ) = 0 / 2; norm_num)
      (by change ((4 : ℕ) : ℝ) / 8 = 1 / 2; norm_num), seg_full]
  · rw [hK, seg_conc_left _ _ _ _ _ (eig 4 (by norm_num)) 1
      (by change ((2 : ℕ) : ℝ) / 8 = (((4 : ℕ) : ℝ) / 8) / 2; norm_num)
      (by change ((4 : ℕ) : ℝ) / 8 = 1 / 2; norm_num),
      seg_conc_right _ _ _ _ _ 0 1 (by change ((4 : ℕ) : ℝ) / 8 = (1 + 0) / 2; norm_num)
      (by change (1 : ℝ) = (1 + 1) / 2; norm_num), seg_full]
  · rw [hK, seg_conc_right _ _ _ _ _ 0 1 (by change ((4 : ℕ) : ℝ) / 8 = (1 + 0) / 2; norm_num)
      (by change (1 : ℝ) = (1 + 1) / 2; norm_num), seg_full]

end Loops

end RecipLen.FinslerMetric
