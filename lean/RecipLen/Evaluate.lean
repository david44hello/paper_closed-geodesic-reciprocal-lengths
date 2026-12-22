-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Multiply
public import RecipLen.Equivariant.Induced
public import RecipLen.Geometry.Inputs
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
Evaluation of loops at time zero, and the classes of `M` which kill the crossing groups for the
reversal. Countably many geodesics miss a point of `M`; on the sphere the complement of that point
is contractible; so a class of positive degree of the sphere, pulled back by the evaluation, is zero
near all critical circles of one level.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace RecipLen

/-! ### Countably many geodesics miss a point -/

/-- There is no continuous injective function from a space of dimension at least two to the
line. -/
theorem not_injective_of_continuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : 1 < Module.rank ℝ E) {f : E → ℝ} (hf : Continuous f) : ¬ Function.Injective f := by
  intro hi
  have : Nontrivial E := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    rw [rank_subsingleton'] at hE
    exact absurd hE (by simp)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hg : Continuous fun t : ℝ ↦ f (t • v) := hf.comp (by fun_prop)
  have hgi : Function.Injective fun t : ℝ ↦ f (t • v) := fun s t e ↦
    smul_left_injective ℝ hv (hi e)
  have hc : IsPreconnected (f '' {v}ᶜ) :=
    (isConnected_compl_singleton_of_one_lt_rank hE v).isPreconnected.image f hf.continuousOn
  have h0 : f ((0 : ℝ) • v) ∈ f '' {v}ᶜ := ⟨_, by simpa using hv.symm, rfl⟩
  have h2 : f ((2 : ℝ) • v) ∈ f '' {v}ᶜ := by
    refine ⟨_, fun h ↦ ?_, rfl⟩
    have h' : (2 : ℝ) • v = (1 : ℝ) • v := by rw [one_smul]; exact h
    exact absurd (smul_left_injective ℝ hv h') (by norm_num)
  have h1 : f ((1 : ℝ) • v) ∈ f '' {v}ᶜ := by
    rcases hg.strictMono_of_inj hgi with h | h
    · exact hc.Icc_subset h0 h2 ⟨(h (by norm_num : (0 : ℝ) < 1)).le, (h (by norm_num : (1 : ℝ) < 2)).le⟩
    · exact hc.Icc_subset h2 h0 ⟨(h (by norm_num : (1 : ℝ) < 2)).le, (h (by norm_num : (0 : ℝ) < 1)).le⟩
  rw [one_smul] at h1
  obtain ⟨y, hy, e⟩ := h1
  exact hy (hi e)

section Arc

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- An injective arc in a manifold of dimension at least two has no interior point. -/
theorem interior_arc_eq_empty (hn : 2 ≤ n) [T2Space M] {g : ℝ → M} {a b : ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) (hi : Set.InjOn g (Set.Icc a b)) :
    interior (g '' Set.Icc a b) = ∅ := by
  by_contra hne
  obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.2 hne
  let G : Set.Icc a b → M := fun t ↦ g t
  have hG : Topology.IsClosedEmbedding G :=
    (continuousOn_iff_continuous_domRestrict.1 hg).isClosedEmbedding fun s t e ↦
      Subtype.ext (hi s.2 t.2 e)
  let φ := chartAt (EuclideanSpace ℝ (Fin n)) p
  have hOo : IsOpen (φ '' (φ.source ∩ interior (g '' Set.Icc a b))) :=
    φ.isOpen_image_of_subset_source (φ.open_source.inter isOpen_interior) Set.inter_subset_left
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hOo (φ p) ⟨p, ⟨mem_chart_source _ p, hp⟩, rfl⟩
  let u := OpenPartialHomeomorph.univBall (φ p) r
  have hu : ∀ x, u x ∈ Metric.ball (φ p) r := fun x ↦ by
    rw [← OpenPartialHomeomorph.univBall_target (φ p) hr]
    exact u.map_source (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
  have hut : ∀ x, u x ∈ φ.target ∧ φ.symm (u x) ∈ g '' Set.Icc a b := fun x ↦ by
    obtain ⟨y, hy, e⟩ := hball (hu x)
    rw [← e, φ.left_inv hy.1]
    exact ⟨φ.map_source hy.1, interior_subset hy.2⟩
  have hθc : Continuous fun x ↦ φ.symm (u x) :=
    φ.symm.continuousOn.comp_continuous (OpenPartialHomeomorph.continuous_univBall (φ p) r)
      fun x ↦ (hut x).1
  have hθi : Function.Injective fun x ↦ φ.symm (u x) := fun x y e ↦
    u.injOn (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
      (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
      (φ.symm.injOn (hut x).1 (hut y).1 e)
  have hmem : ∀ x, φ.symm (u x) ∈ Set.range G := fun x ↦ by
    obtain ⟨t, ht, e⟩ := (hut x).2
    exact ⟨⟨t, ht⟩, e⟩
  let h := hG.isEmbedding.toHomeomorph
  have hψ : Continuous fun x ↦ h.symm ⟨φ.symm (u x), hmem x⟩ :=
    h.symm.continuous.comp (hθc.subtype_mk _)
  refine not_injective_of_continuous (E := EuclideanSpace ℝ (Fin n)) ?_
    (continuous_subtype_val.comp hψ) fun x y e ↦ ?_
  · rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast hn
  · have h1 := h.symm.injective (Subtype.ext e)
    exact hθi (congrArg Subtype.val h1)

end Arc

namespace FinslerMetric

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

/-- **Countably many geodesics miss a point** of a closed manifold of dimension at least two. -/
theorem exists_missed_point (hn : 2 ≤ n) [T2Space M] [CompactSpace M] [Nonempty M]
    (hd : F.DistInducesTopology) {ι : Type} [Countable ι] (g : ι → ℝ → M)
    (hg : ∀ i, F.IsUnitGeodesic (g i)) : ∃ p : M, ∀ i t, g i t ≠ p := by
  classical
  by_contra! h
  let K : ι × ℚ × ℚ → Set M := fun x ↦
    if Set.InjOn (g x.1) (Set.Icc (x.2.1 : ℝ) x.2.2) then g x.1 '' Set.Icc (x.2.1 : ℝ) x.2.2 else ∅
  have hc : ∀ i, Continuous (g i) := fun i ↦ hd.continuous (hg i)
  have hK : ∀ x, IsClosed (K x) := by
    intro x
    dsimp only [K]
    split_ifs
    · exact (isCompact_Icc.image (hc _)).isClosed
    · exact isClosed_empty
  have hU : (⋃ x, K x) = Set.univ := by
    refine Set.eq_univ_of_forall fun p ↦ ?_
    obtain ⟨i, t, rfl⟩ := h p
    obtain ⟨ε, hε, H⟩ := hg i t
    have inj : Set.InjOn (g i) (Set.Ioo (t - ε) (t + ε)) := by
      intro s hs s' hs' e
      have h1 := H s hs s' hs'
      rw [e, F.dist_self] at h1
      have h2 := ENNReal.ofReal_eq_zero.1 h1.symm
      exact sub_eq_zero.1 (abs_nonpos_iff.1 h2)
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show t - ε < t by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show t < t + ε by linarith)
    refine Set.mem_iUnion_of_mem (i, a, b) ?_
    have hab : Set.InjOn (g i) (Set.Icc (a : ℝ) b) :=
      inj.mono (Set.Icc_subset_Ioo ha1 hb2)
    dsimp only [K]
    rw [ite_eq_left hab]
    exact ⟨t, ⟨ha2.le, hb1.le⟩, rfl⟩
  obtain ⟨x, hx⟩ := nonempty_interior_of_iUnion_of_closed hK hU
  dsimp only [K] at hx
  split_ifs at hx with hinj
  · rw [interior_arc_eq_empty hn (hc _).continuousOn hinj] at hx
    exact Set.not_nonempty_empty hx
  · rw [interior_empty] at hx
    exact Set.not_nonempty_empty hx

end FinslerMetric

/-! ### The complement of a point of the sphere -/

/-- A space which is a retract of a normed space is contractible. -/
theorem exists_contraction {S E : Type} [TopologicalSpace S] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (a : C(S, E)) (b : C(E, S)) (hba : ∀ x, b (a x) = x) :
    ∃ H : C(unitInterval × S, S), (∀ x, H (0, x) = x) ∧ ∀ x, H (1, x) = b 0 :=
  ⟨⟨fun q ↦ b ((1 - (q.1 : ℝ)) • a q.2), by fun_prop⟩, fun x ↦ by simp [hba], fun x ↦ by simp⟩

/-- The complement of a point of a space homeomorphic to a sphere of dimension `n` is
contractible. -/
theorem exists_contraction_compl {n : ℕ} {M : Type} [TopologicalSpace M]
    (e : M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (p : M) :
    ∃ (x₀ : ({p}ᶜ : Set M)) (H : C(unitInterval × ({p}ᶜ : Set M), ({p}ᶜ : Set M))),
      (∀ x, H (0, x) = x) ∧ ∀ x, H (1, x) = x₀ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) := ⟨by simp⟩
  let u := stereographic' n (e p)
  have hs : ∀ x : ({p}ᶜ : Set M), e x ∈ u.source := fun x ↦ by
    rw [stereographic'_source]
    exact fun h ↦ x.2 (e.injective h)
  have ht : ∀ w, w ∈ u.target := fun w ↦ by rw [stereographic'_target]; trivial
  have hm : ∀ w, e.symm (u.symm w) ∈ ({p}ᶜ : Set M) := fun w h ↦ by
    have h1 := u.map_target (ht w)
    rw [stereographic'_source] at h1
    exact h1 (by rw [← (show e.symm (u.symm w) = p from h), e.apply_symm_apply]; rfl)
  let a : C(({p}ᶜ : Set M), EuclideanSpace ℝ (Fin n)) := ⟨fun x ↦ u (e x),
    u.continuousOn.comp_continuous (e.continuous.comp continuous_subtype_val) hs⟩
  let b : C(EuclideanSpace ℝ (Fin n), ({p}ᶜ : Set M)) := ⟨fun w ↦ ⟨e.symm (u.symm w), hm w⟩,
    (e.symm.continuous.comp (u.symm.continuousOn.comp_continuous continuous_id ht)).subtype_mk _⟩
  obtain ⟨H, h0, h1⟩ := exists_contraction a b fun x ↦ Subtype.ext (by
    change e.symm (u.symm (u (e x))) = x
    rw [u.left_inv (hs x), e.symm_apply_apply])
  exact ⟨b 0, H, h0, h1⟩

/-! ### Pullback of vanishing classes -/

/-- If a class is zero on `V`, its pullback is zero on the preimage of `V`. -/
theorem RestrictsToZero.pull {k : Type} [Field k] {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {p : ℕ} {c : Cochain k Y (p + 1)} {V : Set Y} (hV : RestrictsToZero c V)
    (f : C(X, Y)) {W : Set X} (hW : Set.MapsTo f W V) :
    RestrictsToZero (pullCochain k f (p + 1) c) W := by
  obtain ⟨b, hb⟩ := hV
  exact ⟨pullCochain k f p b, fun σ hσ ↦ hb (f.comp σ) fun t ↦ hW (hσ t)⟩

/-! ### Evaluation at time zero -/

/-- The subgroups of `O(2)` which fix the parameter zero: the trivial group and the group generated
by the reversal. -/
def FixesZero (G : Subgroup circleIsometries) : Prop := ∀ g ∈ G, app g 0 = 0

theorem fixesZero_reversal : FixesZero (Subgroup.zpowers rev) := by
  intro g hg
  have h : ∀ g ∈ Subgroup.zpowers rev, g = 1 ∨ g = rev := by
    intro g hg
    rw [Subgroup.zpowers_eq_closure] at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact .inr hx
    | one => exact .inl rfl
    | mul x y _ _ hx hy =>
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [rev_mul_self]
    | inv x _ hx =>
      rcases hx with rfl | rfl
      · exact .inl inv_one
      · exact .inr (inv_eq_of_mul_eq_one_right rev_mul_self)
  rcases h g hg with rfl | rfl
  · rfl
  · simp

namespace FinslerMetric

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (F : FinslerMetric n M)

section Eval

variable {G : Subgroup circleIsometries} (hG : FixesZero G)

include hG in
theorem smul_eval_zero {g : circleIsometries} (hg : g ∈ G) (γ : F.LoopSpace) :
    (g • γ).1 0 = γ.1 0 := by
  rw [F.smul_apply]
  exact congrArg γ.1 (hG g⁻¹ (G.inv_mem hg))

/-- Evaluation at time zero on the Borel space of a group which fixes the parameter zero. -/
def evalBorel : C(Borel G F.LoopSpace, M) :=
  Borel.lift G ⟨fun q ↦ q.2.1 0, by
    have h1 : Continuous fun γ : F.LoopSpace ↦ (γ.1, F.energy γ.1) := continuous_induced_dom
    exact (ContinuousEvalConst.continuous_eval_const (0 : ParamCircle)).comp
      ((continuous_fst.comp h1).comp continuous_snd)⟩
    fun g hg e γ ↦ F.smul_eval_zero hG hg γ

@[simp] theorem evalBorel_mk (e : RoundCircles) (γ : F.LoopSpace) :
    F.evalBorel hG (Borel.mk G e γ) = γ.1 0 := rfl

variable {k : Type} [Field k]

/-- The class `h` of the text: the pullback of a class of `M` by evaluation at time zero. -/
def evalClass {m : ℕ} (x : CochainCohomology k (∅ : Set M) m) :
    CochainCohomology k (∅ : Set (Borel G F.LoopSpace)) m :=
  CochainCohomology.pull k (Set.mapsTo_empty (F.evalBorel hG) ∅) m x

/-- **A class which is zero on `V` kills the group of every closed piece of loops starting
in `V`.** -/
theorem capHom_evalClass_eq_zero (hexc : Excision k) {p : ℕ} (c : Cocycles k M (p + 1)) {V : Set M}
    (hV : RestrictsToZero c.1 V) (hVo : IsOpen V) {A S : Set F.LoopSpace} (iA : IsInvariant G A)
    (iS : IsInvariant G S) (hS : IsClosed S) (hAS : Disjoint A S) (hSV : ∀ γ ∈ S, γ.1 0 ∈ V)
    (j : ℕ) (y : relHomology k (Borel.above_mono G (Set.subset_union_left : A ⊆ A ∪ S))
      (j + (p + 1))) :
    capHom (F.evalClass hG (CochainCohomology.mk c)) _ j y = 0 := by
  let W : Set F.LoopSpace := {γ | γ.1 0 ∈ V}
  have hev : Continuous fun γ : F.LoopSpace ↦ γ.1 0 := by
    have h1 : Continuous fun γ : F.LoopSpace ↦ (γ.1, F.energy γ.1) := continuous_induced_dom
    exact (ContinuousEvalConst.continuous_eval_const (0 : ParamCircle)).comp (continuous_fst.comp h1)
  have hW : IsOpen W := hVo.preimage hev
  have iW : IsInvariant G W := fun g hg γ hγ ↦ by
    change (g • γ).1 0 ∈ V
    rw [F.smul_eval_zero hG hg]
    exact hγ
  obtain ⟨y', rfl⟩ := (excise_piece hexc iA iS iW hS hW hSV hAS (j + (p + 1))).2 y
  rw [← capHom_map]
  have h0 : RestrictsToZero (pullCochain k (F.evalBorel hG) (p + 1) c.1) (Borel.above G W) :=
    hV.pull (F.evalBorel hG) (by rintro _ ⟨e, γ, hγ, rfl⟩; exact hγ)
  have h1 := capHom_eq_zero
    ⟨pullCochain k (F.evalBorel hG) (p + 1) c.1,
      pullCochain_mem_relCocycles (Set.mapsTo_empty (F.evalBorel hG) ∅) c.2⟩ h0
    (Borel.above_mono G (Set.inter_subset_inter_left W Set.subset_union_left :
      A ∩ W ⊆ (A ∪ S) ∩ W)) (Borel.above_mono G Set.inter_subset_right) j y'
  exact (congrArg _ h1).trans (map_zero _)

/-- **`h` kills the crossing groups of the sphere.** `M` is homeomorphic to a sphere of dimension
`n ≥ 2` and `S` is a closed invariant set of loops, disjoint from the invariant set `A`, which is
contained in countably many circles of closed geodesics. Then a class of positive degree of `M`,
pulled back by the evaluation at time zero, acts as zero on the group of `(A ∪ S, A)`. -/
theorem evalClass_kills_circles (hexc : Excision k) (hom : HomotopyInvariance k)
    (hd : F.DistInducesTopology) (hn : 2 ≤ n)
    (e : M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) {p : ℕ}
    (x : CochainCohomology k (∅ : Set M) (p + 1)) {A S : Set F.LoopSpace} (iA : IsInvariant G A)
    (iS : IsInvariant G S) (hS : IsClosed S) (hAS : Disjoint A S) {ι : Type} [Countable ι]
    (γ : ι → C(ParamCircle, M)) (L : ι → ℝ) (hγ : ∀ i, F.IsClosedGeodesic (γ i) (L i))
    (hSγ : ∀ δ ∈ S, ∃ i, δ ∈ F.circle (γ i)) (j : ℕ)
    (y : relHomology k (Borel.above_mono G (Set.subset_union_left : A ⊆ A ∪ S)) (j + (p + 1))) :
    capHom (F.evalClass hG x) _ j y = 0 := by
  obtain ⟨c, rfl⟩ := CochainCohomology.mk_surjective x
  have : T2Space M := e.isEmbedding.t2Space
  have : CompactSpace M := e.symm.compactSpace
  have : Nonempty M := by
    have : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).Nonempty :=
      NormedSpace.sphere_nonempty.2 zero_le_one
    exact ⟨e.symm ⟨_, this.some_mem⟩⟩
  choose hL g hg hgγ using hγ
  obtain ⟨q, hq⟩ := F.exists_missed_point hn hd g hg
  obtain ⟨x₀, H, h0, h1⟩ := exists_contraction_compl e q
  refine F.capHom_evalClass_eq_zero hG hexc c
    (restrictsToZero_of_contractible hom x₀ H h0 h1 c.1 c.2.2) isOpen_compl_singleton iA iS hS hAS
    (fun δ hδ ↦ ?_) j y
  obtain ⟨i, s, hs⟩ := hSγ δ hδ
  have h2 := hs 0
  rw [hgγ] at h2
  change δ.1 0 ≠ q
  rw [show (0 : ParamCircle) = ((0 : ℝ) : ParamCircle) from rfl, h2]
  exact hq i _

end Eval

end FinslerMetric

/-! ### From the critical circles to a crossing pair -/

/-- If a class acts as zero on `(C, A)` and the inclusions `(C, A) → (B, A) ← (B, A₀)` are
isomorphisms in homology, then it acts as zero on the crossing pair `(B, A₀)`. -/
theorem capHom_eq_zero_of_crossing {k : Type} [Field k] {X : Type} [TopologicalSpace X] {m : ℕ}
    (x : CochainCohomology k (∅ : Set X) m) {A₀ A C B : Set X} (h0 : A₀ ⊆ A) (hAC : A ⊆ C)
    (hCB : C ⊆ B) (j : ℕ)
    (h1 : Function.Injective (relHomologyMap k (h0.trans (hAC.trans hCB)) (hAC.trans hCB) h0
      subset_rfl j))
    (h2 : Function.Surjective (relHomologyMap k hAC (hAC.trans hCB) subset_rfl hCB (j + m)))
    (hz : ∀ y, capHom x hAC j y = 0) (y : relHomology k (h0.trans (hAC.trans hCB)) (j + m)) :
    capHom x (h0.trans (hAC.trans hCB)) j y = 0 := by
  apply h1
  rw [capHom_map, map_zero]
  obtain ⟨y', hy'⟩ := h2 (relHomologyMap k (h0.trans (hAC.trans hCB)) (hAC.trans hCB) h0
    subset_rfl (j + m) y)
  rw [← hy', ← capHom_map, hz, map_zero]

/-- The same in cohomology: multiplication by the class is zero on the crossing group. -/
theorem mulClass_eq_zero_of_capHom {k : Type} [Field k] {X : Type} [TopologicalSpace X] {m : ℕ}
    (x : CochainCohomology k (∅ : Set X) m) {A B : Set X} (h : A ⊆ B) (j : ℕ)
    (hz : ∀ y, capHom x h j y = 0) (u : relCohomology k h j) : mulClass x h j u = 0 :=
  LinearMap.ext fun y ↦ by rw [mulClass_apply, hz, map_zero, LinearMap.zero_apply]

end RecipLen
