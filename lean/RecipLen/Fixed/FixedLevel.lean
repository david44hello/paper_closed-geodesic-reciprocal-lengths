-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Fixed.Loops

/-!
Fixed level: the homology of the based loops below a length reaches a higher level only through the
finite dimensional homology of a compact set of broken geodesics.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology unitInterval

noncomputable section

namespace RecipLen

namespace FinslerMetric

open Partition Fixed ShortGeodesics

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {F : FinslerMetric n M} {o : M}

/-- the vertices of a broken geodesic from `o` to `o` with the `m` inner vertices `y` -/
def vert (o : M) {m : ℕ} (y : Fin m → M) : ℕ → M
  | 0 => o
  | i + 1 => if h : i < m then y ⟨i, h⟩ else o

theorem continuous_vert (o : M) (m i : ℕ) : Continuous fun y : Fin m → M ↦ vert o y i := by
  cases i with
  | zero => exact continuous_const
  | succ i =>
    change Continuous fun y : Fin m → M ↦ if h : i < m then y ⟨i, h⟩ else o
    split_ifs with h
    · exact continuous_apply _
    · exact continuous_const

/-- the inner vertices of a path -/
def inner (m : ℕ) (ξ : F.PathTo o) : Fin m → M := fun i ↦ pc ξ.1.1 ((i + 1) / (m + 1))

theorem continuous_inner (m : ℕ) : Continuous (inner m : F.PathTo o → Fin m → M) :=
  continuous_pi fun _ ↦ F.continuous_ppc.comp (continuous_fst'.prodMk continuous_const)

theorem vert_inner {m : ℕ} {ξ : F.PathTo o} (h : ξ ∈ PV F o {o}) {i : ℕ} (hi : i ≤ m + 1) :
    vert o (inner m ξ) i = pc ξ.1.1 (i / (m + 1)) := by
  cases i with
  | zero =>
    change o = _
    rw [Nat.cast_zero, zero_div, pc_zero]
    exact h.symm
  | succ i =>
    change (if h : i < m then inner m ξ ⟨i, h⟩ else o) = _
    split_ifs with h1
    · unfold inner; push_cast; rfl
    · obtain rfl : i = m := by omega
      push_cast
      rw [div_self (by positivity), pc_one]
      exact ξ.2.symm

/-- broken geodesics with short edges -/
def polySet (F : FinslerMetric n M) (o : M) (m : ℕ) (ρ : ℝ) : Set (Fin m → M) :=
  {y | Close F ρ m (vert o y)}

/-- broken geodesics with edges of length at most `ρ` -/
def polySetC (F : FinslerMetric n M) (o : M) (m : ℕ) (ρ : ℝ) : Set (Fin m → M) :=
  {y | ∀ i ≤ m, F.dist (vert o y i) (vert o y (i + 1)) ≤ ENNReal.ofReal ρ}

theorem continuous_edge (hd : F.DistInducesTopology) (o : M) (m i : ℕ) :
    Continuous fun y : Fin m → M ↦ F.dist (vert o y i) (vert o y (i + 1)) :=
  (F.continuous_dist' hd).comp ((continuous_vert o m i).prodMk (continuous_vert o m (i + 1)))

theorem isOpen_polySet (hd : F.DistInducesTopology) (o : M) (m : ℕ) (ρ : ℝ) :
    IsOpen (polySet F o m ρ) := by
  have : polySet F o m ρ = ⋂ i ∈ Finset.range (m + 1),
      {y | F.dist (vert o y i) (vert o y (i + 1)) < ENNReal.ofReal ρ} := by
    ext y
    simp only [polySet, Close, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
  rw [this]
  exact isOpen_biInter_finset fun i _ ↦ isOpen_lt (continuous_edge hd o m i) continuous_const

theorem isCompact_polySetC [CompactSpace M] (hd : F.DistInducesTopology) (o : M) (m : ℕ) (ρ : ℝ) :
    IsCompact (polySetC F o m ρ) := by
  have : polySetC F o m ρ = ⋂ i ∈ Finset.range (m + 1),
      {y | F.dist (vert o y i) (vert o y (i + 1)) ≤ ENNReal.ofReal ρ} := by
    ext y
    simp only [polySetC, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
  rw [this]
  exact (isClosed_biInter fun i _ ↦ isClosed_le (continuous_edge hd o m i)
    continuous_const).isCompact

section

variable (hd : F.DistInducesTopology) (G : F.ShortGeodesics) {k : Type} [Field k]
  (hom : HomotopyInvariance k)

/-- the based loops below `L` which are cut into small pieces by `m + 1` equal intervals -/
def cutSet (o : M) (m : ℕ) (ρ L : ℝ) : Set (F.PathTo o) :=
  below (tlen F o) (PV F o {o}) L ∩ {ξ | Fine F ρ m ξ.1}

/-- the reparametrized path -/
def straight (hd : F.DistInducesTopology) (s : I) (ξ : F.PathTo o) : F.PathTo o :=
  toP o (F.reparam one_pos hd (s, toLoop ξ))

theorem reparam_zero_time (s : I) (γ : F.LoopSpace) :
    (F.reparam one_pos hd (s, γ)).1 0 = γ.1 0 := by
  have h := F.curve_newLoop one_pos hd (s, γ) 0 ⟨le_rfl, zero_le_one⟩
  rw [F.tau_zero one_pos] at h
  have h2 : F.newLoop one_pos hd (s, γ) 0 = γ.1 0 := by simpa [curve] using h
  exact h2

theorem ok_straight (L : ℝ) : ContinuousOn (fun q : I × F.PathTo o ↦ straight hd q.1 q.2)
      (Set.univ ×ˢ below (tlen F o) (PV F o {o}) L) ∧
    ∀ s, ∀ ξ ∈ below (tlen F o) (PV F o {o}) L,
      straight hd s ξ ∈ below (tlen F o) (PV F o {o}) L := by
  have hz : ∀ (s : I) (ξ : F.PathTo o), ξ ∈ PV F o {o} →
      (F.reparam one_pos hd (s, toLoop ξ)).1 0 = o := fun s ξ h ↦ by
    rw [reparam_zero_time, toLoop_zero h]
  refine ⟨?_, fun s ξ hξ ↦ ⟨toP_mem (hz s ξ hξ.1), ?_⟩⟩
  · refine continuousOn_toP.comp (t := {γ : F.LoopSpace | γ.1 0 = o})
      ((F.reparam one_pos hd).continuous.comp_continuousOn
        (continuousOn_fst.prodMk (continuousOn_toLoop.comp continuousOn_snd fun q hq ↦ hq.2.1)))
      fun q hq ↦ hz q.1 q.2 hq.2.1
  · change tlen F o (straight hd s ξ) < L
    have h1 : F.realLength (F.reparam one_pos hd (s, toLoop ξ)) = F.realLength (toLoop ξ) :=
      congrArg ENNReal.toReal (F.length_newLoop one_pos hd (s, toLoop ξ))
    rw [straight, tlen_toP (hz s ξ hξ.1), h1, length_toLoop hξ.1]
    exact hξ.2

theorem energy_straight {L : ℝ} {ξ : F.PathTo o} (hξ : ξ ∈ below (tlen F o) (PV F o {o}) L) :
    F.pE (straight hd 1 ξ).1.1 ≤ ENNReal.ofReal ((L + 1) ^ 2) := by
  have hz : (F.reparam one_pos hd (1, toLoop ξ)).1 0 = o := by
    rw [reparam_zero_time, toLoop_zero hξ.1]
  have h1 := F.energy_reparam_one one_pos hd (toLoop ξ)
  rw [straight, toP_val hz, toPath, pE_wind]
  refine h1.trans ?_
  have h2 : F.realLength (toLoop ξ) < L := by rw [length_toLoop hξ.1]; exact hξ.2
  have h3 : F.length (toLoop ξ).1 = ENNReal.ofReal (F.realLength (toLoop ξ)) := by
    unfold realLength
    rw [ENNReal.ofReal_toReal]
    rw [F.length_eq_V]
    exact length_ne_top (F.finite_energy (toLoop ξ)) le_rfl zero_le_one le_rfl
  have h4 : 0 ≤ F.realLength (toLoop ξ) := ENNReal.toReal_nonneg
  rw [h3, ← ENNReal.ofReal_add h4 zero_le_one, ← ENNReal.ofReal_pow (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  gcongr

include hom in
/-- Step one: reparametrize. -/
theorem homEq_straight (L : ℝ) : HomEq k (fun ξ ↦ ξ) (straight hd 1)
    (below (tlen F o) (PV F o {o}) L) (below (tlen F o) (PV F o {o}) L) := by
  have h := HomEq.of_homotopy hom (straight (o := o) hd) (ok_straight hd L).1 (ok_straight hd L).2
  refine (HomEq.of_eq (ok_incl subset_rfl) fun ξ hξ ↦ ?_).trans h
  rw [straight, F.reparam_zero one_pos hd, toP_toLoop hξ.1]

include hd hom in
/-- Step two: replace the pieces by short geodesics. -/
theorem homEq_deform (m : ℕ) {ρ : ℝ} (hρ : ρ ≤ G.ρ) (L : ℝ) :
    HomEq k (fun ξ ↦ ξ) (fun ξ ↦ mkP o (G.poly m (vert o (inner m ξ))))
      (cutSet (F := F) o m ρ L) (below (tlen F o) (PV F o {o}) L) := by
  have hf : ∀ ξ ∈ cutSet (F := F) o m ρ L, Fine F G.ρ m ξ.1 := fun ξ hξ ↦ hξ.2.mono hρ
  have he : ∀ s : I, ∀ ξ ∈ cutSet (F := F) o m ρ L, (G.deform hd m s ξ.1).1 1 = o :=
    fun s ξ hξ ↦ (G.deform_end hd (hf ξ hξ) s.2.1 s.2.2).trans ξ.2
  have h := HomEq.of_homotopy hom (D := cutSet (F := F) o m ρ L)
    (R := below (tlen F o) (PV F o {o}) L) (fun (s : I) ξ ↦ mkP o (G.deform hd m s ξ.1)) (by
      refine continuousOn_mkP (f := fun q : I × F.PathTo o ↦ G.deform hd m q.1 q.2.1) ?_
        fun q hq ↦ he q.1 q.2 hq.2
      rw [continuousOn_iff_continuous_domRestrict]
      exact G.continuous_deform hd (continuous_subtype_val.comp
        (continuous_fst.comp continuous_subtype_val))
        (continuous_fst'.comp (continuous_snd.comp continuous_subtype_val))
        (fun q ↦ q.1.1.2.1) (fun q ↦ q.1.1.2.2) fun q ↦ hf q.1.2 q.2.2) fun s ξ hξ ↦ by
      constructor
      · change (mkP o _).1.1 0 = o
        rw [mkP_val (he s ξ hξ), G.deform_start hd (hf ξ hξ) s.2.1 s.2.2]
        exact hξ.1.1
      · change tlen F o (mkP o _) < L
        rw [tlen, mkP_val (he s ξ hξ)]
        exact lt_of_le_of_lt (G.plen_deform hd (hf ξ hξ) s.2.1 s.2.2) hξ.1.2
  refine (HomEq.of_eq (ok_incl Set.inter_subset_left) fun ξ hξ ↦ ?_).trans
    (h.trans (HomEq.of_eq h.symm.choose fun ξ hξ ↦ ?_))
  · simp only [Set.Icc.coe_zero]
    rw [G.deform_zero hd (hf ξ hξ), mkP_self]
  · simp only [Set.Icc.coe_one]
    rw [G.deform_one hd (hf ξ hξ)]
    congr 1
    refine F.glueN_congr fun i hi ↦ ?_
    rw [vert_inner hξ.1.1 (hi.trans m.le_succ), vert_inner hξ.1.1 (Nat.succ_le_succ hi)]

include hd G hom in
/-- **Fixed level.** The homology of the based loops below `L` has a finite dimensional image at
some higher level, in every degree, and the image is zero in all large degrees. -/
theorem fixed_level [T2Space M] [CompactSpace M] (mc : ManifoldCompactImage k) (L : ℝ) :
    ∃ L', ∃ h : L ≤ L',
      (∀ j, (LinearMap.range (setHomologyMap k
        (below_mono (tlen F o) (subset_refl (PV F o {o})) h) j)).FG) ∧
      ∃ J : ℕ, ∀ j ≥ J, setHomologyMap k
        (below_mono (tlen F o) (subset_refl (PV F o {o})) h) j = 0 := by
  have hρ2 : 0 < G.ρ / 2 := half_pos G.ρ_pos
  have hρle : G.ρ / 2 ≤ G.ρ := by linarith [G.ρ_pos]
  obtain ⟨m, hmesh⟩ := exists_mesh_energy hρ2 (sq_nonneg (L + 1))
  have hmesh := hmesh m le_rfl
  let _ : ChartedSpace (Fin m → EuclideanSpace ℝ (Fin n)) (Fin m → M) :=
    piChartedSpace (fun _ ↦ EuclideanSpace ℝ (Fin n)) fun _ ↦ M
  set T := PV F o {o} with hT
  set L' : ℝ := max L ((m + 1) * G.ρ + 1) with hL'
  have hLL : L ≤ L' := le_max_left _ _
  have hCO : polySetC F o m (G.ρ / 2) ⊆ polySet F o m G.ρ := fun y hy i hi ↦
    (hy i hi).trans_lt ((ENNReal.ofReal_lt_ofReal_iff G.ρ_pos).2 (by linarith [G.ρ_pos]))
  -- the four maps
  have ok1 : Ok (straight (o := o) hd 1) (below (tlen F o) T L) (cutSet (F := F) o m (G.ρ / 2) L) :=
    ⟨(homEq_straight hd hom L).symm.choose.1, fun ξ hξ ↦
      ⟨(ok_straight hd L).2 1 ξ hξ, fine_of_energy hρ2 (sq_nonneg _) hmesh (energy_straight hd hξ)⟩⟩
  have ok2 : Ok (inner m) (cutSet (F := F) o m (G.ρ / 2) L) (polySetC F o m (G.ρ / 2)) := by
    refine ⟨(continuous_inner m).continuousOn, fun ξ hξ i hi ↦ ?_⟩
    rw [vert_inner hξ.1.1 (hi.trans m.le_succ), vert_inner hξ.1.1 (Nat.succ_le_succ hi)]
    exact (close_of_fine hξ.2 i hi).le
  have ok3 : Ok (fun y ↦ mkP o (G.poly m (vert o y))) (polySet F o m G.ρ)
      (below (tlen F o) T L') := by
    have hend : ∀ y ∈ polySet F o m G.ρ, (G.poly m (vert o y)).1 1 = o := fun y hy ↦ by
      rw [G.poly_end hy, vert, dite_eq_right (lt_irrefl m)]
    refine ⟨continuousOn_mkP ?_ hend, fun y hy ↦ ⟨?_, ?_⟩⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      exact G.continuous_poly hd (fun i _ ↦ (continuous_vert o m i).comp continuous_subtype_val)
        fun y ↦ y.2
    · change (mkP o _).1.1 0 = o
      rw [mkP_val (hend y hy), G.poly_start hy, vert]
    · change tlen F o (mkP o _) < L'
      rw [tlen, mkP_val (hend y hy)]
      refine lt_of_le_of_lt (G.plen_poly hy) (lt_of_lt_of_le ?_ (le_max_right _ _))
      linarith
  have hsub : cutSet (F := F) o m (G.ρ / 2) L ⊆ below (tlen F o) T L := Set.inter_subset_left
  -- the inclusion factors through the compact set of broken geodesics
  have key : ∀ j z, setHomologyMap k (below_mono (tlen F o) (subset_refl T) hLL) j z =
      hm k _ ok3 j (setHomologyMap k hCO j (hm k _ ok2 j (hm k _ ok1 j z))) := by
    intro j z
    obtain ⟨a1, a2, e1⟩ := homEq_straight (o := o) hd hom L
    obtain ⟨b1, b2, e2⟩ := homEq_deform (o := o) hd G hom m hρle L
    have h1 : z = setHomologyMap k hsub j (hm k _ ok1 j z) := by
      rw [hm_right ok1 hsub a2, ← e1, hm_incl subset_rfl, map_self]
    have h2 : setHomologyMap k hsub j (hm k _ ok1 j z) = hm k _ b2 j (hm k _ ok1 j z) := by
      rw [← e2, hm_incl hsub]
    have h3 : ∀ w : setHomology k (cutSet (F := F) o m (G.ρ / 2) L) j,
        setHomologyMap k (below_mono (tlen F o) (subset_refl T) hLL) j (hm k _ b2 j w) =
          hm k _ ok3 j (setHomologyMap k hCO j (hm k _ ok2 j w)) := by
      intro w
      rw [hm_right b2 _ (b2.mono subset_rfl (below_mono (tlen F o) (subset_refl T) hLL)),
        hm_left ok3 hCO (ok3.mono hCO subset_rfl), hm_comp]
    conv_lhs => rw [h1, h2]
    exact h3 _
  have hmc := mc (Fin m → EuclideanSpace ℝ (Fin n)) (Fin m → M) (polySetC F o m (G.ρ / 2))
    (polySet F o m G.ρ) hCO (isCompact_polySetC hd o m _) (isOpen_polySet hd o m _)
  refine ⟨L', hLL, fun j ↦ ?_, ?_⟩
  · have h1 := (hmc.1 j).map (hm k _ ok3 j)
    have : Module.Finite k ((LinearMap.range (setHomologyMap k hCO j)).map (hm k _ ok3 j)) :=
      Module.Finite.iff_fg.2 h1
    refine isNoetherian_submodule.1 (inferInstance : IsNoetherian k
      ((LinearMap.range (setHomologyMap k hCO j)).map (hm k _ ok3 j))) _ ?_
    rintro _ ⟨z, rfl⟩
    rw [key]
    exact ⟨_, ⟨_, rfl⟩, rfl⟩
  · obtain ⟨J, hJ⟩ := hmc.2
    refine ⟨J, fun j hj ↦ LinearMap.ext fun z ↦ ?_⟩
    rw [key, hJ j hj, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

end

end FinslerMetric

end RecipLen
