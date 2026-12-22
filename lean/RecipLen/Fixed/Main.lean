-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Fixed.FixedLevel
public import RecipLen.Fixed.Cover

/-!
Additive filling of the based loops in each fixed degree.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology unitInterval

noncomputable section

namespace RecipLen

namespace FinslerMetric

open Partition Fixed ShortGeodesics

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {F : FinslerMetric n M} {o : M}

/-- one bound for finitely many monotone conditions -/
theorem exists_bound {α : Type} [Finite α] (P : α → ℝ → Prop)
    (hm : ∀ a K K', K ≤ K' → P a K → P a K') (h : ∀ a, ∃ K, 0 ≤ K ∧ P a K) :
    ∃ K, 0 ≤ K ∧ ∀ a, P a K := by
  have := Fintype.ofFinite α
  choose K hK hP using h
  exact ⟨∑ a, K a, Finset.sum_nonneg fun a _ ↦ hK a, fun a ↦
    hm a _ _ (Finset.single_le_sum (f := K) (fun a _ ↦ hK a) (Finset.mem_univ a)) (hP a)⟩

theorem Fam.mono {V V' W W' : Set M} {K K' : ℝ} {φ : M → F.PathSpace} (h : Fam V W K φ)
    (hV : V' ⊆ V) (hW : W ⊆ W') (hK : K ≤ K') : Fam V' W' K' φ :=
  ⟨h.cont.mono hV, fun x hx ↦ h.fin x (hV hx), fun x hx ↦ hW (h.ini x (hV hx)),
    fun x hx ↦ (h.len x (hV hx)).trans hK⟩

/-- A fixed path in front of a family. -/
theorem Fam.cat {V : Set M} {u : M} {K q : ℝ} {c : M → F.PathSpace} (h : Fam V {u} K c)
    (hq0 : 0 < q) (hq1 : q < 1) {β : F.PathSpace} (hβ : β.1 1 = u) :
    Fam V {β.1 0} (F.plen β + K) fun x ↦ F.cat q β (c x) := by
  have e : ∀ x ∈ V, β.1 1 = (c x).1 0 := fun x hx ↦ hβ.trans (h.ini x hx).symm
  refine ⟨?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hc := h.cont
    rw [continuousOn_iff_continuous_domRestrict] at hc ⊢
    exact F.continuous_cat hq0 hq1 continuous_const hc fun x ↦ e x x.2
  · rw [F.cat_one hq0 hq1 (e x hx), h.fin x hx]
  · exact F.cat_zero hq0 hq1 (e x hx)
  · rw [F.plen_cat hq0 hq1 (e x hx)]
    linarith [h.len x hx]

/-- an intersection of members of the cover -/
def interO (N : F.GoodCover) (J : Finset N.ι) : Set M := ⋂ i ∈ J, N.O i

theorem interO_single (N : F.GoodCover) (i : N.ι) : interO N {i} = N.O i := by
  simp [interO]

theorem interO_sub (N : F.GoodCover) {J : Finset N.ι} {i : N.ι} (hi : i ∈ J) :
    interO N J ⊆ N.O i := Set.biInter_subset_of_mem hi

theorem cover_fam (N : F.GoodCover) {J : Finset N.ι} (hJ : J.Nonempty) :
    Fam (interO N J) {N.center J} N.bound (N.path J) :=
  ⟨N.continuousOn J hJ, fun x hx ↦ (N.path_spec J hJ x hx).2.1,
    fun x hx ↦ (N.path_spec J hJ x hx).1, fun x hx ↦ (N.path_spec J hJ x hx).2.2.2⟩

theorem cover_in (N : F.GoodCover) {J : Finset N.ι} (hJ : J.Nonempty) :
    ∀ x ∈ interO N J, ∀ t, (N.path J x).1 t ∈ interO N J :=
  fun x hx ↦ (N.path_spec J hJ x hx).2.2.1

theorem center_mem (N : F.GoodCover) {J : Finset N.ι} (hJ : J.Nonempty)
    (hne : (interO N J).Nonempty) : N.center J ∈ interO N J := by
  obtain ⟨x, hx⟩ := hne
  rw [← (N.path_spec J hJ x hx).1]
  exact cover_in N hJ x hx 0

section

variable (hd : F.DistInducesTopology) (G : F.ShortGeodesics) {k : Type} [Field k]
  (hom : HomotopyInvariance k) (N : F.GoodCover)

theorem half_pos' : (0 : ℝ) < 1 / 2 := by norm_num

theorem half_lt' : (1 : ℝ) / 2 < 1 := by norm_num

include hd G hom in
/-- The maps from the pieces to the based loops, with one bound for all lengths. -/
theorem exists_maps [SimplyConnectedSpace M] (o : M) :
    ∃ (φ : N.ι → M → F.PathSpace) (K : ℝ), 0 ≤ K ∧
      (∀ i, Fam (N.O i) {o} K (φ i)) ∧
      (∀ i i', ∀ D R : Set (F.PathTo o), D ⊆ PV F o (N.O i ∩ N.O i') → Above {o} K D R →
        HomEq k (att (1 / 2) (φ i)) (att (1 / 2) (φ i')) D R) ∧
      (∀ i, o ∈ N.O i → ∀ D R : Set (F.PathTo o), D ⊆ PV F o {o} → Above {o} K D R →
        HomEq k (att (1 / 2) (φ i)) (fun ξ ↦ ξ) D R) ∧
      (∀ J : Finset N.ι, J.Nonempty → (interO N J).Nonempty → ∃ i ∈ J, ∃ β : F.PathSpace,
        β.1 1 = o ∧ β.1 0 ∈ interO N J ∧ F.plen β ≤ K ∧
        ∀ D R : Set (F.PathTo o), D ⊆ PV F o (interO N J) → Above (interO N J) K D R →
          HomEq k (fun ξ ↦ att (1 / 2) (fun _ ↦ β) (att (1 / 2) (φ i) ξ)) (fun ξ ↦ ξ) D R) := by
  classical
  have := N.fin
  have : PathConnectedSpace M := inferInstance
  choose α hα using fun i : N.ι ↦ G.nonempty_between hd o (N.center {i})
  let φ : N.ι → M → F.PathSpace := fun i x ↦ F.cat (1 / 2) (α i) (N.path {i} x)
  have hφ : ∀ i, Fam (N.O i) {o} (F.plen (α i) + N.bound) (φ i) := fun i ↦ by
    have h := (cover_fam N (Finset.singleton_nonempty i)).cat half_pos' half_lt' (hα i).2
    rwa [interO_single, (hα i).1] at h
  -- a bound for the lengths
  obtain ⟨K1, hK1, h1⟩ := exists_bound (fun i K ↦ Fam (N.O i) {o} K (φ i))
    (fun i K K' h h' ↦ h'.mono subset_rfl subset_rfl h)
    fun i ↦ ⟨max 0 (F.plen (α i) + N.bound), le_max_left _ _,
      (hφ i).mono subset_rfl subset_rfl (le_max_right _ _)⟩
  -- two members of the cover
  obtain ⟨K2, hK2, h2⟩ := exists_bound (α := N.ι × N.ι) (fun q K ↦ ∀ D R : Set (F.PathTo o),
      D ⊆ PV F o (N.O q.1 ∩ N.O q.2) → Above {o} K D R →
        HomEq k (att (1 / 2) (φ q.1)) (att (1 / 2) (φ q.2)) D R)
    (fun q K K' h h' D R hD hR ↦ h' D R hD (hR.mono h)) fun q ↦ by
      have hJ : ({q.1, q.2} : Finset N.ι).Nonempty := ⟨q.1, by simp⟩
      have hs : interO N {q.1, q.2} = N.O q.1 ∩ N.O q.2 := by
        unfold interO
        rw [Finset.set_biInter_insert, Finset.set_biInter_singleton]
      have hc := cover_fam N hJ
      have hi := cover_in N hJ
      rw [hs] at hc hi
      exact homEq_any hd hom G (Set.mem_singleton o) hc hi
        ((h1 q.1).mono Set.inter_subset_left subset_rfl le_rfl)
        ((h1 q.2).mono Set.inter_subset_right subset_rfl le_rfl) half_pos' half_lt'
  -- the constant path at `o`
  have hcst : Fam (F := F) {o} {o} 0 fun _ ↦ cst F o := by
    refine ⟨continuousOn_const, fun x hx ↦ (Set.mem_singleton_iff.1 hx).symm, fun _ _ ↦ rfl,
      fun _ _ ↦ le_of_eq ?_⟩
    have : V (cd F.dist (pc (cst F o).1)) 0 1 = 0 := V_zero fun u v _ _ _ ↦ by
      simp [cd, pc, cst, F.dist_self']
    rw [plen, pl, lam, this, ENNReal.toReal_zero]
  have hcin : ∀ x ∈ ({o} : Set M), ∀ t, ((fun _ : M ↦ cst F o) x).1 t ∈ ({o} : Set M) :=
    fun _ _ _ ↦ rfl
  obtain ⟨K3, hK3, h3⟩ := exists_bound (fun i K ↦ o ∈ N.O i → ∀ D R : Set (F.PathTo o),
      D ⊆ PV F o {o} → Above {o} K D R → HomEq k (att (1 / 2) (φ i)) (fun ξ ↦ ξ) D R)
    (fun i K K' h h' ho D R hD hR ↦ h' ho D R hD (hR.mono h)) fun i ↦ by
      by_cases ho : o ∈ N.O i
      · obtain ⟨K', hK', h⟩ := homEq_any hd hom G (Set.mem_singleton o) hcst hcin
          ((h1 i).mono (Set.singleton_subset_iff.2 ho) subset_rfl le_rfl)
          (hcst.mono subset_rfl subset_rfl hK1) half_pos' half_lt'
        exact ⟨K', hK', fun _ D R hD hR ↦ (h D R hD hR).trans
          (homEq_inside hd hom hcst hcin half_pos' half_lt' hD (hR.mono hK'))⟩
      · exact ⟨0, le_rfl, fun h ↦ absurd h ho⟩
  -- the intersections
  obtain ⟨K4, hK4, h4⟩ := exists_bound (α := Finset N.ι) (fun J K ↦ J.Nonempty →
      (interO N J).Nonempty → ∃ i ∈ J, ∃ β : F.PathSpace,
        β.1 1 = o ∧ β.1 0 ∈ interO N J ∧ F.plen β ≤ K ∧
        ∀ D R : Set (F.PathTo o), D ⊆ PV F o (interO N J) → Above (interO N J) K D R →
          HomEq k (fun ξ ↦ att (1 / 2) (fun _ ↦ β) (att (1 / 2) (φ i) ξ)) (fun ξ ↦ ξ) D R)
    (fun J K K' h h' hJ hne ↦ by
      obtain ⟨i, hi, β, b1, b2, b3, b4⟩ := h' hJ hne
      exact ⟨i, hi, β, b1, b2, b3.trans h, fun D R hD hR ↦ b4 D R hD (hR.mono h)⟩) fun J ↦ by
      by_cases hJ : J.Nonempty ∧ (interO N J).Nonempty
      · obtain ⟨i, hi⟩ := hJ.1
        obtain ⟨β, hβ⟩ := G.nonempty_between hd (N.center J) o
        have hq0 : (0 : ℝ) < 2 / 3 := by norm_num
        have hq1 : (2 : ℝ) / 3 < 1 := by norm_num
        have hp0 : (0 : ℝ) < 3 / 4 := by norm_num
        have hp1 : (3 : ℝ) / 4 < 1 := by norm_num
        have hcJ := cover_fam N hJ.1
        have hcm := center_mem N hJ.1 hJ.2
        have hiJ := (h1 i).mono (interO_sub N hi) subset_rfl le_rfl
        have hf := hiJ.cat hq0 hq1 hβ.2
        rw [hβ.1] at hf
        have hK5 : 0 ≤ F.plen β + K1 := add_nonneg (F.plen_nonneg _) hK1
        obtain ⟨K', hK', h⟩ := homEq_any hd hom G hcm hcJ (cover_in N hJ.1)
          (hf.mono subset_rfl subset_rfl (le_max_left _ N.bound))
          (hcJ.mono subset_rfl subset_rfl (le_max_right (F.plen β + K1) _)) hp0 hp1
        set K6 := max K' (max (F.plen β + K1) N.bound) with hK6
        have g1 : K' ≤ K6 := le_max_left _ _
        have g2 : F.plen β + K1 ≤ K6 := (le_max_left _ _).trans (le_max_right _ _)
        have g3 : N.bound ≤ K6 := (le_max_right _ _).trans (le_max_right _ _)
        refine ⟨K6, hK'.trans g1, fun _ _ ↦ ⟨i, hi, β, hβ.2, by rw [hβ.1]; exact hcm,
          by linarith, fun D R hD hR ↦ ?_⟩⟩
        have hfW : Fam (interO N J) (interO N J) (F.plen β + K1)
            fun x ↦ F.cat (2 / 3) β (φ i x) :=
          hf.mono subset_rfl (Set.singleton_subset_iff.2 hcm) le_rfl
        have e1 : HomEq k (att (3 / 4) fun x ↦ F.cat (2 / 3) β (φ i x))
            (fun ξ ↦ att (1 / 2) (fun _ ↦ β) (att (1 / 2) (φ i) ξ)) D R :=
          HomEq.of_eq (hfW.ok hp0 hp1 hD (hR.mono g2)) fun ξ hξ ↦
            (att_att (hiJ.fin _ (hD hξ)) (hβ.2.trans (hiJ.ini _ (hD hξ)).symm)).symm
        exact e1.symm.trans ((h D R hD (hR.mono g1)).trans (homEq_inside hd hom
          (hcJ.mono subset_rfl (Set.singleton_subset_iff.2 hcm) le_rfl) (cover_in N hJ.1) hp0 hp1
          hD (hR.mono g3)))
      · exact ⟨0, le_rfl, fun a b ↦ absurd ⟨a, b⟩ hJ⟩
  refine ⟨φ, K1 + K2 + K3 + K4, by positivity, fun i ↦ (h1 i).mono subset_rfl subset_rfl
    (by linarith), fun i i' D R hD hR ↦ h2 (i, i') D R hD (hR.mono (by linarith)),
    fun i ho D R hD hR ↦ h3 i ho D R hD (hR.mono (by linarith)), fun J hJ hne ↦ ?_⟩
  obtain ⟨i, hi, β, b1, b2, b3, b4⟩ := h4 J hJ hne
  exact ⟨i, hi, β, b1, b2, by linarith, fun D R hD hR ↦ b4 D R hD (hR.mono (by linarith))⟩

theorem below_PV_sub (V : Set M) (a : ℝ) : below (tlen F o) (PV F o V) a ⊆ PV F o V :=
  Set.inter_subset_left

include hd G hom N in
/-- **Additive filling in each fixed degree**, for the paths from `o` to `o`. -/
theorem good_paths [T2Space M] [CompactSpace M] [SimplyConnectedSpace M] (o : M)
    (mv : MayerVietoris k (F.PathTo o)) (mc : ManifoldCompactImage k) (j : ℕ) :
    Good k (tlen F o) (PV F o {o}) j := by
  classical
  have := N.fin
  have := Fintype.ofFinite N.ι
  obtain ⟨φ, K, hK, hfam, hpair, hbase, hret⟩ := exists_maps hd G hom N o
  have hlen := isOpen_tlen (F := F) (o := o) hd
  have hnn : ∀ ξ, 0 ≤ tlen F o ξ := tlen_nonneg
  have cs : LevelSupport k (tlen F o) := levelSupport hlen
  -- the maps on the levels
  have okf : ∀ i a, Ok (att (1 / 2) (φ i)) (below (tlen F o) (PV F o (N.O i)) a)
      (below (tlen F o) (PV F o {o}) (a + K)) := fun i a ↦
    (hfam i).ok half_pos' half_lt' (below_PV_sub _ _) (above_below _ _ le_rfl)
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  -- the intersections inherit the properties of the based loops
  have hgood : ∀ J : Finset N.ι, J.Nonempty → ∀ i < j, Good k (tlen F o) (PV F o (interO N J)) i := by
    intro J hJ i hij
    rcases (interO N J).eq_empty_or_nonempty with he | hne
    · refine good_empty ?_ i
      rw [he]; exact Set.eq_empty_of_forall_notMem fun ξ hξ ↦ hξ
    obtain ⟨i₀, hi₀, β, b1, b2, b3, b4⟩ := hret J hJ hne
    have hfJ : Fam (interO N J) {o} K (φ i₀) := (hfam i₀).mono (interO_sub N hi₀) subset_rfl le_rfl
    have hgJ : Fam ({o} : Set M) (interO N J) K fun _ ↦ β :=
      ⟨continuousOn_const, fun x hx ↦ b1.trans (Set.mem_singleton_iff.1 hx).symm, fun _ _ ↦ b2,
        fun _ _ ↦ b3⟩
    have okF : ∀ a, Ok (att (1 / 2) (φ i₀)) (below (tlen F o) (PV F o (interO N J)) a)
        (below (tlen F o) (PV F o {o}) (a + K)) := fun a ↦
      hfJ.ok half_pos' half_lt' (below_PV_sub _ _) (above_below _ _ le_rfl)
    have okG : ∀ a, Ok (att (1 / 2) fun _ ↦ β) (below (tlen F o) (PV F o {o}) a)
        (below (tlen F o) (PV F o (interO N J)) (a + K)) := fun a ↦
      hgJ.ok half_pos' half_lt' (below_PV_sub _ _) (above_below _ _ le_rfl)
    have okF' : Ok (att (1 / 2) (φ i₀)) (PV F o (interO N J)) (PV F o {o}) :=
      hfJ.ok half_pos' half_lt' subset_rfl (above_all _ _ _)
    have okG' : Ok (att (1 / 2) fun _ ↦ β) (PV F o {o}) (PV F o (interO N J)) :=
      hgJ.ok half_pos' half_lt' subset_rfl (above_all _ _ _)
    refine good_of_retract hK (fun a ↦ hm k _ (okF a) i) (fun a ↦ hm k _ (okG a) i)
      (hm k _ okF' i) (hm k _ okG' i) (fun a z ↦ ?_) (fun a b h h' z ↦ ?_) (fun a h z ↦ ?_)
      (fun z ↦ ?_) (ih i hij)
    · rw [hm_right (okF a) _ ((okF a).mono subset_rfl (below_PV_sub _ _)),
        hm_left okF' _ (okF'.mono (below_PV_sub _ _) subset_rfl)]
    · rw [hm_right (okG a) _ ((okG a).mono subset_rfl (below_mono _ subset_rfl h')),
        hm_left (okG b) _ ((okG b).mono (below_mono _ subset_rfl h) subset_rfl)]
    · obtain ⟨c1, c2, c3⟩ := b4 (below (tlen F o) (PV F o (interO N J)) a)
        (below (tlen F o) (PV F o (interO N J)) (a + K + K)) (below_PV_sub _ _)
        (above_below _ _ (by linarith))
      rw [hm_comp]
      exact (c3 i z).trans (hm_incl _ c2 i z)
    · obtain ⟨c1, c2, c3⟩ := b4 (PV F o (interO N J)) (PV F o (interO N J)) subset_rfl
        (above_all _ _ _)
      rw [hm_comp]
      exact ((c3 i z).trans (hm_incl subset_rfl c2 i z)).trans (map_self _ z)
  -- the family of all intersections
  let 𝔅 : Set (Set (F.PathTo o)) := {Y | ∃ J : Finset N.ι, J.Nonempty ∧ Y = PV F o (interO N J)}
  obtain ⟨i0, hi0⟩ := N.cover o
  have hT : PV F o {o} ⊆ PV F o (N.O i0) := fun ξ hξ ↦ by
    have h1 : st ξ = o := hξ
    change st ξ ∈ N.O i0
    rw [h1]; exact hi0
  have ok1 : ∀ a b : ℝ, 0 < b → Ok (tailP (1 : ℝ)) (below (tlen F o) (PV F o {o}) a)
      (below (tlen F o) (PV F o {o}) b) := fun a b hb ↦ by
    obtain ⟨-, c2, -⟩ := homEq_contract (F := F) (o := o) hd hom a
    refine ⟨c2.1.mono (below_mono _ (Set.subset_univ _) le_rfl), fun ξ hξ ↦ ⟨?_, ?_⟩⟩
    · change st _ = o
      rw [st_tailP zero_le_one le_rfl, pc_one]; exact ξ.2
    · change tlen F o _ < b
      rw [tlen, tailP_val zero_le_one le_rfl, F.plen_sub zero_le_one le_rfl le_rfl,
        V_self (cd_self F.dist_self' _ _), ENNReal.toReal_zero]
      exact hb
  obtain ⟨K', hK', hbd⟩ := bounded_gen (A := fun i ↦ PV F o (N.O i)) (T := PV F o {o}) (j := j)
    (K0 := K) (fun i a ↦ hm k _ (okf i a) j)
    (fun i a b h h' x ↦ by
      rw [hm_right (okf i a) _ ((okf i a).mono subset_rfl (below_mono _ subset_rfl h')),
        hm_left (okf i b) _ ((okf i b).mono (below_mono _ subset_rfl h) subset_rfl)])
    (fun i i' a x ↦ by
      obtain ⟨c1, c2, c3⟩ := hpair i i' (below (tlen F o) (PV F o (N.O i) ∩ PV F o (N.O i')) a)
        (below (tlen F o) (PV F o {o}) (a + K)) (fun ξ hξ ↦ hξ.1)
        (above_below (N.O i ∩ N.O i') {o} le_rfl)
      rw [hm_left (okf i a) _ c1, hm_left (okf i' a) _ c2]
      exact c3 j x)
    mv hlen hnn cs (fun i ↦ isOpen_PV (N.isOpen i)) 𝔅
    (by
      rintro _ ⟨J, -, rfl⟩
      exact isOpen_PV (isOpen_biInter_finset fun i _ ↦ N.isOpen i))
    (by
      rintro _ ⟨J, hJ, rfl⟩ i
      refine ⟨insert i J, Finset.insert_nonempty _ _, ?_⟩
      ext ξ
      simp only [PV, interO, Finset.set_biInter_insert, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact and_comm)
    (fun i ↦ ⟨{i}, Finset.singleton_nonempty i, by rw [interO_single]⟩)
    (by
      rintro _ ⟨J, hJ, rfl⟩ i hi
      exact hgood J hJ i hi)
    hK (Finset.univ : Finset N.ι).toList i0
    (fun ξ ↦ (mem_U _).2 (by
      obtain ⟨i, hi⟩ := N.cover (st ξ)
      exact ⟨i, List.mem_cons_of_mem _ (Finset.mem_toList.2 (Finset.mem_univ i)), hi⟩))
    hT
    (fun a h x ↦ by
      obtain ⟨c1, c2, c3⟩ := hbase i0 hi0 (below (tlen F o) (PV F o {o}) a)
        (below (tlen F o) (PV F o {o}) (a + K)) (below_PV_sub _ _) (above_below _ _ le_rfl)
      rw [hm_left (okf i0 a) _ c1]
      exact (c3 j x).trans (hm_incl _ c2 j x))
    zero_le_one
    (fun a ha x ↦ by
      refine ⟨hm k _ (ok1 a 1 one_pos) j x, fun b hb h1 h2 ↦ ?_⟩
      obtain ⟨c1, c2, c3⟩ := homEq_contract (F := F) (o := o) hd hom a
      have hs := below_mono (tlen F o) (Set.subset_univ (PV F o {o})) (le_refl a)
      have hs' := below_mono (tlen F o) (subset_refl (Set.univ : Set (F.PathTo o))) h1
      have e := congrArg (setHomologyMap k hs' j) (c3 j (setHomologyMap k hs j x))
      rw [hm_incl subset_rfl, map_self, map_map, hm_left c2 hs (c2.mono hs subset_rfl),
        hm_right (c2.mono hs subset_rfl) hs' ((c2.mono hs subset_rfl).mono subset_rfl hs')] at e
      rw [e, hm_right (ok1 a 1 one_pos) _ ((ok1 a 1 one_pos).mono subset_rfl
        (below_mono _ (Set.subset_univ _) h2))])
  exact good_of_bounded hnn cs hK' hbd fun L ↦ by
    obtain ⟨L', h, h1, -⟩ := fixed_level (o := o) hd G hom mc L
    exact ⟨L', h, h1 j⟩

/-! ### Back to the based loops -/

/-- the loops based at `o` -/
def loopsAt (F : FinslerMetric n M) (o : M) : Set F.LoopSpace := {γ | γ.1 0 = o}

theorem ok_toP (a : ℝ) : Ok (toP o) (below F.realLength (loopsAt F o) a)
    (below (tlen F o) (PV F o {o}) a) :=
  ⟨continuousOn_toP.mono fun γ hγ ↦ hγ.1, fun γ hγ ↦ ⟨toP_mem hγ.1, by
    change tlen F o (toP o γ) < a
    rw [tlen_toP hγ.1]; exact hγ.2⟩⟩

theorem ok_toLoop (a : ℝ) : Ok toLoop (below (tlen F o) (PV F o {o}) a)
    (below F.realLength (loopsAt F o) a) :=
  ⟨continuousOn_toLoop.mono fun γ hγ ↦ hγ.1, fun γ hγ ↦ ⟨toLoop_zero hγ.1, by
    change F.realLength (toLoop γ) < a
    rw [length_toLoop hγ.1]; exact hγ.2⟩⟩

theorem ok_toP' : Ok (toP o) (loopsAt F o) (PV F o {o}) :=
  ⟨continuousOn_toP, fun _ hγ ↦ toP_mem hγ⟩

theorem ok_toLoop' : Ok toLoop (PV F o {o}) (loopsAt F o) :=
  ⟨continuousOn_toLoop, fun _ hγ ↦ toLoop_zero hγ⟩

/-- the inclusions of the levels of the based loops factor through the levels of the paths -/
theorem loop_factor {a b : ℝ} (h : a ≤ b) (j : ℕ)
    (z : setHomology k (below F.realLength (loopsAt F o) a) j) :
    setHomologyMap k (below_mono F.realLength (subset_refl (loopsAt F o)) h) j z =
      hm k _ (ok_toLoop b) j (setHomologyMap k (below_mono (tlen F o) (subset_refl (PV F o {o})) h) j
        (hm k _ (ok_toP a) j z)) := by
  have hs := below_mono (tlen F o) (subset_refl (PV F o {o})) h
  rw [hm_right (ok_toP a) hs ((ok_toP a).mono subset_rfl hs), hm_comp,
    ← hm_incl (below_mono F.realLength (subset_refl (loopsAt F o)) h)
      (ok_incl (below_mono F.realLength (subset_refl (loopsAt F o)) h))]
  exact hm_congr _ _ (fun γ hγ ↦ (toLoop_toP hγ.1).symm) j z

include hd G hom N in
/-- **Fixed level and fixed degree** for the based loops, over every field. -/
theorem based_filling_of_inputs [T2Space M] [CompactSpace M] [SimplyConnectedSpace M] (o : M)
    (mv : MayerVietoris k (F.PathTo o)) (mc : ManifoldCompactImage k) :
    (∀ a : ℝ, ∃ J : ℕ, ∀ j ≥ J, setHomologyMap k (Set.inter_subset_left :
      below F.realLength (loopsAt F o) a ⊆ loopsAt F o) j = 0) ∧
    ∀ b : ℕ, ∃ β ≥ (0 : ℝ), ∀ (a : ℝ) (z : setHomology k (below F.realLength (loopsAt F o) a) b),
      setHomologyMap k (Set.inter_subset_left :
        below F.realLength (loopsAt F o) a ⊆ loopsAt F o) b z = 0 →
      ∀ (h : below F.realLength (loopsAt F o) a ⊆ below F.realLength (loopsAt F o) (a + β)),
        setHomologyMap k h b z = 0 := by
  refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩
  · obtain ⟨L', h, -, J, hJ⟩ := fixed_level (o := o) hd G hom mc a
    refine ⟨J, fun j hj ↦ LinearMap.ext fun z ↦ ?_⟩
    have e := loop_factor (k := k) (F := F) (o := o) h j z
    rw [hJ j hj, LinearMap.zero_apply, map_zero] at e
    have := congrArg (setHomologyMap k (below_sub F.realLength (loopsAt F o) L') j) e
    exact (map_map _ _ _).symm.trans (this.trans (map_zero _))
  · obtain ⟨β, hβ0, hβ⟩ := (good_paths hd G hom N o mv mc b).1
    refine ⟨β, hβ0, fun a z hz h ↦ ?_⟩
    have hab : a ≤ a + β := by linarith
    have h1 : setHomologyMap k (below_sub (tlen F o) (PV F o {o}) a) b (hm k _ (ok_toP a) b z) =
        0 := by
      rw [hm_right (ok_toP a) _ ((ok_toP a).mono subset_rfl (below_PV_sub _ _)),
        ← hm_left (ok_toP' (F := F) (o := o)) (below_sub F.realLength (loopsAt F o) a)
          ((ok_toP a).mono subset_rfl (below_PV_sub _ _))]
      exact (congrArg (hm k _ ok_toP' b) hz).trans (map_zero _)
    have h2 := hβ a _ h1 (a + β) le_rfl (below_mono _ subset_rfl hab)
    have e := loop_factor (k := k) (F := F) (o := o) hab b z
    rw [h2, map_zero] at e
    exact e

end

end FinslerMetric

end RecipLen
