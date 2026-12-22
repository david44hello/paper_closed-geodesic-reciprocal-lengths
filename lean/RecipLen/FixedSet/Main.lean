-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.FixedSet.Free
public import RecipLen.LoopCross.Orbits

/-!
The Borel homology of a manifold relative to its fixed set, for the rotations of prime order,
vanishes in high degrees.
-/

@[expose] public section

open scoped Manifold ContDiff unitInterval Topology

noncomputable section

namespace RecipLen

section Group

variable {p : ℕ} {Y : Type} [MulAction circleIsometries Y]

/-- A subset which the generator preserves is invariant under the finite cyclic group. -/
theorem isInvariant_cyc (hp : 0 < p) {A : Set Y} (hA : ∀ y ∈ A, rotP p • y ∈ A) :
    IsInvariant (cyc p) A := by
  intro g hg y hy
  have := finite_cyc hp
  obtain ⟨n, rfl⟩ := (isOfFinOrder_iff_pow_eq_one.2 ⟨p, hp, rotP_pow hp⟩).mem_powers_iff_mem_zpowers.2 hg
  dsimp only
  induction n with
  | zero => simpa using hy
  | succ n ih => rw [pow_succ', mul_smul]; exact hA _ (ih ⟨n, by simp⟩)

/-- A point fixed by the generator is fixed by the group. -/
theorem smul_eq_of_mem_cyc {y : Y} (hy : rotP p • y = y) {g : circleIsometries} (hg : g ∈ cyc p) :
    g • y = y :=
  (Subgroup.zpowers_le (H := MulAction.stabilizer circleIsometries y)).2 hy hg

/-- For a prime `p` the group acts freely outside the fixed set of the generator. -/
theorem eq_one_of_smul_eq_cyc (hp : p.Prime) {y : Y} (hy : rotP p • y ≠ y) {g : circleIsometries}
    (hg : g ∈ cyc p) (h : g • y = y) : g = 1 := by
  have hord : orderOf (rotP p) = p := by
    refine ((Nat.dvd_prime hp).1 (orderOf_dvd_of_pow_eq_one (rotP_pow hp.pos))).resolve_left ?_
    intro h1
    exact hy (by rw [orderOf_eq_one_iff.1 h1, one_smul])
  have hcard : Fact (Nat.card (cyc p)).Prime := ⟨by rw [Nat.card_zpowers, hord]; exact hp⟩
  rcases ((MulAction.stabilizer circleIsometries y).subgroupOf
    (cyc p)).eq_bot_or_eq_top_of_prime_card with h1 | h1
  · have h2 : (⟨g, hg⟩ : cyc p) ∈ (MulAction.stabilizer circleIsometries y).subgroupOf (cyc p) :=
      Subgroup.mem_subgroupOf.2 h
    rw [h1, Subgroup.mem_bot] at h2
    exact congrArg Subtype.val h2
  · have h2 : (⟨rotP p, Subgroup.mem_zpowers _⟩ : cyc p) ∈
        (MulAction.stabilizer circleIsometries y).subgroupOf (cyc p) := h1 ▸ Subgroup.mem_top _
    exact absurd (Subgroup.mem_subgroupOf.1 h2) hy

/-- If the generator acts smoothly then so does the group. -/
theorem contMDiff_cyc [TopologicalSpace Y] (hp : 0 < p) {P : Set Y} {N : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin N)) P] (iP : IsInvariant (cyc p) P)
    (hP : ∀ y ∈ P, rotP p • y ∈ P)
    (hsm : ContMDiff (𝓡 N) (𝓡 N) ∞ (fun y : P ↦ (⟨rotP p • y.1, hP y.1 y.2⟩ : P))) :
    letI := subsetAction iP
    ∀ g : cyc p, ContMDiff (𝓡 N) (𝓡 N) ∞ fun x : P ↦ g • x := by
  let := subsetAction iP
  rintro ⟨g, hg⟩
  have := finite_cyc hp
  obtain ⟨n, rfl⟩ := (isOfFinOrder_iff_pow_eq_one.2 ⟨p, hp, rotP_pow hp⟩).mem_powers_iff_mem_zpowers.2 hg
  induction n with
  | zero =>
    have e : (fun x : P ↦ (⟨(fun n ↦ rotP p ^ n) 0, hg⟩ : cyc p) • x) = id := funext fun x ↦
      Subtype.ext ((congrArg (· • x.1) (pow_zero (rotP p))).trans (one_smul _ x.1))
    rw [e]; exact contMDiff_id
  | succ n ih =>
    have hn : rotP p ^ n ∈ cyc p := (cyc p).pow_mem (Subgroup.mem_zpowers _) n
    have e : (fun x : P ↦ (⟨(fun n ↦ rotP p ^ n) (n + 1), hg⟩ : cyc p) • x) =
        (fun y : P ↦ (⟨rotP p • y.1, hP y.1 y.2⟩ : P)) ∘
          fun x : P ↦ (⟨rotP p ^ n, hn⟩ : cyc p) • x := funext fun x ↦
      Subtype.ext ((congrArg (· • x.1) (pow_succ' (rotP p) n)).trans (mul_smul _ _ x.1))
    rw [e]; exact hsm.comp (ih hn)

end Group

/-- **Step 2.** Excision of the closed part `P ∖ U ⊆ W` for invariant subsets `W`, `U` of `P` which
are open in `P` and cover it. -/
theorem subsingleton_excise {k : Type} [Field k] (hexc : Excision k) {G : Subgroup circleIsometries}
    {Y : Type} [TopologicalSpace Y] [MulAction circleIsometries Y]
    [ContinuousConstSMul circleIsometries Y] {P W F : Set Y} (iP : IsInvariant G P)
    (iU : IsInvariant G (P \ F)) (hWP : W ⊆ P) (hSW : P ∩ F ⊆ W)
    (hWo : IsOpen {y : P | y.1 ∈ W}) (hUo : IsOpen {y : P | y.1 ∈ P \ F}) (q : ℕ)
    (h : Subsingleton (borelHomology G k (Set.sdiff_subset_sdiff_left hWP : W \ F ⊆ P \ F) q)) :
    Subsingleton (borelHomology G k hWP q) := by
  have hun : Borel.above G P = Borel.above G W ∪ Borel.above G (P \ F) := by
    rw [← above_union]
    congr 1
    ext y
    by_cases hy : y ∈ F
    · exact ⟨fun h ↦ .inl (hSW ⟨h, hy⟩), fun h ↦ h.elim (fun h ↦ hWP h) fun h ↦ h.1⟩
    · exact ⟨fun h ↦ .inr ⟨h, hy⟩, fun h ↦ h.elim (fun h ↦ hWP h) fun h ↦ h.1⟩
  have hin : Borel.above G (W \ F) = Borel.above G W ∩ Borel.above G (P \ F) := by
    rw [above_inter iU]
    congr 1
    ext y
    exact ⟨fun h ↦ ⟨h.1, hWP h.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
  have hrel : ∀ {A : Set Y}, A ⊆ P → IsOpen {y : P | y.1 ∈ A} → ∃ A' : Set Y, IsOpen A' ∧
      Borel.above G A = (Borel.above G W ∪ Borel.above G (P \ F)) ∩ Borel.above G A' := by
    intro A hA hAo
    obtain ⟨A', hA', e⟩ := isOpen_induced_iff.1 hAo
    refine ⟨A', hA', ?_⟩
    rw [← hun, Set.inter_comm, above_inter iP]
    congr 1
    ext y
    exact ⟨fun h ↦ ⟨(Set.ext_iff.1 e ⟨y, hA h⟩).2 h, hA h⟩,
      fun h ↦ (Set.ext_iff.1 e ⟨y, h.2⟩).1 h.1⟩
  obtain ⟨W', hW', eW⟩ := hrel hWP hWo
  obtain ⟨U', hU', eU⟩ := hrel Set.sdiff_subset hUo
  have h0 := hexc.relative (isOpen_above (G := G) hW') (isOpen_above (G := G) hU') eW eU q
  have key : ∀ (S' T' : Set (Borel G Y)) (_ : S' = Borel.above G W ∩ Borel.above G (P \ F))
      (_ : T' = Borel.above G W ∪ Borel.above G (P \ F)) (a : S' ⊆ Borel.above G (P \ F))
      (b : Borel.above G W ⊆ T'), Subsingleton (relHomology k a q) →
        Subsingleton (relHomology k b q) := by
    rintro _ _ rfl rfl a b h
    exact h0.2.subsingleton
  exact key _ _ hin hun _ _ h

variable {k : Type} [Field k]

/-- **The Borel groups of a manifold relative to its fixed set.** Let the cyclic group of prime order
`p` act smoothly on the `N`-manifold `P`. Then the Borel groups of `(P, P^G)` vanish in all degrees
`q > N + 1`. Compare `FixedSetHighDegrees`, which asks for `q > N`; for large degrees there is no
difference. -/
theorem fixedSetHighDegrees (hom : HomotopyInvariance k) (hexc : Excision k) (htube : FixedSetTube)
    (hman : ManifoldHomologyAbove k) {p : ℕ} (hp : p.Prime)
    (Y : Type) [TopologicalSpace Y] [MulAction circleIsometries Y]
    [ContinuousConstSMul circleIsometries Y] (P : Set Y) (N : ℕ)
    [ChartedSpace (EuclideanSpace ℝ (Fin N)) P] [IsManifold (𝓡 N) ∞ P] [T2Space P]
    [SecondCountableTopology P] (hP : ∀ y ∈ P, rotP p • y ∈ P)
    (hsm : ContMDiff (𝓡 N) (𝓡 N) ∞ (fun y : P ↦ (⟨rotP p • y.1, hP y.1 y.2⟩ : P))) :
    ∀ q > N + 1, Subsingleton (borelHomology (cyc p) k
      (Set.inter_subset_left : P ∩ MulAction.fixedBy Y (rotP p) ⊆ P) q) := by
  intro q hq
  have hfin := finite_cyc hp.pos
  have iP : IsInvariant (cyc p) P := isInvariant_cyc hp.pos hP
  let := subsetAction iP
  set F : Set Y := MulAction.fixedBy Y (rotP p) with hF
  have hfix : ∀ x : P, x ∈ MulAction.fixedPoints (cyc p) P ↔ x.1 ∈ F := fun x ↦
    ⟨fun h ↦ congrArg Subtype.val (h ⟨rotP p, Subgroup.mem_zpowers _⟩),
      fun h g ↦ Subtype.ext (smul_eq_of_mem_cyc h g.2)⟩
  obtain ⟨W₀, hW₀, K, hWo, hFW, K0, K1, KF, Keq⟩ := htube (cyc p) N P (contMDiff_cyc hp.pos iP hP hsm)
  -- the sets
  let i : C(W₀, Y) := ⟨fun w ↦ w.1.1, by fun_prop⟩
  let W : Set Y := Subtype.val '' W₀
  have hiW : Set.range i = W := by
    ext y
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨w.1, w.2, hw⟩, fun ⟨x, hx, h⟩ ↦ ⟨⟨x, hx⟩, h⟩⟩
  have hWP : W ⊆ P := by rintro _ ⟨x, -, rfl⟩; exact x.2
  have hSW : P ∩ F ⊆ W := fun y hy ↦ ⟨⟨y, hy.1⟩, hFW ((hfix ⟨y, hy.1⟩).2 hy.2), rfl⟩
  have iW : IsInvariant (cyc p) W := by
    rintro g hg _ ⟨x, hx, rfl⟩
    exact ⟨_, hW₀ ⟨g, hg⟩ x hx, rfl⟩
  have iF : IsInvariant (cyc p) F := isInvariant_cyc hp.pos fun y hy ↦ by
    change rotP p • rotP p • y = rotP p • y
    rw [show rotP p • y = y from hy, show rotP p • y = y from hy]
  have iU : IsInvariant (cyc p) (P \ F) := iP.inter iF.compl
  have iV : IsInvariant (cyc p) (W \ F) := iW.inter iF.compl
  have hVU : W \ F ⊆ P \ F := Set.sdiff_subset_sdiff_left hWP
  have hFc : IsOpen {y : P | y.1 ∉ F} := by
    have h : IsClosed {y : P | (⟨rotP p • y.1, hP y.1 y.2⟩ : P) = y} :=
      isClosed_eq hsm.continuous continuous_id
    convert h.isOpen_compl using 1
    ext y
    exact not_congr ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  have hUo : IsOpen {y : P | y.1 ∈ P \ F} := by
    convert hFc using 1
    ext y
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨y.2, h⟩⟩
  have hWo' : IsOpen {y : P | y.1 ∈ W} := by
    convert hWo using 1
    ext y
    exact ⟨fun ⟨x, hx, h1⟩ ↦ by rwa [← Subtype.ext h1], fun h ↦ ⟨y, h, rfl⟩⟩
  have hVo : IsOpen {y : P | y.1 ∈ W \ F} := hWo'.inter hFc
  have hfree : ∀ g ∈ cyc p, ∀ y ∈ P \ F, g • y = y → g = 1 := fun g hg y hy h ↦
    eq_one_of_smul_eq_cyc hp hy.2 hg h
  -- step 1
  have h1 := subsingleton_of_retraction (cyc p) i hiW hom
    (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal) iW hSW (iP.inter iF) K K0
    (fun x ↦ ⟨(K (1, x)).1.2, (hfix _).1 (K1 x)⟩)
    (fun s x hx ↦ by rw [KF s x ((hfix _).2 hx.2)]; exact hx)
    (fun g hg s x x' h ↦ by
      have e : x' = ⟨(⟨g, hg⟩ : cyc p) • x.1, hW₀ ⟨g, hg⟩ x.1 x.2⟩ := Subtype.ext (Subtype.ext h)
      rw [e]
      exact congrArg Subtype.val (Keq ⟨g, hg⟩ s x)) q
  -- steps 3 and 4
  have h2 : Subsingleton (borelHomology (cyc p) k hVU q) := by
    obtain ⟨q, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    exact subsingleton_of_absolute _ q
      (subsingleton_of_free_open (N := N) hom hman Set.sdiff_subset hUo iU hfree (by omega))
      (subsingleton_of_free_open (N := N) hom hman (Set.sdiff_subset.trans hWP) hVo iV
        (fun g hg y hy ↦ hfree g hg y (hVU hy)) (by omega))
  -- step 2
  have h3 : Subsingleton (borelHomology (cyc p) k hWP q) :=
    subsingleton_excise hexc iP iU hWP hSW hWo' hUo q h2
  exact subsingleton_triple _ _ q h1 h3

end RecipLen
