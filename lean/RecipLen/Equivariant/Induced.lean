-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Equivariant.Crossing

/-!
An orbit of closed pieces: the Borel groups for `G` of the whole orbit are those of one piece for
the subgroup `H` that keeps it.
-/

@[expose] public section

noncomputable section

namespace RecipLen

variable {G H : Subgroup circleIsometries} {Y : Type} [TopologicalSpace Y]
  [MulAction circleIsometries Y] [ContinuousConstSMul circleIsometries Y]

/-- The `G`-orbit of a subset. -/
def orbitSet (G : Subgroup circleIsometries) (S : Set Y) : Set Y := {y | ∃ g ∈ G, ∃ s ∈ S, g • s = y}

omit [TopologicalSpace Y] [ContinuousConstSMul circleIsometries Y] in
theorem subset_orbitSet (S : Set Y) : S ⊆ orbitSet G S := fun s hs ↦ ⟨1, G.one_mem, s, hs, one_smul _ s⟩

omit [TopologicalSpace Y] [ContinuousConstSMul circleIsometries Y] in
theorem isInvariant_orbitSet (S : Set Y) : IsInvariant G (orbitSet G S) := by
  rintro g hg _ ⟨g', hg', s, hs, rfl⟩
  exact ⟨g * g', G.mul_mem hg hg', s, hs, mul_smul _ _ _⟩

theorem isOpen_orbitSet {W : Set Y} (hW : IsOpen W) : IsOpen (orbitSet G W) := by
  have e : orbitSet G W = ⋃ g ∈ G, (fun y : Y ↦ g • y) '' W := by
    ext y; simp [orbitSet]
  rw [e]
  exact isOpen_biUnion fun g _ ↦ (Homeomorph.smul g).isOpenMap _ hW

omit [TopologicalSpace Y] [ContinuousConstSMul circleIsometries Y] in
theorem IsInvariant.mono {A : Set Y} (h : IsInvariant G A) (hHG : H ≤ G) : IsInvariant H A :=
  fun g hg ↦ h g (hHG hg)

omit [TopologicalSpace Y] [ContinuousConstSMul circleIsometries Y] in
theorem IsInvariant.union {A B : Set Y} (hA : IsInvariant G A) (hB : IsInvariant G B) :
    IsInvariant G (A ∪ B) := fun g hg y hy ↦ hy.imp (hA g hg y) (hB g hg y)

omit [TopologicalSpace Y] [ContinuousConstSMul circleIsometries Y] in
theorem IsInvariant.inter {A B : Set Y} (hA : IsInvariant G A) (hB : IsInvariant G B) :
    IsInvariant G (A ∩ B) := fun g hg y hy ↦ ⟨hA g hg y hy.1, hB g hg y hy.2⟩

omit [TopologicalSpace Y] [ContinuousConstSMul circleIsometries Y] in
theorem above_inter {A B : Set Y} (hB : IsInvariant G B) :
    Borel.above G A ∩ Borel.above G B = Borel.above G (A ∩ B) := by
  ext z
  constructor
  · rintro ⟨⟨e, y, hy, rfl⟩, h⟩
    exact ⟨e, y, ⟨hy, (Borel.mk_mem_above G hB).1 h⟩, rfl⟩
  · rintro ⟨e, y, hy, rfl⟩
    exact ⟨⟨e, y, hy.1, rfl⟩, ⟨e, y, hy.2, rfl⟩⟩

theorem isOpen_above {A : Set Y} (hc : IsOpen A) : IsOpen (Borel.above G A) := by
  have e : Borel.above G A = (fun p : RoundCircles × Y ↦ Borel.mk G p.1 p.2) ''
      (Set.univ ×ˢ A) := by
    ext z
    constructor
    · rintro ⟨x, y, hy, rfl⟩
      exact ⟨(x, y), ⟨trivial, hy⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨-, hy⟩, rfl⟩
      exact ⟨x, y, hy, rfl⟩
  rw [e]
  exact Borel.isOpenMap_mk G _ (isOpen_univ.prod hc)

/-- Excision near a closed piece, in a Borel space. -/
theorem excise_piece {k : Type} [Field k] (hexc : Excision k) {A S W : Set Y} (iA : IsInvariant G A)
    (iS : IsInvariant G S) (iW : IsInvariant G W) (hS : IsClosed S) (hW : IsOpen W) (hSW : S ⊆ W)
    (hd : Disjoint A S) (j : ℕ) :
    Function.Bijective (relHomologyMap k
      (Borel.above_mono G (Set.inter_subset_inter_left W Set.subset_union_left :
        A ∩ W ⊆ (A ∪ S) ∩ W))
      (Borel.above_mono G (Set.subset_union_left : A ⊆ A ∪ S))
      (Borel.above_mono G Set.inter_subset_left) (Borel.above_mono G Set.inter_subset_left) j) := by
  have iAS := iA.union iS
  have hun : Borel.above G A ∪ Borel.above G ((A ∪ S) ∩ W) = Borel.above G (A ∪ S) := by
    rw [← above_union]
    congr 1
    ext y
    constructor
    · rintro (h | h)
      · exact .inl h
      · exact h.1
    · rintro (h | h)
      · exact .inl h
      · exact .inr ⟨.inr h, hSW h⟩
  have hin : Borel.above G A ∩ Borel.above G ((A ∪ S) ∩ W) = Borel.above G (A ∩ W) := by
    rw [above_inter (iAS.inter iW)]
    congr 1
    ext y
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, .inl h.1, h.2⟩⟩
  have hP : Borel.above G A = (Borel.above G A ∪ Borel.above G ((A ∪ S) ∩ W)) ∩
      Borel.above G Sᶜ := by
    rw [hun, above_inter iS.compl]
    congr 1
    ext y
    constructor
    · exact fun h ↦ ⟨.inl h, Set.disjoint_left.1 hd h⟩
    · rintro ⟨h | h, h'⟩
      · exact h
      · exact absurd h h'
  have hQ : Borel.above G ((A ∪ S) ∩ W) = (Borel.above G A ∪ Borel.above G ((A ∪ S) ∩ W)) ∩
      Borel.above G W := by
    rw [hun, above_inter iW]
  have h := hexc.relative (isOpen_above (G := G) hS.isOpen_compl) (isOpen_above (G := G) hW) hP hQ j
  have key : ∀ (S' T' : Set (Borel G Y)) (_ : S' = Borel.above G A ∩ Borel.above G ((A ∪ S) ∩ W))
      (_ : T' = Borel.above G A ∪ Borel.above G ((A ∪ S) ∩ W))
      (a : S' ⊆ Borel.above G ((A ∪ S) ∩ W)) (b : Borel.above G A ⊆ T') (c : S' ⊆ Borel.above G A)
      (d : Borel.above G ((A ∪ S) ∩ W) ⊆ T'), Function.Bijective (relHomologyMap k a b c d j) := by
    rintro _ _ rfl rfl _ _ _ _; exact h
  exact key _ _ hin.symm hun.symm _ _ _ _

section Induced

variable (hHG : H ≤ G) {W : Set Y} (hW : IsOpen W) (iW : IsInvariant H W)
  (hfree : ∀ g ∈ G, g ∉ H → ∀ y ∈ W, g • y ∉ W)

theorem isOpenMap_proj : IsOpenMap (Borel.proj (Y := Y) hHG) := by
  intro U hU
  have h := Borel.isOpenMap_mk G _ (hU.preimage (Borel.continuous_mk H (Y := Y)))
  convert h using 1
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨⟨e, y⟩, rfl⟩ := Borel.mk_surjective H w
    exact ⟨(e, y), hw, rfl⟩
  · rintro ⟨⟨e, y⟩, hw, rfl⟩
    exact ⟨Borel.mk H e y, hw, rfl⟩

include hfree in
theorem proj_injOn : Set.InjOn (Borel.proj (Y := Y) hHG) (Borel.above H W) := by
  rintro _ ⟨e, y, hy, rfl⟩ _ ⟨e', y', hy', rfl⟩ h
  obtain ⟨g, hg, h1, h2⟩ := (Borel.mk_eq_iff G).1 (h : Borel.mk G e y = Borel.mk G e' y')
  by_cases hgH : g ∈ H
  · exact (Borel.mk_eq_iff H).2 ⟨g, hgH, h1, h2⟩
  · exact absurd (h2 ▸ hy) (hfree g hg hgH y' hy')

omit [ContinuousConstSMul circleIsometries Y] in
theorem mapsTo_proj_orbit (z : Borel.above H W) :
    Borel.proj (Y := Y) hHG z.1 ∈ Borel.above G (orbitSet G W) := by
  obtain ⟨_, e, y, hy, rfl⟩ := z
  exact ⟨e, y, subset_orbitSet W hy, rfl⟩

/-- The projection over an open set whose translates are disjoint is a homeomorphism onto the part
over the orbit. -/
def projHomeo : Borel.above H W ≃ₜ Borel.above G (orbitSet G W) :=
  let φ : Borel.above H W → Borel.above G (orbitSet G W) := fun z ↦
    ⟨Borel.proj hHG z.1, mapsTo_proj_orbit hHG z⟩
  have hc : Continuous φ := ((Borel.proj hHG).continuous.comp continuous_subtype_val).subtype_mk _
  have hb : Function.Bijective φ := by
    constructor
    · intro z z' h
      exact Subtype.ext (proj_injOn hHG hfree z.2 z'.2 (congrArg Subtype.val h))
    · rintro ⟨_, e, _, ⟨g, hg, w, hw, rfl⟩, rfl⟩
      refine ⟨⟨Borel.mk H (g⁻¹ • e) w, _, w, hw, rfl⟩, Subtype.ext ?_⟩
      change Borel.mk G (g⁻¹ • e) w = Borel.mk G e (g • w)
      exact (Borel.mk_eq_iff G).2 ⟨g⁻¹, G.inv_mem hg, rfl, inv_smul_smul g w⟩
  have ho : IsOpenMap φ := by
    have h1 : IsOpenMap (Subtype.val ∘ φ) := (isOpenMap_proj hHG).comp
      (isOpen_above (G := H) hW).isOpenMap_subtype_val
    intro U hU
    have h2 := (h1 U hU).preimage (continuous_subtype_val (p := (· ∈ Borel.above G (orbitSet G W))))
    rwa [Set.image_comp, Set.preimage_image_eq _ Subtype.val_injective] at h2
  (Equiv.ofBijective φ hb).toHomeomorphOfContinuousOpen hc ho

theorem projHomeo_val (z : Borel.above H W) :
    (projHomeo hHG hW hfree z).1 = Borel.proj hHG z.1 := rfl

include hW iW hfree in
/-- **One piece for the whole orbit.** Let `A` be `G`-invariant, let `S` be a closed `H`-invariant
piece outside `A`, inside an open `H`-invariant set `W` that is disjoint from its translates by the
elements of `G` outside `H`. Then the projection from the Borel space of `H` to that of `G` is an
isomorphism from the group of `(A ∪ S, A)` to that of `(A ∪ G S, A)`. -/
theorem induced_bijective {k : Type} [Field k] (hexc : Excision k) {A S : Set Y}
    (iA : IsInvariant G A) (iS : IsInvariant H S) (hS : IsClosed S) (hO : IsClosed (orbitSet G S))
    (hSW : S ⊆ W) (hd : Disjoint A S) (j : ℕ) :
    Function.Bijective (relHomologyMapOf k (Borel.proj (Y := Y) hHG)
      (Borel.above_mono H (Set.subset_union_left : A ⊆ A ∪ S))
      (Borel.above_mono G (Set.subset_union_left : A ⊆ A ∪ orbitSet G S))
      (Borel.mapsTo_proj hHG A)
      ((Borel.mapsTo_proj hHG (A ∪ S)).mono_right (Borel.above_mono G
        (Set.union_subset_union_right A (subset_orbitSet S)))) j) := by
  have hdO : Disjoint A (orbitSet G S) := by
    rw [Set.disjoint_left]
    rintro _ hy ⟨g, hg, s, hs, rfl⟩
    have := iA g⁻¹ (G.inv_mem hg) _ hy
    rw [inv_smul_smul] at this
    exact Set.disjoint_left.1 hd this hs
  have b1 := excise_piece hexc (iA.mono hHG) iS iW hS hW hSW hd j
  have b2 := excise_piece hexc iA (isInvariant_orbitSet S) (isInvariant_orbitSet W) hO
    (isOpen_orbitSet (G := G) hW) (by
      rintro _ ⟨g, hg, s, hs, rfl⟩
      exact ⟨g, hg, s, hSW hs, rfl⟩) hdO j
  let θ := projHomeo hHG hW hfree
  -- the pieces near the orbit correspond
  have m1 : ∀ {T : Set Y} {T' : Set Y}, T ∩ W ⊆ T' → ∀ z ∈ Borel.above H (T ∩ W),
      Borel.proj (Y := Y) hHG z ∈ Borel.above G (T' ∩ orbitSet G W) := by
    rintro T T' h _ ⟨e, y, hy, rfl⟩
    exact ⟨e, y, ⟨h hy, subset_orbitSet W hy.2⟩, rfl⟩
  have m2 : ∀ {T T' : Set Y}, IsInvariant G T' → T' ∩ W ⊆ T → ∀ z : Borel.above G (orbitSet G W),
      z.1 ∈ Borel.above G (T' ∩ orbitSet G W) → (θ.symm z).1 ∈ Borel.above H (T ∩ W) := by
    rintro T T' iT' h ⟨_, _⟩ ⟨e, _, ⟨hy, g, hg, w, hw, rfl⟩, rfl⟩
    have hw' : w ∈ T' := by
      have := iT' g⁻¹ (G.inv_mem hg) _ hy
      rwa [inv_smul_smul] at this
    refine ⟨g⁻¹ • e, w, ⟨h ⟨hw', hw⟩, hw⟩, ?_⟩
    have : θ ⟨Borel.mk H (g⁻¹ • e) w, _, w, hw, rfl⟩ =
        ⟨Borel.mk G e (g • w), e, _, ⟨g, hg, w, hw, rfl⟩, rfl⟩ := Subtype.ext
      ((Borel.mk_eq_iff G).2 ⟨g⁻¹, G.inv_mem hg, rfl, inv_smul_smul g w⟩)
    exact congrArg Subtype.val (θ.symm_apply_eq.2 this.symm).symm
  have hAS : (A ∪ orbitSet G S) ∩ W ⊆ A ∪ S := by
    rintro y ⟨hy | ⟨g, hg, s, hs, rfl⟩, hyW⟩
    · exact .inl hy
    · by_cases hgH : g ∈ H
      · exact .inr (iS g hgH s hs)
      · exact absurd hyW (hfree g hg hgH s (hSW hs))
  have hsubW : ∀ {T : Set Y}, Borel.above H (T ∩ W) ⊆ Borel.above H W :=
    fun hz ↦ Borel.above_mono H Set.inter_subset_right hz
  have hsubW' : ∀ {T : Set Y}, Borel.above G (T ∩ orbitSet G W) ⊆ Borel.above G (orbitSet G W) :=
    fun hz ↦ Borel.above_mono G Set.inter_subset_right hz
  have iAO : IsInvariant G (A ∪ orbitSet G S) := iA.union (isInvariant_orbitSet S)
  let φ : C(Borel.above H ((A ∪ S) ∩ W), Borel.above G ((A ∪ orbitSet G S) ∩ orbitSet G W)) :=
    ⟨fun z ↦ ⟨Borel.proj hHG z.1, m1 (T := A ∪ S) (T' := A ∪ orbitSet G S)
      (Set.inter_subset_left.trans (Set.union_subset_union_right A (subset_orbitSet S))) z.1 z.2⟩,
      ((Borel.proj hHG).continuous.comp continuous_subtype_val).subtype_mk _⟩
  let ψ : C(Borel.above G ((A ∪ orbitSet G S) ∩ orbitSet G W), Borel.above H ((A ∪ S) ∩ W)) :=
    ⟨fun z ↦ ⟨(θ.symm ⟨z.1, hsubW' z.2⟩).1, m2 iAO hAS ⟨z.1, hsubW' z.2⟩ z.2⟩,
      (continuous_subtype_val.comp (θ.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _))).subtype_mk _⟩
  have b3 := relMap_bijective k
    (Borel.above_mono H (Set.inter_subset_inter_left W Set.subset_union_left :
      A ∩ W ⊆ (A ∪ S) ∩ W))
    (Borel.above_mono G (Set.inter_subset_inter_left (orbitSet G W) Set.subset_union_left :
      A ∩ orbitSet G W ⊆ (A ∪ orbitSet G S) ∩ orbitSet G W)) φ
    (fun z hz ↦ m1 Set.inter_subset_left z.1 hz) ψ
    (fun z hz ↦ m2 iA Set.inter_subset_left ⟨z.1, hsubW' z.2⟩ hz)
    (ContinuousMap.ext fun z ↦ Subtype.ext (by
      have e := congrArg Subtype.val (θ.symm_apply_apply ⟨z.1, hsubW z.2⟩)
      exact e))
    (ContinuousMap.ext fun z ↦ Subtype.ext (by
      have e := congrArg Subtype.val (θ.apply_symm_apply ⟨z.1, hsubW' z.2⟩)
      exact e)) j
  have hcomm : ∀ x, relHomologyMapOf k (Borel.proj (Y := Y) hHG)
      (Borel.above_mono H (Set.subset_union_left : A ⊆ A ∪ S))
      (Borel.above_mono G (Set.subset_union_left : A ⊆ A ∪ orbitSet G S))
      (Borel.mapsTo_proj hHG A)
      ((Borel.mapsTo_proj hHG (A ∪ S)).mono_right (Borel.above_mono G
        (Set.union_subset_union_right A (subset_orbitSet S)))) j
        (relHomologyMap k _ _ (Borel.above_mono H Set.inter_subset_left)
          (Borel.above_mono H Set.inter_subset_left) j x) =
      relHomologyMap k _ _ (Borel.above_mono G Set.inter_subset_left)
        (Borel.above_mono G Set.inter_subset_left) j (relMap k
          (Borel.above_mono H (Set.inter_subset_inter_left W Set.subset_union_left :
            A ∩ W ⊆ (A ∪ S) ∩ W))
          (Borel.above_mono G (Set.inter_subset_inter_left (orbitSet G W) Set.subset_union_left :
            A ∩ orbitSet G W ⊆ (A ∪ orbitSet G S) ∩ orbitSet G W)) φ
          (fun z hz ↦ m1 Set.inter_subset_left z.1 hz) j x) := fun x ↦
    (relMap_relMap k _ _ (Borel.above_mono G (Set.subset_union_left : A ⊆ A ∪ orbitSet G S))
      (inclusionMap (Borel.above_mono H Set.inter_subset_left))
      (fun _ hy ↦ Borel.above_mono H Set.inter_subset_left hy)
      ⟨fun z ↦ ⟨Borel.proj hHG z.1, _⟩, _⟩ (fun _ hy ↦ Borel.mapsTo_proj hHG A hy) j x).trans
    (relMap_relMap k _ _ (Borel.above_mono G (Set.subset_union_left : A ⊆ A ∪ orbitSet G S)) φ
      (fun z hz ↦ m1 Set.inter_subset_left z.1 hz)
      (inclusionMap (Borel.above_mono G Set.inter_subset_left))
      (fun _ hy ↦ Borel.above_mono G Set.inter_subset_left hy) j x).symm
  refine (Function.Bijective.of_comp_iff _ b1).1 ?_
  refine (Function.bijective_iff_has_inverse.trans ?_).1 (b2.comp b3)
  rw [← Function.bijective_iff_has_inverse]
  exact iff_of_eq (congrArg Function.Bijective (funext fun x ↦ (hcomm x).symm))

end Induced

end RecipLen
