-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.LoopCross.Algebra

/-!
One critical level between two regular cuts of the free loop space: the critical circles, the
splitting of the Borel groups over them, and the same on the loops fixed by a rotation.
-/

@[expose] public section

open scoped Manifold ContDiff ENNReal Topology
open GeodesicReciprocal

noncomputable section

namespace RecipLen

/-- A bijection stays one when the larger set of the source is rewritten. -/
theorem bijective_congr_left {k : Type} [Field k] {X : Type} [TopologicalSpace X]
    {A B C C' : Set X} (e : C = C') (h : A ⊆ C) (h' : A ⊆ B) (hC : C ⊆ B) (hh : A ⊆ C')
    (hC' : C' ⊆ B) {j : ℕ} (H : Function.Bijective (relHomologyMap k h h' subset_rfl hC j)) :
    Function.Bijective (relHomologyMap k hh h' subset_rfl hC' j) := by
  subst e; exact H

namespace FinslerMetric

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {F : FinslerMetric n M} {k : Type} [Field k]

/-! ### The critical set and the labels -/

variable (F) in
/-- The critical set at the length `c`: all closed geodesics of length `c`. -/
def critSet (c : ℝ≥0∞) : Set F.LoopSpace :=
  {γ | ∃ L : ℝ, F.IsClosedGeodesic γ.1 L ∧ ENNReal.ofReal L = c}

/-- `c` is the only length of a closed geodesic in `[a, b]`, if there is one, and `a < c < b`. -/
structure Crossing (F : FinslerMetric n M) (a c b : ℝ≥0∞) : Prop where
  lt_left : a < c
  lt_right : c < b
  left : F.IsRegularCut a
  right : F.IsRegularCut b
  only : ∀ x ∈ Set.Icc a b, x ≠ c → F.IsRegularCut x

/-- The labels `(S, m, σ)` of the oriented circles at the length `c`. -/
abbrev Label (r : F.Representatives) (c : ℝ≥0∞) : Type :=
  {q : F.primeImages × ℕ × ℤˣ // 1 ≤ q.2.1 ∧ ENNReal.ofReal (q.2.1 * (r.geodesic q.1).length) = c}

/-- The oriented circle of a label. -/
abbrev Label.orb {r : F.Representatives} {c : ℝ≥0∞} (q : Label r c) : Set F.LoopSpace :=
  F.orbit (r.geodesic q.1.1) q.1.2.1 q.1.2.2

theorem finite_label (r : F.Representatives) (hconv : ReciprocalSumConverges (F.spectrum r))
    (c : ℝ≥0∞) : Finite (Label r c) := by
  refine Set.Finite.to_subtype (s := {q : F.primeImages × ℕ × ℤˣ |
    1 ≤ q.2.1 ∧ ENNReal.ofReal (q.2.1 * (r.geodesic q.1).length) = c}) ?_
  refine (((finite_labels r hconv c.toReal).prod (Set.finite_univ (α := ℤˣ))).image
    (Equiv.prodAssoc _ _ _)).subset ?_
  rintro ⟨S, m, σ⟩ ⟨hm, he⟩
  refine ⟨((S, m), σ), ⟨⟨hm, ?_⟩, trivial⟩, rfl⟩
  have h0 : (0 : ℝ) ≤ m * (r.geodesic S).length :=
    mul_nonneg (Nat.cast_nonneg m) (r.geodesic S).length_pos.le
  rw [← he, ENNReal.toReal_ofReal h0]
  exact le_rfl

theorem energy_of_mem_critSet {c : ℝ≥0∞} {γ : F.LoopSpace} (h : γ ∈ F.critSet c) :
    F.energy γ.1 = c ^ 2 := by
  obtain ⟨L, hL, rfl⟩ := h
  exact hL.energy_eq

theorem disjoint_critSet {c : ℝ≥0∞} {O : Set F.LoopSpace} (hO : O ⊆ F.critSet c) :
    Disjoint (F.sublevel c) O :=
  Set.disjoint_left.2 fun γ h h' ↦ (ne_of_lt (h : F.energy γ.1 < c ^ 2)) (energy_of_mem_critSet (hO h'))

theorem union_subset_sublevel {b c : ℝ≥0∞} (h : c < b) {O : Set F.LoopSpace} (hO : O ⊆ F.critSet c) :
    F.sublevel c ∪ O ⊆ F.sublevel b :=
  Set.union_subset (F.sublevel_mono h.le) fun γ hγ ↦ by
    change F.energy γ.1 < b ^ 2
    rw [energy_of_mem_critSet (hO hγ)]
    exact ennreal_sq_lt.2 h

theorem isClosedGeodesic_of_mem_orbit (hd : F.DistInducesTopology) (c : F.PrimeClosedGeodesic)
    {m : ℕ} (hm : 1 ≤ m) {σ : ℤˣ} {γ : F.LoopSpace} (h : γ ∈ F.orbit c m σ) :
    F.IsClosedGeodesic γ.1 (m * c.length) := by
  have hc := hd.continuous c.isGeodesic
  rw [← c.circle_loop hc hm σ] at h
  exact (c.isClosedGeodesic_loop hc hm σ).of_mem_circle h

theorem isCompact_orbit (hd : F.DistInducesTopology) (c : F.PrimeClosedGeodesic) {m : ℕ}
    (hm : 1 ≤ m) (σ : ℤˣ) : IsCompact (F.orbit c m σ) := by
  have hc := hd.continuous c.isGeodesic
  rw [← c.circle_loop hc hm σ]
  exact isCompact_circle (c.isClosedGeodesic_loop hc hm σ)

theorem Label.orb_subset (hd : F.DistInducesTopology) {r : F.Representatives} {c : ℝ≥0∞}
    (q : Label r c) : q.orb ⊆ F.critSet c :=
  fun _ hγ ↦ ⟨_, isClosedGeodesic_of_mem_orbit hd _ q.2.1 hγ, q.2.2⟩

/-- The critical set is the union of the oriented circles of the labels. -/
theorem iUnion_orb [T2Space M] (hU : F.UniqueContinuation) (hd : F.DistInducesTopology)
    (r : F.Representatives) (c : ℝ≥0∞) : ⋃ q : Label r c, q.orb = F.critSet c := by
  refine subset_antisymm (Set.iUnion_subset fun q ↦ q.orb_subset hd) ?_
  rintro γ ⟨L, hL, rfl⟩
  obtain ⟨S, m, σ, hm, rfl, hmem⟩ := hL.exists_label hU hd r
  exact Set.mem_iUnion.2 ⟨⟨(S, m, σ), hm, rfl⟩, hmem⟩

/-- Different labels have disjoint circles. -/
theorem Label.eq_of_mem {r : F.Representatives} {c : ℝ≥0∞} {q q' : Label r c} {γ : F.LoopSpace}
    (h : γ ∈ q.orb) (h' : γ ∈ q'.orb) : q = q' := by
  obtain ⟨⟨S, m, σ⟩, hm, he⟩ := q
  obtain ⟨⟨S', m', σ'⟩, hm', he'⟩ := q'
  have hpos : ∀ (T : F.primeImages) (p : ℕ), (0 : ℝ) ≤ p * (r.geodesic T).length := fun T p ↦
    mul_nonneg (Nat.cast_nonneg p) (r.geodesic T).length_pos.le
  have h1 := (ENNReal.ofReal_eq_ofReal_iff (hpos _ _) (hpos _ _)).1 (he.trans he'.symm)
  obtain ⟨rfl, rfl, rfl⟩ := orbit_injective r hm hm' h1 h h'
  rfl

/-! ### The crossing in ordinary homology -/

variable [T2Space M]

/-- A closed geodesic whose length lies in `[a, b]` has the length `c`. -/
theorem Crossing.length_eq (hU : F.UniqueContinuation) (hd : F.DistInducesTopology)
    (r : F.Representatives) {a c b : ℝ≥0∞} (hX : F.Crossing a c b) {γ : F.LoopSpace} {L : ℝ}
    (hγ : F.IsClosedGeodesic γ.1 L) (h : ENNReal.ofReal L ∈ Set.Icc a b) : ENNReal.ofReal L = c := by
  by_contra hne
  exact hγ.not_isRegularCut hU hd r (hX.only _ h hne)

/-- From the lower cut to the critical level nothing changes. -/
theorem Crossing.lower (hL : F.LoopInputs k) (r : F.Representatives)
    (hconv : ReciprocalSumConverges (F.spectrum r)) {a c b : ℝ≥0∞} (hX : F.Crossing a c b) (j : ℕ) :
    Subsingleton (relHomology k (F.sublevel_mono hX.lt_left.le) j) := by
  obtain ⟨a', -, ha'a, ha'0, hrega⟩ := exists_regular_below
    (lengthDeterminedByImage hL.unique hL.dist) r hconv hX.left (lo := 0) hX.left.1
  have hκ : 0 < a' ^ 2 := pos_iff_ne_zero.2 (pow_ne_zero 2 ha'0.ne')
  have hno : ∀ (γ : F.LoopSpace) (L : ℝ), F.IsClosedGeodesic γ.1 L → a' ^ 2 ≤ F.energy γ.1 →
      ¬ F.energy γ.1 < c ^ 2 := by
    intro γ L hγ h1 h2
    rw [hγ.energy_eq] at h1 h2
    have h3 := ennreal_sq_le.1 h1
    have h4 := ennreal_sq_lt.1 h2
    rcases le_total (ENNReal.ofReal L) a with h5 | h5
    · exact hγ.not_isRegularCut hL.unique hL.dist r (hrega _ ⟨h3, h5⟩)
    · exact h4.ne (hX.length_eq hL.unique hL.dist r hγ ⟨h5, (h4.trans hX.lt_right).le⟩)
  have h1 := fun j ↦ subsingleton_closed_open hL.noCritical k hκ
    (ennreal_sq_lt.2 (ha'a.trans hX.lt_left)) hno j
  have h2 := fun j ↦ subsingleton_closed_open hL.noCritical k hκ (ennreal_sq_lt.2 ha'a)
    (fun γ L hγ h1 h2 ↦ hno γ L hγ h1 (h2.trans (ennreal_sq_lt.2 hX.lt_left))) j
  have hbij := bijective_of_subsingleton_bot k
    (fun _ hx ↦ lt_of_le_of_lt hx (ennreal_sq_lt.2 ha'a) : F.closedLevel (a' ^ 2) ⊆ F.sublevel a)
    (F.sublevel_mono hX.lt_left.le) h2 j
  exact @Function.Surjective.subsingleton _ _ _ (h1 j) hbij.2

/-- **The crossing of one level by open sublevels**: the inclusion of the lower sublevel with the
critical set into the upper one is an isomorphism. -/
theorem Crossing.ordinary (hL : F.LoopInputs k) (r : F.Representatives)
    (hconv : ReciprocalSumConverges (F.spectrum r)) {a c b : ℝ≥0∞} (hX : F.Crossing a c b) (j : ℕ) :
    Function.Bijective (relHomologyMap k
      (Set.subset_union_left : F.sublevel c ⊆ F.sublevel c ∪ F.critSet c)
      (F.sublevel_mono hX.lt_right.le) subset_rfl (union_subset_sublevel hX.lt_right subset_rfl) j) := by
  classical
  have hfin := finite_label r hconv c
  have := Fintype.ofFinite (Label r c)
  have hlen := lengthDeterminedByImage hL.unique hL.dist
  have hun := iUnion_orb hL.unique hL.dist r c
  rcases isEmpty_or_nonempty (Label r c) with hQ | hQ
  · -- no closed geodesic at this level
    have hemp : F.critSet c = ∅ := by rw [← hun, Set.iUnion_of_empty]
    have hcreg : F.IsRegularCut c := by
      have hctop := (hX.lt_right.trans_le le_top).ne
      have hc0 : 0 < c.toReal := ENNReal.toReal_pos (hX.left.1.trans hX.lt_left).ne' hctop
      rw [← ENNReal.ofReal_toReal hctop]
      refine isRegularCut_of_notMem hlen r hc0 ?_
      rintro ⟨S, m, hm, he⟩
      exact hQ.false ⟨(S, m, 1), hm, by rw [← ENNReal.ofReal_toReal hctop, he]; rfl⟩
    have h1 := subsingleton_of_regular hL.unique hL.dist r hconv hL.noCritical k hX.lt_right.le
      (fun x hx ↦ by
        rcases eq_or_ne x c with rfl | hxc
        · exact hcreg
        · exact hX.only x ⟨hX.lt_left.le.trans hx.1, hx.2⟩ hxc) j
    have key : ∀ (T : Set F.LoopSpace) (hT : T = ∅) (h : F.sublevel c ⊆ F.sublevel c ∪ T),
        Subsingleton (relHomology k h j) := by
      rintro T rfl h
      have : ∀ (B : Set F.LoopSpace) (hB : B = F.sublevel c) (h : F.sublevel c ⊆ B),
          Subsingleton (relHomology k h j) := by
        rintro B rfl h; exact subsingleton_relHomology_self k _ j
      exact this _ (Set.union_empty _) h
    have h2 := key _ hemp Set.subset_union_left
    exact ⟨fun x y _ ↦ h2.elim x y, fun y ↦ ⟨0, h1.elim _ _⟩⟩
  · obtain ⟨a', -, ha'a, ha'0, hrega⟩ := exists_regular_below hlen r hconv hX.left (lo := 0) hX.left.1
    obtain ⟨b', hcb', hb'b, -, -⟩ := exists_regular_below hlen r hconv hX.right hX.lt_right
    have hκ : 0 < a' ^ 2 := pos_iff_ne_zero.2 (pow_ne_zero 2 ha'0.ne')
    have hκυ : a' ^ 2 < c ^ 2 := ennreal_sq_lt.2 (ha'a.trans hX.lt_left)
    have hυμ : c ^ 2 < b' ^ 2 := ennreal_sq_lt.2 hcb'
    have hLc : ∀ (γ : F.LoopSpace) (L : ℝ), F.IsClosedGeodesic γ.1 L →
        F.energy γ.1 ∈ Set.Icc (a' ^ 2) (b ^ 2) → ENNReal.ofReal L = c := by
      intro γ L hγ hmem
      rw [hγ.energy_eq] at hmem
      obtain ⟨h3, h4⟩ := sq_mem_Icc hmem.1 hmem.2
      rcases le_total (ENNReal.ofReal L) a with h5 | h5
      · exact absurd (hrega _ ⟨h3, h5⟩) (hγ.not_isRegularCut hL.unique hL.dist r)
      · exact hX.length_eq hL.unique hL.dist r hγ ⟨h5, h4⟩
    have hB : F.closedLevel (b' ^ 2) ⊆ F.sublevel b :=
      fun _ hx ↦ lt_of_le_of_lt hx (ennreal_sq_lt.2 hb'b)
    let 𝒪 : Finset (Set F.LoopSpace) := Finset.univ.image fun q : Label r c ↦ q.orb
    have h𝒪 : ⋃ O ∈ 𝒪, O = F.critSet c := by
      rw [← hun]
      ext γ
      simp only [𝒪, Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and, exists_prop,
        exists_exists_eq_and]
    have hmem𝒪 : ∀ γ ∈ F.critSet c, ∃ O ∈ 𝒪, γ ∈ O := by
      intro γ hγ
      rw [← h𝒪] at hγ
      obtain ⟨O, hO, h⟩ := Set.mem_iUnion₂.1 hγ
      exact ⟨O, hO, h⟩
    have key := hL.crossing (a' ^ 2) (c ^ 2) (b' ^ 2) hκυ hυμ hκ
      (ENNReal.pow_lt_top (hb'b.trans_le le_top))
      (fun γ L hγ hmem ↦ by
        rw [hγ.energy_eq, hLc γ L hγ ⟨hmem.1, hmem.2.trans (pow_le_pow_left' hb'b.le 2)⟩])
      𝒪 (Finset.univ_nonempty.image _)
      (fun O hO ↦ by
        obtain ⟨⟨⟨S, m, σ⟩, hm, he⟩, -, rfl⟩ := Finset.mem_image.1 hO
        have hc := hL.dist.continuous (r.geodesic S).isGeodesic
        have hg := (r.geodesic S).isClosedGeodesic_loop hc hm σ
        exact ⟨(r.geodesic S).point hc m hm σ, _, hg, hg.energy_eq.trans (congrArg (· ^ 2) he),
          (r.geodesic S).circle_loop hc hm σ⟩)
      (fun γ L hγ he ↦ hmem𝒪 γ ⟨L, hγ, ennreal_sq_inj (hγ.energy_eq.symm.trans he)⟩)
    have hC : F.sublevel c ∪ F.critSet c ⊆ F.closedLevel (b' ^ 2) := by
      rintro γ (h | h)
      · exact ((h : F.energy γ.1 < c ^ 2).trans hυμ).le
      · change F.energy γ.1 ≤ _
        rw [energy_of_mem_critSet h]; exact hυμ.le
    have h1 : Function.Bijective (relHomologyMap k
        (Set.subset_union_left : F.sublevel c ⊆ F.sublevel c ∪ F.critSet c)
        (fun _ hδ ↦ le_trans (le_of_lt hδ) hυμ.le : F.sublevel c ⊆ F.closedLevel (b' ^ 2))
        subset_rfl hC j) :=
      bijective_congr_left (congrArg (F.sublevel c ∪ ·) h𝒪) _ _ _ _ _
        (key ((congrArg (F.sublevel c ∪ ·) h𝒪).le.trans hC) j)
    have h2 := bijective_of_subsingleton_top k
      (fun _ hδ ↦ le_trans (le_of_lt hδ) hυμ.le : F.sublevel c ⊆ F.closedLevel (b' ^ 2)) hB
      (fun j ↦ subsingleton_closed_open hL.noCritical k (hκ.trans (hκυ.trans hυμ))
        (ennreal_sq_lt.2 hb'b) (fun γ L hγ h1 h2 ↦ by
          have := hLc γ L hγ ⟨(hκυ.trans hυμ).le.trans h1, h2.le⟩
          rw [hγ.energy_eq, this] at h1
          exact not_le.2 hυμ h1) j) j
    exact bij_trans _ _ _ subset_rfl hC subset_rfl hB h1 h2

/-! ### The splitting in Borel homology -/

omit [T2Space M] in
theorem addPieces_univ {X ι : Type} [Fintype ι] (A : Set X) (O : ι → Set X) :
    addPieces A O Finset.univ = A ∪ ⋃ i, O i := by simp [addPieces]

/-- **The splitting at a crossing.** Let `G` be a finite group of symmetries of the parameter circle
and let the critical set be the disjoint union of finitely many closed `G`-invariant pieces. Then the
`G`-equivariant groups of `(X_b, X_a)` are those of `(X_b, X_c)`, and these are the direct sum of the
groups of the pieces. -/
theorem Crossing.borel_splitting (hL : F.LoopInputs k) (r : F.Representatives)
    (hconv : ReciprocalSumConverges (F.spectrum r)) {a c b : ℝ≥0∞} (hX : F.Crossing a c b)
    (G : Subgroup circleIsometries) [Finite G] {ι : Type} [Fintype ι] (O : ι → Set F.LoopSpace)
    (hO : ∀ i, IsClosed (O i)) (iO : ∀ i, IsInvariant G (O i))
    (hdis : Pairwise fun i i' ↦ Disjoint (O i) (O i')) (hun : ⋃ i, O i = F.critSet c) (j : ℕ) :
    Function.Bijective (relHomologyMap k
      (Borel.above_mono G (F.sublevel_mono (hX.lt_left.trans hX.lt_right).le))
      (Borel.above_mono G (F.sublevel_mono hX.lt_right.le))
      (Borel.above_mono G (F.sublevel_mono hX.lt_left.le)) subset_rfl j) ∧
    SplitsOver k (fun i ↦ Borel.above G (F.sublevel c ∪ O i))
      (fun _ ↦ Borel.above_mono G Set.subset_union_left)
      (Borel.above_mono G (F.sublevel_mono hX.lt_right.le))
      (fun i ↦ Borel.above_mono G (union_subset_sublevel hX.lt_right
        ((Set.subset_iUnion O i).trans hun.le))) j := by
  have e : F.sublevel c ∪ F.critSet c = addPieces (F.sublevel c) O Finset.univ := by
    rw [addPieces_univ, hun]
  exact RecipLen.borel_splitting (G := G) hL.excision hL.comparison
    (F.sublevel_mono hX.lt_left.le) (F.sublevel_mono hX.lt_right.le) (F.isInvariant_sublevel G a)
    (F.isInvariant_sublevel G c) (F.isInvariant_sublevel G b) iO hO
    (fun i ↦ disjoint_critSet ((Set.subset_iUnion O i).trans hun.le)) hdis
    (by rw [← e]; exact union_subset_sublevel hX.lt_right subset_rfl) (hX.lower hL r hconv)
    (fun j ↦ bijective_congr_left e _ _ _ _ _ (hX.ordinary hL r hconv j)) j

/-! ### The same on the loops fixed by a rotation -/

section Fixed

variable {p : ℕ} (hp : 0 < p)

omit [T2Space M] in
include hp in
theorem IsRegularCut.div {a : ℝ≥0∞} (ha : F.IsRegularCut a) : F.IsRegularCut (a / p) := by
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp.ne'
  have hp1 : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
  refine ⟨ENNReal.div_pos ha.1.ne' hp1, ENNReal.div_lt_top ha.2.1.ne hp0, fun c m hm h ↦ ?_⟩
  refine ha.2.2 c (p * m) (Nat.mul_pos hp hm) ?_
  rw [← ENNReal.mul_div_cancel hp0 hp1 (b := a), h, ← ENNReal.ofReal_natCast p,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg p)]
  congr 1; push_cast; ring

omit [T2Space M] in
include hp in
/-- Dividing all lengths by `p` takes a crossing to a crossing (possibly without a circle). -/
theorem Crossing.div {a c b : ℝ≥0∞} (hX : F.Crossing a c b) :
    F.Crossing (a / p) (c / p) (b / p) := by
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp.ne'
  have hp1 : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
  refine ⟨ENNReal.div_lt_div_right hp0 hp1 hX.lt_left, ENNReal.div_lt_div_right hp0 hp1 hX.lt_right,
    hX.left.div hp, hX.right.div hp, fun x hx hxc ↦ ?_⟩
  have e : x * p / p = x := ENNReal.mul_div_cancel_right hp0 hp1
  rw [← e]
  refine (hX.only (x * p) ⟨?_, ?_⟩ fun h ↦ hxc (by rw [← h, e])).div hp
  · exact (ENNReal.div_le_iff hp0 hp1).1 hx.1
  · rw [← ENNReal.div_mul_cancel hp0 hp1 (b := b)]
    exact mul_le_mul_left hx.2 _

omit [T2Space M] in
/-- A loop is a closed geodesic of length `L` exactly when its `p`-fold iterate is one of
length `p L`. -/
theorem isClosedGeodesic_iter_iff (γ : F.LoopSpace) (L : ℝ) :
    F.IsClosedGeodesic (F.iter hp γ).1 (p * L) ↔ F.IsClosedGeodesic γ.1 L := by
  have hp1 : (0 : ℝ) < p := by exact_mod_cast hp
  have hval : ∀ t : ℝ, (F.iter hp γ).1 (t : ParamCircle) = γ.1 ((p * t : ℝ) : ParamCircle) := fun t ↦ by
    rw [iter_apply, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  constructor
  · rintro ⟨hL, g, hg, h⟩
    refine ⟨(mul_pos_iff_of_pos_left hp1).1 hL, g, hg, fun t ↦ ?_⟩
    have := h (t / p)
    rw [hval, mul_div_cancel₀ _ hp1.ne'] at this
    rw [this]; congr 1; field_simp
  · rintro ⟨hL, g, hg, h⟩
    refine ⟨mul_pos hp1 hL, g, hg, fun t ↦ ?_⟩
    rw [hval, h]; congr 1; ring

omit [T2Space M] in
/-- The critical set at `c` in the fixed loops consists of the iterates of the one at `c / p`. -/
theorem image_iter_critSet (c : ℝ≥0∞) : F.iter hp '' F.critSet (c / p) = F.critSet c ∩ F.fixedLoops p := by
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp.ne'
  have hp1 : (p : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top p
  have hp2 : (0 : ℝ) < p := by exact_mod_cast hp
  have hmul : ∀ L : ℝ, ENNReal.ofReal (p * L) = c ↔ ENNReal.ofReal L = c / p := fun L ↦ by
    rw [ENNReal.ofReal_mul hp2.le, ENNReal.ofReal_natCast, ENNReal.eq_div_iff hp0 hp1]
  ext γ
  constructor
  · rintro ⟨δ, ⟨L, hL, hc⟩, rfl⟩
    exact ⟨⟨p * L, (isClosedGeodesic_iter_iff hp δ L).2 hL, (hmul L).2 hc⟩, F.iter_mem_fixedLoops hp δ⟩
  · rintro ⟨⟨L, hL, hc⟩, h2⟩
    have h3 : F.iter hp ((F.iterHomeo hp).symm ⟨γ, h2⟩) = γ :=
      congrArg Subtype.val ((F.iterHomeo hp).apply_symm_apply ⟨γ, h2⟩)
    have e : L = p * (L / p) := by field_simp
    refine ⟨_, ⟨L / p, (isClosedGeodesic_iter_iff hp _ _).1 ?_, (hmul _).1 (by rw [← e]; exact hc)⟩, h3⟩
    rw [h3, ← e]; exact hL

/-- Iteration as a map from a set of loops onto its image. -/
def iterOn (B : Set F.LoopSpace) : C(B, ↥(F.iter hp '' B)) :=
  ⟨fun x ↦ ⟨F.iter hp x.1, x.1, x.2, rfl⟩,
    ((F.continuous_iter hp).comp continuous_subtype_val).subtype_mk _⟩

omit [T2Space M] in
theorem iterOn_mem {A B : Set F.LoopSpace} (x : B) (hx : x.1 ∈ A) :
    (iterOn hp B x).1 ∈ F.iter hp '' A := ⟨x.1, hx, rfl⟩

omit [T2Space M] in
/-- Iteration is a homeomorphism onto its image, so it is an isomorphism of pairs. -/
theorem iter_relMap_bijective {A B : Set F.LoopSpace} (h : A ⊆ B) (j : ℕ) :
    Function.Bijective (relMap k h (Set.image_mono h : F.iter hp '' A ⊆ F.iter hp '' B)
      (iterOn hp B) (iterOn_mem hp) j) := by
  have hfix : ∀ y : ↥(F.iter hp '' B), y.1 ∈ F.fixedLoops p := by
    rintro ⟨_, x, -, rfl⟩; exact F.iter_mem_fixedLoops hp x
  have hsymm : ∀ (x : F.LoopSpace) (hx : F.iter hp x ∈ F.fixedLoops p),
      (F.iterHomeo hp).symm ⟨F.iter hp x, hx⟩ = x := fun x hx ↦
    (F.iterHomeo hp).symm_apply_eq.2 (Subtype.ext rfl)
  have hin : ∀ {S : Set F.LoopSpace} (y : F.LoopSpace) (hy : y ∈ F.fixedLoops p),
      y ∈ F.iter hp '' S → (F.iterHomeo hp).symm ⟨y, hy⟩ ∈ S := by
    rintro S _ hy ⟨x, hx, rfl⟩
    rw [hsymm]; exact hx
  refine relMap_bijective k h _ _ _
    ⟨fun y ↦ ⟨(F.iterHomeo hp).symm ⟨y.1, hfix y⟩, hin y.1 _ y.2⟩,
      ((F.iterHomeo hp).symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
    (fun y hy ↦ hin y.1 _ hy) ?_ ?_ j
  · exact ContinuousMap.ext fun x ↦ Subtype.ext (hsymm x.1 _)
  · refine ContinuousMap.ext fun y ↦ Subtype.ext ?_
    have := congrArg Subtype.val ((F.iterHomeo hp).apply_symm_apply ⟨y.1, hfix y⟩)
    exact this

omit [T2Space M] in
/-- Bijections of pairs pass to the sets of iterates. -/
theorem iter_bijective {A B A' B' : Set F.LoopSpace} {h : A ⊆ B} {h' : A' ⊆ B'} {hA : A ⊆ A'}
    {hB : B ⊆ B'} {j : ℕ} (H : Function.Bijective (relHomologyMap k h h' hA hB j))
    {iA iB iA' iB' : Set F.LoopSpace} (eA : F.iter hp '' A = iA) (eB : F.iter hp '' B = iB)
    (eA' : F.iter hp '' A' = iA') (eB' : F.iter hp '' B' = iB') (g : iA ⊆ iB) (g' : iA' ⊆ iB')
    (gA : iA ⊆ iA') (gB : iB ⊆ iB') : Function.Bijective (relHomologyMap k g g' gA gB j) := by
  subst eA eB eA' eB'
  have b1 := iter_relMap_bijective (k := k) hp h j
  have b2 := iter_relMap_bijective (k := k) hp h' j
  refine (Function.Bijective.of_comp_iff _ b1).1 ?_
  have e : ∀ x, relHomologyMap k g g' gA gB j
      (relMap k h (Set.image_mono h) (iterOn hp B) (iterOn_mem hp) j x) =
      relMap k h' (Set.image_mono h') (iterOn hp B') (iterOn_mem hp) j
        (relHomologyMap k h h' hA hB j x) := fun x ↦
    (relMap_relMap k h g g' (iterOn hp B) (iterOn_mem hp) (inclusionMap gB)
      (fun _ hx ↦ gA hx) j x).trans (relMap_relMap k h h' g' (inclusionMap hB) (fun _ hx ↦ hA hx)
        (iterOn hp B') (iterOn_mem hp) j x).symm
  have e' := (b2.comp H)
  rwa [← (funext e : _ ∘ _ = _ ∘ _)] at e'

omit [T2Space M] in
theorem iter_subsingleton {A B : Set F.LoopSpace} {h : A ⊆ B} {j : ℕ}
    (H : Subsingleton (relHomology k h j)) {iA iB : Set F.LoopSpace} (eA : F.iter hp '' A = iA)
    (eB : F.iter hp '' B = iB) (g : iA ⊆ iB) : Subsingleton (relHomology k g j) := by
  subst eA eB
  exact (iter_relMap_bijective (k := k) hp h j).2.subsingleton

omit [T2Space M] in
/-- The loops fixed by a rotation are an invariant set for the whole group `O(2)`. -/
theorem smul_mem_fixedLoops_iter (g : circleIsometries) {γ : F.LoopSpace} (h : γ ∈ F.fixedLoops p) :
    g • γ ∈ F.fixedLoops p := by
  have h1 : rotP p • γ = γ := h
  have h2 : (rotP p)⁻¹ • γ = γ := by rw [inv_smul_eq_iff]; exact h1.symm
  change rotP p • g • γ = g • γ
  obtain ⟨s, rfl | rfl⟩ := eq_rot_or g
  · have e : rotP p * rot s = rot s * rotP p := by
      rw [← rot_add, add_comm, rot_add]
    rw [smul_smul, e, mul_smul, h1]
  · have e : rotP p * (rot s * rev) = (rot s * rev) * (rotP p)⁻¹ := by
      rw [rot_inv, mul_assoc, rev_mul_rot, neg_neg, ← mul_assoc, ← mul_assoc, ← rot_add, add_comm,
        rot_add]
    rw [smul_smul, e, mul_smul, h2]

omit [T2Space M] in
theorem isInvariant_fixedLoops (G : Subgroup circleIsometries) : IsInvariant G (F.fixedLoops p) :=
  fun g _ _ h ↦ F.smul_mem_fixedLoops_iter g h

omit [T2Space M] in
theorem isClosed_fixedLoops [T2Space F.LoopSpace] : IsClosed (F.fixedLoops p) :=
  isClosed_eq (continuous_const_smul (rotP p)) continuous_id

include hp in
/-- **The splitting at a crossing, on the fixed loops.** -/
theorem Crossing.borel_splitting_fixed (hL : F.LoopInputs k) (r : F.Representatives)
    (hconv : ReciprocalSumConverges (F.spectrum r)) {a c b : ℝ≥0∞} (hX : F.Crossing a c b)
    (G : Subgroup circleIsometries) [Finite G] {ι : Type} [Fintype ι] (O : ι → Set F.LoopSpace)
    (hO : ∀ i, IsClosed (O i)) (iO : ∀ i, IsInvariant G (O i))
    (hdis : Pairwise fun i i' ↦ Disjoint (O i) (O i')) (hun : ⋃ i, O i = F.critSet c) (j : ℕ) :
    Function.Bijective (relHomologyMap k
      (Borel.above_mono G (Set.inter_subset_inter_left (F.fixedLoops p)
        (F.sublevel_mono (hX.lt_left.trans hX.lt_right).le)))
      (Borel.above_mono G (Set.inter_subset_inter_left (F.fixedLoops p)
        (F.sublevel_mono hX.lt_right.le)))
      (Borel.above_mono G (Set.inter_subset_inter_left (F.fixedLoops p)
        (F.sublevel_mono hX.lt_left.le))) subset_rfl j) ∧
    SplitsOver k (fun i ↦ Borel.above G (F.sublevel c ∩ F.fixedLoops p ∪ O i ∩ F.fixedLoops p))
      (fun _ ↦ Borel.above_mono G Set.subset_union_left)
      (Borel.above_mono G (Set.inter_subset_inter_left (F.fixedLoops p)
        (F.sublevel_mono hX.lt_right.le)))
      (fun i ↦ Borel.above_mono G ((Set.union_inter_distrib_right _ _ _).ge.trans
        (Set.inter_subset_inter_left (F.fixedLoops p) (union_subset_sublevel hX.lt_right
          ((Set.subset_iUnion O i).trans hun.le))))) j := by
  have : T2Space F.LoopSpace := T2Space.of_injective_continuous Subtype.val_injective F.continuous_val
  have e : (F.sublevel c ∪ F.critSet c) ∩ F.fixedLoops p =
      addPieces (F.sublevel c ∩ F.fixedLoops p) (fun i ↦ O i ∩ F.fixedLoops p) Finset.univ := by
    rw [addPieces_univ, ← hun, Set.union_inter_distrib_right, Set.iUnion_inter]
  have iF := F.isInvariant_fixedLoops (p := p) G
  have e' : F.iter hp '' (F.sublevel (c / p) ∪ F.critSet (c / p)) =
      (F.sublevel c ∪ F.critSet c) ∩ F.fixedLoops p := by
    rw [Set.image_union, F.image_iter_sublevel hp, image_iter_critSet hp, Set.union_inter_distrib_right]
  have hX' := hX.div hp
  have s1 := Set.inter_subset_inter_left (F.fixedLoops p) (F.sublevel_mono hX.lt_left.le)
  have s2 := Set.inter_subset_inter_left (F.fixedLoops p) (F.sublevel_mono hX.lt_right.le)
  have s3 : addPieces (F.sublevel c ∩ F.fixedLoops p) (fun i ↦ O i ∩ F.fixedLoops p) Finset.univ ⊆
      F.sublevel b ∩ F.fixedLoops p := by
    rw [← e]
    exact Set.inter_subset_inter_left _ (union_subset_sublevel hX.lt_right subset_rfl)
  exact RecipLen.borel_splitting (G := G) hL.excision hL.comparison s1 s2
    ((F.isInvariant_sublevel G a).inter iF) ((F.isInvariant_sublevel G c).inter iF)
    ((F.isInvariant_sublevel G b).inter iF) (fun i ↦ (iO i).inter iF)
    (fun i ↦ (hO i).inter F.isClosed_fixedLoops)
    (fun i ↦ (disjoint_critSet ((Set.subset_iUnion O i).trans hun.le)).mono Set.inter_subset_left
      Set.inter_subset_left)
    (fun i i' h ↦ (hdis h).mono Set.inter_subset_left Set.inter_subset_left)
    s3
    (fun j ↦ iter_subsingleton hp (hX'.lower hL r hconv j) (F.image_iter_sublevel hp a)
      (F.image_iter_sublevel hp c) s1)
    (fun j ↦ iter_bijective hp (hX'.ordinary hL r hconv j) (F.image_iter_sublevel hp c) (e'.trans e)
      (F.image_iter_sublevel hp c) (F.image_iter_sublevel hp b) Set.subset_union_left s2 subset_rfl s3) j

end Fixed

end FinslerMetric

end RecipLen
