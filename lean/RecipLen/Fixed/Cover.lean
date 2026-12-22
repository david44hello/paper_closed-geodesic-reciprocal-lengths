-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Fixed.Algebra

/-!
Filling in one degree from the lower degrees, over a finite cover of a filtered space which
contracts level by level.
-/

@[expose] public section

noncomputable section

namespace RecipLen

namespace Fixed

variable {k : Type} [Field k] {X : Type} [TopologicalSpace X] {len : X → ℝ}

section Relation

variable {ι : Type} (A : ι → Set X) {T : Set X} {j : ℕ} {K0 : ℝ}
  (f : ∀ (i : ι) (a : ℝ), setHomology k (below len (A i) a) j →ₗ[k]
    setHomology k (below len T (a + K0)) j)

/-- The pairs `(∑ xᵢ, ∑ fᵢ xᵢ)` for families of classes `xᵢ` of `A i` below `a`. -/
def Rel : (l : List ι) → (a : ℝ) → Submodule k (setHomology k (below len (U A l) a) j ×
    setHomology k (below len T (a + K0)) j)
  | [], _ => ⊥
  | i :: l, a => LinearMap.range ((setHomologyMap k (below_mono len
        (Set.subset_union_left : A i ⊆ U A (i :: l)) le_rfl) j).prod (f i a)) ⊔
      (Rel l a).map ((setHomologyMap k (below_mono len
        (Set.subset_union_right : U A l ⊆ U A (i :: l)) le_rfl) j).prodMap LinearMap.id)

theorem rel_cons {i : ι} {l : List ι} {a : ℝ} {z : setHomology k (below len (U A (i :: l)) a) j}
    {t : setHomology k (below len T (a + K0)) j} :
    (z, t) ∈ Rel A f (i :: l) a ↔ ∃ (x : setHomology k (below len (A i) a) j)
      (z' : setHomology k (below len (U A l) a) j) (t' : setHomology k (below len T (a + K0)) j),
      (z', t') ∈ Rel A f l a ∧
      setHomologyMap k (below_mono len (Set.subset_union_left : A i ⊆ U A (i :: l)) le_rfl) j x +
        setHomologyMap k (below_mono len (Set.subset_union_right : U A l ⊆ U A (i :: l)) le_rfl) j z'
        = z ∧ f i a x + t' = t := by
  rw [Rel, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, _, ⟨⟨z', t'⟩, h, rfl⟩, e⟩
    exact ⟨x, z', t', h, congrArg Prod.fst e, congrArg Prod.snd e⟩
  · rintro ⟨x, z', t', h, e1, e2⟩
    exact ⟨_, ⟨x, rfl⟩, _, ⟨⟨z', t'⟩, h, rfl⟩, Prod.ext e1 e2⟩

variable (hnat : ∀ i a b (h : a ≤ b) (h' : a + K0 ≤ b + K0) x,
    f i b (setHomologyMap k (below_mono len subset_rfl h) j x) =
      setHomologyMap k (below_mono len subset_rfl h') j (f i a x))
  (hcomp : ∀ i i' a (x : setHomology k (below len (A i ∩ A i') a) j),
    f i a (setHomologyMap k (below_mono len Set.inter_subset_left le_rfl) j x) =
      f i' a (setHomologyMap k (below_mono len Set.inter_subset_right le_rfl) j x))

include hnat in
theorem rel_mono {l : List ι} {a b : ℝ} (h : a ≤ b) (h' : a + K0 ≤ b + K0)
    {z : setHomology k (below len (U A l) a) j} {t : setHomology k (below len T (a + K0)) j}
    (hz : (z, t) ∈ Rel A f l a) :
    (setHomologyMap k (below_mono len subset_rfl h) j z,
      setHomologyMap k (below_mono len subset_rfl h') j t) ∈ Rel A f l b := by
  induction l generalizing t with
  | nil =>
    have : (z, t) = 0 := hz
    rw [Prod.mk_eq_zero] at this
    rw [this.1, this.2, map_zero, map_zero]
    exact Submodule.zero_mem _
  | cons i l ih =>
    obtain ⟨x, z', t', h1, rfl, rfl⟩ := (rel_cons A f).1 hz
    refine (rel_cons A f).2 ⟨setHomologyMap k (below_mono len subset_rfl h) j x,
      setHomologyMap k (below_mono len subset_rfl h) j z',
      setHomologyMap k (below_mono len subset_rfl h') j t', ih h1, ?_, ?_⟩
    · refine Eq.symm ((map_add _ _ _).trans ?_)
      exact (congrArg₂ (· + ·) (map_map _ _ _) (map_map _ _ _)).trans
        (congrArg₂ (· + ·) (map_map _ _ _) (map_map _ _ _)).symm
    · rw [hnat i a b h h', map_add]

variable (mv : MayerVietoris k X) (hlen : ∀ a : ℝ, IsOpen {x | len x < a})
    (hnn : ∀ x, 0 ≤ len x) (cs : LevelSupport k len) (hA : ∀ i, IsOpen (A i))
    (𝔅 : Set (Set X)) (hopen : ∀ Y ∈ 𝔅, IsOpen Y) (hcl : ∀ Y ∈ 𝔅, ∀ i, Y ∩ A i ∈ 𝔅)
    (hmem : ∀ i, A i ∈ 𝔅) (hg : ∀ Y ∈ 𝔅, ∀ i < j, Good k len Y i)

include hnat hcomp mv hlen hnn cs hA hopen hcl hmem hg in
/-- A class of the trace of a finite union on `A i` is, a little higher and up to a finite
dimensional space of classes of one level, a sum of classes of the traces of the members. -/
theorem dec (i : ι) (l : List ι) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ W : Submodule k (setHomology k (below len (A i ∩ U A l) K) j), W.FG ∧
      ∀ (a : ℝ), 0 < a → ∀ (w : setHomology k (below len (A i ∩ U A l) a) j) (b : ℝ), a + K ≤ b →
        ∀ (hab : a ≤ b) (hKb : K ≤ b), ∃ y ∈ W, ∃ z : setHomology k (below len (A i ∩ U A l) b) j,
          setHomologyMap k (below_mono len subset_rfl hab) j w =
            z + setHomologyMap k (below_mono len subset_rfl hKb) j y ∧
          (setHomologyMap k (below_mono len Set.inter_subset_right le_rfl) j z,
            f i b (setHomologyMap k (below_mono len Set.inter_subset_left le_rfl) j z)) ∈
              Rel A f l b := by
  induction l with
  | nil =>
    refine ⟨0, le_rfl, ⊥, Submodule.fg_bot, fun a _ w b _ hab hKb ↦
      ⟨0, Submodule.zero_mem _, 0, ?_, ?_⟩⟩
    · have h2 : below len (A i ∩ U A []) b = ∅ := by
        have : A i ∩ U A [] = ∅ := Set.inter_empty _
        rw [this]; exact Set.empty_inter _
      have := subsingleton_of_empty (k := k) h2 j
      exact Subsingleton.elim _ _
    · rw [map_zero, map_zero, map_zero]
      exact Submodule.zero_mem _
  | cons i' l ih =>
    obtain ⟨K2, hK2, W2, hW2, ih⟩ := ih
    have e1 : A i ∩ U A (i' :: l) ⊆ (A i ∩ A i') ∪ (A i ∩ U A l) :=
      (Set.inter_union_distrib_left _ _ _).subset
    have e2 : (A i ∩ A i') ∪ (A i ∩ U A l) ⊆ A i ∩ U A (i' :: l) :=
      (Set.inter_union_distrib_left _ _ _).superset
    have e' : (A i ∩ A i') ∩ (A i ∩ U A l) = (A i ∩ A i') ∩ U A l := by
      ext x; simp only [Set.mem_inter_iff]; tauto
    obtain ⟨K1, hK1, W1, hW1, hsp⟩ := split_mod (j := j) mv hlen cs ((hA i).inter (hA i'))
      ((hA i).inter (U_open A hA l)) (fun i0 hi0 ↦ by
        rw [e']
        exact good_list A mv hlen hnn cs hA 𝔅 hopen hcl hg l _ (hcl _ (hmem i) i') i0 hi0)
    have h1 : K1 ≤ K1 + K2 := by linarith
    have h2 : K2 ≤ K1 + K2 := by linarith
    refine ⟨K1 + K2, by positivity, W1.map (setHomologyMap k (below_mono len e2 h1) j) ⊔
      W2.map (setHomologyMap k (below_mono len (Set.subset_union_right.trans e2) h2) j),
      (hW1.map _).sup (hW2.map _), fun a ha w b hb hab hKb ↦ ?_⟩
    have h3 : a ≤ a + K1 := by linarith
    have h4 : K1 ≤ a + K1 := by linarith
    have h5 : a + K1 ≤ b := by linarith
    have h6 : K2 ≤ b := by linarith
    obtain ⟨w1, hw1, x, x', e⟩ := hsp a ha (setHomologyMap k (below_mono len e1 le_rfl) j w)
      (a + K1) le_rfl h3 h4
    obtain ⟨y2, hy2, z2, e3, hrel⟩ := ih (a + K1) (by linarith) x' b (by linarith) h5 h6
    refine ⟨_, Submodule.add_mem_sup ⟨w1, hw1, rfl⟩ ⟨y2, hy2, rfl⟩,
      setHomologyMap k (below_mono len (Set.subset_union_left.trans e2) h5) j x +
        setHomologyMap k (below_mono len (Set.subset_union_right.trans e2) le_rfl) j z2, ?_, ?_⟩
    · have q1 := congrArg (setHomologyMap k (below_mono len e2 h5) j) e
      have q2 := congrArg (setHomologyMap k
        (below_mono len (Set.subset_union_right.trans e2) (le_refl b)) j) e3
      simp only [map_map, map_add] at q1 q2 ⊢
      rw [q1, q2]
      abel
    · refine (rel_cons A f).2 ⟨setHomologyMap k (below_mono len Set.inter_subset_right h5) j x,
        _, _, hrel, ?_, ?_⟩
      · simp only [map_map, map_add]
        rfl
      · have := hcomp i i' b (setHomologyMap k (below_mono len subset_rfl h5) j x)
        simp only [map_map] at this
        simp only [map_map, map_add]
        rw [this]

include hnat hcomp mv hlen hnn cs hA hopen hcl hmem hg in
/-- If a family of classes has sum zero, the sum of its images is a class of one level. -/
theorem rel_bounded (hK0 : 0 ≤ K0) (l : List ι) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : ℝ), 0 < a → ∀ t : setHomology k (below len T (a + K0)) j,
      (0, t) ∈ Rel A f l a → ∃ y : setHomology k (below len T K) j, ∀ b, a + K ≤ b →
        ∀ (h1 : a + K0 ≤ b) (h2 : K ≤ b), setHomologyMap k (below_mono len subset_rfl h1) j t =
          setHomologyMap k (below_mono len subset_rfl h2) j y := by
  induction l with
  | nil =>
    refine ⟨0, le_rfl, fun a _ t ht ↦ ⟨0, fun b _ h1 h2 ↦ ?_⟩⟩
    have : ((0 : setHomology k (below len (U A []) a) j), t) = 0 := ht
    rw [Prod.mk_eq_zero] at this
    rw [this.2, map_zero, map_zero]
  | cons i l ih =>
    obtain ⟨K2, hK2, ih⟩ := ih
    obtain ⟨K1, hK1, W, hW, hdec⟩ := dec A f hnat hcomp mv hlen hnn cs hA 𝔅 hopen hcl hmem hg i l
    -- the members of `W` which are sums of classes of the members of the union
    let S : ℝ → Submodule k (setHomology k (below len (A i ∩ U A l) K1) j) := fun c ↦
      ((Rel A f l (max K1 c)).map (LinearMap.fst k _ _)).comap
        (setHomologyMap k (below_mono len Set.inter_subset_right (le_max_left K1 c)) j)
    have hS : Monotone S := by
      rintro c c' hcc y ⟨⟨u, t⟩, h, hu⟩
      have hu' : u = setHomologyMap k
        (below_mono len Set.inter_subset_right (le_max_left K1 c)) j y := hu
      subst hu'
      have hm : max K1 c ≤ max K1 c' := max_le_max le_rfl hcc
      refine ⟨_, rel_mono A f hnat hm (by linarith) h, ?_⟩
      exact map_map _ _ _
    have hWn : Module.Finite k W := Module.Finite.iff_fg.2 hW
    have hRf : (W ⊓ ⨆ c, S c).FG := isNoetherian_submodule.1 inferInstance _ inf_le_left
    obtain ⟨c, hc, hle⟩ := exists_level hRf S hS (by
      rintro y ⟨-, hy⟩
      obtain ⟨c, hy⟩ := (Submodule.mem_iSup_of_directed S hS.directed_le).1 hy
      exact ⟨max 0 c, le_max_left _ _, hS (le_max_right _ _) hy⟩)
    set C := max K1 c with hC
    have hC0 : 0 ≤ C := hK1.trans (le_max_left _ _)
    have hKC : K1 ≤ C := le_max_left _ _
    refine ⟨K1 + C + K2 + K0, by positivity, fun a ha t ht ↦ ?_⟩
    obtain ⟨x, z', t', hrel, e1, rfl⟩ := (rel_cons A f).1 ht
    -- a class of the trace on `A i` which gives `x` and `-z'`
    obtain ⟨w', hw1, hw2⟩ := (mv.exact_sum (A := below len (A i) a) (B := below len (U A l) a)
      ((hA i).inter (hlen a)) ((U_open A hA l).inter (hlen a)) j x z').1 (by
        have := congrArg (setHomologyMap k (below_union_sub len (A i) (U A l) a) j) e1
        have h0 := (setHomologyMap k (below_union_sub len (A i) (U A l) a) j).map_zero
        refine Eq.trans ?_ (this.trans h0)
        refine Eq.trans ?_ (map_add _ _ _).symm
        exact congrArg₂ (· + ·) (map_map _ _ _).symm (map_map _ _ _).symm)
    obtain ⟨w, hw⟩ : ∃ w, w = setHomologyMap k (sub_below_inter len (A i) (U A l) a) j w' := ⟨_, rfl⟩
    have hwx : setHomologyMap k (below_mono len Set.inter_subset_left le_rfl) j w = x := by
      rw [hw, map_map]; exact hw1
    have hwz : setHomologyMap k (below_mono len Set.inter_subset_right le_rfl) j w = -z' := by
      rw [hw, map_map]; exact hw2
    have h1 : a ≤ a + K1 := by linarith
    have h2 : K1 ≤ a + K1 := by linarith
    obtain ⟨y, hyW, z, e2, hrz⟩ := hdec a ha w (a + K1) le_rfl h1 h2
    have e3 := congrArg (setHomologyMap k
      (below_mono len (Set.inter_subset_right : A i ∩ U A l ⊆ U A l) (le_refl (a + K1))) j) e2
    have e4 := congrArg (setHomologyMap k
      (below_mono len (Set.inter_subset_left : A i ∩ U A l ⊆ A i) (le_refl (a + K1))) j) e2
    have hwx' := congrArg (setHomologyMap k (below_mono len (subset_refl (A i)) h1) j) hwx
    have hwz' := congrArg (setHomologyMap k (below_mono len (subset_refl (U A l)) h1) j) hwz
    simp only [map_map, map_add, map_neg] at e3 e4 hwx' hwz'
    -- `y` is a sum of classes of the members, hence one of level `C`
    have hyS : y ∈ S c := by
      refine hle ⟨hyW, Submodule.mem_iSup_of_mem (a + K1) ?_⟩
      have hm : a + K1 ≤ max K1 (a + K1) := le_max_right _ _
      have r1 := Submodule.neg_mem _ (rel_mono A f hnat h1 (by linarith) hrel)
      have r2 := Submodule.sub_mem _ r1 hrz
      have r3 := rel_mono A f hnat hm (by linarith) r2
      refine ⟨_, r3, ?_⟩
      change setHomologyMap k _ j (-_ - _) = setHomologyMap k _ j y
      have := congrArg (setHomologyMap k (below_mono len (subset_refl (U A l)) hm) j)
        (hwz'.symm.trans e3)
      simp only [map_map, map_add, map_neg, map_sub] at this ⊢
      rw [this, add_sub_cancel_left]
    obtain ⟨⟨u, ty⟩, hty, hu⟩ := hyS
    have hu' : u = setHomologyMap k (below_mono len Set.inter_subset_right hKC) j y := hu
    subst hu'
    have h3 : a ≤ a + K1 + C := by linarith
    have h4 : a + K1 ≤ a + K1 + C := by linarith
    have h5 : C ≤ a + K1 + C := by linarith
    have hsum := Submodule.add_mem _ (Submodule.add_mem _
      (rel_mono A f hnat h3 (by linarith) hrel) (rel_mono A f hnat h4 (by linarith) hrz))
      (rel_mono A f hnat h5 (by linarith) hty)
    have hzero : setHomologyMap k (below_mono len (subset_refl (U A l)) h3) j z' +
        setHomologyMap k (below_mono len (subset_refl (U A l)) h4) j
          (setHomologyMap k (below_mono len Set.inter_subset_right le_rfl) j z) +
        setHomologyMap k (below_mono len (subset_refl (U A l)) h5) j
          (setHomologyMap k (below_mono len Set.inter_subset_right hKC) j y) = 0 := by
      have := congrArg (setHomologyMap k (below_mono len (subset_refl (U A l)) h4) j)
        (hwz'.symm.trans e3)
      simp only [map_map, map_add, map_neg] at this ⊢
      refine (add_assoc _ _ _).trans ?_
      rw [← this, add_neg_cancel]
    rw [Prod.mk_add_mk, Prod.mk_add_mk, hzero] at hsum
    obtain ⟨y2, hy2⟩ := ih (a + K1 + C) (by linarith) _ hsum
    have g1 : K2 ≤ K1 + C + K2 + K0 := by linarith
    have g2 : C + K0 ≤ K1 + C + K2 + K0 := by linarith
    have g3 : K1 + K0 ≤ K1 + C + K2 + K0 := by linarith
    refine ⟨setHomologyMap k (below_mono len subset_rfl g1) j y2 -
      setHomologyMap k (below_mono len subset_rfl g2) j ty +
      setHomologyMap k (below_mono len subset_rfl g3) j
        (f i K1 (setHomologyMap k (below_mono len Set.inter_subset_left le_rfl) j y)),
      fun b hb hb1 hb2 ↦ ?_⟩
    have k1 := hy2 b (by linarith) (by linarith) (by linarith)
    have k2 := hnat i a (a + K1) h1 (by linarith) x
    have k3 := hnat i K1 (a + K1) h2 (by linarith)
      (setHomologyMap k (below_mono len Set.inter_subset_left le_rfl) j y)
    rw [map_map] at k3
    rw [← hwx', e4, map_add, k3] at k2
    have h6 : a + K1 + K0 ≤ b := by linarith
    have k4 := congrArg (setHomologyMap k (below_mono len (subset_refl T) h6) j) k2
    simp only [map_map, map_add, map_sub] at k1 k4 ⊢
    rw [← k4, ← k1]
    abel

include hnat hcomp mv hlen hnn cs hA hopen hcl hmem hg in
/-- Every class of `T` is, a little higher, a class of one fixed level. -/
theorem bounded_gen (hK0 : 0 ≤ K0) (l : List ι) (i0 : ι) (hcov : ∀ x, x ∈ U A (i0 :: l))
    (hT : T ⊆ A i0) (hincl : ∀ a (h : a ≤ a + K0) (x : setHomology k (below len T a) j),
      f i0 a (setHomologyMap k (below_mono len hT le_rfl) j x) =
        setHomologyMap k (below_mono len subset_rfl h) j x)
    {Kc : ℝ} (hKc : 0 ≤ Kc) (hcontr : ∀ a, 0 < a → ∀ x : setHomology k (below len T a) j,
      ∃ x' : setHomology k (below len T Kc) j, ∀ b, a + Kc ≤ b → ∀ (h1 : a ≤ b) (h2 : Kc ≤ b),
        setHomologyMap k (below_mono len (Set.subset_univ T) h1) j x =
          setHomologyMap k (below_mono len (Set.subset_univ T) h2) j x') :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a, 0 < a → ∀ x : setHomology k (below len T a) j,
      ∃ y : setHomology k (below len T K) j, ∀ b, a + K ≤ b → ∀ (h1 : a ≤ b) (h2 : K ≤ b),
        setHomologyMap k (below_mono len subset_rfl h1) j x =
          setHomologyMap k (below_mono len subset_rfl h2) j y := by
  obtain ⟨K, hK, H⟩ := rel_bounded A f hnat hcomp mv hlen hnn cs hA 𝔅 hopen hcl hmem hg hK0
    (i0 :: l)
  refine ⟨Kc + K + K0, by positivity, fun a ha x ↦ ?_⟩
  obtain ⟨x', hx'⟩ := hcontr a ha x
  have h1 : a ≤ a + Kc := by linarith
  have h2 : Kc ≤ a + Kc := by linarith
  have h3 : a + Kc ≤ a + Kc + K0 := by linarith
  have e := hx' (a + Kc) le_rfl h1 h2
  set d := setHomologyMap k (below_mono len (subset_refl T) h1) j x -
    setHomologyMap k (below_mono len (subset_refl T) h2) j x' with hd
  obtain ⟨y, hy⟩ := H (a + Kc) (by linarith)
    (setHomologyMap k (below_mono len (subset_refl T) h3) j d) (by
      refine (rel_cons A f).2 ⟨setHomologyMap k (below_mono len hT le_rfl) j d, 0, 0,
        Submodule.zero_mem _, ?_, ?_⟩
      · have huniv : (Set.univ : Set X) ⊆ U A (i0 :: l) := fun x _ ↦ hcov x
        have := congrArg (setHomologyMap k (below_mono len huniv (le_refl (a + Kc))) j) e
        simp only [map_map] at this
        rw [map_zero, add_zero, hd]
        simp only [map_sub, map_map]
        exact sub_eq_zero.2 this
      · rw [hincl _ h3, add_zero])
  have g1 : Kc ≤ Kc + K + K0 := by linarith
  have g2 : K ≤ Kc + K + K0 := by linarith
  refine ⟨setHomologyMap k (below_mono len subset_rfl g1) j x' +
    setHomologyMap k (below_mono len subset_rfl g2) j y, fun b hb hb1 hb2 ↦ ?_⟩
  have := hy b (by linarith) (by linarith) (by linarith)
  rw [hd] at this
  simp only [map_map, map_sub, map_add] at this ⊢
  rw [← this]
  abel

end Relation

/-- Classes of one level, and finite rank from each level to a higher one, give both properties. -/
theorem good_of_bounded (hnn : ∀ x, 0 ≤ len x) (cs : LevelSupport k len) {T : Set X} {j : ℕ}
    {K : ℝ} (hK : 0 ≤ K) (H : ∀ a, 0 < a → ∀ x : setHomology k (below len T a) j,
      ∃ y : setHomology k (below len T K) j, ∀ b, a + K ≤ b → ∀ (h1 : a ≤ b) (h2 : K ≤ b),
        setHomologyMap k (below_mono len subset_rfl h1) j x =
          setHomologyMap k (below_mono len subset_rfl h2) j y)
    (hfix : ∀ L : ℝ, ∃ L', ∃ h : L ≤ L',
      (LinearMap.range (setHomologyMap k (below_mono len (subset_refl T) h) j)).FG) :
    Good k len T j := by
  obtain ⟨K', hKK, hf⟩ := hfix K
  have hfn : Module.Finite k (LinearMap.range
    (setHomologyMap k (below_mono len (subset_refl T) hKK) j)) := Module.Finite.iff_fg.2 hf
  constructor
  · have hRf : (LinearMap.range (setHomologyMap k (below_mono len (subset_refl T) hKK) j) ⊓
        LinearMap.ker (setHomologyMap k (below_sub len T K') j)).FG :=
      isNoetherian_submodule.1 inferInstance _ inf_le_left
    obtain ⟨c, hc, hle⟩ := exists_level hRf (fun c ↦ LinearMap.ker (setHomologyMap k
      (below_mono len (subset_refl T) (le_max_left K' c)) j)) (by
        intro c c' hcc y hy
        have h1 : max K' c ≤ max K' c' := max_le_max le_rfl hcc
        have := congrArg (setHomologyMap k (below_mono len (subset_refl T) h1) j)
          (LinearMap.mem_ker.1 hy)
        rw [map_map, map_zero] at this
        exact this) (by
        rintro y ⟨-, hy⟩
        obtain ⟨c, hc, hac, h⟩ := cs.dies T j K' y hy
        refine ⟨c, hc, ?_⟩
        have := congrArg (setHomologyMap k
          (below_mono len (subset_refl T) (le_max_right K' c)) j) (h (below_mono len subset_rfl hac))
        rw [map_map, map_zero] at this
        exact this)
    refine ⟨K + max K' c, by positivity, fun a z hz b hb h ↦ ?_⟩
    rcases le_or_gt a 0 with ha | ha
    · rw [zero_of_nonpos hnn ha z, map_zero]
    obtain ⟨y, hy⟩ := H a ha z
    have hm0 : 0 ≤ max K' c := le_max_of_le_right hc
    have h1 : a ≤ b := by linarith
    have h2 : K ≤ b := by linarith
    have h3 : max K' c ≤ b := by linarith
    have e := hy b (by linarith) h1 h2
    have hyT : setHomologyMap k (below_sub len T K) j y = 0 := by
      have := congrArg (setHomologyMap k (below_sub len T b) j) e
      rw [map_map, map_map, hz] at this
      exact this.symm
    have := hle ⟨⟨y, rfl⟩, by rw [SetLike.mem_coe, LinearMap.mem_ker, map_map]; exact hyT⟩
    have := congrArg (setHomologyMap k (below_mono len (subset_refl T) h3) j)
      (LinearMap.mem_ker.1 this)
    rw [map_map, map_map, map_zero] at this
    exact e.trans this
  · refine ⟨?_⟩
    have : (⊤ : Submodule k (setHomology k T j)) = (LinearMap.range
        (setHomologyMap k (below_mono len (subset_refl T) hKK) j)).map
          (setHomologyMap k (below_sub len T K') j) := by
      refine le_antisymm (fun z _ ↦ ?_) le_top
      obtain ⟨c, hc, w, rfl⟩ := cs.onto T j z
      have h0 : c ≤ c + 1 := by linarith
      obtain ⟨y, hy⟩ := H (c + 1) (by linarith)
        (setHomologyMap k (below_mono len (subset_refl T) h0) j w)
      have := congrArg (setHomologyMap k (below_sub len T (c + 1 + K)) j)
        (hy (c + 1 + K) le_rfl (by linarith) (by linarith))
      simp only [map_map] at this
      refine ⟨_, ⟨y, rfl⟩, ?_⟩
      rw [map_map, this]
    rw [this]
    exact hf.map _

/-- A retract up to homotopy, with bounded increase of the level, inherits both properties. -/
theorem good_of_retract {T Y : Set X} {j : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (F : ∀ a, setHomology k (below len Y a) j →ₗ[k] setHomology k (below len T (a + K)) j)
    (G : ∀ a, setHomology k (below len T a) j →ₗ[k] setHomology k (below len Y (a + K)) j)
    (F' : setHomology k Y j →ₗ[k] setHomology k T j) (G' : setHomology k T j →ₗ[k] setHomology k Y j)
    (hF : ∀ a z, setHomologyMap k (below_sub len T _) j (F a z) =
      F' (setHomologyMap k (below_sub len Y a) j z))
    (hG : ∀ a b (h : a ≤ b) (h' : a + K ≤ b + K) z,
      G b (setHomologyMap k (below_mono len subset_rfl h) j z) =
        setHomologyMap k (below_mono len subset_rfl h') j (G a z))
    (hGF : ∀ a (h : a ≤ a + K + K) z,
      G _ (F a z) = setHomologyMap k (below_mono len subset_rfl h) j z)
    (hGF' : ∀ z, G' (F' z) = z) (h : Good k len T j) : Good k len Y j := by
  obtain ⟨⟨β, hβ0, hβ⟩, hfin⟩ := h
  refine ⟨⟨β + K + K, by positivity, fun a z hz b hb hab ↦ ?_⟩, ?_⟩
  · have h1 : a + K ≤ a + K + β := by linarith
    have h2 := hβ (a + K) (F a z) (by rw [hF, hz, map_zero]) (a + K + β) le_rfl
      (below_mono len subset_rfl h1)
    have h3 := hG (a + K) (a + K + β) h1 (by linarith) (F a z)
    rw [h2, map_zero, hGF a (by linarith), map_map] at h3
    have h4 : a + K + β + K ≤ b := by linarith
    have := congrArg (setHomologyMap k (below_mono len (subset_refl Y) h4) j) h3
    rw [map_map, map_zero] at this
    exact this.symm
  · exact Module.Finite.of_injective F' fun x y hxy ↦ by rw [← hGF' x, ← hGF' y, hxy]

end Fixed

end RecipLen
