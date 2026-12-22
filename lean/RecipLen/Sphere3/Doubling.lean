-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import RecipLen.Sphere3.Potential

/-!
The doubling inequality (7): the number of classes at a cut that do not extend to the whole loop
space does not decrease under doubling, and in the case of equality the class of degree three acts
injectively on the images of the classes with a torsion lift.
-/

@[expose] public section

noncomputable section

namespace RecipLen

theorem finrank_map_add_inf_ker {k V W : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [Module.Finite k V] (f : V →ₗ[k] W) (S : Submodule k V) :
    Module.finrank k (S.map f) + Module.finrank k (LinearMap.ker f ⊓ S : Submodule k V) =
      Module.finrank k S := by
  have e := LinearMap.finrank_range_add_finrank_ker (f.domRestrict S)
  rw [LinearMap.range_domRestrict] at e
  have e2 : (LinearMap.ker (f.domRestrict S)).map S.subtype = LinearMap.ker f ⊓ S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, y.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← e2, Submodule.finrank_map_subtype_eq]
  exact e

namespace Coh

variable {k : Type} [Field k] {L : Type} [Preorder L] (T : Coh k L) {a b c : L} (h : a ≤ b)
  (h' : b ≤ c)

/-- The classes on `b` that extend to `c`. -/
def ext (j : ℕ) : Submodule k (T.H h j) := LinearMap.range (T.res h (h.trans h') le_rfl h' j)

/-- The number of independent classes on `b` modulo those that extend to `c`. -/
def codim (j : ℕ) : ℕ := Module.finrank k (T.H h j) - Module.finrank k (T.ext h h' j)

end Coh

namespace ReflectionCalculus

variable {L : Type} [Preorder L] {Q : ReflectionGroups L} (C : ReflectionCalculus Q)

section Module

variable {a b : L} (h : a ≤ b) [gG : ∀ j, Module.Finite (ZMod 2) (Q.G.H h j)]

/-- Counting generators of a graded submodule over `𝔽₂[U]` by its ranks in two consecutive high
degrees and the kernel of `U`. -/
theorem sum_finrank_map_GR_le (S : ∀ j, Submodule (ZMod 2) (Q.G.H h j))
    (hS : ∀ j, (S j).map (C.U h j) ≤ S (j + 2)) (q : ℕ) :
    ∑ j ∈ Finset.range (q + 2), Module.finrank (ZMod 2) ((S j).map (Q.GR h j)) ≤
      Module.finrank (ZMod 2) (S q) + Module.finrank (ZMod 2) (S (q + 1)) +
        ∑ j ∈ Finset.range q, Module.finrank (ZMod 2) (LinearMap.ker (C.U h j)) := by
  induction q with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_zero]
    have h1 := Submodule.finrank_map_le (Q.GR h 0) (S 0)
    have h2 := Submodule.finrank_map_le (Q.GR h 1) (S 1)
    exact (add_le_add h1 h2).trans (Nat.le_add_right _ _)
  | succ q ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ _ q]
    have e1 := finrank_map_add_inf_ker (Q.GR h (q + 2)) (S (q + 2))
    have e2 := finrank_map_add_inf_ker (C.U h q) (S q)
    have e3 : Module.finrank (ZMod 2) ((S q).map (C.U h q)) ≤
        Module.finrank (ZMod 2) (LinearMap.ker (Q.GR h (q + 2)) ⊓ S (q + 2) : Submodule _ _) := by
      refine Submodule.finrank_mono (le_inf ?_ (hS q))
      rw [C.ker_GR]
      exact LinearMap.map_le_range
    have e4 : Module.finrank (ZMod 2) (LinearMap.ker (C.U h q) ⊓ S q : Submodule _ _) ≤
        Module.finrank (ZMod 2) (LinearMap.ker (C.U h q)) := Submodule.finrank_mono inf_le_left
    change _ + Module.finrank (ZMod 2) ((S (q + 2)).map (Q.GR h (q + 2))) ≤
      Module.finrank (ZMod 2) (S (q + 1)) + Module.finrank (ZMod 2) (S (q + 2)) + _
    omega

/-- The total rank for the reversal in terms of the module over `𝔽₂[U]`: rank of the free part and
twice the number of torsion generators. -/
theorem sum_finrank_R [gR : ∀ j, Module.Finite (ZMod 2) (Q.R.H h j)] (q : ℕ) :
    ∑ j ∈ Finset.range (q + 2), Module.finrank (ZMod 2) (Q.R.H h j) =
      Module.finrank (ZMod 2) (Q.G.H h q) + Module.finrank (ZMod 2) (Q.G.H h (q + 1)) +
        ∑ j ∈ Finset.range q, Module.finrank (ZMod 2) (LinearMap.ker (C.U h j)) +
        ∑ j ∈ Finset.range (q + 1), Module.finrank (ZMod 2) (LinearMap.ker (C.U h j)) := by
  have hb : ∀ j, Module.finrank (ZMod 2) (Q.R.H h (j + 1)) =
      Module.finrank (ZMod 2) (LinearMap.range (Q.GR h (j + 1))) +
        Module.finrank (ZMod 2) (LinearMap.ker (C.U h j)) := by
    intro j
    have := LinearMap.finrank_range_add_finrank_ker (C.RG h j)
    rw [C.ker_RG, ← C.ker_U] at this
    omega
  have hg : ∀ j, Module.finrank (ZMod 2) (LinearMap.range (Q.GR h (j + 2))) +
      Module.finrank (ZMod 2) (Q.G.H h j) = Module.finrank (ZMod 2) (Q.G.H h (j + 2)) +
        Module.finrank (ZMod 2) (LinearMap.ker (C.U h j)) := by
    intro j
    have e1 := LinearMap.finrank_range_add_finrank_ker (Q.GR h (j + 2))
    have e2 := LinearMap.finrank_range_add_finrank_ker (C.U h j)
    rw [C.ker_GR] at e1
    omega
  induction q with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_zero, Finset.sum_range_one]
    have e0 := LinearMap.finrank_range_add_finrank_ker (Q.GR h 0)
    rw [C.ker_GR_zero, C.range_GR_zero, finrank_top, finrank_bot] at e0
    have e1 := LinearMap.finrank_range_add_finrank_ker (Q.GR h 1)
    rw [C.ker_GR_one, finrank_bot] at e1
    have e2 := hb 0
    have e1' : Module.finrank (ZMod 2) (LinearMap.range (Q.GR h (0 + 1))) + 0 =
      Module.finrank (ZMod 2) (Q.G.H h (0 + 1)) := e1
    have e2' : Module.finrank (ZMod 2) (Q.R.H h 1) =
      Module.finrank (ZMod 2) (LinearMap.range (Q.GR h (0 + 1))) +
        Module.finrank (ZMod 2) (LinearMap.ker (C.U h 0)) := e2
    omega
  | succ q ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ q, Finset.sum_range_succ _ (q + 1),
      Finset.sum_range_succ _ q]
    have e1 := hb (q + 1)
    have e2 := hg q
    have e1' : Module.finrank (ZMod 2) (Q.R.H h (q + 2)) =
      Module.finrank (ZMod 2) (LinearMap.range (Q.GR h (q + 2))) +
        Module.finrank (ZMod 2) (LinearMap.ker (C.U h (q + 1))) := e1
    change _ = Module.finrank (ZMod 2) (Q.G.H h (q + 1)) +
      Module.finrank (ZMod 2) (Q.G.H h (q + 2)) + _ + _
    omega

end Module

/-- `U³` in degree `j`. -/
def U3 {a b : L} (h : a ≤ b) (j : ℕ) : Q.G.H h j →ₗ[ZMod 2] Q.G.H h (j + 2 + 2 + 2) :=
  (C.U h (j + 2 + 2)).comp ((C.U h (j + 2)).comp (C.U h j))

/-- The classes of the reversal group which lift to a class for `O(2)` killed by `U³`. -/
def torsionLift {a b : L} (h : a ≤ b) (j : ℕ) : Submodule (ZMod 2) (Q.R.H h j) :=
  (LinearMap.ker (C.U3 h j)).map (Q.GR h j)

/-- The part of [CROSS, Proposition 4.1] on lifts: every class is the sum of a class with a lift to
`O(2)` and of the product of `η` with a class that has a lift killed by `U³`. -/
def LiftsToO2 {a b : L} (h : a ≤ b) : Prop :=
  (∀ j < 3, LinearMap.range (Q.GR h j) = ⊤) ∧
    ∀ j, LinearMap.range (Q.GR h (j + 3)) ⊔ (C.torsionLift h j).map (C.η h j) = ⊤

section Doubling

variable {a b c : L} (h : a ≤ b) (h' : b ≤ c)

theorem GR_res {a b a' b' : L} (h : a ≤ b) (h' : a' ≤ b') (ha : a ≤ a') (hb : b ≤ b') (j : ℕ)
    (x : Q.G.H h' j) : Q.GR h j (Q.G.res h h' ha hb j x) = Q.R.res h h' ha hb j (Q.GR h' j x) := by
  change Q.KR h j (Q.GK h j _) = Q.R.res _ _ _ _ _ (Q.KR h' j (Q.GK h' j x))
  rw [Q.GK_res, Q.KR_res]

/-- The images at `b` of the classes with a torsion lift on `c`. -/
def imTorsion (j : ℕ) : Submodule (ZMod 2) (Q.R.H h j) :=
  (C.torsionLift (h.trans h') j).map (Q.R.res h (h.trans h') le_rfl h' j)

/-- **The doubling inequality (7)**. `b` is the cut `2a`; `N` bounds the degrees
of the groups for the reversal at `2a` and at `a`; the restriction to the loops fixed by the half
turn is bijective in high degrees. -/
theorem doubling (hlift : C.LiftsToO2 (h.trans h'))
    [gR : ∀ j, Module.Finite (ZMod 2) (Q.R.H h j)]
    [gR' : ∀ j, Module.Finite (ZMod 2) (Q.R.H (Q.mono h) j)] {N : ℕ}
    (hN : ∀ j ≥ N, Subsingleton (Q.R.H h j))
    (hhigh : ∃ N₀, ∀ q ≥ N₀, Function.Bijective (C.εLow h q q)) :
    ∃ N₁, ∀ n ≥ N₁,
      ∑ j ∈ Finset.range n, Q.R.codim (Q.mono h) (Q.mono h') j ≤
        ∑ j ∈ Finset.range n, Q.R.codim h h' j ∧
      (∑ j ∈ Finset.range n, Q.R.codim h h' j ≤
        ∑ j ∈ Finset.range n, Q.R.codim (Q.mono h) (Q.mono h') j →
        ∀ i, ∀ x ∈ C.imTorsion h h' i, C.η h i x = 0 → x = 0) := by
  obtain ⟨N₀, hN₀⟩ := hhigh
  refine ⟨N + N₀ + 3, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have gK : ∀ j, Module.Finite (ZMod 2) (Q.K.H h j) := fun j ↦ C.K_finite h j fun i _ ↦ gR i
  have gG : ∀ j, Module.Finite (ZMod 2) (Q.G.H h j) := fun j ↦ C.G_finite h j (gK j)
  have hU : ∀ j ≥ N, Function.Injective (C.U h j) := by
    intro j hj
    have := hN (j + 1) (by omega)
    rw [← LinearMap.ker_eq_bot, C.ker_U]
    exact range_eq_bot_of_subsingleton _
  have hu0 : Module.finrank (ZMod 2) (LinearMap.ker (C.U h (m + 1))) = 0 := by
    rw [LinearMap.ker_eq_bot.2 (hU _ (by omega)), finrank_bot]
  set t := ∑ j ∈ Finset.range (m + 1), Module.finrank (ZMod 2) (LinearMap.ker (C.U h j)) with ht
  -- total rank at `2a`
  have hB := C.sum_finrank_R h (m + 1)
  rw [Finset.sum_range_succ _ (m + 1), hu0, add_zero, ← ht] at hB
  -- the free rank is the total rank at `a`
  have hf : Module.finrank (ZMod 2) (Q.G.H h (m + 1)) +
      Module.finrank (ZMod 2) (Q.G.H h (m + 1 + 1)) =
        ∑ j ∈ Finset.range (m + 3), Module.finrank (ZMod 2) (Q.R.H (Q.mono h) j) := by
    have e1 := LinearMap.finrank_range_add_finrank_ker (C.KG h (m + 1))
    rw [C.range_KG, finrank_top, C.ker_KG, LinearMap.finrank_range_of_inj
      (LinearMap.ker_eq_bot.1 (C.ker_GK h _))] at e1
    have e2 := (LinearEquiv.ofBijective _ (hN₀ (m + 1 + 1) (by omega))).finrank_eq
    rw [Module.finrank_pi_fintype,
      Fin.sum_univ_eq_sum_range (fun j ↦ Module.finrank (ZMod 2) (Q.R.H (Q.mono h) j))] at e2
    exact e1.trans e2
  -- the images of the global classes for `O(2)`
  let S : ∀ j, Submodule (ZMod 2) (Q.G.H h j) := fun j ↦ Q.G.ext h h' j
  have hS := C.sum_finrank_map_GR_le h S (fun j ↦ by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨C.U _ j x, (C.U_res _ _ _ _ _ _).symm⟩) (m + 1)
  have hVa : Module.finrank (ZMod 2) (S (m + 1)) + Module.finrank (ZMod 2) (S (m + 1 + 1)) ≤
      ∑ j ∈ Finset.range (m + 3), Module.finrank (ZMod 2) (Q.R.ext (Q.mono h) (Q.mono h') j) := by
    -- first compare with the images for the group `K`
    have e1 := finrank_map_add_inf_ker (C.KG h (m + 1)) (Q.K.ext h h' (m + 1 + 1))
    have e2 : S (m + 1) ≤ (Q.K.ext h h' (m + 1 + 1)).map (C.KG h (m + 1)) := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨y, rfl⟩ : x ∈ LinearMap.range (C.KG (h.trans h') (m + 1)) := by
        rw [C.range_KG]; trivial
      exact ⟨_, ⟨y, rfl⟩, C.KG_res _ _ _ _ _ _⟩
    have e3 : (S (m + 1 + 1)).map (Q.GK h (m + 1 + 1)) ≤
        LinearMap.ker (C.KG h (m + 1)) ⊓ Q.K.ext h h' (m + 1 + 1) := by
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨?_, ⟨Q.GK _ _ x, (Q.GK_res _ _ _ _ _ _).symm⟩⟩
      rw [SetLike.mem_coe, C.ker_KG]
      exact ⟨_, rfl⟩
    have e4 := Submodule.finrank_mono e2
    have e5 := Submodule.finrank_mono e3
    rw [← (Submodule.equivMapOfInjective _ (LinearMap.ker_eq_bot.1 (C.ker_GK h _)) _).finrank_eq]
      at e5
    -- then restrict to the loops fixed by the half turn
    have e6 : Module.finrank (ZMod 2) (Q.K.ext h h' (m + 1 + 1)) ≤
        ∑ j ∈ Finset.range (m + 3),
          Module.finrank (ZMod 2) (Q.R.ext (Q.mono h) (Q.mono h') j) := by
      rw [← Fin.sum_univ_eq_sum_range
        (fun j ↦ Module.finrank (ZMod 2) (Q.R.ext (Q.mono h) (Q.mono h') j)),
        ← Module.finrank_pi_fintype]
      refine LinearMap.finrank_le_finrank_of_injective
        (f := LinearMap.pi fun l : Fin (m + 3) ↦
          ((C.ε h (m + 1 + 1) l).comp (Q.K.ext h h' (m + 1 + 1)).subtype).codRestrict
            (Q.R.ext (Q.mono h) (Q.mono h') l) ?_) ?_
      · rintro ⟨_, x, rfl⟩
        exact ⟨_, (C.ε_res h (h.trans h') le_rfl h' (m + 1 + 1) l x).symm⟩
      · intro x y hxy
        refine Subtype.ext ((hN₀ (m + 1 + 1) (by omega)).1 (funext fun l ↦ ?_))
        exact congrArg Subtype.val (congrFun hxy l)
    omega
  -- the torsion classes
  let S' : ∀ j, Submodule (ZMod 2) (Q.G.H h j) := fun j ↦
    (LinearMap.ker (C.U3 (h.trans h') j)).map (Q.G.res h (h.trans h') le_rfl h' j)
  have hU3 : ∀ j, ∀ x ∈ S' j, C.U3 h j x = 0 := by
    rintro j _ ⟨x, hx, rfl⟩
    change C.U h _ (C.U h _ (C.U h _ _)) = 0
    rw [C.U_res, C.U_res, C.U_res]
    exact (congrArg _ hx).trans (map_zero _)
  have hS' := C.sum_finrank_map_GR_le h S' (fun j ↦ by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨C.U _ j x, ?_, (C.U_res _ _ _ _ _ _).symm⟩
    exact (congrArg (C.U (h.trans h') _) hx).trans (map_zero _)) (m + 1)
  have hS0 : ∀ j ≥ N, Module.finrank (ZMod 2) (S' j) = 0 := by
    intro j hj
    have : S' j = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
      have e := hU3 j x hx
      have i1 := (injective_iff_map_eq_zero _).1 (hU (j + 2 + 2) (by omega)) _ e
      have i2 := (injective_iff_map_eq_zero _).1 (hU (j + 2) (by omega)) _ i1
      exact (injective_iff_map_eq_zero _).1 (hU j hj) _ i2
    rw [this, finrank_bot]
  rw [hS0 _ (by omega), hS0 _ (by omega), zero_add, zero_add, ← ht] at hS'
  have hO : ∀ j, (S' j).map (Q.GR h j) = C.imTorsion h h' j := by
    intro j
    unfold imTorsion torsionLift
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
    exact LinearMap.ext fun x ↦ GR_res h (h.trans h') le_rfl h' j x
  replace hS' : ∑ j ∈ Finset.range (m + 1 + 2), Module.finrank (ZMod 2) (C.imTorsion h h' j) ≤ t :=
    (Finset.sum_congr rfl fun j _ ↦ by rw [← hO j]).trans_le hS'
  -- the classes that extend
  have hV0 : ∀ j < 3, Q.R.ext h h' j ≤ (S j).map (Q.GR h j) := by
    rintro j hj _ ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ : x ∈ LinearMap.range (Q.GR (h.trans h') j) := by
      rw [hlift.1 j hj]; trivial
    exact ⟨_, ⟨z, rfl⟩, GR_res _ _ _ _ _ _⟩
  have hV1 : ∀ j, Q.R.ext h h' (j + 3) ≤
      (S (j + 3)).map (Q.GR h (j + 3)) ⊔ (C.imTorsion h h' j).map (C.η h j) := by
    rintro j _ ⟨x, rfl⟩
    have : x ∈ LinearMap.range (Q.GR (h.trans h') (j + 3)) ⊔
        (C.torsionLift (h.trans h') j).map (C.η (h.trans h') j) := by
      rw [hlift.2 j]; trivial
    obtain ⟨_, ⟨z, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩ := Submodule.mem_sup.1 this
    rw [map_add]
    refine Submodule.add_mem_sup ⟨_, ⟨z, rfl⟩, GR_res _ _ _ _ _ _⟩ ?_
    exact ⟨_, ⟨y, hy, rfl⟩, C.η_res _ _ _ _ _ _⟩
  have split3 : ∀ f : ℕ → ℕ, ∑ j ∈ Finset.range (m + 3), f j =
      ∑ j ∈ Finset.range m, f (j + 3) + (f 0 + f 1 + f 2) := by
    intro f
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
    change ∑ j ∈ Finset.range m, f (j + 3) + f 2 + f 1 + f 0 = _
    ring
  set o := fun j ↦ Module.finrank (ZMod 2) (C.imTorsion h h' j) with ho
  set o' := fun j ↦ Module.finrank (ZMod 2) ((C.imTorsion h h' j).map (C.η h j)) with ho'
  have hoo : ∀ j, o' j ≤ o j := fun j ↦ Submodule.finrank_map_le _ _
  have hV : ∑ j ∈ Finset.range (m + 3), Module.finrank (ZMod 2) (Q.R.ext h h' j) ≤
      ∑ j ∈ Finset.range (m + 3), Module.finrank (ZMod 2) ((S j).map (Q.GR h j)) +
        ∑ j ∈ Finset.range m, o' j := by
    rw [split3, split3]
    have e0 := Submodule.finrank_mono (hV0 0 (by omega))
    have e1 := Submodule.finrank_mono (hV0 1 (by omega))
    have e2 := Submodule.finrank_mono (hV0 2 (by omega))
    have e3 : ∑ j ∈ Finset.range m, Module.finrank (ZMod 2) (Q.R.ext h h' (j + 3)) ≤
        ∑ j ∈ Finset.range m, Module.finrank (ZMod 2) ((S (j + 3)).map (Q.GR h (j + 3))) +
          ∑ j ∈ Finset.range m, o' j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ ↦ (Submodule.finrank_mono (hV1 j)).trans
        (Submodule.finrank_add_le_finrank_add_finrank _ _)
    omega
  have hO1 : ∑ j ∈ Finset.range m, o j ≤ t := by
    refine le_trans ?_ hS'
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have hO2 : ∑ j ∈ Finset.range m, o' j ≤ ∑ j ∈ Finset.range m, o j :=
    Finset.sum_le_sum fun j _ ↦ hoo j
  -- total numbers
  have c1 : ∑ j ∈ Finset.range (m + 3), Q.R.codim h h' j +
      ∑ j ∈ Finset.range (m + 3), Module.finrank (ZMod 2) (Q.R.ext h h' j) =
        ∑ j ∈ Finset.range (m + 3), Module.finrank (ZMod 2) (Q.R.H h j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (Submodule.finrank_le _)
  have c2 : ∑ j ∈ Finset.range (m + 3), Q.R.codim (Q.mono h) (Q.mono h') j +
      ∑ j ∈ Finset.range (m + 3), Module.finrank (ZMod 2) (Q.R.ext (Q.mono h) (Q.mono h') j) =
        ∑ j ∈ Finset.range (m + 3), Module.finrank (ZMod 2) (Q.R.H (Q.mono h) j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (Submodule.finrank_le _)
  have hS2 : ∑ j ∈ Finset.range (m + 3), Module.finrank (ZMod 2) ((S j).map (Q.GR h j)) ≤
      Module.finrank (ZMod 2) (S (m + 1)) + Module.finrank (ZMod 2) (S (m + 1 + 1)) + t := hS
  have hB2 : ∑ j ∈ Finset.range (m + 3), Module.finrank (ZMod 2) (Q.R.H h j) =
      Module.finrank (ZMod 2) (Q.G.H h (m + 1)) + Module.finrank (ZMod 2) (Q.G.H h (m + 1 + 1)) +
        t + t := hB
  refine ⟨by omega, fun heq i x hx hx0 ↦ ?_⟩
  by_cases hi : i < m
  · have e1 : ∑ j ∈ Finset.range m, o j = ∑ j ∈ Finset.range m, o' j := by omega
    have e2 := (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hoo j).1 e1.symm i (Finset.mem_range.2 hi)
    have e3 := finrank_map_add_inf_ker (C.η h i) (C.imTorsion h h' i)
    have e4 : Module.finrank (ZMod 2)
        (LinearMap.ker (C.η h i) ⊓ C.imTorsion h h' i : Submodule _ _) = 0 := by
      change o' i = o i at e2
      simp only [ho, ho'] at e2
      omega
    have e5 := Submodule.finrank_eq_zero.1 e4
    have : x ∈ (LinearMap.ker (C.η h i) ⊓ C.imTorsion h h' i : Submodule _ _) := ⟨hx0, hx⟩
    rwa [e5, Submodule.mem_bot] at this
  · have := hN i (by omega)
    exact Subsingleton.elim _ _

end Doubling

end ReflectionCalculus

end RecipLen
