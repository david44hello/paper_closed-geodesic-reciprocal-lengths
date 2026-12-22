-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Tactic

/-!
The class of a path or of a free loop under a homomorphism from the fundamental group to a
commutative group.
-/

@[expose] public section

open scoped unitInterval

noncomputable section

namespace RecipLen

namespace LoopClass

variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X] {x₀ : X} {A : Type} [CommGroup A]
  (φ : FundamentalGroup X x₀ →* A)

/-- The class of a path: close it up by the chosen paths from the base point. -/
def cl {x y : X} (p : Path x y) : A :=
  φ (FundamentalGroup.fromPath
    (((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x)).trans (Path.Homotopic.Quotient.mk p)).trans
      (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ y)).symm))

theorem cl_congr {x y : X} {p q : Path x y} (h : p.Homotopic q) : cl φ p = cl φ q := by
  unfold cl
  rw [Path.Homotopic.Quotient.eq.2 h]

theorem cl_ext {x y x' y' : X} (p : Path x y) (q : Path x' y') (h : ∀ t, p t = q t) :
    cl φ p = cl φ q := by
  obtain rfl : x = x' := by simpa using h 0
  obtain rfl : y = y' := by simpa using h 1
  congr 1
  ext t
  exact h t

theorem cl_trans {x y z : X} (p : Path x y) (q : Path y z) :
    cl φ (p.trans q) = cl φ p * cl φ q := by
  unfold cl
  rw [mul_comm, ← map_mul]
  congr 1
  rw [FundamentalGroup.mul_def]
  change FundamentalGroup.fromPath _ = FundamentalGroup.fromPath _
  congr 1
  generalize (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x)) = a
  generalize (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ y)) = b
  generalize (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ z)) = c
  rw [Path.Homotopic.Quotient.mk_trans]
  generalize (Path.Homotopic.Quotient.mk p) = p
  generalize (Path.Homotopic.Quotient.mk q) = q
  change _ = ((a.trans p).trans b.symm).trans ((b.trans q).trans c.symm)
  have h : b.symm.trans ((b.trans q).trans c.symm) = q.trans c.symm := by
    rw [← Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  rw [Path.Homotopic.Quotient.trans_assoc (a.trans p), h]
  simp only [Path.Homotopic.Quotient.trans_assoc]

theorem cl_loop (p : Path x₀ x₀) :
    cl φ p = φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) := by
  unfold cl
  generalize (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x₀)) = a
  generalize (Path.Homotopic.Quotient.mk p) = p
  have h : FundamentalGroup.fromPath ((a.trans p).trans a.symm) =
      (FundamentalGroup.fromPath a)⁻¹ *
        (FundamentalGroup.fromPath p * FundamentalGroup.fromPath a) := rfl
  rw [h, map_mul, map_mul, map_inv]
  rw [mul_comm (φ (FundamentalGroup.fromPath p)), inv_mul_cancel_left]

section W

variable {Y Z : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y] [TopologicalSpace Z]
  [SimplyConnectedSpace Z]

/-- The class of the image of any path from `y` to `y'` in a simply connected parameter space. -/
def W (f : C(Y, X)) (y y' : Y) : A :=
  cl φ ((PathConnectedSpace.somePath y y').map f.continuous)

theorem W_eq (f : C(Y, X)) {y y' : Y} (p : Path y y') : W φ f y y' = cl φ (p.map f.continuous) :=
  cl_congr φ ((SimplyConnectedSpace.paths_homotopic _ _).map f)

theorem W_mul (f : C(Y, X)) (y y' y'' : Y) : W φ f y y' * W φ f y' y'' = W φ f y y'' := by
  rw [W_eq φ f ((PathConnectedSpace.somePath y y').trans (PathConnectedSpace.somePath y' y'')),
    Path.map_trans, cl_trans]
  rfl

theorem W_self (f : C(Y, X)) (y : Y) : W φ f y y = 1 :=
  mul_eq_left.1 (W_mul φ f y y y)

theorem W_symm (f : C(Y, X)) (y y' : Y) : W φ f y' y = (W φ f y y')⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [W_mul, W_self])

theorem W_comp (f : C(Y, X)) (h : C(Z, Y)) (z z' : Z) :
    W φ (f.comp h) z z' = W φ f (h z) (h z') := by
  rw [W_eq φ f ((PathConnectedSpace.somePath z z').map h.continuous)]
  exact cl_ext φ _ _ fun _ ↦ rfl

theorem W_const (x : X) (y y' : Y) : W φ (ContinuousMap.const Y x) y y' = 1 := by
  have h := W_comp φ (ContinuousMap.const Y x) (ContinuousMap.const Y y) y y'
  rw [ContinuousMap.const_apply, ContinuousMap.const_apply, W_self] at h
  exact h

end W

/-- the projection to the circle -/
def toCircle : C(ℝ, AddCircle (1 : ℝ)) := ⟨fun t ↦ (t : AddCircle (1 : ℝ)), AddCircle.continuous_mk' 1⟩

theorem toCircle_zero : toCircle 0 = toCircle 1 :=
  (QuotientAddGroup.mk_zero _).trans (AddCircle.coe_period (1 : ℝ)).symm

/-- Freely homotopic loops have the same class. -/
theorem W_eq_of_homotopic {g₀ g₁ : C(AddCircle (1 : ℝ), X)} (h : g₀.Homotopic g₁) :
    W φ (g₀.comp toCircle) 0 1 = W φ (g₁.comp toCircle) 0 1 := by
  obtain ⟨H⟩ := h
  let K : C(ℝ × ℝ, X) :=
    ⟨fun z ↦ H (Set.projIcc 0 1 zero_le_one z.1, toCircle z.2),
      H.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk
        (toCircle.continuous.comp continuous_snd))⟩
  let i : ℝ → C(ℝ, ℝ × ℝ) := fun s ↦ ⟨fun t ↦ (s, t), by fun_prop⟩
  let j : ℝ → C(ℝ, ℝ × ℝ) := fun t ↦ ⟨fun s ↦ (s, t), by fun_prop⟩
  have e0 : g₀.comp toCircle = K.comp (i 0) := by
    ext t
    change g₀ (toCircle t) = H (Set.projIcc 0 1 zero_le_one 0, toCircle t)
    rw [Set.projIcc_left]
    exact (H.apply_zero _).symm
  have e1 : g₁.comp toCircle = K.comp (i 1) := by
    ext t
    change g₁ (toCircle t) = H (Set.projIcc 0 1 zero_le_one 1, toCircle t)
    rw [Set.projIcc_right]
    exact (H.apply_one _).symm
  have e2 : K.comp (j 0) = K.comp (j 1) := by
    ext s
    change H (Set.projIcc 0 1 zero_le_one s, toCircle 0) =
      H (Set.projIcc 0 1 zero_le_one s, toCircle 1)
    rw [toCircle_zero]
  have h2 : W φ K (0, 0) (1, 0) = W φ K (0, 1) (1, 1) := by
    have a1 := W_comp φ K (j 0) 0 1
    have a2 := W_comp φ K (j 1) 0 1
    rw [e2, a2] at a1
    exact a1.symm
  rw [e0, e1, W_comp, W_comp]
  change W φ K (0, 0) (0, 1) = W φ K (1, 0) (1, 1)
  have h3 := W_mul φ K (0, 0) (0, 1) (1, 1)
  rw [← W_mul φ K (0, 0) (1, 0) (1, 1), ← h2, mul_comm] at h3
  exact mul_left_cancel h3

/-- Every element of the fundamental group is represented by a curve on the line. -/
theorem exists_curve (g : FundamentalGroup X x₀) :
    ∃ a : C(ℝ, X), a 0 = x₀ ∧ a 1 = x₀ ∧ W φ a 0 1 = φ g := by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  refine ⟨⟨p.extend, p.continuous_extend⟩, by simp, by simp, ?_⟩
  let q : Path (0 : ℝ) 1 := ⟨⟨fun t : I ↦ (t : ℝ), continuous_subtype_val⟩, rfl, rfl⟩
  have h : cl φ p = φ g := by rw [cl_loop, hp]
  rw [W_eq φ _ q, ← h]
  exact cl_ext φ _ _ fun t ↦ p.extend_apply t.2

/-- The class over an interval depends only on the values there. -/
theorem W_congr {f g : C(ℝ, X)} {a b : ℝ} (hab : a ≤ b) (h : ∀ t ∈ Set.Icc a b, f t = g t) :
    W φ f a b = W φ g a b := by
  let c : C(ℝ, ℝ) := ⟨fun t ↦ max a (min b t), by fun_prop⟩
  have ha : c a = a := by change max a (min b a) = a; simp
  have hb : c b = b := by change max a (min b b) = b; simp [hab]
  have e : f.comp c = g.comp c := by
    ext t
    exact h _ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have h1 := W_comp φ f c a b
  have h2 := W_comp φ g c a b
  rw [ha, hb] at h1 h2
  rw [← h1, ← h2, e]

section Period

variable {f : C(ℝ, X)}

theorem W_shift (f : C(ℝ, X)) (s a b : ℝ) (g : C(ℝ, X)) (hg : ∀ t, g t = f (s + t)) :
    W φ g a b = W φ f (s + a) (s + b) := by
  have h := W_comp φ f ⟨fun t ↦ s + t, by fun_prop⟩ a b
  rw [show f.comp ⟨fun t ↦ s + t, by fun_prop⟩ = g from by ext t; exact (hg t).symm] at h
  exact h

theorem W_period_shift {T : ℝ} (hT : Function.Periodic f T) (a b : ℝ) :
    W φ f (T + a) (T + b) = W φ f a b :=
  (W_shift φ f T a b f fun t ↦ by rw [add_comm]; exact (hT t).symm).symm

/-- The class over a period does not depend on the starting point. -/
theorem W_period {T : ℝ} (hT : Function.Periodic f T) (a : ℝ) :
    W φ f a (a + T) = W φ f 0 T := by
  have h1 := W_period_shift φ hT 0 a
  rw [add_zero] at h1
  rw [← W_mul φ f a 0 (a + T), ← W_mul φ f 0 T (a + T), add_comm a T, h1, W_symm φ f 0 a,
    mul_comm (W φ f 0 T), inv_mul_cancel_left]

theorem W_nat_mul {T : ℝ} (hT : Function.Periodic f T) (k : ℕ) :
    W φ f 0 (k * T) = W φ f 0 T ^ k := by
  induction k with
  | zero => simp [W_self]
  | succ k ih =>
    rw [← W_mul φ f 0 (k * T), ih, pow_succ]
    congr 1
    rw [show ((k + 1 : ℕ) : ℝ) * T = k * T + T by push_cast; ring]
    exact W_period φ hT _

/-- The reversed curve has the inverse class. -/
theorem W_reflect {T : ℝ} (hT : Function.Periodic f T) (s : ℝ) (g : C(ℝ, X))
    (hg : ∀ t, g t = f (s - t)) : W φ g 0 T = (W φ f 0 T)⁻¹ := by
  have h := W_comp φ f ⟨fun t ↦ s - t, by fun_prop⟩ 0 T
  rw [show f.comp ⟨fun t ↦ s - t, by fun_prop⟩ = g from by ext t; exact (hg t).symm] at h
  rw [h]
  change W φ f (s - 0) (s - T) = _
  rw [sub_zero, W_symm φ f (s - T) s, ← W_period φ hT (s - T), sub_add_cancel]

end Period

end LoopClass

end RecipLen
