-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Archimedean

/-!
A subadditive sequence which is also superadditive up to a constant grows linearly up to a
constant.
-/

@[expose] public section

noncomputable section

namespace RecipLen.Cuts

/-- The rate of growth. -/
def rate (c : ℕ → ℝ) : ℝ := ⨅ s : ℕ, c (s + 1) / (s + 1)

variable {c : ℕ → ℝ} {K : ℝ}

theorem rate_nonneg (h0 : ∀ r, 0 ≤ c r) : 0 ≤ rate c :=
  Real.iInf_nonneg fun s ↦ div_nonneg (h0 _) (by positivity)

theorem rate_le (h0 : ∀ r, 0 ≤ c r) {s : ℕ} (hs : 1 ≤ s) : rate c ≤ c s / s := by
  obtain ⟨s, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  have : BddBelow (Set.range fun s : ℕ ↦ c (s + 1) / ((s : ℝ) + 1)) :=
    ⟨0, by rintro _ ⟨s, rfl⟩; exact div_nonneg (h0 _) (by positivity)⟩
  have h := ciInf_le this s
  simpa [rate] using h

theorem mul_rate_le (h0 : ∀ r, 0 ≤ c r) (r : ℕ) : r * rate c ≤ c r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simpa using h0 0
  · have h := rate_le h0 hr
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    rw [le_div_iff₀ hr'] at h
    linarith

theorem sub_iter (h1 : ∀ r s, c (r + s) ≤ c r + c s) (h00 : c 0 ≤ 0) (r m : ℕ) :
    c (m * r) ≤ m * c r := by
  induction m with
  | zero => simpa using h00
  | succ m ih =>
    have := h1 (m * r) r
    rw [Nat.succ_mul]
    push_cast
    linarith

theorem super_iter (h2 : ∀ r s, 2 ≤ r → 1 ≤ s → c r + c s - K ≤ c (r + s)) {r : ℕ} (hr : 2 ≤ r)
    (m : ℕ) : (m + 1) * c r - m * K ≤ c ((m + 1) * r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := h2 r ((m + 1) * r) hr (Nat.mul_pos m.succ_pos (by omega))
    have e : (m + 1 + 1) * r = r + (m + 1) * r := by ring
    rw [e]
    push_cast
    linarith

/-- Upper bound: `c r ≤ r μ + K`. -/
theorem le_mul_rate (h0 : ∀ r, 0 ≤ c r) (h00 : c 0 ≤ 0) (h1 : ∀ r s, c (r + s) ≤ c r + c s)
    (hK : c 1 ≤ K) (h2 : ∀ r s, 2 ≤ r → 1 ≤ s → c r + c s - K ≤ c (r + s)) (r : ℕ) :
    c r ≤ r * rate c + K := by
  have hK0 : 0 ≤ K := (h0 1).trans hK
  rcases Nat.lt_or_ge r 2 with hr | hr
  · interval_cases r
    · simpa using h00.trans hK0
    · have := rate_nonneg h0
      push_cast
      linarith
  have hr' : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have key : (c r - K) / r ≤ rate c := by
    refine le_ciInf fun s ↦ ?_
    have a1 := super_iter h2 hr s
    have a2 := sub_iter h1 h00 (s + 1) r
    rw [mul_comm r (s + 1)] at a2
    have hs : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ hr' hs]
    nlinarith
  rw [div_le_iff₀ hr'] at key
  linarith

end RecipLen.Cuts
