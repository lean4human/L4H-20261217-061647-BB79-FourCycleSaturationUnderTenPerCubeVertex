import Mathlib

theorem equalBlocksBudget (s d : ℝ) (hs : 16 ≤ s) (hd : d ≤ 3 * s - 3) :
    2 * ((5 / 2 : ℝ) - 4 / s) * (1 - 4 / s)
      + 2 * (d - s + 1) / s + 16 * d / (s * s) < 10 := by
  have hpos : 0 < s := by linarith
  have hden : 0 < s * s := mul_pos hpos hpos
  have hbound : (s + 8) * d ≤ (s + 8) * (3 * s - 3) :=
    mul_le_mul_of_nonneg_left hd (by positivity)
  have hlarge : 0 ≤ s * (s - 16) := mul_nonneg hpos.le (by linarith)
  apply sub_pos.mp
  apply pos_of_mul_pos_left (b := s * s) _ hden.le
  field_simp [hpos.ne']
  nlinarith

theorem unequalBlocksBudget (s d : ℝ) (hs : 8 ≤ s) (hd : d ≤ 4 * s - 3) :
    ((5 / 2 : ℝ) - 4 / s) * (1 - 4 / (2 * s))
      + ((5 / 2 : ℝ) - 4 / (2 * s)) * (1 - 4 / s)
      + (d - s + 1) / s + (d - 2 * s + 1) / (2 * s)
      + 16 * d / (s * (2 * s)) < 10 := by
  have hpos : 0 < s := by linarith
  have hden : 0 < s * s := mul_pos hpos hpos
  have hbound : (3 * s + 16) * d ≤ (3 * s + 16) * (4 * s - 3) :=
    mul_le_mul_of_nonneg_left hd (by positivity)
  have hlarge : 0 ≤ s * (s - 8) := mul_nonneg hpos.le (by linarith)
  apply sub_pos.mp
  apply pos_of_mul_pos_left (b := s * s) _ hden.le
  field_simp [hpos.ne']
  nlinarith

theorem HammingBlockDimensions (d : ℕ) (hd : 22 ≤ d) :
    ∃ t : ℕ, 3 ≤ t ∧ (
      (16 ≤ 2 ^ t ∧ 2 * 2 ^ t - 2 ≤ d ∧ d ≤ 3 * 2 ^ t - 3) ∨
      (8 ≤ 2 ^ t ∧ 3 * 2 ^ t - 2 ≤ d ∧ d ≤ 4 * 2 ^ t - 3)) := by
  let t := Nat.log 2 (d + 2) - 1
  have hlog : 4 ≤ Nat.log 2 (d + 2) := by
    apply Nat.le_log_of_pow_le (by decide)
    norm_num
    omega
  have ht : t + 1 = Nat.log 2 (d + 2) := by dsimp [t]; omega
  have htmin : 3 ≤ t := by omega
  have h₁ := Nat.pow_log_le_self 2 (by omega : d + 2 ≠ 0)
  have h₂ := Nat.lt_pow_of_log_lt (b := 2) (x := Nat.log 2 (d + 2) + 1)
    (by decide) (by omega : Nat.log 2 (d + 2) < Nat.log 2 (d + 2) + 1)
  rw [← ht, pow_succ] at h₁
  rw [← ht, pow_succ, pow_succ] at h₂
  have hpow : 8 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide : 0 < 2) htmin
  refine ⟨t, htmin, ?_⟩
  by_cases hequal : d ≤ 3 * 2 ^ t - 3
  · left
    have ht4 : 4 ≤ t := by
      by_contra! h
      have h3 : t = 3 := by omega
      rw [h3] at hequal
      norm_num at hequal
      omega
    exact ⟨Nat.pow_le_pow_right (by decide : 0 < 2) ht4, by omega, hequal⟩
  · exact Or.inr ⟨hpow, by omega, by omega⟩
