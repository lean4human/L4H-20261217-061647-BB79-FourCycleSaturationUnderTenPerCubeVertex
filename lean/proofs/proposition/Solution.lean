import Target
import ExactCubeBound

private theorem equalHammingConstruction (d t : ℕ) (ht : 3 ≤ t) (hs : 16 ≤ 2 ^ t)
    (hl : 2 * 2 ^ t - 2 ≤ d) (hu : d ≤ 3 * 2 ^ t - 3) :
    ∃ F, sat600 (cube600 d) (cycles600 d 4) F ∧ F.card < 10 * 2 ^ d := by
  let a := t - 2
  let r := d - (2 * 2 ^ t - 2)
  have hdepth : a + 2 = t := by dsimp [a]; omega
  have hdim : Fintype.card (ProductDirection a a r) = d := by
    rw [productDirections_card, hdepth]
    dsimp [r]
    omega
  have hsize : (16 : ℝ) ≤ 2 ^ t := by exact_mod_cast hs
  have hnupper : d + 3 ≤ 3 * 2 ^ t := by omega
  have hupper : (d : ℝ) + 3 ≤ 3 * 2 ^ t := by exact_mod_cast hnupper
  have hb := equalBlocksBudget ((2 : ℝ) ^ t) d hsize (by linarith)
  apply saturatedCube_with_budget (Fintype.equivFinOfCardEq hdim)
  rw [hdepth]
  unfold cubeRealBudget
  convert hb using 1
  ring

private theorem unequalHammingConstruction (d t : ℕ) (ht : 3 ≤ t) (hs : 8 ≤ 2 ^ t)
    (hl : 3 * 2 ^ t - 2 ≤ d) (hu : d ≤ 4 * 2 ^ t - 3) :
    ∃ F, sat600 (cube600 d) (cycles600 d 4) F ∧ F.card < 10 * 2 ^ d := by
  let a := t - 2
  let b := t - 1
  let r := d - (3 * 2 ^ t - 2)
  have ha : a + 2 = t := by dsimp [a]; omega
  have hh : b + 2 = t + 1 := by dsimp [b]; omega
  have hdim : Fintype.card (ProductDirection a b r) = d := by
    rw [productDirections_card, ha, hh, pow_succ]
    dsimp [r]
    omega
  have hsize : (8 : ℝ) ≤ 2 ^ t := by exact_mod_cast hs
  have hnupper : d + 3 ≤ 4 * 2 ^ t := by omega
  have hupper : (d : ℝ) + 3 ≤ 4 * 2 ^ t := by exact_mod_cast hnupper
  have hb := unequalBlocksBudget ((2 : ℝ) ^ t) d hsize (by linarith)
  apply saturatedCube_with_budget (Fintype.equivFinOfCardEq hdim)
  rw [ha, hh, pow_succ, mul_comm ((2 : ℝ) ^ t)]
  exact hb

theorem wishpool_solution : wishpool_target_prop := by
  intro d _
  by_cases h : d ≤ 21
  · exact cube_saturation_of_dimension_le_twentyone h
  obtain ⟨t, ht, ⟨hs, hl, hu⟩ | ⟨hs, hl, hu⟩⟩ :=
    HammingBlockDimensions d (by omega)
  · exact equalHammingConstruction d t ht hs hl hu
  · exact unequalHammingConstruction d t ht hs hl hu
