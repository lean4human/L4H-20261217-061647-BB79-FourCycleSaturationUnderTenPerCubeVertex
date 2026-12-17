import CubeCoverCount

noncomputable def cubeRealBudget (s t d : ℝ) : ℝ :=
  ((5 / 2 : ℝ) - 4 / s) * (1 - 4 / t) +
    ((5 / 2 : ℝ) - 4 / t) * (1 - 4 / s) +
    (d - s + 1) / s + (d - t + 1) / t + 16 * d / (s * t)

private theorem cubeRealBudget_mul (s t d m : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) :
    cubeRealBudget s t d * (s * t * m) =
      (5 * s - 8) * (t - 4) * m / 2 +
        (5 * t - 8) * (s - 4) * m / 2 +
        (d - s + 1) * t * m + (d - t + 1) * s * m + 16 * d * m := by
  unfold cubeRealBudget
  field_simp
  ring

private theorem productDim_eq {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d) :
    (2 ^ (a + 2) - 1) + (2 ^ (b + 2) - 1) + r = d := by
  rw [← productDirections_card, Fintype.card_congr e, Fintype.card_fin]

private theorem blockSize_ge_four (a : ℕ) : 4 ≤ 2 ^ (a + 2) :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ a + 2 by omega)

private theorem internalTag_real (a b r : ℕ) (k : Bool) :
    (2 : ℝ) * Fintype.card (InternalTag a b r k) =
      (5 * 2 ^ (blockDepth a b k + 2) - 8) *
        (2 ^ (blockDepth a b (!k) + 2) - 4) *
        (hammingFiberSize (blockDepth a b k) * hammingFiberSize (blockDepth a b (!k)) * 2 ^ r) := by
  have h := congrArg (fun n : ℕ => (n : ℝ)) (internalTag_card a b r k)
  have hsmall : 8 ≤ 5 * 2 ^ (blockDepth a b k + 2) := by
    have := blockSize_ge_four (blockDepth a b k)
    omega
  have hother := blockSize_ge_four (blockDepth a b (!k))
  push_cast [Nat.cast_sub hsmall, Nat.cast_sub hother] at h
  linear_combination h

private theorem transverseTag_real {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d)
    (k : Bool) :
    (Fintype.card (TransverseTag a b r k) : ℝ) =
      ((d : ℝ) - 2 ^ (blockDepth a b k + 2) + 1) * 2 ^ (blockDepth a b (!k) + 2) *
        (hammingFiberSize (blockDepth a b k) * hammingFiberSize (blockDepth a b (!k)) * 2 ^ r) := by
  have hdim := productDim_eq e
  have hle : 2 ^ (blockDepth a b k + 2) - 1 ≤ d := by
    cases k
    · change 2 ^ (a + 2) - 1 ≤ d
      omega
    · change 2 ^ (b + 2) - 1 ≤ d
      omega
  have hsmall : 1 ≤ 2 ^ (blockDepth a b k + 2) :=
    (by decide : 1 ≤ 4).trans (blockSize_ge_four _)
  have hNat := transverseTag_card e k
  rw [productMarked_card] at hNat
  have h := congrArg (fun n : ℕ => (n : ℝ)) hNat
  push_cast [Nat.cast_sub hle, Nat.cast_sub hsmall] at h
  have hh : (2 : ℝ) ^ (blockDepth a b (!k) + 2) * hammingFiberSize (blockDepth a b (!k)) =
      (2 : ℝ) ^ (2 ^ (blockDepth a b (!k) + 2) - 1) := by exact_mod_cast hammingFiberSize_product _
  rw [← hh] at h
  linear_combination h / 4

private theorem productVertexCount_real {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d) :
    (2 : ℝ) ^ d = 2 ^ (a + 2) * 2 ^ (b + 2) * (hammingFiberSize a * hammingFiberSize b * 2 ^ r) := by
  have ha : (2 : ℝ) ^ (a + 2) * hammingFiberSize a = 2 ^ (2 ^ (a + 2) - 1) :=
    by exact_mod_cast hammingFiberSize_product a
  have hb : (2 : ℝ) ^ (b + 2) * hammingFiberSize b = 2 ^ (2 ^ (b + 2) - 1) :=
    by exact_mod_cast hammingFiberSize_product b
  rw [← productDim_eq e, pow_add, pow_add, ← ha, ← hb]
  ring

theorem productEdgeBudget_real {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d) :
    ((productEdgeFinset e productSeed ∪ productEdgeFinset e productReserve).card : ℝ) ≤
      cubeRealBudget (2 ^ (a + 2)) (2 ^ (b + 2)) d * 2 ^ d := by
  let s : ℝ := 2 ^ (a + 2)
  let t : ℝ := 2 ^ (b + 2)
  let m : ℝ := hammingFiberSize a * hammingFiberSize b * 2 ^ r
  have hs : s ≠ 0 := by dsimp [s]; positivity
  have ht : t ≠ 0 := by dsimp [t]; positivity
  have ha : (2 : ℝ) * Fintype.card (InternalTag a b r false) = (5 * s - 8) * (t - 4) * m :=
    internalTag_real a b r false
  have hb : (2 : ℝ) * Fintype.card (InternalTag a b r true) = (5 * t - 8) * (s - 4) * m := by
    have hh := internalTag_real a b r true
    change (2 : ℝ) * Fintype.card (InternalTag a b r true) =
      (5 * t - 8) * (s - 4) * (hammingFiberSize b * hammingFiberSize a * 2 ^ r) at hh
    rw [mul_comm (hammingFiberSize b : ℝ)] at hh
    exact hh
  have hc : (Fintype.card (TransverseTag a b r false) : ℝ) = (d - s + 1) * t * m :=
    transverseTag_real e false
  have hd : (Fintype.card (TransverseTag a b r true) : ℝ) = (d - t + 1) * s * m := by
    have hh := transverseTag_real e true
    change (Fintype.card (TransverseTag a b r true) : ℝ) =
      (d - t + 1) * s * (hammingFiberSize b * hammingFiberSize a * 2 ^ r) at hh
    rw [mul_comm (hammingFiberSize b : ℝ)] at hh
    exact hh
  have he : (Fintype.card (DoubleVertex a b r) : ℝ) * d = 16 * d * m := by
    rw [show (Fintype.card (DoubleVertex a b r) : ℝ) =
      (4 * hammingFiberSize a) * (4 * hammingFiberSize b) * 2 ^ r by
      exact_mod_cast productDouble_card a b r]
    dsimp [m]
    ring
  have hNat := productEdge_budget_nat e
  have hReal : ((productEdgeFinset e productSeed ∪ productEdgeFinset e productReserve).card : ℝ) ≤
      (Fintype.card (InternalTag a b r false) : ℝ) + Fintype.card (InternalTag a b r true) +
      (Fintype.card (TransverseTag a b r false) + Fintype.card (TransverseTag a b r true)) +
      Fintype.card (DoubleVertex a b r) * d := by exact_mod_cast hNat
  change _ ≤ cubeRealBudget s t d * 2 ^ d
  rw [show (2 : ℝ) ^ d = s * t * m from productVertexCount_real e, cubeRealBudget_mul s t d m hs ht]
  linarith only [hReal, ha, hb, hc, hd, he]

theorem saturatedCube_with_budget {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d)
    (hb : cubeRealBudget (2 ^ (a + 2)) (2 ^ (b + 2)) d < 10) :
    ∃ F, sat600 (cube600 d) (cycles600 d 4) F ∧ F.card < 10 * 2 ^ d := by
  apply saturation_from_product e
  exact_mod_cast (productEdgeBudget_real e).trans_lt
    (mul_lt_mul_of_pos_right hb (by positivity : (0 : ℝ) < 2 ^ d))
