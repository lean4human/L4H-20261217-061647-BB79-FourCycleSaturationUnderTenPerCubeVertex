import CubeTransport
import HammingCount

def productSplit (a b r : ℕ) :
    ProductVertex a b r ≃ HammingVertex a × HammingVertex b × (Fin r → Bool) where
  toFun x := (blockRead x false, blockRead x true, fun j => x (Sum.inr j))
  invFun x i :=
    match i with
    | Sum.inl ⟨false, j⟩ => x.1 j
    | Sum.inl ⟨true, j⟩ => x.2.1 j
    | Sum.inr j => x.2.2 j
  left_inv x := by
    funext i
    rcases i with ⟨k, j⟩ | j
    · cases k <;> rfl
    · rfl
  right_inv x := rfl

def productSplitPred {a b r : ℕ} (p : HammingVertex a → Prop) (q : HammingVertex b → Prop)
    (x : ProductVertex a b r) : Prop :=
  p (blockRead x false) ∧ q (blockRead x true)

instance productSplitPredDecidable {a b r : ℕ} (p : HammingVertex a → Prop) (q : HammingVertex b → Prop)
    [dp : DecidablePred p] [dq : DecidablePred q] : DecidablePred (productSplitPred (r := r) p q) :=
  fun x => @instDecidableAnd _ _ (dp (blockRead x false)) (dq (blockRead x true))

theorem productSplit_card (a b r : ℕ) (p : HammingVertex a → Prop)
    (q : HammingVertex b → Prop) [DecidablePred p] [DecidablePred q] :
    Fintype.card {x : ProductVertex a b r // productSplitPred p q x} =
      Fintype.card {x // p x} * Fintype.card {y // q y} * 2 ^ r := by
  let e := productSplit a b r
  let restr :
      {x : ProductVertex a b r // productSplitPred p q x} ≃
        {x // p x} × {y // q y} × (Fin r → Bool) :=
    { toFun := fun x => ⟨⟨(e x).1, x.property.1⟩, ⟨(e x).2.1, x.property.2⟩, (e x).2.2⟩
      invFun := fun y => ⟨e.symm (y.1.val, y.2.1.val, y.2.2), by
        constructor
        · exact y.1.property
        · exact y.2.1.property⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun _ => rfl }
  let : Fintype {x : HammingVertex a // p x} := Subtype.fintype p
  let : Fintype {y : HammingVertex b // q y} := Subtype.fintype q
  rw [Fintype.card_congr restr]
  simp [mul_assoc]

theorem card_subtype_unrestricted (α : Type) [Fintype α] :
    Fintype.card {_x : α // True} = Fintype.card α :=
  Fintype.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial))

def productFlipEquiv {a b r : ℕ} (i : ProductDirection a b r) :
    ProductVertex a b r ≃ ProductVertex a b r where
  toFun x := productFlip x i
  invFun x := productFlip x i
  left_inv x := productFlip_twice x i
  right_inv x := productFlip_twice x i

theorem half_of_swapped_predicate (α : Type) [Fintype α] (p : α → Prop) [DecidablePred p]
    (e : α ≃ α) (h : ∀ x, p x ↔ ¬ p (e x)) :
    2 * Fintype.card {x // p x} = Fintype.card α := by
  have hcard := Fintype.card_congr (Equiv.subtypeEquiv (p := p) (q := fun x => ¬ p x) e h)
  have hcomp := Fintype.card_subtype_compl p
  have hle : Fintype.card {x // p x} ≤ Fintype.card α :=
    Fintype.card_le_of_injective _ Subtype.val_injective
  omega

abbrev OutsideDirection (a b r : ℕ) (k : Bool) :=
  {i : ProductDirection a b r // directionBlock i ≠ some k}

theorem blockDirection_injective {a b r : ℕ} (k : Bool) :
    Function.Injective (blockDirection (a := a) (b := b) (r := r) k) := by
  intro u v h
  exact Sigma.mk.inj_iff.mp (Sum.inl.inj h) |>.2 |> eq_of_heq

theorem outsideDirection_card {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d) (k : Bool) :
    Fintype.card (OutsideDirection a b r k) = d - (2 ^ (blockDepth a b k + 2) - 1) := by
  let layer : HammingDirection (blockDepth a b k) ≃
      {i : ProductDirection a b r // directionBlock i = some k} :=
    Equiv.ofBijective (fun j => ⟨blockDirection k j, rfl⟩) ⟨fun _ _ h =>
      blockDirection_injective k (congrArg Subtype.val h), fun i => by
        obtain ⟨j, hj⟩ := (directionBlock_eq_iff i.val k).mp i.property
        exact ⟨j, Subtype.ext hj.symm⟩⟩
  have hcard : Fintype.card (ProductDirection a b r) = d := by
    rw [Fintype.card_congr e, Fintype.card_fin]
  rw [Fintype.card_subtype_compl, hcard, ← Fintype.card_congr layer, hamming_direction_count]

theorem exists_other_outside_direction {a b r : ℕ} (k : Bool) (i : ProductDirection a b r) :
    ∃ j, directionBlock j ≠ some k ∧ j ≠ i := by
  let p : HammingDirection (blockDepth a b (!k)) := ⟨(1, 0, 0), by
    intro h
    exact one_ne_zero (congrArg (fun a : CubeSyndrome _ => a.1) h)⟩
  let q : HammingDirection (blockDepth a b (!k)) := ⟨(0, 1, 0), by
    intro h
    exact one_ne_zero (congrArg (fun a : CubeSyndrome _ => a.2.1) h)⟩
  have hne : p ≠ q := by
    intro h
    exact one_ne_zero (congrArg (fun a : HammingDirection _ => a.val.1) h)
  have h₁ : directionBlock (blockDirection (a := a) (b := b) (r := r) (!k) p) ≠ some k := by
    simpa using oppositeBlock_not_moved (i := blockDirection (r := r) (!k) p)
      (k := !k) rfl
  have h₂ : directionBlock (blockDirection (a := a) (b := b) (r := r) (!k) q) ≠ some k := by
    simpa using oppositeBlock_not_moved (i := blockDirection (r := r) (!k) q)
      (k := !k) rfl
  by_cases h : blockDirection (!k) p = i
  · refine ⟨blockDirection (!k) q, h₂, ?_⟩
    intro hq
    exact hne (blockDirection_injective (!k) (h.trans hq.symm))
  · exact ⟨blockDirection (!k) p, h₁, h⟩

abbrev MarkedVertex (a b r : ℕ) (k : Bool) :=
  {x : ProductVertex a b r // markedSyndrome (blockSyndrome x k)}

abbrev LowMarkedVertex (a b r : ℕ) (k : Bool) (i : ProductDirection a b r) :=
  {x : MarkedVertex a b r k // x.val i = false}

abbrev TransverseVertex (a b r : ℕ) (k : Bool) (i : ProductDirection a b r) :=
  {x : LowMarkedVertex a b r k i //
    blockSyndrome x.val.val k ≠ 0 ↔ transversalParity x.val.val k i = 1}

theorem productMarked_card (a b r : ℕ) (k : Bool) :
    Fintype.card (MarkedVertex a b r k) =
      (4 * hammingFiberSize (blockDepth a b k)) *
        2 ^ (2 ^ (blockDepth a b (!k) + 2) - 1) * 2 ^ r := by
  cases k
  · let p (x : HammingVertex a) := markedSyndrome (hammingSyndrome x)
    let q (_ : HammingVertex b) : Prop := True
    let : DecidablePred p := fun x => markedSyndromeDecidable (hammingSyndrome x)
    let : DecidablePred q := fun _ => isTrue trivial
    let e : MarkedVertex a b r false ≃ {x : ProductVertex a b r // productSplitPred p q x} :=
      Equiv.subtypeEquiv (Equiv.refl _) (fun _ => ⟨fun h => ⟨h, trivial⟩, And.left⟩)
    rw [Fintype.card_congr e, productSplit_card]
    change Fintype.card {x : HammingVertex a // markedSyndrome (hammingSyndrome x)} *
      Fintype.card {y : HammingVertex b // True} * 2 ^ r =
        (4 * hammingFiberSize a) * 2 ^ (2 ^ (b + 2) - 1) * 2 ^ r
    rw [hammingPredicate_card, markedSyndrome_card, card_subtype_unrestricted, hamming_vertex_count]
  · let p (_ : HammingVertex a) : Prop := True
    let q (x : HammingVertex b) := markedSyndrome (hammingSyndrome x)
    let : DecidablePred p := fun _ => isTrue trivial
    let : DecidablePred q := fun x => markedSyndromeDecidable (hammingSyndrome x)
    let e : MarkedVertex a b r true ≃ {x : ProductVertex a b r // productSplitPred p q x} :=
      Equiv.subtypeEquiv (Equiv.refl _) (fun _ => ⟨fun h => ⟨trivial, h⟩, And.right⟩)
    rw [Fintype.card_congr e, productSplit_card]
    change Fintype.card {x : HammingVertex a // True} *
      Fintype.card {y : HammingVertex b // markedSyndrome (hammingSyndrome y)} * 2 ^ r =
        (4 * hammingFiberSize b) * 2 ^ (2 ^ (a + 2) - 1) * 2 ^ r
    rw [hammingPredicate_card, markedSyndrome_card, card_subtype_unrestricted, hamming_vertex_count,
      mul_comm (2 ^ (2 ^ (a + 2) - 1))]

def markedFlipEquiv {a b r : ℕ} (k : Bool) (i : ProductDirection a b r)
    (hi : directionBlock i ≠ some k) :
    MarkedVertex a b r k ≃ MarkedVertex a b r k :=
  Equiv.subtypeEquiv (productFlipEquiv i) (fun x => by
    change markedSyndrome (blockSyndrome x k) ↔
      markedSyndrome (blockSyndrome (productFlip x i) k)
    rw [blockSyndrome_flip_other x i k hi])

theorem productLowMarked_card {a b r : ℕ} (k : Bool) (i : ProductDirection a b r)
    (hi : directionBlock i ≠ some k) :
    2 * Fintype.card (LowMarkedVertex a b r k i) = Fintype.card (MarkedVertex a b r k) := by
  apply half_of_swapped_predicate _ (fun x : MarkedVertex a b r k => x.val i = false)
    (markedFlipEquiv k i hi)
  intro x
  change x.val i = false ↔ ¬ productFlip x.val i i = false
  rw [productFlip_same]
  cases x.val i <;> decide

def lowMarkedFlipEquiv {a b r : ℕ} (k : Bool) (i j : ProductDirection a b r)
    (hj : directionBlock j ≠ some k) (hji : j ≠ i) :
    LowMarkedVertex a b r k i ≃ LowMarkedVertex a b r k i :=
  Equiv.subtypeEquiv (markedFlipEquiv k j hj) (fun x => by
    change x.val i = false ↔ productFlip x.val j i = false
    rw [productFlip_other _ hji.symm])

private theorem parity_match_complement (A : Prop) (p : ZMod 2) :
    (A ↔ p = 1) ↔ ¬ (A ↔ p + 1 = 1) := by
  have h : ∀ q : ZMod 2, ((q = 1) ↔ ¬ (q + 1 = 1)) := by decide
  have he := h p
  tauto

theorem productHalfTransverse_card {a b r : ℕ} (k : Bool) (i j : ProductDirection a b r)
    (hj : directionBlock j ≠ some k) (hji : j ≠ i) :
    2 * Fintype.card (TransverseVertex a b r k i) = Fintype.card (LowMarkedVertex a b r k i) := by
  apply half_of_swapped_predicate _ (fun x : LowMarkedVertex a b r k i =>
      blockSyndrome x.val.val k ≠ 0 ↔ transversalParity x.val.val k i = 1)
    (lowMarkedFlipEquiv k i j hj hji)
  intro x
  change (blockSyndrome x.val.val k ≠ 0 ↔ transversalParity x.val.val k i = 1) ↔
    ¬ (blockSyndrome (productFlip x.val.val j) k ≠ 0 ↔
      transversalParity (productFlip x.val.val j) k i = 1)
  rw [blockSyndrome_flip_other _ j k hj, parity_toggle_outside_block _ i j k hj hji]
  exact parity_match_complement _ _

theorem productTransverse_card {a b r : ℕ} (k : Bool) (i : ProductDirection a b r)
    (hi : directionBlock i ≠ some k) :
    4 * Fintype.card (TransverseVertex a b r k i) = Fintype.card (MarkedVertex a b r k) := by
  obtain ⟨j, hj, hji⟩ := exists_other_outside_direction k i
  have hfirst := productLowMarked_card k i hi
  have hsecond := productHalfTransverse_card k i j hj hji
  omega

abbrev InternalVertex (a b r : ℕ) (k : Bool) (s : CubeSyndrome (blockDepth a b k)) :=
  {x : ProductVertex a b r // blockSyndrome x k = s ∧
    ¬ markedSyndrome (blockSyndrome x (!k))}

theorem productInternalVertex_card (a b r : ℕ) (k : Bool)
    (s : CubeSyndrome (blockDepth a b k)) :
    Fintype.card (InternalVertex a b r k s) =
      hammingFiberSize (blockDepth a b k) *
        ((2 ^ (blockDepth a b (!k) + 2) - 4) * hammingFiberSize (blockDepth a b (!k))) *
          2 ^ r := by
  cases k
  · change CubeSyndrome a at s
    let p (x : HammingVertex a) := hammingSyndrome x = s
    let q (x : HammingVertex b) := ¬ markedSyndrome (hammingSyndrome x)
    let : DecidablePred p := fun x => inferInstanceAs (Decidable (hammingSyndrome x = s))
    let : DecidablePred q := fun x => inferInstanceAs (Decidable (¬ markedSyndrome (hammingSyndrome x)))
    let e : InternalVertex a b r false s ≃
        {x : ProductVertex a b r // productSplitPred p q x} := Equiv.refl _
    rw [Fintype.card_congr e, productSplit_card]
    change Fintype.card {x : HammingVertex a // hammingSyndrome x = s} *
      Fintype.card {x : HammingVertex b // ¬ markedSyndrome (hammingSyndrome x)} * 2 ^ r = _
    rw [hammingFiberSize_eq, hammingPredicate_card b (fun z => ¬ markedSyndrome z), outsideSyndrome_card]
    rfl
  · change CubeSyndrome b at s
    let p (x : HammingVertex a) := ¬ markedSyndrome (hammingSyndrome x)
    let q (x : HammingVertex b) := hammingSyndrome x = s
    let : DecidablePred p := fun x => inferInstanceAs (Decidable (¬ markedSyndrome (hammingSyndrome x)))
    let : DecidablePred q := fun x => inferInstanceAs (Decidable (hammingSyndrome x = s))
    let e : InternalVertex a b r true s ≃
        {x : ProductVertex a b r // productSplitPred p q x} :=
      Equiv.subtypeEquiv (Equiv.refl _) (fun _ => and_comm)
    rw [Fintype.card_congr e, productSplit_card]
    change Fintype.card {x : HammingVertex a // ¬ markedSyndrome (hammingSyndrome x)} *
      Fintype.card {x : HammingVertex b // hammingSyndrome x = s} * 2 ^ r = _
    rw [hammingFiberSize_eq, hammingPredicate_card a (fun z => ¬ markedSyndrome z), outsideSyndrome_card, mul_comm
      ((2 ^ (a + 2) - 4) * hammingFiberSize a)]
    rfl

def pairDirection {t : ℕ} (z : BlockInternalLabel t) : HammingDirection t := by
  let p := pairByLabel z
  by_cases h : p.1 + p.2 = 0
  · exact ⟨(1, 0, 0), by
      intro he
      exact one_ne_zero (congrArg (fun p : CubeSyndrome t => p.1) he)⟩
  · exact ⟨p.1 + p.2, h⟩

theorem pairDirection_sum_eq {t : ℕ} (z : BlockInternalLabel t)
    (h : (pairByLabel z).1 + (pairByLabel z).2 ≠ 0) :
    (pairDirection z).val = (pairByLabel z).1 + (pairByLabel z).2 := by
  simp [pairDirection, h]

abbrev InternalTag (a b r : ℕ) (k : Bool) :=
  Σ z : BlockInternalLabel (blockDepth a b k), InternalVertex a b r k (pairByLabel z).1

abbrev TransverseTag (a b r : ℕ) (k : Bool) :=
  Σ i : OutsideDirection a b r k, TransverseVertex a b r k i.val

instance doubleMarkedDecidable {a b r : ℕ} (x : ProductVertex a b r) :
    Decidable (doubleMarked x) := by
  unfold doubleMarked
  infer_instance

abbrev DoubleVertex (a b r : ℕ) := {x : ProductVertex a b r // doubleMarked x}

theorem productDouble_card (a b r : ℕ) :
    Fintype.card (DoubleVertex a b r) =
      (4 * hammingFiberSize a) * (4 * hammingFiberSize b) * 2 ^ r := by
  let p (x : HammingVertex a) := markedSyndrome (hammingSyndrome x)
  let q (x : HammingVertex b) := markedSyndrome (hammingSyndrome x)
  let : DecidablePred p := fun x => markedSyndromeDecidable (hammingSyndrome x)
  let : DecidablePred q := fun x => markedSyndromeDecidable (hammingSyndrome x)
  let e : DoubleVertex a b r ≃ {x : ProductVertex a b r // productSplitPred p q x} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun x => by
      change (∀ k, markedSyndrome (blockSyndrome x k)) ↔ productSplitPred p q x
      constructor
      · exact fun h => ⟨h false, h true⟩
      · intro h k
        cases k
        · exact h.1
        · exact h.2)
  rw [Fintype.card_congr e, productSplit_card]
  change Fintype.card {x : HammingVertex a // markedSyndrome (hammingSyndrome x)} *
    Fintype.card {x : HammingVertex b // markedSyndrome (hammingSyndrome x)} * 2 ^ r = _
  rw [hammingPredicate_card, hammingPredicate_card, markedSyndrome_card, markedSyndrome_card]

instance internalTagFintype (a b r : ℕ) (k : Bool) : Fintype (InternalTag a b r k) := by
  letI : ∀ z : BlockInternalLabel (blockDepth a b k),
      Fintype (InternalVertex a b r k (pairByLabel z).1) := fun _ => inferInstance
  unfold InternalTag
  infer_instance

instance transverseTagFintype (a b r : ℕ) (k : Bool) : Fintype (TransverseTag a b r k) := by
  letI : ∀ i : OutsideDirection a b r k, Fintype (TransverseVertex a b r k i.val) :=
    fun _ => inferInstance
  unfold TransverseTag
  infer_instance

theorem internalTag_card (a b r : ℕ) (k : Bool) :
    2 * Fintype.card (InternalTag a b r k) =
      (5 * 2 ^ (blockDepth a b k + 2) - 8) *
        (hammingFiberSize (blockDepth a b k) *
          ((2 ^ (blockDepth a b (!k) + 2) - 4) * hammingFiberSize (blockDepth a b (!k))) *
            2 ^ r) := by
  unfold InternalTag
  rw [Fintype.card_sigma]
  simp only [productInternalVertex_card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc]
  change (2 * Fintype.card (BlockInternalLabel (blockDepth a b k))) * _ = _
  rw [internalLabel_card]

theorem transverseTag_card {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d) (k : Bool) :
    4 * Fintype.card (TransverseTag a b r k) =
      (d - (2 ^ (blockDepth a b k + 2) - 1)) * Fintype.card (MarkedVertex a b r k) := by
  unfold TransverseTag
  rw [Fintype.card_sigma, Finset.mul_sum]
  calc
    _ = ∑ _i : OutsideDirection a b r k, Fintype.card (MarkedVertex a b r k) := by
      apply Finset.sum_congr rfl
      intro i _
      exact productTransverse_card k i.val i.property
    _ = _ := by simp [outsideDirection_card e k]
