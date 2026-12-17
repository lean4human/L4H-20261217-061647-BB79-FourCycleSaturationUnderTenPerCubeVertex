import HammingBlock

abbrev blockDepth (a b : ℕ) (k : Bool) : ℕ := if k then b else a

abbrev ProductDirection (a b r : ℕ) :=
  (Σ k : Bool, HammingDirection (blockDepth a b k)) ⊕ Fin r

instance productDirectionDecidableEq (a b r : ℕ) : DecidableEq (ProductDirection a b r) := by
  letI : ∀ k : Bool, DecidableEq (HammingDirection (blockDepth a b k)) :=
    fun k => inferInstance
  unfold ProductDirection
  infer_instance

abbrev ProductVertex (a b r : ℕ) := ProductDirection a b r → Bool

def directionBlock {a b r : ℕ} (i : ProductDirection a b r) : Option Bool :=
  match i with
  | Sum.inl p => some p.1
  | Sum.inr _ => none

def blockDirection {a b r : ℕ} (k : Bool) (i : HammingDirection (blockDepth a b k)) :
    ProductDirection a b r := Sum.inl ⟨k, i⟩

def blockRead {a b r : ℕ} (x : ProductVertex a b r) (k : Bool) :
    HammingVertex (blockDepth a b k) :=
  fun i => x (blockDirection k i)

def productFlip {a b r : ℕ} (x : ProductVertex a b r) (i : ProductDirection a b r) :
    ProductVertex a b r :=
  Function.update x i (!x i)

def blockSyndrome {a b r : ℕ} (x : ProductVertex a b r) (k : Bool) :
    CubeSyndrome (blockDepth a b k) :=
  hammingSyndrome (blockRead x k)

def doubleMarked {a b r : ℕ} (x : ProductVertex a b r) : Prop :=
  ∀ k, markedSyndrome (blockSyndrome x k)

def transversalParity {a b r : ℕ} (x : ProductVertex a b r) (k : Bool)
    (i : ProductDirection a b r) : ZMod 2 :=
  ∑ j ∈ Finset.univ.filter (fun j => directionBlock j ≠ some k ∧ j ≠ i),
    if x j then 1 else 0

def productSeed {a b r : ℕ} (x : ProductVertex a b r) (i : ProductDirection a b r) : Prop :=
  let y := productFlip x i
  ¬ doubleMarked x ∧ ¬ doubleMarked y ∧
    ((∃ k, directionBlock i = some k ∧
      hammingIncludes (blockSyndrome x k) (blockSyndrome y k)) ∨
      ∃ k, directionBlock i ≠ some k ∧ markedSyndrome (blockSyndrome x k) ∧
        (blockSyndrome x k ≠ 0 ↔ transversalParity x k i = 1))

def productReserve {a b r : ℕ} (x : ProductVertex a b r) (i : ProductDirection a b r) : Prop :=
  let y := productFlip x i
  doubleMarked x ∨ doubleMarked y ∨
    ∃ k, directionBlock i = some k ∧ markedSyndrome (blockSyndrome x k) ∧
      markedSyndrome (blockSyndrome y k) ∧ blockSyndrome x k ≠ 0 ∧ blockSyndrome y k ≠ 0

theorem productDirections_card (a b r : ℕ) :
    Fintype.card (ProductDirection a b r) =
      (2 ^ (a + 2) - 1) + (2 ^ (b + 2) - 1) + r := by
  rw [Fintype.card_sum, Fintype.card_sigma]
  simp only [hamming_direction_count]
  simp [blockDepth, add_comm]

theorem directionBlock_eq_iff {a b r : ℕ} (i : ProductDirection a b r) (k : Bool) :
    directionBlock i = some k ↔ ∃ j, i = blockDirection k j := by
  rcases i with ⟨c, j⟩ | i
  · constructor
    · intro he
      have hc : c = k := Option.some.inj he
      subst c
      exact ⟨j, rfl⟩
    · rintro ⟨j', hj⟩
      rw [hj]
      rfl
  · constructor
    · intro he
      cases he
    · rintro ⟨j, hj⟩
      cases hj

@[simp] theorem productFlip_same {a b r : ℕ} (x : ProductVertex a b r)
    (i : ProductDirection a b r) : productFlip x i i = !x i := by
  simp [productFlip]

@[simp] theorem productFlip_other {a b r : ℕ} (x : ProductVertex a b r)
    {i j : ProductDirection a b r} (h : j ≠ i) : productFlip x i j = x j := by
  simp [productFlip, h]

@[simp] theorem productFlip_twice {a b r : ℕ} (x : ProductVertex a b r)
    (i : ProductDirection a b r) : productFlip (productFlip x i) i = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

theorem productFlip_comm {a b r : ℕ} (x : ProductVertex a b r)
    {i j : ProductDirection a b r} (h : i ≠ j) :
    productFlip (productFlip x i) j = productFlip (productFlip x j) i := by
  funext k
  by_cases hi : k = i
  · subst k
    simp [h]
  · by_cases hj : k = j
    · subst k
      simp [hi]
    · simp [hi, hj]

theorem blockRead_flip_other {a b r : ℕ} (x : ProductVertex a b r)
    (i : ProductDirection a b r) (k : Bool) (h : directionBlock i ≠ some k) :
    blockRead (productFlip x i) k = blockRead x k := by
  funext j
  have hji : blockDirection k j ≠ i := by
    intro he
    apply h
    rw [← he]
    rfl
  exact productFlip_other x hji

theorem blockRead_flip_same {a b r : ℕ} (x : ProductVertex a b r)
    (k : Bool) (i : HammingDirection (blockDepth a b k)) :
    blockRead (productFlip x (blockDirection k i)) k = hammingSwitch (blockRead x k) i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [productFlip, blockRead, hammingSwitch]
  · have hji : blockDirection (r := r) k j ≠ blockDirection k i := by
      intro he
      apply h
      exact Sigma.mk.inj_iff.mp (Sum.inl.inj he) |>.2 |> eq_of_heq
    simp [productFlip, blockRead, hammingSwitch, h, hji]

theorem blockSyndrome_flip_other {a b r : ℕ} (x : ProductVertex a b r)
    (i : ProductDirection a b r) (k : Bool) (h : directionBlock i ≠ some k) :
    blockSyndrome (productFlip x i) k = blockSyndrome x k := by
  rw [blockSyndrome, blockRead_flip_other x i k h]
  rfl

theorem blockSyndrome_flip_same {a b r : ℕ} (x : ProductVertex a b r)
    (k : Bool) (i : HammingDirection (blockDepth a b k)) :
    blockSyndrome (productFlip x (blockDirection k i)) k = blockSyndrome x k + i.val := by
  rw [blockSyndrome, blockRead_flip_same, syndrome_switch]
  rfl

theorem parity_invariant_on_direction {a b r : ℕ} (x : ProductVertex a b r)
    (i : ProductDirection a b r) (k : Bool) :
    transversalParity (productFlip x i) k i = transversalParity x k i := by
  unfold transversalParity
  apply Finset.sum_congr rfl
  intro j hj
  rw [productFlip_other x (Finset.mem_filter.mp hj).2.2]

theorem parity_invariant_in_block {a b r : ℕ} (x : ProductVertex a b r)
    (i j : ProductDirection a b r) (k : Bool) (h : directionBlock j = some k) :
    transversalParity (productFlip x j) k i = transversalParity x k i := by
  unfold transversalParity
  apply Finset.sum_congr rfl
  intro l hl
  have hne : l ≠ j := by
    intro he
    exact (Finset.mem_filter.mp hl).2.1 (he.symm ▸ h)
  rw [productFlip_other x hne]

theorem parity_toggle_outside_block {a b r : ℕ} (x : ProductVertex a b r)
    (i j : ProductDirection a b r) (k : Bool)
    (h : directionBlock j ≠ some k) (hne : j ≠ i) :
    transversalParity (productFlip x j) k i = transversalParity x k i + 1 := by
  let support := Finset.univ.filter fun l => directionBlock l ≠ some k ∧ l ≠ i
  have hj : j ∈ support := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hne⟩
  change (∑ l ∈ support, (if productFlip x j l then 1 else 0 : ZMod 2)) =
    (∑ l ∈ support, (if x l then 1 else 0 : ZMod 2)) + 1
  rw [← Finset.sum_erase_add _ _ hj, ← Finset.sum_erase_add _ _ hj]
  have hsum : (∑ l ∈ support.erase j, (if productFlip x j l then 1 else 0 : ZMod 2)) =
      ∑ l ∈ support.erase j, (if x l then 1 else 0 : ZMod 2) := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [productFlip_other x (Finset.mem_erase.mp hl).1]
  rw [hsum, add_assoc, productFlip_same]
  cases x j <;> simp
  decide

theorem productSeed_reverse {a b r : ℕ} (x : ProductVertex a b r) (i : ProductDirection a b r) :
    productSeed (productFlip x i) i ↔ productSeed x i := by
  have raw (v : ProductVertex a b r) (h : productSeed v i) : productSeed (productFlip v i) i := by
    unfold productSeed at h ⊢
    rw [productFlip_twice]
    refine ⟨h.2.1, h.1, ?_⟩
    rcases h.2.2 with ⟨k, hk, hs⟩ | ⟨k, hk, hm, hp⟩
    · exact Or.inl ⟨k, hk, hammingIncludes_symm hs⟩
    · refine Or.inr ⟨k, hk, ?_, ?_⟩
      · rwa [blockSyndrome_flip_other v i k hk]
      · rwa [blockSyndrome_flip_other v i k hk, parity_invariant_on_direction]
  constructor
  · intro h
    simpa using raw _ h
  · exact raw x

theorem productSeed_touches_mark {a b r : ℕ} (x : ProductVertex a b r)
    (i : ProductDirection a b r) (h : productSeed x i) :
    ∃ k, markedSyndrome (blockSyndrome x k) ∨
      markedSyndrome (blockSyndrome (productFlip x i) k) := by
  rcases h.2.2 with ⟨k, _, hinc⟩ | ⟨k, _, hx, _⟩
  · exact ⟨k, hammingIncludes_touches_mark hinc⟩
  · exact ⟨k, Or.inl hx⟩

theorem no_double_forces_other_outside {a b r : ℕ} (x : ProductVertex a b r)
    (k : Bool) (hx : markedSyndrome (blockSyndrome x k)) (hn : ¬ doubleMarked x) :
    ¬ markedSyndrome (blockSyndrome x (!k)) := by
  intro hother
  apply hn
  intro j
  cases k <;> cases j <;> first | exact hx | exact hother

theorem productSeed_one_block {a b r : ℕ} (x : ProductVertex a b r)
    (i : ProductDirection a b r) (k : Bool)
    (hx : ¬ markedSyndrome (blockSyndrome x (!k)))
    (hy : ¬ markedSyndrome (blockSyndrome (productFlip x i) (!k)))
    (h : productSeed x i) :
    (directionBlock i = some k ∧ hammingIncludes (blockSyndrome x k)
      (blockSyndrome (productFlip x i) k)) ∨
      (directionBlock i ≠ some k ∧ markedSyndrome (blockSyndrome x k) ∧
        (blockSyndrome x k ≠ 0 ↔ transversalParity x k i = 1)) := by
  rcases h.2.2 with ⟨l, hl, hinc⟩ | ⟨l, hl, hm, hp⟩
  · have he : l = k := by
      cases k <;> cases l
      · rfl
      · exact ((hammingIncludes_touches_mark hinc).elim hx hy).elim
      · exact ((hammingIncludes_touches_mark hinc).elim hx hy).elim
      · rfl
    subst l
    exact Or.inl ⟨hl, hinc⟩
  · have he : l = k := by
      cases k <;> cases l
      · rfl
      · exact (hx hm).elim
      · exact (hx hm).elim
      · rfl
    subst l
    exact Or.inr ⟨hl, hm, hp⟩

theorem oppositeBlock_not_moved {a b r : ℕ} {i : ProductDirection a b r} {k : Bool}
    (hi : directionBlock i = some k) : directionBlock i ≠ some (!k) := by
  rw [hi]
  cases k <;> decide

theorem otherBlock_absent_in_square {a b r : ℕ} (x : ProductVertex a b r)
    (i j : ProductDirection a b r) (k : Bool)
    (hx : markedSyndrome (blockSyndrome x k))
    (h0 : ¬ doubleMarked x) (h1 : ¬ doubleMarked (productFlip x i))
    (h2 : ¬ doubleMarked (productFlip x j))
    (h3 : ¬ doubleMarked (productFlip (productFlip x i) j)) :
    ¬ markedSyndrome (blockSyndrome x (!k)) ∧
    ¬ markedSyndrome (blockSyndrome (productFlip x i) (!k)) ∧
    ¬ markedSyndrome (blockSyndrome (productFlip x j) (!k)) ∧
    ¬ markedSyndrome (blockSyndrome (productFlip (productFlip x i) j) (!k)) := by
  have hn0 := no_double_forces_other_outside x k hx h0
  have hs (z : ProductVertex a b r) (l : ProductDirection a b r)
      (hz : markedSyndrome (blockSyndrome z k)) (hn : ¬ doubleMarked z)
      (hn' : ¬ doubleMarked (productFlip z l)) :
      ¬ markedSyndrome (blockSyndrome (productFlip z l) (!k)) := by
    by_cases hl : directionBlock l = some (!k)
    · apply no_double_forces_other_outside _ k _ hn'
      rw [blockSyndrome_flip_other]
      · exact hz
      · simpa using oppositeBlock_not_moved (k := !k) hl
    · rw [blockSyndrome_flip_other z l (!k) hl]
      exact no_double_forces_other_outside z k hz hn
  have hn1 := hs x i hx h0 h1
  have hn2 := hs x j hx h0 h2
  refine ⟨hn0, hn1, hn2, ?_⟩
  by_cases hi : directionBlock i = some (!k)
  · have hi' : directionBlock i ≠ some k := by
      simpa using oppositeBlock_not_moved hi
    have hm : markedSyndrome (blockSyndrome (productFlip x i) k) := by
      rwa [blockSyndrome_flip_other x i k hi']
    exact hs _ j hm h1 h3
  by_cases hj : directionBlock j = some (!k)
  · have hj' : directionBlock j ≠ some k := by
      simpa using oppositeBlock_not_moved hj
    have hne : i ≠ j := fun he => hi (he.symm ▸ hj)
    have hcomm := productFlip_comm x hne
    have h3' : ¬ doubleMarked (productFlip (productFlip x j) i) := by rwa [← hcomm]
    have hm : markedSyndrome (blockSyndrome (productFlip x j) k) := by
      rwa [blockSyndrome_flip_other x j k hj']
    rw [hcomm]
    exact hs _ i hm h2 h3'
  rw [blockSyndrome_flip_other _ j (!k) hj]
  exact hn1

private theorem productNoSquare_atMark {a b r : ℕ} (x : ProductVertex a b r)
    (i j : ProductDirection a b r) (k : Bool) (hne : i ≠ j)
    (hm : markedSyndrome (blockSyndrome x k))
    (hi : productSeed x i) (hj : productSeed x j)
    (hij : productSeed (productFlip x i) j)
    (hji : productSeed (productFlip x j) i) : False := by
  have hcomm := productFlip_comm x hne
  obtain ⟨h₀, h₁, h₂, h₃⟩ := otherBlock_absent_in_square x i j k hm hi.1 hi.2.1 hj.2.1 hij.2.1
  have h₃' : ¬ markedSyndrome (blockSyndrome (productFlip (productFlip x j) i) (!k)) := by
    rwa [← hcomm]
  have hiB := productSeed_one_block x i k h₀ h₁ hi
  have hjB := productSeed_one_block x j k h₀ h₂ hj
  have hijB := productSeed_one_block (productFlip x i) j k h₁ h₃ hij
  have hjiB := productSeed_one_block (productFlip x j) i k h₂ h₃' hji
  by_cases hki : directionBlock i = some k
  · have hA := (hiB.resolve_right fun h => h.1 hki).2
    by_cases hkj : directionBlock j = some k
    · have hB := (hijB.resolve_right fun h => h.1 hkj).2
      have hC := (hjiB.resolve_right fun h => h.1 hki).2
      have hD := (hjB.resolve_right fun h => h.1 hkj).2
      rw [← hcomm] at hC
      obtain ⟨p, rfl⟩ := (directionBlock_eq_iff i k).mp hki
      obtain ⟨q, rfl⟩ := (directionBlock_eq_iff j k).mp hkj
      have hs₁ := blockSyndrome_flip_same x k p
      have hs₂ := blockSyndrome_flip_same x k q
      have hs₃ := blockSyndrome_flip_same (productFlip x (blockDirection k p)) k q
      rw [hs₁] at hA
      rw [hs₂] at hD
      rw [hs₃, hs₁] at hB
      rw [hs₃, hs₁, hs₂] at hC
      let u := blockSyndrome x k
      have hpq : p.val ≠ q.val := fun he => hne (congrArg (blockDirection k) (Subtype.ext he))
      have hsum : p.val + q.val ≠ 0 := by
        intro he
        apply hpq
        have he' := congrArg (fun z => p.val + z) he
        rw [← add_assoc, syndrome_self_add, zero_add, add_zero] at he'
        exact he'.symm
      have hd : u + (u + p.val + q.val) = (u + p.val) + (u + q.val) := by ac_rfl
      have hac : u ≠ u + p.val + q.val := by
        intro he
        rw [add_assoc] at he
        exact hsum (add_left_cancel (by simpa using he.symm : u + (p.val + q.val) = u + 0))
      have hbd : u + p.val ≠ u + q.val := fun he => hpq (add_left_cancel he)
      exact hamming_no_square hd hac hbd hA hB (hammingIncludes_symm hC) (hammingIncludes_symm hD)
    · obtain ⟨_, hx, hp⟩ := hjB.resolve_left fun h => hkj h.1
      obtain ⟨_, hy, hq⟩ := hijB.resolve_left fun h => hkj h.1
      rw [parity_invariant_in_block x j i k hki] at hq
      have he := hammingIncludes_marked_edge hx hy hA
      have heq := hp.trans hq.symm
      have h₀' : blockSyndrome x k = 0 := by
        rcases he with he | he
        · exact he
        · by_contra hno
          exact (heq.mp hno) he
      have h₁' : blockSyndrome (productFlip x i) k = 0 := by
        by_contra hno
        exact (heq.mpr hno) h₀'
      obtain ⟨p, hpivot⟩ := (directionBlock_eq_iff i k).mp hki
      rw [hpivot, blockSyndrome_flip_same, h₀', zero_add] at h₁'
      exact p.property h₁'
  · by_cases hkj : directionBlock j = some k
    · have hA := (hjB.resolve_right fun h => h.1 hkj).2
      obtain ⟨_, hx, hp⟩ := hiB.resolve_left fun h => hki h.1
      obtain ⟨_, hy, hq⟩ := hjiB.resolve_left fun h => hki h.1
      rw [parity_invariant_in_block x i j k hkj] at hq
      have he := hammingIncludes_marked_edge hx hy hA
      have heq := hp.trans hq.symm
      have h₀' : blockSyndrome x k = 0 := by
        rcases he with he | he
        · exact he
        · by_contra hno
          exact (heq.mp hno) he
      have h₁' : blockSyndrome (productFlip x j) k = 0 := by
        by_contra hno
        exact (heq.mpr hno) h₀'
      obtain ⟨p, hpivot⟩ := (directionBlock_eq_iff j k).mp hkj
      rw [hpivot, blockSyndrome_flip_same, h₀', zero_add] at h₁'
      exact p.property h₁'
    · obtain ⟨_, _, hp⟩ := hiB.resolve_left fun h => hki h.1
      obtain ⟨_, _, hq⟩ := hjiB.resolve_left fun h => hki h.1
      rw [blockSyndrome_flip_other x j k hkj,
        parity_toggle_outside_block x i j k hkj hne.symm] at hq
      have he (z : ZMod 2) : z = 1 ↔ ¬ z + 1 = 1 := by
        have hall : ∀ y : ZMod 2, y = 1 ↔ ¬ y + 1 = 1 := by decide
        exact hall z
      have hsame := hp.symm.trans hq
      by_cases hz : transversalParity x k i = 1
      · exact (he _).mp hz (hsame.mp hz)
      · exact hz ((he _).mpr (fun hy => hz (hsame.mpr hy)))

theorem productSeed_no_square {a b r : ℕ} (x : ProductVertex a b r)
    (i j : ProductDirection a b r) (hne : i ≠ j)
    (hi : productSeed x i) (hj : productSeed x j)
    (hij : productSeed (productFlip x i) j)
    (hji : productSeed (productFlip x j) i) : False := by
  obtain ⟨k, hm | hm⟩ := productSeed_touches_mark x i hi
  · exact productNoSquare_atMark x i j k hne hm hi hj hij hji
  · have hi' := (productSeed_reverse x i).mpr hi
    have hthird : productSeed (productFlip (productFlip x i) i) j := by simpa using hj
    have hfourth : productSeed (productFlip (productFlip x i) j) i := by
      rw [productFlip_comm x hne]
      exact (productSeed_reverse _ _).mpr hji
    exact productNoSquare_atMark (productFlip x i) i j k hne hm hi' hij hthird hfourth
