import CubeProduct

def productClosesSquare {a b r : ℕ} (x : ProductVertex a b r)
    (i : ProductDirection a b r) : Prop :=
  ∃ j, i ≠ j ∧ productSeed x j ∧ productSeed (productFlip x i) j ∧
    productSeed (productFlip x j) i

theorem productClosesSquare_reverse {a b r : ℕ} (x : ProductVertex a b r)
    (i : ProductDirection a b r) :
    productClosesSquare (productFlip x i) i ↔ productClosesSquare x i := by
  have h (z : ProductVertex a b r) (hz : productClosesSquare z i) :
      productClosesSquare (productFlip z i) i := by
    obtain ⟨j, hij, h₁, h₂, h₃⟩ := hz
    refine ⟨j, hij, h₂, by simpa using h₁, ?_⟩
    rw [productFlip_comm z hij]
    exact (productSeed_reverse _ _).mpr h₃
  constructor
  · intro hx
    simpa using h _ hx
  · exact h x

theorem productReserve_reverse {a b r : ℕ} (x : ProductVertex a b r)
    (i : ProductDirection a b r) :
    productReserve (productFlip x i) i ↔ productReserve x i := by
  unfold productReserve
  rw [productFlip_twice]
  constructor <;> rintro (h | h | ⟨k, hk, h₁, h₂, h₃, h₄⟩)
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨k, hk, h₂, h₁, h₄, h₃⟩)
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨k, hk, h₂, h₁, h₄, h₃⟩)

theorem internal_seed_of_other_outside {a b r : ℕ} (x : ProductVertex a b r)
    (k : Bool) (j : ProductDirection a b r) (hj : directionBlock j = some k)
    (hout : ¬ markedSyndrome (blockSyndrome x (!k)))
    (h : hammingIncludes (blockSyndrome x k) (blockSyndrome (productFlip x j) k)) :
    productSeed x j := by
  have h₂ : ¬ markedSyndrome (blockSyndrome (productFlip x j) (!k)) := by
    rwa [blockSyndrome_flip_other x j (!k) (oppositeBlock_not_moved hj)]
  exact ⟨fun hn => hout (hn (!k)), fun hn => h₂ (hn (!k)), Or.inl ⟨k, hj, h⟩⟩

theorem transverse_seed_of_other_outside {a b r : ℕ} (x : ProductVertex a b r)
    (k : Bool) (i : ProductDirection a b r) (hi : directionBlock i ≠ some k)
    (hout : ¬ markedSyndrome (blockSyndrome x (!k)))
    (hout' : ¬ markedSyndrome (blockSyndrome (productFlip x i) (!k)))
    (hm : markedSyndrome (blockSyndrome x k))
    (hp : blockSyndrome x k ≠ 0 ↔ transversalParity x k i = 1) :
    productSeed x i :=
  ⟨fun hn => hout (hn (!k)), fun hn => hout' (hn (!k)), Or.inr ⟨k, hi, hm, hp⟩⟩

theorem switch_to_syndrome {a b r : ℕ} (x : ProductVertex a b r)
    (k : Bool) (v : CubeSyndrome (blockDepth a b k)) (hv : blockSyndrome x k ≠ v) :
    ∃ j, directionBlock j = some k ∧ blockSyndrome (productFlip x j) k = v := by
  let u := blockSyndrome x k
  have hsum : u + v ≠ 0 := by
    intro he
    have he' := congrArg (fun z => u + z) he
    rw [← add_assoc, syndrome_self_add, zero_add, add_zero] at he'
    exact hv he'.symm
  let p : HammingDirection (blockDepth a b k) := ⟨u + v, hsum⟩
  refine ⟨blockDirection k p, rfl, ?_⟩
  rw [blockSyndrome_flip_same]
  change u + (u + v) = v
  rw [← add_assoc, syndrome_self_add, zero_add]

theorem close_using_transversal {a b r : ℕ} (x : ProductVertex a b r)
    (k : Bool) (i : ProductDirection a b r) (hi : directionBlock i ≠ some k)
    (hout : ¬ markedSyndrome (blockSyndrome x (!k)))
    (hout' : ¬ markedSyndrome (blockSyndrome (productFlip x i) (!k)))
    (hx : ¬ productSeed x i) : productClosesSquare x i := by
  let u := blockSyndrome x k
  let parity := transversalParity x k i
  have hv : ∃ v, u ≠ v ∧ markedSyndrome v ∧ (v ≠ 0 ↔ parity = 1) ∧ hammingIncludes u v := by
    by_cases hm : markedSyndrome u
    · obtain ⟨v, hvm, hkind, hv⟩ := hamming_opposite_mark u
      have hne : u ≠ v := by
        intro he
        rw [← he] at hkind
        by_cases hu : u = 0
        · exact (hkind.mp hu) hu
        · exact hu (hkind.mpr hu)
      have hP : ¬ (u ≠ 0 ↔ parity = 1) :=
        fun h => hx (transverse_seed_of_other_outside x k i hi hout hout' hm h)
      have hprime : v ≠ 0 ↔ parity = 1 := by
        by_cases p : parity = 1
        · have hz : u = 0 := by
            by_contra hn
            exact hP ⟨fun _ => p, fun _ => hn⟩
          exact ⟨fun _ => p, fun _ hn => (hkind.mp hn) hz⟩
        · have hn : u ≠ 0 := by
            intro he
            exact hP ⟨fun h => (h he).elim, fun hp => (p hp).elim⟩
          exact ⟨fun hz => (hz (hkind.mpr hn)).elim, fun hp => (p hp).elim⟩
      exact ⟨v, hne, hvm, hprime, hv⟩
    · obtain ⟨v, hvm, hkind, hv⟩ := hamming_outside_has_mark u hm (decide (parity = 1))
      exact ⟨v, fun he => hm (he.symm ▸ hvm), hvm, hkind.trans (by simp), hv⟩
  obtain ⟨v, huv, hvmark, hvpar, hH⟩ := hv
  obtain ⟨j, hj, hsyn⟩ := switch_to_syndrome x k v huv
  have hne : i ≠ j := fun he => hi (he.symm ▸ hj)
  have hcomm := productFlip_comm x hne
  have hsy := blockSyndrome_flip_other x i k hi
  have hsz : blockSyndrome (productFlip (productFlip x i) j) k = v := by
    rw [hcomm, blockSyndrome_flip_other _ i k hi]
    exact hsyn
  have hs₁ := internal_seed_of_other_outside x k j hj hout (by simpa [hsyn] using hH)
  have hs₂ := internal_seed_of_other_outside (productFlip x i) k j hj hout'
    (by simpa [hsy, hsz] using hH)
  have hout₁ : ¬ markedSyndrome (blockSyndrome (productFlip x j) (!k)) := by
    rwa [blockSyndrome_flip_other x j (!k) (oppositeBlock_not_moved hj)]
  have hout₂ : ¬ markedSyndrome (blockSyndrome (productFlip (productFlip x j) i) (!k)) := by
    rwa [← hcomm, blockSyndrome_flip_other _ j (!k) (oppositeBlock_not_moved hj)]
  have h₃ := transverse_seed_of_other_outside (productFlip x j) k i hi hout₁ hout₂
    (by rwa [hsyn]) (by rwa [hsyn, parity_invariant_in_block x i j k hj])
  exact ⟨j, hne, hs₁, hs₂, h₃⟩

theorem close_within_block {a b r : ℕ} (x : ProductVertex a b r)
    (k : Bool) (i : ProductDirection a b r) (hi : directionBlock i = some k)
    (hout : ¬ markedSyndrome (blockSyndrome x (!k)))
    (hxout : ¬ markedSyndrome (blockSyndrome x k))
    (hymark : markedSyndrome (blockSyndrome (productFlip x i) k))
    (hx : ¬ productSeed x i) : productClosesSquare x i := by
  obtain ⟨p, rfl⟩ := (directionBlock_eq_iff i k).mp hi
  let u := blockSyndrome x k
  let v := blockSyndrome (productFlip x (blockDirection k p)) k
  have hnH : ¬ hammingIncludes u v :=
    fun h => hx (internal_seed_of_other_outside x k _ rfl hout h)
  obtain ⟨h₁, h₂, h₃⟩ := hamming_close_mark_edge hxout hymark hnH
  have hu : u ≠ 0 := by
    intro he
    apply hxout
    change markedSyndrome u
    rw [he]
    rfl
  let q : HammingDirection (blockDepth a b k) := ⟨u, hu⟩
  have hv : v = u + p.val := blockSyndrome_flip_same x k p
  have hpq : p ≠ q := by
    intro he
    have hval : p.val = u := congrArg Subtype.val he
    rw [hv, hval, syndrome_self_add] at hnH
    exact hnH (Or.inr (Or.inl rfl))
  let j : ProductDirection a b r := blockDirection k q
  have hne : blockDirection (r := r) k p ≠ j := by
    intro he
    exact hpq (Sigma.mk.inj_iff.mp (Sum.inl.inj he) |>.2 |> eq_of_heq)
  have hsyn₁ : blockSyndrome (productFlip x j) k = 0 := by
    change blockSyndrome (productFlip x (blockDirection k q)) k = 0
    rw [blockSyndrome_flip_same]
    exact syndrome_self_add u
  have hsyn₂ : blockSyndrome (productFlip (productFlip x (blockDirection k p)) j) k = v + u :=
    blockSyndrome_flip_same (productFlip x (blockDirection k p)) k q
  have hsyn₃ : blockSyndrome (productFlip (productFlip x j) (blockDirection k p)) k = p.val := by
    rw [blockSyndrome_flip_same, hsyn₁, zero_add]
  have hsum : v + u = u + v := add_comm _ _
  have hval : p.val = u + v := by
    rw [hv, ← add_assoc, syndrome_self_add, zero_add]
  have hout' : ¬ markedSyndrome (blockSyndrome (productFlip x (blockDirection k p)) (!k)) := by
    rw [blockSyndrome_flip_other x _ (!k) (oppositeBlock_not_moved (show directionBlock
      (blockDirection k p : ProductDirection a b r) = some k from rfl))]
    exact hout
  have hout'' : ¬ markedSyndrome (blockSyndrome (productFlip x j) (!k)) := by
    rw [blockSyndrome_flip_other x _ (!k) (oppositeBlock_not_moved (show directionBlock j = some k from rfl))]
    exact hout
  refine ⟨j, hne, internal_seed_of_other_outside x k j rfl hout ?_,
    internal_seed_of_other_outside (productFlip x (blockDirection k p)) k j rfl hout' ?_,
    internal_seed_of_other_outside (productFlip x j) k _ rfl hout'' ?_⟩
  · rwa [hsyn₁]
  · rw [hsyn₂, hsum]
    exact hammingIncludes_symm h₃
  · rwa [hsyn₁, hsyn₃, hval]

theorem product_missing_closes {a b r : ℕ} (x : ProductVertex a b r)
    (i : ProductDirection a b r) (hf : ¬ productSeed x i) (hr : ¬ productReserve x i) :
    productClosesSquare x i := by
  have hx : ¬ doubleMarked x := fun h => hr (Or.inl h)
  have hy : ¬ doubleMarked (productFlip x i) := fun h => hr (Or.inr (Or.inl h))
  cases hd : directionBlock i with
  | none =>
    by_cases hm : markedSyndrome (blockSyndrome x false)
    · have hout : ¬ markedSyndrome (blockSyndrome x true) :=
        no_double_forces_other_outside x false hm hx
      have hno : directionBlock i ≠ some true := by simp [hd]
      exact close_using_transversal x false i (by simp [hd]) hout
        (by change ¬ markedSyndrome (blockSyndrome (productFlip x i) true)
            rw [blockSyndrome_flip_other x i true hno]
            exact hout) hf
    · have hno : directionBlock i ≠ some false := by simp [hd]
      exact close_using_transversal x true i (by simp [hd]) hm
        (by change ¬ markedSyndrome (blockSyndrome (productFlip x i) false)
            rw [blockSyndrome_flip_other x i false hno]
            exact hm) hf
  | some k =>
    have hk' := oppositeBlock_not_moved hd
    by_cases hxm : markedSyndrome (blockSyndrome x k)
    · have hout := no_double_forces_other_outside x k hxm hx
      by_cases hym : markedSyndrome (blockSyndrome (productFlip x i) k)
      · exfalso
        have hseed : ¬ hammingIncludes (blockSyndrome x k)
            (blockSyndrome (productFlip x i) k) :=
          fun h => hf (internal_seed_of_other_outside x k i hd hout h)
        exact hr (Or.inr (Or.inr ⟨k, hd, hxm, hym, fun he => hseed (Or.inl he),
          fun he => hseed (Or.inr (Or.inl he))⟩))
      · apply (productClosesSquare_reverse x i).mp
        have hout' : ¬ markedSyndrome (blockSyndrome (productFlip x i) (!k)) := by
          rwa [blockSyndrome_flip_other x i (!k) hk']
        exact close_within_block (productFlip x i) k i hd hout' hym
          (by simpa using hxm) (fun h => hf ((productSeed_reverse x i).mp h))
    · by_cases hym : markedSyndrome (blockSyndrome (productFlip x i) k)
      · have hout' := no_double_forces_other_outside _ k hym hy
        rw [blockSyndrome_flip_other x i (!k) hk'] at hout'
        exact close_within_block x k i hd hout' hxm hym hf
      · apply close_using_transversal x (!k) i hk'
        · cases k <;> exact hxm
        · cases k <;> exact hym
        · exact hf
