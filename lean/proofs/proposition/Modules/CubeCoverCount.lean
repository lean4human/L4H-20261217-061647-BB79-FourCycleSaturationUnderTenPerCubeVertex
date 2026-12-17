import CubeCountProduct
import CubeBudget

noncomputable def internalEdgeFamily {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d)
    (k : Bool) : G600 d :=
  Finset.univ.image fun w : InternalTag a b r k =>
    productEdge e w.2.val (blockDirection k (pairDirection w.1))

noncomputable def transverseEdgeFamily {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d)
    (k : Bool) : G600 d :=
  Finset.univ.image fun w : TransverseTag a b r k => productEdge e w.2.val.val.val w.1.val

noncomputable def doubleEdgeFamily {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d) : G600 d :=
  Finset.univ.image fun w : DoubleVertex a b r × ProductDirection a b r =>
    productEdge e w.1.val w.2

theorem internalEdgeFamily_mem_of_label {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d)
    (x : ProductVertex a b r) (k : Bool) (i : HammingDirection (blockDepth a b k))
    (z : BlockInternalLabel (blockDepth a b k))
    (hx : ¬ markedSyndrome (blockSyndrome x (!k)))
    (hpair : pairByLabel z = (blockSyndrome x k,
      blockSyndrome (productFlip x (blockDirection k i)) k)) :
    productEdge e x (blockDirection k i) ∈ internalEdgeFamily e k := by
  let u := blockSyndrome x k
  have hv : (pairByLabel z).1 + (pairByLabel z).2 = i.val := by
    rw [hpair, blockSyndrome_flip_same]
    change u + (u + i.val) = i.val
    rw [← add_assoc, syndrome_self_add, zero_add]
  have hp : pairDirection z = i := by
    apply Subtype.ext
    rw [pairDirection_sum_eq z (hv ▸ i.property), hv]
  let w : InternalTag a b r k := ⟨z, ⟨x, (congrArg Prod.fst hpair).symm, hx⟩⟩
  apply Finset.mem_image.mpr
  refine ⟨w, Finset.mem_univ _, ?_⟩
  change productEdge e x (blockDirection k (pairDirection z)) = _
  rw [hp]

theorem internalEdgeFamily_covers {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d)
    (x : ProductVertex a b r) (k : Bool) (i : ProductDirection a b r)
    (hi : directionBlock i = some k) (hx : ¬ markedSyndrome (blockSyndrome x (!k)))
    (h : hammingIncludes (blockSyndrome x k) (blockSyndrome (productFlip x i) k) ∨
      (markedSyndrome (blockSyndrome x k) ∧ markedSyndrome (blockSyndrome (productFlip x i) k) ∧
        blockSyndrome x k ≠ 0 ∧ blockSyndrome (productFlip x i) k ≠ 0)) :
    productEdge e x i ∈ internalEdgeFamily e k := by
  obtain ⟨p, rfl⟩ := (directionBlock_eq_iff i k).mp hi
  let u := blockSyndrome x k
  have hne : u ≠ blockSyndrome (productFlip x (blockDirection k p)) k := by
    rw [blockSyndrome_flip_same]
    intro he
    change u = u + p.val at he
    have he' : u + 0 = u + p.val := (add_zero u).trans he
    exact p.property (add_left_cancel he').symm
  obtain ⟨z, hz | hz⟩ := pairByLabel_covers _ _ hne h
  · exact internalEdgeFamily_mem_of_label e x k p z hx hz
  · rw [← productEdge_reverse]
    have hx' : ¬ markedSyndrome (blockSyndrome (productFlip x (blockDirection k p)) (!k)) := by
      rw [blockSyndrome_flip_other _ _ _ (oppositeBlock_not_moved hi)]
      exact hx
    apply internalEdgeFamily_mem_of_label e _ k p z hx'
    rw [productFlip_twice]
    exact hz

theorem transverseEdgeFamily_mem_of_low {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d)
    (x : ProductVertex a b r) (k : Bool) (i : ProductDirection a b r)
    (hi : directionBlock i ≠ some k) (hmark : markedSyndrome (blockSyndrome x k))
    (hpar : blockSyndrome x k ≠ 0 ↔ transversalParity x k i = 1) (hx : x i = false) :
    productEdge e x i ∈ transverseEdgeFamily e k := by
  let w : TransverseTag a b r k := ⟨⟨i, hi⟩, ⟨⟨⟨x, hmark⟩, hx⟩, hpar⟩⟩
  exact Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩

theorem transverseEdgeFamily_covers {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d)
    (x : ProductVertex a b r) (k : Bool) (i : ProductDirection a b r)
    (hi : directionBlock i ≠ some k) (hmark : markedSyndrome (blockSyndrome x k))
    (hpar : blockSyndrome x k ≠ 0 ↔ transversalParity x k i = 1) :
    productEdge e x i ∈ transverseEdgeFamily e k := by
  cases hx : x i
  · exact transverseEdgeFamily_mem_of_low e x k i hi hmark hpar hx
  · rw [← productEdge_reverse]
    exact transverseEdgeFamily_mem_of_low e (productFlip x i) k i hi
      (by rwa [blockSyndrome_flip_other _ _ _ hi])
      (by rwa [blockSyndrome_flip_other _ _ _ hi, parity_invariant_on_direction])
      (by simp [hx])

theorem doubleEdgeFamily_covers {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d)
    (x : ProductVertex a b r) (i : ProductDirection a b r) (hx : doubleMarked x) :
    productEdge e x i ∈ doubleEdgeFamily e := by
  exact Finset.mem_image.mpr ⟨(⟨x, hx⟩, i), Finset.mem_univ _, rfl⟩

noncomputable def productFamilies {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d) : G600 d :=
  ((internalEdgeFamily e false ∪ internalEdgeFamily e true) ∪
    (transverseEdgeFamily e false ∪ transverseEdgeFamily e true)) ∪ doubleEdgeFamily e

theorem productFamily_internal {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d)
    (k : Bool) : internalEdgeFamily e k ⊆ productFamilies e := by
  intro E hE
  cases k
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hE))
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hE))

theorem productFamily_transverse {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d)
    (k : Bool) : transverseEdgeFamily e k ⊆ productFamilies e := by
  intro E hE
  cases k
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hE))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_right _ hE))

theorem productSeed_in_families {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d)
    (x : ProductVertex a b r) (i : ProductDirection a b r) (h : productSeed x i) :
    productEdge e x i ∈ productFamilies e := by
  rcases h.2.2 with ⟨k, hk, hH⟩ | ⟨k, hk, hm, hp⟩
  · have hout : ¬ markedSyndrome (blockSyndrome x (!k)) := by
      rcases hammingIncludes_touches_mark hH with hm | hm
      · exact no_double_forces_other_outside x k hm h.1
      · have ht := no_double_forces_other_outside _ k hm h.2.1
        rwa [blockSyndrome_flip_other _ _ _ (oppositeBlock_not_moved hk)] at ht
    exact productFamily_internal e k (internalEdgeFamily_covers e x k i hk hout (Or.inl hH))
  · exact productFamily_transverse e k (transverseEdgeFamily_covers e x k i hk hm hp)

theorem productReserve_in_families {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d)
    (x : ProductVertex a b r) (i : ProductDirection a b r) (h : productReserve x i) :
    productEdge e x i ∈ productFamilies e := by
  have hdouble (y : ProductVertex a b r) (hy : doubleMarked y) :
      productEdge e y i ∈ productFamilies e :=
    Finset.mem_union_right _ (doubleEdgeFamily_covers e y i hy)
  rcases h with hx | hy | ⟨k, hk, hxm, hym, hxn, hyn⟩
  · exact hdouble x hx
  · rw [← productEdge_reverse]
    exact hdouble _ hy
  · by_cases hout : markedSyndrome (blockSyndrome x (!k))
    · apply hdouble
      intro l
      cases k <;> cases l <;> first | exact hxm | exact hout
    · exact productFamily_internal e k
        (internalEdgeFamily_covers e x k i hk hout (Or.inr ⟨hxm, hym, hxn, hyn⟩))

theorem productEdge_budget_nat {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d) :
    (productEdgeFinset e productSeed ∪ productEdgeFinset e productReserve).card ≤
      Fintype.card (InternalTag a b r false) + Fintype.card (InternalTag a b r true) +
      (Fintype.card (TransverseTag a b r false) + Fintype.card (TransverseTag a b r true)) +
      Fintype.card (DoubleVertex a b r) * d := by
  classical
  have hsub : productEdgeFinset e productSeed ∪ productEdgeFinset e productReserve ⊆
      productFamilies e := by
    intro E hE
    rcases Finset.mem_union.mp hE with he | he
    · obtain ⟨⟨x, i⟩, hx, rfl⟩ := Finset.mem_image.mp he
      exact productSeed_in_families e x i (Finset.mem_filter.mp hx).2
    · obtain ⟨⟨x, i⟩, hx, rfl⟩ := Finset.mem_image.mp he
      exact productReserve_in_families e x i (Finset.mem_filter.mp hx).2
  apply (Finset.card_le_card hsub).trans
  unfold productFamilies
  apply (Finset.card_union_le _ _).trans
  gcongr
  · apply (Finset.card_union_le _ _).trans
    gcongr
    · apply (Finset.card_union_le _ _).trans
      gcongr <;> exact Finset.card_image_le.trans_eq Finset.card_univ
    · apply (Finset.card_union_le _ _).trans
      gcongr <;> exact Finset.card_image_le.trans_eq Finset.card_univ
  · have hdim : Fintype.card (ProductDirection a b r) = d := by
      rw [Fintype.card_congr e, Fintype.card_fin]
    unfold doubleEdgeFamily
    exact Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_prod, hdim])
