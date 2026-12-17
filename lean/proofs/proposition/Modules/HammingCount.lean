import HammingBlock

theorem cubeSyndrome_card (t : ℕ) : Fintype.card (CubeSyndrome t) = 2 ^ (t + 2) := by
  simp [CubeSyndrome, pow_add]
  ring

def hammingFiberSize (t : ℕ) : ℕ :=
  Fintype.card {x : HammingVertex t // hammingSyndrome x = 0}

theorem hammingFiberSize_eq (t : ℕ) (s : CubeSyndrome t) :
    Fintype.card {x : HammingVertex t // hammingSyndrome x = s} = hammingFiberSize t :=
  Fintype.card_congr (hammingFiberEquiv s 0)

noncomputable def hammingVertex_equiv_sigma (t : ℕ) :
    HammingVertex t ≃ (Σ s : CubeSyndrome t, {x : HammingVertex t // hammingSyndrome x = s}) where
  toFun x := ⟨hammingSyndrome x, x, rfl⟩
  invFun y := y.2.val
  left_inv x := rfl
  right_inv := by
    rintro ⟨s, x, he⟩
    subst s
    rfl

theorem hammingFiberSize_product (t : ℕ) :
    2 ^ (t + 2) * hammingFiberSize t = 2 ^ (2 ^ (t + 2) - 1) := by
  let : ∀ s : CubeSyndrome t, Fintype {x : HammingVertex t // hammingSyndrome x = s} :=
    fun _ => inferInstance
  have h := Fintype.card_congr (hammingVertex_equiv_sigma t)
  rw [hamming_vertex_count, Fintype.card_sigma] at h
  simp only [hammingFiberSize_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    cubeSyndrome_card] at h
  exact h.symm

noncomputable def hammingPredicate_equiv_sigma (t : ℕ)
    (p : CubeSyndrome t → Prop) :
    {x : HammingVertex t // p (hammingSyndrome x)} ≃
      (Σ s : {s : CubeSyndrome t // p s}, {x : HammingVertex t // hammingSyndrome x = s.val}) where
  toFun x := ⟨⟨hammingSyndrome x.val, x.property⟩, x.val, rfl⟩
  invFun y := ⟨y.2.val, y.2.property.symm ▸ y.1.property⟩
  left_inv x := rfl
  right_inv := by
    rintro ⟨⟨s, hs⟩, x, he⟩
    change hammingSyndrome x = s at he
    subst s
    rfl

theorem hammingPredicate_card (t : ℕ) (p : CubeSyndrome t → Prop) [DecidablePred p] :
    Fintype.card {x : HammingVertex t // p (hammingSyndrome x)} =
      Fintype.card {s : CubeSyndrome t // p s} * hammingFiberSize t := by
  let : ∀ s : {s : CubeSyndrome t // p s},
      Fintype {x : HammingVertex t // hammingSyndrome x = s.val} := fun _ => inferInstance
  rw [Fintype.card_congr (hammingPredicate_equiv_sigma t p), Fintype.card_sigma]
  simp [hammingFiberSize_eq]

instance markedSyndromeDecidable {t : ℕ} : DecidablePred (markedSyndrome (t := t)) :=
  fun u => inferInstanceAs (Decidable (u.2.2 = 0))

def markedSyndromeEquiv (t : ℕ) :
    {s : CubeSyndrome t // markedSyndrome s} ≃ ZMod 2 × ZMod 2 where
  toFun s := lowSyndrome s.val
  invFun p := ⟨(p.1, p.2, 0), rfl⟩
  left_inv := fun s => Subtype.ext <| marked_low_injective rfl s.property rfl
  right_inv _ := rfl

theorem markedSyndrome_card (t : ℕ) :
    Fintype.card {s : CubeSyndrome t // markedSyndrome s} = 4 := by
  rw [Fintype.card_congr (markedSyndromeEquiv t)]
  decide

theorem outsideSyndrome_card (t : ℕ) :
    Fintype.card {s : CubeSyndrome t // ¬ markedSyndrome s} = 2 ^ (t + 2) - 4 := by
  rw [Fintype.card_subtype_compl, cubeSyndrome_card, markedSyndrome_card]

abbrev NonzeroMark := {q : ZMod 2 × ZMod 2 // q ≠ 0}

def fromLowParts {t : ℕ} (q : ZMod 2 × ZMod 2) : CubeSyndrome t :=
  (q.1, q.2, 0)

theorem mark_fromLowParts {t : ℕ} {x : CubeSyndrome t} (hx : markedSyndrome x) :
    fromLowParts (lowSyndrome x) = x :=
  marked_low_injective rfl hx rfl

instance chosenAttachmentDecidable (u q : ZMod 2 × ZMod 2) :
    Decidable (chosenAttachment u q) := by
  unfold chosenAttachment
  infer_instance

def toggleOutsideMark {t : ℕ} (q : NonzeroMark) :
    {u : CubeSyndrome t // ¬ markedSyndrome u} ≃ {u : CubeSyndrome t // ¬ markedSyndrome u} where
  toFun s := ⟨s.val + fromLowParts q.val, fun he => s.property (by
    change s.val.2.2 + 0 = 0 at he
    change s.val.2.2 = 0
    simpa using he)⟩
  invFun s := ⟨s.val + fromLowParts q.val, fun he => s.property (by
    change s.val.2.2 + 0 = 0 at he
    change s.val.2.2 = 0
    simpa using he)⟩
  left_inv s := Subtype.ext (by
    change s.val + fromLowParts q.val + fromLowParts q.val = s.val
    rw [add_assoc, syndrome_self_add, add_zero])
  right_inv s := Subtype.ext (by
    change s.val + fromLowParts q.val + fromLowParts q.val = s.val
    rw [add_assoc, syndrome_self_add, add_zero])

abbrev BlockAttachments (t : ℕ) (q : NonzeroMark) :=
  {u : {u : CubeSyndrome t // ¬ markedSyndrome u} // chosenAttachment (lowSyndrome u.val) q.val}

theorem blockAttachment_card (t : ℕ) (q : NonzeroMark) :
    2 * Fintype.card (BlockAttachments t q) = 2 ^ (t + 2) - 4 := by
  let W := {u : CubeSyndrome t // ¬ markedSyndrome u}
  let p (u : W) := chosenAttachment (lowSyndrome u.val) q.val
  let e : {u : W // p u} ≃ {u : W // ¬ p u} := Equiv.subtypeEquiv (toggleOutsideMark q)
    (fun u => by
      change chosenAttachment (lowSyndrome u.val) q.val ↔
        ¬ chosenAttachment (lowSyndrome (u.val + fromLowParts q.val)) q.val
      rw [lowSyndrome_add]
      exact choice_toggle q.property)
  have hcard := Fintype.card_congr e
  have hcomp : Fintype.card {u : W // ¬ p u} =
      Fintype.card W - Fintype.card {u : W // p u} := Fintype.card_subtype_compl p
  have hle : Fintype.card {u : W // p u} ≤ Fintype.card W :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hW : Fintype.card W = 2 ^ (t + 2) - 4 := outsideSyndrome_card t
  change 2 * Fintype.card {u : W // p u} = 2 ^ (t + 2) - 4
  omega

abbrev BlockInternalLabel (t : ℕ) :=
  HammingDirection t ⊕ ((Σ q : NonzeroMark, BlockAttachments t q) ⊕ Fin 3)

def markedPairLabel (i : Fin 3) : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) :=
  ![((1, 0), (0, 1)), ((1, 0), (1, 1)), ((0, 1), (1, 1))] i

def pairByLabel {t : ℕ} (z : BlockInternalLabel t) : CubeSyndrome t × CubeSyndrome t :=
  match z with
  | Sum.inl i => (0, i.val)
  | Sum.inr (Sum.inl ⟨q, u⟩) => (u.val.val, fromLowParts q.val)
  | Sum.inr (Sum.inr i) => (fromLowParts (markedPairLabel i).1, fromLowParts (markedPairLabel i).2)

theorem internalLabel_card (t : ℕ) :
    2 * Fintype.card (BlockInternalLabel t) = 5 * (2 ^ (t + 2)) - 8 := by
  let : ∀ q : NonzeroMark, Fintype (BlockAttachments t q) := fun _ => inferInstance
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
    hamming_direction_count]
  have hsum : 2 * (∑ q : NonzeroMark, Fintype.card (BlockAttachments t q)) =
      3 * (2 ^ (t + 2) - 4) := by
    rw [Finset.mul_sum]
    simp only [blockAttachment_card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr
  have hp : 4 ≤ 2 ^ (t + 2) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ t + 2 by omega)
  omega

theorem pairByLabel_covers {t : ℕ} (u v : CubeSyndrome t) (hne : u ≠ v)
    (h : hammingIncludes u v ∨ markedSyndrome u ∧ markedSyndrome v ∧ u ≠ 0 ∧ v ≠ 0) :
    ∃ z : BlockInternalLabel t, pairByLabel z = (u, v) ∨ pairByLabel z = (v, u) := by
  rcases h with (h0 | h0 | ⟨hu, hv, hchoose⟩ | ⟨hv, hu, hchoose⟩) |
    ⟨hu, hv, hu0, hv0⟩
  · subst u
    exact ⟨Sum.inl ⟨v, Ne.symm hne⟩, Or.inl rfl⟩
  · subst v
    exact ⟨Sum.inl ⟨u, hne⟩, Or.inr rfl⟩
  · refine ⟨Sum.inr (Sum.inl ⟨⟨lowSyndrome v, ?_⟩, ⟨⟨u, hu⟩, hchoose⟩⟩), Or.inl ?_⟩
    · intro he
      have hv0 : v = 0 := marked_low_injective hv rfl he
      rw [hv0] at hchoose
      simp [chosenAttachment, lowSyndrome] at hchoose
    · exact Prod.ext rfl (mark_fromLowParts hv)
  · refine ⟨Sum.inr (Sum.inl ⟨⟨lowSyndrome u, ?_⟩, ⟨⟨v, hv⟩, hchoose⟩⟩), Or.inr ?_⟩
    · intro he
      have hu0 : u = 0 := marked_low_injective hu rfl he
      rw [hu0] at hchoose
      simp [chosenAttachment, lowSyndrome] at hchoose
    · exact Prod.ext rfl (mark_fromLowParts hu)
  · have hall : ∀ a b : ZMod 2 × ZMod 2, a ≠ 0 → b ≠ 0 → a ≠ b →
        ∃ i : Fin 3, markedPairLabel i = (a, b) ∨ markedPairLabel i = (b, a) := by decide
    obtain ⟨i, h₁ | h₁⟩ := hall (lowSyndrome u) (lowSyndrome v)
      (marked_low_ne_zero hu hu0) (marked_low_ne_zero hv hv0)
      (fun he => hne (marked_low_injective hu hv he))
    · exact ⟨Sum.inr (Sum.inr i), Or.inl (by
        change (fromLowParts (markedPairLabel i).1, fromLowParts (markedPairLabel i).2) = (u, v)
        rw [h₁, mark_fromLowParts hu, mark_fromLowParts hv])⟩
    · exact ⟨Sum.inr (Sum.inr i), Or.inr (by
        change (fromLowParts (markedPairLabel i).1, fromLowParts (markedPairLabel i).2) = (v, u)
        rw [h₁, mark_fromLowParts hv, mark_fromLowParts hu])⟩
