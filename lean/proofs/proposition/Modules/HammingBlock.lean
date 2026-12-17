import Mathlib

abbrev CubeSyndrome (t : ℕ) := ZMod 2 × ZMod 2 × (Fin t → ZMod 2)

abbrev HammingDirection (t : ℕ) := {u : CubeSyndrome t // u ≠ 0}
abbrev HammingVertex (t : ℕ) := HammingDirection t → Bool

def hammingSwitch {t : ℕ} (x : HammingVertex t) (i : HammingDirection t) : HammingVertex t :=
  Function.update x i (!x i)

def hammingSyndrome {t : ℕ} (x : HammingVertex t) : CubeSyndrome t :=
  ∑ i : HammingDirection t, if x i then i.val else 0

def markedSyndrome {t : ℕ} (u : CubeSyndrome t) : Prop :=
  u.2.2 = 0

def chosenAttachment (u : ZMod 2 × ZMod 2) (q : ZMod 2 × ZMod 2) : Prop :=
  (q = (1, 0) ∧ u.1 = 1) ∨
  (q = (0, 1) ∧ u.2 = 1) ∨
  (q = (1, 1) ∧ u.1 = 0)

def lowSyndrome {t : ℕ} (u : CubeSyndrome t) : ZMod 2 × ZMod 2 :=
  (u.1, u.2.1)

def hammingIncludes {t : ℕ} (u v : CubeSyndrome t) : Prop :=
  u = 0 ∨ v = 0 ∨
  (¬ markedSyndrome u ∧ markedSyndrome v ∧ chosenAttachment (lowSyndrome u) (lowSyndrome v)) ∨
  (¬ markedSyndrome v ∧ markedSyndrome u ∧ chosenAttachment (lowSyndrome v) (lowSyndrome u))

theorem choice_toggle {u q : ZMod 2 × ZMod 2} (hq : q ≠ 0) :
    chosenAttachment u q ↔ ¬ chosenAttachment (u + q) q := by
  have h : ∀ v w : ZMod 2 × ZMod 2, w ≠ 0 →
      (chosenAttachment v w ↔ ¬ chosenAttachment (v + w) w) := by unfold chosenAttachment; decide
  exact h u q hq

theorem choice_two_targets {u q r : ZMod 2 × ZMod 2} (hqr : q ≠ r) :
    ¬ (chosenAttachment u q ∧ chosenAttachment u r ∧
      chosenAttachment (u + q + r) q ∧ chosenAttachment (u + q + r) r) := by
  fin_cases u <;> fin_cases q <;> fin_cases r
  all_goals
    revert hqr
    unfold chosenAttachment
    decide

theorem choice_nonempty (u : ZMod 2 × ZMod 2) :
    ∃ q : ZMod 2 × ZMod 2, q ≠ 0 ∧ chosenAttachment u q := by
  have h : ∀ v : ZMod 2 × ZMod 2,
      ∃ q : ZMod 2 × ZMod 2, q ≠ 0 ∧ chosenAttachment v q := by unfold chosenAttachment; decide
  exact h u

theorem syndrome_self_add {t : ℕ} (u : CubeSyndrome t) : u + u = 0 := by
  have hz (a : ZMod 2) : a + a = 0 := by
    have h : ∀ b : ZMod 2, b + b = 0 := by decide
    exact h a
  ext
  all_goals simp [hz]

theorem syndrome_switch {t : ℕ} (x : HammingVertex t) (i : HammingDirection t) :
    hammingSyndrome (hammingSwitch x i) = hammingSyndrome x + i.val := by
  classical
  unfold hammingSyndrome
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hs : (∑ j ∈ Finset.univ.erase i, (if hammingSwitch x i j then j.val else 0)) =
      ∑ j ∈ Finset.univ.erase i, (if x j then j.val else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [hammingSwitch, (Finset.mem_erase.mp hj).1]
  rw [hs, add_assoc]
  cases hxi : x i <;> simp [hammingSwitch, hxi, syndrome_self_add]

theorem hamming_direction_count (t : ℕ) :
    Fintype.card (HammingDirection t) = 2 ^ (t + 2) - 1 := by
  rw [Fintype.card_subtype_compl]
  simp [CubeSyndrome, pow_add]
  ring_nf

theorem hamming_vertex_count (t : ℕ) :
    Fintype.card (HammingVertex t) = 2 ^ (2 ^ (t + 2) - 1) := by
  change Fintype.card (HammingDirection t → Bool) = _
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_bool,
    hamming_direction_count]

theorem hammingSwitch_involution {t : ℕ} (i : HammingDirection t) :
    Function.Involutive (fun x : HammingVertex t => hammingSwitch x i) := by
  intro x
  funext j
  by_cases h : j = i
  · subst j
    simp [hammingSwitch]
  · simp [hammingSwitch, h]

noncomputable def hammingFiberEquiv {t : ℕ} (u v : CubeSyndrome t) :
    {x : HammingVertex t // hammingSyndrome x = u} ≃
      {x : HammingVertex t // hammingSyndrome x = v} := by
  by_cases h : u = v
  · subst v
    exact Equiv.refl _
  · have huv : u + v ≠ 0 := by
      intro he
      have he' := congrArg (fun z => u + z) he
      rw [← add_assoc, syndrome_self_add, zero_add, add_zero] at he'
      exact h he'.symm
    let i : HammingDirection t := ⟨u + v, huv⟩
    refine
      { toFun := fun x => ⟨hammingSwitch x.val i, ?_⟩
        invFun := fun x => ⟨hammingSwitch x.val i, ?_⟩
        left_inv := fun x => Subtype.ext (hammingSwitch_involution i x.val)
        right_inv := fun x => Subtype.ext (hammingSwitch_involution i x.val) }
    · rw [syndrome_switch, x.property]
      change u + (u + v) = v
      rw [← add_assoc, syndrome_self_add, zero_add]
    · rw [syndrome_switch, x.property]
      change v + (u + v) = u
      rw [add_comm u v, ← add_assoc, syndrome_self_add, zero_add]

theorem hammingIncludes_symm {t : ℕ} {u v : CubeSyndrome t}
    (h : hammingIncludes u v) : hammingIncludes v u := by
  unfold hammingIncludes at *
  tauto

theorem hammingIncludes_touches_mark {t : ℕ} {u v : CubeSyndrome t}
    (h : hammingIncludes u v) : markedSyndrome u ∨ markedSyndrome v := by
  rcases h with hu | hv | hu | hv
  · exact Or.inl (by simp [hu, markedSyndrome])
  · exact Or.inr (by simp [hv, markedSyndrome])
  · exact Or.inr hu.2.1
  · exact Or.inl hv.2.1

theorem hammingIncludes_marked_edge {t : ℕ} {u v : CubeSyndrome t}
    (hu : markedSyndrome u) (hv : markedSyndrome v)
    (h : hammingIncludes u v) : u = 0 ∨ v = 0 := by
  unfold hammingIncludes at h
  tauto

theorem marked_low_injective {t : ℕ} {u v : CubeSyndrome t}
    (hu : markedSyndrome u) (hv : markedSyndrome v)
    (h : lowSyndrome u = lowSyndrome v) : u = v := by
  have hfirst : u.1 = v.1 := congrArg (fun p : ZMod 2 × ZMod 2 => p.1) h
  have hsecond : u.2.1 = v.2.1 := congrArg (fun p : ZMod 2 × ZMod 2 => p.2) h
  exact Prod.ext hfirst (Prod.ext hsecond (hu.trans hv.symm))

theorem lowSyndrome_add {t : ℕ} (u v : CubeSyndrome t) :
    lowSyndrome (u + v) = lowSyndrome u + lowSyndrome v := rfl

theorem marked_low_ne_zero {t : ℕ} {u : CubeSyndrome t}
    (hu : markedSyndrome u) (hne : u ≠ 0) : lowSyndrome u ≠ 0 := by
  intro hl
  apply hne
  exact marked_low_injective hu (show markedSyndrome (0 : CubeSyndrome t) from rfl) hl

theorem hammingIncludes_attachment {t : ℕ} {u v : CubeSyndrome t}
    (hu : ¬ markedSyndrome u) (hv : markedSyndrome v) (hv0 : v ≠ 0)
    (h : hammingIncludes u v) : chosenAttachment (lowSyndrome u) (lowSyndrome v) := by
  have hu0 : u ≠ 0 := fun he => hu (by simp [he, markedSyndrome])
  rcases h with h | h | h | h
  · exact (hu0 h).elim
  · exact (hv0 h).elim
  · exact h.2.2
  · exact (h.1 hv).elim

private theorem hamming_no_square_marked {t : ℕ} {a b c d : CubeSyndrome t}
    (ha : markedSyndrome a) (hdiag : a + c = b + d)
    (hac : a ≠ c) (hbd : b ≠ d) (hab : hammingIncludes a b)
    (hbc : hammingIncludes b c) (hcd : hammingIncludes c d) (hda : hammingIncludes d a) :
    False := by
  have hsum : d = b + a + c := by
    calc
      d = b + (b + d) := by rw [← add_assoc, syndrome_self_add, zero_add]
      _ = b + a + c := by rw [← hdiag, add_assoc]
  have htail : c.2.2 = b.2.2 + d.2.2 := by
    have he := congrArg (fun z : CubeSyndrome t => z.2.2) hdiag
    change a.2.2 + c.2.2 = b.2.2 + d.2.2 at he
    simpa [show a.2.2 = 0 from ha] using he
  have hmarks (hb : markedSyndrome b) (hc : markedSyndrome c) (hd : markedSyndrome d) :
      False := by
    have h₀ := hammingIncludes_marked_edge ha hb hab
    have h₁ := hammingIncludes_marked_edge hb hc hbc
    have h₂ := hammingIncludes_marked_edge hc hd hcd
    have h₃ := hammingIncludes_marked_edge hd ha hda
    rcases h₀ with ha0 | hb0
    · have hc0 : c ≠ 0 := fun he => hac (ha0.trans he.symm)
      exact hbd ((h₁.resolve_right hc0).trans (h₂.resolve_left hc0).symm)
    · have hd0 : d ≠ 0 := fun he => hbd (hb0.trans he.symm)
      exact hac ((h₃.resolve_left hd0).trans (h₂.resolve_right hd0).symm)
  by_cases hb : markedSyndrome b
  · have heq : c.2.2 = d.2.2 := by simpa [show b.2.2 = 0 from hb] using htail
    rcases hammingIncludes_touches_mark hcd with hc | hd
    · exact hmarks hb hc (heq.symm.trans hc)
    · exact hmarks hb (heq.trans hd) hd
  by_cases hd : markedSyndrome d
  · have heq : c.2.2 = b.2.2 := by simpa [show d.2.2 = 0 from hd] using htail
    exact hb (heq.symm.trans ((hammingIncludes_touches_mark hbc).resolve_left hb))
  have hc : markedSyndrome c := (hammingIncludes_touches_mark hbc).resolve_left hb
  by_cases ha0 : a = 0
  · have hc0 : c ≠ 0 := fun he => hac (ha0.trans he.symm)
    have h₁ := hammingIncludes_attachment hb hc hc0 hbc
    have h₂ := hammingIncludes_attachment hd hc hc0 (hammingIncludes_symm hcd)
    have heq : lowSyndrome d = lowSyndrome b + lowSyndrome c := by
      rw [hsum, ha0, add_zero, lowSyndrome_add]
    rw [heq] at h₂
    exact (choice_toggle (marked_low_ne_zero hc hc0)).mp h₁ h₂
  by_cases hc0 : c = 0
  · have h₁ := hammingIncludes_attachment hb ha ha0 (hammingIncludes_symm hab)
    have h₂ := hammingIncludes_attachment hd ha ha0 hda
    have heq : lowSyndrome d = lowSyndrome b + lowSyndrome a := by
      rw [hsum, hc0, add_zero, lowSyndrome_add]
    rw [heq] at h₂
    exact (choice_toggle (marked_low_ne_zero ha ha0)).mp h₁ h₂
  · have h₁ := hammingIncludes_attachment hb ha ha0 (hammingIncludes_symm hab)
    have h₂ := hammingIncludes_attachment hb hc hc0 hbc
    have h₃ := hammingIncludes_attachment hd ha ha0 hda
    have h₄ := hammingIncludes_attachment hd hc hc0 (hammingIncludes_symm hcd)
    rw [hsum, lowSyndrome_add, lowSyndrome_add] at h₃ h₄
    exact choice_two_targets (fun he => hac (marked_low_injective ha hc he)) ⟨h₁, h₂, h₃, h₄⟩

theorem hamming_no_square {t : ℕ} {a b c d : CubeSyndrome t}
    (hdiag : a + c = b + d) (hac : a ≠ c) (hbd : b ≠ d)
    (hab : hammingIncludes a b) (hbc : hammingIncludes b c)
    (hcd : hammingIncludes c d) (hda : hammingIncludes d a) : False := by
  rcases hammingIncludes_touches_mark hab with ha | hb
  · exact hamming_no_square_marked ha hdiag hac hbd hab hbc hcd hda
  · have heq : b + d = c + a := hdiag.symm.trans (add_comm _ _)
    exact hamming_no_square_marked hb heq hbd hac.symm hbc hcd hda hab

theorem hamming_outside_has_mark {t : ℕ} (u : CubeSyndrome t)
    (hu : ¬ markedSyndrome u) (nonzero : Bool) :
    ∃ v, markedSyndrome v ∧ (v ≠ 0 ↔ nonzero = true) ∧ hammingIncludes u v := by
  cases nonzero
  · exact ⟨0, rfl, by simp, Or.inr (Or.inl rfl)⟩
  · obtain ⟨q, hq, hchosen⟩ := choice_nonempty (lowSyndrome u)
    let v : CubeSyndrome t := (q.1, q.2, 0)
    have hv : markedSyndrome v := rfl
    have hv0 : v ≠ 0 := fun he => hq (congrArg lowSyndrome he)
    exact ⟨v, hv, by simp [hv0], Or.inr (Or.inr (Or.inl ⟨hu, hv, hchosen⟩))⟩

theorem hamming_opposite_mark {t : ℕ} (u : CubeSyndrome t) :
    ∃ v, markedSyndrome v ∧ (v = 0 ↔ u ≠ 0) ∧ hammingIncludes u v := by
  by_cases h0 : u = 0
  · let v : CubeSyndrome t := (1, 0, 0)
    have hv0 : v ≠ 0 := by
      intro he
      have h : (1 : ZMod 2) = 0 := congrArg Prod.fst he
      exact one_ne_zero h
    exact ⟨v, rfl, by simp [hv0, h0], Or.inl h0⟩
  · exact ⟨0, rfl, by simp [h0], Or.inr (Or.inl rfl)⟩

theorem hamming_close_mark_edge {t : ℕ} {u q : CubeSyndrome t}
    (hu : ¬ markedSyndrome u) (hq : markedSyndrome q)
    (h : ¬ hammingIncludes u q) :
    hammingIncludes u 0 ∧ hammingIncludes 0 (u + q) ∧ hammingIncludes (u + q) q := by
  have hq0 : q ≠ 0 := fun he => h (Or.inr (Or.inl he))
  have hsum : ¬ markedSyndrome (u + q) := by
    intro hmark
    apply hu
    change u.2.2 + q.2.2 = 0 at hmark
    change q.2.2 = 0 at hq
    simpa [hq, markedSyndrome] using hmark
  refine ⟨Or.inr (Or.inl rfl), Or.inl rfl, Or.inr (Or.inr (Or.inl ⟨hsum, hq, ?_⟩))⟩
  rw [lowSyndrome_add]
  by_contra hmiss
  have hchosen := (choice_toggle (marked_low_ne_zero hq hq0)).mpr hmiss
  exact h (Or.inr (Or.inr (Or.inl ⟨hu, hq, hchosen⟩)))
