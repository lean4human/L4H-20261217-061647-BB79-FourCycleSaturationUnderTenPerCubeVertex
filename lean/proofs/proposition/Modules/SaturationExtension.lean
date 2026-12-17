import Target
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

theorem budgetedSaturation {α : Type} [DecidableEq α] (E : Finset α)
    (C : Finset (Finset α)) (F R : Finset α)
    (hF : F ⊆ E) (hfree : ∀ c ∈ C, ¬ c ⊆ F)
    (hblock : ∀ e ∈ E, e ∉ F → e ∉ R → ∃ c ∈ C, c ⊆ insert e F) :
    ∃ G, sat600 E C G ∧ F ⊆ G ∧ G.card ≤ (F ∪ R).card := by
  let candidates := (E ∩ (F ∪ R)).powerset.filter fun G =>
    F ⊆ G ∧ ∀ c ∈ C, ¬ c ⊆ G
  have hmem (G : Finset α) :
      G ∈ candidates ↔ G ⊆ E ∩ (F ∪ R) ∧ F ⊆ G ∧ ∀ c ∈ C, ¬ c ⊆ G := by
    simp [candidates]
  have hFmem : F ∈ candidates :=
    (hmem F).mpr ⟨Finset.subset_inter hF Finset.subset_union_left, Finset.Subset.rfl, hfree⟩
  obtain ⟨G, hG, hmax⟩ := Finset.exists_max_image candidates Finset.card ⟨F, hFmem⟩
  obtain ⟨hGE, hFG, hGfree⟩ := (hmem G).mp hG
  refine ⟨G, ⟨hGE.trans Finset.inter_subset_left, hGfree, ?_⟩, hFG,
    Finset.card_le_card (hGE.trans Finset.inter_subset_right)⟩
  intro e he hne
  have hnF : e ∉ F := fun h => hne (hFG h)
  by_cases hR : e ∈ R
  · by_contra! hfail
    have hE : e ∈ E ∩ (F ∪ R) :=
      Finset.mem_inter.mpr ⟨he, Finset.mem_union_right F hR⟩
    have hnew : insert e G ∈ candidates := (hmem _).mpr
      ⟨Finset.insert_subset_iff.mpr ⟨hE, hGE⟩,
        hFG.trans (Finset.subset_insert _ _), hfail⟩
    have hcard := hmax (insert e G) hnew
    rw [Finset.card_insert_of_notMem hne] at hcard
    omega
  · obtain ⟨c, hc, hsub⟩ := hblock e he hnF hR
    exact ⟨c, hc, hsub.trans (Finset.insert_subset_insert e hFG)⟩
