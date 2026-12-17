import CubeCompletion
import CubeEdges

def cubeCoordinates {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d)
    (x : ProductVertex a b r) : V600 d := fun i => x (e.symm i)

theorem cubeCoordinates_injective {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d) :
    Function.Injective (cubeCoordinates e) := by
  intro x y h
  funext i
  simpa [cubeCoordinates] using congrFun h (e i)

theorem cubeCoordinates_surjective {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d) :
    Function.Surjective (cubeCoordinates e) := by
  intro x
  exact ⟨fun j => x (e j), by funext i; simp [cubeCoordinates]⟩

theorem cubeCoordinates_flip {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d)
    (x : ProductVertex a b r) (i : ProductDirection a b r) :
    cubeCoordinates e (productFlip x i) = cubeFlip (cubeCoordinates e x) (e i) := by
  funext j
  by_cases h : j = e i
  · subst j
    simp [cubeCoordinates]
  · have hi : e.symm j ≠ i := by
      intro he
      exact h (by simpa using congrArg e he)
    change productFlip x i (e.symm j) = cubeFlip (cubeCoordinates e x) (e i) j
    rw [productFlip_other _ hi, cubeFlip_other _ _ _ h]
    rfl

def productEdge {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d)
    (x : ProductVertex a b r) (i : ProductDirection a b r) : Finset (V600 d) :=
  {cubeCoordinates e x, cubeCoordinates e (productFlip x i)}

theorem productEdge_mem_cube {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d)
    (x : ProductVertex a b r) (i : ProductDirection a b r) :
    productEdge e x i ∈ cube600 d := by
  exact (cube_mem_edge_iff _).mpr ⟨cubeCoordinates e x, e i, by
    rw [productEdge, cubeCoordinates_flip]⟩

theorem productEdge_injective_direction {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d)
    {x y : ProductVertex a b r} {i j : ProductDirection a b r}
    (he : productEdge e x i = productEdge e y j) : i = j := by
  unfold productEdge at he
  rw [cubeCoordinates_flip, cubeCoordinates_flip] at he
  exact e.injective (cubeEdge_direction_unique he)

theorem productEdge_endpoint {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d)
    {x y : ProductVertex a b r} {i : ProductDirection a b r}
    (h : productEdge e x i = productEdge e y i) :
    x = y ∨ x = productFlip y i := by
  have hmem : cubeCoordinates e x ∈ productEdge e y i := by
    rw [← h]
    simp [productEdge]
  have hor : cubeCoordinates e x = cubeCoordinates e y ∨
      cubeCoordinates e x = cubeCoordinates e (productFlip y i) := by simpa [productEdge] using hmem
  exact hor.imp (fun h => cubeCoordinates_injective e h) (fun h => cubeCoordinates_injective e h)

theorem productEdge_reverse {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d)
    (x : ProductVertex a b r) (i : ProductDirection a b r) :
    productEdge e (productFlip x i) i = productEdge e x i := by
  unfold productEdge
  rw [productFlip_twice, Finset.pair_comm]

theorem productEdge_cover {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d)
    (E : Finset (V600 d)) (hE : E ∈ cube600 d) :
    ∃ x i, E = productEdge e x i := by
  obtain ⟨y, j, rfl⟩ := (cube_mem_edge_iff E).mp hE
  obtain ⟨x, rfl⟩ := cubeCoordinates_surjective e y
  refine ⟨x, e.symm j, ?_⟩
  simp [productEdge, cubeCoordinates_flip]

noncomputable def productEdgeFinset {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d)
    (p : ProductVertex a b r → ProductDirection a b r → Prop) : G600 d := by
  classical
  exact (Finset.univ.filter fun t : ProductVertex a b r × ProductDirection a b r =>
    p t.1 t.2).image fun t => productEdge e t.1 t.2

theorem productEdgeFinset_mem {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d)
    (p : ProductVertex a b r → ProductDirection a b r → Prop)
    (rev : ∀ x i, p (productFlip x i) i ↔ p x i)
    (x : ProductVertex a b r) (i : ProductDirection a b r) :
    productEdge e x i ∈ productEdgeFinset e p ↔ p x i := by
  unfold productEdgeFinset
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨y, j, hp, he⟩
    have hi : j = i := productEdge_injective_direction e he
    subst j
    rcases productEdge_endpoint e he with rfl | h
    · exact hp
    · rw [h] at hp
      exact (rev _ _).mp hp
  · exact fun hp => ⟨x, i, hp, rfl⟩

theorem productEdgeFinset_subset {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d)
    (p : ProductVertex a b r → ProductDirection a b r → Prop) :
    productEdgeFinset e p ⊆ cube600 d := by
  intro E hE
  obtain ⟨⟨x, i⟩, _, rfl⟩ := Finset.mem_image.mp hE
  exact productEdge_mem_cube e x i

theorem productEdge_cubeSquare {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d)
    (x : ProductVertex a b r) {i j : ProductDirection a b r} (hne : i ≠ j) :
    cubeSquare (cubeCoordinates e x) (e i) (e j) =
    {productEdge e x i, productEdge e (productFlip x i) j,
      productEdge e (productFlip x j) i, productEdge e x j} := by
  let a₁ := cubeCoordinates e (productFlip x i)
  let a₂ := cubeCoordinates e (productFlip x j)
  let a₃ := cubeCoordinates e (productFlip (productFlip x i) j)
  have h₁ : a₁ = cubeFlip (cubeCoordinates e x) (e i) := cubeCoordinates_flip e x i
  have h₂ : a₂ = cubeFlip (cubeCoordinates e x) (e j) := cubeCoordinates_flip e x j
  have h₃ : a₃ = cubeFlip a₁ (e j) := cubeCoordinates_flip e _ j
  have hc := congrArg (cubeCoordinates e) (productFlip_comm x hne)
  dsimp only [cubeSquare, productEdge]
  rw [← h₁, ← h₂, ← h₃, ← hc]
  rw [Finset.pair_comm a₃ a₂, Finset.pair_comm a₂ (cubeCoordinates e x)]

theorem saturation_from_product {a b r d : ℕ} (e : ProductDirection a b r ≃ Fin d)
    (hbudget : (productEdgeFinset e productSeed ∪ productEdgeFinset e productReserve).card
      < 10 * 2 ^ d) :
    ∃ F, sat600 (cube600 d) (cycles600 d 4) F ∧ F.card < 10 * 2 ^ d := by
  let F := productEdgeFinset e productSeed
  let R := productEdgeFinset e productReserve
  have hF : F ⊆ cube600 d := productEdgeFinset_subset e _
  have ff (x : ProductVertex a b r) (i : ProductDirection a b r) :
      productEdge e x i ∈ F ↔ productSeed x i :=
    productEdgeFinset_mem e _ productSeed_reverse x i
  have rr (x : ProductVertex a b r) (i : ProductDirection a b r) :
      productEdge e x i ∈ R ↔ productReserve x i :=
    productEdgeFinset_mem e _ productReserve_reverse x i
  have hfree : ∀ Q ∈ cycles600 d 4, ¬ Q ⊆ F := by
    intro Q hQ hsub
    obtain ⟨x, i, j, hij, rfl⟩ := cube_cycle_is_square Q hQ
    obtain ⟨u, rfl⟩ := cubeCoordinates_surjective e x
    let p := e.symm i
    let q := e.symm j
    have hne : p ≠ q := fun he => hij (e.symm.injective he)
    have hrw := productEdge_cubeSquare e u hne
    simp only [p, q, Equiv.apply_symm_apply] at hrw
    rw [hrw] at hsub
    exact productSeed_no_square u p q hne ((ff _ _).mp (hsub (by simp [p])))
      ((ff _ _).mp (hsub (by simp [q]))) ((ff _ _).mp (hsub (by simp [p, q])))
      ((ff _ _).mp (hsub (by simp [p, q])))
  have hblock : ∀ E ∈ cube600 d, E ∉ F → E ∉ R → ∃ Q ∈ cycles600 d 4, Q ⊆ insert E F := by
    intro E hE hFn hRn
    obtain ⟨x, i, rfl⟩ := productEdge_cover e E hE
    obtain ⟨j, hne, h₁, h₂, h₃⟩ := product_missing_closes x i
      (fun h => hFn ((ff _ _).mpr h)) (fun h => hRn ((rr _ _).mpr h))
    refine ⟨_, cubeSquare_mem_cycles (cubeCoordinates e x) (e i) (e j)
      (fun he => hne (e.injective he)), ?_⟩
    rw [productEdge_cubeSquare e x hne]
    intro Y hY
    simp only [Finset.mem_insert, Finset.mem_singleton] at hY
    rcases hY with rfl | rfl | rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem ((ff _ _).mpr h₂)
    · exact Finset.mem_insert_of_mem ((ff _ _).mpr h₃)
    · exact Finset.mem_insert_of_mem ((ff _ _).mpr h₁)
  obtain ⟨G, hG, _, hcard⟩ := budgetedSaturation (cube600 d) (cycles600 d 4) F R hF hfree hblock
  exact ⟨G, hG, hcard.trans_lt hbudget⟩
