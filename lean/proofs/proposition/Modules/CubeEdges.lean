import CubeGeometry
import SaturationExtension

def cubeLow {d : ℕ} (i : Fin d) : Finset (V600 d) :=
  Finset.univ.filter fun x => x i = false

def cubeDirection {d : ℕ} (i : Fin d) : G600 d :=
  (cubeLow i).image fun x => {x, cubeFlip x i}

theorem cubeLow_card {d : ℕ} (i : Fin d) :
    2 * (cubeLow i).card = 2 ^ d := by
  let top := Finset.univ.filter fun x : V600 d => x i ≠ false
  have htop : (cubeLow i).image (fun x => cubeFlip x i) = top := by
    ext x
    simp only [Finset.mem_image, cubeLow, top, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simp [hy]
    · intro hx
      refine ⟨cubeFlip x i, ?_, cubeFlip_flip _ _⟩
      cases hxi : x i <;> simp_all
  have hcard : top.card = (cubeLow i).card := by
    rw [← htop, Finset.card_image_of_injective]
    intro x y he
    simpa using congrArg (fun z => cubeFlip z i) he
  have hsum : (cubeLow i).card + top.card = (Finset.univ : Finset (V600 d)).card :=
    Finset.card_filter_add_card_filter_not _
  rw [hcard, Finset.card_univ, Fintype.card_pi] at hsum
  simpa [two_mul] using hsum

theorem cubeEdges_union {d : ℕ} :
    cube600 d = Finset.univ.biUnion (cubeDirection (d := d)) := by
  ext e
  rw [cube_mem_edge_iff]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and,
    cubeDirection, Finset.mem_image, cubeLow, Finset.mem_filter]
  constructor
  · rintro ⟨x, i, rfl⟩
    refine ⟨i, ?_⟩
    cases hi : x i
    · exact ⟨x, hi, rfl⟩
    · refine ⟨cubeFlip x i, by simp [hi], ?_⟩
      rw [cubeFlip_flip, Finset.pair_comm]
  · rintro ⟨i, x, _, rfl⟩
    exact ⟨x, i, rfl⟩

theorem cube_card_twice_le (d : ℕ) :
    2 * (cube600 d).card ≤ d * 2 ^ d := by
  rw [cubeEdges_union]
  calc
    2 * (Finset.univ.biUnion (cubeDirection (d := d))).card
        ≤ 2 * ∑ i : Fin d, (cubeDirection i).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ i : Fin d, 2 * (cubeDirection i).card := Finset.mul_sum ..
    _ ≤ ∑ _i : Fin d, 2 ^ d := by
      apply Finset.sum_le_sum
      intro i _
      rw [← cubeLow_card i]
      exact Nat.mul_le_mul_left _ Finset.card_image_le
    _ = d * 2 ^ d := by simp

theorem cube_saturation_of_dimension_lt_twenty {d : ℕ} (hd : d < 20) :
    ∃ F, sat600 (cube600 d) (cycles600 d 4) F ∧ F.card < 10 * 2 ^ d := by
  have hnonempty (Q : G600 d) (hQ : Q ∈ cycles600 d 4) : Q.Nonempty := by
    obtain ⟨x, i, j, _, rfl⟩ := cube_cycle_is_square Q hQ
    exact ⟨{x, cubeFlip x i}, by simp [cubeSquare]⟩
  obtain ⟨F, hF, _, hcard⟩ := budgetedSaturation (cube600 d) (cycles600 d 4) ∅ (cube600 d)
    (Finset.empty_subset _) (fun Q hQ => by
      obtain ⟨e, he⟩ := hnonempty Q hQ
      exact fun hs => Finset.notMem_empty e (hs he))
    (fun e he _ hR => (hR he).elim)
  rw [Finset.empty_union] at hcard
  refine ⟨F, hF, ?_⟩
  have hstrict : d * 2 ^ d < 20 * 2 ^ d := Nat.mul_lt_mul_of_pos_right hd (by positivity)
  have hcube := cube_card_twice_le d
  omega

def cubeFaceRoots {d : ℕ} (i j : Fin d) : Finset (V600 d) :=
  (cubeLow i).filter fun x => x j = false

theorem cubeFaceRoots_card {d : ℕ} (i j : Fin d) (hij : i ≠ j) :
    4 * (cubeFaceRoots i j).card = 2 ^ d := by
  let top := (cubeLow i).filter fun x => x j ≠ false
  have htop : (cubeFaceRoots i j).image (fun x => cubeFlip x j) = top := by
    ext x
    simp only [Finset.mem_image, cubeFaceRoots, top, cubeLow, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, ⟨hy, hyj⟩, rfl⟩
      simp [hy, hyj, hij]
    · rintro ⟨hx, hxj⟩
      refine ⟨cubeFlip x j, ⟨by simpa [hij] using hx, ?_⟩, cubeFlip_flip _ _⟩
      cases hxi : x j <;> simp_all
  have hcard : top.card = (cubeFaceRoots i j).card := by
    rw [← htop, Finset.card_image_of_injective]
    intro x y he
    simpa using congrArg (fun z => cubeFlip z j) he
  have hsum : (cubeFaceRoots i j).card + top.card = (cubeLow i).card :=
    Finset.card_filter_add_card_filter_not _
  rw [hcard] at hsum
  have hlow := cubeLow_card i
  omega

theorem cubeEdge_direction_unique {d : ℕ} {x y : V600 d} {i j : Fin d}
    (he : ({x, cubeFlip x i} : Finset (V600 d)) = {y, cubeFlip y j}) : i = j := by
  have hx : x = y ∨ x = cubeFlip y j := by
    have hxMem : x ∈ ({y, cubeFlip y j} : Finset (V600 d)) := by rw [← he]; simp
    simpa using hxMem
  have hx' : cubeFlip x i = y ∨ cubeFlip x i = cubeFlip y j := by
    have hxMem : cubeFlip x i ∈ ({y, cubeFlip y j} : Finset (V600 d)) := by rw [← he]; simp
    simpa using hxMem
  rcases hx with rfl | h <;> rcases hx' with h' | h'
  · exact (cubeFlip_ne x i h'.symm).elim
  · exact cubeFlip_injective_direction x h'
  · have hxy : cubeFlip x j = y := by
      simpa using congrArg (fun z => cubeFlip z j) h
    exact cubeFlip_injective_direction x (h'.trans hxy.symm)
  · exact (cubeFlip_ne x i (h.trans h'.symm)).elim

def cubeResetFace {d : ℕ} (i j : Fin d) (x : V600 d) : V600 d :=
  fun k => if k = i ∨ k = j then false else x k

theorem cubeResetFace_flip_left {d : ℕ} (i j : Fin d) (x : V600 d) :
    cubeResetFace i j (cubeFlip x i) = cubeResetFace i j x := by
  funext k
  by_cases h : k = i ∨ k = j
  · simp [cubeResetFace, h]
  · have hk : k ≠ i := fun he => h (Or.inl he)
    simp [cubeResetFace, hk]

theorem cubeResetFace_flip_right {d : ℕ} (i j : Fin d) (x : V600 d) :
    cubeResetFace i j (cubeFlip x j) = cubeResetFace i j x := by
  funext k
  by_cases h : k = i ∨ k = j
  · simp [cubeResetFace, h]
  · have hk : k ≠ j := fun he => h (Or.inr he)
    simp [cubeResetFace, hk]

theorem cubeResetFace_root {d : ℕ} {i j : Fin d} {x : V600 d}
    (hx : x ∈ cubeFaceRoots i j) : cubeResetFace i j x = x := by
  have hx' : x i = false ∧ x j = false := by simpa [cubeFaceRoots, cubeLow] using hx
  funext k
  by_cases h : k = i ∨ k = j
  · rcases h with rfl | rfl <;> simp [cubeResetFace, hx'.1, hx'.2]
  · simp [cubeResetFace, h]

theorem cubeSquare_vertex {d : ℕ} (x v : V600 d) (i j : Fin d)
    (e : Finset (V600 d)) (he : e ∈ cubeSquare x i j) (hv : v ∈ e) :
    cubeResetFace i j v = cubeResetFace i j x := by
  simp only [cubeSquare, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv <;>
    rcases hv with rfl | rfl <;>
    simp [cubeResetFace_flip_left, cubeResetFace_flip_right]

theorem cubeSquare_edge_direction {d : ℕ} (x : V600 d) (i j : Fin d)
    (hij : i ≠ j) (e : Finset (V600 d)) (he : e ∈ cubeSquare x i j) :
    (∃ y, e = {y, cubeFlip y i}) ∨ (∃ y, e = {y, cubeFlip y j}) := by
  simp only [cubeSquare, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr ⟨cubeFlip x i, rfl⟩
  · exact Or.inl ⟨cubeFlip x j, by rw [cubeFlip_comm x i j hij, Finset.pair_comm]⟩
  · exact Or.inr ⟨x, Finset.pair_comm _ _⟩

theorem missingEdges_pack {d : ℕ} (hd : 6 ≤ d) (F : G600 d)
    (hfree : ∀ Q ∈ cycles600 d 4, ¬ Q ⊆ F) :
    3 * 2 ^ d ≤ 4 * (cube600 d \ F).card := by
  classical
  let lo (t : Fin 3) : Fin d := ⟨2 * t.val, by omega⟩
  let hi (t : Fin 3) : Fin d := ⟨2 * t.val + 1, by omega⟩
  have hpair (t : Fin 3) : lo t ≠ hi t := by
    intro he
    have hh := congrArg Fin.val he
    dsimp [lo, hi] at hh
    omega
  let roots := (Finset.univ : Finset (Fin 3)).sigma fun t => cubeFaceRoots (lo t) (hi t)
  have ex (p : (t : Fin 3) × V600 d) :
      ∃ e, e ∈ cube600 d \ F ∧ e ∈ cubeSquare p.2 (lo p.1) (hi p.1) := by
    let Q := cubeSquare p.2 (lo p.1) (hi p.1)
    have hQ : Q ∈ cycles600 d 4 := cubeSquare_mem_cycles _ _ _ (hpair _)
    have hsub : Q ⊆ cube600 d := by
      intro e he
      rcases cubeSquare_edge_direction _ _ _ (hpair _) _ he with he' | he'
      · obtain ⟨x, hx⟩ := he'
        exact (cube_mem_edge_iff e).mpr ⟨x, _, hx⟩
      · obtain ⟨x, hx⟩ := he'
        exact (cube_mem_edge_iff e).mpr ⟨x, _, hx⟩
    obtain ⟨e, he, hne⟩ := Finset.not_subset.mp (hfree Q hQ)
    exact ⟨e, Finset.mem_sdiff.mpr ⟨hsub he, hne⟩, he⟩
  choose selectEdge hselect hface using ex
  have hinj : Set.InjOn selectEdge (roots : Set ((t : Fin 3) × V600 d)) := by
    intro p hp q hq heq
    have hp' : p.2 ∈ cubeFaceRoots (lo p.1) (hi p.1) := (Finset.mem_sigma.mp hp).2
    have hq' : q.2 ∈ cubeFaceRoots (lo q.1) (hi q.1) := (Finset.mem_sigma.mp hq).2
    have hpedge := hface p
    have hqedge := hface q
    have hfirst : p.1 = q.1 := by
      rcases cubeSquare_edge_direction _ _ _ (hpair p.1) _ hpedge with ⟨x, hx⟩ | ⟨x, hx⟩ <;>
        rcases cubeSquare_edge_direction _ _ _ (hpair q.1) _ hqedge with ⟨y, hy⟩ | ⟨y, hy⟩
      all_goals
        have hdirection := cubeEdge_direction_unique (hx.symm.trans (heq.trans hy))
        have hval := congrArg Fin.val hdirection
        apply Fin.ext
        dsimp [lo, hi] at hval
        omega
    obtain ⟨v, hv⟩ : (selectEdge p).Nonempty := by
      obtain ⟨x, _, hx⟩ := (cube_mem_edge_iff (selectEdge p)).mp (Finset.mem_sdiff.mp (hselect p)).1
      exact ⟨x, by simp [hx]⟩
    have hvq : v ∈ selectEdge q := heq ▸ hv
    have hvp := cubeSquare_vertex p.2 v _ _ _ hpedge hv
    have hvq' := cubeSquare_vertex q.2 v _ _ _ hqedge hvq
    rw [cubeResetFace_root hp'] at hvp
    rw [cubeResetFace_root hq', ← hfirst] at hvq'
    have hsecond := hvp.symm.trans hvq'
    cases p
    cases q
    cases hfirst
    cases hsecond
    rfl
  have hle : roots.card ≤ (cube600 d \ F).card :=
    Finset.card_le_card_of_injOn selectEdge (fun p _ => hselect p) hinj
  have hcard : 4 * roots.card = 3 * 2 ^ d := by
    simp only [roots, Finset.card_sigma, Finset.mul_sum]
    simp [cubeFaceRoots_card, hpair]
  omega

theorem cube_saturation_of_dimension_le_twentyone {d : ℕ} (hd : d ≤ 21) :
    ∃ F, sat600 (cube600 d) (cycles600 d 4) F ∧ F.card < 10 * 2 ^ d := by
  by_cases hlt : d < 20
  · exact cube_saturation_of_dimension_lt_twenty hlt
  have hnonempty (Q : G600 d) (hQ : Q ∈ cycles600 d 4) : Q.Nonempty := by
    obtain ⟨x, i, j, _, rfl⟩ := cube_cycle_is_square Q hQ
    exact ⟨{x, cubeFlip x i}, by simp [cubeSquare]⟩
  obtain ⟨F, hF, _, _⟩ := budgetedSaturation (cube600 d) (cycles600 d 4) ∅ (cube600 d)
    (Finset.empty_subset _) (fun Q hQ => by
      obtain ⟨e, he⟩ := hnonempty Q hQ
      exact fun hs => Finset.notMem_empty e (hs he))
    (fun e he _ hR => (hR he).elim)
  have hpack := missingEdges_pack (by omega) F hF.2.1
  have hcard := Finset.card_sdiff_add_card_eq_card hF.1
  have hcube := (cube_card_twice_le d).trans (Nat.mul_le_mul_right _ hd)
  have hpos : 0 < 2 ^ d := by positivity
  refine ⟨F, hF, by omega⟩
