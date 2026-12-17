import Target
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

def cubeFlip {d : ℕ} (x : V600 d) (i : Fin d) : V600 d :=
  Function.update x i (!x i)

@[simp] theorem cubeFlip_self {d : ℕ} (x : V600 d) (i : Fin d) :
    cubeFlip x i i = !x i := by
  simp [cubeFlip]

@[simp] theorem cubeFlip_other {d : ℕ} (x : V600 d) (i j : Fin d) (h : j ≠ i) :
    cubeFlip x i j = x j := by
  simp [cubeFlip, h]

@[simp] theorem cubeFlip_flip {d : ℕ} (x : V600 d) (i : Fin d) :
    cubeFlip (cubeFlip x i) i = x := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

theorem cubeFlip_comm {d : ℕ} (x : V600 d) (i j : Fin d) (h : i ≠ j) :
    cubeFlip (cubeFlip x i) j = cubeFlip (cubeFlip x j) i := by
  funext k
  by_cases hi : k = i
  · subst k
    simp [h]
  · by_cases hj : k = j
    · subst k
      simp [hi]
    · simp [hi, hj]

theorem cubeFlip_ne {d : ℕ} (x : V600 d) (i : Fin d) : x ≠ cubeFlip x i := by
  intro h
  have hi := congrFun h i
  simp at hi

theorem cubeFlip_injective_direction {d : ℕ} (x : V600 d) :
    Function.Injective (cubeFlip x) := by
  intro i j hij
  by_contra h
  have hi := congrFun hij i
  simp [h] at hi

theorem cubeDiff_one_iff {d : ℕ} (x y : V600 d) :
    (Finset.univ.filter fun i => x i ≠ y i).card = 1 ↔ ∃ i, y = cubeFlip x i := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
    have hi_diff : x i ≠ y i := by
      have hm : i ∈ (Finset.univ.filter fun j => x j ≠ y j) := by simp [hi]
      simpa using hm
    refine ⟨i, funext fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      simp only [cubeFlip_self]
      cases hx : x i <;> cases hy : y i <;> simp_all
    · have h : x j = y j := by
        by_contra! hne
        have hm : j ∈ (Finset.univ.filter fun k => x k ≠ y k) := by simp [hne]
        exact hj (Finset.mem_singleton.mp (hi ▸ hm))
      simpa [hj] using h.symm
  · rintro ⟨i, rfl⟩
    have h : (Finset.univ.filter fun j => x j ≠ cubeFlip x i j) = {i} := by
      ext j
      by_cases hj : j = i
      · subst j
        simp
      · simp [hj]
    rw [h, Finset.card_singleton]

theorem cube_mem_edge_iff {d : ℕ} (e : Finset (V600 d)) :
    e ∈ cube600 d ↔ ∃ x i, e = {x, cubeFlip x i} := by
  simp only [cube600, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_filter, cubeDiff_one_iff]
  constructor
  · rintro ⟨x, y, ⟨i, rfl⟩, rfl⟩
    exact ⟨x, i, rfl⟩
  · rintro ⟨x, i, rfl⟩
    exact ⟨x, _, ⟨i, rfl⟩, rfl⟩

theorem cube_pair_mem_iff {d : ℕ} (x y : V600 d) :
    {x, y} ∈ cube600 d ↔ ∃ i, y = cubeFlip x i := by
  rw [cube_mem_edge_iff]
  constructor
  · rintro ⟨a, i, h⟩
    have hx : x = a ∨ x = cubeFlip a i := by
      have hm : x ∈ ({x, y} : Finset (V600 d)) := by simp
      rw [h] at hm
      simpa using hm
    have hy : y = a ∨ y = cubeFlip a i := by
      have hm : y ∈ ({x, y} : Finset (V600 d)) := by simp
      rw [h] at hm
      simpa using hm
    have hxy : x ≠ y := by
      intro he
      subst y
      have ha : a = x := by
        have hm : a ∈ ({a, cubeFlip a i} : Finset (V600 d)) := by simp
        rw [← h] at hm
        simpa using hm
      have hb : cubeFlip a i = x := by
        have hm : cubeFlip a i ∈ ({a, cubeFlip a i} : Finset (V600 d)) := by simp
        rw [← h] at hm
        simpa using hm
      exact cubeFlip_ne a i (ha.trans hb.symm)
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact (hxy (hx.trans hy.symm)).elim
    · exact ⟨i, by simpa [hx] using hy⟩
    · exact ⟨i, by simpa [hx] using hy⟩
    · exact (hxy (hx.trans hy.symm)).elim
  · rintro ⟨i, rfl⟩
    exact ⟨x, i, rfl⟩

theorem cubeFlip_flip_ne {d : ℕ} (x : V600 d) (i j : Fin d) (h : i ≠ j) :
    x ≠ cubeFlip (cubeFlip x i) j := by
  intro he
  have hi := congrFun he i
  simp [h] at hi

theorem cube_common_neighbor {d : ℕ} (x z : V600 d) (i j : Fin d) (h : i ≠ j)
    (hneq : z ≠ x)
    (hi : {cubeFlip x i, z} ∈ cube600 d) (hj : {cubeFlip x j, z} ∈ cube600 d) :
    z = cubeFlip (cubeFlip x i) j := by
  obtain ⟨a, ha⟩ := (cube_pair_mem_iff _ _).mp hi
  obtain ⟨b, hb⟩ := (cube_pair_mem_iff _ _).mp hj
  have hb_ne : j ≠ b := by
    intro he
    subst b
    exact hneq (by simpa using hb)
  have he := congrFun (ha.symm.trans hb) j
  by_cases hja : j = a
  · simpa [hja] using ha
  · simp [hja, h.symm, hb_ne] at he

def cubeSquare {d : ℕ} (x : V600 d) (i j : Fin d) : G600 d :=
  let a := cubeFlip x i
  let b := cubeFlip x j
  let z := cubeFlip a j
  {{x, a}, {a, z}, {z, b}, {b, x}}

theorem cube_cycle_is_square {d : ℕ} (Q : G600 d) (hQ : Q ∈ cycles600 d 4) :
    ∃ x i j, i ≠ j ∧ Q = cubeSquare x i j := by
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hQ
  obtain ⟨_, hfi, hsub⟩ := Finset.mem_filter.mp hf
  have hEdge (k : Fin 4) : {f k, f (next600 k)} ∈ cube600 d :=
    hsub (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  have h01 : {f 0, f 1} ∈ cube600 d := hEdge 0
  have h12 : {f 1, f 2} ∈ cube600 d := hEdge 1
  have h32 : {f 3, f 2} ∈ cube600 d := by
    rw [Finset.pair_comm]
    exact hEdge 2
  have h03 : {f 0, f 3} ∈ cube600 d := by
    rw [Finset.pair_comm]
    exact hEdge 3
  obtain ⟨i, hi⟩ := (cube_pair_mem_iff _ _).mp h01
  obtain ⟨j, hj⟩ := (cube_pair_mem_iff _ _).mp h03
  have hij : i ≠ j := by
    intro he
    subst j
    exact (by decide : (1 : Fin 4) ≠ 3) (hfi _ _ (hi.trans hj.symm))
  have hf20 : f 2 ≠ f 0 := fun he => (by decide : (2 : Fin 4) ≠ 0) (hfi _ _ he)
  have hz := cube_common_neighbor (f 0) (f 2) i j hij hf20
    (hi ▸ h12) (hj ▸ h32)
  refine ⟨f 0, i, j, hij, ?_⟩
  ext e
  simp only [circ600, Finset.mem_image, Finset.mem_univ, true_and, cubeSquare,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨k, hk⟩
    fin_cases k
    · left
      rw [← hi]
      exact hk.symm
    · right; left
      rw [← hz, ← hi]
      exact hk.symm
    · right; right; left
      rw [← hz, ← hj]
      exact hk.symm
    · right; right; right
      rw [← hj]
      exact hk.symm
  · rintro (he | he | he | he)
    · refine ⟨0, ?_⟩
      change {f 0, f 1} = e
      rw [hi, he]
    · refine ⟨1, ?_⟩
      change {f 1, f 2} = e
      rw [hi, hz, he]
    · refine ⟨2, ?_⟩
      change {f 2, f 3} = e
      rw [hz, hj, he]
    · refine ⟨3, ?_⟩
      change {f 3, f 0} = e
      rw [hj, he]

theorem cubeSquare_mem_cycles {d : ℕ} (x : V600 d) (i j : Fin d) (hij : i ≠ j) :
    cubeSquare x i j ∈ cycles600 d 4 := by
  let a := cubeFlip x i
  let b := cubeFlip x j
  let z := cubeFlip a j
  let f : Fin 4 → V600 d := ![x, a, z, b]
  have hx_a : x ≠ a := cubeFlip_ne x i
  have hx_b : x ≠ b := cubeFlip_ne x j
  have hx_z : x ≠ z := cubeFlip_flip_ne x i j hij
  have ha_b : a ≠ b := fun he => hij (cubeFlip_injective_direction x he)
  have ha_z : a ≠ z := cubeFlip_ne a j
  have hz_b : z ≠ b := by
    rw [show z = cubeFlip b i from cubeFlip_comm x i j hij]
    exact (cubeFlip_ne b i).symm
  have h01 : {x, a} ∈ cube600 d := (cube_pair_mem_iff _ _).mpr ⟨i, rfl⟩
  have h12 : {a, z} ∈ cube600 d := (cube_pair_mem_iff _ _).mpr ⟨j, rfl⟩
  have h23 : {z, b} ∈ cube600 d := by
    rw [Finset.pair_comm]
    exact (cube_pair_mem_iff _ _).mpr ⟨i, cubeFlip_comm x i j hij⟩
  have h30 : {b, x} ∈ cube600 d := by
    rw [Finset.pair_comm]
    exact (cube_pair_mem_iff _ _).mpr ⟨j, rfl⟩
  refine Finset.mem_image.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
  · intro k l hkl
    fin_cases k <;> fin_cases l <;>
      simp [f, hx_a, hx_a.symm, hx_b, hx_b.symm, hx_z, hx_z.symm,
        ha_b, ha_b.symm, ha_z, ha_z.symm, hz_b, hz_b.symm] at hkl ⊢
  · intro e he
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
    fin_cases k
    · exact h01
    · exact h12
    · exact h23
    · exact h30
  · ext e
    simp only [circ600, Finset.mem_image, Finset.mem_univ, true_and, cubeSquare,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨k, hk⟩
      fin_cases k
      · exact Or.inl hk.symm
      · exact Or.inr (Or.inl hk.symm)
      · exact Or.inr (Or.inr (Or.inl hk.symm))
      · exact Or.inr (Or.inr (Or.inr hk.symm))
    · rintro (he | he | he | he)
      · exact ⟨0, he.symm⟩
      · exact ⟨1, he.symm⟩
      · exact ⟨2, he.symm⟩
      · exact ⟨3, he.symm⟩
