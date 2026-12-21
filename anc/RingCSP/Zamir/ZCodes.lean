module

public import RingCSP.Zamir.ZDefs

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC

/-- Ends of edge `i` are distinct. -/
theorem ZCodes_ne (t : LECT) (hwf : (toLEC t).WellFormed) (i : ℕ) (hi : i < zm t) :
    (zEdge t i).1 ≠ (zEdge t i).2.1 := by
  have he : zEdge t i ∈ t.2.2 := by
    rw [zEdge, List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  exact (hwf _ he).2.2.1

/-- The entry picked by a proper colouring lies in the list of its edge. -/
theorem ZCodes_pick_mem (t : LECT) (χ : ℕ → ℕ) (hχ : (toLEC t).IsProper χ) (i : ℕ)
    (hi : i < zm t) : (toLEC t).pick χ i ∈ (zEdge t i).2.2 := by
  have h : χ i < (zEdge t i).2.2.length := hχ.1 i hi
  show (zEdge t i).2.2.getD (χ i) (0, 0) ∈ (zEdge t i).2.2
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

/-- The two codes of an entry of edge `i` lie in `zCodes t`. -/
theorem ZCodes_mem_codes (t : LECT) (i : ℕ) (hi : i < zm t) (p : ℕ × ℕ)
    (hp : p ∈ (zEdge t i).2.2) :
    Nat.pair (zEdge t i).1 p.1 ∈ zCodes t ∧ Nat.pair (zEdge t i).2.1 p.1 ∈ zCodes t := by
  have he : zEdge t i ∈ t.2.2 := by
    rw [zEdge, List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  constructor
  · unfold zCodes
    exact List.mem_flatMap.2 ⟨zEdge t i, he, List.mem_flatMap.2 ⟨p, hp, by simp⟩⟩
  · unfold zCodes
    exact List.mem_flatMap.2 ⟨zEdge t i, he, List.mem_flatMap.2 ⟨p, hp, by simp⟩⟩

/-- Every element of `zX t χ` is a code. -/
theorem ZCodes_zX_codes (t : LECT) (χ : ℕ → ℕ) (hχ : (toLEC t).IsProper χ) (z : ℕ)
    (hz : z ∈ zX t χ) : z ∈ zCodes t := by
  unfold zX at hz
  rw [Finset.mem_biUnion] at hz
  obtain ⟨i, hi, hz⟩ := hz
  have hi' : i < zm t := Finset.mem_range.1 hi
  rcases Finset.mem_insert.1 hz with rfl | hz
  · exact (ZCodes_mem_codes t i hi' _ (ZCodes_pick_mem t χ hχ i hi')).1
  · rw [Finset.mem_singleton] at hz
    subst hz
    exact (ZCodes_mem_codes t i hi' _ (ZCodes_pick_mem t χ hχ i hi')).2

/-- An element of a list is at most its `max`-fold. -/
theorem ZCodes_le_foldr (l : List ℕ) (x : ℕ) (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih hx) (le_max_right _ _)

/-- The two elements of edge `i` for its picked colour are distinct. -/
theorem ZCodes_pair_card (t : LECT) (hwf : (toLEC t).WellFormed) (χ : ℕ → ℕ)
    (i : ℕ) (hi : i < zm t) :
    ({Nat.pair (zEdge t i).1 ((toLEC t).pick χ i).1,
      Nat.pair (zEdge t i).2.1 ((toLEC t).pick χ i).1} : Finset ℕ).card = 2 := by
  apply Finset.card_pair
  intro h
  rw [Nat.pair_eq_pair] at h
  exact ZCodes_ne t hwf i hi h.1

/-- Two colours that agree on a shared end contradict properness. -/
theorem ZCodes_clash (t : LECT) (χ : ℕ → ℕ) (hχ : (toLEC t).IsProper χ) (i j : ℕ)
    (hi : i < zm t) (hj : j < zm t) (hij : i ≠ j) (a b : ℕ)
    (ha : a = (zEdge t i).1 ∨ a = (zEdge t i).2.1)
    (hb : b = (zEdge t j).1 ∨ b = (zEdge t j).2.1) (hab : a = b)
    (hc : ((toLEC t).pick χ i).1 = ((toLEC t).pick χ j).1) : False := by
  have hinc : (toLEC t).Incident i j := by
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Or.inl (ha.symm.trans (hab.trans hb))
    · exact Or.inr (Or.inl (ha.symm.trans (hab.trans hb)))
    · exact Or.inr (Or.inr (Or.inl (ha.symm.trans (hab.trans hb))))
    · exact Or.inr (Or.inr (Or.inr (ha.symm.trans (hab.trans hb))))
  exact hχ.2 i hi j hj hij hinc hc

/-- Distinct edges contribute disjoint pairs of codes. -/
theorem ZCodes_disj (t : LECT) (χ : ℕ → ℕ)
    (hχ : (toLEC t).IsProper χ) (i j : ℕ) (hi : i < zm t) (hj : j < zm t) (hij : i ≠ j) :
    Disjoint
      ({Nat.pair (zEdge t i).1 ((toLEC t).pick χ i).1,
        Nat.pair (zEdge t i).2.1 ((toLEC t).pick χ i).1} : Finset ℕ)
      ({Nat.pair (zEdge t j).1 ((toLEC t).pick χ j).1,
        Nat.pair (zEdge t j).2.1 ((toLEC t).pick χ j).1} : Finset ℕ) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxi hxj
  rcases hxi with hxi | hxi <;> rcases hxj with hxj | hxj
  · have h := Nat.pair_eq_pair.1 (hxi.symm.trans hxj)
    exact ZCodes_clash t χ hχ i j hi hj hij _ _ (Or.inl rfl) (Or.inl rfl) h.1 h.2
  · have h := Nat.pair_eq_pair.1 (hxi.symm.trans hxj)
    exact ZCodes_clash t χ hχ i j hi hj hij _ _ (Or.inl rfl) (Or.inr rfl) h.1 h.2
  · have h := Nat.pair_eq_pair.1 (hxi.symm.trans hxj)
    exact ZCodes_clash t χ hχ i j hi hj hij _ _ (Or.inr rfl) (Or.inl rfl) h.1 h.2
  · have h := Nat.pair_eq_pair.1 (hxi.symm.trans hxj)
    exact ZCodes_clash t χ hχ i j hi hj hij _ _ (Or.inr rfl) (Or.inr rfl) h.1 h.2

/-- The `2m` elements of a proper colouring are distinct `zL t`-bit numbers. -/
theorem zX_card (t : LECT) (hwf : (toLEC t).WellFormed) (χ : ℕ → ℕ)
    (hχ : (toLEC t).IsProper χ) :
    (zX t χ).card = 2 * zm t ∧ ∀ z ∈ zX t χ, z < 2 ^ zL t := by
  refine ⟨?_, ?_⟩
  · unfold zX
    rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun i hi => ZCodes_pair_card t hwf χ i (Finset.mem_range.1 hi))]
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
    · intro i hi j hj hij
      exact ZCodes_disj t χ hχ i j (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hij
  · intro z hz
    unfold zL
    exact lt_of_le_of_lt (ZCodes_le_foldr _ _ (ZCodes_zX_codes t χ hχ z hz)) (Nat.lt_size_self _)

end RingCSP.Zamir
