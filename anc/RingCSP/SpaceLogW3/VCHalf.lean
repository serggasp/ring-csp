module

public import RingCSP.SpaceLogW3.W3Defs

@[expose] public section

namespace RingCSP.SpaceLogW3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpace4 RingCSPSpecWRate RingCSPSpecSpaceLogW
  RingCSPSpecSpaceLogW2 RingCSPSpecSpaceLogW3

/-- Persistence: some cover of least weight contains `{x = 1}` and avoids `{x = 0}`. -/
theorem vc_persist {n : ℕ} (E : List (Fin n × Fin n)) (w : Fin n → ℕ) (x : Fin n → Fin 3)
    (hx : HalfOpt E w x) (C : Finset (Fin n)) (hC : IsVC E C) :
    ∃ C' : Finset (Fin n), IsVC E C' ∧ (∀ v, x v = 2 → v ∈ C') ∧ (∀ v ∈ C', x v ≠ 0) ∧
      ∑ v ∈ C', w v ≤ ∑ v ∈ C, w v := by
  classical
  obtain ⟨hF, hmin⟩ := hx
  have hfin : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  -- the half-integral point `y`: `x` with the values `0` on `C` and `2` off `C` moved to `1`
  have hyF : HalfFeasible E
      (fun v => if (x v = 0 ∧ v ∈ C) ∨ (x v = 2 ∧ v ∉ C) then 1 else x v) := by
    intro e he
    have hf := hF e he
    have hc := hC e he
    obtain ⟨u, v⟩ := e
    rcases hfin (x u) with h1 | h1 | h1 <;> rcases hfin (x v) with h2 | h2 | h2 <;>
      by_cases hu : u ∈ C <;> by_cases hv : v ∈ C <;>
      simp only [h1, h2, hu, hv, true_and, false_and, and_true, and_false, not_true_eq_false,
        not_false_eq_true, or_false, false_or, or_true, true_or, true_or,
        ite_true, ite_false, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, not_or,
        Fin.reduceEq, zero_ne_one, OfNat.ofNat_ne_zero, ne_eq, Fin.zero_eta,
        Fin.mk_one, not_and] at hf hc ⊢ <;> omega
  have hle := hmin _ hyF
  simp only [halfVal] at hle
  have hsum : ∀ s : Finset (Fin n), ∑ v ∈ s, w v = ∑ v, if v ∈ s then w v else 0 := by
    intro s
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  refine ⟨(C.filter fun v => x v ≠ 0) ∪ Finset.univ.filter (fun v => x v = 2), ?_, ?_, ?_, ?_⟩
  · intro e he
    have hf := hF e he
    have hc := hC e he
    obtain ⟨u, v⟩ := e
    rcases hfin (x u) with h1 | h1 | h1 <;> rcases hfin (x v) with h2 | h2 | h2 <;>
      by_cases hu : u ∈ C <;> by_cases hv : v ∈ C <;>
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, h1, h2, hu, hv,
        Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, true_or, or_true, or_false, false_or, not_true_eq_false,
        zero_ne_one, one_ne_zero, Fin.reduceEq] at hf hc ⊢ <;> omega
  · intro v hv
    simp [Finset.mem_union, Finset.mem_filter, hv]
  · intro v hv
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rcases hv with ⟨_, h⟩ | h
    · exact h
    · rw [h]; decide
  · have P1 : ∀ v, w v * ((if (x v = 0 ∧ v ∈ C) ∨ (x v = 2 ∧ v ∉ C) then 1 else x v : Fin 3) : ℕ)
        + (if x v = 2 ∧ v ∉ C then w v else 0)
        = w v * (x v : ℕ) + (if x v = 0 ∧ v ∈ C then w v else 0) := by
      intro v
      rcases hfin (x v) with h | h | h <;> by_cases hv : v ∈ C <;>
        simp only [h, hv, true_and, false_and, and_true, and_false, not_true_eq_false,
          not_false_eq_true, or_false, false_or, ite_true, ite_false,
          Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, mul_one, mul_zero, zero_add,
          add_zero, not_true, not_false_iff, true_or, or_true, Fin.reduceEq, mul_comm] <;> omega
    have P2 : ∀ v, (if v ∈ (C.filter fun v => x v ≠ 0) ∪ Finset.univ.filter (fun v => x v = 2)
          then w v else 0) + (if x v = 0 ∧ v ∈ C then w v else 0)
        = (if v ∈ C then w v else 0) + (if x v = 2 ∧ v ∉ C then w v else 0) := by
      intro v
      rcases hfin (x v) with h | h | h <;> by_cases hv : v ∈ C <;>
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, h, hv,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, true_or, or_true, or_false, false_or,
          zero_ne_one, one_ne_zero, Fin.reduceEq, not_true_eq_false,
          Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, false_and, and_false, and_true,
          true_and, not_false_iff, add_zero, zero_add] <;> omega
    have hA := Finset.sum_congr rfl (fun v (_ : v ∈ Finset.univ) => P2 v)
    have hB := Finset.sum_congr rfl (fun v (_ : v ∈ Finset.univ) => P1 v)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hA hB
    rw [hsum ((C.filter fun v => x v ≠ 0) ∪ Finset.univ.filter (fun v => x v = 2)), hsum C]
    omega

/-- The kernel bound: a cover of weight `≤ h` leaves at most `2h` vertices with `x ≥ 1/2`. -/
theorem vc_size {n : ℕ} (E : List (Fin n × Fin n)) (w : Fin n → ℕ) (x : Fin n → Fin 3) (h : ℕ)
    (hw : ∀ v, 1 ≤ w v) (hx : HalfOpt E w x) (C : Finset (Fin n)) (hC : IsVC E C)
    (hCh : ∑ v ∈ C, w v ≤ h) :
    vcN x + (Finset.univ.filter fun v => x v = 2).card ≤ 2 * h := by
  classical
  obtain ⟨hF, hmin⟩ := hx
  have hfin : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  -- lower bound: `w ≥ 1` gives `halfVal w x ≥ #{x ≠ 0} + #{x = 2}`
  have hlow : vcN x + (Finset.univ.filter fun v => x v = 2).card ≤ halfVal w x := by
    unfold vcN halfVal
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro v _
    have := hw v
    rcases hfin (x v) with h | h | h <;> simp only [h] <;> simp <;> omega
  -- upper bound: `2 · 1_C` is feasible, so `halfVal w x ≤ 2 w(C) ≤ 2h`
  have hz : HalfFeasible E (fun v => if v ∈ C then 2 else 0) := by
    intro e he
    have hc := hC e he
    obtain ⟨u, v⟩ := e
    rcases hc with h | h <;> simp [h]
  have hup : halfVal w x ≤ 2 * ∑ v ∈ C, w v := by
    have h1 := hmin _ hz
    have hsum : halfVal w (fun v => if v ∈ C then 2 else 0) = 2 * ∑ v ∈ C, w v := by
      unfold halfVal
      have hpt : ∀ v, w v * ((if v ∈ C then 2 else 0 : Fin 3) : ℕ)
          = if v ∈ C then 2 * w v else 0 := by
        intro v
        by_cases h : v ∈ C <;> simp [h, mul_comm]
      simp only [hpt]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
    omega
  omega

end RingCSP.SpaceLogW3
