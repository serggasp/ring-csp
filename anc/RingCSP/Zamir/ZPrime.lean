module

public import RingCSP.Zamir.ZDefs

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC

theorem isPrimeT_iff (bnd q : ℕ) (hq : q ≤ bnd) : isPrimeT bnd q = true ↔ q.Prime := by
  have hmin : min q bnd = q := min_eq_left hq
  unfold isPrimeT
  rw [hmin, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Nat.prime_def_lt']
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm2 hmq hdvd => ?_⟩
    have hm := h m (List.mem_range.mpr hmq)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hm
    rcases hm with hm | hm
    · omega
    · exact hm (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun d hd => ?_⟩
    have hd' : d < q := List.mem_range.mp hd
    by_cases hd2 : d < 2
    · simp [hd2]
    · have hnd : ¬ d ∣ q := h d (by omega) hd'
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      right
      intro h0
      exact hnd (Nat.dvd_of_mod_eq_zero h0)

/-- The head of a nonempty list of naturals lies in the list. -/
theorem ZPrime_headD_mem (L : List ℕ) (h : L ≠ []) : L.headD 0 ∈ L := by
  cases L with
  | nil => exact absurd rfl h
  | cons a l => simp

/-- The least prime in `[x, 2x]`. -/
theorem primeIn_spec (x : ℕ) (hx : 1 ≤ x) :
    (primeIn x).Prime ∧ x ≤ primeIn x ∧ primeIn x ≤ 2 * x := by
  obtain ⟨p, hp, hxp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul x (by omega)
  unfold primeIn
  have hmem : p ∈ (List.range (2 * x + 1)).filter fun q => decide (x ≤ q) && isPrimeT (2 * x + 1) q := by
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, hxp.le, (isPrimeT_iff (2 * x + 1) p (by omega)).mpr hp⟩
  have hh := ZPrime_headD_mem _ (List.ne_nil_of_mem hmem)
  obtain ⟨hr, hpred⟩ := List.mem_filter.mp hh
  simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hr hpred
  have hprime := (isPrimeT_iff (2 * x + 1) _ (by omega)).mp hpred.2
  exact ⟨hprime, hpred.1, by omega⟩

theorem zP1_spec (t : LECT) :
    (zP1 t).Prime ∧ 4 * zm t * zm t * (zL t + 1) + 2 ≤ zP1 t ∧
      zP1 t ≤ 2 * (4 * zm t * zm t * (zL t + 1) + 2) := by
  exact primeIn_spec (4 * zm t * zm t * (zL t + 1) + 2) (by omega)

theorem zCell_pos (t : LECT) (e : ℕ) : 1 ≤ zCell t e := by
  unfold zCell
  exact Nat.one_le_pow _ _ (by norm_num)

theorem zQ_spec (t : LECT) (e : ℕ) :
    (zQ t e).Prime ∧ zCell t e * zL2m (zm t) + 2 ≤ zQ t e ∧
      zQ t e ≤ zCell t e * (2 * zL2m (zm t) + 4) := by
  have hc := zCell_pos t e
  have hs := primeIn_spec (zCell t e * zL2m (zm t) + 2) (by omega)
  refine ⟨hs.1, hs.2.1, hs.2.2.trans ?_⟩
  nlinarith

end RingCSP.Zamir
