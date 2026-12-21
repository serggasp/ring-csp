module

public import RingCSP.Rcsp.OracleBasic

@[expose] public section

namespace RingCSP.Rcsp

variable {O : Type}

private theorem oi_orun_snoc {S : Type} [CommRing S] (env : O → S) (P : List (OInstr O))
    (ins : OInstr O) :
    orun env (P ++ [ins]) = orun env P ++ [ostep env (orun env P) ins] := by
  simp [orun, List.foldl_append]

private theorem oi_orun_length {S : Type} [CommRing S] (env : O → S) (P : List (OInstr O)) :
    (orun env P).length = P.length := by
  induction P using List.reverseRecOn with
  | nil => rfl
  | append_singleton P ins ih => rw [oi_orun_snoc]; simp [ih]

private theorem oi_getD_snoc_eq {α : Type} (l : List α) (a d : α) :
    (l ++ [a]).getD l.length d = a := by
  simp [List.getD_eq_getElem?_getD]

private theorem oi_getD_snoc_lt {α : Type} (l : List α) (a d : α) (i : ℕ) (h : i < l.length) :
    (l ++ [a]).getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem oi_getD_of_getLast {α : Type} (l : List α) (x d : α)
    (h : l.getLast? = some x) : l.getD (l.length - 1) d = x := by
  rw [List.getLast?_eq_getElem?] at h
  rw [List.getD_eq_getElem?_getD, h]
  rfl

private theorem oi_orun_getD_snoc {S : Type} [CommRing S] (env : O → S) (P : List (OInstr O))
    (ins : OInstr O) (i : ℕ) (hi : i < P.length) :
    (orun env (P ++ [ins])).getD i 0 = (orun env P).getD i 0 := by
  rw [oi_orun_snoc, oi_getD_snoc_lt _ _ _ _ (by rw [oi_orun_length]; exact hi)]

private theorem oi_orun_getD_len {S : Type} [CommRing S] (env : O → S) (P : List (OInstr O))
    (ins : OInstr O) :
    (orun env (P ++ [ins])).getD P.length 0 = ostep env (orun env P) ins := by
  rw [oi_orun_snoc, ← oi_orun_length env P, oi_getD_snoc_eq]

private theorem oi_orun_getLast {S : Type} [CommRing S] (env : O → S) (P : List (OInstr O))
    (ins : OInstr O) :
    (orun env (P ++ [ins])).getLast? = some (ostep env (orun env P) ins) := by
  rw [oi_orun_snoc]
  simp

private theorem oi_orun_last_getD {S : Type} [CommRing S] (env : O → S) (P : List (OInstr O))
    {v : S} (h : (orun env P).getLast? = some v) :
    (orun env P).getD (P.length - 1) 0 = v := by
  rw [← oi_orun_length env P]
  exact oi_getD_of_getLast _ _ 0 h

/-- Every `m < 2 ^ k` has a program of length at most `3 k + 1` computing the constant `m`. -/
private theorem oi_intC_nat (k : ℕ) : ∀ m : ℕ, m < 2 ^ k →
    ∃ P : List (OInstr O), P.length ≤ 3 * k + 1 ∧
      ∀ (S : Type) [CommRing S] (env : O → S), (orun env P).getLast? = some ((m : ℤ) : S) := by
  induction k with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by rw [pow_zero] at hm; omega
    subst hm0
    refine ⟨[OInstr.zero], by simp, ?_⟩
    intro S _ env
    simp [orun, ostep]
  | succ k ih =>
    intro m hm
    have hq : m / 2 < 2 ^ k := by rw [pow_succ] at hm; omega
    obtain ⟨P, hlen, hval⟩ := ih (m / 2) hq
    by_cases hodd : m % 2 = 0
    · refine ⟨P ++ [OInstr.add (P.length - 1) (P.length - 1)], ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]; omega
      · intro S _ env
        have hd := oi_orun_last_getD env P (hval S env)
        rw [oi_orun_getLast]
        simp only [ostep, hd, Option.some.injEq]
        have hm2 : (m : ℤ) = ((m / 2 : ℕ) : ℤ) + ((m / 2 : ℕ) : ℤ) := by omega
        rw [hm2, Int.cast_add]
    · refine ⟨P ++ [OInstr.add (P.length - 1) (P.length - 1)] ++ [OInstr.one]
          ++ [OInstr.add P.length (P.length + 1)], ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]; omega
      · intro S _ env
        have hd := oi_orun_last_getD env P (hval S env)
        have h1 : (orun env (P ++ [OInstr.add (P.length - 1) (P.length - 1)])).getD P.length 0
            = (((m / 2 : ℕ) : ℤ) : S) + (((m / 2 : ℕ) : ℤ) : S) := by
          rw [oi_orun_getD_len]
          simp only [ostep, hd]
        have h2 : (orun env (P ++ [OInstr.add (P.length - 1) (P.length - 1)] ++ [OInstr.one])).getD
            P.length 0
            = (((m / 2 : ℕ) : ℤ) : S) + (((m / 2 : ℕ) : ℤ) : S) := by
          rw [oi_orun_getD_snoc _ _ _ _ (by simp), h1]
        have h3 : (orun env (P ++ [OInstr.add (P.length - 1) (P.length - 1)] ++ [OInstr.one])).getD
            (P.length + 1) 0 = 1 := by
          have e : P.length + 1 = (P ++ [OInstr.add (P.length - 1) (P.length - 1)]).length := by
            simp
          rw [e, oi_orun_getD_len]
          simp [ostep]
        rw [oi_orun_getLast]
        simp only [ostep]
        rw [h2, h3, Option.some.injEq]
        have hm3 : (m : ℤ) = ((m / 2 : ℕ) : ℤ) + ((m / 2 : ℕ) : ℤ) + 1 := by omega
        rw [hm3]
        push_cast
        ring

/-- Integer version: `|n| < 2 ^ k` gives a program of length at most `3 k + 2` for `n`. -/
private theorem oi_intC_int (n : ℤ) (k : ℕ) (h : n.natAbs < 2 ^ k) :
    ∃ P : List (OInstr O), P.length ≤ 3 * k + 2 ∧
      ∀ (S : Type) [CommRing S] (env : O → S), (orun env P).getLast? = some ((n : ℤ) : S) := by
  obtain ⟨P, hP, hv⟩ := oi_intC_nat (O := O) k n.natAbs h
  rcases Int.natAbs_eq n with hn | hn
  · refine ⟨P, by omega, ?_⟩
    intro S _ env
    rw [hn]
    exact hv S env
  · refine ⟨P ++ [OInstr.neg (P.length - 1)], ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]; omega
    · intro S _ env
      rw [oi_orun_getLast]
      have hd := oi_orun_last_getD env P (hv S env)
      simp only [ostep, hd, Option.some.injEq]
      conv_rhs => rw [hn]
      rw [Int.cast_neg]

theorem cost_intC (n : ℤ) : OCost (OVal.intC n : OVal O) (3 * Nat.size n.natAbs + 4) := by
  obtain ⟨P, hP, hv⟩ := oi_intC_int (O := O) n (Nat.size n.natAbs) (Nat.lt_size_self _)
  exact ⟨P, hv, by omega⟩

theorem cost_intC_le (n : ℤ) (k : ℕ) (h : n.natAbs ≤ 2 ^ k) :
    OCost (OVal.intC n : OVal O) (3 * k + 7) := by
  have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
  have h' : n.natAbs < 2 ^ (k + 1) := by rw [pow_succ]; omega
  obtain ⟨P, hP, hv⟩ := oi_intC_int (O := O) n (k + 1) h'
  exact ⟨P, hv, by omega⟩

end RingCSP.Rcsp
