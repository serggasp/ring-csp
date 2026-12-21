module

public import RingCSP.WR.OSLP

@[expose] public section

namespace RingCSP.WR

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate Finset

variable {Q : Type}

private theorem WRO2_getD_last {R : Type} [CommRing R] {L : List R} {x : R}
    (hL : L.getLast? = some x) :
    L.getD (L.length - 1) 0 = x := by
  rw [List.getLast?_eq_getElem?] at hL
  rw [List.getD_eq_getElem?_getD, hL]
  simp

private theorem WRO2_snoc {R : Type} [CommRing R] (h : Q → R) (X : List (OInstr Q))
    (ins : OInstr Q) :
    runO R h (X ++ [ins]) = runO R h X ++ [RingCSP.Prog.Bit.oVal h (runO R h X) ins] := by
  simp only [RingCSP.Prog.runO_eq_foldl, List.foldl_append, List.foldl_cons, List.foldl_nil,
    RingCSP.Prog.Bit.oStep_eq]

private theorem WRO2_snoc2 {R : Type} [CommRing R] (h : Q → R) (X : List (OInstr Q))
    (x y : OInstr Q) :
    runO R h (X ++ [x, y]) =
      runO R h (X ++ [x]) ++ [RingCSP.Prog.Bit.oVal h (runO R h (X ++ [x])) y] := by
  simp only [RingCSP.Prog.runO_eq_foldl, List.foldl_append, List.foldl_cons, List.foldl_nil,
    RingCSP.Prog.Bit.oStep_eq]

/-- Doubling the last result of `P` (the entry `|P| - 1` read twice). -/
private theorem WRO2_double {R : Type} [CommRing R] (h : Q → R) (P : List (OInstr Q)) {a : R}
    (hP : (runO R h P).getLast? = some a) :
    (runO R h (P ++ [.add (P.length - 1) (P.length - 1)])).getLast? = some (a + a) := by
  have hL := WRO2_getD_last hP
  rw [length_runO] at hL
  rw [WRO2_snoc]
  simp only [RingCSP.Prog.Bit.oVal, hL]
  simp

/-- Adding `1` after a last result `a` of `D` (the program `D ++ [one, add (|D|-1) |D|]`). -/
private theorem WRO2_odd {R : Type} [CommRing R] (h : Q → R) (D : List (OInstr Q)) {a : R}
    (hD : (runO R h D).getLast? = some a) :
    (runO R h (D ++ [.one, .add (D.length - 1) D.length])).getLast? = some (a + 1) := by
  have hne : D ≠ [] := by
    rintro rfl
    simp [runO] at hD
  have hpos : 0 < D.length := List.length_pos_of_ne_nil hne
  have hL := WRO2_getD_last hD
  rw [length_runO] at hL
  have hlt : D.length - 1 < (runO R h D).length := by rw [length_runO]; omega
  have hge : (runO R h D).length ≤ D.length := by rw [length_runO]
  rw [WRO2_snoc2, WRO2_snoc, List.getLast?_concat]
  simp only [RingCSP.Prog.Bit.oVal]
  have e1 : (runO R h D ++ [1]).getD (D.length - 1) 0 = a := by
    rw [List.getD_append _ _ _ _ hlt, hL]
  have e2 : (runO R h D ++ [1]).getD D.length 0 = 1 := by
    rw [List.getD_append_right _ _ _ _ hge, length_runO]
    simp
  rw [e1, e2]

private theorem WRO2_size (q b : ℕ) (hb : b < 2) (hpos : 0 < 2 * q + b) :
    Nat.size (2 * q + b) = Nat.size q + 1 := by
  apply le_antisymm
  · have hq : q < 2 ^ Nat.size q := Nat.size_le.mp le_rfl
    have : Nat.size (2 * q + b) ≤ Nat.size q + 1 := Nat.size_le.mpr (by rw [pow_succ]; omega)
    exact this
  · show Nat.size q < Nat.size (2 * q + b)
    rw [Nat.lt_size]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp at hpos ⊢
      omega
    · have hs : 0 < Nat.size q := Nat.size_pos.mpr hq
      have h2 : 2 ^ (Nat.size q - 1) ≤ q := Nat.lt_size.mp (by omega)
      have h3 : 2 ^ Nat.size q = 2 * 2 ^ (Nat.size q - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      omega

theorem ocomputes_oNat (n : ℕ) : OComputes (oNat n : List (OInstr Q)) (fun R _ _ => (n : R)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    unfold OComputes
    intro R _ h
    rcases n with _ | m
    · simp [oNat, runO]
    · have hP : (runO R h (oNat ((m + 1) / 2))).getLast? = some (((m + 1) / 2 : ℕ) : R) :=
        ih ((m + 1) / 2) (by omega) R h
      rw [oNat]
      dsimp only
      generalize oNat ((m + 1) / 2) = P at hP ⊢
      split
      · rw [WRO2_odd h _ (WRO2_double h P hP)]
        have e : ((m + 1 : ℕ) : R) = (((m + 1) / 2 + (m + 1) / 2 + 1 : ℕ) : R) := by
          congr 1
          omega
        rw [e, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      · rw [WRO2_double h P hP]
        have e : ((m + 1 : ℕ) : R) = (((m + 1) / 2 + (m + 1) / 2 : ℕ) : R) := by
          congr 1
          omega
        rw [e, Nat.cast_add]

theorem length_oNat_le (n : ℕ) : (oNat n : List (OInstr Q)).length ≤ 3 * Nat.size n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · simp [oNat]
    · rw [oNat]
      have hP := ih ((m + 1) / 2) (by omega)
      have hsz : Nat.size (m + 1) = Nat.size ((m + 1) / 2) + 1 := by
        have := WRO2_size ((m + 1) / 2) ((m + 1) % 2) (by omega) (by omega)
        rwa [show 2 * ((m + 1) / 2) + (m + 1) % 2 = m + 1 by omega] at this
      generalize oNat ((m + 1) / 2) = P at hP ⊢
      split
      · simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      · simp only [List.length_append, List.length_cons, List.length_nil]
        omega

theorem ocomputes_oInt (z : ℤ) : OComputes (oInt z : List (OInstr Q)) (fun R _ _ => (z : R)) := by
  unfold oInt
  split
  · next hz =>
    unfold OComputes
    intro R _ h
    have h1 : (runO R h (oNat z.toNat)).getLast? = some ((z.toNat : ℕ) : R) :=
      ocomputes_oNat z.toNat R h
    have e : ((z.toNat : ℕ) : R) = (z : R) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hz]
    rw [h1, e]
  · next hz =>
    have h1 := OComputes.ounop_neg (ocomputes_oNat (Q := Q) (-z).toNat)
    unfold OComputes
    intro R _ h
    have h2 : (runO R h (ounop .neg (oNat (-z).toNat))).getLast? =
        some (-(((-z).toNat : ℕ) : R)) := h1 R h
    have e : -(((-z).toNat : ℕ) : R) = (z : R) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (show (0 : ℤ) ≤ -z by omega)]
      simp
    rw [h2, e]

theorem length_oInt_le (z : ℤ) : (oInt z : List (OInstr Q)).length ≤ 3 * Nat.size z.natAbs + 2 := by
  unfold oInt
  split
  · have e : z.natAbs = z.toNat := by omega
    rw [e]
    have := length_oNat_le (Q := Q) z.toNat
    omega
  · rw [length_ounop]
    have e : z.natAbs = (-z).toNat := by omega
    rw [e]
    have := length_oNat_le (Q := Q) (-z).toNat
    omega

end RingCSP.WR
