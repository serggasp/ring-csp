module

public import RingCSP.Unif.UPTabDefs

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc

/-- Fuel independence, one step. -/
private theorem UPTabParts_fuel_succ (k : ℕ) :
    ∀ f n, n ≤ f → partsAux (f + 1) n k = partsAux f n k := by
  intro f
  induction f generalizing k with
  | zero => intro n hn; obtain rfl : n = 0 := by omega
            simp [partsAux]
  | succ f ih =>
    intro n hn
    rw [partsAux, partsAux]
    split_ifs with h0
    · rfl
    · refine List.flatMap_congr fun i hi => ?_
      rw [ih]
      omega

private theorem UPTabParts_fuel (k : ℕ) :
    ∀ f n, n ≤ f → partsAux f n k = partsAux n n k := by
  intro f
  induction f with
  | zero => intro n hn; obtain rfl : n = 0 := by omega
            rfl
  | succ f ih =>
    intro n hn
    rcases Nat.eq_or_lt_of_le hn with h | h
    · subst h; rfl
    · rw [UPTabParts_fuel_succ k f n (by omega), ih n (by omega)]

private def UPTabParts_row (Q j : ℕ) : PartT := (List.range (Q + 1)).map fun k => partsAux j j k

private theorem UPTabParts_ptRow (Q : ℕ) (rows : List PartT) (n : ℕ) (hn : n ≤ Q)
    (h : ∀ j < n, rows.getD j [] = UPTabParts_row Q j) :
    ptRow rows Q n = UPTabParts_row Q n := by
  unfold ptRow UPTabParts_row
  refine List.map_congr_left fun k hk => ?_
  rcases n with _ | n
  · simp [partsAux]
  · simp only [Nat.add_one_ne_zero, ite_false, partsAux]
    refine List.flatMap_congr fun i hi => ?_
    rw [List.mem_range] at hi
    rw [h _ (by omega), UPTabParts_row, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some]
    rw [UPTabParts_fuel (i + 1) n (n + 1 - (i + 1)) (by omega)]

private theorem UPTabParts_rows (Q : ℕ) : ∀ m ≤ Q + 1,
    ((List.range m).foldl (fun rows n => rows ++ [ptRow rows Q n]) []).length = m ∧
    ∀ j < m, ((List.range m).foldl (fun rows n => rows ++ [ptRow rows Q n]) []).getD j []
      = UPTabParts_row Q j := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    obtain ⟨hl, hr⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, hl, List.length_singleton,
      true_and]
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD, hr j hj]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl]
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      exact UPTabParts_ptRow Q _ j (by omega) hr

private theorem UPTabParts_ptab (Q : ℕ) :
    ptab Q = (List.range (Q + 1)).map fun n => partsL n := by
  unfold ptab
  refine List.map_congr_left fun n hn => ?_
  rw [List.mem_range] at hn
  rw [ptRows, (UPTabParts_rows Q (Q + 1) le_rfl).2 n hn, UPTabParts_row,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

/-- **P10a.** -/
theorem ptab_length (Q : ℕ) : (ptab Q).length = Q + 1 := by
  simp [UPTabParts_ptab]

/-- **P10a.** -/
theorem ptab_getD {Q E : ℕ} (h : E ≤ Q) : (ptab Q).getD E [] = partsL E := by
  rw [UPTabParts_ptab, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by omega)]
  rfl

end RingCSP.Unif
