module

public import RingCSP.Space.RRun
public import RingCSP.Unif.SWidth

@[expose] public section

namespace RingCSP.Space

open RingCSPSpec RingCSPSpecSpace RingCSP.Unif

/-- One step of the translated instruction is one step of the tree instruction. -/
private theorem Bridge_rstep (S : Shape) {R : Type} [CommRing R] (f : Fns S R)
    (regs : ℕ → R) (ins : RInstr UO) :
    rstep (fun q : SQuery S => f q.1 q.2) regs (toRInstr S ins) =
      rstep (envS S f) regs ins := by
  cases ins with
  | zero d => rfl
  | one d => rfl
  | neg d i => rfl
  | add d i j => rfl
  | mul d i j => rfl
  | query d q =>
    by_cases h : q.1 < S.m
    · simp [toRInstr, envS, h, rstep]
    · simp [toRInstr, envS, h, rstep]

/-- Running the translated program with the constraint functions `f` is running the tree
program with the oracle `envS S f`. -/
theorem rrunFrom_map_toRInstr (S : Shape) {R : Type} [CommRing R] (f : Fns S R)
    (regs : ℕ → R) (P : List (RInstr UO)) :
    rrunFrom (fun q : SQuery S => f q.1 q.2) regs (P.map (toRInstr S)) =
      rrunFrom (envS S f) regs P := by
  induction P generalizing regs with
  | nil => rfl
  | cons ins P ih =>
    simp only [rrunFrom, List.map_cons, List.foldl_cons] at ih ⊢
    rw [Bridge_rstep]
    exact ih _

/-- The translation does not change the named registers. -/
theorem regs_toRInstr (S : Shape) (ins : RInstr UO) : (toRInstr S ins).regs = ins.regs := by
  cases ins with
  | query d q =>
    by_cases h : q.1 < S.m
    · simp [toRInstr, h, RInstr.regs]
    · simp [toRInstr, h, RInstr.regs]
  | _ => rfl

/-- `firstTrue p N ≤ N`. -/
private theorem Bridge_firstTrue_le (p : ℕ → Bool) (N : ℕ) : firstTrue p N ≤ N := by
  unfold firstTrue
  rcases hf : (List.range N).find? p with _ | i
  · simp
  · have hm := List.mem_of_find?_eq_some hf
    simp only [Option.getD_some]
    exact le_of_lt (List.mem_range.mp hm)

/-- `L ≥ 0`: every width is a base-2 logarithm of a dom at least `1`. -/
private theorem Bridge_totalWidth_nonneg (S : Shape) : 0 ≤ S.totalWidth := by
  unfold Shape.totalWidth Shape.cwidth
  apply Finset.sum_nonneg
  intro c _
  apply Finset.sum_nonneg
  intro x _
  unfold Shape.width
  apply Real.logb_nonneg (by norm_num)
  exact_mod_cast S.dom_pos x

/-- The height of the root is at most `8 L + 26` (it is `2` or `8 (j + 1) + 2`, `j ≤ log₂ L + 3`). -/
theorem height_top_le (c1 x0 : ℕ) (S : Shape) (hS : S.Reduced) :
    ((uTree c1).height (top x0 (sdata S)) : ℝ) ≤ 8 * S.totalWidth + 26 := by
  show ((UNode.height (top x0 (sdata S)) : ℕ) : ℝ) ≤ 8 * S.totalWidth + 26
  have hL0 : 0 ≤ S.totalWidth := Bridge_totalWidth_nonneg S
  have hD : (Dtot (sdata S) : ℝ) = (2 : ℝ) ^ S.totalWidth := (two_rpow_totalWidth S).symm
  have hDlt : Dtot (sdata S) < 2 ^ (⌊S.totalWidth⌋₊ + 1) := by
    have h1 : (Dtot (sdata S) : ℝ) < (2 : ℝ) ^ (⌊S.totalWidth⌋₊ + 1) := by
      calc (Dtot (sdata S) : ℝ) = (2 : ℝ) ^ S.totalWidth := hD
        _ < (2 : ℝ) ^ (((⌊S.totalWidth⌋₊ + 1 : ℕ)) : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by push_cast; exact Nat.lt_floor_add_one _)
        _ = (2 : ℝ) ^ (⌊S.totalWidth⌋₊ + 1) := Real.rpow_natCast _ _
    exact_mod_cast h1
  have hsz : Nat.size (Dtot (sdata S)) ≤ ⌊S.totalWidth⌋₊ + 1 := Nat.size_le.mpr hDlt
  have hsz2 : Nat.size (Nat.size (Dtot (sdata S))) ≤ Nat.size (Dtot (sdata S)) :=
    Nat.size_le.mpr (Nat.lt_two_pow_self)
  unfold top
  split
  · rename_i h
    simp only [UNode.height]
    push_cast
    linarith
  · rename_i j h
    have hj : j ≤ Nat.size (Nat.size (Dtot (sdata S))) + 1 := by
      unfold jSel at h
      split at h
      · cases h
      · injection h with hj'
        rw [← hj']
        exact Bridge_firstTrue_le _ _
    have hjn : j ≤ ⌊S.totalWidth⌋₊ + 2 := by omega
    have hjR : (j : ℝ) ≤ S.totalWidth + 2 := by
      have h3 : ((j : ℕ) : ℝ) ≤ ((⌊S.totalWidth⌋₊ + 2 : ℕ) : ℝ) := by exact_mod_cast hjn
      push_cast at h3
      linarith [Nat.floor_le hL0]
    simp only [UNode.height, ksU, List.length_map, List.length_reverse, List.length_range]
    push_cast
    linarith

end RingCSP.Space
