module

public import RingCSP.Cont.EDefs
public import RingCSP.Value.SlpRun

@[expose] public section

namespace RingCSP.Cont

open RingCSPSpec RingCSPSpecUniform RingCSP.Unif RingCSP.Rcsp RingCSP.Value Groundwork

private theorem EInterp_getD (N : ℕ) (regs : List (ZMod (2 ^ N))) (i : ℕ) :
    (regs.map ZMod.val).getD i 0 = (regs.getD i 0).val := by
  rw [show (0 : ℕ) = ZMod.val (0 : ZMod (2 ^ N)) from ZMod.val_zero.symm, List.getD_map]

private theorem EInterp_exec (ev : List ℕ → ℕ → List ℕ → Option ℕ) (p : EPrep)
    (regs : List (ZMod (2 ^ p.N))) (i : OInstr UO) :
    execE ev p (regs.map ZMod.val) (onats i) = (ostep (eEnv ev p) regs i).val := by
  cases i with
  | zero => simp [execE, onats, ostep]
  | one =>
    have : ((1 : ZMod (2 ^ p.N))).val = 1 % 2 ^ p.N := by
      rw [← Nat.cast_one, ZMod.val_natCast]
    simp [execE, onats, ostep, this]
  | neg a =>
    have hl := ZMod.val_lt (regs.getD a 0)
    have e : (2 ^ p.N - (regs.getD a 0).val % 2 ^ p.N) % 2 ^ p.N = (-(regs.getD a 0)).val := by
      rw [ZMod.neg_val, Nat.mod_eq_of_lt hl]
      split_ifs with h
      · rw [h, ZMod.val_zero, Nat.sub_zero, Nat.mod_self]
      · have : (regs.getD a 0).val ≠ 0 := by rwa [ne_eq, ZMod.val_eq_zero]
        rw [Nat.mod_eq_of_lt (by omega)]
    simp only [execE, onats, ostep, List.headD_cons, List.drop_succ_cons, List.drop_zero,
      EInterp_getD]
    simpa using e
  | add a b =>
    simp only [execE, onats, ostep, List.headD_cons, List.drop_succ_cons, List.drop_zero,
      EInterp_getD, ZMod.val_add]
    simp
  | mul a b =>
    simp only [execE, onats, ostep, List.headD_cons, List.drop_succ_cons, List.drop_zero,
      EInterp_getD, ZMod.val_mul]
    simp
  | eval q =>
    have hq : eOr ev p q < 2 ^ p.N := by
      unfold eOr; split
      · exact Nat.two_pow_pos _
      · split_ifs with h
        · exact Nat.pow_lt_pow_right (by norm_num) h
        · exact Nat.two_pow_pos _
    simp only [execE, onats, ostep, eEnv, List.headD_cons, List.drop_succ_cons, List.drop_zero,
      ZMod.val_natCast, Nat.mod_eq_of_lt hq]
    simp

private theorem EInterp_foldl_len {N : ℕ} (env : UO → ZMod (2 ^ N)) (L : List (OInstr UO)) :
    ∀ regs : List (ZMod (2 ^ N)),
      (L.foldl (fun regs ins => regs ++ [ostep env regs ins]) regs).length
        = regs.length + L.length := by
  induction L with
  | nil => intro regs; simp
  | cons i L ih => intro regs; simp only [List.foldl_cons, ih, List.length_append,
      List.length_cons, List.length_nil]; omega

private theorem EInterp_orun_len {N : ℕ} (env : UO → ZMod (2 ^ N)) (L : List (OInstr UO)) :
    (orun env L).length = L.length := by
  unfold orun; rw [EInterp_foldl_len]; simp

private theorem EInterp_orun_snoc {N : ℕ} (env : UO → ZMod (2 ^ N)) (L : List (OInstr UO))
    (i : OInstr UO) : orun env (L ++ [i]) = orun env L ++ [ostep env (orun env L) i] := by
  simp [orun, List.foldl_append]

/-- The state after `n` steps. -/
private def EInterp_st (ev : List ℕ → ℕ → List ℕ → Option ℕ) (p : EPrep) (P : List (OInstr UO))
    (n : ℕ) : ESt :=
  (p, (P.drop n).map onats, (orun (eEnv ev p) (P.take n)).map ZMod.val)

private theorem EInterp_next (ev : List ℕ → ℕ → List ℕ → Option ℕ) (p : EPrep)
    (P : List (OInstr UO)) (n : ℕ) :
    Stepped.next (slpEM ev) (EInterp_st ev p P n) = EInterp_st ev p P (n + 1) := by
  unfold Stepped.next
  rcases lt_or_ge n P.length with hj | hj
  · have hd : P.drop n = P[n] :: P.drop (n + 1) := List.drop_eq_getElem_cons hj
    have ho : (slpEM ev).out (EInterp_st ev p P n) = none := by
      change slpEOut _ = _; unfold slpEOut EInterp_st; rw [if_neg]; rw [hd]; simp [hj]
    rw [ho]
    change slpEStep ev _ = _
    unfold slpEStep EInterp_st
    simp only [hd, List.map_cons]
    rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
      EInterp_orun_snoc, List.map_append, List.map_singleton, EInterp_exec]
  · have ho : (slpEM ev).out (EInterp_st ev p P n) =
        some (((orun (eEnv ev p) (P.take n)).map ZMod.val).getLastD 0) := by
      change slpEOut _ = _; unfold slpEOut EInterp_st; rw [if_pos]; simp [List.drop_eq_nil_of_le hj]
    rw [ho]
    unfold EInterp_st
    rw [List.drop_eq_nil_of_le hj, List.drop_eq_nil_of_le (by omega : P.length ≤ n + 1),
      List.take_of_length_le hj, List.take_of_length_le (by omega : P.length ≤ n + 1)]

private theorem EInterp_run (ev : List ℕ → ℕ → List ℕ → Option ℕ) (p : EPrep) (S : Shape)
    (P : List (OInstr UO)) (hS : sdata S = p.sd) (hP : ∀ i ∈ P, LeafOK S i) (n : ℕ) :
    (slpEM ev).run (p, encNats (P.flatMap onats)) n = EInterp_st ev p P n := by
  induction n with
  | zero =>
    change slpEInit _ = _
    unfold slpEInit EInterp_st
    simp only [RingCSP.Group3.decNats_encNats, ← hS, parseInstrs_onats S P hP]
    simp [orun]
  | succ n ih =>
    unfold Stepped.run at *
    rw [Function.iterate_succ_apply', ih, EInterp_next]

private theorem EInterp_out (ev : List ℕ → ℕ → List ℕ → Option ℕ) (p : EPrep)
    (P : List (OInstr UO)) :
    (slpEM ev).out (EInterp_st ev p P P.length) =
      some ((orun (eEnv ev p) P).getLastD 0).val := by
  change slpEOut _ = _
  unfold slpEOut EInterp_st
  rw [if_pos (by simp)]
  rw [List.take_length, show (0 : ℕ) = ZMod.val (0 : ZMod (2 ^ p.N)) from ZMod.val_zero.symm,
    List.getLastD_map]

private theorem EInterp_size_nats (l : List ℕ) : size l ≤ 2 * (encNats l).length + 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx : (encNat x).length = 2 * Nat.size x + 1 := by
      simp [encNat, Nat.size_eq_bits_len]; ring
    simp only [size_list, List.map_cons, List.sum_cons, size_nat] at ih ⊢
    simp only [encNats, List.flatMap_cons, List.length_append] at ih ⊢
    rw [hx]; omega

private theorem EInterp_size_instrs (P : List (OInstr UO)) :
    size (P.map onats) ≤ 2 * (encNats (P.flatMap onats)).length + 2 * P.length + 1 := by
  induction P with
  | nil => simp
  | cons i P ih =>
    have hi := EInterp_size_nats (onats i)
    simp only [size_list, List.map_cons, List.sum_cons] at ih hi ⊢
    simp only [List.flatMap_cons, encNats, List.flatMap_append, List.length_append,
      List.length_cons] at ih hi ⊢
    omega

private theorem EInterp_size_regs {N : ℕ} (L : List (ZMod (2 ^ N))) :
    size (L.map ZMod.val) ≤ L.length * (N + 2) + 1 := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have hx : Nat.size x.val ≤ N := Nat.size_le.mpr (ZMod.val_lt x)
    simp only [size_list, List.map_cons, List.sum_cons, size_nat, List.length_cons] at ih ⊢
    nlinarith

private theorem EInterp_size_drop (L : List (List ℕ)) (j : ℕ) : size (L.drop j) ≤ size L := by
  rw [size_list, size_list, List.map_drop]
  have := List.sum_take_add_sum_drop (L.map fun x => size x + 1) j
  omega

private theorem EInterp_size_st (ev : List ℕ → ℕ → List ℕ → Option ℕ) (p : EPrep)
    (P : List (OInstr UO)) (n : ℕ) :
    size (EInterp_st ev p P n) ≤
      8 * (size p + (encNats (P.flatMap onats)).length + P.length + p.N + 1) ^ 2 := by
  have h2 := EInterp_size_drop (P.map onats) n
  have h3 := EInterp_size_instrs P
  have h4 := EInterp_size_regs (orun (eEnv ev p) (P.take n))
  have h5 : (orun (eEnv ev p) (P.take n)).length ≤ P.length := by
    rw [EInterp_orun_len, List.length_take]; omega
  have hs : size (EInterp_st ev p P n) = size p + size ((P.drop n).map onats) +
      size ((orun (eEnv ev p) (P.take n)).map ZMod.val) := by
    simp only [EInterp_st, size_prod]; omega
  rw [hs, List.map_drop]
  have h6 : (orun (eEnv ev p) (P.take n)).length * (p.N + 2) ≤ P.length * (p.N + 2) :=
    Nat.mul_le_mul_right _ h5
  set X := size p + (encNats (P.flatMap onats)).length + P.length + p.N + 1 with hX
  have hPN : P.length * p.N ≤ X ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hXX : X ≤ X ^ 2 := by rw [sq]; exact Nat.le_mul_self X
  have h7 : P.length * (p.N + 2) = P.length * p.N + 2 * P.length := by ring
  omega

/-- **E04.** -/
theorem slpEM_runs : ∃ a : ℕ, ∀ (ev : List ℕ → ℕ → List ℕ → Option ℕ) (p : EPrep) (S : Shape)
    (P : List (OInstr UO)), sdata S = p.sd → (∀ i ∈ P, LeafOK S i) →
    (slpEM ev).Runs (p, encNats (P.flatMap onats)) P.length
      (a * (size p + (encNats (P.flatMap onats)).length + P.length + p.N + 1) ^ 2)
      ((orun (eEnv ev p) P).getLastD 0).val := by
  refine ⟨8, fun ev p S P hS hP => Stepped.runs_of_run ?_ fun n => ?_⟩
  · rw [EInterp_run ev p S P hS hP, EInterp_out]
  · rw [EInterp_run ev p S P hS hP]; exact EInterp_size_st ev p P n

end RingCSP.Cont
