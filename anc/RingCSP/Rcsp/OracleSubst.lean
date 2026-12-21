module

public import RingCSP.Rcsp.OracleBasic

@[expose] public section

namespace RingCSP.Rcsp

variable {O : Type}

/-! ### Helpers

The translation is interleaved: instruction `k` of the program of `v` becomes a block of
instructions. For `eval o'` the block is the (shifted) program of `g o'`, then a `zero`, then
`add` of the last result of that program and the `zero`; for other instructions the block is the
instruction with its operands redirected to the registers holding the earlier results. -/

private def shiftI {B : Type} (k : ℕ) : OInstr B → OInstr B
  | .zero => .zero
  | .one => .one
  | .neg i => .neg (i + k)
  | .add i j => .add (i + k) (j + k)
  | .mul i j => .mul (i + k) (j + k)
  | .eval o => .eval o

/-- Run a program after the registers `regs` (same as `orun` when `regs = []`). -/
private def sRunF {A R : Type} [CommRing R] (env : A → R) (regs : List R)
    (P : List (OInstr A)) : List R :=
  P.foldl (fun regs ins => regs ++ [ostep env regs ins]) regs

private theorem sRunF_nil {A R : Type} [CommRing R] (env : A → R) (regs : List R) :
    sRunF env regs [] = regs := rfl

private theorem sRunF_cons {A R : Type} [CommRing R] (env : A → R) (regs : List R)
    (ins : OInstr A) (P : List (OInstr A)) :
    sRunF env regs (ins :: P) = sRunF env (regs ++ [ostep env regs ins]) P := rfl

private theorem sRunF_append {A R : Type} [CommRing R] (env : A → R) (regs : List R)
    (P Q : List (OInstr A)) : sRunF env regs (P ++ Q) = sRunF env (sRunF env regs P) Q := by
  unfold sRunF
  rw [List.foldl_append]

private theorem sRunF_length {A R : Type} [CommRing R] (env : A → R) (P : List (OInstr A))
    (regs : List R) : (sRunF env regs P).length = regs.length + P.length := by
  induction P generalizing regs with
  | nil => rfl
  | cons ins P ih =>
    rw [sRunF_cons, ih]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

private theorem sRunF_prefix {A R : Type} [CommRing R] (env : A → R) (P : List (OInstr A))
    (regs : List R) : ∃ X : List R, sRunF env regs P = regs ++ X := by
  induction P generalizing regs with
  | nil => exact ⟨[], by simp [sRunF_nil]⟩
  | cons ins P ih =>
    obtain ⟨X, hX⟩ := ih (regs ++ [ostep env regs ins])
    exact ⟨[ostep env regs ins] ++ X, by rw [sRunF_cons, hX]; simp⟩

private theorem getD_shift {R : Type} (regs X : List R) (k i : ℕ) (hk : regs.length = k)
    (d : R) : (regs ++ X).getD (i + k) d = X.getD i d := by
  rw [List.getD_append_right _ _ _ _ (by omega)]
  congr 1
  omega

private theorem ostep_shift {A R : Type} [CommRing R] (env : A → R) (regs X : List R)
    (ins : OInstr A) (k : ℕ) (hk : regs.length = k) :
    ostep env (regs ++ X) (shiftI k ins) = ostep env X ins := by
  cases ins with
  | zero => rfl
  | one => rfl
  | neg i => simp only [shiftI, ostep, getD_shift regs X k i hk]
  | add i j => simp only [shiftI, ostep, getD_shift regs X k i hk, getD_shift regs X k j hk]
  | mul i j => simp only [shiftI, ostep, getD_shift regs X k i hk, getD_shift regs X k j hk]
  | eval o => rfl

private theorem sRunF_shift {A R : Type} [CommRing R] (env : A → R) (regs : List R) (k : ℕ)
    (hk : regs.length = k) (Q : List (OInstr A)) (X : List R) :
    sRunF env (regs ++ X) (Q.map (shiftI k)) = regs ++ sRunF env X Q := by
  induction Q generalizing X with
  | nil => simp [sRunF_nil]
  | cons ins Q ih =>
    rw [List.map_cons, sRunF_cons, ostep_shift env regs X ins k hk, List.append_assoc, ih,
      sRunF_cons]

private theorem getD_of_getLast? {α : Type} (l : List α) (x d : α)
    (h : l.getLast? = some x) : l.getD (l.length - 1) d = x := by
  rw [List.getLast?_eq_getElem?] at h
  simp [List.getD_eq_getElem?_getD, h]

private theorem getLast?_eq_getD {α : Type} (l : List α) (d : α) (h : l ≠ []) :
    l.getLast? = some (l.getD (l.length - 1) d) := by
  have hl : 0 < l.length := List.length_pos_iff.mpr h
  rw [List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega)]
  simp

private theorem getD_snoc {R : Type} (l : List R) (x d : R) :
    (l ++ [x]).getD l.length d = x := by
  simp

/-- Redirect an instruction of the source program: operands refer to the registers `pos`. -/
private def sRemap {A B : Type} (n : ℕ) (pos : List ℕ) : OInstr A → OInstr B
  | .zero => .zero
  | .one => .one
  | .neg i => .neg (pos.getD i n)
  | .add i j => .add (pos.getD i n) (pos.getD j n)
  | .mul i j => .mul (pos.getD i n) (pos.getD j n)
  | .eval _ => .zero

/-- The block emitted for one instruction, when `n` results precede it. -/
private def sPiece {A B : Type} (prog : A → List (OInstr B)) (n : ℕ) (pos : List ℕ) :
    OInstr A → List (OInstr B)
  | .eval o => (prog o).map (shiftI n) ++
      [.zero, .add (n + (prog o).length - 1) (n + (prog o).length)]
  | ins => [sRemap n pos ins]

/-- Translate a program, given `n` preceding results and the registers `pos` of its results. -/
private def sTrans {A B : Type} (prog : A → List (OInstr B)) :
    ℕ → List ℕ → List (OInstr A) → List (OInstr B) × List ℕ
  | _, pos, [] => ([], pos)
  | n, pos, ins :: P =>
    (sPiece prog n pos ins ++
        (sTrans prog (n + (sPiece prog n pos ins).length)
          (pos ++ [n + (sPiece prog n pos ins).length - 1]) P).1,
      (sTrans prog (n + (sPiece prog n pos ins).length)
          (pos ++ [n + (sPiece prog n pos ins).length - 1]) P).2)

private theorem sPiece_len_le {A B : Type} (prog : A → List (OInstr B)) (t : ℕ)
    (hq : ∀ a, (prog a).length ≤ t) (n : ℕ) (pos : List ℕ) (ins : OInstr A) :
    (sPiece prog n pos ins).length ≤ t + 2 := by
  cases ins with
  | eval o =>
    have := hq o
    simp only [sPiece, List.length_append, List.length_map, List.length_cons,
      List.length_nil]
    omega
  | zero => simp [sPiece]
  | one => simp [sPiece]
  | neg i => simp [sPiece]
  | add i j => simp [sPiece]
  | mul i j => simp [sPiece]

private theorem sPiece_len_pos {A B : Type} (prog : A → List (OInstr B)) (n : ℕ)
    (pos : List ℕ) (ins : OInstr A) : 1 ≤ (sPiece prog n pos ins).length := by
  cases ins with
  | eval o => simp [sPiece]
  | zero => simp [sPiece]
  | one => simp [sPiece]
  | neg i => simp [sPiece]
  | add i j => simp [sPiece]
  | mul i j => simp [sPiece]

private theorem sTrans_len {A B : Type} (prog : A → List (OInstr B)) (t : ℕ)
    (hq : ∀ a, (prog a).length ≤ t) (P : List (OInstr A)) :
    ∀ (n : ℕ) (pos : List ℕ), (sTrans prog n pos P).1.length ≤ P.length * (t + 2) := by
  induction P with
  | nil => intro n pos; simp [sTrans]
  | cons ins P ih =>
    intro n pos
    simp only [sTrans, List.length_append, List.length_cons]
    have h1 := sPiece_len_le prog t hq n pos ins
    have h2 := ih (n + (sPiece prog n pos ins).length)
      (pos ++ [n + (sPiece prog n pos ins).length - 1])
    have h3 : (P.length + 1) * (t + 2) = P.length * (t + 2) + (t + 2) := by ring
    linarith

private theorem getD_default' {R : Type} (l : List R) (d : R) (i : ℕ) (h : l.length ≤ i) :
    l.getD i d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

/-- Operands of a redirected instruction read the right registers. -/
private theorem sOpnd {R : Type} [CommRing R] (regs vals : List R) (pos : List ℕ) (n : ℕ)
    (hn : regs.length = n) (hpv : pos.length = vals.length)
    (hval : ∀ i < pos.length, regs.getD (pos.getD i 0) 0 = vals.getD i 0) (i : ℕ) :
    regs.getD (pos.getD i n) 0 = vals.getD i 0 := by
  by_cases h : i < pos.length
  · have e : pos.getD i n = pos.getD i 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    rw [e]
    exact hval i h
  · have h1 : vals.getD i 0 = 0 := getD_default' vals 0 i (by omega)
    have h2 : pos.getD i n = n := getD_default' pos n i (by omega)
    have h3 : regs.getD n 0 = 0 := getD_default' regs 0 n (by omega)
    rw [h1, h2, h3]

/-- The block of one instruction computes its value (last result). -/
private theorem sPiece_val {A B R : Type} [CommRing R] (prog : A → List (OInstr B))
    (env : B → R) (env' : A → R)
    (hprog : ∀ a, (sRunF env [] (prog a)).getLast? = some (env' a))
    (ins : OInstr A) (n : ℕ) (pos : List ℕ) (regs vals : List R) (hn : regs.length = n)
    (hpv : pos.length = vals.length)
    (hval : ∀ i < pos.length, regs.getD (pos.getD i 0) 0 = vals.getD i 0) :
    (sRunF env regs (sPiece prog n pos ins)).getD
      (n + (sPiece prog n pos ins).length - 1) 0 = ostep env' vals ins := by
  have opnd := sOpnd regs vals pos n hn hpv hval
  subst hn
  cases ins with
  | eval o =>
    have hne : prog o ≠ [] := by
      intro h
      have := hprog o
      rw [h] at this
      simp [sRunF_nil] at this
    have hlpos : 0 < (prog o).length := List.length_pos_iff.mpr hne
    have hYlen : (sRunF env [] (prog o)).length = (prog o).length := by
      rw [sRunF_length]; simp
    have hYget : (sRunF env [] (prog o)).getD ((prog o).length - 1) 0 = env' o := by
      rw [← hYlen]
      exact getD_of_getLast? _ _ _ (hprog o)
    have hsh : sRunF env regs ((prog o).map (shiftI regs.length)) =
        regs ++ sRunF env [] (prog o) := by
      have := sRunF_shift env regs regs.length rfl (prog o) []
      rwa [List.append_nil] at this
    have hunf : sPiece prog regs.length pos (.eval o) =
        (prog o).map (shiftI regs.length) ++
          [.zero, .add (regs.length + (prog o).length - 1) (regs.length + (prog o).length)] :=
      rfl
    have hW : regs.length + (sPiece prog regs.length pos (.eval o)).length - 1 =
        ((regs ++ sRunF env [] (prog o)) ++
          [ostep env (regs ++ sRunF env [] (prog o)) (OInstr.zero : OInstr B)]).length := by
      rw [hunf]
      simp [hYlen]
    rw [hW, hunf, sRunF_append, hsh, sRunF_cons, sRunF_cons, sRunF_nil, getD_snoc]
    show ((regs ++ sRunF env [] (prog o)) ++
          [ostep env (regs ++ sRunF env [] (prog o)) (OInstr.zero : OInstr B)]).getD
            (regs.length + (prog o).length - 1) 0 +
        ((regs ++ sRunF env [] (prog o)) ++
          [ostep env (regs ++ sRunF env [] (prog o)) (OInstr.zero : OInstr B)]).getD
            (regs.length + (prog o).length) 0 = env' o
    have hb : ((regs ++ sRunF env [] (prog o)) ++
          [ostep env (regs ++ sRunF env [] (prog o)) (OInstr.zero : OInstr B)]).getD
            (regs.length + (prog o).length) 0 = 0 := by
      rw [show regs.length + (prog o).length = (regs ++ sRunF env [] (prog o)).length by
        simp [hYlen]]
      rw [getD_snoc]
      rfl
    have ha : ((regs ++ sRunF env [] (prog o)) ++
          [ostep env (regs ++ sRunF env [] (prog o)) (OInstr.zero : OInstr B)]).getD
            (regs.length + (prog o).length - 1) 0 = env' o := by
      rw [List.getD_append _ _ _ _ (by simp [hYlen]; omega)]
      rw [show regs.length + (prog o).length - 1 = ((prog o).length - 1) + regs.length by omega,
        getD_shift regs (sRunF env [] (prog o)) regs.length ((prog o).length - 1) rfl]
      exact hYget
    rw [ha, hb, add_zero]
  | zero => simp [sPiece, sRemap, sRunF_cons, sRunF_nil, ostep]
  | one => simp [sPiece, sRemap, sRunF_cons, sRunF_nil, ostep]
  | neg i =>
    simp only [sPiece, sRemap, sRunF_cons, sRunF_nil, List.length_singleton]
    rw [show regs.length + 1 - 1 = regs.length by omega, getD_snoc]
    simp only [ostep, opnd]
  | add i j =>
    simp only [sPiece, sRemap, sRunF_cons, sRunF_nil, List.length_singleton]
    rw [show regs.length + 1 - 1 = regs.length by omega, getD_snoc]
    simp only [ostep, opnd]
  | mul i j =>
    simp only [sPiece, sRemap, sRunF_cons, sRunF_nil, List.length_singleton]
    rw [show regs.length + 1 - 1 = regs.length by omega, getD_snoc]
    simp only [ostep, opnd]

/-- Main invariant of the translation, by induction on the source program. -/
private theorem sTrans_inv {A B R : Type} [CommRing R] (prog : A → List (OInstr B))
    (env : B → R) (env' : A → R)
    (hprog : ∀ a, (sRunF env [] (prog a)).getLast? = some (env' a))
    (P : List (OInstr A)) :
    ∀ (n : ℕ) (pos : List ℕ) (regs vals : List R), regs.length = n → pos.length = vals.length →
      (∀ i < pos.length, pos.getD i 0 < n) →
      (∀ i < pos.length, regs.getD (pos.getD i 0) 0 = vals.getD i 0) →
      (∀ k, pos.getLast? = some k → k + 1 = n) →
      (sTrans prog n pos P).2.length = (sRunF env' vals P).length ∧
      (∀ i < (sTrans prog n pos P).2.length, (sTrans prog n pos P).2.getD i 0 <
        (sRunF env regs (sTrans prog n pos P).1).length) ∧
      (∀ i < (sTrans prog n pos P).2.length,
        (sRunF env regs (sTrans prog n pos P).1).getD ((sTrans prog n pos P).2.getD i 0) 0 =
          (sRunF env' vals P).getD i 0) ∧
      (∀ k, (sTrans prog n pos P).2.getLast? = some k →
        k + 1 = (sRunF env regs (sTrans prog n pos P).1).length) := by
  induction P with
  | nil =>
    intro n pos regs vals hn hpv hlt hval hlast
    simp only [sTrans, sRunF_nil]
    refine ⟨hpv, ?_, hval, ?_⟩
    · intro i hi
      rw [hn]
      exact hlt i hi
    · intro k hk
      rw [hn]
      exact hlast k hk
  | cons ins P ih =>
    intro n pos regs vals hn hpv hlt hval hlast
    have hpc1 := sPiece_len_pos prog n pos ins
    have hv := sPiece_val prog env env' hprog ins n pos regs vals hn hpv hval
    obtain ⟨X, hX⟩ := sRunF_prefix env (sPiece prog n pos ins) regs
    have hstab : ∀ i < n, (sRunF env regs (sPiece prog n pos ins)).getD i 0 = regs.getD i 0 := by
      intro i hi
      rw [hX, List.getD_append _ _ _ _ (by omega)]
    have hregs1 : (sRunF env regs (sPiece prog n pos ins)).length =
        n + (sPiece prog n pos ins).length := by
      rw [sRunF_length, hn]
    have hlt' : ∀ i < (pos ++ [n + (sPiece prog n pos ins).length - 1]).length,
        (pos ++ [n + (sPiece prog n pos ins).length - 1]).getD i 0 <
          n + (sPiece prog n pos ins).length := by
      intro i hi
      rw [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_or_ge i pos.length with h | h
      · rw [List.getD_append _ _ _ _ h]
        have := hlt i h
        omega
      · have hi' : i = pos.length := by omega
        subst hi'
        rw [getD_snoc]
        omega
    have hval' : ∀ i < (pos ++ [n + (sPiece prog n pos ins).length - 1]).length,
        (sRunF env regs (sPiece prog n pos ins)).getD
            ((pos ++ [n + (sPiece prog n pos ins).length - 1]).getD i 0) 0 =
          (vals ++ [ostep env' vals ins]).getD i 0 := by
      intro i hi
      rw [List.length_append, List.length_singleton] at hi
      rcases Nat.lt_or_ge i pos.length with h | h
      · rw [List.getD_append _ _ _ _ h, hstab _ (hlt i h), hval i h,
          List.getD_append _ _ _ _ (by omega)]
      · have hi' : i = pos.length := by omega
        subst hi'
        rw [getD_snoc, hpv, getD_snoc]
        exact hv
    have hlast' : ∀ k, (pos ++ [n + (sPiece prog n pos ins).length - 1]).getLast? = some k →
        k + 1 = n + (sPiece prog n pos ins).length := by
      intro k hk
      simp at hk
      omega
    have key := ih (n + (sPiece prog n pos ins).length)
      (pos ++ [n + (sPiece prog n pos ins).length - 1])
      (sRunF env regs (sPiece prog n pos ins)) (vals ++ [ostep env' vals ins])
      hregs1 (by simp [hpv]) hlt' hval' hlast'
    have e : sTrans prog n pos (ins :: P) =
        (sPiece prog n pos ins ++
          (sTrans prog (n + (sPiece prog n pos ins).length)
            (pos ++ [n + (sPiece prog n pos ins).length - 1]) P).1,
         (sTrans prog (n + (sPiece prog n pos ins).length)
            (pos ++ [n + (sPiece prog n pos ins).length - 1]) P).2) := by
      simp only [sTrans]
    rw [e, sRunF_append, sRunF_cons]
    exact key

/-- Substitution: a program of `v` over `O'` and programs of the values `g o'` over `O`. -/
theorem OCost.subst {O' : Type} {v : OVal O'} {T : ℕ} (hv : OCost v T) {g : O' → OVal O}
    {t : ℕ} (hg : ∀ o', OCost (g o') t) : OCost (OVal.subst v g) (T * (t + 2) + 2) := by
  obtain ⟨P, hPc, hPl⟩ := hv
  have hQ : ∀ o' : O', ∃ Q : List (OInstr O), OComputes Q (g o') ∧ Q.length ≤ t :=
    fun o' => hg o'
  choose Q hQc hQl using hQ
  refine ⟨(sTrans Q 0 [] P).1, ?_, ?_⟩
  · intro R _ env
    show (sRunF env [] (sTrans Q 0 [] P).1).getLast? = some (v R (fun o' => g o' R env))
    have hprog : ∀ a, (sRunF env [] (Q a)).getLast? = some ((fun o' => g o' R env) a) :=
      fun a => hQc a R env
    obtain ⟨h1, _, h3, h4⟩ := sTrans_inv Q env (fun o' => g o' R env) hprog P 0 [] [] []
      rfl rfl (by simp) (by simp) (by simp)
    have hPv : (sRunF (fun o' => g o' R env) [] P).getLast? =
        some (v R (fun o' => g o' R env)) :=
      hPc R (fun o' => g o' R env)
    have hYne : sRunF (fun o' => g o' R env) [] P ≠ [] := by
      intro h
      rw [h] at hPv
      simp at hPv
    have hpf : (sTrans Q 0 [] P).2 ≠ [] := by
      intro h
      apply hYne
      apply List.eq_nil_of_length_eq_zero
      have := h1
      rw [h] at this
      simpa using this.symm
    have hk := h4 _ (getLast?_eq_getD _ 0 hpf)
    have hXne : sRunF env [] (sTrans Q 0 [] P).1 ≠ [] := by
      intro h
      rw [h] at hk
      simp at hk
    have hidx : (sTrans Q 0 [] P).2.length - 1 < (sTrans Q 0 [] P).2.length := by
      have := List.length_pos_iff.mpr hpf
      omega
    have hval3 := h3 _ hidx
    have hYlast := getD_of_getLast? _ _ 0 hPv
    rw [getLast?_eq_getD _ 0 hXne]
    congr 1
    rw [show (sRunF env [] (sTrans Q 0 [] P).1).length - 1 =
        (sTrans Q 0 [] P).2.getD ((sTrans Q 0 [] P).2.length - 1) 0 by omega, hval3, h1]
    exact hYlast
  · have hl := sTrans_len Q t hQl P 0 []
    exact le_trans hl (le_trans (Nat.mul_le_mul_right _ hPl) (Nat.le_add_right _ _))

end RingCSP.Rcsp
