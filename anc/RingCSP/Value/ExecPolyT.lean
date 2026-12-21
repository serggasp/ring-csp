module

public import RingCSP.Value.VDefs
public import RingCSP.Front.PolyTDefs
public import ToTuring.Lib.List3
public import ToTuring.Lib.Table
public import ToTuring.Lib.Unary
public import ToTuring.Lib.Nat2

@[expose] public section

namespace RingCSP.Value

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Unif RingCSP.Rcsp Groundwork

private theorem ExecPolyT_len_getD_nat (l : List ℕ) (i d : ℕ) :
    len (l.getD i d) ≤ len l + len d := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => simp
  | some v =>
    have hm : v ∈ l := List.mem_of_getElem? h
    have := len_le_of_mem hm
    simp only [Option.getD_some]
    omega

private theorem ExecPolyT_idx :
    PolyT fun p : List ℕ × List ℕ × List ℕ => idxQ p.1 p.2.1 p.2.2 := by
  have h : PolyT fun p : List ℕ × List ℕ × List ℕ => p.2.1.foldr
      (fun x acc => p.2.2.getD (p.2.1.countP (fun y => decide (y < x))) 0 + p.1.getD x 1 * acc) 0 := by
    refine PolyT.foldr_add
      (g := fun (p : List ℕ × List ℕ × List ℕ) (x acc : ℕ) => p.2.2.getD (p.2.1.countP (fun y => decide (y < x))) 0 + p.1.getD x 1 * acc)
      (l := fun p : List ℕ × List ℕ × List ℕ => p.2.1) (by fun_prop) (by fun_prop) (by fun_prop)
      ⟨fun n => n + n + 20, (PB.id'.add PB.id').add (PB.const 20), ?_⟩
    intro p c e _
    set y := p.2.2.getD (p.2.1.countP (fun y => decide (y < e))) 0
    set d := p.1.getD e 1
    have h1 : y + d * c ≤ d * c + d * c + y := by omega
    have h2 := len_nat_mono h1
    have h3 := PolyT.len_dbl_add_le (d * c) y
    have h4 := PolyT.len_mul_le d c
    have hy : len y ≤ len p.2.2 + len (0 : ℕ) := ExecPolyT_len_getD_nat _ _ _
    have hd : len d ≤ len p.1 + len (1 : ℕ) := ExecPolyT_len_getD_nat _ _ _
    show len (y + d * c) ≤ len c + (len p + len p + 20)
    have hp1 : len p = len p.1 + len p.2 + 2 := len_pair _ _
    have hp2 : len p.2 = len p.2.1 + len p.2.2 + 2 := len_pair _ _
    have l0 : len (0 : ℕ) = 2 := by rw [len_nat]; rfl
    have l1 : len (1 : ℕ) = 5 := by rw [len_nat]; rfl
    omega
  exact h.congr fun p => rfl

private theorem ExecPolyT_idx' {α : Type} [Enc α] {f g h : α → List ℕ} (hf : PolyT f) (hg : PolyT g)
    (hh : PolyT h) : PolyT fun x => idxQ (f x) (g x) (h x) :=
  PolyT.comp (f := fun p : List ℕ × List ℕ × List ℕ => idxQ p.1 p.2.1 p.2.2)
    (g := fun x => (f x, g x, h x)) ExecPolyT_idx (PolyT.prodMk hf (PolyT.prodMk hg hh))

private theorem ExecPolyT_cost :
    PolyT fun p : List ℕ × List VCon × UO => costQ p.1 p.2.1 p.2.2 := by
  have hr : PolyT fun p : List ℕ × List VCon × UO => p.2.1.getD p.2.2.1 ([], []) := by fun_prop
  have hi : PolyT fun p : List ℕ × List VCon × UO =>
      idxQ p.1 (p.2.1.getD p.2.2.1 ([], [])).1 p.2.2.2 :=
    ExecPolyT_idx' (by fun_prop) (PolyT.fst hr) (by fun_prop)
  have h : PolyT fun p : List ℕ × List VCon × UO =>
      (p.2.1.getD p.2.2.1 ([], [])).2.getD (idxQ p.1 (p.2.1.getD p.2.2.1 ([], [])).1 p.2.2.2) 0 :=
    PolyT.getD (PolyT.snd hr) hi (by fun_prop)
  exact h.congr fun p => rfl

/-- **V12a.** One instruction, with the modulus `2^{min N |pad|}`. -/
theorem execV_polyT :
    PolyT fun a : List Unit × ℕ × ℕ × List ℕ × List VCon × List ℕ × List ℕ =>
      execV (min a.2.1 a.1.length) a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2 := by
  have hpad : Unary fun a : List Unit × ℕ × ℕ × List ℕ × List VCon × List ℕ × List ℕ =>
      a.1.length := Unary.of_length (by fun_prop)
  have hN : PolyT fun a : List Unit × ℕ × ℕ × List ℕ × List VCon × List ℕ × List ℕ =>
      min a.2.1 a.1.length := by fun_prop
  have hP : PolyT fun a : List Unit × ℕ × ℕ × List ℕ × List VCon × List ℕ × List ℕ =>
      2 ^ min a.2.1 a.1.length :=
    PolyT.two_pow (Unary.of_le hpad hN fun a => min_le_right _ _)
  have hC : PolyT fun a : List Unit × ℕ × ℕ × List ℕ × List VCon × List ℕ × List ℕ =>
      costQ a.2.2.2.1 a.2.2.2.2.1 ((a.2.2.2.2.2.2.drop 1).headD 0, a.2.2.2.2.2.2.drop 2) :=
    PolyT.comp (f := fun p : List ℕ × List VCon × UO => costQ p.1 p.2.1 p.2.2)
      (g := fun a : List Unit × ℕ × ℕ × List ℕ × List VCon × List ℕ × List ℕ =>
        (a.2.2.2.1, a.2.2.2.2.1, ((a.2.2.2.2.2.2.drop 1).headD 0, a.2.2.2.2.2.2.drop 2)))
      ExecPolyT_cost (by fun_prop)
  have hKC : PolyT fun a : List Unit × ℕ × ℕ × List ℕ × List VCon × List ℕ × List ℕ =>
      a.2.2.1 * costQ a.2.2.2.1 a.2.2.2.2.1 ((a.2.2.2.2.2.2.drop 1).headD 0, a.2.2.2.2.2.2.drop 2) :=
    PolyT.mul (by fun_prop) hC
  have hE : PolyT fun a : List Unit × ℕ × ℕ × List ℕ × List VCon × List ℕ × List ℕ =>
      2 ^ (if a.2.2.1 * costQ a.2.2.2.1 a.2.2.2.2.1 ((a.2.2.2.2.2.2.drop 1).headD 0, a.2.2.2.2.2.2.drop 2)
        < min a.2.1 a.1.length then a.2.2.1 * costQ a.2.2.2.1 a.2.2.2.2.1
          ((a.2.2.2.2.2.2.drop 1).headD 0, a.2.2.2.2.2.2.drop 2) else 0) := by
    refine PolyT.two_pow (Unary.of_le hpad (PolyT.ite' (PolyT.decide_lt hKC hN) hKC (by fun_prop))
      fun a => ?_)
    split_ifs with h
    · exact h.le.trans (min_le_right _ _)
    · exact Nat.zero_le _
  have hO : PolyT fun a : List Unit × ℕ × ℕ × List ℕ × List VCon × List ℕ × List ℕ =>
      oracleV (min a.2.1 a.1.length) a.2.2.1 a.2.2.2.1 a.2.2.2.2.1
        ((a.2.2.2.2.2.2.drop 1).headD 0, a.2.2.2.2.2.2.drop 2) := by
    refine (PolyT.ite' (PolyT.decide_lt hKC hN) hE (PolyT.const 0)).congr fun a => ?_
    unfold oracleV
    split_ifs <;> rfl
  have hA : PolyT fun a : List Unit × ℕ × ℕ × List ℕ × List VCon × List ℕ × List ℕ =>
      a.2.2.2.2.2.1.getD ((a.2.2.2.2.2.2.drop 1).headD 0) 0 := by fun_prop
  have hB : PolyT fun a : List Unit × ℕ × ℕ × List ℕ × List VCon × List ℕ × List ℕ =>
      a.2.2.2.2.2.1.getD ((a.2.2.2.2.2.2.drop 2).headD 0) 0 := by fun_prop
  have hT : PolyT fun a : List Unit × ℕ × ℕ × List ℕ × List VCon × List ℕ × List ℕ =>
      a.2.2.2.2.2.2.headD 0 := by fun_prop
  have h : PolyT fun a : List Unit × ℕ × ℕ × List ℕ × List VCon × List ℕ × List ℕ =>
      if a.2.2.2.2.2.2.headD 0 = 0 then 0
      else if a.2.2.2.2.2.2.headD 0 = 1 then 1 % 2 ^ min a.2.1 a.1.length
      else if a.2.2.2.2.2.2.headD 0 = 2 then
        (2 ^ min a.2.1 a.1.length - a.2.2.2.2.2.1.getD ((a.2.2.2.2.2.2.drop 1).headD 0) 0 %
          2 ^ min a.2.1 a.1.length) % 2 ^ min a.2.1 a.1.length
      else if a.2.2.2.2.2.2.headD 0 = 3 then
        (a.2.2.2.2.2.1.getD ((a.2.2.2.2.2.2.drop 1).headD 0) 0 +
          a.2.2.2.2.2.1.getD ((a.2.2.2.2.2.2.drop 2).headD 0) 0) % 2 ^ min a.2.1 a.1.length
      else if a.2.2.2.2.2.2.headD 0 = 4 then
        (a.2.2.2.2.2.1.getD ((a.2.2.2.2.2.2.drop 1).headD 0) 0 *
          a.2.2.2.2.2.1.getD ((a.2.2.2.2.2.2.drop 2).headD 0) 0) % 2 ^ min a.2.1 a.1.length
      else oracleV (min a.2.1 a.1.length) a.2.2.1 a.2.2.2.1 a.2.2.2.2.1
        ((a.2.2.2.2.2.2.drop 1).headD 0, a.2.2.2.2.2.2.drop 2) := by
    refine PolyT.ite' (PolyT.decide_eq hT (by fun_prop)) (by fun_prop) ?_
    refine PolyT.ite' (PolyT.decide_eq hT (by fun_prop)) (PolyT.mod (by fun_prop) hP) ?_
    refine PolyT.ite' (PolyT.decide_eq hT (by fun_prop))
      (PolyT.mod (PolyT.sub hP (PolyT.mod hA hP)) hP) ?_
    refine PolyT.ite' (PolyT.decide_eq hT (by fun_prop)) (PolyT.mod (PolyT.add hA hB) hP) ?_
    exact PolyT.ite' (PolyT.decide_eq hT (by fun_prop)) (PolyT.mod (PolyT.mul hA hB) hP) hO
  exact h.congr fun a => rfl

end RingCSP.Value
