module

public import RingCSP.WR.WRDefs
public import RingCSP.Prog.Translate
public import RingCSP.Prog.RunO

@[expose] public section

namespace RingCSP.WR

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate Finset

variable {Q : Type}

private theorem WRO1_getD_append_shift {α : Type} (regs acc : List α) (d : α) (i : ℕ) :
    (regs ++ acc).getD (i + regs.length) d = acc.getD i d := by
  rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel]

private theorem WRO1_oStep_shift {R : Type} [CommRing R] (h : Q → R) (regs acc : List R)
    (ins : OInstr Q) :
    RingCSP.Prog.oStep h (regs ++ acc) (oshiftI regs.length ins) =
      regs ++ RingCSP.Prog.oStep h acc ins := by
  cases ins <;> simp only [RingCSP.Prog.oStep, oshiftI, List.append_assoc, WRO1_getD_append_shift]

private theorem WRO1_foldl_shift {R : Type} [CommRing R] (h : Q → R) (P : List (OInstr Q))
    (regs acc : List R) (k : ℕ) (hk : k = regs.length) :
    (oshift k P).foldl (RingCSP.Prog.oStep h) (regs ++ acc) =
      regs ++ P.foldl (RingCSP.Prog.oStep h) acc := by
  subst hk
  induction P generalizing acc with
  | nil => rfl
  | cons ins P ih =>
    have e : oshift regs.length (ins :: P) = oshiftI regs.length ins :: oshift regs.length P :=
      rfl
    simp only [e, List.foldl_cons, WRO1_oStep_shift]
    exact ih _

@[simp] theorem length_oshift (k : ℕ) (P : List (OInstr Q)) : (oshift k P).length = P.length := by
  simp [oshift]

theorem length_runO (R : Type) [CommRing R] (h : Q → R) (P : List (OInstr Q)) :
    (runO R h P).length = P.length := by
  rw [RingCSP.Prog.runO_eq_foldl, RingCSP.Prog.Bit.length_foldl_oStep]
  simp

/-- Running `P` and then `P'` shifted by `|P|` gives the results of `P`, then those of `P'`. -/
theorem runO_append_oshift (R : Type) [CommRing R] (h : Q → R) (P P' : List (OInstr Q)) :
    runO R h (P ++ oshift P.length P') = runO R h P ++ runO R h P' := by
  simp only [RingCSP.Prog.runO_eq_foldl]
  rw [List.foldl_append]
  have hl : (P.foldl (RingCSP.Prog.oStep h) []).length = P.length := by
    rw [RingCSP.Prog.Bit.length_foldl_oStep]; simp
  have := WRO1_foldl_shift h P' (P.foldl (RingCSP.Prog.oStep h) []) [] P.length (by rw [hl])
  rwa [List.append_nil] at this

/-- Earlier results are not changed by appending instructions. -/
theorem getD_runO_append (R : Type) [CommRing R] (h : Q → R) (P P' : List (OInstr Q)) {i : ℕ}
    (hi : i < P.length) : (runO R h (P ++ P')).getD i 0 = (runO R h P).getD i 0 := by
  simp only [RingCSP.Prog.runO_eq_foldl]
  rw [List.foldl_append]
  apply RingCSP.Prog.Bit.getD_foldl_oStep
  rw [RingCSP.Prog.Bit.length_foldl_oStep]
  simpa using hi

theorem OComputes.getD_last {P : List (OInstr Q)} {v : OVal Q} (hP : OComputes P v)
    (R : Type) [CommRing R] (h : Q → R) : (runO R h P).getD (P.length - 1) 0 = v R h := by
  have h1 := hP R h
  rw [List.getLast?_eq_getElem?, length_runO] at h1
  rw [List.getD_eq_getElem?_getD, h1]
  simp

theorem OComputes.ne_nil {P : List (OInstr Q)} {v : OVal Q} (hP : OComputes P v) : P ≠ [] := by
  rintro rfl
  have h1 := hP ℤ (fun _ => 0)
  simp [runO] at h1

theorem ocomputes_zero : OComputes ([.zero] : List (OInstr Q)) (fun _ _ _ => 0) := by
  unfold OComputes
  intro R _ h
  simp [runO]

theorem ocomputes_one : OComputes ([.one] : List (OInstr Q)) (fun _ _ _ => 1) := by
  unfold OComputes
  intro R _ h
  simp [runO]

theorem ocomputes_query (q : Q) : OComputes ([.query q] : List (OInstr Q)) (fun _ _ h => h q) := by
  unfold OComputes
  intro R _ h
  simp [runO]

@[simp] theorem length_ounop (op : ℕ → OInstr Q) (P : List (OInstr Q)) :
    (ounop op P).length = P.length + 1 := by
  simp [ounop]

@[simp] theorem length_obinop (op : ℕ → ℕ → OInstr Q) (P P' : List (OInstr Q)) :
    (obinop op P P').length = P.length + P'.length + 1 := by
  simp [obinop]; omega

/-- The last result of `X ++ [add i j]` is the sum of the entries `i` and `j` of `X`. -/
private theorem WRO1_runO_snoc_add (R : Type) [CommRing R] (h : Q → R) (X : List (OInstr Q))
    (i j : ℕ) :
    runO R h (X ++ [.add i j]) = runO R h X ++ [(runO R h X).getD i 0 + (runO R h X).getD j 0] := by
  simp only [RingCSP.Prog.runO_eq_foldl, List.foldl_append]
  rfl

private theorem WRO1_runO_snoc_mul (R : Type) [CommRing R] (h : Q → R) (X : List (OInstr Q))
    (i j : ℕ) :
    runO R h (X ++ [.mul i j]) = runO R h X ++ [(runO R h X).getD i 0 * (runO R h X).getD j 0] := by
  simp only [RingCSP.Prog.runO_eq_foldl, List.foldl_append]
  rfl

/-- The two entries that `obinop` reads, in the run of `P ++ oshift |P| P'`. -/
private theorem WRO1_entries {P P' : List (OInstr Q)} {a b : OVal Q} (hP : OComputes P a)
    (hP' : OComputes P' b) (R : Type) [CommRing R] (h : Q → R) :
    (runO R h (P ++ oshift P.length P')).getD (P.length - 1) 0 = a R h ∧
      (runO R h (P ++ oshift P.length P')).getD (P.length + P'.length - 1) 0 = b R h := by
  have hp := List.length_pos_of_ne_nil hP.ne_nil
  have hq := List.length_pos_of_ne_nil hP'.ne_nil
  constructor
  · have hlt : P.length - 1 < (runO R h P).length := by rw [length_runO]; omega
    rw [runO_append_oshift, List.getD_append _ _ _ _ hlt, hP.getD_last R h]
  · have hge : (runO R h P).length ≤ P.length + P'.length - 1 := by
      rw [length_runO]; omega
    rw [runO_append_oshift, List.getD_append_right _ _ _ _ hge, length_runO]
    have e : P.length + P'.length - 1 - P.length = P'.length - 1 := by omega
    rw [e, hP'.getD_last R h]

theorem OComputes.ounop_neg {P : List (OInstr Q)} {a : OVal Q} (hP : OComputes P a) :
    OComputes (ounop .neg P) (fun R _ h => -a R h) := by
  unfold OComputes
  intro R _ h
  have key : runO R h (ounop .neg P) = runO R h P ++ [-((runO R h P).getD (P.length - 1) 0)] := by
    simp only [ounop, RingCSP.Prog.runO_eq_foldl, List.foldl_append]
    rfl
  rw [key, List.getLast?_concat, hP.getD_last R h]

theorem OComputes.obinop_add {P P' : List (OInstr Q)} {a b : OVal Q} (hP : OComputes P a)
    (hP' : OComputes P' b) : OComputes (obinop .add P P') (fun R _ h => a R h + b R h) := by
  unfold OComputes
  intro R _ h
  unfold obinop
  rw [WRO1_runO_snoc_add, (WRO1_entries hP hP' R h).1,
    (WRO1_entries hP hP' R h).2, List.getLast?_concat]

theorem OComputes.obinop_mul {P P' : List (OInstr Q)} {a b : OVal Q} (hP : OComputes P a)
    (hP' : OComputes P' b) : OComputes (obinop .mul P P') (fun R _ h => a R h * b R h) := by
  unfold OComputes
  intro R _ h
  unfold obinop
  rw [WRO1_runO_snoc_mul, (WRO1_entries hP hP' R h).1,
    (WRO1_entries hP hP' R h).2, List.getLast?_concat]

section Lists

variable {ι : Type} (P : ι → List (OInstr Q))

@[simp] theorem length_osumProg (l : List ι) :
    (osumProg P l).length = (l.map fun i => (P i).length).sum + l.length + 1 := by
  induction l with
  | nil => simp [osumProg]
  | cons i l ih => simp [osumProg, ih]; omega

@[simp] theorem length_oprodProg (l : List ι) :
    (oprodProg P l).length = (l.map fun i => (P i).length).sum + l.length + 1 := by
  induction l with
  | nil => simp [oprodProg]
  | cons i l ih => simp [oprodProg, ih]; omega

variable {P} {v : ι → OVal Q}

theorem ocomputes_osumProg (l : List ι) (h : ∀ i ∈ l, OComputes (P i) (v i)) :
    OComputes (osumProg P l) (fun R _ h => (l.map fun i => v i R h).sum) := by
  induction l with
  | nil => simpa [osumProg] using (ocomputes_zero (Q := Q))
  | cons i l ih =>
    have hi := h i (by simp)
    have hl := ih (fun j hj => h j (by simp [hj]))
    simpa [osumProg] using hi.obinop_add hl

theorem ocomputes_oprodProg (l : List ι) (h : ∀ i ∈ l, OComputes (P i) (v i)) :
    OComputes (oprodProg P l) (fun R _ h => (l.map fun i => v i R h).prod) := by
  induction l with
  | nil => simpa [oprodProg] using (ocomputes_one (Q := Q))
  | cons i l ih =>
    have hi := h i (by simp)
    have hl := ih (fun j hj => h j (by simp [hj]))
    simpa [oprodProg] using hi.obinop_mul hl

end Lists

/-- The program of a weight computes its value. -/
theorem ocomputes_WE_prog (x : WE Q) : OComputes x.prog (fun R _ h => x.ev h) := by
  cases x with
  | zero => exact ocomputes_zero
  | one => exact ocomputes_one
  | q x => exact ocomputes_query x

@[simp] theorem length_WE_prog (x : WE Q) : x.prog.length = 1 := by
  cases x <;> rfl

end RingCSP.WR
