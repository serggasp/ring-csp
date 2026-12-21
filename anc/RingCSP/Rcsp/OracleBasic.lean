module

public import RingCSP.Rcsp.Oracle

@[expose] public section

namespace RingCSP.Rcsp

variable {O : Type}

/-! ### Execution helpers (adapted from `RingCSP/SLP.lean`) -/

/-- Run `P` after the results `regs`. -/
private def orunFrom {R : Type} [CommRing R] (env : O → R) (regs : List R)
    (P : List (OInstr O)) : List R :=
  P.foldl (fun regs ins => regs ++ [ostep env regs ins]) regs

private theorem orun_eq {R : Type} [CommRing R] (env : O → R) (P : List (OInstr O)) :
    orun env P = orunFrom env [] P := rfl

private theorem orunFrom_nil {R : Type} [CommRing R] (env : O → R) (regs : List R) :
    orunFrom env regs [] = regs := rfl

private theorem orunFrom_singleton {R : Type} [CommRing R] (env : O → R) (regs : List R)
    (ins : OInstr O) : orunFrom env regs [ins] = regs ++ [ostep env regs ins] := rfl

private theorem orunFrom_cons {R : Type} [CommRing R] (env : O → R) (regs : List R)
    (ins : OInstr O) (P : List (OInstr O)) :
    orunFrom env regs (ins :: P) = orunFrom env (regs ++ [ostep env regs ins]) P := rfl

private theorem orunFrom_append {R : Type} [CommRing R] (env : O → R) (regs : List R)
    (P Q : List (OInstr O)) :
    orunFrom env regs (P ++ Q) = orunFrom env (orunFrom env regs P) Q := by
  simp [orunFrom, List.foldl_append]

private theorem length_orunFrom {R : Type} [CommRing R] (env : O → R) (regs : List R)
    (P : List (OInstr O)) : (orunFrom env regs P).length = regs.length + P.length := by
  induction P generalizing regs with
  | nil => simp [orunFrom_nil]
  | cons ins P ih => rw [orunFrom_cons, ih]; simp; omega

private theorem prefix_orunFrom {R : Type} [CommRing R] (env : O → R) (regs : List R)
    (P : List (OInstr O)) : regs <+: orunFrom env regs P := by
  induction P generalizing regs with
  | nil => exact List.prefix_refl _
  | cons ins P ih => rw [orunFrom_cons]; exact (List.prefix_append _ _).trans (ih _)

private theorem getD_orunFrom {R : Type} [CommRing R] (env : O → R) (regs : List R)
    (P : List (OInstr O)) {i : ℕ} (h : i < regs.length) (d : R) :
    (orunFrom env regs P).getD i d = regs.getD i d := by
  obtain ⟨t, ht⟩ := prefix_orunFrom env regs P
  rw [← ht, List.getD_append _ _ _ _ h]

private theorem length_orun {R : Type} [CommRing R] (env : O → R) (P : List (OInstr O)) :
    (orun env P).length = P.length := by
  rw [orun_eq, length_orunFrom]; simp

/-- Shift all operand indices by `k`. -/
private def oshiftInstr (k : ℕ) : OInstr O → OInstr O
  | .zero => .zero
  | .one => .one
  | .neg i => .neg (i + k)
  | .add i j => .add (i + k) (j + k)
  | .mul i j => .mul (i + k) (j + k)
  | .eval o => .eval o

private def oshift (k : ℕ) (P : List (OInstr O)) : List (OInstr O) := P.map (oshiftInstr k)

private theorem length_oshift (k : ℕ) (P : List (OInstr O)) :
    (oshift k P).length = P.length := by
  simp [oshift]

private theorem ostep_oshiftInstr {R : Type} [CommRing R] (env : O → R) (regs acc : List R)
    (ins : OInstr O) :
    ostep env (regs ++ acc) (oshiftInstr regs.length ins) = ostep env acc ins := by
  have key : ∀ i, (regs ++ acc).getD (i + regs.length) (0 : R) = acc.getD i 0 := by
    intro i
    rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel]
  cases ins <;> simp only [ostep, oshiftInstr, key]

private theorem orunFrom_oshift_append {R : Type} [CommRing R] (env : O → R) (regs acc : List R)
    (Q : List (OInstr O)) :
    orunFrom env (regs ++ acc) (oshift regs.length Q) = regs ++ orunFrom env acc Q := by
  induction Q generalizing acc with
  | nil => simp [oshift, orunFrom_nil]
  | cons ins Q ih =>
    have h := ih (acc ++ [ostep env acc ins])
    simp only [oshift, List.map_cons, orunFrom_cons, ostep_oshiftInstr] at h ⊢
    rw [List.append_assoc]
    exact h

private theorem orunFrom_oshift {R : Type} [CommRing R] (env : O → R) (regs : List R)
    (Q : List (OInstr O)) :
    orunFrom env regs (oshift regs.length Q) = regs ++ orun env Q := by
  have h := orunFrom_oshift_append env regs [] Q
  simpa [orun_eq] using h

/-- Running `P ++ oshift |P| Q` gives the results of `P` followed by those of `Q`. -/
private theorem orun_append_oshift {R : Type} [CommRing R] (env : O → R) (P Q : List (OInstr O)) :
    orun env (P ++ oshift P.length Q) = orun env P ++ orun env Q := by
  rw [orun_eq, orunFrom_append]
  have h := orunFrom_oshift env (orun env P) Q
  rw [length_orun] at h
  exact h

private theorem orun_snoc {R : Type} [CommRing R] (env : O → R) (P : List (OInstr O))
    (ins : OInstr O) :
    orun env (P ++ [ins]) = orun env P ++ [ostep env (orun env P) ins] := by
  rw [orun_eq, orunFrom_append, orunFrom_singleton, ← orun_eq]

private theorem getLast?_iff_getD' {α : Type} {l : List α} (hl : l ≠ []) (a d : α) :
    l.getLast? = some a ↔ l.getD (l.length - 1) d = a := by
  have hlen : l.length - 1 < l.length := by
    have := List.length_pos_of_ne_nil hl; omega
  rw [List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  simp

private theorem OComputes.ne_nil {P : List (OInstr O)} {v : OVal O} (h : OComputes P v) :
    P ≠ [] := by
  rintro rfl
  have := h ℤ (fun _ => 0)
  simp [orun] at this

private theorem OComputes.getD_last {P : List (OInstr O)} {v : OVal O} (h : OComputes P v)
    (R : Type) [CommRing R] (env : O → R) (d : R) :
    (orun env P).getD (P.length - 1) d = v R env := by
  have hne : orun env P ≠ [] := by
    intro h0
    have := h R env
    rw [h0] at this
    simp at this
  have := (getLast?_iff_getD' hne (v R env) d).1 (h R env)
  rwa [length_orun] at this

private theorem OComputes.getD_append_left {P : List (OInstr O)} {v : OVal O}
    (h : OComputes P v) {R : Type} [CommRing R] (env : O → R) (l : List R) :
    (orun env P ++ l).getD (P.length - 1) 0 = v R env := by
  have hlt : P.length - 1 < (orun env P).length := by
    have := List.length_pos_of_ne_nil h.ne_nil
    rw [length_orun]; omega
  rw [List.getD_append _ _ _ _ hlt]
  exact h.getD_last R env 0

private theorem OComputes.getD_append_right {Q : List (OInstr O)} {v : OVal O}
    (h : OComputes Q v) {R : Type} [CommRing R] (env : O → R) (l : List R) :
    (l ++ orun env Q).getD (l.length + Q.length - 1) 0 = v R env := by
  have := List.length_pos_of_ne_nil h.ne_nil
  rw [List.getD_append_right _ _ _ _ (by omega)]
  have e : l.length + Q.length - 1 - l.length = Q.length - 1 := by omega
  rw [e]
  exact h.getD_last R env 0

/-- Combine the results of `P` and `Q` with a binary instruction. -/
private def obinop (op : ℕ → ℕ → OInstr O) (P Q : List (OInstr O)) : List (OInstr O) :=
  P ++ oshift P.length Q ++ [op (P.length - 1) (P.length + Q.length - 1)]

private theorem length_obinop (op : ℕ → ℕ → OInstr O) (P Q : List (OInstr O)) :
    (obinop op P Q).length = P.length + Q.length + 1 := by
  simp [obinop, length_oshift]; omega

private theorem orun_obinop {R : Type} [CommRing R] (env : O → R) (op : ℕ → ℕ → OInstr O)
    (P Q : List (OInstr O)) :
    orun env (obinop op P Q) = (orun env P ++ orun env Q) ++
      [ostep env (orun env P ++ orun env Q) (op (P.length - 1) (P.length + Q.length - 1))] := by
  rw [obinop, orun_snoc, orun_append_oshift]

private theorem OComputes.binop_add {P Q : List (OInstr O)} {a b : OVal O}
    (hP : OComputes P a) (hQ : OComputes Q b) :
    OComputes (obinop .add P Q) (OVal.add a b) := by
  intro R _ env
  rw [orun_obinop]
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, ostep, OVal.add]
  have h2 := hQ.getD_append_right env (orun env P)
  rw [length_orun] at h2
  rw [hP.getD_append_left, h2]

private theorem OComputes.binop_mul {P Q : List (OInstr O)} {a b : OVal O}
    (hP : OComputes P a) (hQ : OComputes Q b) :
    OComputes (obinop .mul P Q) (OVal.mul a b) := by
  intro R _ env
  rw [orun_obinop]
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, ostep, OVal.mul]
  have h2 := hQ.getD_append_right env (orun env P)
  rw [length_orun] at h2
  rw [hP.getD_append_left, h2]

/-! ### Cost calculus -/

theorem OCost.mono {v : OVal O} {T T' : ℕ} (h : OCost v T) (hT : T ≤ T') : OCost v T' := by
  obtain ⟨P, hP, hl⟩ := h
  exact ⟨P, hP, le_trans hl hT⟩

theorem OCost.congr {v w : OVal O} {T : ℕ} (h : OCost v T) (hvw : OVal.Eq v w) : OCost w T := by
  obtain ⟨P, hP, hl⟩ := h
  refine ⟨P, fun R _ env => ?_, hl⟩
  rw [← hvw R env]
  exact hP R env

theorem cost_zero : OCost (OVal.zero : OVal O) 1 := by
  refine ⟨[.zero], fun R _ env => ?_, by simp⟩
  simp [orun, ostep, OVal.zero]

theorem cost_one : OCost (OVal.one : OVal O) 1 := by
  refine ⟨[.one], fun R _ env => ?_, by simp⟩
  simp [orun, ostep, OVal.one]

theorem cost_ev (o : O) : OCost (OVal.ev o) 1 := by
  refine ⟨[.eval o], fun R _ env => ?_, by simp⟩
  simp [orun, ostep, OVal.ev]

theorem OCost.neg {a : OVal O} {T : ℕ} (ha : OCost a T) : OCost a.neg (T + 1) := by
  obtain ⟨P, hP, hl⟩ := ha
  refine ⟨P ++ [.neg (P.length - 1)], fun R _ env => ?_, by simp; omega⟩
  rw [orun_snoc]
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, ostep, OVal.neg]
  rw [hP.getD_last R env 0]

theorem OCost.add {a b : OVal O} {T₁ T₂ : ℕ} (ha : OCost a T₁) (hb : OCost b T₂) :
    OCost (a.add b) (T₁ + T₂ + 1) := by
  obtain ⟨P, hP, hPl⟩ := ha
  obtain ⟨Q, hQ, hQl⟩ := hb
  refine ⟨obinop .add P Q, hP.binop_add hQ, ?_⟩
  rw [length_obinop]; omega

theorem OCost.mul {a b : OVal O} {T₁ T₂ : ℕ} (ha : OCost a T₁) (hb : OCost b T₂) :
    OCost (a.mul b) (T₁ + T₂ + 1) := by
  obtain ⟨P, hP, hPl⟩ := ha
  obtain ⟨Q, hQ, hQl⟩ := hb
  refine ⟨obinop .mul P Q, hP.binop_mul hQ, ?_⟩
  rw [length_obinop]; omega

end RingCSP.Rcsp
