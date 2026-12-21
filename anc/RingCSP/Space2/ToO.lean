module

public import RingCSP.Space2.RDefs
public import RingCSP.Prog.Translate

@[expose] public section

namespace RingCSP.Space2

open RingCSPSpecGroup2 RingCSPSpecSpace RingCSPSpecSpace2 RingCSP.Space RingCSP.Prog

variable {Q : Type}

/-- The operand translation of `toOStep`, as a function of the state's last-write map and index. -/
def R01_oi (m : ℕ → Option ℕ) (i : ℕ) : RInstr Q → OInstr Q
  | .zero _ => .zero
  | .one _ => .one
  | .neg _ a => .neg ((m a).getD i)
  | .add _ a b => .add ((m a).getD i) ((m b).getD i)
  | .mul _ a b => .mul ((m a).getD i) ((m b).getD i)
  | .query _ q => .query q

theorem R01_toOStep_eq (m : ℕ → Option ℕ) (i : ℕ) (acc : List (OInstr Q)) (ins : RInstr Q) :
    toOStep (m, i, acc) ins =
      (Function.update m ins.dest (some i), i + 1, acc ++ [R01_oi m i ins]) := by
  cases ins <;> rfl

/-- The invariant of the translation: the results have length `i`, a written register reads its
index (`< i`), an unwritten register has value `0`, and every register reads correctly. -/
def R01_Inv (R : Type) [CommRing R] (h : Q → R) (p : (ℕ → Option ℕ) × ℕ × List (OInstr Q))
    (regs : ℕ → R) : Prop :=
  (runO R h p.2.2).length = p.2.1 ∧ (∀ r j, p.1 r = some j → j < p.2.1) ∧
    (∀ r, p.1 r = none → regs r = 0) ∧
    ∀ r, (runO R h p.2.2).getD ((p.1 r).getD p.2.1) 0 = regs r

theorem R01_runO_snoc (R : Type) [CommRing R] (h : Q → R) (acc : List (OInstr Q)) (oi : OInstr Q) :
    runO R h (acc ++ [oi]) = runO R h acc ++ [match oi with
      | .zero => 0
      | .one => 1
      | .neg i => -((runO R h acc).getD i 0)
      | .add i j => (runO R h acc).getD i 0 + (runO R h acc).getD j 0
      | .mul i j => (runO R h acc).getD i 0 * (runO R h acc).getD j 0
      | .query q => h q] := by
  cases oi <;> simp [runO, List.foldl_append]

theorem R01_rstep_ne {R : Type} [CommRing R] (env : Q → R) (regs : ℕ → R) (ins : RInstr Q)
    (r : ℕ) (hne : ins.dest ≠ r) : rstep env regs ins r = regs r := by
  cases ins <;> simp only [RInstr.dest] at hne <;> simp [rstep, Ne.symm hne]

theorem R01_step (R : Type) [CommRing R] (h : Q → R)
    (p : (ℕ → Option ℕ) × ℕ × List (OInstr Q)) (regs : ℕ → R) (ins : RInstr Q)
    (hp : R01_Inv R h p regs) : R01_Inv R h (toOStep p ins) (rstep h regs ins) := by
  obtain ⟨m, i, acc⟩ := p
  obtain ⟨hlen, hm, hv, hval⟩ := hp
  dsimp only at hlen hm hv hval
  have hL : runO R h (acc ++ [R01_oi m i ins]) = runO R h acc ++ [(rstep h regs ins) ins.dest] := by
    rw [R01_runO_snoc]
    cases ins <;> simp only [R01_oi, rstep, RInstr.dest, Function.update_self, hval]
  rw [R01_toOStep_eq]
  unfold R01_Inv
  dsimp only
  rw [hL]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hlen]
  · intro r j hr
    rw [Function.update_apply] at hr
    split_ifs at hr with hrd
    · simp only [Option.some.injEq] at hr
      omega
    · have := hm r j hr
      omega
  · intro r hr
    have hne : ins.dest ≠ r := by
      intro e
      rw [← e, Function.update_self] at hr
      simp at hr
    rw [Function.update_of_ne hne.symm] at hr
    rw [R01_rstep_ne h regs ins r hne]
    exact hv r hr
  · intro r
    by_cases hrd : r = ins.dest
    · rw [hrd, Function.update_self, Option.getD_some, ← hlen]
      simp
    · rw [Function.update_of_ne hrd]
      rw [R01_rstep_ne h regs ins r (Ne.symm hrd)]
      have hvr := hval r
      cases hmr : m r with
      | none =>
        have h0 := hv r hmr
        simp only [Option.getD_none] at hvr ⊢
        rw [h0, List.getD_eq_default]
        simp [hlen]
      | some j =>
        have hj := hm r j hmr
        rw [hmr] at hvr
        simp only [Option.getD_some] at hvr ⊢
        rw [← hvr, List.getD_append _ _ _ _ (by omega)]

theorem R01_fold (R : Type) [CommRing R] (h : Q → R) (P : List (RInstr Q)) :
    ∀ (p : (ℕ → Option ℕ) × ℕ × List (OInstr Q)) (regs : ℕ → R), R01_Inv R h p regs →
      R01_Inv R h (P.foldl toOStep p) (P.foldl (rstep h) regs) := by
  induction P with
  | nil => intro p regs hp; exact hp
  | cons ins P ih =>
    intro p regs hp
    rw [List.foldl_cons, List.foldl_cons]
    exact ih _ _ (R01_step R h p regs ins hp)

theorem R01_init (R : Type) [CommRing R] (h : Q → R) :
    R01_Inv R h (fun _ => none, 0, []) (fun _ => 0) := by
  refine ⟨by simp [runO], ?_, fun _ _ => rfl, fun r => ?_⟩
  · intro r j hr
    simp at hr
  · simp [runO]

theorem R01_idx (P : List (RInstr Q)) : ∀ p : (ℕ → Option ℕ) × ℕ × List (OInstr Q),
    (P.foldl toOStep p).2.1 = p.2.1 + P.length := by
  induction P with
  | nil => intro p; simp
  | cons ins P ih =>
    intro p
    rw [List.foldl_cons, ih]
    obtain ⟨m, i, acc⟩ := p
    rw [R01_toOStep_eq]
    dsimp only
    simp
    omega

theorem R01_len (P : List (RInstr Q)) : ∀ p : (ℕ → Option ℕ) × ℕ × List (OInstr Q),
    (P.foldl toOStep p).2.2.length = p.2.2.length + P.length := by
  induction P with
  | nil => intro p; simp
  | cons ins P ih =>
    intro p
    rw [List.foldl_cons, ih]
    obtain ⟨m, i, acc⟩ := p
    rw [R01_toOStep_eq]
    dsimp only
    simp
    omega

theorem R01_iCost (cm co : ℕ) (m : ℕ → Option ℕ) (i : ℕ) (ins : RInstr Q) :
    iCost cm co (R01_oi m i ins) = rBitCost cm co [ins] := by
  cases ins <;> simp [R01_oi, iCost, rBitCost]

theorem R01_rb_cons (cm co : ℕ) (a : RInstr Q) (P : List (RInstr Q)) :
    rBitCost cm co (a :: P) = rBitCost cm co [a] + rBitCost cm co P := by
  simp [rBitCost]

theorem R01_cost (cm co : ℕ) (P : List (RInstr Q)) : ∀ p : (ℕ → Option ℕ) × ℕ × List (OInstr Q),
    ((P.foldl toOStep p).2.2.map (iCost cm co)).sum =
      (p.2.2.map (iCost cm co)).sum + rBitCost cm co P := by
  induction P with
  | nil => intro p; simp [rBitCost]
  | cons ins P ih =>
    intro p
    rw [List.foldl_cons, ih, R01_rb_cons]
    obtain ⟨m, i, acc⟩ := p
    rw [R01_toOStep_eq]
    dsimp only
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, R01_iCost]
    omega

theorem R01_all (R : Type) [CommRing R] (h : Q → R) (P : List (RInstr Q)) :
    (runO R h (toOBody P)).length = P.length ∧
      ∀ r, (runO R h (toOBody P)).getD (toOLoc P r) 0 = rrun h P r := by
  have hI := R01_fold R h P _ _ (R01_init R h)
  unfold R01_Inv at hI
  obtain ⟨h1, -, -, h4⟩ := hI
  refine ⟨?_, fun r => h4 r⟩
  have h2 := h1
  rw [R01_idx] at h2
  simpa [toOBody, toOState] using h2

theorem length_toOBody (P : List (RInstr Q)) : (toOBody P).length = P.length := by
  have := R01_len P (fun _ => none, 0, [])
  unfold toOBody toOState
  rw [this]
  simp

theorem length_toOProg (P : List (RInstr Q)) : (toOProg P).length = P.length + 1 := by
  simp [toOProg, length_toOBody]

/-- Every register of `P` is read off at `toOLoc P r` (an unwritten register at an index out of
range, value `0`). -/
theorem toOBody_getD (R : Type) [CommRing R] (h : Q → R) (P : List (RInstr Q)) (r : ℕ) :
    (runO R h (toOBody P)).getD (toOLoc P r) 0 = rrun h P r :=
  (R01_all R h P).2 r

/-- The last result of `toOProg P` is register `0`. -/
theorem toOProg_last (R : Type) [CommRing R] (h : Q → R) (P : List (RInstr Q)) :
    (runO R h (toOProg P)).getLast? = some (rrun h P 0) := by
  have hb := (R01_all R h P).1
  unfold toOProg
  rw [R01_runO_snoc]
  simp only [List.getLast?_concat]
  rw [(R01_all R h P).2 0, List.getD_eq_default _ _ (by rw [hb]), add_zero]

theorem toOProg_getLastD (R : Type) [CommRing R] (h : Q → R) (P : List (RInstr Q)) :
    (runO R h (toOProg P)).getLastD 0 = rrun h P 0 := by
  rw [List.getLastD_eq_getLast?, toOProg_last]
  simp

theorem cost_toOBody (cm co : ℕ) (P : List (RInstr Q)) :
    ((toOBody P).map (iCost cm co)).sum = rBitCost cm co P := by
  have := R01_cost cm co P (fun _ => none, 0, [])
  simpa [toOBody, toOState] using this

theorem cost_toOProg (cm co : ℕ) (P : List (RInstr Q)) :
    ((toOProg P).map (iCost cm co)).sum = rBitCost cm co P + co := by
  rw [toOProg, List.map_append, List.sum_append, cost_toOBody]
  simp [iCost]

end RingCSP.Space2
