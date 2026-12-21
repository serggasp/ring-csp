module

public import RingCSP.Arith.Defs

@[expose] public section

namespace RingCSP.Arith

open RingCSPSpec RingCSPSpecUniform RingCSPSpecArithCircuits RingCSP.Rcsp RingCSP.Unif

theorem length_toCirc (S : Shape) (P : List (Instr S)) : (toCirc S P).length = P.length := by
  simp [toCirc]

theorem circNats_toCirc (S : Shape) (P : List (Instr S)) :
    circNats S (toCirc S P) = progNats S P := by
  unfold circNats progNats toCirc
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  cases i <;> rfl

theorem values_toCirc (S : Shape) {R : Type} [CommRing R] (v : Var S → R) (P : List (Instr S)) :
    values R v (toCirc S P) = runSLP S R (fun c y => v ⟨c, y⟩) P := by
  unfold values runSLP toCirc
  rw [List.foldl_map]
  congr 1
  funext regs ins
  cases ins <;> rfl

theorem partitionPoly_eq (S : Shape) :
    partitionPoly S =
      partitionFn S (MvPolynomial (Var S) ℤ) (fun c y => MvPolynomial.X ⟨c, y⟩) := by
  rfl

theorem polyOf_toCirc (S : Shape) (P : List (Instr S))
    (hP : ∀ (R : Type) [CommRing R] (f : Fns S R),
      (runSLP S R f P).getLast? = some (partitionFn S R f)) :
    polyOf (toCirc S P) = some (partitionPoly S) := by
  have hR := hP (MvPolynomial (Var S) ℤ) (fun c y => MvPolynomial.X ⟨c, y⟩)
  unfold polyOf output
  rw [values_toCirc, partitionPoly_eq, hR]

theorem wellFormed_toCirc (S : Shape) (P : List (OInstr UO)) (h : PosOK 0 P) :
    WellFormed (toCirc S (P.map (toInstr S))) := by
  intro k hk
  have hk' : k < P.length := by
    unfold toCirc at hk
    simpa using hk
  have h1 := h k hk'
  have hget : (toCirc S (P.map (toInstr S)))[k] = toGate (toInstr S P[k]) := by
    unfold toCirc
    simp [List.getElem_map]
  rw [hget]
  generalize P[k] = x at h1 ⊢
  cases x with
  | zero => simp [toInstr, toGate, Gate.ArgsBelow]
  | one => simp [toInstr, toGate, Gate.ArgsBelow]
  | neg i => simp_all [OArgsBelow, toInstr, toGate, Gate.ArgsBelow]
  | add i j => simp_all [OArgsBelow, toInstr, toGate, Gate.ArgsBelow]
  | mul i j => simp_all [OArgsBelow, toInstr, toGate, Gate.ArgsBelow]
  | eval q =>
    by_cases hm : q.1 < S.m <;> simp [toInstr, toGate, Gate.ArgsBelow, hm]

end RingCSP.Arith
