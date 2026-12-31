/-
Paper II, batch 1 proofs: `thm:engine` via the proved RingCSP theorem `RingCSP.Rcsp.thm_rcsp_sqrt`.

* `slpRcspIff : SlpRcspIff`: the `slp` cost model on `rcspProblem` is RingCSP's `ComputesWithin`
  (instruction-by-instruction translation `OInstr ↔ Instr`).
* `engineBridge : EngineBridge`: `ThmRcspSqrt → ThmEngine` (the case `m = 0` by the program
  `[one]`).
* `thm_engine : ThmEngine`.
-/
import PaperII.Spec.Batch1

namespace PaperII.Batch1.Proofs

open RingCSPSpec RingCSPSpecGroup2

/-- Translation of a RingCSP instruction into an oracle instruction. -/
def toO {S : Shape} : Instr S → OInstr (rcspProblem.Q S)
  | .zero => .zero
  | .one => .one
  | .neg i => .neg i
  | .add i j => .add i j
  | .mul i j => .mul i j
  | .eval c y => .query ⟨c, y⟩

/-- Translation of an oracle instruction into a RingCSP instruction. -/
def ofO {S : Shape} : OInstr (rcspProblem.Q S) → Instr S
  | .zero => .zero
  | .one => .one
  | .neg i => .neg i
  | .add i j => .add i j
  | .mul i j => .mul i j
  | .query q => .eval q.1 q.2

lemma runO_map_toO {S : Shape} (R : Type) [CommRing R] (h : rcspProblem.Q S → R)
    (P : List (Instr S)) :
    runO R h (P.map toO) = runSLP S R (fun c y => h ⟨c, y⟩) P := by
  induction P using List.reverseRecOn with
  | nil => rfl
  | append_singleton P ins ih =>
    simp only [List.map_append, List.map_cons, List.map_nil]
    unfold runO runSLP at *
    rw [List.foldl_append, List.foldl_append, ih]
    cases ins <;> rfl

lemma map_toO_ofO {S : Shape} (P : List (OInstr (rcspProblem.Q S))) :
    (P.map ofO).map toO = P := by
  induction P with
  | nil => rfl
  | cons ins P ih =>
    simp only [List.map_cons, ih]
    cases ins <;> rfl

theorem slpRcspIff : SlpRcspIff := by
  intro F T
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨fun S => (A S).map ofO, fun S hS => ?_⟩
    obtain ⟨hlen, hval⟩ := hA S hS
    refine ⟨by simpa using hlen, fun R _ f => ?_⟩
    have := hval R (fun q => f q.1 q.2)
    rw [← map_toO_ofO (A S), runO_map_toO] at this
    exact this
  · rintro ⟨A, hA⟩
    refine ⟨fun S => (A S).map toO, fun S hS => ?_⟩
    obtain ⟨hlen, hval⟩ := hA S hS
    refine ⟨by simpa using hlen, fun R _ h => ?_⟩
    have := runO_map_toO (S := S) R h (A S)
    exact this.symm ▸ hval R _

/-- With no constraint, a `PaperReduced` shape has no variable, and `Z = 1`. -/
lemma partitionFn_of_m_zero (S : Shape) (hS : PaperReduced S) (h0 : S.m = 0) (R : Type)
    [CommRing R] (f : Fns S R) : partitionFn S R f = 1 := by
  have hn : IsEmpty (Fin S.n) := ⟨fun x => by
    obtain ⟨c, _⟩ := hS.2.2 x
    exact (Fin.cast h0 c).elim0⟩
  have hm : IsEmpty (Fin S.m) := ⟨fun c => (Fin.cast h0 c).elim0⟩
  unfold partitionFn
  simp

theorem engineBridge : EngineBridge := by
  rintro ⟨c, hc, A, hA⟩
  refine ⟨c, hc, ?_⟩
  refine (slpRcspIff _ _).2 ?_
  classical
  refine ⟨fun S => if S.m = 0 then [Instr.one] else A S, fun S hS => ?_⟩
  by_cases h0 : S.m = 0
  · have hL : S.totalWidth = 0 := by
      unfold Shape.totalWidth
      have : IsEmpty (Fin S.m) := ⟨fun c => (Fin.cast h0 c).elim0⟩
      simp
    refine ⟨?_, fun R _ f => ?_⟩
    · simp [h0, engineBound, hL]
    · simp [h0, runSLP, partitionFn_of_m_zero S hS h0]
  · have hred : S.Reduced := ⟨Nat.pos_of_ne_zero h0, hS⟩
    obtain ⟨hlen, hval⟩ := hA S hred
    refine ⟨?_, fun R _ f => ?_⟩
    · simpa [h0, engineBound] using hlen
    · simpa [h0] using hval R f

/-- **thm:engine** (Tier O), from the proved RingCSP theorem `thm_rcsp_sqrt`. -/
theorem thm_engine : ThmEngine := engineBridge RingCSP.Rcsp.thm_rcsp_sqrt

end PaperII.Batch1.Proofs

#print axioms PaperII.Batch1.Proofs.slpRcspIff
#print axioms PaperII.Batch1.Proofs.engineBridge
#print axioms PaperII.Batch1.Proofs.thm_engine
