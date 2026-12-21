module

public import RingCSP.Rcsp.Oracle
public import RingCSP.SLP

@[expose] public section

namespace RingCSP.Rcsp

open RingCSPSpec

/-- Translate an oracle instruction over the oracles of `S` into a `RingCSPSpec` instruction. -/
private def toInstr (S : Shape) : OInstr (SOracle S) → Instr S
  | .zero => .zero
  | .one => .one
  | .neg i => .neg i
  | .add i j => .add i j
  | .mul i j => .mul i j
  | .eval o => .eval o.1 o.2

private theorem runSLP_map_toInstr (S : Shape) (R : Type) [CommRing R] (f : Fns S R)
    (P : List (OInstr (SOracle S))) :
    runSLP S R f (P.map (toInstr S)) = orun (fun o => f o.1 o.2) P := by
  unfold runSLP orun
  rw [List.foldl_map]
  congr 1
  funext regs ins
  cases ins <;> rfl

private theorem length_map_toInstr (S : Shape) (P : List (OInstr (SOracle S))) :
    (P.map (toInstr S)).length = P.length :=
  List.length_map _

theorem OCost.toSpec {S : Shape} {v : OVal (SOracle S)} {T : ℕ} (h : OCost v T) :
    ∃ P : List (Instr S), P.length ≤ T ∧
      ∀ (R : Type) [CommRing R] (f : Fns S R),
        (runSLP S R f P).getLast? = some (v R (fun o => f o.1 o.2)) := by
  obtain ⟨P, hP, hlen⟩ := h
  refine ⟨P.map (toInstr S), by rw [length_map_toInstr]; exact hlen, ?_⟩
  intro R _ f
  rw [runSLP_map_toInstr]
  exact hP R (fun o => f o.1 o.2)

end RingCSP.Rcsp
