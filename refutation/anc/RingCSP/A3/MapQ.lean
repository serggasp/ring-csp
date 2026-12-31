module

public import RingCSP.A3.A3Defs
public import RingCSP.Prog.Translate

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms
open RingCSP.Prog

theorem runO_mapQ {Q Q' R : Type} [CommRing R] (φ : Q → Q') (h : Q' → R) (P : List (OInstr Q)) :
    runO R h (mapQ φ P) = runO R (h ∘ φ) P := by
  unfold runO mapQ
  rw [List.foldl_map]
  congr 1
  funext regs ins
  cases ins <;> rfl

theorem toProg_time_mapQ {Q Q' R : Type} [CommRing R] (φ : Q → Q') (h : Q' → R) (cm co : ℕ)
    (P : List (OInstr Q)) :
    (toProg (mapQ φ P) : Prog (OQ Q' R) (List R)).time (oModel Q' R h cm co) =
      (toProg P : Prog (OQ Q R) (List R)).time (oModel Q R (h ∘ φ) cm co) := by
  rw [toProg_time, toProg_time]
  unfold mapQ
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro ins _
  cases ins <;> rfl

end RingCSP.A3
