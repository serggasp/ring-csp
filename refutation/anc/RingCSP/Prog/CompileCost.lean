module

public import RingCSP.Prog.RunO

@[expose] public section

namespace RingCSP.Prog.Bit

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSP.Prog Algolean.Algorithms

private theorem compileCost_sum_le {Q : Type} (cm co M : ℕ) (hc : cm ≤ M) (ho : co ≤ M) :
    ∀ L : List (OInstr Q), (L.map (iCost cm co)).sum ≤ L.length * M
  | [] => by simp
  | ins :: L => by
    have h1 : iCost cm co ins ≤ M := by
      cases ins <;> simp only [iCost] <;> omega
    have h2 := compileCost_sum_le cm co M hc ho L
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    calc iCost cm co ins + (L.map (iCost cm co)).sum ≤ M + L.length * M :=
          Nat.add_le_add h1 h2
      _ = (L.length + 1) * M := by ring

theorem compile_time {S : Shape} {s N D : ℕ} (h : CoefIdx S s D → ZMod (2 ^ N))
    (P : List (Instr S)) :
    (((toProg (compile s D P) : Prog (OQ (CoefIdx S s D) (ZMod (2 ^ N))) _).time
        (oModel _ _ h ((N + 1) ^ 2) (N + 1)) : ℕ) : ℝ) ≤
      (1 + P.length * bl s D) * (N + 1 : ℝ) ^ 2 := by
  have hsum := compileCost_sum_le (Q := CoefIdx S s D) ((N + 1) ^ 2) (N + 1) ((N + 1) ^ 2)
    (le_refl _) (Nat.le_self_pow (by norm_num) _) (compile s D P)
  rw [length_compile] at hsum
  rw [toProg_time]
  exact_mod_cast hsum

end RingCSP.Prog.Bit
