module

public import RingCSP.WR.LinTransl
public import RingCSP.Prog.CompileCost

@[expose] public section

namespace RingCSP.WR.Lin

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSP.Prog.Bit Algolean.Algorithms
open RingCSP.Prog (iCost toProg_time)

theorem linProg_time (A : WRAlg) {n s W : ℕ} (F : Clauses n) (a : Fin s → Fin n → Fin (W + 1)) :
    let Mo := oModel (LinQuery n s W) (ZMod (2 ^ (n + 1))) (linOracle a (n + 1)) ((n + 2) ^ 2) (n + 2)
    ((((toProg (linProg A n s W F) : Prog (OQ (LinQuery n s W) (ZMod (2 ^ (n + 1)))) _).time Mo : ℕ)) : ℝ) ≤
      (1 + (A (linI n F) (n + 1)).length * bl s (n * W)) * ((n : ℝ) + 2) ^ 2 := by
  intro Mo
  have hI : ∀ {Q : Type} (ins : OInstr Q), iCost ((n + 2) ^ 2) (n + 2) ins ≤ (n + 2) ^ 2 := by
    intro Q ins
    cases ins with
    | mul i j => simp only [iCost]; exact le_refl _
    | _ => simp only [iCost]; exact Nat.le_self_pow (by norm_num) _
  have hlen : (linProg A n s W F).length = 1 + (A (linI n F) (n + 1)).length * bl s (n * W) := by
    unfold linProg
    rw [List.length_map, RingCSP.Prog.Bit.length_compile, List.length_map]
  have hsum : ((linProg A n s W F).map (iCost ((n + 2) ^ 2) (n + 2))).sum ≤
      (linProg A n s W F).length * (n + 2) ^ 2 := by
    have := List.sum_le_length_nsmul ((linProg A n s W F).map (iCost ((n + 2) ^ 2) (n + 2)))
      ((n + 2) ^ 2) (by
        intro x hx
        obtain ⟨ins, _, rfl⟩ := List.mem_map.mp hx
        exact hI ins)
    simpa [List.length_map, smul_eq_mul] using this
  rw [hlen] at hsum
  dsimp only [Mo]
  rw [toProg_time]
  have h2 : (((linProg A n s W F).map (iCost ((n + 2) ^ 2) (n + 2))).sum : ℝ) ≤
      (((1 + (A (linI n F) (n + 1)).length * bl s (n * W)) * (n + 2) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hsum
  have h3 : (((1 + (A (linI n F) (n + 1)).length * bl s (n * W)) * (n + 2) ^ 2 : ℕ) : ℝ) =
      (1 + ((A (linI n F) (n + 1)).length : ℝ) * (bl s (n * W) : ℝ)) * ((n : ℝ) + 2) ^ 2 := by
    push_cast
    ring
  rw [h3] at h2
  exact h2

end RingCSP.WR.Lin
