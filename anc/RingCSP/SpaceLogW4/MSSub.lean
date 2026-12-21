module

public import RingCSP.SpaceLogW4.W4Defs
public import RingCSP.Space.SpaceDefs

@[expose] public section

namespace RingCSP.SpaceLogW4

open RingCSPSpec RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2 RingCSPSpecSpaceLogW4
  RingCSP.Space2

variable {n m : ℕ} (F : Fin m → List (Fin n × Bool))

theorem ms_sub_run (wt : Fin m → ℕ) (ν β : ℕ) (f : Polynomial ℤ) (q : CQG (msShape F)) (r : ℕ)
    (regs : ℕ → GalRing 2 ν f) :
    RingCSP.Space.rrunFrom (wOracleG wt ν β f) regs (msSub F q r) r =
      costOracleG (msShape F) (msCost F wt) ν β f q := by
  obtain ⟨q1, p⟩ := q
  rcases q1 with _ | ⟨o, y⟩
  · simp [msSub, costOracleG, wOracleG, RingCSP.Space.rrunFrom, rstep]
  · unfold costOracleG wOracleG msCost
    dsimp only [msSub]
    by_cases hf : msFeas F o y = true
    · by_cases hh : msHit F o y = true
      · simp [hf, hh, RingCSP.Space.rrunFrom, rstep]
      · simp [hf, hh, RingCSP.Space.rrunFrom, rstep]
    · simp [hf, RingCSP.Space.rrunFrom, rstep]

theorem ms_sub_regs (q : CQG (msShape F)) : RRegsIn (msSub F q) 1 := by
  intro r ins hins i hi
  obtain ⟨q1, p⟩ := q
  rcases q1 with _ | ⟨o, y⟩
  · dsimp only [msSub] at hins
    simp only [List.mem_singleton] at hins
    subst hins
    simp [RInstr.regs] at hi
    omega
  · dsimp only [msSub] at hins
    split_ifs at hins <;> simp only [List.mem_singleton] at hins <;> subst hins <;>
      simp [RInstr.regs] at hi <;> omega

theorem ms_sub_cost (cm co : ℕ) (q : CQG (msShape F)) (r : ℕ) :
    rBitCost cm co (msSub F q r) ≤ 1 * co := by
  obtain ⟨q1, p⟩ := q
  rcases q1 with _ | ⟨o, y⟩
  · simp [msSub, rBitCost]
  · dsimp only [msSub]
    split_ifs <;> simp [rBitCost]

end RingCSP.SpaceLogW4
