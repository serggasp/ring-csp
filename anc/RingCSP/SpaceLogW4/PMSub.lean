module

public import RingCSP.SpaceLogW4.W4Defs
public import RingCSP.Space.SpaceDefs

@[expose] public section

namespace RingCSP.SpaceLogW4

open RingCSPSpec RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2 RingCSPSpecSpaceLogW4
  RingCSP.Space2

variable {n s : ℕ}

theorem PMSub_pmWt_lt {W : ℕ} (wt : Fin s → Fin (W + 1)) (i : Fin (n + s)) (h : i.val < n) :
    pmWt (n := n) wt i = 0 := by
  have hi : i = Fin.castAdd s ⟨i.val, h⟩ := Fin.ext rfl
  unfold pmWt
  rw [hi, Fin.append_left]

theorem PMSub_pmWt_ge {W : ℕ} (wt : Fin s → Fin (W + 1)) (i : Fin (n + s)) (k : Fin s)
    (hk : i.val = n + k.val) : pmWt (n := n) wt i = wt k := by
  have hi : i = Fin.natAdd n k := Fin.ext (by simp [hk])
  unfold pmWt
  rw [hi, Fin.append_right]

theorem pm_sub_run {W : ℕ} (wt : Fin s → Fin (W + 1)) (ν β : ℕ) (f : Polynomial ℤ)
    (q : KQ (n + s) W) (r : ℕ) (regs : ℕ → GalRing 2 ν f) :
    RingCSP.Space.rrunFrom (kOracleG wt ν β f) regs (pmSub W q r) r =
      kOracleG (pmWt (n := n) wt) ν β f q := by
  rcases q with ⟨i, e⟩ | p
  · by_cases h : i.val < n
    · have hw := PMSub_pmWt_lt (n := n) wt i h
      simp [pmSub, h, RingCSP.Space.rrunFrom, kOracleG, linOracleG, hw,
        Fin.forall_fin_one]
      split_ifs <;> simp_all [RingCSPSpecSpace.rstep]
    · have hi := i.isLt
      have hw := PMSub_pmWt_ge (n := n) wt i ⟨i.val - n, by omega⟩ (by
        show i.val = n + (i.val - n)
        omega)
      simp [pmSub, h, RingCSP.Space.rrunFrom, RingCSPSpecSpace.rstep, kOracleG, linOracleG, hw]
  · simp [pmSub, RingCSP.Space.rrunFrom, RingCSPSpecSpace.rstep, kOracleG, linOracleG]

theorem pm_sub_regs (W : ℕ) (q : KQ (n + s) W) : RRegsIn (pmSub (n := n) (s := s) W q) 1 := by
  intro r ins hins i hi
  rcases q with ⟨j, e⟩ | p
  · simp only [pmSub] at hins
    split_ifs at hins <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hins <;>
      subst hins <;> simp [RInstr.regs] at hi <;> omega
  · simp only [pmSub, List.mem_singleton] at hins
    subst hins
    simp [RInstr.regs] at hi
    omega

theorem pm_sub_cost (W cm co : ℕ) (q : KQ (n + s) W) (r : ℕ) :
    rBitCost cm co (pmSub (n := n) (s := s) W q r) ≤ 1 * co := by
  rcases q with ⟨j, e⟩ | p
  · simp only [pmSub]
    split_ifs <;> simp [rBitCost]
  · simp [pmSub, rBitCost]

end RingCSP.SpaceLogW4
