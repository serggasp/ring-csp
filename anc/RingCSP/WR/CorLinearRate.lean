module

public import RingCSP.WR.LinCoef
public import RingCSP.WR.LinCost
public import RingCSP.WR.LinArith
public import RingCSP.WR.ThmWeightedRate

@[expose] public section

namespace RingCSP.WR.Lin

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSP.Prog.Bit Algolean.Algorithms

private theorem WRL5_size (n : ℕ) (F : Clauses n) : (linI n F).size = n + n := by
  show n + ∑ i : Fin n, ({i} : Finset (Fin n)).card = n + n
  simp

private theorem WRL5_bl (s D : ℕ) : bl s D = (D + 1) ^ s * (2 * (D + 1) ^ s + 1) := by
  simp [bl, sb, KK, Fintype.card_fin]

theorem cor_linear_rate : CorLinearRate := by
  intro k hk
  obtain ⟨c₁, hc₁, A, hA⟩ := RingCSP.WR.thm_weighted_rate k hk
  obtain ⟨c, hc, hlin⟩ := lin_arith c₁ hc₁
  refine ⟨c, hc, linProg A, linOut A, ?_⟩
  intro n s W F a hs hW hF
  have hW' : (linI n F).WidthLE k := fun i =>
    le_trans (le_of_eq (Finset.card_singleton (α := Fin n) i)) (by omega)
  obtain ⟨hlen, hcor⟩ := hA (linI n F) (n + 1) (by omega) hF hW'
  intro Mo P
  refine ⟨fun v => ?_, ?_⟩
  · show ((toProg (linProg A n s W F) : Prog (OQ (LinQuery n s W) (ZMod (2 ^ (n + 1))))
      (List (ZMod (2 ^ (n + 1))))).eval Mo).getD (linOut A n s W F v) 0 = _
    rw [RingCSP.Prog.toProg_eval]
    exact linProg_correct A F a hcor v
  · refine le_trans (linProg_time A F a) (le_trans ?_ (hlin n s W hs hW))
    rw [WRL5_size] at hlen
    have hm : (linI n F).m = n := rfl
    rw [hm] at hlen
    rw [WRL5_bl]
    have hn2 : (0 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by positivity
    gcongr

end RingCSP.WR.Lin
