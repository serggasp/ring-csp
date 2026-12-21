module

public import RingCSP.LastA.GeneralF
public import RingCSP.LastA.GeneralArithF
public import RingCSP.LastA.AchF

@[expose] public section

namespace RingCSP.LastA

open RingCSPSpec RingCSP.Rcsp RingCSPSpecLastA

theorem lem_general_calls : LemGeneralCalls := by
  intro K hK e he0 he1 M hM1 hMono S hS hAch
  have hL : 1 ≤ S.totalWidth := one_le_totalWidthR S hS
  have hB : 1 ≤ S.maxWidth := one_le_maxWidthR S hS
  have h := general_F K (by omega)
    (fun lam => ⌊(2 : ℝ) ^ (e * (K : ℝ) ^ 2 * lam) * M lam⌋₊)
    ⌈S.totalWidth + 5 * (K : ℝ) ^ 3 * S.maxWidth⌉₊ hAch S hS
    (gLam_le_ceil K hK S.totalWidth S.maxWidth hL hB)
  have hA := general_arith_F K hK e he0 he1 M hM1 hMono S.totalWidth S.maxWidth S.m hL hB
    (m_le_totalWidthR S hS)
  unfold genBound
  exact OCost.mono h (Nat.cast_le.mp (hA.trans (Nat.le_ceil _)))

theorem lem_general : LemGeneral := by
  intro K hK e he0 he1 M hM1 hMono hAch S hS
  exact lem_general_calls K hK e he0 he1 M hM1 hMono S hS
    (achievableF_upTo K e M _ hAch)

end RingCSP.LastA
