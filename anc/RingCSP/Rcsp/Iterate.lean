module

public import RingCSP.Rcsp.Amplify
public import RingCSP.Rcsp.NFBrute
public import RingCSP.Rcsp.IterArith

@[expose] public section

namespace RingCSP.Rcsp

theorem achievable_seq (j : ℕ) : Achievable (Kseq j) (eseq j) (kseq j) := by
  induction j with
  | zero =>
    show Achievable 256 (1 / 2) 8
    exact achievable_half 256 (by norm_num)
  | succ j ih =>
    have hK : 2 ≤ Kseq j := by
      have h1 : 256 ≤ 256 ^ (j + 1) := Nat.le_self_pow (Nat.succ_ne_zero j) 256
      have h2 := Kseq_ge j
      omega
    have hA := amplify (Kseq j) hK (eseq j) (kseq j) (eseq_pos j) (eseq_le_one j)
      (one_le_kseq j) ih
    exact hA

end RingCSP.Rcsp
