module

public import RingCSP.Sparse2.LDefs
public import RingCSP.Sparse2.LIdx
public import RingCSP.Sparse2.LExists
public import RingCSP.Sparse2.S2Basic

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree

private theorem LLen_fold (l : List Unit) : ∀ c : ℕ,
    l.foldl (fun a _ => 2 * a) c = c * 2 ^ l.length := by
  induction l with
  | nil => intro c; simp
  | cons x t ih => intro c; simp only [List.foldl_cons, List.length_cons]; rw [ih, pow_succ]; ring

private theorem LLen_pow2P (pad : List Unit) (k : ℕ) (hk : k ≤ pad.length) :
    pow2P pad k = 2 ^ k := by
  unfold pow2P
  rw [LLen_fold, one_mul, List.length_take, min_eq_left hk]

private theorem LLen_clog (N : ℕ) (hN : 1 ≤ N) : 2 ^ Nat.clog 2 N ≤ 2 * N := by
  rcases Nat.lt_or_ge N 2 with h | h
  · have hN1 : N = 1 := by omega
    subst hN1
    simp
  · have h1 := Nat.pow_pred_clog_lt_self 2 (x := N) (by omega)
    have hpos : 0 < Nat.clog 2 N := Nat.clog_pos (by norm_num) (by omega)
    have e : 2 ^ Nat.clog 2 N = 2 * 2 ^ (Nat.clog 2 N).pred := by
      rw [← pow_succ']
      congr 1
      simp only [Nat.pred_eq_sub_one]
      omega
    rw [e]
    omega

theorem LLen_HL (lc : LCtx) (hok : LCtxOK lc) : lHL lc = (hashList (lcN lc)).length ∧
    lHL lc < 4 * (lcN lc) ^ 2 := by
  obtain ⟨hN, -, -, -, hP, -⟩ := hok
  have hlen : lHL lc = (hashList (lcN lc)).length := by
    rw [RingCSP.Sparse.HashLen_length]
    unfold lHL
    rw [hP]
  refine ⟨hlen, ?_⟩
  rw [hlen]
  exact RingCSP.Sparse.HashLen_lt (lcN lc) hN

theorem LLen_Q (lc : LCtx) (hok : LCtxOK lc) :
    lQ lc = 4 ^ lMu (lcN lc) (lcA lc) ∧ lQ lc ≤ 4 * (lcN lc) ^ 2 * 16 ^ lcA lc := by
  obtain ⟨hN, ha, -, hpad, -, hfl⟩ := hok
  have hμ : 1 ≤ lMu (lcN lc) (lcA lc) := by unfold lMu; omega
  have hlen : (lcFl lc).length = lMu (lcN lc) (lcA lc) := by
    rw [hfl]; exact (LExists_field _ hμ).1
  have hk : 2 * (lcFl lc).length ≤ (lcPad lc).length := by
    unfold lPadLen at hpad
    rw [hlen]
    omega
  have hQ : lQ lc = 2 ^ (2 * lMu (lcN lc) (lcA lc)) := by
    unfold lQ
    rw [LLen_pow2P _ _ hk, hlen]
  have h4 : (4 : ℕ) ^ lMu (lcN lc) (lcA lc) = 2 ^ (2 * lMu (lcN lc) (lcA lc)) := by
    rw [pow_mul]; norm_num
  refine ⟨by rw [hQ, h4], ?_⟩
  have h2 := LLen_clog (lcN lc) hN
  have key : (2 : ℕ) ^ (2 * lMu (lcN lc) (lcA lc)) =
      (2 ^ Nat.clog 2 (lcN lc)) ^ 2 * (2 ^ 4) ^ lcA lc := by
    unfold lMu
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  rw [hQ, key]
  calc (2 ^ Nat.clog 2 (lcN lc)) ^ 2 * (2 ^ 4) ^ lcA lc
      ≤ (2 * lcN lc) ^ 2 * (2 ^ 4) ^ lcA lc := by gcongr
    _ = 4 * (lcN lc) ^ 2 * 16 ^ lcA lc := by norm_num; ring

theorem LLen_le (lc : LCtx) (hok : LCtxOK lc) :
    ((lopListC lc).length : ℝ) ≤
      16 * (lcN lc : ℝ) ^ 4 * (16 * Real.exp 1 * lcC lc / lcA lc) ^ lcA lc := by
  have hHL := LLen_HL lc hok
  have hQ := LLen_Q lc hok
  obtain ⟨-, ha, hac, -, -, -⟩ := hok
  have hcomb := LComb_length (lcC lc) (lcA lc) ha hac
  have hH : (lHL lc : ℝ) ≤ 4 * (lcN lc : ℝ) ^ 2 := by
    have h := hHL.2
    exact_mod_cast h.le
  have hQ' : (lQ lc : ℝ) ≤ 4 * (lcN lc : ℝ) ^ 2 * 16 ^ lcA lc := by
    exact_mod_cast hQ.2
  have e : (16 * Real.exp 1 * (lcC lc : ℝ) / lcA lc) =
      16 * (Real.exp 1 * lcC lc / lcA lc) := by ring
  rw [lopListC, List.length_map, LIdx_length lc ha hac]
  push_cast
  calc ((lHL lc : ℝ) * ((combList (lcC lc) (lcA lc)).length : ℝ) * (lQ lc : ℝ))
      ≤ (4 * (lcN lc : ℝ) ^ 2) * (Real.exp 1 * lcC lc / lcA lc) ^ lcA lc *
          (4 * (lcN lc : ℝ) ^ 2 * 16 ^ lcA lc) :=
        mul_le_mul (mul_le_mul hH hcomb (by positivity) (by positivity)) hQ'
          (by positivity) (by positivity)
    _ = 16 * (lcN lc : ℝ) ^ 4 * (16 * Real.exp 1 * lcC lc / lcA lc) ^ lcA lc := by
        rw [e, mul_pow]; ring

end RingCSP.Sparse2
