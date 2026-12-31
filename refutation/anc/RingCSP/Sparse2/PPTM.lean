module

public import RingCSP.Sparse2.PPDefs
public import RingCSP.Sparse2.PPTop
public import RingCSP.Sparse2.PPDecode
public import RingCSP.Sparse2.PPPolyT
public import RingCSP.Sparse2.PPArithBr
public import RingCSP.WFree.BridgeW
public import RingCSP.Space2.Determ

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree

theorem PPTM_encNat_len (k : ℕ) : (encNat k).length = 2 * Nat.size k + 1 := by
  simp [encNat, Nat.size_eq_bits_len]; ring

theorem PPTM_size_nat_le_len (k : ℕ) : size k ≤ (encNat k).length := by
  rw [PPTM_encNat_len, size_nat]; omega

theorem PPTM_sets_le (S : List (List ℕ)) :
    (S.map fun F => size F + 1).sum ≤
      ((S.map fun F => F.length :: F).flatten.map fun x => size x + 1).sum := by
  induction S with
  | nil => simp
  | cons F S ih =>
    simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append,
      List.sum_append]
    have e : size F = (F.map fun x => size x + 1).sum + 1 := rfl
    have : 1 ≤ size F.length := by simp
    omega

theorem PPTM_size_nats (l : List ℕ) : size l ≤ 2 * (encNats l).length + 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx : (encNat x).length = 2 * Nat.size x + 1 := PPTM_encNat_len x
    simp only [size_list, List.map_cons, List.sum_cons, size_nat] at ih ⊢
    simp only [encNats, List.flatMap_cons, List.length_append] at ih ⊢
    rw [hx]; omega

theorem PPTM_size_tI (I : SPInst) :
    size ((I.n, I.W, I.sets, I.wt) : PI) ≤ size I.nats := by
  have h1 := PPTM_sets_le I.sets
  have e : size ((I.n, I.W, I.sets, I.wt) : PI) =
      size I.n + (size I.W + ((I.sets.map fun F => size F + 1).sum + 1 +
        ((I.wt.map fun x => size x + 1).sum + 1))) := rfl
  rw [e]
  simp only [SPInst.nats, size_list, List.map_append, List.sum_append, List.map_cons,
    List.sum_cons, List.map_nil, List.sum_nil]
  simp only [size_list] at h1
  omega

theorem PPTM_main : LemPreferredPackingTM := by
  obtain ⟨hP⟩ := PPPolyT_top
  obtain ⟨C0, hC0⟩ := PPTop_runs
  have : IsPolyT ppTopM := hP
  obtain ⟨c₀', hc₀', Γ, i1, i2, i3, i4, TM, enc, c', e', hinj, hbr⟩ :=
    RingCSP.WFree.io_bridge_space2 ppTopM 1 one_pos (C0 * 6 ^ C0 + C0) C0
  obtain ⟨K, hK⟩ := PPArithBr_le c₀' hc₀' C0
  refine ⟨Γ, i1, i2, i3, i4, TM, enc, c' * K + K + c', e', hinj, ?_⟩
  intro d ρ g I hd hρ hI
  obtain ⟨o, T, S, ho1, ho2, hrun, hT, hS⟩ := hC0 d ρ g I hd hρ hI
  refine ⟨o, ho1, ho2, ?_⟩
  -- the top machine runs as the core on the decoded input
  have hrun' : ppTopM.Runs (encNats (d :: ρ :: g.length :: g ++ I.nats)) T S (optListWord o) := by
    have h1 : ppCoreM.Runs (ppPre (encNats (d :: ρ :: g.length :: g ++ I.nats))) T S o := by
      rw [PPDecode_eq]; exact hrun
    have h2 : (Stepped.mapIn ppPre ppCoreM).Runs (encNats (d :: ρ :: g.length :: g ++ I.nats)) T S o :=
      Stepped.mapIn_runs h1
    exact Stepped.mapOut_runs (f := optListWord) h2
  -- length of the input
  have hsplit : (encNats (d :: ρ :: g.length :: g ++ I.nats)).length =
      (encNat d).length + (encNat ρ).length + (encNat g.length).length +
        (encNats g).length + (encNats I.nats).length := by
    simp only [encNats, List.flatMap_append, List.flatMap_cons,
      List.length_append]
    omega
  have hbase : I.n + size ((I.n, I.W, I.sets, I.wt) : PI) + size g + size d + size ρ + 2 ≤
      6 * (I.n + (encNats (d :: ρ :: g.length :: g ++ I.nats)).length + 1) := by
    have hA := PPTM_size_tI I
    have hB := PPTM_size_nats I.nats
    have hG := PPTM_size_nats g
    have hD := PPTM_size_nat_le_len d
    have hR := PPTM_size_nat_le_len ρ
    omega
  -- space
  have hSb : S ≤ (C0 * 6 ^ C0 + C0) * (I.n + (encNats (d :: ρ :: g.length :: g ++ I.nats)).length + 1) ^ C0 := by
    have h6 : (I.n + size ((I.n, I.W, I.sets, I.wt) : PI) + size g + size d + size ρ + 2) ^ C0 ≤
        (6 * (I.n + (encNats (d :: ρ :: g.length :: g ++ I.nats)).length + 1)) ^ C0 :=
      Nat.pow_le_pow_left hbase C0
    rw [mul_pow] at h6
    calc S ≤ C0 * (6 ^ C0 * (I.n + (encNats (d :: ρ :: g.length :: g ++ I.nats)).length + 1) ^ C0) :=
          le_trans hS (Nat.mul_le_mul (le_refl _) h6)
      _ = C0 * 6 ^ C0 * (I.n + (encNats (d :: ρ :: g.length :: g ++ I.nats)).length + 1) ^ C0 := by
          ring
      _ ≤ (C0 * 6 ^ C0 + C0) * (I.n + (encNats (d :: ρ :: g.length :: g ++ I.nats)).length + 1) ^ C0 :=
          Nat.mul_le_mul (Nat.le_add_right (C0 * 6 ^ C0) C0) le_rfl
  -- time
  have hlog : 0 ≤ Real.logb 2 ((I.n : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by have := (Nat.cast_nonneg I.n : (0:ℝ) ≤ I.n); linarith)
  have hr0 : (0:ℝ) ≤ (C0:ℝ) * ((d:ℝ) * (ρ:ℝ) + (1 + (Nat.log 2 ρ : ℝ)) * Real.logb 2 ((I.n:ℝ) + 2)) :=
    mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (mul_nonneg (by positivity) hlog))
  have hTr : (T : ℝ) ≤ (C0:ℝ) * (2:ℝ) ^ ((C0:ℝ) * ((d:ℝ) * (ρ:ℝ) + (1 + (Nat.log 2 ρ : ℝ)) * Real.logb 2 ((I.n:ℝ) + 2))) := by
    have hEq := PPArithBr_eq C0 I.n d ρ
    calc (T : ℝ) ≤ (C0:ℝ) * ((I.n:ℝ) + 2) ^ (C0 * (1 + Nat.log 2 ρ)) * (2:ℝ) ^ (C0 * d * ρ) := hT
      _ = (C0:ℝ) * (((I.n:ℝ) + 2) ^ (C0 * (1 + Nat.log 2 ρ)) * (2:ℝ) ^ (C0 * d * ρ)) := by ring
      _ = (C0:ℝ) * (2:ℝ) ^ ((C0:ℝ) * ((d:ℝ) * (ρ:ℝ) + (1 + (Nat.log 2 ρ : ℝ)) * Real.logb 2 ((I.n:ℝ) + 2))) := by
          rw [hEq]
  have hTn : T ≤ C0 * ⌈(2:ℝ) ^ ((C0:ℝ) * ((d:ℝ) * (ρ:ℝ) + (1 + (Nat.log 2 ρ : ℝ)) * Real.logb 2 ((I.n:ℝ) + 2)))⌉₊ := by
    have h := le_trans hTr (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _))
    exact_mod_cast h
  have hpos : 1 ≤ (I.n + (encNats (d :: ρ :: g.length :: g ++ I.nats)).length + 1) ^ C0 :=
    Nat.one_le_pow _ _ (by omega)
  have hTb : T ≤ (C0 * 6 ^ C0 + C0) * ⌈(2:ℝ) ^ ((1:ℝ) * ((C0:ℝ) * ((d:ℝ) * (ρ:ℝ) + (1 + (Nat.log 2 ρ : ℝ)) * Real.logb 2 ((I.n:ℝ) + 2))))⌉₊ *
      (I.n + (encNats (d :: ρ :: g.length :: g ++ I.nats)).length + 1) ^ C0 := by
    rw [one_mul]
    calc T ≤ C0 * ⌈(2:ℝ) ^ ((C0:ℝ) * ((d:ℝ) * (ρ:ℝ) + (1 + (Nat.log 2 ρ : ℝ)) * Real.logb 2 ((I.n:ℝ) + 2)))⌉₊ := hTn
      _ ≤ (C0 * 6 ^ C0 + C0) * ⌈(2:ℝ) ^ ((C0:ℝ) * ((d:ℝ) * (ρ:ℝ) + (1 + (Nat.log 2 ρ : ℝ)) * Real.logb 2 ((I.n:ℝ) + 2)))⌉₊ :=
          Nat.mul_le_mul (Nat.le_add_left C0 (C0 * 6 ^ C0)) le_rfl
      _ ≤ (C0 * 6 ^ C0 + C0) * ⌈(2:ℝ) ^ ((C0:ℝ) * ((d:ℝ) * (ρ:ℝ) + (1 + (Nat.log 2 ρ : ℝ)) * Real.logb 2 ((I.n:ℝ) + 2)))⌉₊ *
          (I.n + (encNats (d :: ρ :: g.length :: g ++ I.nats)).length + 1) ^ C0 :=
          le_mul_of_one_le_right (Nat.zero_le _) hpos
  -- the bridge
  have hrun'' := hbr (encNats (d :: ρ :: g.length :: g ++ I.nats)) (optListWord o)
    ((C0:ℝ) * ((d:ℝ) * (ρ:ℝ) + (1 + (Nat.log 2 ρ : ℝ)) * Real.logb 2 ((I.n:ℝ) + 2)))
    (I.n + (encNats (d :: ρ :: g.length :: g ++ I.nats)).length)
    (I.n + (encNats (d :: ρ :: g.length :: g ++ I.nats)).length) T S hr0 (by omega) (le_refl _)
    hrun' hTb hSb
  -- constants of the statement
  have hKn := hK I.n d ρ
  have hKnat : ⌈(2:ℝ) ^ (c₀' * ((C0:ℝ) * ((d:ℝ) * (ρ:ℝ) + (1 + (Nat.log 2 ρ : ℝ)) * Real.logb 2 ((I.n:ℝ) + 2))))⌉₊ ≤
      K * (I.n + 2) ^ (K * (1 + Nat.log 2 ρ)) * 2 ^ (K * d * ρ) := by
    exact_mod_cast hKn
  have hKc : c' * K ≤ c' * K + K + c' := by omega
  have hA : (I.n + 2) ^ (K * (1 + Nat.log 2 ρ)) ≤ (I.n + 2) ^ ((c' * K + K + c') * (1 + Nat.log 2 ρ)) :=
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))
  have hB : 2 ^ (K * d * ρ) ≤ 2 ^ ((c' * K + K + c') * d * ρ) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  refine RingCSP.Space2.OutputsWithinTimeSpace.mono hrun'' ?_ ?_
  · calc c' * ⌈(2:ℝ) ^ (c₀' * ((C0:ℝ) * ((d:ℝ) * (ρ:ℝ) + (1 + (Nat.log 2 ρ : ℝ)) * Real.logb 2 ((I.n:ℝ) + 2))))⌉₊ *
          (I.n + (encNats (d :: ρ :: g.length :: g ++ I.nats)).length + 1) ^ e'
        ≤ c' * (K * (I.n + 2) ^ (K * (1 + Nat.log 2 ρ)) * 2 ^ (K * d * ρ)) *
          (I.n + (encNats (d :: ρ :: g.length :: g ++ I.nats)).length + 1) ^ e' :=
          Nat.mul_le_mul (Nat.mul_le_mul le_rfl hKnat) le_rfl
      _ = (c' * K) * (I.n + 2) ^ (K * (1 + Nat.log 2 ρ)) * 2 ^ (K * d * ρ) *
          (I.n + (encNats (d :: ρ :: g.length :: g ++ I.nats)).length + 1) ^ e' := by ring
      _ ≤ (c' * K + K + c') * (I.n + 2) ^ ((c' * K + K + c') * (1 + Nat.log 2 ρ)) *
          2 ^ ((c' * K + K + c') * d * ρ) *
          (I.n + (encNats (d :: ρ :: g.length :: g ++ I.nats)).length + 1) ^ e' :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hKc hA) hB) le_rfl
  · exact Nat.mul_le_mul (by omega) le_rfl

end RingCSP.Sparse2
