module

public import RingCSP.Unif.UNodeDefs
public import RingCSP.Unif.SWidth
public import RingCSP.Rcsp.GenDefs

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg

/-- Blocks are `< g`. -/
theorem blockS_lt (g : ℕ) (hg : 0 < g) (sd : SData) (c : ℕ) : blockS g sd c < g := by
  unfold blockS
  split_ifs <;> omega

private theorem UNBlock_list_range_prod (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]; simp

private theorem UNBlock_L_ge_one (S : Shape) (hS : S.Reduced) : 1 ≤ S.totalWidth := by
  obtain ⟨hm, hsc, hd, -⟩ := hS
  let c : Fin S.m := ⟨0, hm⟩
  obtain ⟨x, hx⟩ := hsc c
  have hw : ∀ y, 0 ≤ S.width y := fun y => by
    unfold Shape.width
    apply Real.logb_nonneg (by norm_num)
    exact_mod_cast (show 1 ≤ S.dom y by have := hd y; omega)
  have h1 : 1 ≤ S.width x := by
    unfold Shape.width
    rw [Real.le_logb_iff_rpow_le (by norm_num)
      (by exact_mod_cast (show 0 < S.dom x by have := hd x; omega))]
    simpa using (show (2:ℝ) ≤ S.dom x by exact_mod_cast hd x)
  have h2 : S.width x ≤ S.cwidth c :=
    Finset.single_le_sum (f := S.width) (fun y _ => hw y) hx
  have hcw : ∀ c' : Fin S.m, 0 ≤ S.cwidth c' := fun c' =>
    Finset.sum_nonneg (fun y _ => hw y)
  have h3 : S.cwidth c ≤ S.totalWidth :=
    Finset.single_le_sum (f := S.cwidth) (fun c' _ => hcw c') (Finset.mem_univ c)
  linarith

private theorem UNBlock_Dtot_ge_two (S : Shape) (hS : S.Reduced) : 2 ≤ Dtot (sdata S) := by
  have h := two_rpow_totalWidth S
  have hL := UNBlock_L_ge_one S hS
  have : (2:ℝ) ≤ (Dtot (sdata S) : ℝ) := by
    rw [← h]
    calc (2:ℝ) = 2 ^ (1:ℝ) := by simp
      _ ≤ 2 ^ S.totalWidth := Real.rpow_le_rpow_of_exponent_le (by norm_num) hL
  exact_mod_cast this

private theorem UNBlock_prefixW_nonneg (S : Shape) (hS : S.Reduced) (c : Fin S.m) :
    0 ≤ RT.prefixW S c := by
  obtain ⟨-, -, hd, -⟩ := hS
  unfold RT.prefixW
  apply Finset.sum_nonneg
  intro c' _
  unfold Shape.cwidth
  apply Finset.sum_nonneg
  intro y _
  unfold Shape.width
  apply Real.logb_nonneg (by norm_num)
  exact_mod_cast (show 1 ≤ S.dom y by have := hd y; omega)

private theorem UNBlock_two_rpow_prefixW (S : Shape) (c : Fin S.m) :
    (2 : ℝ) ^ (RT.prefixW S c) = (Dpre (sdata S) c : ℝ) := by
  unfold RT.prefixW
  rw [Real.rpow_sum_of_pos (by norm_num)]
  simp_rw [two_rpow_cwidth]
  unfold Dpre
  rw [UNBlock_list_range_prod (cProd (sdata S)), Nat.cast_prod]
  rw [Finset.prod_filter]
  have key : ∀ i : Fin S.m, (if i < c then (cProd (sdata S) i.val : ℝ) else 1) =
      (fun j : ℕ => if j < c.val then (cProd (sdata S) j : ℝ) else 1) i.val := by
    intro i
    simp only [Fin.lt_def]
  rw [Finset.prod_congr rfl (fun i _ => key i),
    Fin.prod_univ_eq_prod_range (fun j : ℕ => if j < c.val then (cProd (sdata S) j : ℝ) else 1) S.m]
  have hc := c.isLt
  rw [← Finset.prod_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

private theorem UNBlock_floor_count (f n : ℕ) :
    ((List.range n).filter fun k => decide (k ≤ f)).length = min n (f + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases hk : k ≤ f
    · simp [hk]; omega
    · simp [hk]; omega

/-- **N03.** `blockS` is Part A's block map. -/
theorem blockS_eq_blockOf (S : Shape) (hS : S.Reduced) (g : ℕ) (hg : 0 < g) (c : Fin S.m) :
    blockS g (sdata S) c = (RT.blockOf S g hg c).val := by
  have hD := UNBlock_Dtot_ge_two S hS
  have hL := UNBlock_L_ge_one S hS
  have hLpos : 0 < S.totalWidth := by linarith
  have hP := UNBlock_prefixW_nonneg S hS c
  have hPD := UNBlock_two_rpow_prefixW S c
  have hDt := two_rpow_totalWidth S
  have hpred : ∀ k : ℕ, decide (Dtot (sdata S) ^ k ≤ Dpre (sdata S) c ^ g) =
      decide (k ≤ ⌊(g : ℝ) * RT.prefixW S c / S.totalWidth⌋₊) := by
    intro k
    rw [decide_eq_decide, ← Nat.cast_le (α := ℝ)]
    push_cast
    rw [← hDt, ← hPD]
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), Real.rpow_le_rpow_left_iff (by norm_num),
      Nat.le_floor_iff (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hP) hLpos.le),
      le_div_iff₀ hLpos]
    constructor <;> intro h <;> linarith [mul_comm (k : ℝ) S.totalWidth,
      mul_comm (g : ℝ) (RT.prefixW S c)]
  have hcount : ((List.range (g + 1)).filter fun k =>
      decide (Dtot (sdata S) ^ k ≤ Dpre (sdata S) c ^ g)).length =
      min (g + 1) (⌊(g : ℝ) * RT.prefixW S c / S.totalWidth⌋₊ + 1) := by
    rw [List.filter_congr (fun k _ => hpred k)]
    exact UNBlock_floor_count _ _
  unfold blockS
  rw [if_neg (by omega), hcount,
    show (RT.blockOf S g hg c).val = min (g - 1) ⌊(g : ℝ) * RT.prefixW S c / S.totalWidth⌋₊ from rfl]
  omega

end RingCSP.Unif
