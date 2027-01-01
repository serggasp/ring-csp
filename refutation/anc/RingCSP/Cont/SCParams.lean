module

public import RingCSP.Cont.SCDefs

@[expose] public section

namespace RingCSP.Cont.SC

open Finset RingCSPSpecCont RingCSP.Cont

private theorem scK_foldl_ge (g : ℕ → ℕ) : ∀ (l : List ℕ) (a : ℕ),
    a ≤ l.foldl (fun acc i => max acc (g i)) a
  | [], _ => le_rfl
  | _ :: xs, _ =>
    le_trans (le_max_left _ _) (scK_foldl_ge g xs _)

private theorem scK_foldl_mem (g : ℕ → ℕ) : ∀ (l : List ℕ) (a i : ℕ), i ∈ l →
    g i ≤ l.foldl (fun acc i => max acc (g i)) a
  | [], _, _, hi => by simp at hi
  | x :: xs, _, i, hi => by
    rcases List.mem_cons.mp hi with rfl | hi
    · exact le_trans (le_max_right _ _) (scK_foldl_ge g xs _)
    · exact scK_foldl_mem g xs _ i hi

private theorem scK_foldl_le (g : ℕ → ℕ) (b : ℕ) : ∀ (l : List ℕ) (a : ℕ),
    a ≤ b → (∀ i ∈ l, g i ≤ b) → l.foldl (fun acc i => max acc (g i)) a ≤ b
  | [], _, ha, _ => ha
  | x :: xs, _, ha, hg =>
    scK_foldl_le g b xs _ (max_le ha (hg x (List.mem_cons_self))) (fun i hi => hg i (List.mem_cons_of_mem _ hi))

theorem scL_facts (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k)
    (hκ : (k : ℝ) / Real.sqrt (Real.logb 2 n) ≤ 1 / 3) :
    1 ≤ scL n ∧ 2 * k * scL n ≤ n := by
  have hx : (0:ℝ) < Real.logb 2 n := by
    apply Real.logb_pos (by norm_num)
    exact_mod_cast (by omega : 1 < n)
  have hs : 0 < Real.sqrt (Real.logb 2 n) := Real.sqrt_pos.mpr hx
  have h3 : (3 * k : ℝ) ≤ Real.sqrt (Real.logb 2 n) := by
    rw [div_le_iff₀ hs] at hκ; linarith
  have h9 : (9 * (k : ℝ)^2) ≤ Real.logb 2 n := by
    have := pow_le_pow_left₀ (by positivity) h3 2
    have hsq := Real.sq_sqrt hx.le
    nlinarith
  have hL : 9 * k^2 ≤ Nat.log 2 n := by
    by_contra h
    have h := not_le.mp h
    have h1 : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ Real.logb 2 n := by
      have : Nat.log 2 n + 1 ≤ 9 * k^2 := h
      have : ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ ((9 * k^2 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this ⊢
      linarith
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast] at h1
    have h2 : 2 ^ (Nat.log 2 n + 1) ≤ n := by exact_mod_cast h1
    have h4 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    omega
  set L := Nat.log 2 n with hLdef
  set s := Nat.sqrt L with hsdef
  have hlt : 3 * k < s + 1 := by
    have h5 : (3 * k) * (3 * k) < (s + 1) * (s + 1) := by
      have := Nat.lt_succ_sqrt L
      nlinarith
    exact Nat.mul_self_lt_mul_self_iff.mp h5
  have hL2k : 2 * k ≤ s + 1 := by omega
  have hLn : L < n := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_log_le_self 2 (by omega))
  have hsL : s ≤ L := Nat.sqrt_le_self L
  have hsn : s + 1 ≤ n := by omega
  have hscL : scL n = n / (s + 1) := rfl
  rw [hscL]
  refine ⟨Nat.div_pos hsn (by omega), ?_⟩
  calc 2 * k * (n / (s + 1)) ≤ (s + 1) * (n / (s + 1)) := Nat.mul_le_mul_right _ hL2k
    _ ≤ n := Nat.mul_div_le n (s + 1)

theorem scK_le (I : SCInst) (k : ℕ) (hk1 : 1 ≤ k) (hk : ∀ i < I.m, (I.setOf i).card ≤ k) :
    scK I ≤ k ∧ 1 ≤ scK I ∧ ∀ i < I.m, (I.setOf i).card ≤ scK I := by
  have hF : (List.range I.m).foldl (fun acc i => max acc ((I.setOf i).card)) 0 ≤ k :=
    scK_foldl_le (fun i => (I.setOf i).card) k _ 0 (by omega)
      (fun i hi => hk i (List.mem_range.mp hi))
  refine ⟨max_le hk1 hF, le_max_left _ _, fun i hi => ?_⟩
  exact le_trans (scK_foldl_mem (fun i => (I.setOf i).card) _ 0 i (List.mem_range.mpr hi))
    (le_max_right _ _)

end RingCSP.Cont.SC
