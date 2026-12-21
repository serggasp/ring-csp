module

public import RingCSP.Steps.F4Arith
public import RingCSP.Cont.TArity

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps RingCSPSpecCont RingCSP.Cont RingCSP.Cont.TM

private lemma FILE_mem : ∀ (k B : ℕ) (L : List ℕ), L ∈ allLists k B → L.length = k ∧ ∀ x ∈ L, x ≤ B
  | 0, B, L, h => by
    simp [allLists] at h
    subst h
    simp
  | k + 1, B, L, h => by
    simp only [allLists, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨a, ha, M, hM, rfl⟩ := h
    obtain ⟨h1, h2⟩ := FILE_mem k B M hM
    refine ⟨by simp [h1], ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · exact h2 x hx

private lemma FILE_find (p : ℕ → Bool) (m a : ℕ) (h : (List.range m).find? p = some a) :
    p a = true ∧ a < m ∧ ∀ w < m, p w = true → a ≤ w := by
  induction m generalizing a with
  | zero => simp at h
  | succ k ih =>
    rw [List.range_succ, List.find?_append] at h
    cases hk : (List.range k).find? p with
    | none =>
      rw [hk] at h
      simp only [Option.none_or, List.find?_singleton] at h
      split_ifs at h with hp
      cases h
      refine ⟨hp, by omega, fun w hw hpw => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hw with hw | hw
      · exact absurd hpw (List.find?_eq_none.1 hk w (List.mem_range.2 hw))
      · omega
    | some b =>
      rw [hk] at h
      simp only [Option.some_or] at h
      cases h
      obtain ⟨h1, h2, h3⟩ := ih _ hk
      refine ⟨h1, by omega, fun w hw hpw => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hw with hw | hw
      · exact h3 w hw hpw
      · omega

private lemma FILE_tZ (n : ℕ) : n ≤ tZ n ^ 3 ∧ ∀ w ≤ n, n ≤ w ^ 3 → tZ n ≤ w := by
  unfold tZ
  rcases h : (List.range (n + 1)).find? (fun z => decide (n ≤ z ^ 3)) with _ | a
  · exfalso
    have := List.find?_eq_none.1 h n (List.mem_range.2 (by omega))
    simp at this
    have : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
    omega
  · obtain ⟨h1, _, h3⟩ := FILE_find _ _ _ h
    simp only [Option.getD_some]
    exact ⟨by simpa using h1, fun w hw hpw => h3 w (by omega) (by simpa using hpw)⟩

private lemma FILE_clog_le (m : ℕ) : (Nat.clog 2 m : ℝ) ≤ Real.logb 2 m + 1 ∧ 0 ≤ Real.logb 2 m := by
  rcases le_or_gt m 1 with h | h
  · have : Nat.clog 2 m = 0 := Nat.clog_of_right_le_one h 2
    rw [this]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h0 | h0 <;> subst h0 <;> simp
  · have h2 : 2 ^ (Nat.clog 2 m).pred < m := Nat.pow_pred_clog_lt_self 2 h
    have h3 : (2 : ℝ) ^ ((Nat.clog 2 m).pred : ℝ) < m := by
      rw [Real.rpow_natCast]; exact_mod_cast h2
    have hm : (0 : ℝ) < m := by positivity
    have h4 : ((Nat.clog 2 m).pred : ℝ) < Real.logb 2 m := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) hm]; exact h3
    have h5 : (Nat.clog 2 m : ℝ) ≤ (Nat.clog 2 m).pred + 1 := by
      have : Nat.clog 2 m ≤ (Nat.clog 2 m).pred + 1 := by rw [Nat.pred_eq_sub_one]; omega
      exact_mod_cast this
    refine ⟨by linarith, ?_⟩
    apply Real.logb_nonneg (by norm_num)
    have : (1 : ℝ) < m := by exact_mod_cast h
    linarith

/-- `δ ≤ 2 log₂(n+4)` for `n ≥ 3`. -/
private lemma FILE_delta (n : ℕ) (hn : 3 ≤ n) :
    (tDelta n : ℝ) ≤ 2 * Real.logb 2 ((n : ℝ) + 4) := by
  have hy2 : (2 : ℝ) ≤ Real.logb 2 ((n : ℝ) + 4) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]; norm_num
  have hc := FILE_clog_le (n - 1)
  have hle : Real.logb 2 ((n - 1 : ℕ) : ℝ) ≤ Real.logb 2 ((n : ℝ) + 4) := by
    apply Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < n - 1))
    have : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    linarith
  have : (tDelta n : ℝ) ≤ max 1 ((Nat.clog 2 (n - 1) : ℕ) : ℝ) := by
    unfold tDelta; push_cast; exact le_rfl
  exact this.trans (max_le (by linarith) (by linarith [hc.1]))

/-- `z² ≤ 4 n^{2/3}` for `n ≥ 1`. -/
private lemma FILE_zz (n : ℕ) (hn : 1 ≤ n) :
    (tZ n : ℝ) * (tZ n : ℝ) ≤ 4 * (n : ℝ) ^ (2 / 3 : ℝ) := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set c := (n : ℝ) ^ (1 / 3 : ℝ)
  have hc1 : 1 ≤ c := Real.one_le_rpow hnr (by norm_num)
  have hc3 : c ^ 3 = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hcn : c ≤ n := by
    have : c ≤ c ^ 3 := by
      have : c * 1 ≤ c * c ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hc1) (by linarith)
      nlinarith
    linarith
  set w := ⌈c⌉₊
  have hwn : w ≤ n := Nat.ceil_le.2 hcn
  have hw3 : n ≤ w ^ 3 := by
    have h1 : c ≤ w := Nat.le_ceil c
    have h2 : (n : ℝ) ≤ (w : ℝ) ^ 3 := by
      rw [← hc3]; exact pow_le_pow_left₀ (by linarith) h1 3
    exact_mod_cast h2
  have hzw : tZ n ≤ w := (FILE_tZ n).2 w hwn hw3
  have hz : (tZ n : ℝ) ≤ 2 * c := by
    have h1 : (tZ n : ℝ) ≤ w := by exact_mod_cast hzw
    have h2 : (w : ℝ) < c + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hc2 : c ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  rw [← hc2]
  have h0 : (0 : ℝ) ≤ tZ n := by positivity
  have := mul_le_mul hz hz h0 (by linarith)
  nlinarith

theorem guess_size : ∃ c : ℝ, 0 < c ∧ ∀ G : Digraph, 3 ≤ G.n → ∀ r ∈ tGuesses G,
    (r.length : ℝ) * Real.logb 2 (G.n + 1) ≤ c * G.n / Real.logb 2 G.n ∧ ∀ a ∈ r, a ≤ G.n := by
  obtain ⟨c₀, hc₀, hA⟩ := arith_bounds
  refine ⟨8 * c₀, by linarith, fun G hG r hr => ?_⟩
  unfold tGuesses at hr
  obtain ⟨hr1, -⟩ := List.mem_filter.1 hr
  obtain ⟨hlen, hbd⟩ := FILE_mem _ _ r hr1
  refine ⟨?_, hbd⟩
  have hA' := (hA G.n hG).1
  have hδ := FILE_delta G.n hG
  have hz2 := FILE_zz G.n (by omega)
  have hlen' : (r.length : ℝ) = (tDelta G.n : ℝ) * ((tZ G.n : ℝ) * (tZ G.n : ℝ)) := by
    rw [hlen]; push_cast; ring
  have hn3 : (3 : ℝ) ≤ G.n := by exact_mod_cast hG
  have hy0 : (0 : ℝ) ≤ Real.logb 2 ((G.n : ℝ) + 4) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hl1 : Real.logb 2 ((G.n : ℝ) + 1) ≤ Real.logb 2 ((G.n : ℝ) + 4) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  have hl0 : (0 : ℝ) ≤ Real.logb 2 ((G.n : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hzz0 : (0 : ℝ) ≤ (tZ G.n : ℝ) * (tZ G.n : ℝ) := by positivity
  have hN0 : (0 : ℝ) ≤ (G.n : ℝ) ^ (2 / 3 : ℝ) := by positivity
  have key : (r.length : ℝ) * Real.logb 2 ((G.n : ℝ) + 1) ≤
      8 * ((G.n : ℝ) ^ (2 / 3 : ℝ) * Real.logb 2 ((G.n : ℝ) + 4) ^ 2) := by
    rw [hlen']
    have h1 : (tDelta G.n : ℝ) * ((tZ G.n : ℝ) * (tZ G.n : ℝ)) ≤
        (2 * Real.logb 2 ((G.n : ℝ) + 4)) * (4 * (G.n : ℝ) ^ (2 / 3 : ℝ)) :=
      mul_le_mul hδ hz2 hzz0 (by linarith)
    have h2 := mul_le_mul h1 hl1 hl0
      (mul_nonneg (by linarith) (by positivity))
    calc (tDelta G.n : ℝ) * ((tZ G.n : ℝ) * (tZ G.n : ℝ)) * Real.logb 2 ((G.n : ℝ) + 1)
        ≤ (2 * Real.logb 2 ((G.n : ℝ) + 4)) * (4 * (G.n : ℝ) ^ (2 / 3 : ℝ))
            * Real.logb 2 ((G.n : ℝ) + 4) := h2
      _ = 8 * ((G.n : ℝ) ^ (2 / 3 : ℝ) * Real.logb 2 ((G.n : ℝ) + 4) ^ 2) := by ring
  have hfinal : 8 * ((G.n : ℝ) ^ (2 / 3 : ℝ) * Real.logb 2 ((G.n : ℝ) + 4) ^ 2) ≤
      8 * c₀ * G.n / Real.logb 2 G.n := by
    have := mul_le_mul_of_nonneg_left hA' (by norm_num : (0 : ℝ) ≤ 8)
    calc _ ≤ 8 * (c₀ * G.n / Real.logb 2 G.n) := this
      _ = 8 * c₀ * G.n / Real.logb 2 G.n := by ring
  exact key.trans hfinal

end RingCSP.Steps
