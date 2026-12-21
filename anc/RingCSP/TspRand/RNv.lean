module

public import RingCSP.TspRand.RDefs
public import RingCSP.TspRand.RChoose
public import RingCSP.TspRand.RChooseExp
public import RingCSP.TspRand.RLayout

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp

theorem RNv_sum_rBList (z : ℕ) (F : ℕ × ℕ → ℕ) :
    ((rBList z).map F).sum = ∑ p ∈ range z, ∑ q ∈ range z, F (p, q) := by
  have hr : ∀ h : ℕ → ℕ, ((List.range z).map h).sum = ∑ p ∈ range z, h p := by
    intro h; clear F
    induction z with
    | zero => simp
    | succ z ih => simp [List.range_succ, Finset.sum_range_succ, ih]
  have hfl : ∀ L : List ℕ, (((L.flatMap fun p => (List.range z).map fun q => (p, q)).map F).sum)
      = (L.map fun p => ((List.range z).map fun q => F (p, q)).sum).sum := by
    intro L; induction L with
    | nil => simp
    | cons a L ih => simp [List.flatMap_cons, ih, Function.comp_def]
  rw [rBList, hfl, hr]; simp only [hr]

theorem RNv_clog_le (C : ℕ) (hC : 1 ≤ C) : (Nat.clog 2 C : ℝ) ≤ Real.logb 2 C + 1 := by
  rcases Nat.lt_or_ge 1 C with h | h
  · have h1 := Nat.pow_pred_clog_lt_self 2 h
    have h2 : ((2:ℝ) ^ (Nat.clog 2 C).pred) ≤ C := by exact_mod_cast h1.le
    have h3 : ((Nat.clog 2 C).pred : ℝ) ≤ Real.logb 2 C := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (by omega : 0 < C))]
      simpa [Real.rpow_natCast] using h2
    have h4 : (Nat.clog 2 C : ℝ) ≤ (Nat.clog 2 C).pred + 1 := by
      exact_mod_cast (by rw [Nat.pred_eq_sub_one]; omega : Nat.clog 2 C ≤ (Nat.clog 2 C).pred + 1)
    linarith
  · have : C = 1 := by omega
    subst this; simp

def RNv_g (x : ℕ × ℕ) : ℕ := if x.1.choose x.2 = 0 then 0 else x.2

theorem RNv_g_pos (x : ℕ × ℕ) : 0 < x.1.choose (RNv_g x) := by
  unfold RNv_g; split_ifs with h
  · simp
  · omega

theorem RNv_g_le (x : ℕ × ℕ) : RNv_g x ≤ x.2 := by
  unfold RNv_g; split_ifs <;> omega

theorem RNv_elem (x : ℕ × ℕ) :
    (Nat.clog 2 (x.1.choose x.2) : ℝ) ≤ Real.logb 2 (x.1.choose (RNv_g x)) + 1 := by
  by_cases h : x.1.choose x.2 = 0
  · simp [RNv_g, h]
  · have : RNv_g x = x.2 := by simp [RNv_g, h]
    rw [this]; exact RNv_clog_le _ (Nat.pos_of_ne_zero h)

theorem RNv_list (l : List (ℕ × ℕ)) :
    (((l.map fun x => Nat.clog 2 (x.1.choose x.2)).sum : ℕ) : ℝ) ≤
      l.length + Real.logb 2 (((l.map fun x => x.1.choose (RNv_g x)).prod : ℕ) : ℝ) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hp : 0 < (l.map fun x => x.1.choose (RNv_g x)).prod :=
      List.prod_pos (by simp only [List.mem_map]; rintro _ ⟨y, -, rfl⟩; exact RNv_g_pos y)
    have hx := RNv_elem x
    simp only [List.map_cons, List.sum_cons, List.prod_cons, Nat.cast_add, Nat.cast_mul,
      List.length_cons, Nat.cast_succ]
    rw [Real.logb_mul (by exact_mod_cast (RNv_g_pos x).ne') (by exact_mod_cast hp.ne')]
    linarith

theorem RNv_fiber (s : Finset ℕ) (f : ℕ → ℕ) (z : ℕ) :
    ∑ p ∈ range z, (s.filter (fun i => f i = p)).card ≤ s.card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum; intro i _
  rw [Finset.sum_ite_eq]; split_ifs <;> simp

theorem RNv_step (A : ℝ) (k : ℕ) (hk : 1 ≤ k) (hA : 3 * (k + 1) ≤ A) :
    (A / k) ^ k ≤ (A / (k + 1 : ℕ)) ^ (k + 1) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hA0 : 0 < A := by linarith
  have he : ((1 : ℝ) + 1 / k) ^ k ≤ 3 := by
    have h1 : (1 : ℝ) + 1 / k ≤ Real.exp (1 / k) := by
      have := Real.add_one_le_exp (1 / (k : ℝ)); linarith
    calc ((1 : ℝ) + 1 / k) ^ k ≤ Real.exp (1 / k) ^ k :=
          pow_le_pow_left₀ (by positivity) h1 k
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hsplit : A / k = (A / (k + 1 : ℕ)) * (1 + 1 / k) := by
    push_cast; field_simp
  rw [hsplit, mul_pow, pow_succ]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc ((1 : ℝ) + 1 / k) ^ k ≤ 3 := he
    _ ≤ A / (k + 1 : ℕ) := by
      rw [le_div_iff₀ (by positivity)]; push_cast; linarith

theorem RNv_mono (A : ℝ) (n : ℕ) (hA : 3 * n ≤ A) :
    ∀ k : ℕ, 1 ≤ k → k ≤ n → (A / k) ^ k ≤ (A / n) ^ n := by
  intro k hk hkn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  clear hkn
  induction d with
  | zero => simp
  | succ d ih =>
    have hA' : 3 * ((k + d : ℕ) : ℝ) ≤ A := by push_cast at hA ⊢; linarith
    refine (ih hA').trans ?_
    have := RNv_step A (k + d) (by omega) (by push_cast at hA ⊢; linarith)
    simpa [add_assoc] using this

theorem RNv_arith (N K n m : ℕ) (hN : N ≤ 2 * m) (hK : K ≤ n) (hn : 1 ≤ n) (hm : n ≤ m) :
    Real.logb 2 (N.choose K : ℝ) ≤ n * Real.logb 2 (6 * (m + 1) / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hAn : (1 : ℝ) ≤ 6 * (m + 1) / n := by
    rw [le_div_iff₀ hn0]; have : (n : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hR : 0 ≤ (n : ℝ) * Real.logb 2 (6 * (m + 1) / n) :=
    mul_nonneg hn0.le (Real.logb_nonneg (by norm_num) hAn)
  rcases Nat.eq_zero_or_pos K with hK0 | hK0
  · subst hK0; simpa using hR
  rcases Nat.eq_zero_or_pos (N.choose K) with hC | hC
  · rw [hC]; simpa using hR
  have hK1 : (0 : ℝ) < K := by exact_mod_cast hK0
  have h1 := choose_le_three_pow N K hK0
  have h2 : (3 * N / K : ℝ) ^ K ≤ (6 * (m + 1) / K) ^ K := by
    apply pow_le_pow_left₀ (by positivity)
    apply div_le_div_of_nonneg_right _ hK1.le
    have : (N : ℝ) ≤ 2 * m := by exact_mod_cast hN
    linarith
  have h3 := RNv_mono (6 * (m + 1)) n (by
    have : (n : ℝ) ≤ m := by exact_mod_cast hm
    linarith) K hK0 hK
  have h4 : (N.choose K : ℝ) ≤ (6 * (m + 1) / n) ^ n := h1.trans (h2.trans (by exact_mod_cast h3))
  calc Real.logb 2 (N.choose K : ℝ) ≤ Real.logb 2 ((6 * (m + 1) / n) ^ n) :=
        Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hC) h4
    _ = n * Real.logb 2 (6 * (m + 1) / n) := by rw [Real.logb_pow]

theorem RNv_dom_length (P : Digraph) (p q : ℕ) :
    (rDom P p q).length = 2 * ((range P.arcs.length).filter fun i =>
      (arcAt P i).1 % tZ P.n = p ∧ (arcAt P i).2 % tZ P.n = q).card := by
  unfold rDom
  rw [List.length_flatMap]
  simp only [List.length_cons, List.length_nil]
  rw [List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]
  congr 1

theorem RNv_dom_sum (P : Digraph) :
    ∑ p ∈ range (tZ P.n), ∑ q ∈ range (tZ P.n), (rDom P p q).length ≤ 2 * P.arcs.length := by
  simp only [RNv_dom_length, ← Finset.mul_sum]
  apply Nat.mul_le_mul_left
  calc ∑ p ∈ range (tZ P.n), ∑ q ∈ range (tZ P.n), ((range P.arcs.length).filter fun i =>
          (arcAt P i).1 % tZ P.n = p ∧ (arcAt P i).2 % tZ P.n = q).card
      = ∑ p ∈ range (tZ P.n), ∑ q ∈ range (tZ P.n), (((range P.arcs.length).filter fun i =>
          (arcAt P i).1 % tZ P.n = p).filter fun i => (arcAt P i).2 % tZ P.n = q).card := by
        simp only [Finset.filter_filter]
    _ ≤ ∑ p ∈ range (tZ P.n), ((range P.arcs.length).filter fun i =>
          (arcAt P i).1 % tZ P.n = p).card := Finset.sum_le_sum fun p _ => RNv_fiber _ _ _
    _ ≤ _ := (RNv_fiber _ _ _).trans (by simp)

theorem RNv_guess_sum (n z : ℕ) (r : List ℕ) (hr : RGuessOK n z r) :
    ∑ p ∈ range z, ∑ q ∈ range z, rgAt z r p q ≤ n := by
  rw [Finset.sum_congr rfl fun p hp => (hr.2 p (Finset.mem_range.1 hp)).1]
  exact (RNv_fiber _ _ _).trans (by simp)

theorem RNv_main (P : Digraph) (hn : 1 ≤ P.n) (hm : P.n ≤ P.arcs.length)
    (r : List ℕ) (hr : RGuessOK P.n (tZ P.n) r) :
    (rNv P r : ℝ) ≤ (tZ P.n : ℝ) ^ 2 + P.n * Real.logb 2 (6 * (P.arcs.length + 1) / P.n) := by
  set z := tZ P.n with hz
  set l := (rBList z).map fun b => ((rDom P b.1 b.2).length, rgAt z r b.1 b.2) with hl
  have h1 : rNv P r = (l.map fun x => Nat.clog 2 (x.1.choose x.2)).sum := by
    simp only [rNv, hl, List.map_map]; rfl
  have hlen : l.length = z * z := by simp [hl, rBList_length]
  have hN : (l.map Prod.fst).sum ≤ 2 * P.arcs.length := by
    have : (l.map Prod.fst).sum = ∑ p ∈ range z, ∑ q ∈ range z, (rDom P p q).length := by
      rw [← RNv_sum_rBList z (fun b => (rDom P b.1 b.2).length)]
      simp only [hl, List.map_map]; rfl
    rw [this]; exact RNv_dom_sum P
  have hK : (l.map RNv_g).sum ≤ P.n := by
    have h2 : (l.map Prod.snd).sum = ∑ p ∈ range z, ∑ q ∈ range z, rgAt z r p q := by
      rw [← RNv_sum_rBList z (fun b => rgAt z r b.1 b.2)]
      simp only [hl, List.map_map]; rfl
    calc (l.map RNv_g).sum ≤ (l.map Prod.snd).sum := List.sum_le_sum fun x _ => RNv_g_le x
      _ ≤ P.n := by rw [h2]; exact RNv_guess_sum _ _ _ hr
  have hP := prod_choose_le (l.map fun x => (x.1, RNv_g x))
  simp only [List.map_map, Function.comp_def] at hP
  have hpos : 0 < (l.map fun x => x.1.choose (RNv_g x)).prod :=
    List.prod_pos (by simp only [List.mem_map]; rintro _ ⟨y, -, rfl⟩; exact RNv_g_pos y)
  have hL := RNv_list l
  rw [hlen] at hL
  have hlog : Real.logb 2 (((l.map fun x => x.1.choose (RNv_g x)).prod : ℕ) : ℝ) ≤
      Real.logb 2 (((l.map Prod.fst).sum.choose (l.map RNv_g).sum : ℕ) : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hpos) (by exact_mod_cast hP)
  have hA := RNv_arith _ _ _ _ hN hK hn hm
  rw [h1, sq]
  rw [Nat.cast_mul] at hL
  linarith

/-- **S03.** -/
theorem rNv_le (P : Digraph) (hwf : P.WellFormed) (hn : 1 ≤ P.n) (hm : P.n ≤ P.arcs.length)
    (r : List ℕ) (hr : RGuessOK P.n (tZ P.n) r) :
    (rNv P r : ℝ) ≤ (tZ P.n : ℝ) ^ 2 + P.n * Real.logb 2 (6 * (P.arcs.length + 1) / P.n) :=
  RNv_main P hn hm r hr

end RingCSP.TspRand
