module

public import RingCSP.UnifSeg.SZComb
public import RingCSP.Unif.UZBase

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg RingCSP.Unif

private theorem szbase_choose_two (n : ℕ) : 2 * n.choose 2 + n = n * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (n + 1).choose 2 = n.choose 1 + n.choose 2 from Nat.choose_succ_succ n 1,
      Nat.choose_one_right]
    nlinarith [ih]

/-- **Z03.** -/
theorem zachS_zero (c1 cp x0 : ℕ) : ZAchS c1 cp x0 0 (1 / 2) 3 := by
  unfold ZAchS
  intro lam hlam fr ctx pad hK hd _hpad t ht
  have hK1 : 1 ≤ fr.K := by
    rw [hK]; exact Nat.one_le_two_pow
  have htail : (ksS x0 0).tail = [] := by simp [ksS]
  have hO : ampOKS [] fr = false := rfl
  rw [htail, costS, ← hK]
  have hb := uwzS_znf_brute_le c1 cp [] pad fr ctx hO t ht
  have hYeq : fr.shape.cdProd (fun _ => 0) 0 0 = ((pairs fr.K).map fun e => fr.d e.1 e.2).prod := by
    unfold SFrame.shape CG.cdProd edgesOver
    simp [shapeCG]
  have hYle : fr.shape.cdProd (fun _ => 0) 0 0 ≤ 2 ^ (lam * fr.K.choose 2) := by
    rw [hYeq, pow_mul, ← length_pairs fr.K]
    have h := List.prod_le_pow_length ((pairs fr.K).map fun e => fr.d e.1 e.2) (2 ^ lam) ?_
    · rw [List.length_map] at h
      exact h
    · intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      obtain ⟨a, b⟩ := e
      obtain ⟨hab, hbK⟩ := (mem_pairs _ _ _).1 he
      exact (hd a b hab hbK).2
  have hc2 := szbase_choose_two fr.K
  have hmr : 2 * (lam * fr.K.choose 2) + lam * fr.K = lam * (fr.K * fr.K) := by
    rw [← hc2]; ring
  have hmr' : (2:ℝ) * ((lam:ℝ) * (fr.K.choose 2 : ℕ)) + (lam:ℝ) * fr.K
      = (lam:ℝ) * ((fr.K:ℝ) * fr.K) := by
    exact_mod_cast hmr
  have hlamr : (1:ℝ) ≤ lam := by exact_mod_cast hlam
  have hx0 : (0:ℝ) ≤ (lam:ℝ) * fr.K / 2 := by positivity
  have hKr : (fr.K:ℝ) ≤ 2 * ((lam:ℝ) * fr.K / 2) := by nlinarith [(Nat.cast_nonneg fr.K : (0:ℝ) ≤ fr.K)]
  have h2x : 2 * ((lam:ℝ) * fr.K / 2) ≤ 8 * (2:ℝ) ^ ((lam:ℝ) * fr.K / 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    have h1 := Real.add_one_le_exp (Real.log 2 * ((lam:ℝ) * fr.K / 2))
    have hl := Real.log_two_gt_d9
    nlinarith [mul_nonneg (sub_nonneg.2 hl.le) hx0]
  have hK8 : (fr.K:ℝ) ≤ 8 * (2:ℝ) ^ ((lam:ℝ) * fr.K / 2) := by linarith
  have hphi : (1:ℝ) ≤ phi lam := by
    unfold phi
    have h1 : (1:ℝ) ≤ Real.sqrt lam := by
      rw [show (1:ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt hlamr
    have h2 : (1:ℝ) ≤ Real.logb 2 ((lam:ℝ) + 2) := by
      rw [show (1:ℝ) = Real.logb 2 2 from (Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)).symm]
      exact (Real.logb_le_logb (by norm_num) (by norm_num) (by positivity)).2 (by linarith)
    nlinarith
  have h8 : (8:ℝ) ≤ (2:ℝ) ^ (3 * phi lam) := by
    have h3 : (2:ℝ) ^ (3:ℝ) ≤ (2:ℝ) ^ (3 * phi lam) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h8' : (2:ℝ) ^ (3:ℝ) = 8 := by
      rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]; norm_num
    linarith
  have key1 : (fr.K:ℝ) * (2:ℝ) ^ (lam * fr.K.choose 2)
      ≤ 8 * (2:ℝ) ^ ((lam:ℝ) * fr.K / 2) * (2:ℝ) ^ (lam * fr.K.choose 2) :=
    mul_le_mul_of_nonneg_right hK8 (by positivity)
  have key2 : (2:ℝ) ^ ((lam:ℝ) * fr.K / 2) * (2:ℝ) ^ (lam * fr.K.choose 2)
      = (2:ℝ) ^ ((lam:ℝ) * fr.K / 2 + ((lam * fr.K.choose 2 : ℕ) : ℝ)) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
  have hsum : (lam:ℝ) * fr.K / 2 + ((lam * fr.K.choose 2 : ℕ) : ℝ)
      = (fr.K:ℝ) ^ 2 * lam / 2 := by
    push_cast
    linear_combination (1 / 2 : ℝ) * hmr'
  have hE : (2:ℝ) ^ ((1 / 2 : ℝ) * (fr.K:ℝ) ^ 2 * (lam:ℝ) + 3 * phi lam)
      = (2:ℝ) ^ (3 * phi lam) * (2:ℝ) ^ ((fr.K:ℝ) ^ 2 * lam / 2) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    ring
  have key3 : (8:ℝ) * (2:ℝ) ^ ((fr.K:ℝ) ^ 2 * lam / 2)
      ≤ (2:ℝ) ^ ((1 / 2 : ℝ) * (fr.K:ℝ) ^ 2 * (lam:ℝ) + 3 * phi lam) := by
    rw [hE]
    exact mul_le_mul_of_nonneg_right h8 (by positivity)
  have hKY : ((fr.K * fr.shape.cdProd (fun _ => 0) 0 0 : ℕ) : ℝ)
      ≤ (2:ℝ) ^ ((1 / 2 : ℝ) * (fr.K:ℝ) ^ 2 * (lam:ℝ) + 3 * phi lam) := by
    have h0 : fr.K * fr.shape.cdProd (fun _ => 0) 0 0 ≤ fr.K * 2 ^ (lam * fr.K.choose 2) :=
      Nat.mul_le_mul_left _ hYle
    have h0r : ((fr.K * fr.shape.cdProd (fun _ => 0) 0 0 : ℕ) : ℝ)
        ≤ (fr.K:ℝ) * (2:ℝ) ^ (lam * fr.K.choose 2) := by
      exact_mod_cast h0
    calc ((fr.K * fr.shape.cdProd (fun _ => 0) 0 0 : ℕ) : ℝ)
        ≤ (fr.K:ℝ) * (2:ℝ) ^ (lam * fr.K.choose 2) := h0r
      _ ≤ 8 * (2:ℝ) ^ ((lam:ℝ) * fr.K / 2) * (2:ℝ) ^ (lam * fr.K.choose 2) := key1
      _ = 8 * ((2:ℝ) ^ ((lam:ℝ) * fr.K / 2) * (2:ℝ) ^ (lam * fr.K.choose 2)) := by ring
      _ = 8 * (2:ℝ) ^ ((lam:ℝ) * fr.K / 2 + ((lam * fr.K.choose 2 : ℕ) : ℝ)) := by rw [key2]
      _ = 8 * (2:ℝ) ^ ((fr.K:ℝ) ^ 2 * lam / 2) := by rw [hsum]
      _ ≤ _ := key3
  have hYF := Nat.le_floor hKY
  have hYF' : fr.shape.cdProd (fun _ => 0) 0 0 ≤ ⌊(2:ℝ) ^ ((1 / 2 : ℝ) * (fr.K:ℝ) ^ 2 * (lam:ℝ) + 3 * phi lam)⌋₊ :=
    le_trans (Nat.le_mul_of_pos_left _ hK1) hYF
  nlinarith [Nat.mul_le_mul_right t hYF]

end RingCSP.UnifSeg
