module

public import RingCSP.Rcsp.GI
public import RingCSP.Rcsp.OracleSum

@[expose] public section

namespace RingCSP.Rcsp

/-- `2 · C(K,2) + K = K²`. -/
private theorem two_choose_two_add (K : ℕ) (hK : 2 ≤ K) : 2 * K.choose 2 + K = K * K := by
  rw [Nat.choose_two_right]
  have h2 : 2 ∣ K * (K - 1) := even_iff_two_dvd.mp (Nat.even_mul_pred_self K)
  have h1 : 2 * (K * (K - 1) / 2) = K * (K - 1) := Nat.mul_div_cancel' h2
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1 ⊢
  nlinarith [h1]

/-- The number of assignments of the normal form is at most `2^(λ · C(K,2))`. -/
private theorem card_asg_le (K : ℕ) (d : Sym2 (Fin K) → ℕ) (lam : ℕ)
    (hd : ∀ E, ¬ E.IsDiag → 1 ≤ d E ∧ d E ≤ 2 ^ lam) :
    Fintype.card (nfGI K d).Asg ≤ 2 ^ (K.choose 2 * lam) := by
  have hcard : Fintype.card (nfGI K d).Asg = ∏ e : (nfGI K d).Edge, d e.1 := by
    rw [Fintype.card_pi]
    apply Finset.prod_congr rfl
    intro e _
    exact Fintype.card_fin _
  have hedge : Fintype.card (nfGI K d).Edge = K.choose 2 := by
    rw [Sym2.card_subtype_not_diag]
    show (Fintype.card (Fin K)).choose 2 = K.choose 2
    rw [Fintype.card_fin]
  rw [hcard]
  calc ∏ e : (nfGI K d).Edge, d e.1 ≤ ∏ _e : (nfGI K d).Edge, 2 ^ lam :=
        Finset.prod_le_prod (fun e _ => (hd e.1 e.2).2)
    _ = 2 ^ (K.choose 2 * lam) := by
        rw [Finset.prod_const, Finset.card_univ, hedge, ← pow_mul, mul_comm]

theorem achievable_half (K : ℕ) (hK : 2 ≤ K) : Achievable K (1 / 2) 8 := by
  intro lam hlam d hd
  -- the normal form as a sum over assignments of products of oracles
  have hcx : ∀ x ∈ (Finset.univ : Finset (nfGI K d).Asg),
      OCost (OVal.prod (Finset.univ : Finset (Fin K))
        (fun a => OVal.ev (⟨a, (nfGI K d).nbr x a⟩ : NFO K d))) (2 * K + 1) := by
    intro x _
    have h := cost_prod (Finset.univ : Finset (Fin K))
      (fun a => OVal.ev (⟨a, (nfGI K d).nbr x a⟩ : NFO K d)) 1 (fun a _ => cost_ev _)
    refine OCost.mono h ?_
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have hs := cost_sum (Finset.univ : Finset (nfGI K d).Asg) _ (2 * K + 1) hcx
  have hZ : OVal.Eq (OVal.sum (Finset.univ : Finset (nfGI K d).Asg) (fun x =>
      OVal.prod (Finset.univ : Finset (Fin K))
        (fun a => OVal.ev (⟨a, (nfGI K d).nbr x a⟩ : NFO K d)))) (ZNF K d) :=
    fun R _ env => rfl
  have hcost := OCost.congr hs hZ
  refine OCost.mono hcost ?_
  apply Nat.le_floor
  -- the real inequality
  have hN := card_asg_le K d lam hd
  have hNpos : 1 ≤ Fintype.card (nfGI K d).Asg := by
    have hcard : Fintype.card (nfGI K d).Asg = ∏ e : (nfGI K d).Edge, d e.1 := by
      rw [Fintype.card_pi]
      apply Finset.prod_congr rfl
      intro e _
      exact Fintype.card_fin _
    rw [hcard]
    apply Nat.one_le_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro e _
    have := (hd e.1 e.2).1
    omega
  have hm := two_choose_two_add K hK
  have hmR : 2 * (K.choose 2 : ℝ) + K = (K : ℝ) * K := by exact_mod_cast hm
  have hexp : (1 / 2 : ℝ) * (K : ℝ) ^ 2 * (lam : ℝ)
      = ((K.choose 2 * lam : ℕ) : ℝ) + (K : ℝ) * lam / 2 := by
    push_cast
    linear_combination (-(lam : ℝ) / 2) * hmR
  have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hlam' : (1 : ℝ) ≤ lam := by exact_mod_cast hlam
  have hp : (1 : ℝ) ≤ (K : ℝ) * lam / 2 := by nlinarith
  have hb : 1 + (K : ℝ) * lam / 2 ≤ (2 : ℝ) ^ ((K : ℝ) * lam / 2) := by
    have := one_add_mul_self_le_rpow_one_add (s := 1) (by norm_num) hp
    rw [one_add_one_eq_two, mul_one] at this
    exact this
  have hB : 2 * (K : ℝ) + 3 ≤ 8 * (2 : ℝ) ^ ((K : ℝ) * lam / 2) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ K) (by linarith : (0 : ℝ) ≤ lam - 1)]
  have hNR : (Fintype.card (nfGI K d).Asg : ℝ) ≤ (2 : ℝ) ^ (K.choose 2 * lam) := by
    exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (Fintype.card (nfGI K d).Asg : ℝ) := by exact_mod_cast hNpos
  rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
  push_cast
  calc ((Fintype.card (nfGI K d).Asg : ℝ)) * (2 * K + 1 + 1) + 1
      ≤ (Fintype.card (nfGI K d).Asg : ℝ) * (2 * K + 3) := by nlinarith
    _ ≤ (2 : ℝ) ^ (K.choose 2 * lam) * (2 * K + 3) :=
        mul_le_mul_of_nonneg_right hNR (by positivity)
    _ ≤ (2 : ℝ) ^ (K.choose 2 * lam) * (8 * (2 : ℝ) ^ ((K : ℝ) * lam / 2)) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
    _ = 8 * ((2 : ℝ) ^ (K.choose 2 * lam) * (2 : ℝ) ^ ((K : ℝ) * lam / 2)) := by ring

end RingCSP.Rcsp
