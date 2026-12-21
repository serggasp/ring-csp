module

public import RingCSP.Costs.CostDefs

@[expose] public section

namespace RingCSP.Costs

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup3 RingCSPSpecCosts

/-- The mixed-radix index of an exponent vector. -/
private def KronExpand_idx (s D : ℕ) (e : Fin s → ℕ) : ℕ := ∑ i, e i * (D + 1) ^ (i : ℕ)

private lemma KronExpand_idx_succ (s D : ℕ) (e : Fin (s + 1) → ℕ) :
    KronExpand_idx (s + 1) D e = e 0 + (D + 1) * KronExpand_idx s D (Fin.tail e) := by
  unfold KronExpand_idx
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.val_succ, pow_succ, Fin.tail]
    ring

private lemma KronExpand_boxVec_zero (s D r : ℕ) : boxVec (s + 1) D r 0 = r % (D + 1) := by
  simp [boxVec]

private lemma KronExpand_boxVec_succ (s D r : ℕ) (i : Fin s) :
    boxVec (s + 1) D r i.succ = boxVec s D (r / (D + 1)) i := by
  simp only [boxVec, Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]

private lemma KronExpand_idx_boxVec (D : ℕ) :
    ∀ s r, r < (D + 1) ^ s → KronExpand_idx s D (boxVec s D r) = r := by
  intro s
  induction s with
  | zero => intro r hr; simp [KronExpand_idx] at hr ⊢; omega
  | succ s ih =>
    intro r hr
    rw [KronExpand_idx_succ, KronExpand_boxVec_zero]
    have hdiv : r / (D + 1) < (D + 1) ^ s := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      rw [pow_succ] at hr; exact hr
    have htail : Fin.tail (boxVec (s + 1) D r) = boxVec s D (r / (D + 1)) := by
      funext i; exact KronExpand_boxVec_succ s D r i
    rw [htail, ih _ hdiv]
    exact Nat.mod_add_div r (D + 1)

private lemma KronExpand_boxVec_idx (D : ℕ) :
    ∀ s (e : Fin s → ℕ), (∀ i, e i ≤ D) →
      KronExpand_idx s D e < (D + 1) ^ s ∧ boxVec s D (KronExpand_idx s D e) = e := by
  intro s
  induction s with
  | zero => intro e _; refine ⟨by simp [KronExpand_idx], funext fun i => i.elim0⟩
  | succ s ih =>
    intro e he
    obtain ⟨h1, h2⟩ := ih (Fin.tail e) fun i => he i.succ
    have he0 := he 0
    rw [KronExpand_idx_succ]
    refine ⟨?_, ?_⟩
    · have : e 0 + (D + 1) * KronExpand_idx s D (Fin.tail e) <
          (D + 1) * (KronExpand_idx s D (Fin.tail e) + 1) := by nlinarith
      calc _ < _ := this
        _ ≤ (D + 1) * (D + 1) ^ s := Nat.mul_le_mul_left _ h1
        _ = _ := by rw [pow_succ']
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [KronExpand_boxVec_zero]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      · rw [KronExpand_boxVec_succ]
        have : (e 0 + (D + 1) * KronExpand_idx s D (Fin.tail e)) / (D + 1) =
            KronExpand_idx s D (Fin.tail e) := by
          rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
        rw [this, h2]
        rfl

theorem eval_kpt (s β D : ℕ) (P : MvPolynomial (Fin s) ℤ) (hP : ∀ i, P.degreeOf i ≤ D) :
    MvPolynomial.eval (kpt s β D) P =
      ∑ r ∈ Finset.range ((D + 1) ^ s), P.coeff (boxExp s D r) * 2 ^ (β * r) := by
  have hbox : ∀ e ∈ P.support, (∀ i, e i ≤ D) := fun e he i =>
    (MvPolynomial.le_degreeOf_of_mem_support i he).trans (hP i)
  have hterm : ∀ e : Fin s →₀ ℕ, ∏ i, kpt s β D i ^ e i = (2 : ℤ) ^ (β * KronExpand_idx s D e) := by
    intro e
    simp only [kpt, ← pow_mul, Finset.prod_pow_eq_pow_sum, KronExpand_idx, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_bij_ne_zero (fun e _ _ => KronExpand_idx s D e) ?_ ?_ ?_ ?_
  · intro e he _
    exact Finset.mem_range.2 (KronExpand_boxVec_idx D s e (hbox e he)).1
  · intro a ha _ b hb _ hab
    have ha' := (KronExpand_boxVec_idx D s a (hbox a ha)).2
    have hb' := (KronExpand_boxVec_idx D s b (hbox b hb)).2
    ext i
    rw [← ha', ← hb', hab]
  · intro r hr hne
    have hr' := Finset.mem_range.1 hr
    have hc : P.coeff (boxExp s D r) ≠ 0 := by
      intro h; apply hne; rw [h, zero_mul]
    refine ⟨boxExp s D r, MvPolynomial.mem_support_iff.2 hc, ?_, ?_⟩
    · rw [hterm]; simp only [ne_eq, mul_eq_zero, not_or]
      refine ⟨hc, ?_⟩
      exact pow_ne_zero _ two_ne_zero
    · show KronExpand_idx s D (boxExp s D r) = r
      exact KronExpand_idx_boxVec D s r hr'
  · intro e he _
    rw [hterm]
    have : boxExp s D (KronExpand_idx s D e) = e := by
      ext i
      exact congrFun (KronExpand_boxVec_idx D s e (hbox e he)).2 i
    simp only [this]

end RingCSP.Costs
