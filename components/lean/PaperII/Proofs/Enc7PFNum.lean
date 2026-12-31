import PaperII.Proofs.Enc7PFNX
import PaperII.Proofs.Enc7ParamsF2

/-! `enc:parameters-fixed`: the closed-form count of variables against `(N + 1)λ + μ'` and `𝔡`. -/

namespace PaperII.Batch7.Proofs

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF

open Classical

variable {x : RedInput}

lemma two_mul_le_two_pow (m : ℕ) (hm : 1 ≤ m) : 2 * m ≤ 2 ^ m := by
  have := Nat.lt_two_pow_self (n := m - 1)
  have e : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
  omega

lemma Kmax_le : Kmax x ≤ 2 * x.lamR := by
  have hL : LL x ≤ 2 ^ x.lamR := by have := two_LL_le x; omega
  have h1 : Be x ≤ (2 ^ x.lamR) ^ 2 := by
    unfold Be; rw [ellR_eq]; exact Nat.pow_le_pow_left hL 2
  unfold Kmax
  calc Nat.log 2 (Be x) ≤ Nat.log 2 ((2 ^ x.lamR) ^ 2) := Nat.log_mono_right h1
    _ = 2 * x.lamR := by rw [← pow_mul, Nat.log_pow (by norm_num), mul_comm]

lemma four_pow_ℓ0_le : 4 ^ ℓ0 x ≤ 5 * x.lamR := by
  have hl := lam_pos x
  unfold ℓ0
  rcases le_total 1 (Nat.log 4 x.lamR) with h | h
  · rw [max_eq_right h]
    have := Nat.pow_log_le_self 4 (show x.lamR ≠ 0 by omega)
    omega
  · rw [max_eq_left h]; omega

lemma lam_lt : x.lamR < 4 ^ (ℓ0 x + 1) := by
  have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 4) x.lamR
  refine lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) ?_)
  unfold ℓ0; omega

lemma ℓ0_pos : 1 ≤ ℓ0 x := by unfold ℓ0; omega

lemma dB_le' {C : ℕ} (hC : 1 ≤ C) : dB x C ≤ C + 2 + x.lamR := by
  unfold dB
  apply Nat.clog_le_of_le_pow
  have hD := D_le x hC
  have hL := two_LL_le x
  have hl := LL_pos x
  have h2 : C + 3 ≤ 2 ^ (C + 2) := by
    have := Nat.lt_two_pow_self (n := C + 2); omega
  calc D x C + 1 ≤ (C + 3) * LL x := by nlinarith
    _ ≤ 2 ^ (C + 2) * 2 ^ x.lamR := Nat.mul_le_mul h2 (by omega)
    _ = _ := by rw [← pow_add]

variable (x) in
/-- `A = (N + 1)λ + μ'`. -/
abbrev AA : ℕ := (x.Nfix + 1) * x.lamR + x.μ'

lemma bmax_le {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) : bmax x C ≤ 48 * K0 B C * AA x := by
  obtain ⟨hΦ, hnV, hM1, hMl, h1⟩ := basic_bounds hC x h
  have hc := ceil_nV_le x
  have hK0 : 1 ≤ K0 B C := by unfold K0; omega
  have hμ : x.μ' ≤ K0 B C * x.μ' := Nat.le_mul_of_pos_left _ hK0
  have e : 48 * K0 B C * AA x = 48 * (K0 B C * ((x.Nfix + 1) * x.lamR)) + 48 * (K0 B C * x.μ') := by
    unfold AA; ring
  rw [e]
  have e2 : M1 x * (3 * lν x + 1) = 3 * (M1 x * lν x) + M1 x := by ring
  unfold bmax R1 H' H0
  rw [e2]
  omega

/-- The constant of `NB_le`. -/
abbrev KN (B C : ℕ) : ℕ := 1000 * (max B 2) ^ 2 * (C + 30) + 1000 * K0 B C

theorem NB_le {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) (hJ : J x * J x ≤ 3 * (x.Nfix + 1)) :
    NB C x + (Kmax x + 3) * (J x * J x) ≤ KN B C * ((dd x + 1) * AA x) := by
  obtain ⟨hΦ, hnV', hM1', hMl, h1⟩ := basic_bounds hC x h
  have hb := bmax_le hC h
  have hl := lam_pos x
  have hK := Kmax_le (x := x)
  have h4 := four_pow_ℓ0_le (x := x)
  have hdB := dB_le' (x := x) hC
  have hr0 : r0 x C + 3 ≤ (5 * C + 27) * x.lamR := by unfold r0; nlinarith
  have hnI := nI_le x h
  have hnV := nV_le x h
  have hM1 := M1_le x h
  set b2 := (max B 2) ^ 2 with hb2
  set N' := x.Nfix + 1 with hN'
  set lam := x.lamR with hlam
  set Q := N' * lam with hQ
  set A := AA x with hA
  have hAQ : Q + x.μ' = A := rfl
  have hNQ : N' ≤ Q := Nat.le_mul_of_pos_right _ hl
  have hk := k_le x
  have hn : n x ≤ 2 * N' := by rw [n_eq]; unfold RedInput.Nfix at hN'; omega
  have hr' : r' x ≤ nI x := by rw [nI_eq]; omega
  have hb2p : 1 ≤ b2 := Nat.one_le_pow _ _ (by omega)
  -- the pieces
  have p1 : k x ≤ Q := by unfold RedInput.Nfix at hN'; omega
  have p2 : M1 x + r' x + (Kmax x + 1) * (3 * nV x) ≤ 108 * b2 * Q := by
    have : (Kmax x + 1) * (3 * nV x) ≤ (3 * lam) * (30 * b2 * N') := Nat.mul_le_mul (by omega) (by
      rw [show 30 * b2 * N' = 3 * (b2 * N' * 10) by ring]; omega)
    have e : (3 * lam) * (30 * b2 * N') = 90 * b2 * Q := by rw [hQ]; ring
    have e2 : 108 * b2 * Q = 90 * b2 * Q + 18 * (b2 * Q) := by ring
    have hbq : b2 * N' ≤ b2 * Q := Nat.mul_le_mul_left _ hNQ
    have : M1 x ≤ 14 * (b2 * N') := by rw [show 14 * (b2 * N') = b2 * N' * 14 by ring]; exact hM1
    have : nI x ≤ 4 * (b2 * N') := by rw [show 4 * (b2 * N') = b2 * N' * 4 by ring]; exact hnI
    omega
  have p3 : 4 ^ ℓ0 x * dd x * nV x ≤ 50 * b2 * (dd x * Q) := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_right (dd x) h4) hnV
    calc 4 ^ ℓ0 x * dd x * nV x ≤ 5 * lam * dd x * (b2 * N' * 10) := this
      _ = 50 * b2 * (dd x * Q) := by rw [hQ]; ring
  have p4 : lenMax x C 0 ≤ 10 * b2 * (C + 5) * Q + 48 * K0 B C * A := by
    show (nI x + (n x - 1)) * (dB x C + 2) + bmax x C ≤ _
    have : (nI x + (n x - 1)) * (dB x C + 2) ≤ (10 * b2 * N') * ((C + 5) * lam) :=
      Nat.mul_le_mul (by
        have := nV_eq x
        rw [show 10 * b2 * N' = b2 * N' * 10 by ring]; omega) (by
        have h5 : C + 4 ≤ (C + 4) * lam := Nat.le_mul_of_pos_right _ hl
        have e : (C + 5) * lam = (C + 4) * lam + lam := by ring
        omega)
    have e : (10 * b2 * N') * ((C + 5) * lam) = 10 * b2 * (C + 5) * Q := by rw [hQ]; ring
    omega
  have p5 : lenMax x C 1 ≤ 8 * b2 * Q := by
    show 2 * r' x ≤ _
    have hbq : b2 * N' ≤ b2 * Q := Nat.mul_le_mul_left _ hNQ
    rw [show 8 * b2 * Q = 8 * (b2 * Q) by ring]
    rw [show b2 * N' * 4 = 4 * (b2 * N') by ring] at hnI
    omega
  have p6 : lenMax x C 2 ≤ (dd x + 1) * (10 * b2 * (5 * C + 27) * Q + 96 * K0 B C * A) := by
    show (dd x + 1) * (nV x * (r0 x C + 3) + 2 * bmax x C) ≤ _
    apply Nat.mul_le_mul_left
    have : nV x * (r0 x C + 3) ≤ (b2 * N' * 10) * ((5 * C + 27) * lam) := Nat.mul_le_mul hnV hr0
    have e : (b2 * N' * 10) * ((5 * C + 27) * lam) = 10 * b2 * (5 * C + 27) * Q := by rw [hQ]; ring
    have e2 : 96 * K0 B C * A = 2 * (48 * K0 B C * A) := by ring
    omega
  have p7 : cntMax x 0 + cntMax x 1 + cntMax x 2 ≤ 20 * b2 * Q := by
    show nI x + (n x - 1) + r' x + nV x ≤ _
    have hbq : b2 * N' ≤ b2 * Q := Nat.mul_le_mul_left _ hNQ
    have := nV_eq x
    rw [show 20 * b2 * Q = 20 * (b2 * Q) by ring]
    rw [show b2 * N' * 10 = 10 * (b2 * N') by ring] at hnV
    omega
  have p8 : (Kmax x + 3) * (J x * J x) ≤ 15 * Q := by
    have := Nat.mul_le_mul (show Kmax x + 3 ≤ 5 * lam by omega) hJ
    calc (Kmax x + 3) * (J x * J x) ≤ 5 * lam * (3 * N') := this
      _ = 15 * Q := by rw [hQ]; ring
  -- assemble
  have hQA : Q ≤ A := by omega
  have hdA : A ≤ (dd x + 1) * A := Nat.le_mul_of_pos_left _ (by omega)
  have hdQ : dd x * Q ≤ (dd x + 1) * A := Nat.mul_le_mul (by omega) hQA
  set Y := (dd x + 1) * A with hY
  set U := b2 * (C + 30) * Y with hU
  set V := K0 B C * Y with hV
  have hbY : b2 * Y ≤ U := by
    have := Nat.mul_le_mul_right Y (Nat.mul_le_mul_left b2 (show 1 ≤ C + 30 by omega))
    simpa [hU] using this
  have hbQ : b2 * Q ≤ U := (Nat.mul_le_mul_left _ (hQA.trans hdA)).trans hbY
  have hQU : Q ≤ U := (Nat.le_mul_of_pos_left _ (by omega)).trans hbQ
  have hb5 : b2 * (C + 5) * Q ≤ U := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (hQA.trans hdA)
  have hbd : b2 * (dd x * Q) ≤ U := (Nat.mul_le_mul_left _ hdQ).trans hbY
  have hKA : K0 B C * A ≤ V := Nat.mul_le_mul_left _ hdA
  have q4 : (dd x + 1) * (10 * b2 * (5 * C + 27) * Q + 96 * K0 B C * A) ≤
      50 * b2 * (C + 30) * Y + 96 * K0 B C * Y := by
    have : 10 * b2 * (5 * C + 27) * Q + 96 * K0 B C * A ≤
        (50 * b2 * (C + 30) + 96 * K0 B C) * A := by
      have t0 : 10 * b2 * (5 * C + 27) ≤ 50 * b2 * (C + 30) := by
        rw [show 10 * b2 * (5 * C + 27) = b2 * (50 * C + 270) by ring,
          show 50 * b2 * (C + 30) = b2 * (50 * C + 1500) by ring]
        exact Nat.mul_le_mul_left _ (by omega)
      have t1 := Nat.mul_le_mul t0 hQA
      have e : (50 * b2 * (C + 30) + 96 * K0 B C) * A = 50 * b2 * (C + 30) * A + 96 * K0 B C * A := by
        ring
      omega
    calc (dd x + 1) * (10 * b2 * (5 * C + 27) * Q + 96 * K0 B C * A)
        ≤ (dd x + 1) * ((50 * b2 * (C + 30) + 96 * K0 B C) * A) := Nat.mul_le_mul_left _ this
      _ = _ := by rw [hY]; ring
  have p2' : M1 x + r' x + (Kmax x + 1) * (3 * nV x) ≤ 108 * U := by
    rw [show 108 * b2 * Q = 108 * (b2 * Q) by ring] at p2; omega
  have p3' : 4 ^ ℓ0 x * dd x * nV x ≤ 50 * U := by
    rw [show 50 * b2 * (dd x * Q) = 50 * (b2 * (dd x * Q)) by ring] at p3; omega
  have p4' : lenMax x C 0 ≤ 10 * U + 48 * V := by
    rw [show 10 * b2 * (C + 5) * Q = 10 * (b2 * (C + 5) * Q) by ring,
      show 48 * K0 B C * A = 48 * (K0 B C * A) by ring] at p4; omega
  have p5' : lenMax x C 1 ≤ 8 * U := by
    rw [show 8 * b2 * Q = 8 * (b2 * Q) by ring] at p5; omega
  have p6' : lenMax x C 2 ≤ 50 * U + 96 * V := by
    rw [show 50 * b2 * (C + 30) * Y = 50 * U by rw [hU]; ring,
      show 96 * K0 B C * Y = 96 * V by rw [hV]; ring] at q4; omega
  have p7' : cntMax x 0 + cntMax x 1 + cntMax x 2 ≤ 20 * U := by
    rw [show 20 * b2 * Q = 20 * (b2 * Q) by ring] at p7; omega
  have p8' : (Kmax x + 3) * (J x * J x) ≤ 15 * U := by omega
  unfold NB
  have e : KN B C * Y = 1000 * U + 1000 * V := by unfold KN; rw [hU, hV]; ring
  rw [e]
  omega

end PaperII.Batch7.Proofs

#print axioms PaperII.Batch7.Proofs.NB_le
