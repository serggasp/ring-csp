import PaperII.Proofs.Enc7Basic

/-! Logarithmic parameter lemmas for Part F (batch 7). -/

namespace PaperII.Batch7.Proofs

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF

variable (x : RedInput)

/-- `L = ℓ(n0 + r)`. -/
abbrev LL : ℕ := ell (x.I0.n0 + x.I0.r)

lemma LL_pos : 1 ≤ LL x := Nat.clog_pos (by norm_num) (by omega)

lemma lam_pos : 1 ≤ x.lamR := by
  unfold RedInput.lamR lam
  have := LL_pos x
  exact Nat.clog_pos (by norm_num) (by unfold LL at this; omega)

lemma n0_le_LL : x.I0.n0 + 2 ≤ 2 ^ LL x :=
  (by omega : x.I0.n0 + 2 ≤ x.I0.n0 + x.I0.r + 2).trans (Nat.le_pow_clog (by norm_num) _)

lemma two_LL_le : 2 * LL x ≤ 2 ^ x.lamR := Nat.le_pow_clog (by norm_num) _

lemma m0_le_encLen : x.I0.m0 ≤ x.I0.encLen := by
  unfold OrderInst.encLen
  have : x.I0.m0 ≤ x.I0.m0 * (Nat.size x.I0.n0 + 2) := Nat.le_mul_of_pos_right _ (by omega)
  omega

lemma r_le_encLen : x.I0.r ≤ x.I0.encLen := by
  unfold OrderInst.encLen
  suffices h : x.I0.r ≤ (x.I0.further.map fun (c : OrderConstraint x.I0.n0 ℚ) =>
      c.scope.card * (Nat.size x.I0.n0 + 1) +
      ∑ a ∈ Fintype.piFinset (fun y : ↥c.scope => Finset.Icc (x.I0.lo y : ℤ) (x.I0.hi y)),
        ratBits (c.f a)).sum by omega
  unfold OrderInst.r
  have := List.length_le_sum_of_one_le (x.I0.further.map fun (c : OrderConstraint x.I0.n0 ℚ) =>
      c.scope.card * (Nat.size x.I0.n0 + 1) +
      ∑ a ∈ Fintype.piFinset (fun y : ↥c.scope => Finset.Icc (x.I0.lo y : ℤ) (x.I0.hi y)),
        ratBits (c.f a)) (by
    intro i hi
    simp only [List.mem_map] at hi
    obtain ⟨c, _, rfl⟩ := hi
    by_cases hs : c.scope.card = 0
    · have hse : c.scope = ∅ := Finset.card_eq_zero.1 hs
      have : (Fintype.piFinset (fun y : ↥c.scope => Finset.Icc (x.I0.lo y : ℤ) (x.I0.hi y))).Nonempty := by
        refine ⟨fun y => absurd y.2 (by simp [hse]), ?_⟩
        simp only [Fintype.mem_piFinset]
        intro y; exact absurd y.2 (by simp [hse])
      obtain ⟨a, ha⟩ := this
      have : 1 ≤ ratBits (c.f a) := by unfold ratBits intBits; omega
      have := Finset.single_le_sum (f := fun a => ratBits (c.f a)) (fun _ _ => Nat.zero_le _) ha
      omega
    · have : 1 ≤ c.scope.card * (Nat.size x.I0.n0 + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
      omega)
  simpa using this

lemma Nfix_le {B C : ℕ} (h : x.Hyp B C) : x.Nfix ≤ x.I0.n0 + 2 * x.I0.n0 ^ C := by
  have := m0_le_encLen x; have := r_le_encLen x; have := h.2.1
  unfold RedInput.Nfix; omega

lemma Nfix_succ_le {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) :
    x.Nfix + 1 ≤ 3 * (x.I0.n0 + 2) ^ C := by
  have := Nfix_le x h
  have h1 : x.I0.n0 ^ C ≤ (x.I0.n0 + 2) ^ C := Nat.pow_le_pow_left (by omega) _
  have h2 : x.I0.n0 + 2 ≤ (x.I0.n0 + 2) ^ C := by
    calc x.I0.n0 + 2 = (x.I0.n0 + 2) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hC
  omega

lemma lam_of_N0 (h0 : x.Nfix = 0) : x.lamR = 1 := by
  unfold RedInput.Nfix at h0
  unfold RedInput.lamR lam ell
  rw [show x.I0.n0 + x.I0.r = 0 by omega]
  decide

/-- `(N + 1) λ ≤ 2 (N λ + 1)`. -/
lemma Nlam_le : (x.Nfix + 1) * x.lamR ≤ 2 * (x.Nfix * x.lamR + 1) := by
  by_cases h0 : x.Nfix = 0
  · rw [h0, lam_of_N0 x h0]; norm_num
  · have : x.lamR ≤ x.Nfix * x.lamR := Nat.le_mul_of_pos_left _ (by omega)
    nlinarith

lemma D_le {C : ℕ} (hC : 1 ≤ C) : D x C ≤ (C + 2) * LL x := by
  unfold D NF.D NF.Dval NF.Diota
  have hL := n0_le_LL x
  have h1 : Nat.clog 2 (x.I0.n0 ^ C + 1) ≤ C * LL x := by
    apply Nat.clog_le_of_le_pow
    calc x.I0.n0 ^ C + 1 ≤ (x.I0.n0 + 2) ^ C := by
          obtain ⟨c, rfl⟩ : ∃ c, C = c + 1 := ⟨C - 1, by omega⟩
          rw [pow_succ, pow_succ]
          have : x.I0.n0 ^ c ≤ (x.I0.n0 + 2) ^ c := Nat.pow_le_pow_left (by omega) _
          have : 1 ≤ (x.I0.n0 + 2) ^ c := Nat.one_le_pow _ _ (by omega)
          nlinarith
      _ ≤ (2 ^ LL x) ^ C := Nat.pow_le_pow_left hL _
      _ = 2 ^ (C * LL x) := by rw [← pow_mul, mul_comm]
  have h2 : Nat.clog 2 (2 * x.I0.n0 + 2) ≤ LL x + 1 := by
    apply Nat.clog_le_of_le_pow; rw [pow_succ]; omega
  have := LL_pos x
  nlinarith

lemma twoD_le {C : ℕ} (hC : 1 ≤ C) : 2 * D x C ≤ 2 ^ ((C + 3) * x.lamR) := by
  have hD := D_le x hC
  have hL := two_LL_le x
  have hl := lam_pos x
  calc 2 * D x C ≤ (C + 2) * (2 * LL x) := by nlinarith
    _ ≤ 2 ^ (C + 2) * 2 ^ x.lamR := Nat.mul_le_mul (Nat.lt_two_pow_self).le hL
    _ = 2 ^ (C + 2 + x.lamR) := by rw [pow_add (a := 2) (C + 2)]
    _ ≤ 2 ^ ((C + 3) * x.lamR) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

lemma clogΦ_le {C : ℕ} (hC : 1 ≤ C) :
    Nat.clog 2 (Φ x C) ≤ (C + 3) * x.lamR * (nI x + 2 * n x) := by
  apply Nat.clog_le_of_le_pow
  have h2 := twoD_le x hC
  have hD := @D_pos x C
  have h3 : D x C + 1 ≤ 2 ^ ((C + 3) * x.lamR) := by omega
  unfold Φ
  calc (2 * D x C) ^ nI x * (D x C + 1) ^ (2 * n x)
      ≤ (2 ^ ((C + 3) * x.lamR)) ^ nI x * (2 ^ ((C + 3) * x.lamR)) ^ (2 * n x) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left h2 _) (Nat.pow_le_pow_left h3 _)
    _ = 2 ^ ((C + 3) * x.lamR * (nI x + 2 * n x)) := by
        rw [← pow_mul, ← pow_mul, ← pow_add, mul_add]

/-- The constant `c_0 = ⌈log₂(33 max{B,2}²)⌉`. -/
abbrev c0 (B : ℕ) : ℕ := Nat.clog 2 (33 * (max B 2) ^ 2)

lemma nV_succ_le {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) :
    nV x + 1 ≤ 2 ^ (c0 B + C * LL x) := by
  have h1 := nV_le x h
  have h2 := Nfix_succ_le x hC h
  have hb : 1 ≤ (max B 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h3 : 33 * (max B 2) ^ 2 ≤ 2 ^ c0 B := Nat.le_pow_clog (by norm_num) _
  have h4 : (x.I0.n0 + 2) ^ C ≤ 2 ^ (C * LL x) := by
    rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left (n0_le_LL x) _
  rw [pow_add]
  calc nV x + 1 ≤ 11 * (max B 2) ^ 2 * (x.Nfix + 1) := by nlinarith
    _ ≤ 11 * (max B 2) ^ 2 * (3 * (x.I0.n0 + 2) ^ C) := Nat.mul_le_mul_left _ h2
    _ = (33 * (max B 2) ^ 2) * (x.I0.n0 + 2) ^ C := by ring
    _ ≤ _ := Nat.mul_le_mul h3 h4

lemma wν_le {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) : wν x ≤ c0 B + C * LL x :=
  Nat.clog_le_of_le_pow (nV_succ_le x hC h)

lemma lν_le {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) : lν x ≤ c0 B + C + x.lamR := by
  unfold lν Codes.lamW
  apply Nat.clog_le_of_le_pow
  have h1 := wν_le x hC h
  have h2 := two_LL_le x
  have hl := LL_pos x
  calc 2 * wν x ≤ (c0 B + C) * (2 * LL x) := by nlinarith
    _ ≤ 2 ^ (c0 B + C) * 2 ^ x.lamR := Nat.mul_le_mul (Nat.lt_two_pow_self).le h2
    _ = _ := by rw [pow_add (a := 2) (c0 B + C)]

end PaperII.Batch7.Proofs
