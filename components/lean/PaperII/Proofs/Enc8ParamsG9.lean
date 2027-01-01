/-
Paper II, Appendix A, Part G, `enc:parameters`: the number of outer indices as a power of two
(natural numbers): candidates of bounded format, channels, admissible outer data.
-/
import PaperII.Proofs.Enc8ParamsG8

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PaperII.Batch8

namespace G

namespace Enc8ParamsG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 Enc8PayloadG

open Classical

noncomputable section

variable {B C : ℕ} {x : RedInput} {b : ExtBranch (keyData x C)}

/-- The exponent of a candidate entry. -/
def EC (x : RedInput) (C : ℕ) : ℕ :=
  6 * wNu (keyData x C) (params x) + 2 * DG x C + 2 * ell x.Ngen + 8

lemma nPV_lt (hb : b ∈ extBranches (keyData x C) (params x)) :
    nPV x C b + 1 ≤ 2 ^ wNu (keyData x C) (params x) := by
  have := Enc8Naming.nPV_le hb
  have h2 := Nat.le_pow_clog (by norm_num : 1 < 2) (VpotMax (keyData x C) (params x) + 1)
  unfold wNu; omega

lemma massB_lt : massB x + 1 ≤ 2 ^ (2 * ell x.Ngen + 5) := by
  have hℓ := Enc8Final.ell_pos' x.Ngen
  have h0 : ell x.Ngen < 2 ^ ell x.Ngen := Nat.lt_two_pow_self
  have h1 : (params x).Be ≤ 2 ^ (2 * ell x.Ngen) := by
    show ell x.Ngen ^ 2 ≤ _
    rw [pow_mul']; exact Nat.pow_le_pow_left h0.le 2
  have h2 : 4 ^ (params x).h ≤ 16 * lam x.Ngen ^ 2 := four_pow_le_h le_rfl
  have h3 : lam x.Ngen ^ 2 ≤ 2 ^ (2 * ell x.Ngen) := by
    rw [pow_mul']; exact Nat.pow_le_pow_left ((lam_le_ell x.Ngen).trans h0.le) 2
  have h5 : 2 ^ (2 * ell x.Ngen + 5) = 32 * 2 ^ (2 * ell x.Ngen) := by
    rw [pow_add]; ring
  have : 1 ≤ 2 ^ (2 * ell x.Ngen) := Nat.one_le_two_pow
  unfold massB
  rcases le_total (params x).Be (4 ^ (params x).h) with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

lemma DG_lt : DG x C + 2 ≤ 2 * 2 ^ DG x C := by
  have := Nat.lt_two_pow_self (n := DG x C)
  omega

lemma succ_mul_le {a b A : ℕ} (ha : a + 1 ≤ A) (hb : 1 ≤ b) : a * b + 1 ≤ A * b := by
  nlinarith

/-- Pure arithmetic behind `cand_types`. -/
lemma arith_types (p m d P D L : ℕ) (hp : p + 1 ≤ P) (hm : m + 1 ≤ 32 * (L * L))
    (hd : d + 2 ≤ 2 * D) (hD : 1 ≤ D) (hL : 1 ≤ L) :
    p * (m + 1) * 2 + 1 ≤ P ^ 6 * D ^ 2 * L ^ 2 * 256 ∧
    (d + 2) * (p * (p * (p * (p * p)))) + 1 ≤ P ^ 6 * D ^ 2 * L ^ 2 * 256 ∧
    p * (p * (p * ((d + 2) * p))) + 1 ≤ P ^ 6 * D ^ 2 * L ^ 2 * 256 ∧
    p * (D * D) + 1 ≤ P ^ 6 * D ^ 2 * L ^ 2 * 256 := by
  have hP : 1 ≤ P := by omega
  have hp' : p ≤ P := by omega
  have hP6 : P ≤ P ^ 6 := Nat.le_self_pow (by norm_num) P
  have hP5 : P ^ 5 ≤ P ^ 6 := Nat.pow_le_pow_right hP (by norm_num)
  have hP4 : P ^ 4 ≤ P ^ 6 := Nat.pow_le_pow_right hP (by norm_num)
  have hD2 : D ≤ D ^ 2 := Nat.le_self_pow (by norm_num) D
  have hL2 : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL
  have hD1 : 1 ≤ D ^ 2 := Nat.one_le_pow _ _ hD
  have hP61 : 1 ≤ P ^ 6 := Nat.one_le_pow _ _ hP
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e1 : p * (m + 1) * 2 + 1 ≤ P * (m + 1) * 2 := by nlinarith
    have e2 : P * (m + 1) * 2 ≤ P * (32 * (L * L)) * 2 := by
      have := Nat.mul_le_mul_left P hm; omega
    have e3 : P * (32 * (L * L)) * 2 = P * L ^ 2 * 64 := by ring
    have e4 : P * L ^ 2 * 64 ≤ P ^ 6 * D ^ 2 * L ^ 2 * 256 := by
      have := Nat.mul_le_mul hP6 hD1
      have := Nat.mul_le_mul_right (L ^ 2) this
      nlinarith
    omega
  · have q5 : p * (p * (p * (p * p))) + 1 ≤ P ^ 5 := by
      have : p ^ 5 < P ^ 5 := Nat.pow_lt_pow_left (by omega) (by norm_num)
      have e : p * (p * (p * (p * p))) = p ^ 5 := by ring
      omega
    have e1 : (d + 2) * (p * (p * (p * (p * p)))) + 1 ≤ (d + 2) * P ^ 5 := by nlinarith
    have e2 : (d + 2) * P ^ 5 ≤ 2 * D * P ^ 6 := Nat.mul_le_mul hd hP5
    have e3 : 2 * D * P ^ 6 ≤ P ^ 6 * D ^ 2 * L ^ 2 * 256 := by
      have := Nat.mul_le_mul_right (P ^ 6) hD2
      have : P ^ 6 * D ^ 2 ≤ P ^ 6 * D ^ 2 * L ^ 2 := Nat.le_mul_of_pos_right _ hL2
      nlinarith
    omega
  · have q4 : p * (p * (p * p)) + 1 ≤ P ^ 4 := by
      have : p ^ 4 < P ^ 4 := Nat.pow_lt_pow_left (by omega) (by norm_num)
      have e : p * (p * (p * p)) = p ^ 4 := by ring
      omega
    have e0 : p * (p * (p * ((d + 2) * p))) = (d + 2) * (p * (p * (p * p))) := by ring
    have e1 : (d + 2) * (p * (p * (p * p))) + 1 ≤ (d + 2) * P ^ 4 := by nlinarith
    have e2 : (d + 2) * P ^ 4 ≤ 2 * D * P ^ 6 := Nat.mul_le_mul hd hP4
    have e3 : 2 * D * P ^ 6 ≤ P ^ 6 * D ^ 2 * L ^ 2 * 256 := by
      have := Nat.mul_le_mul_right (P ^ 6) hD2
      have : P ^ 6 * D ^ 2 ≤ P ^ 6 * D ^ 2 * L ^ 2 := Nat.le_mul_of_pos_right _ hL2
      nlinarith
    omega
  · have e1 : p * (D * D) + 1 ≤ P * (D * D) := succ_mul_le hp (Nat.mul_pos hD hD)
    have e2 : P * (D * D) ≤ P ^ 6 * D ^ 2 := by
      have e : D * D = D ^ 2 := by ring
      rw [e]; exact Nat.mul_le_mul_right _ hP6
    have : P ^ 6 * D ^ 2 ≤ P ^ 6 * D ^ 2 * L ^ 2 := Nat.le_mul_of_pos_right _ hL2
    omega

lemma two_EC : 2 ^ EC x C = (2 ^ wNu (keyData x C) (params x)) ^ 6 * (2 ^ DG x C) ^ 2 *
    (2 ^ ell x.Ngen) ^ 2 * 256 := by
  unfold EC
  generalize wNu (keyData x C) (params x) = w
  generalize DG x C = d
  generalize ell x.Ngen = l
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
    ← pow_add]
  congr 1; ring

/-- The four entry types of candidates have at most `2^E` elements. -/
lemma cand_types (hb : b ∈ extBranches (keyData x C) (params x)) :
    Fintype.card (PV x C b × Fin (massB x + 1) × Bool) + 1 ≤ 2 ^ EC x C ∧
    Fintype.card (RCutG x C b) + 1 ≤ 2 ^ EC x C ∧
    Fintype.card (RCompG x C b) + 1 ≤ 2 ^ EC x C ∧
    Fintype.card (PV x C b × (Fin (DG x C) → Fin 4)) + 1 ≤ 2 ^ EC x C := by
  have hm := massB_lt (x := x)
  rw [show 2 ^ (2 * ell x.Ngen + 5) = 32 * (2 ^ ell x.Ngen * 2 ^ ell x.Ngen) by
    rw [pow_add, two_mul, pow_add]; ring] at hm
  have A := arith_types (nPV x C b) (massB x) (DG x C) _ _ _ (nPV_lt hb) hm DG_lt
    Nat.one_le_two_pow Nat.one_le_two_pow
  have e4 : (4 : ℕ) ^ DG x C = 2 ^ DG x C * 2 ^ DG x C := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
  rw [two_EC]
  simp only [RCutG, RCompG, PV, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_fun, e4]
  obtain ⟨a1, a2, a3, a4⟩ := A
  exact ⟨(Nat.add_le_add_right (le_of_eq (by ring)) 1).trans a1,
    (Nat.add_le_add_right (le_of_eq (by ring)) 1).trans a2,
    (Nat.add_le_add_right (le_of_eq (by ring)) 1).trans a3,
    (Nat.add_le_add_right (le_of_eq (by ring)) 1).trans a4⟩

theorem candSet_pow (hb : b ∈ extBranches (keyData x C) (params x)) :
    (candSetG x C b).card ≤ 2 ^ (8 * EC x C * h0G x C) := by
  have hBe : 0 < (params x).Be := by
    show 0 < ell x.Ngen ^ 2; have := Enc8Final.ell_pos' x.Ngen; positivity
  obtain ⟨h1, h2, h3, h4⟩ := cand_types hb
  refine (candSet_card hBe).trans ?_
  set E := 2 ^ EC x C
  calc _ ≤ E ^ h0G x C * (E ^ h0G x C * (E ^ (4 * h0G x C) * E ^ (2 * h0G x C))) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left h1 _) (Nat.mul_le_mul (Nat.pow_le_pow_left h2 _)
          (Nat.mul_le_mul (Nat.pow_le_pow_left h3 _) (Nat.pow_le_pow_left h4 _)))
    _ = 2 ^ (8 * EC x C * h0G x C) := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_mul]; congr 1; ring

end

end Enc8ParamsG

end G

end PaperII.Batch8

#print axioms PaperII.Batch8.G.Enc8ParamsG.candSet_pow
