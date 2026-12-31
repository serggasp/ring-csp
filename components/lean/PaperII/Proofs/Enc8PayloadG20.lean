/-
Paper II, Appendix A, Part G, **enc:payload** (`G.EncPayloadGM`): the number of values passing the
checks, the payload lengths and `W_G` are at most `2^{c λ³}`, for `ℒ_{𝔟,F,𝔛}` and the trial system.
-/
import PaperII.Proofs.Enc8PayloadG19

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace PaperII.Batch8

namespace G

namespace Enc8PayloadG

open Finset PaperII.Batch5.Enc PaperII.Batch6

open Classical

variable {B C : ℕ} {x : RedInput} {b : ExtBranch (keyData x C)}

lemma load_rowsOf_le (hx : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x))
    (p : Fin (keyData x C).n × Fin (keyData x C).n) :
    load (rowsOf (P := params x) b) p ≤ ldMax (P := params x) b := by
  rcases Nat.eq_zero_or_pos (params x).kstar with hk | hk
  · have hdc : dc (P := params x) b = 0 := by
      show (M0 (params x) b + (params x).kstar - 1) / (params x).kstar = 0
      rw [hk, Nat.div_zero]
    have : load (rowsOf (P := params x) b) p = 0 := by
      unfold load
      rw [List.countP_eq_zero]
      intro ς hς
      have h := (rowsOf_spec (keyData x C) (params x) b ς hς).2
      rw [hdc, Nat.le_zero, card_eq_zero] at h
      simp [h]
    omega
  · have hl : 1 ≤ ell x.Ngen := ell_pos
    have hP : (params x).Pos := by
      refine ⟨Nat.one_le_pow _ _ hl, fun i => Nat.one_le_two_pow, hk, Nat.one_le_pow _ _ hl⟩
    exact (Enc8Rows.rows_exact (keyData x C) (params x) (Enc8RecId.keyData_good hx) hP b hb).2.2.2.2.1 p

lemma nat_le_W {n e L : ℕ} (h : n ≤ 2 ^ (e * L ^ 3)) : (n : ℝ) ≤ (2 : ℝ) ^ ((e : ℝ) * (L : ℝ) ^ 3) := by
  rw [show (e : ℝ) * (L : ℝ) ^ 3 = ((e * L ^ 3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  exact_mod_cast h

lemma Q_pow_le (k e : ℕ) (hk : k * KB B C ≤ e) : Q B C x ^ k ≤ 2 ^ (e * (params x).lam ^ 3) := by
  unfold Q
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by nlinarith [Nat.zero_le ((params x).lam ^ 3)])

lemma final_le {A Lm : ℕ} (hL : Lm ≤ 2 ^ (A * (params x).lam ^ 3)) :
    (Q B C x ^ 7 + Lm) * Q B C x ^ 11 ≤ 2 ^ ((18 * KB B C + A + 1) * (params x).lam ^ 3) := by
  have h1c : 1 ≤ (params x).lam ^ 3 := one_le_cube
  unfold Q
  rw [← pow_mul, ← pow_mul]
  generalize KB B C = K at *
  generalize (params x).lam ^ 3 = T at *
  have hA : 2 ^ (K * T * 7) ≤ 2 ^ (K * T * 7 + A * T) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hB : Lm ≤ 2 ^ (K * T * 7 + A * T) := hL.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  calc (2 ^ (K * T * 7) + Lm) * 2 ^ (K * T * 11) ≤ (2 * 2 ^ (K * T * 7 + A * T)) * 2 ^ (K * T * 11) :=
        Nat.mul_le_mul_right _ (by omega)
    _ = 2 ^ (18 * K * T + A * T + 1) := by rw [← pow_succ', ← pow_add]; ring_nf
    _ ≤ 2 ^ ((18 * K + A + 1) * T) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- **enc:payload** (Part G). -/
theorem encPayloadGM : EncPayloadGM := by
  intro B C _ hC
  obtain ⟨A, hA⟩ := ldMax_bound B C hC
  refine ⟨((18 * KB B C + A + 1 : ℕ) : ℝ), by positivity, ?_⟩
  intro x hx _ W b hb
  have hLm := hA x hx b hb
  have hfin := final_le (B := B) (C := C) hLm
  have h14 : Q B C x ^ 14 ≤ 2 ^ ((18 * KB B C + A + 1) * (params x).lam ^ 3) :=
    Q_pow_le 14 _ (by nlinarith)
  have h11 : Q B C x ^ 11 ≤ 2 ^ ((18 * KB B C + A + 1) * (params x).lam ^ 3) :=
    Q_pow_le 11 _ (by nlinarith)
  refine ⟨fun X _ => ⟨fun δ => ?_, fun ψ z => ?_, ?_⟩, fun S hS => ⟨fun δ => ?_, fun ψ z => ?_, ?_⟩⟩
  · exact nat_le_W ((vals_Lsys hx hC hb _ (fun ς h => (rowsOf_spec _ _ b ς h).2) X δ).trans h14)
  · exact nat_le_W ((optLen_le fun w h => payM_len hx hC hb _ ψ.1 z w h).trans h11)
  · exact nat_le_W ((WG_Lsys hx hC hb (fun ς h => (rowsOf_spec _ _ b ς h).2)
      (load_rowsOf_le hx hb) X).trans hfin)
  · exact nat_le_W ((vals_Ltr hC hb S (fun ς h => (hS.2.1 ς h).2) δ).trans h14)
  · exact nat_le_W ((optLen_le fun w h => payT_len hC _ ψ.1 z w h).trans h11)
  · obtain ⟨-, hS1, hS2⟩ := hS
    have hW := WG_Ltr (Lm := ldMax (P := params x) b) hx hC hb (fun ς h => (hS1 ς h).2) hS2
    exact nat_le_W (hW.trans hfin)

end Enc8PayloadG

end G

end PaperII.Batch8

#print axioms PaperII.Batch8.G.Enc8PayloadG.encPayloadGM
