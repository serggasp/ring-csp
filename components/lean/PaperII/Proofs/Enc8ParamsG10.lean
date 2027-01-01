/-
Paper II, Appendix A, Part G, `enc:parameters`: the number of admissible outer data and of outer
indices (natural numbers).
-/
import PaperII.Proofs.Enc8ParamsG9

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PaperII.Batch8

namespace G

namespace Enc8ParamsG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 Enc8PayloadG

open Classical

noncomputable section

variable {B C : ℕ} {x : RedInput} {b : ExtBranch (keyData x C)}

lemma lamW_le (w : ℕ) : Codes.lamW w ≤ w := by
  unfold Codes.lamW
  rcases Nat.eq_zero_or_pos w with h | h
  · subst h; simp
  · exact Nat.clog_le_of_le_pow (Enc8Numbers.two_mul_le_two_pow w)

lemma vb_arith (w l d Z : ℕ) (hZ : 4096 ≤ Z) (hw : w ≤ 2 * Z) (hl : l ≤ w) (hd : d ≤ Z) :
    w + l + d * Z ^ 2 + 1 ≤ 2 * Z ^ 3 := by
  have h1 : d * Z ^ 2 ≤ Z ^ 3 :=
    calc d * Z ^ 2 ≤ Z * Z ^ 2 := Nat.mul_le_mul_right _ hd
      _ = Z ^ 3 := by ring
  have h2 : 4 * Z + 1 ≤ Z ^ 3 := by
    have : 4096 * Z ≤ Z * Z := Nat.mul_le_mul_right _ hZ
    have : Z * Z ≤ Z ^ 3 := by
      rw [pow_succ, sq]; exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  omega

lemma VB_le (hx : x.Hyp B C) (hC : 1 ≤ C) : VB x C ≤ 2 * Zs B C x 0 ^ 3 := by
  have hZ := Z_big (B := B) (C := C) (x := x) 0
  have hw : wN x C ≤ 2 * Zs B C x 0 := by
    have := wN_le_Q (B := B) (C := C) (x := x) hx
    have := q_le_Z (B := B) (C := C) (x := x) 0; omega
  have hBe : (params x).Be ≤ Zs B C x 0 ^ 2 := by
    show ell x.Ngen ^ 2 ≤ _
    exact Nat.pow_le_pow_left (ell_le_Z 0) 2
  have hd := D_le_Z (B := B) (x := x) hC 0
  have := vb_arith (wN x C) (Codes.lamW (wN x C)) (DG x C) (Zs B C x 0) hZ hw (lamW_le _) hd
  unfold VB
  have : DG x C * (params x).Be ≤ DG x C * Zs B C x 0 ^ 2 := Nat.mul_le_mul_left _ hBe
  omega

lemma PB_le (hC : 1 ≤ C) : PB x C ≤ 231 * Zs B C x 0 ^ 4 := by
  have hh := h_le_Z (B := B) (C := C) (x := x) 0
  have hM := MM_le (B := B) (x := x) hC
  have hQ : Q B C x ^ 3 ≤ Zs B C x 0 ^ 3 := Nat.pow_le_pow_left (q_le_Z 0) 3
  have hZ := Z_pos (B := B) (C := C) (x := x) 0
  unfold PB
  have hLo : Lo x ≤ 77 * Zs B C x 0 := by
    have : Lo x = 7 * (10 * (params x).h + 1) := rfl
    omega
  have hM3 : 3 * MM x C + 3 ≤ 3 * Zs B C x 0 ^ 3 := by omega
  calc Lo x * (3 * MM x C + 3) ≤ (77 * Zs B C x 0) * (3 * Zs B C x 0 ^ 3) := Nat.mul_le_mul hLo hM3
    _ = 231 * Zs B C x 0 ^ 4 := by ring

lemma ab_arith (p V n P W Z : ℕ) (hp : p + 1 ≤ W) (hV : V ≤ 2 * Z ^ 3) (hn : n ≤ Z)
    (hP : P ≤ 231 * Z ^ 4) (hZ : 1 ≤ Z) : p * V + n ^ 2 + P ≤ W * (234 * Z ^ 4) := by
  have hW : 1 ≤ W := by omega
  have h3 : Z ^ 3 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ (by norm_num)
  have h2 : Z ^ 2 ≤ Z ^ 4 := Nat.pow_le_pow_right hZ (by norm_num)
  have hn2 : n ^ 2 ≤ Z ^ 2 := Nat.pow_le_pow_left hn 2
  have a1 : p * V ≤ W * (2 * Z ^ 4) := Nat.mul_le_mul (by omega) (by omega)
  have a2 : n ^ 2 + P ≤ W * (232 * Z ^ 4) := by
    have : n ^ 2 + P ≤ 232 * Z ^ 4 := by omega
    exact this.trans (Nat.le_mul_of_pos_left _ hW)
  have e : W * (234 * Z ^ 4) = W * (2 * Z ^ 4) + W * (232 * Z ^ 4) := by ring
  omega

lemma AB_le (hx : x.Hyp B C) (hC : 1 ≤ C) (hb : b ∈ extBranches (keyData x C) (params x)) :
    AB x C b ≤ 2 ^ wNu (keyData x C) (params x) * (234 * Zs B C x 0 ^ 4) :=
  ab_arith _ _ _ _ _ _ (nPV_lt hb) (VB_le hx hC) (n_le_Z 0) (PB_le hC) (Z_pos 0)

/-- `Z_0 ≤ 2^{ℓ + K_B λ³}`. -/
lemma Z0_le : Zs B C x 0 ≤ 2 ^ (ell x.Ngen + KB B C * lam x.Ngen ^ 3) := by
  have h1 : x.Ngen + 0 + 2 ≤ 2 ^ ell x.Ngen := Enc8Numbers.N_le_ell
  show (x.Ngen + 0 + 2) * 2 ^ (KB B C * (params x).lam ^ 3) ≤ _
  rw [params_lam, pow_add]
  exact Nat.mul_le_mul_right _ h1

/-- The exponent of the subtotals. -/
def ES (B C : ℕ) (x : RedInput) (K0 : ℕ) : ℕ :=
  K0 + wNu (keyData x C) (params x) + 7 * (ell x.Ngen + KB B C * lam x.Ngen ^ 3)

lemma sub_arith (G W Z AB S : ℕ) (hS : S ≤ G * Z ^ 3 * AB) (hAB : AB ≤ W * (234 * Z ^ 4))
    (hW : 1 ≤ W) (hZ : 1 ≤ Z) : S + 1 ≤ (234 * G + 1) * W * Z ^ 7 := by
  have h1 : G * Z ^ 3 * AB ≤ G * Z ^ 3 * (W * (234 * Z ^ 4)) := Nat.mul_le_mul_left _ hAB
  have e : G * Z ^ 3 * (W * (234 * Z ^ 4)) = 234 * G * W * Z ^ 7 := by ring
  have h2 : 1 ≤ W * Z ^ 7 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have e2 : (234 * G + 1) * W * Z ^ 7 = 234 * G * W * Z ^ 7 + W * Z ^ 7 := by ring
  omega

/-- **The subtotal bounds** as powers of two. -/
theorem subB_pow (B C : ℕ) (hB : 1 ≤ B) (hC : 1 ≤ C) : ∃ K0 : ℕ, ∀ x : RedInput, x.Hyp B C →
    ∀ b ∈ extBranches (keyData x C) (params x), ∀ S : List (Row (keyData x C)),
      S.length ≤ nrw (P := params x) b →
      (∀ X, subBOf (Lsys b S X) + 1 ≤ 2 ^ ES B C x K0) ∧ subBOf (Ltr b S) + 1 ≤ 2 ^ ES B C x K0 := by
  obtain ⟨A, hA⟩ := Enc8Final.basic_A B C hC
  set G := 6 * (max B 2) ^ 2 + 3 * A + 60
  refine ⟨234 * G + 1, fun x hx b hb S hS => ?_⟩
  have hG := card_GCell_le hx hC hb (hA x hx).1 S.length hS
  have hAB := AB_le hx hC hb
  have hZ := Z_pos (B := B) (C := C) (x := x) 0
  have hW : 1 ≤ 2 ^ wNu (keyData x C) (params x) := Nat.one_le_two_pow
  have hfin : (234 * G + 1) * 2 ^ wNu (keyData x C) (params x) * Zs B C x 0 ^ 7 ≤ 2 ^ ES B C x (234 * G + 1) := by
    have h7 : Zs B C x 0 ^ 7 ≤ 2 ^ (7 * (ell x.Ngen + KB B C * lam x.Ngen ^ 3)) := by
      rw [pow_mul']; exact Nat.pow_le_pow_left Z0_le 7
    unfold ES
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self).le) h7
  refine ⟨fun X => ?_, ?_⟩
  · have hS1 : subBOf (Lsys b S X) ≤ G * Zs B C x 0 ^ 3 * AB x C b :=
      (subB_Lsys S X).trans (Nat.mul_le_mul_right _ hG)
    exact (sub_arith _ _ _ _ _ hS1 hAB hW hZ).trans hfin
  · have hS1 : subBOf (Ltr b S) ≤ G * Zs B C x 0 ^ 3 * AB x C b :=
      (subB_Ltr S).trans (Nat.mul_le_mul_right _ hG)
    exact (sub_arith _ _ _ _ _ hS1 hAB hW hZ).trans hfin

/-- The number of channels, crudely. -/
def CHn (x : RedInput) : ℕ := if JG x = 1 then 0 else JG x * JG x * (16 * tyB x)

lemma chan_le {nU : ℕ} (L : Loc.LocalSystem nU) (hJ : L.J = JG x)
    (hT : Fintype.card L.Ty = 16 * tyB x) : Fintype.card L.Chan ≤ CHn x := by
  unfold CHn
  split_ifs with h
  · rw [chan_empty L (hJ.trans h)]
  · calc Fintype.card L.Chan ≤ L.J * L.J * Fintype.card L.Ty := card_chan_le L
      _ = _ := by rw [hT, hJ]

lemma pow_self_le {K Z : ℕ} (hZ : 2 ≤ Z) : K * Z ^ 30 ≤ Z ^ (K + 30) := by
  rw [pow_add]
  refine Nat.mul_le_mul_right _ ?_
  exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hZ K)

lemma adm_arith (sB T Ch CH J E e Z : ℕ) (hs : sB ≤ 2 ^ E) (hT : T ≤ Z ^ e) (hZ : 1 ≤ Z)
    (hCh : Ch ≤ CH) (cT lT : ℕ) (hc : cT ≤ T) (hl : lT ≤ T) :
    sB ^ (J * 11) * cT ^ Ch * lT ^ Ch ≤ 2 ^ (E * (J * 11)) * Z ^ (2 * e * CH) := by
  have h1 : sB ^ (J * 11) ≤ 2 ^ (E * (J * 11)) :=
    calc sB ^ (J * 11) ≤ (2 ^ E) ^ (J * 11) := Nat.pow_le_pow_left hs _
      _ = _ := by rw [← pow_mul]
  have hZe : 1 ≤ Z ^ e := Nat.one_le_pow _ _ hZ
  have h2 : cT ^ Ch ≤ (Z ^ e) ^ CH :=
    (Nat.pow_le_pow_left (hc.trans hT) Ch).trans (Nat.pow_le_pow_right hZe hCh)
  have h3 : lT ^ Ch ≤ (Z ^ e) ^ CH :=
    (Nat.pow_le_pow_left (hl.trans hT) Ch).trans (Nat.pow_le_pow_right hZe hCh)
  have e2 : Z ^ (2 * e * CH) = (Z ^ e) ^ CH * (Z ^ e) ^ CH := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  rw [e2, mul_assoc]
  exact Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)

lemma cTt_le (nm : Nums) (κ : Fin 8) : cTt x C nm κ ≤ cTm x C nm κ := by
  unfold cTt; split_ifs <;> omega

lemma lTt_le (nm : Nums) (κ : Fin 8) : lTt x C b nm κ ≤ lTm x C b nm κ := by
  unfold lTt; split_ifs <;> omega

/-- **The admissible outer data**, main and trial. -/
theorem adm_card (B C : ℕ) (hB : 1 ≤ B) (hC : 1 ≤ C) : ∃ K0 KT : ℕ, ∀ x : RedInput, x.Hyp B C →
    ∀ b ∈ extBranches (keyData x C) (params x),
      (∀ X, (admSetM x C b X).card ≤
        2 ^ (ES B C x K0 * (JG x * 11)) * Zs B C x x.μ' ^ (2 * (KT + 30) * CHn x)) ∧
      ∀ S : List (Row (keyData x C)), RowHyp (P := params x) b S →
        (admSetT x C b S).card ≤ 2 ^ (ES B C x K0 * (JG x * 11)) * Zs B C x 0 ^ (2 * (KT + 30) * CHn x) := by
  obtain ⟨K0, hK0⟩ := subB_pow B C hB hC
  obtain ⟨KT, hKT⟩ := totals_crude B C hB hC
  refine ⟨K0, KT, fun x hx b hb => ⟨fun X => ?_, fun S hS => ?_⟩⟩
  · have hs := (hK0 x hx b hb _ (rowsOf_length_le (x := x) (C := C) (b := b))).1 X
    have hT := hKT x hx b hb x.μ'
    have hZ2 : 2 ≤ Zs B C x x.μ' := le_trans (by norm_num) (Z_big (B := B) (C := C) (x := x) x.μ')
    have hT' := hT.trans (pow_self_le (K := KT) hZ2)
    refine (admSetOf_card _ _ _).trans ?_
    exact adm_arith _ _ _ _ _ _ _ _ hs hT' (by omega)
      (chan_le _ rfl card_TyG) _ _ (by omega) (by omega)
  · have hs := (hK0 x hx b hb S hS.1).2
    have hT := hKT x hx b hb 0
    have hZ2 : 2 ≤ Zs B C x 0 := le_trans (by norm_num) (Z_big (B := B) (C := C) (x := x) 0)
    have hT' := hT.trans (pow_self_le (K := KT) hZ2)
    have hc : ∑ κ, cTt x C (numsG x C b 0) κ ≤ ∑ κ, cTm x C (numsG x C b 0) κ :=
      Finset.sum_le_sum fun κ _ => cTt_le _ κ
    have hl : ∑ κ, lTt x C b (numsG x C b 0) κ ≤ ∑ κ, lTm x C b (numsG x C b 0) κ :=
      Finset.sum_le_sum fun κ _ => lTt_le _ κ
    refine (admSetOf_card _ _ _).trans ?_
    exact adm_arith _ _ _ _ _ _ _ _ hs hT' (by omega)
      (chan_le _ rfl card_TyG) _ _ (by omega) (by omega)

/-- **The outer indices** (natural numbers). -/
theorem outer_card_nat (B C : ℕ) (hB : 1 ≤ B) (hC : 1 ≤ C) : ∃ K0 KT : ℕ, ∀ x : RedInput, x.Hyp B C →
    ∀ b ∈ extBranches (keyData x C) (params x),
      (outerSetG x C b).card ≤ 2 ^ (8 * EC x C * h0G x C) *
        (2 ^ (ES B C x K0 * (JG x * 11)) * Zs B C x x.μ' ^ (2 * (KT + 30) * CHn x)) ∧
      ∀ S : List (Row (keyData x C)), RowHyp (P := params x) b S →
        (admSetT x C b S).card ≤ 2 ^ (ES B C x K0 * (JG x * 11)) * Zs B C x 0 ^ (2 * (KT + 30) * CHn x) := by
  obtain ⟨K0, KT, h⟩ := adm_card B C hB hC
  refine ⟨K0, KT, fun x hx b hb => ⟨?_, (h x hx b hb).2⟩⟩
  unfold outerSetG
  rw [Finset.card_sigma]
  refine (Finset.sum_le_card_nsmul _ _ _ fun X _ => (h x hx b hb).1 X).trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ (candSet_pow hb)

end

end Enc8ParamsG

end G

end PaperII.Batch8

#print axioms PaperII.Batch8.G.Enc8ParamsG.outer_card_nat
