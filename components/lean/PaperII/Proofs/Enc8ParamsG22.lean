/-
Paper II, Appendix A, Part G, `enc:parameters`: the totals per kind of `tab:enc-G-links` are
`O(T)`, `T = (N+1)λ² + λμ' + 1`.
-/
import PaperII.Proofs.Enc8ParamsG21

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.multiGoal false

namespace PaperII.Batch8

namespace G

namespace Enc8ParamsG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 Enc8PayloadG

noncomputable section

variable {B C : ℕ} {x : RedInput} {b : ExtBranch (keyData x C)}

lemma recPay_le40 (hb : b ∈ extBranches (keyData x C) (params x)) (i : ℕ) :
    recPayMax x C b i ≤ 40 * (lam x.Ngen * 4 ^ i) := by
  have h := recPayMax_le_lin hb i
  have hL : 1 ≤ lam x.Ngen := Enc8Final.lam_pos x.Ngen
  have h4 : 1 ≤ 4 ^ i := Nat.one_le_pow _ _ (by norm_num)
  have hu : 4 ^ i ≤ lam x.Ngen * 4 ^ i := Nat.le_mul_of_pos_left _ hL
  have e : 4 * ((2 * lam x.Ngen + 1) * (3 * 4 ^ i) + 1) =
      24 * (lam x.Ngen * 4 ^ i) + 12 * 4 ^ i + 4 := by ring
  omega

lemma lrec_le (hb : b ∈ extBranches (keyData x C) (params x)) :
    ∑ i ∈ range (params x).h, 2 * (i + 1) * ((params x).t i + 2) * nP (keyData x C) (params x) i *
      recPayMax x C b i ≤ 5242880 * ((keyData x C).n * lam x.Ngen) := by
  have h := rec_nat (x := x) (C := C)
  calc _ ≤ ∑ i ∈ range (params x).h, 80 * lam x.Ngen *
        ((i + 1) * ((params x).t i + 2) * nP (keyData x C) (params x) i * 4 ^ i) := by
        refine sum_le_sum fun i _ => ?_
        calc 2 * (i + 1) * ((params x).t i + 2) * nP (keyData x C) (params x) i *
              recPayMax x C b i ≤ 2 * (i + 1) * ((params x).t i + 2) *
              nP (keyData x C) (params x) i * (40 * (lam x.Ngen * 4 ^ i)) :=
              Nat.mul_le_mul_left _ (recPay_le40 hb i)
          _ = _ := by ring
    _ = 80 * lam x.Ngen * ∑ i ∈ range (params x).h,
        (i + 1) * ((params x).t i + 2) * nP (keyData x C) (params x) i * 4 ^ i := by
        rw [mul_sum]
    _ ≤ 80 * lam x.Ngen * (65536 * (keyData x C).n) := Nat.mul_le_mul_left _ h
    _ = 5242880 * ((keyData x C).n * lam x.Ngen) := by ring

/-- **The totals per kind are `O(T)`**. -/
theorem totals (B C : ℕ) (hC : 1 ≤ C) : ∃ K : ℕ, ∀ x : RedInput, x.Hyp B C →
    ∀ b ∈ extBranches (keyData x C) (params x), ∀ μ : ℕ,
      ∑ κ, cTm x C (numsG x C b μ) κ ≤ K * Tb x μ ∧
      ∑ κ, lTm x C b (numsG x C b μ) κ ≤ K * Tb x μ ∧
      (numsG x C b μ).qmax ≤ K * Sb x μ := by
  obtain ⟨A, hA1, hA⟩ := sizes B C hC
  obtain ⟨K0, hK0⟩ := ordNat B C hC
  set cI := 300000 + 500 * C
  set kc := 131072 * A + 16 * A + 3 * K0
  set q0 := 5242880 * A
  set q1 := 3 * A * (A + 2) + 2 * K0 + A * (3 * A + 1)
  set q2 := A * 16
  set q3 := 2 * A
  set q4 := 2 * (A * (A + 3) + 48 * A + 2 * (2 * K0 + A * (3 * A + 1))) * 4
  set q6 := 2 * K0 * cI + 6 * K0 + 12 * K0 * K0
  set q7 := 2 * q6 + 2048 * A
  refine ⟨kc + q0 + q1 + q2 + q3 + q4 + q6 + q7 + K0, fun x hx b hb μ => ?_⟩
  obtain ⟨hn, hr, hmR, hmH, hmT, hV, hM, hdB, hdd, hr0, hlN, hbr⟩ := hA x hx
  obtain ⟨hq, hRtr, hEG, hKG, hct⟩ := hK0 x hx b hb μ
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := base_rel x μ
  have hL1 : 1 ≤ lam x.Ngen := Enc8Final.lam_pos x.Ngen
  set nm := numsG x C b μ with hnm
  set G := x.Ngen + 1
  set L := lam x.Ngen
  set S := Sb x μ
  set T := Tb x μ
  have hcid := cidG_le16 (x := x) (C := C) hb
  have hI0 : I0G x C ≤ cI * L := I0G_le_lam hC
  have hdd3 := ddG_le_lam (x := x)
  have hnl := nums_le (x := x) (C := C) (ctrG x C) μ b
  obtain ⟨-, hRpf0, -, hMpf0, hYq0, -⟩ := hnl
  have hRpf : nm.Rpf ≤ nm.EG := hRpf0
  have hMpf : nm.Mpf ≤ nm.KG := hMpf0
  have hYq : nm.Ymax ≤ nm.qmax := hYq0
  clear hRpf0 hMpf0 hYq0
  have hGS : ∀ k : ℕ, k * G ≤ k * S := fun k => Nat.mul_le_mul_left _ b1
  have hST : ∀ k : ℕ, k * S ≤ k * T := fun k => Nat.mul_le_mul_left _ b6
  -- the counts
  have hc : ∑ κ, cTm x C nm κ ≤ kc * T := by
    rw [Fin.sum_univ_eight]
    have c0 : cTm x C nm 0 ≤ 131072 * (A * S) := by
      show ∑ i ∈ range (params x).h, 2 * (i + 1) * ((params x).t i + 2) *
        nP (keyData x C) (params x) i ≤ _
      refine (rec_nat0 (x := x) (C := C)).trans ?_
      exact Nat.mul_le_mul_left _ (hn.trans (hGS A))
    have c1 : cTm x C nm 1 ≤ 3 * (A * S) := by
      show mRet (keyData x C) (params x) + (keyData x C).r' + (keyData x C).n - 1 ≤ _
      have := hGS A; omega
    have c2 : cTm x C nm 2 ≤ A * S := hn.trans (hGS A)
    have c3 : cTm x C nm 3 ≤ A * S := hr.trans (hGS A)
    have c4 : cTm x C nm 4 ≤ A * S := hV.trans (hGS A)
    have c5 : cTm x C nm 5 ≤ K0 * S := hYq.trans hq
    have c6 : cTm x C nm 6 ≤ 2 * (K0 * S) := by show 2 * nm.qmax ≤ _; omega
    have c7 : cTm x C nm 7 ≤ 10 * (A * S) := by
      show 2 * ((params x).hbar * (keyData x C).n + ((params x).h - (params x).hbar) *
        nP (keyData x C) (params x) (params x).hbar + (keyData x C).n) ≤ _
      have hhb : (params x).hbar ≤ (params x).h := by unfold GParams.hbar; omega
      have hhl := Enc8Final.h_le' x
      have hQ : nP (keyData x C) (params x) (params x).hbar ≤ (keyData x C).n :=
        Nat.div_le_self _ _
      have hn' : (keyData x C).n ≤ A * G := hn
      have hhn : (params x).h * (keyData x C).n ≤ 2 * (A * S) := by
        calc (params x).h * (keyData x C).n ≤ (2 * L) * (A * G) := Nat.mul_le_mul hhl hn'
          _ = 2 * A * (G * L) := by ring
          _ ≤ 2 * A * S := Nat.mul_le_mul_left _ b2
          _ = 2 * (A * S) := by ring
      have h1 : (params x).hbar * (keyData x C).n ≤ (params x).h * (keyData x C).n :=
        Nat.mul_le_mul_right _ hhb
      have h2 : ((params x).h - (params x).hbar) * nP (keyData x C) (params x) (params x).hbar ≤
          (params x).h * (keyData x C).n := Nat.mul_le_mul (by omega) hQ
      have := hGS A
      omega
    have e : kc * T = 131072 * (A * T) + 16 * (A * T) + 3 * (K0 * T) := by ring
    have := hST A; have := hST K0
    omega
  -- the lengths
  have btr : btrG x C nm ≤ (2 * K0 + A * (3 * A + 1)) * S := by
    show 2 * nm.Rtr + Mtr (keyData x C) (params x) * (3 * lamNu (keyData x C) (params x) + 1) ≤ _
    have h1 : Mtr (keyData x C) (params x) * (3 * lamNu (keyData x C) (params x) + 1) ≤
        (A * (3 * A + 1)) * S :=
      mulG (μ := μ) hM (show 3 * lamNu (keyData x C) (params x) + 1 ≤ (3 * A + 1) * L by
        have : 1 ≤ L := hL1; have e : (3 * A + 1) * L = 3 * (A * L) + L := by ring
        rw [e]; omega)
    have e : (2 * K0 + A * (3 * A + 1)) * S = 2 * (K0 * S) + (A * (3 * A + 1)) * S := by ring
    omega
  have hImax : ImaxG x C nm ≤ q6 * T := by
    show nm.qmax * I0G x C + 2 * (2 * nm.Rpf + 3 * nm.qmax * ctrG x C * (params x).lam + nm.Mpf) ≤ _
    have h1 : nm.qmax * I0G x C ≤ (2 * K0 * cI) * T := mulS hq hI0
    have h2 : (3 * nm.qmax * ctrG x C) * L ≤ (2 * (3 * K0 * K0) * 1) * T := by
      refine mulS (q := 1) ?_ (by omega)
      calc 3 * nm.qmax * ctrG x C ≤ 3 * (K0 * S) * K0 := Nat.mul_le_mul (by omega) hct
        _ = 3 * K0 * K0 * S := by ring
    have hL' : (params x).lam = L := rfl
    rw [hL']
    have e : q6 * T = (2 * K0 * cI) * T + 6 * (K0 * T) + (2 * (3 * K0 * K0) * 1) * T * 2 := by ring
    have h3 := hRpf.trans hEG
    have h4 := hMpf.trans hKG
    omega
  have hl : ∑ κ, lTm x C b nm κ ≤ (q0 + q1 + q2 + q3 + q4 + q6 + q7) * T := by
    rw [Fin.sum_univ_eight]
    have l0 : lTm x C b nm 0 ≤ q0 * S := by
      show ∑ i ∈ range (params x).h, 2 * (i + 1) * ((params x).t i + 2) *
        nP (keyData x C) (params x) i * recPayMax x C b i ≤ _
      refine (lrec_le hb).trans ?_
      have : (keyData x C).n * L ≤ A * S := by
        calc (keyData x C).n * L ≤ (A * G) * L := Nat.mul_le_mul_right _ hn
          _ = A * (G * L) := by ring
          _ ≤ A * S := Nat.mul_le_mul_left _ b2
      calc 5242880 * ((keyData x C).n * L) ≤ 5242880 * (A * S) := Nat.mul_le_mul_left _ this
        _ = q0 * S := by ring
    have l1 : lTm x C b nm 1 ≤ q1 * S := by
      show (mRet (keyData x C) (params x) + (keyData x C).r' + (keyData x C).n) * (dBG x C + 2) +
        btrG x C nm ≤ _
      have h1 : (mRet (keyData x C) (params x) + (keyData x C).r' + (keyData x C).n) *
          (dBG x C + 2) ≤ (3 * A * (A + 2)) * S :=
        mulG (μ := μ) (show _ ≤ (3 * A) * G by
          have e : 3 * A * G = A * G + A * G + A * G := by ring
          omega) (show dBG x C + 2 ≤ (A + 2) * L by
          have e : (A + 2) * L = A * L + 2 * L := by ring
          omega)
      have e : q1 * S = (3 * A * (A + 2)) * S + (2 * K0 + A * (3 * A + 1)) * S := by ring
      omega
    have l2 : lTm x C b nm 2 ≤ q2 * S := by
      show cidG x C b * (params x).lam * mHost (keyData x C) (params x) ≤ _
      have := mulG (μ := μ) hmH (show cidG x C b * (params x).lam ≤ 16 * L from
        Nat.mul_le_mul_right _ hcid)
      rw [mul_comm]; exact this
    have l3 : lTm x C b nm 3 ≤ q3 * S := by
      show 2 * (keyData x C).r' ≤ _
      have := hGS A
      have e : q3 * S = 2 * (A * S) := by ring
      omega
    have l4 : lTm x C b nm 4 ≤ q4 * T := by
      show (ddG x + 1) * (Vmax (keyData x C) (params x) * (r0G x C + 3) +
        3 * cidG x C b * (params x).lam * mTot (keyData x C) (params x) + 2 * btrG x C nm) ≤ _
      have i1 : Vmax (keyData x C) (params x) * (r0G x C + 3) ≤ (A * (A + 3)) * S :=
        mulG (μ := μ) hV (show r0G x C + 3 ≤ (A + 3) * L by
          have e : (A + 3) * L = A * L + 3 * L := by ring
          omega)
      have i2 : 3 * cidG x C b * (params x).lam * mTot (keyData x C) (params x) ≤ (A * 48) * S := by
        have := mulG (μ := μ) hmT (show 3 * cidG x C b * (params x).lam ≤ 48 * L from
          Nat.mul_le_mul_right _ (by omega))
        rw [mul_comm]; exact this
      have hin : Vmax (keyData x C) (params x) * (r0G x C + 3) +
          3 * cidG x C b * (params x).lam * mTot (keyData x C) (params x) + 2 * btrG x C nm ≤
          (A * (A + 3) + 48 * A + 2 * (2 * K0 + A * (3 * A + 1))) * S := by
        have e : (A * (A + 3) + 48 * A + 2 * (2 * K0 + A * (3 * A + 1))) * S =
            (A * (A + 3)) * S + (A * 48) * S + 2 * ((2 * K0 + A * (3 * A + 1)) * S) := by ring
        omega
      have := mulS (q := 4) hin (show ddG x + 1 ≤ 4 * L by omega)
      rw [mul_comm]
      calc _ ≤ _ := this
        _ = q4 * T := by ring
    have l5 : lTm x C b nm 5 = 0 := rfl
    have l6 : lTm x C b nm 6 ≤ q6 * T := hImax
    have l7 : lTm x C b nm 7 ≤ q7 * T := by
      show 2 * ImaxG x C nm + BarrG x C ≤ _
      have hB : BarrG x C ≤ 2048 * ((keyData x C).n * (L * L)) := BarrG_le_lin
      have : (keyData x C).n * (L * L) ≤ A * T := by
        calc (keyData x C).n * (L * L) ≤ (A * G) * (L * L) := Nat.mul_le_mul_right _ hn
          _ = A * (G * L * L) := by ring
          _ ≤ A * T := Nat.mul_le_mul_left _ b8
      have e : q7 * T = 2 * (q6 * T) + 2048 * (A * T) := by ring
      omega
    have e : (q0 + q1 + q2 + q3 + q4 + q6 + q7) * T =
        q0 * T + q1 * T + q2 * T + q3 * T + q4 * T + q6 * T + q7 * T := by ring
    have := hST q0; have := hST q1; have := hST q2; have := hST q3
    omega
  refine ⟨hc.trans (Nat.mul_le_mul_right _ (by omega)), hl.trans (Nat.mul_le_mul_right _ (by omega)),
    hq.trans (Nat.mul_le_mul_right _ (by omega))⟩

end

end Enc8ParamsG

end G

end PaperII.Batch8

#print axioms PaperII.Batch8.G.Enc8ParamsG.totals
