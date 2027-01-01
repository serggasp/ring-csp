/-
Paper II, Appendix A, Part G, `enc:parameters`: the totals of `tab:enc-G-links` are at most a
constant times a power of `Z = (N + μ' + 2) Q` (crude; only their logarithms are used).
-/
import PaperII.Proofs.Enc8ParamsG6

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PaperII.Batch8

namespace G

namespace Enc8ParamsG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 Enc8PayloadG

open Classical

noncomputable section

section W

variable {W : ℕ}

lemma wle {a i j : ℕ} (hW : 2 ≤ W) (h : a ≤ W ^ i) (hij : i ≤ j) : a ≤ W ^ j :=
  h.trans (Nat.pow_le_pow_right (by omega) hij)

lemma wadd {a b i : ℕ} (hW : 2 ≤ W) (ha : a ≤ W ^ i) (hb : b ≤ W ^ i) : a + b ≤ W ^ (i + 1) := by
  rw [pow_succ]; nlinarith

lemma wmul {a b i j : ℕ} (ha : a ≤ W ^ i) (hb : b ≤ W ^ j) : a * b ≤ W ^ (i + j) := by
  rw [pow_add]; exact Nat.mul_le_mul ha hb

lemma wone (hW : 2 ≤ W) (i : ℕ) : 1 ≤ W ^ i := Nat.one_le_pow _ _ (by omega)

end W

lemma w1 {W a : ℕ} (h : a ≤ W) : a ≤ W ^ 1 := by rw [pow_one]; exact h

lemma arith3 (N l μ Z : ℕ) (h1 : N + μ + 2 ≤ Z) (h2 : l ≤ Z) : N * l ^ 2 + l * μ + 1 ≤ Z ^ 3 := by
  have a : N * l ^ 2 ≤ N * (Z * Z) := Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.mul_le_mul h2 h2)
  have b : l * μ ≤ Z * μ := Nat.mul_le_mul_right _ h2
  have c : N * (Z * Z) + Z * μ + 1 ≤ Z * Z * Z := by
    have : (N + μ + 1) * (Z * Z) ≤ Z * (Z * Z) := Nat.mul_le_mul_right _ (by omega)
    have hZ : 1 ≤ Z := by omega
    have : μ ≤ μ * Z := Nat.le_mul_of_pos_right _ hZ
    have : Z * μ ≤ μ * (Z * Z) := by nlinarith
    have : 1 ≤ Z * Z := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith
  have e : Z ^ 3 = Z * Z * Z := by ring
  omega

lemma arith2 (N l μ Z : ℕ) (h1 : N + μ + 2 ≤ Z) (h2 : l ≤ Z) : N * l + μ + 1 ≤ Z ^ 2 := by
  have a : N * l ≤ N * Z := Nat.mul_le_mul_left _ h2
  have c : (N + μ + 1) * Z ≤ Z * Z := Nat.mul_le_mul_right _ (by omega)
  have hZ : 1 ≤ Z := by omega
  have : μ + 1 ≤ (μ + 1) * Z := Nat.le_mul_of_pos_right _ hZ
  rw [sq]; nlinarith

lemma real_to_nat {c : ℝ} {k a T : ℕ} (hc : 0 < c) (h : (a : ℝ) ≤ c * k * T) :
    a ≤ ⌈c⌉₊ * k * T := by
  have : (a : ℝ) ≤ ((⌈c⌉₊ * k * T : ℕ) : ℝ) := by
    refine h.trans ?_
    push_cast
    have := Nat.le_ceil c
    gcongr
  exact_mod_cast this

variable {B C : ℕ} {x : RedInput} {b : ExtBranch (keyData x C)}

set_option maxHeartbeats 1000000 in
/-- **Crude totals.** -/
theorem totals_crude (B C : ℕ) (hB : 1 ≤ B) (hC : 1 ≤ C) : ∃ K : ℕ, ∀ x : RedInput, x.Hyp B C →
    ∀ b ∈ extBranches (keyData x C) (params x), ∀ μ : ℕ,
      ∑ κ, cTm x C (numsG x C b μ) κ + ∑ κ, lTm x C b (numsG x C b μ) κ + 1 ≤
        K * Zs B C x μ ^ 30 := by
  obtain ⟨c, hc0, hc⟩ := orders_gen B C hC
  obtain ⟨cT, hcT⟩ := ctrG_le B C hC
  obtain ⟨A, hA⟩ := Enc8Final.basic_A B C hC
  refine ⟨(⌈c⌉₊ * (cT + 1) + 3 * (max B 2) ^ 2 + A + cT + 100) ^ 30, fun x hx b hb μ => ?_⟩
  obtain ⟨hctr, -⟩ := hcT x hx
  obtain ⟨hEG, hKG, hq⟩ := hc x hx (ctrG x C) μ b hb
  have hlNu := Enc8Final.lamNu_le (hA x hx).2.2
  have hnl := nums_le (x := x) (C := C) (ctrG x C) μ b
  have n1 : (numsG x C b μ).Rtr ≤ (numsG x C b μ).EG := hnl.1
  have n2 : (numsG x C b μ).Rpf ≤ (numsG x C b μ).EG := hnl.2.1
  have n3 : (numsG x C b μ).Hpf ≤ (numsG x C b μ).KG := hnl.2.2.1
  have n4 : (numsG x C b μ).Mpf ≤ (numsG x C b μ).KG := hnl.2.2.2.1
  have n5 : (numsG x C b μ).Ymax ≤ (numsG x C b μ).qmax := hnl.2.2.2.2.1
  clear hnl
  have hEG' : (numsG x C b μ).EG ≤ ⌈c⌉₊ * (ctrG x C + 1) *
      (x.Ngen * lam x.Ngen ^ 2 + lam x.Ngen * μ + 1) := real_to_nat hc0 (by push_cast; exact hEG)
  have hKG' : (numsG x C b μ).KG ≤ ⌈c⌉₊ * (ctrG x C + 1) *
      (x.Ngen * lam x.Ngen ^ 2 + lam x.Ngen * μ + 1) := real_to_nat hc0 (by push_cast; exact hKG)
  have hq' : (numsG x C b μ).qmax ≤ ⌈c⌉₊ * 1 * (x.Ngen * lam x.Ngen + μ + 1) :=
    real_to_nat hc0 (by push_cast; rw [mul_one]; exact hq)
  have hN3 := arith3 x.Ngen (lam x.Ngen) μ (Zs B C x μ) (N_le_Z μ) (lam_le_Z (B := B) (C := C) μ)
  have hN2 := arith2 x.Ngen (lam x.Ngen) μ (Zs B C x μ) (N_le_Z μ) (lam_le_Z (B := B) (C := C) μ)
  have hZ : 4096 ≤ Zs B C x μ := Z_big μ
  have hn0 := n_le_Z (B := B) (C := C) (x := x) μ
  have hr0 := r'_le_Z hx μ
  have hh0 := h_le_Z (B := B) (C := C) (x := x) μ
  have hl0 := lam_le_Z (B := B) (C := C) (x := x) μ
  have ht0 : ∀ i ≤ (params x).h, (params x).t i ≤ Zs B C x μ := fun i hi => t_le_Z μ hi
  have hnP0 : ∀ i, nP (keyData x C) (params x) i ≤ Zs B C x μ := fun i => nP_le_Z μ i
  have hmR0 := mRet_le_Z (B := B) (C := C) (x := x) μ
  have hmH0 := mHost_le_Z (B := B) (C := C) (x := x) μ
  have hdB0 := dBG_le (B := B) (x := x) hC μ
  have hdd0 := ddG_le (B := B) (C := C) (x := x) μ
  have hcid0 := cidG_le hx hb μ (B := B)
  have hI00 := I0G_le_Z (B := B) (x := x) hC μ
  have hBa0 := BarrG_le (B := B) (C := C) (x := x) μ
  have hrp0 : ∀ i ≤ (params x).h, recPayMax x C b i ≤ 8 * Zs B C x μ := fun i hi =>
    recPayMax_le (B := B) hb μ hi
  have hsum : ∀ (f : ℕ → ℕ) (M : ℕ), (∀ i < (params x).h, f i ≤ M) →
      ∑ i ∈ range (params x).h, f i ≤ Zs B C x μ * M := fun f M hf => sum_h_le f M hf μ
  have hlN0 : lamNu (keyData x C) (params x) ≤ A + lam x.Ngen := hlNu
  have hMt0 : Mtr (keyData x C) (params x) ≤ A * (x.Ngen + 1) := (hA x hx).2.1
  have hNZ : x.Ngen + 1 ≤ Zs B C x μ := by have := N_le_Z (B := B) (C := C) (x := x) μ; omega
  set Mk : ℕ := ⌈c⌉₊ * (cT + 1) + 3 * (max B 2) ^ 2 + A + cT + 100 with hMk
  set Z := Zs B C x μ with hZdef
  set W := Mk * Z with hWdef
  set nm := numsG x C b μ with hnm
  clear_value nm W Z
  have hMk1 : 100 ≤ Mk := by omega
  have hZW : Z ≤ W := by rw [hWdef]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hMW : Mk ≤ W := by rw [hWdef]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hW : 2 ≤ W := by omega
  have hWW : ∀ a ≤ Mk, ∀ e, a * Z ^ e ≤ W ^ (e + 1) := fun a ha e => by
    rw [pow_succ']; exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hZW e)
  have h2W : 2 * W ≤ W * W := Nat.mul_le_mul_right _ hW
  -- numbers
  have hEGn : nm.EG ≤ W ^ 4 := by
    have : ⌈c⌉₊ * (ctrG x C + 1) * (x.Ngen * lam x.Ngen ^ 2 + lam x.Ngen * μ + 1) ≤
        (⌈c⌉₊ * (cT + 1)) * Z ^ 3 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hN3
    exact hEG'.trans (this.trans (hWW (⌈c⌉₊ * (cT + 1)) (by omega) 3))
  have hKGn : nm.KG ≤ W ^ 4 := by
    have : ⌈c⌉₊ * (ctrG x C + 1) * (x.Ngen * lam x.Ngen ^ 2 + lam x.Ngen * μ + 1) ≤
        (⌈c⌉₊ * (cT + 1)) * Z ^ 3 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hN3
    exact hKG'.trans (this.trans (hWW (⌈c⌉₊ * (cT + 1)) (by omega) 3))
  have hqn : nm.qmax ≤ W ^ 3 := by
    have : ⌈c⌉₊ * 1 * (x.Ngen * lam x.Ngen + μ + 1) ≤ ⌈c⌉₊ * Z ^ 2 := by
      rw [mul_one]; exact Nat.mul_le_mul_left _ hN2
    exact hq'.trans (this.trans (hWW ⌈c⌉₊ (by
      have : ⌈c⌉₊ ≤ ⌈c⌉₊ * (cT + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega) 2))
  -- basic quantities
  have hn : (keyData x C).n ≤ W := by omega
  have hr : (keyData x C).r' ≤ W ^ 2 := by
    have := hWW (3 * (max B 2) ^ 2) (by omega) 1
    rw [pow_one] at this; exact hr0.trans this
  have hh : (params x).h ≤ W := by omega
  have hl : (params x).lam ≤ W := by
    have : (params x).lam = lam x.Ngen := rfl
    omega
  have ht : ∀ i ≤ (params x).h, (params x).t i + 2 ≤ W ^ 2 := fun i hi => by
    have h1 := (ht0 i hi).trans hZW
    have : 2 * W ≤ W * W := Nat.mul_le_mul_right _ hW
    rw [sq]; omega
  have hnP : ∀ i, nP (keyData x C) (params x) i ≤ W := fun i => (hnP0 i).trans hZW
  have hmR : mRet (keyData x C) (params x) ≤ W ^ 4 := hmR0.trans (hWW 3 (by omega) 3)
  have hmH : mHost (keyData x C) (params x) ≤ W ^ 5 := hmH0.trans (hWW 6 (by omega) 4)
  have hVm : Vmax (keyData x C) (params x) ≤ W ^ 7 := by
    unfold Vmax
    have a := wadd hW hmR (wle hW hr (by norm_num))
    have b2 := wmul (w1 (show 2 ≤ W by omega)) a
    exact wadd hW (wle hW (w1 hn) (by norm_num)) (wle hW b2 (by norm_num))
  have hmT : mTot (keyData x C) (params x) ≤ W ^ 7 := by
    unfold mTot
    have a := wmul (w1 (show 2 ≤ W by omega)) hr
    have b2 := wadd hW (wle hW (w1 hn) (show 1 ≤ 3 by norm_num)) a
    have := wadd hW (wle hW b2 (show 4 ≤ 5 by norm_num)) hmH
    exact wle hW this (by norm_num)
  have h100 : 100 * Z ≤ W := by rw [hWdef]; exact Nat.mul_le_mul_right _ hMk1
  have hWsq : W ≤ W ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hWcube : W ≤ W ^ 3 := Nat.le_self_pow (by norm_num) _
  have hMt : Mtr (keyData x C) (params x) ≤ W ^ 2 := by
    have : A * (x.Ngen + 1) ≤ Mk * Z := Nat.mul_le_mul (by omega) hNZ
    rw [← hWdef] at this
    exact hMt0.trans (this.trans hWsq)
  have hlN : lamNu (keyData x C) (params x) ≤ W ^ 2 := by
    have : (params x).lam = lam x.Ngen := rfl
    have : A ≤ W := by omega
    have : 2 * W ≤ W * W := Nat.mul_le_mul_right _ hW
    rw [sq]; omega
  have hdB : dBG x C + 4 ≤ W ^ 2 := by omega
  have hdd : ddG x + 1 ≤ W ^ 3 := by
    have h3 : 3 * Z ^ 2 ≤ W ^ 3 := hWW 3 (by omega) 2
    have : 1 ≤ Z ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have hr0 : r0G x C + 3 ≤ W ^ 3 := by
    unfold r0G
    omega
  have hcid : cidG x C b ≤ W ^ 2 := hcid0.trans (by have := hWW 5 (by omega) 1; rwa [pow_one] at this)
  have hI0 : I0G x C ≤ W ^ 7 := hI00.trans (Nat.pow_le_pow_left hZW 7)
  have hBa : BarrG x C ≤ W ^ 5 := hBa0.trans (hWW 12 (by omega) 4)
  have hct : ctrG x C ≤ W := by omega
  -- composite quantities
  have hbtr : btrG x C nm ≤ W ^ 7 := by
    unfold btrG
    have a1 : 2 * nm.Rtr ≤ W ^ 5 := wmul (w1 (show 2 ≤ W by omega)) (show nm.Rtr ≤ W ^ 4 by omega)
    have a2 : 3 * lamNu (keyData x C) (params x) + 1 ≤ W ^ 4 :=
      wadd hW (wmul (w1 (show 3 ≤ W by omega)) hlN) (wle hW (wone hW 0) (by norm_num))
    have a3 : Mtr (keyData x C) (params x) * (3 * lamNu (keyData x C) (params x) + 1) ≤ W ^ 6 :=
      wmul hMt a2
    exact wadd hW (wle hW a1 (by norm_num)) a3
  have hbpf : bpfG x C nm ≤ W ^ 8 := by
    unfold bpfG
    have a1 : 2 * nm.Rpf ≤ W ^ 6 :=
      wle hW (wmul (w1 (show 2 ≤ W by omega)) (show nm.Rpf ≤ W ^ 4 by omega)) (by norm_num)
    have a2 : 3 * nm.qmax * ctrG x C * (params x).lam ≤ W ^ 6 :=
      wmul (wmul (wmul (w1 (show 3 ≤ W by omega)) hqn) (w1 hct)) (w1 hl)
    have a3 : nm.Mpf ≤ W ^ 7 := wle hW (show nm.Mpf ≤ W ^ 4 by omega) (by norm_num)
    exact wadd hW (wadd hW a1 a2) a3
  have hImax : ImaxG x C nm ≤ W ^ 11 := by
    unfold ImaxG
    have a1 := wmul hqn hI0
    have a2 : 2 * bpfG x C nm ≤ W ^ 10 := wle hW (wmul (w1 (show 2 ≤ W by omega)) hbpf) (by norm_num)
    exact wadd hW a1 a2
  -- the totals
  have hcT : ∀ κ, cTm x C nm κ ≤ W ^ 27 := by
    intro κ
    fin_cases κ
    · show ∑ i ∈ range (params x).h, 2 * (i + 1) * ((params x).t i + 2) * nP (keyData x C) (params x) i ≤ _
      have : ∀ i < (params x).h, 2 * (i + 1) * ((params x).t i + 2) * nP (keyData x C) (params x) i
          ≤ W ^ 5 := fun i hi => by
        have a1 : 2 * (i + 1) ≤ W ^ 2 := by rw [sq]; omega
        exact wmul (wmul a1 (ht i hi.le)) (w1 (hnP i))
      refine (hsum _ _ this).trans ?_
      exact wle hW (wmul (w1 hZW) (le_refl (W ^ 5))) (by norm_num)
    · show mRet (keyData x C) (params x) + (keyData x C).r' + (keyData x C).n - 1 ≤ _
      have := wadd hW (wadd hW hmR (wle hW hr (by norm_num))) (wle hW (w1 hn) (show 1 ≤ 5 by norm_num))
      exact le_trans (Nat.sub_le _ _) (wle hW this (by norm_num))
    · show (keyData x C).n ≤ _
      exact wle hW (w1 hn) (by norm_num)
    · show (keyData x C).r' ≤ _
      exact wle hW hr (by norm_num)
    · show Vmax (keyData x C) (params x) ≤ _
      exact wle hW hVm (by norm_num)
    · show nm.Ymax ≤ _
      exact wle hW (show nm.Ymax ≤ W ^ 3 by omega) (by norm_num)
    · show 2 * nm.qmax ≤ _
      exact wle hW (wmul (w1 (show 2 ≤ W by omega)) hqn) (by norm_num)
    · show 2 * ((params x).hbar * (keyData x C).n + ((params x).h - (params x).hbar) *
        nP (keyData x C) (params x) (params x).hbar + (keyData x C).n) ≤ _
      have hb' : (params x).hbar ≤ W := (Nat.div_le_self _ _).trans hh
      have a1 : (params x).hbar * (keyData x C).n ≤ W ^ 2 := wmul (w1 hb') (w1 hn)
      have a2 : ((params x).h - (params x).hbar) * nP (keyData x C) (params x) (params x).hbar ≤ W ^ 2 :=
        wmul (w1 (by omega)) (w1 (hnP _))
      have := wadd hW (wadd hW a1 a2) (wle hW (w1 hn) (by norm_num))
      exact wle hW (wmul (w1 (show 2 ≤ W by omega)) this) (by norm_num)
  have hlT : ∀ κ, lTm x C b nm κ ≤ W ^ 27 := by
    intro κ
    fin_cases κ
    · show ∑ i ∈ range (params x).h,
        2 * (i + 1) * ((params x).t i + 2) * nP (keyData x C) (params x) i * recPayMax x C b i ≤ _
      have : ∀ i < (params x).h, 2 * (i + 1) * ((params x).t i + 2) * nP (keyData x C) (params x) i *
          recPayMax x C b i ≤ W ^ 7 := fun i hi => by
        have a1 : 2 * (i + 1) ≤ W ^ 2 := by rw [sq]; omega
        have a4 : recPayMax x C b i ≤ W ^ 2 :=
          (hrp0 i hi.le).trans (by have := hWW 8 (by omega) 1; rwa [pow_one] at this)
        exact wmul (wmul (wmul a1 (ht i hi.le)) (w1 (hnP i))) a4
      refine (hsum _ _ this).trans ?_
      exact wle hW (wmul (w1 hZW) (le_refl (W ^ 7))) (by norm_num)
    · show (mRet (keyData x C) (params x) + (keyData x C).r' + (keyData x C).n) * (dBG x C + 2) +
        btrG x C nm ≤ _
      have a1 := wadd hW (wadd hW hmR (wle hW hr (by norm_num))) (wle hW (w1 hn) (show 1 ≤ 5 by norm_num))
      have a2 := wmul a1 (show dBG x C + 2 ≤ W ^ 2 by omega)
      exact wle hW (wadd hW (wle hW a2 (show 6 + 2 ≤ 8 by norm_num)) (wle hW hbtr (by norm_num)))
        (by norm_num)
    · show cidG x C b * (params x).lam * mHost (keyData x C) (params x) ≤ _
      exact wle hW (wmul (wmul hcid (w1 hl)) hmH) (by norm_num)
    · show 2 * (keyData x C).r' ≤ _
      exact wle hW (wmul (w1 (show 2 ≤ W by omega)) hr) (by norm_num)
    · show (ddG x + 1) * (Vmax (keyData x C) (params x) * (r0G x C + 3) +
        3 * cidG x C b * (params x).lam * mTot (keyData x C) (params x) + 2 * btrG x C nm) ≤ _
      have a1 := wmul hVm hr0
      have a2 := wmul (wmul (wmul (w1 (show 3 ≤ W by omega)) hcid) (w1 hl)) hmT
      have a3 := wmul (w1 (show 2 ≤ W by omega)) hbtr
      have s := wadd hW (wadd hW (wle hW a1 (show 7 + 3 ≤ 11 by norm_num))
        (wle hW a2 (by norm_num))) (wle hW a3 (show 1 + 7 ≤ 12 by norm_num))
      exact wle hW (wmul hdd s) (by norm_num)
    · show 0 ≤ _
      exact Nat.zero_le _
    · show ImaxG x C nm ≤ _
      exact wle hW hImax (by norm_num)
    · show 2 * ImaxG x C nm + BarrG x C ≤ _
      have a1 := wmul (w1 (show 2 ≤ W by omega)) hImax
      exact wle hW (wadd hW a1 (wle hW hBa (by norm_num))) (by norm_num)
  have s1 : ∑ κ, cTm x C nm κ ≤ W ^ 28 := by
    calc ∑ κ, cTm x C nm κ ≤ ∑ _κ : Fin 8, W ^ 27 := sum_le_sum fun κ _ => hcT κ
      _ = 8 * W ^ 27 := by simp
      _ ≤ W * W ^ 27 := Nat.mul_le_mul_right _ (by omega)
      _ = W ^ 28 := by ring
  have s2 : ∑ κ, lTm x C b nm κ ≤ W ^ 28 := by
    calc ∑ κ, lTm x C b nm κ ≤ ∑ _κ : Fin 8, W ^ 27 := sum_le_sum fun κ _ => hlT κ
      _ = 8 * W ^ 27 := by simp
      _ ≤ W * W ^ 27 := Nat.mul_le_mul_right _ (by omega)
      _ = W ^ 28 := by ring
  have s3 := wadd hW (wadd hW s1 s2) (wle hW (wone hW 0) (show 0 ≤ 29 by norm_num))
  calc _ ≤ W ^ 30 := s3
    _ = Mk ^ 30 * Z ^ 30 := by rw [hWdef, mul_pow]

end

end Enc8ParamsG

end G

end PaperII.Batch8

#print axioms PaperII.Batch8.G.Enc8ParamsG.totals_crude
