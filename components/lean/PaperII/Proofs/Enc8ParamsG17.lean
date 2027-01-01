/-
Paper II, Appendix A, Part G, `enc:parameters`: the sizes recalled in the proof
(`m_tot, V_max, r' = O(N)`, `𝔡, r^G_0 = O(λ)`, `b_tr = O(Nλ + μ')`), as natural numbers.
-/
import PaperII.Proofs.Enc8ParamsG16

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.multiGoal false

namespace PaperII.Batch8

namespace G

namespace Enc8ParamsG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {B C : ℕ} {x : RedInput} {b : ExtBranch (keyData x C)}

lemma n_le_lin : (keyData x C).n ≤ 2 * x.Ngen + 1 := by
  have hn : (keyData x C).n = 2 * x.I0.n0 + 1 := rfl
  have hNn : x.I0.n0 ≤ x.Ngen := by simp [RedInput.Ngen]
  omega

lemma mHost_le_lin : mHost (keyData x C) (params x) ≤ 2 ^ 17 * (keyData x C).n := by
  have h := Enc8Numbers.mHost_le (keyData x C) (ell x.Ngen) x.Ngen
  exact_mod_cast h

lemma mRet_le_lin : mRet (keyData x C) (params x) ≤ 2 ^ 16 * (keyData x C).n := by
  have h := Enc8Numbers.mRet_le (keyData x C) (ell x.Ngen) x.Ngen
  exact_mod_cast h

lemma dBG_le_lam (hC : 1 ≤ C) : dBG x C ≤ (1 + Nat.clog 2 (C + 2)) * lam x.Ngen := by
  have hD : (keyData x C).D ≤ (C + 2) * ell x.Ngen := Batch7.Proofs.D_le x hC
  have hDG : DG x C = (keyData x C).D := by unfold DG; rfl
  have hl : 2 * ell x.Ngen ≤ 2 ^ lam x.Ngen := Enc8Numbers.two_ell_le
  have hC2 : C + 2 ≤ 2 ^ Nat.clog 2 (C + 2) := Nat.le_pow_clog (by norm_num) _
  have hlam : 1 ≤ lam x.Ngen := Enc8Final.lam_pos x.Ngen
  unfold dBG
  refine Nat.clog_le_of_le_pow ?_
  calc DG x C + 1 ≤ (C + 2) * ell x.Ngen + 1 := by rw [hDG]; omega
    _ ≤ (C + 2) * (2 * ell x.Ngen) := by
        have : 1 ≤ ell x.Ngen := Enc8Final.ell_pos' _
        nlinarith
    _ ≤ 2 ^ Nat.clog 2 (C + 2) * 2 ^ lam x.Ngen := Nat.mul_le_mul hC2 hl
    _ = 2 ^ (Nat.clog 2 (C + 2) + lam x.Ngen) := by rw [pow_add]
    _ ≤ 2 ^ ((1 + Nat.clog 2 (C + 2)) * lam x.Ngen) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have h1 : Nat.clog 2 (C + 2) ≤ Nat.clog 2 (C + 2) * lam x.Ngen :=
          Nat.le_mul_of_pos_right _ (by omega)
        nlinarith

lemma ddG_le_lam : ddG x ≤ 3 * lam x.Ngen := by
  have hl : 2 * ell x.Ngen ≤ 2 ^ lam x.Ngen := Enc8Numbers.two_ell_le
  have hlam : 1 ≤ lam x.Ngen := Enc8Final.lam_pos x.Ngen
  have hBe : (params x).Be = ell x.Ngen ^ 2 := rfl
  have hsq : ell x.Ngen ^ 2 ≤ 2 ^ (2 * lam x.Ngen) := by
    have := Nat.pow_le_pow_left hl 2
    rw [show (2 * ell x.Ngen) ^ 2 = 4 * ell x.Ngen ^ 2 by ring,
      show ((2 : ℕ) ^ lam x.Ngen) ^ 2 = 2 ^ (2 * lam x.Ngen) by rw [← pow_mul, mul_comm]] at this
    omega
  have hlog : Nat.log 2 (params x).Be ≤ 2 * lam x.Ngen := by
    rw [hBe]
    exact (Nat.log_mono_right hsq).trans (by simp [Nat.log_pow])
  unfold ddG Asm.dd
  rw [Nat.div_one]
  omega

lemma r0G_le_lam (hC : 1 ≤ C) : r0G x C ≤ (17 + 5 * Nat.clog 2 (C + 2)) * lam x.Ngen := by
  have h := dBG_le_lam (x := x) (C := C) hC
  have hlam : 1 ≤ lam x.Ngen := Enc8Final.lam_pos x.Ngen
  have h12 : 12 ≤ 12 * lam x.Ngen := Nat.le_mul_of_pos_right _ (by omega)
  unfold r0G
  nlinarith

/-- The width of a ball index. -/
lemma bW_le (hb : b ∈ extBranches (keyData x C) (params x)) (R : ℕ)
    (u : Fin (keyData x C).n) : bW b R u ≤ (2 * lam x.Ngen + 1) * R + 1 := by
  unfold bW
  refine Nat.clog_le_of_le_pow ?_
  have h := Enc8PayloadG.card_ball_le (N := x.Ngen) hb R u
  have h1 : 1 ≤ 2 ^ ((2 * lam x.Ngen + 1) * R) := Nat.one_le_two_pow
  calc (ball (params x) b R u).card + 1 ≤ 2 ^ ((2 * lam x.Ngen + 1) * R) + 1 :=
        Nat.add_le_add_right h 1
    _ ≤ 2 ^ ((2 * lam x.Ngen + 1) * R) + 2 ^ ((2 * lam x.Ngen + 1) * R) :=
        Nat.add_le_add_left h1 _
    _ = 2 ^ ((2 * lam x.Ngen + 1) * R + 1) := by rw [pow_succ]; ring

lemma recPayMax_le_lin (hb : b ∈ extBranches (keyData x C) (params x)) (i : ℕ) :
    recPayMax x C b i ≤ 4 * ((2 * lam x.Ngen + 1) * (3 * 4 ^ i) + 1) := by
  unfold recPayMax
  have : (univ : Finset (Fin (keyData x C).n)).sup (fun u => bW b (3 * 4 ^ i) u) ≤
      (2 * lam x.Ngen + 1) * (3 * 4 ^ i) + 1 :=
    Finset.sup_le fun u _ => bW_le hb _ u
  omega

/-- `B_arr = O(N λ²)`. -/
lemma BarrG_le_lin : BarrG x C ≤ 2 ^ 11 * ((keyData x C).n * (lam x.Ngen * lam x.Ngen)) := by
  set n := (keyData x C).n with hn
  set L := lam x.Ngen with hL
  set P := (params x).Pp (params x).hbar with hP
  set Q := nP (keyData x C) (params x) (params x).hbar with hQ
  have hL1 : 1 ≤ L := Enc8Final.lam_pos x.Ngen
  have hhb := four_pow_hbar_le (x := x)
  have hh := four_pow_h_le (x := x)
  have hQP : Q * P ≤ n := nP_mul_le (x := x) (C := C) (params x).hbar
  have hQn : Q ≤ n := by
    have : Q = (keyData x C).n / P := rfl
    rw [this, hn]; exact Nat.div_le_self _ _
  have hhl := Enc8Final.h_le' x
  have hhbh : (params x).hbar ≤ (params x).h := Nat.div_le_self _ _
  have hlam : (params x).lam = L := rfl
  -- the sum over a range of levels
  have hgen : ∀ k : ℕ, ∑ j ∈ Icc 1 k, (2 * (params x).lam * 4 ^ j + 1) ≤
      4 * L * 4 ^ k + (k + 1) := by
    intro k
    have h1 : ∑ j ∈ Icc 1 k, (2 * (params x).lam * 4 ^ j + 1) ≤
        ∑ j ∈ range (k + 1), (2 * L * 4 ^ j + 1) := by
      rw [hlam]
      refine sum_le_sum_of_subset ?_
      intro j hj
      rw [mem_Icc] at hj; rw [mem_range]; omega
    have h2 : ∑ j ∈ range (k + 1), (2 * L * 4 ^ j + 1) =
        2 * L * (∑ j ∈ range (k + 1), 4 ^ j) + (k + 1) := by
      rw [sum_add_distrib, ← mul_sum]; simp
    have h3 : 2 * L * (∑ j ∈ range (k + 1), 4 ^ j) ≤ 2 * L * (2 * 4 ^ k) :=
      Nat.mul_le_mul_left _ (geom_four k)
    have h4 : 2 * L * (2 * 4 ^ k) = 4 * L * 4 ^ k := by ring
    omega
  have hS1 : ∑ j ∈ Icc 1 (params x).hbar, (2 * (params x).lam * 4 ^ j + 1) ≤ 19 * (L * L) := by
    have h1 := hgen (params x).hbar
    have h2 : 4 * L * 4 ^ (params x).hbar ≤ 4 * L * (4 * L) :=
      Nat.mul_le_mul_left _ hhb
    have h3 : (params x).hbar + 1 ≤ 2 * L + 1 := by omega
    have h4 : 2 * L + 1 ≤ 3 * (L * L) := by nlinarith
    have h5 : 4 * L * (4 * L) = 16 * (L * L) := by ring
    omega
  have hS2 : Q * (∑ j ∈ Icc 1 (params x).h, (2 * (params x).lam * 4 ^ j + 1)) ≤
      515 * (L * L * n) := by
    have h1 := hgen (params x).h
    have h2 : 4 * L * 4 ^ (params x).h ≤ 4 * L * (128 * P) := Nat.mul_le_mul_left _ hh
    have h3 : (params x).h + 1 ≤ 2 * L + 1 := by omega
    have hstep : ∑ j ∈ Icc 1 (params x).h, (2 * (params x).lam * 4 ^ j + 1) ≤
        512 * L * P + (2 * L + 1) := by
      have : 4 * L * (128 * P) = 512 * L * P := by ring
      omega
    calc Q * (∑ j ∈ Icc 1 (params x).h, (2 * (params x).lam * 4 ^ j + 1))
        ≤ Q * (512 * L * P + (2 * L + 1)) := Nat.mul_le_mul_left _ hstep
      _ = 512 * L * (Q * P) + Q * (2 * L + 1) := by ring
      _ ≤ 512 * L * n + n * (2 * L + 1) := by
          have := Nat.mul_le_mul_left (512 * L) hQP
          have := Nat.mul_le_mul_right (2 * L + 1) hQn
          omega
      _ ≤ 515 * (L * L * n) := by
          have hA : L * n ≤ L * L * n := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
          have hB : n ≤ L * L * n := Nat.le_mul_of_pos_left _ (by positivity)
          calc 512 * L * n + n * (2 * L + 1) = 514 * (L * n) + n := by ring
            _ ≤ 514 * (L * L * n) + L * L * n := by
                exact Nat.add_le_add (Nat.mul_le_mul_left _ hA) hB
            _ = 515 * (L * L * n) := by ring
  have hBarr : BarrG x C = 2 * n * (∑ j ∈ Icc 1 (params x).hbar, (2 * (params x).lam * 4 ^ j + 1)) +
      2 * Q * (∑ j ∈ Icc 1 (params x).h, (2 * (params x).lam * 4 ^ j + 1)) := rfl
  rw [hBarr]
  have e1 : 2 * n * (∑ j ∈ Icc 1 (params x).hbar, (2 * (params x).lam * 4 ^ j + 1)) ≤
      2 * n * (19 * (L * L)) := Nat.mul_le_mul_left _ hS1
  have e2 : 2 * Q * (∑ j ∈ Icc 1 (params x).h, (2 * (params x).lam * 4 ^ j + 1)) ≤
      2 * (515 * (L * L * n)) := by
    have : 2 * Q * (∑ j ∈ Icc 1 (params x).h, (2 * (params x).lam * 4 ^ j + 1)) =
        2 * (Q * (∑ j ∈ Icc 1 (params x).h, (2 * (params x).lam * 4 ^ j + 1))) := by ring
    rw [this]
    exact Nat.mul_le_mul_left _ hS2
  nlinarith [e1, e2]

/-! ### The sizes of the proof, in one constant -/

/-- **The sizes recalled in the proof of `enc:parameters`**. -/
theorem sizes (B C : ℕ) (hC : 1 ≤ C) : ∃ A : ℕ, 1 ≤ A ∧ ∀ x : RedInput, x.Hyp B C →
    (keyData x C).n ≤ A * (x.Ngen + 1) ∧
    (keyData x C).r' ≤ A * (x.Ngen + 1) ∧
    mRet (keyData x C) (params x) ≤ A * (x.Ngen + 1) ∧
    mHost (keyData x C) (params x) ≤ A * (x.Ngen + 1) ∧
    mTot (keyData x C) (params x) ≤ A * (x.Ngen + 1) ∧
    Vmax (keyData x C) (params x) ≤ A * (x.Ngen + 1) ∧
    Mtr (keyData x C) (params x) ≤ A * (x.Ngen + 1) ∧
    dBG x C ≤ A * lam x.Ngen ∧ ddG x ≤ A * lam x.Ngen ∧ r0G x C ≤ A * lam x.Ngen ∧
    lamNu (keyData x C) (params x) ≤ A * lam x.Ngen ∧
    ∀ b ∈ extBranches (keyData x C) (params x),
      Hb (P := params x) b ≤ A * ((x.Ngen + 1) * lam x.Ngen) ∧
      nrw (P := params x) b ≤ A * ((x.Ngen + 1) * lam x.Ngen) := by
  obtain ⟨A0, hA0⟩ := Enc8Final.basic_A B C hC
  refine ⟨1048576 * (A0 + 1) + 17 + 5 * Nat.clog 2 (C + 2), by omega, ?_⟩
  intro x hx
  set A := 1048576 * (A0 + 1) + 17 + 5 * Nat.clog 2 (C + 2) with hA
  set N := x.Ngen with hN
  set L := lam x.Ngen with hLd
  have hL1 : 1 ≤ L := Enc8Final.lam_pos x.Ngen
  obtain ⟨hH, hM, hW⟩ := hA0 x hx
  have hn1 : 1 ≤ (keyData x C).n := nT_pos x C
  have hn := n_le_lin (x := x) (C := C)
  have hMtr : Mtr (keyData x C) (params x) =
      3 * (mRet (keyData x C) (params x) + (keyData x C).r') + (keyData x C).n - 1 := rfl
  have hr' : (keyData x C).r' ≤ Mtr (keyData x C) (params x) := by omega
  have hmRet : mRet (keyData x C) (params x) ≤ Mtr (keyData x C) (params x) := by omega
  have hmHost := mHost_le_lin (x := x) (C := C)
  have h17 : (2 : ℕ) ^ 17 = 131072 := by norm_num
  rw [h17] at hmHost
  have hmTot : mTot (keyData x C) (params x) =
      (keyData x C).n + 2 * (keyData x C).r' + mHost (keyData x C) (params x) := rfl
  have hVmax : Vmax (keyData x C) (params x) =
      (keyData x C).n + 2 * (mRet (keyData x C) (params x) + (keyData x C).r') := rfl
  -- the linear sizes: everything is at most `(4A0 + 2^19)(N+1)`
  have hbase : ∀ k : ℕ, k ≤ 1048576 * (A0 + 1) → k * (N + 1) ≤ A * (N + 1) := fun k hk =>
    Nat.mul_le_mul_right _ (by omega)
  have hMA : Mtr (keyData x C) (params x) ≤ A * (N + 1) :=
    le_trans hM (hbase A0 (by omega))
  have hnA : (keyData x C).n ≤ A * (N + 1) :=
    le_trans (by omega : (keyData x C).n ≤ 3 * (N + 1)) (hbase 3 (by omega))
  have hmHostA : mHost (keyData x C) (params x) ≤ 393216 * (N + 1) := by
    have : 131072 * (keyData x C).n ≤ 131072 * (2 * N + 1) := Nat.mul_le_mul_left _ hn
    omega
  have hmHostA' : mHost (keyData x C) (params x) ≤ A * (N + 1) :=
    le_trans hmHostA (hbase 393216 (by omega))
  have hmTotA : mTot (keyData x C) (params x) ≤ A * (N + 1) := by
    have h1 : (393216 + 2 * A0 + 3) * (N + 1) ≤ A * (N + 1) := hbase _ (by omega)
    have h2 : (393216 + 2 * A0 + 3) * (N + 1) =
        393216 * (N + 1) + 2 * (A0 * (N + 1)) + 3 * (N + 1) := by ring
    have h3 : A0 * (N + 1) ≤ A * (N + 1) := hbase A0 (by omega)
    refine le_trans ?_ h1
    rw [h2, hmTot]
    have h4 : (keyData x C).r' ≤ A0 * (N + 1) := le_trans hr' (hM : _ ≤ A0 * (N + 1))
    have h5 : (keyData x C).n ≤ 3 * (N + 1) := by omega
    omega
  have hVmaxA : Vmax (keyData x C) (params x) ≤ A * (N + 1) := by
    have h1 : (4 * A0 + 3) * (N + 1) ≤ A * (N + 1) := hbase _ (by omega)
    have h2 : (4 * A0 + 3) * (N + 1) = 4 * (A0 * (N + 1)) + 3 * (N + 1) := by ring
    refine le_trans ?_ h1
    rw [h2, hVmax]
    have h4 : mRet (keyData x C) (params x) + (keyData x C).r' ≤ 2 * (A0 * (N + 1)) := by
      have e1 : Mtr (keyData x C) (params x) ≤ A0 * (N + 1) := hM
      have := le_trans hr' e1
      have := le_trans hmRet e1
      omega
    have h5 : (keyData x C).n ≤ 3 * (N + 1) := by omega
    omega
  have hdB := dBG_le_lam (x := x) (C := C) hC
  have hdd := ddG_le_lam (x := x)
  have hr0 := r0G_le_lam (x := x) (C := C) hC
  have hlamNu := Enc8Final.lamNu_le (x := x) (C := C) hW
  refine ⟨hnA, le_trans hr' hMA, le_trans hmRet hMA, hmHostA', hmTotA, hVmaxA, hMA, ?_, ?_, ?_,
    ?_, ?_⟩
  · exact hdB.trans (Nat.mul_le_mul_right _ (by omega))
  · exact hdd.trans (Nat.mul_le_mul_right _ (by omega))
  · exact hr0.trans (Nat.mul_le_mul_right _ (by omega))
  · refine hlamNu.trans ?_
    have h1 : A0 ≤ A0 * L := Nat.le_mul_of_pos_right _ (by omega)
    have h2 : (A0 + 1) * L ≤ A * L := Nat.mul_le_mul_right _ (by omega)
    have h3 : (A0 + 1) * L = A0 * L + L := by ring
    omega
  · intro b hb
    set M := (N + 1) * L with hMdef
    have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hNM : N ≤ M := by
      have : N * 1 ≤ (N + 1) * L := Nat.mul_le_mul (by omega) hL1
      simpa using this
    have hks := Enc8Final.kstar_mul_clog (x := x) (C := C) hb
    have hHbe : Hb (P := params x) b =
        Hrec (keyData x C) (params x) + (params x).kstar * Nat.clog 2 (M0 (params x) b + 1) := rfl
    have hbaseM : ∀ k : ℕ, k ≤ 1048576 * (A0 + 1) → k * M ≤ A * M := fun k hk =>
      Nat.mul_le_mul_right _ (by omega)
    have hHb1 : Hb (P := params x) b ≤ A0 * M + 16 * N := by rw [hHbe]; omega
    have h16 : 16 * N ≤ 16 * M := by omega
    have hsum : (A0 + 16) * M = A0 * M + 16 * M := by ring
    have hA16 : (A0 + 16) * M ≤ A * M := hbaseM _ (by omega)
    have hHbA : Hb (P := params x) b ≤ A * M := by omega
    refine ⟨hHbA, ?_⟩
    have hnrw : nrw (P := params x) b ≤ 3 * (Hb (P := params x) b + 2) := by
      unfold nrw; split_ifs <;> omega
    have hsum2 : (3 * A0 + 54) * M = 3 * (A0 * M) + 54 * M := by ring
    have hA54 : (3 * A0 + 54) * M ≤ A * M := hbaseM _ (by omega)
    omega

end

end Enc8ParamsG

end G

end PaperII.Batch8
