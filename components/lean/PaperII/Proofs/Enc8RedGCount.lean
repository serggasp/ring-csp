/-
Paper II, Appendix A, proof of `enc:reduction` (Part G): the number of pairs of the main case of
`redG` (`(R1)`, `pairs_main_real`) and the bounds on `K = max(1, max_𝔟 K_G)` (`KGmax_real`).
-/
import PaperII.Proofs.Enc8RedGLen
import PaperII.Proofs.Enc8RedGScope
import PaperII.Proofs.Enc8FinalSum
import PaperII.Proofs.Enc8Strip

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.multiGoal false

namespace PaperII.Batch8.G.Enc8RedG

open Finset PaperII PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7.RedF
  PaperII.Batch8.G.RedG

open Classical

noncomputable section

variable {B C : ℕ} {x : RedInput}

/-! ### `H_ext` -/

/-- The exponent of `(R1)`: `N/log₂(N+2) + N^{1/2} λ log₂(N+μ'+2) + 1`. -/
abbrev F1G (x : RedInput) : ℝ := (x.Ngen : ℝ) / Real.logb 2 (x.Ngen + 2) +
  Real.sqrt x.Ngen * x.lamR * Real.logb 2 ((x.Ngen : ℝ) + x.μ' + 2) + 1

lemma logbN2_le_ell : Real.logb 2 ((x.Ngen : ℝ) + 2) ≤ (ell x.Ngen : ℝ) := by
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
  exact_mod_cast (Nat.le_pow_clog (by norm_num) (x.Ngen + 2))

lemma one_le_logbN2 : (1 : ℝ) ≤ Real.logb 2 ((x.Ngen : ℝ) + 2) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]; simp

lemma N_div_ell_le_u : (x.Ngen : ℝ) / ell x.Ngen ≤ (x.Ngen : ℝ) / Real.logb 2 (x.Ngen + 2) :=
  div_le_div_of_nonneg_left (by positivity) (by linarith [one_le_logbN2 (x := x)]) logbN2_le_ell

lemma LG_le_S (hN : 1 ≤ x.Ngen) :
    Real.logb 2 ((x.Ngen : ℝ) + x.μ' + 2) ≤
      Real.sqrt x.Ngen * x.lamR * Real.logb 2 ((x.Ngen : ℝ) + x.μ' + 2) := by
  have hL := Enc8ParamsG.LG_ge_one (x := x) x.μ'
  have hs : (1 : ℝ) ≤ Real.sqrt x.Ngen := by rw [Real.one_le_sqrt]; exact_mod_cast hN
  have hl : (1 : ℝ) ≤ x.lamR := by exact_mod_cast Enc8ParamsG.lam_pos' x.Ngen
  have : 1 ≤ Real.sqrt x.Ngen * x.lamR := by nlinarith
  nlinarith

lemma F1G_parts (hN : 1 ≤ x.Ngen) :
    0 ≤ (x.Ngen : ℝ) / Real.logb 2 (x.Ngen + 2) ∧
    1 ≤ Real.logb 2 ((x.Ngen : ℝ) + x.μ' + 2) ∧
    Real.logb 2 ((x.Ngen : ℝ) + x.μ' + 2) ≤
      Real.sqrt x.Ngen * x.lamR * Real.logb 2 ((x.Ngen : ℝ) + x.μ' + 2) :=
  ⟨by have := one_le_logbN2 (x := x); positivity, Enc8ParamsG.LG_ge_one (x := x) x.μ', LG_le_S hN⟩

/-- **`H_ext = O(N/log N + log(N + μ'))`** for the standard parameters. -/
lemma hext_real (hC : 1 ≤ C) (hN : 1 ≤ x.Ngen) :
    Hext (keyData x C) (params x) ≤ 9 * (C + 4) * ((x.Ngen : ℝ) / Real.logb 2 (x.Ngen + 2)) +
      3 * Real.logb 2 ((x.Ngen : ℝ) + x.μ' + 2) + 6 := by
  set ℓ : ℝ := ((ell x.Ngen : ℕ) : ℝ) with hℓ
  set n : ℕ := (keyData x C).n with hn
  have hnN : n = 2 * x.I0.n0 + 1 := rfl
  have hn0 : x.I0.n0 ≤ x.Ngen := by unfold RedInput.Ngen; omega
  have hℓ1 : (1 : ℝ) ≤ ℓ := by rw [hℓ]; exact_mod_cast Enc8Final.ell_pos' x.Ngen
  have h2l : x.Ngen + 2 ≤ 2 ^ ell x.Ngen := Nat.le_pow_clog (by norm_num) _
  have hn1 : (1 : ℝ) ≤ n := by rw [hnN]; push_cast; linarith [(Nat.cast_nonneg x.I0.n0 : (0:ℝ) ≤ _)]
  have hnR : (n : ℝ) ≤ 3 * x.Ngen := by
    have : n ≤ 3 * x.Ngen := by omega
    exact_mod_cast this
  -- logarithms of `n` and `n + 1`
  have hlog : Real.logb 2 ((n : ℝ) + 1) ≤ ℓ + 1 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_add (by norm_num),
      Real.rpow_one, hℓ, Real.rpow_natCast]
    have : n + 1 ≤ 2 ^ ell x.Ngen * 2 := by omega
    exact_mod_cast this
  have hlogn : Real.logb 2 n ≤ ℓ + 1 :=
    (Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)).trans hlog
  have hlog0 : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) hn1
  have hD : ((keyData x C).D : ℝ) ≤ (C + 2) * ℓ := by
    rw [hℓ]; exact_mod_cast Batch7.Proofs.D_le (x := x) hC
  have hPh : ℓ ^ 2 ≤ ((params x).Pp (params x).h : ℕ) := by
    rw [hℓ]; exact_mod_cast Enc8Strip.PStd_hStd (ell x.Ngen)
  have hΔ : ((params x).Δs : ℝ) = ℓ ^ 2 := by rw [hℓ]; show ((ell x.Ngen ^ 2 : ℕ) : ℝ) = _; push_cast; ring
  have hℓ2 : (0 : ℝ) < ℓ ^ 2 := by positivity
  have hX : 2 * (n : ℝ) / ((params x).Δs : ℝ) + (n : ℝ) / ((params x).Pp (params x).h : ℝ) ≤
      3 * n / ℓ ^ 2 := by
    rw [hΔ]
    have : (n : ℝ) / ((params x).Pp (params x).h : ℝ) ≤ n / ℓ ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) hℓ2 hPh
    have e2 : 3 * (n : ℝ) / ℓ ^ 2 = 2 * n / ℓ ^ 2 + n / ℓ ^ 2 := by ring
    linarith
  have hS : 0 ≤ Real.logb 2 n + (keyData x C).D := by positivity
  have hmain : (2 * (n : ℝ) / ((params x).Δs : ℝ) + (n : ℝ) / ((params x).Pp (params x).h : ℝ)) *
      (Real.logb 2 n + (keyData x C).D) ≤ 9 * (C + 4) * ((x.Ngen : ℝ) / ℓ) := by
    have hC0 : (0 : ℝ) ≤ C := by positivity
    calc _ ≤ 3 * n / ℓ ^ 2 * ((C + 4) * ℓ) :=
          mul_le_mul hX (by nlinarith) hS (by positivity)
      _ = 3 * (C + 4) * (n / ℓ) := by field_simp
      _ ≤ 3 * (C + 4) * (3 * x.Ngen / ℓ) := by gcongr
      _ = 9 * (C + 4) * ((x.Ngen : ℝ) / ℓ) := by ring
  have hu : (x.Ngen : ℝ) / ℓ ≤ (x.Ngen : ℝ) / Real.logb 2 (x.Ngen + 2) := N_div_ell_le_u
  have hlg : ℓ ≤ Real.logb 2 ((x.Ngen : ℝ) + x.μ' + 2) + 1 := Enc8ParamsG.ell_le_LG x.μ'
  unfold Hext
  rw [← hn]
  have hC0 : (0 : ℝ) ≤ 9 * (C + 4) := by positivity
  have := mul_le_mul_of_nonneg_left hu hC0
  push_cast at hlog
  nlinarith

/-! ### The length of the pairs of the main case -/

lemma length_coe_range (n : ℕ) : ((List.range n : List ℕ) : List ℤ).length = n := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ] at ih ⊢; try omega

lemma pairsG_length (b : ExtBranch (keyData x C)) (F : ℕ) :
    (pairsG x C b F).length = 2 * (((numsG x C b x.μ').EG + (numsG x C b x.μ').Ymax + 1) *
      (outerSetG x C b).card) := by
  unfold pairsG
  simp only [List.length_flatMap, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_map, Finset.length_toList, List.map_const', List.sum_replicate, smul_eq_mul]
  rw [length_coe_range]
  ring

lemma length_pairs_gen {β : Type*} (s : Finset β) (H : β → ℕ) (m K : ℕ)
    (P : β → ℕ → List (Word × ℚ)) (len : β → ℕ) (hP : ∀ b F, (P b F).length = len b) :
    (GenOut.pairs ⟨K, s.toList.map fun b => (H b, (List.range m).map fun F => (F, P b F))⟩).length =
      ∑ b ∈ s, m * len b := by
  unfold GenOut.pairs
  rw [List.length_flatMap, List.map_map, Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun b _ => ?_
  show (((List.range m).map fun F => (F, P b F)).flatMap Prod.snd).length = m * len b
  simp [List.length_flatMap, Function.comp_def, hP, mul_comm]

lemma length_pairs_main (K m : ℕ) :
    (GenOut.pairs ⟨K, (extBranches (keyData x C) (params x)).toList.map fun b =>
      ((numsG x C b x.μ').H', (List.range m).map fun F => (F, pairsG x C b F))⟩).length =
    ∑ b ∈ extBranches (keyData x C) (params x),
      m * (2 * (((numsG x C b x.μ').EG + (numsG x C b x.μ').Ymax + 1) * (outerSetG x C b).card)) :=
  length_pairs_gen _ _ m K (fun b F => pairsG x C b F) _ (fun b F => pairsG_length b F)

/-! ### The real bound -/

lemma nat_le_two_rpow' (K : ℕ) : (K : ℝ) ≤ (2 : ℝ) ^ (K : ℝ) := by
  rw [Real.rpow_natCast]; exact_mod_cast Nat.lt_two_pow_self.le

/-- `G^a = 2^{a log₂ G}` for `G = N + μ' + 2`. -/
lemma G_rpow (a : ℕ) : (((x.Ngen : ℝ) + x.μ' + 2)) ^ a =
    (2 : ℝ) ^ ((a : ℝ) * Real.logb 2 ((x.Ngen : ℝ) + x.μ' + 2)) := by
  rw [mul_comm, Real.rpow_mul_natCast (by norm_num),
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]

lemma ar_cases {c cT ct EG Y q N l μ G : ℝ} (hc : 0 < c) (hct : ct ≤ cT) (hct0 : 0 ≤ ct)
    (hEG : EG ≤ c * (ct + 1) * (N * l ^ 2 + l * μ + 1)) (hY : Y ≤ q) (hq : q ≤ c * (N * l + μ + 1))
    (hN0 : 0 ≤ N) (hl0 : 0 ≤ l) (hμ0 : 0 ≤ μ) (hN : N ≤ G) (hl : l ≤ G) (hμ : μ ≤ G)
    (hG : 1 ≤ G) : 2 * (EG + Y + 1) ≤ 2 * (3 * c * (cT + 1) + 3 * c + 1) * G ^ 3 := by
  have hG0 : 0 ≤ G := by linarith
  have a3 : G * G ≤ G ^ 3 := by nlinarith
  have a4 : (1 : ℝ) ≤ G ^ 3 := one_le_pow₀ hG
  have a6 : G ≤ G ^ 3 := by nlinarith
  have t1 : N * l ^ 2 + l * μ + 1 ≤ 3 * G ^ 3 := by
    have : l ^ 2 ≤ G ^ 2 := by gcongr
    have a1 : N * l ^ 2 ≤ G * G ^ 2 := mul_le_mul hN this (by positivity) hG0
    have a2 : l * μ ≤ G * G := mul_le_mul hl hμ hμ0 hG0
    have e : G * G ^ 2 = G ^ 3 := by ring
    linarith
  have t2 : N * l + μ + 1 ≤ 3 * G ^ 3 := by
    have a1 : N * l ≤ G * G := mul_le_mul hN hl hl0 hG0
    linarith
  have h1 : EG ≤ c * (cT + 1) * (3 * G ^ 3) := by
    refine hEG.trans ?_
    have : c * (ct + 1) ≤ c * (cT + 1) := by gcongr
    have hp : 0 ≤ N * l ^ 2 + l * μ + 1 := by positivity
    calc c * (ct + 1) * (N * l ^ 2 + l * μ + 1) ≤ c * (cT + 1) * (N * l ^ 2 + l * μ + 1) :=
          mul_le_mul_of_nonneg_right this hp
      _ ≤ _ := mul_le_mul_of_nonneg_left t1 (by nlinarith)
  have h2 : Y ≤ c * (3 * G ^ 3) := hY.trans (hq.trans (mul_le_mul_of_nonneg_left t2 hc.le))
  nlinarith

/-- The classes, cases and the factor `G^5`: `(D V_max + 1) · 2(E_G + Y_max + 1) ≤ K G^5`. -/
theorem classes_cases (B C : ℕ) (hC : 1 ≤ C) : ∃ K : ℕ, ∀ x : RedInput, x.Hyp B C →
    ∀ b ∈ extBranches (keyData x C) (params x),
      (((keyData x C).D * Vmax (keyData x C) (params x) + 1 : ℕ) : ℝ) *
        (2 * (((numsG x C b x.μ').EG + (numsG x C b x.μ').Ymax + 1 : ℕ) : ℝ)) ≤
        (K : ℝ) * ((x.Ngen : ℝ) + x.μ' + 2) ^ 5 := by
  obtain ⟨c, hc0, hc⟩ := Enc8ParamsG.orders_gen B C hC
  obtain ⟨cT, hcT⟩ := Enc8ParamsG.ctrG_le B C hC
  obtain ⟨β, hβ⟩ : ∃ β, β = (max B 2) ^ 2 := ⟨_, rfl⟩
  obtain ⟨K2, hK2⟩ : ∃ K2 : ℕ, K2 = (C + 2) * (2 ^ 18 + 6 * β + 3) + 1 := ⟨_, rfl⟩
  set K1 : ℝ := 3 * c * (cT + 1) + 3 * c + 1
  refine ⟨K2 * ⌈2 * K1⌉₊, fun x hx b hb => ?_⟩
  set G : ℝ := (x.Ngen : ℝ) + x.μ' + 2 with hG
  have hG2 : (2 : ℝ) ≤ G := by
    rw [hG]; linarith [(Nat.cast_nonneg x.Ngen : (0:ℝ) ≤ _), (Nat.cast_nonneg x.μ' : (0:ℝ) ≤ _)]
  -- the classes
  have hm : (((keyData x C).D * Vmax (keyData x C) (params x) + 1 : ℕ) : ℝ) ≤ K2 * G ^ 2 := by
    have hD := Batch7.Proofs.D_le (x := x) hC
    have hell : ell x.Ngen ≤ x.Ngen + 2 := by
      have h5 : 2 * ell x.Ngen ≤ 2 ^ ell x.Ngen := Enc8Numbers.two_mul_le_two_pow _
      have := two_pow_ell (x := x)
      have hq := Qp_ge (x := x)
      -- `2^ℓ < 2(N + 2)`
      have h1 : 1 ≤ ell x.Ngen := Enc8Final.ell_pos' _
      have h2 : 2 ^ (ell x.Ngen).pred < x.Ngen + 2 := by
        show 2 ^ (Nat.clog 2 (x.Ngen + 2)).pred < x.Ngen + 2
        exact Nat.pow_pred_clog_lt_self 2 (by omega)
      have h3 : 2 ^ ell x.Ngen = 2 * 2 ^ (ell x.Ngen).pred := by
        have e : ell x.Ngen = (ell x.Ngen).pred + 1 := (Nat.succ_pred_eq_of_pos h1).symm
        conv_lhs => rw [e]
        rw [pow_succ]; ring
      omega
    have hV : Vmax (keyData x C) (params x) ≤ (2 ^ 18 + 6 * β + 3) * (x.Ngen + 1) := by
      have h1 := Enc8ParamsG.mRet_le_lin (x := x) (C := C)
      have h2 := Enc8PayloadG.r'_le_N (C := C) hx
      have h3 := Enc8ParamsG.n_le_lin (x := x) (C := C)
      rw [← hβ] at h2
      unfold Vmax
      nlinarith
    have hDV : (keyData x C).D * Vmax (keyData x C) (params x) + 1 ≤
        K2 * (x.Ngen + x.μ' + 2) ^ 2 := by
      have a1 : (keyData x C).D ≤ (C + 2) * (x.Ngen + x.μ' + 2) :=
        hD.trans (Nat.mul_le_mul_left _ (by
          show ell x.Ngen ≤ _; omega))
      have a2 : Vmax (keyData x C) (params x) ≤ (2 ^ 18 + 6 * β + 3) * (x.Ngen + x.μ' + 2) :=
        hV.trans (Nat.mul_le_mul_left _ (by omega))
      have a3 : 1 ≤ (x.Ngen + x.μ' + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
      calc (keyData x C).D * Vmax (keyData x C) (params x) + 1
          ≤ ((C + 2) * (x.Ngen + x.μ' + 2)) * ((2 ^ 18 + 6 * β + 3) * (x.Ngen + x.μ' + 2)) + 1 :=
            by gcongr
        _ = (C + 2) * (2 ^ 18 + 6 * β + 3) * (x.Ngen + x.μ' + 2) ^ 2 + 1 := by ring
        _ ≤ K2 * (x.Ngen + x.μ' + 2) ^ 2 := by
            rw [hK2]
            generalize (x.Ngen + x.μ' + 2) ^ 2 = Y at a3 ⊢
            generalize (C + 2) * (2 ^ 18 + 6 * β + 3) = X
            rw [add_mul, one_mul]; omega
    have : ((K2 * (x.Ngen + x.μ' + 2) ^ 2 : ℕ) : ℝ) = K2 * G ^ 2 := by rw [hG]; push_cast; ring
    rw [← this]; exact_mod_cast hDV
  -- the cases
  have hE : (2 * (((numsG x C b x.μ').EG + (numsG x C b x.μ').Ymax + 1 : ℕ) : ℝ)) ≤
      2 * K1 * G ^ 3 := by
    obtain ⟨hEG, -, hq⟩ := hc x hx (ctrG x C) x.μ' b hb
    have hY := (Enc8ParamsG.nums_le (x := x) (C := C) (ctrG x C) x.μ' b).2.2.2.2.1
    have hct : (ctrG x C : ℝ) ≤ cT := by exact_mod_cast (hcT x hx).1
    have hlN : lam x.Ngen ≤ x.Ngen + x.μ' + 2 := by
      have := lam_le_Qp (x := x)
      have h7 : ell x.Ngen ≤ x.Ngen + 2 := by
        have h1 : 1 ≤ ell x.Ngen := Enc8Final.ell_pos' _
        have h2 : 2 ^ (ell x.Ngen).pred < x.Ngen + 2 := by
          show 2 ^ (Nat.clog 2 (x.Ngen + 2)).pred < x.Ngen + 2
          exact Nat.pow_pred_clog_lt_self 2 (by omega)
        have h3 : 2 ^ ell x.Ngen = 2 * 2 ^ (ell x.Ngen).pred := by
          have e : ell x.Ngen = (ell x.Ngen).pred + 1 := (Nat.succ_pred_eq_of_pos h1).symm
          conv_lhs => rw [e]
          rw [pow_succ]; ring
        have h5 : 2 * ell x.Ngen ≤ 2 ^ ell x.Ngen := Enc8Numbers.two_mul_le_two_pow _
        omega
      have := Enc8ParamsG.lam_le_ell x.Ngen
      omega
    have hl : (lam x.Ngen : ℝ) ≤ G := by rw [hG]; exact_mod_cast hlN
    have hN : (x.Ngen : ℝ) ≤ G := by rw [hG]; linarith [(Nat.cast_nonneg x.μ' : (0:ℝ) ≤ _)]
    have hμ : (x.μ' : ℝ) ≤ G := by rw [hG]; linarith [(Nat.cast_nonneg x.Ngen : (0:ℝ) ≤ _)]
    have hYq : ((numsG x C b x.μ').Ymax : ℝ) ≤ (numsG x C b x.μ').qmax := by exact_mod_cast hY
    have := ar_cases hc0 hct (by positivity) hEG hYq hq (by positivity) (by positivity)
      (by positivity) hN hl hμ (by linarith)
    push_cast
    exact this
  -- combine
  have hK1 : 2 * K1 ≤ (⌈2 * K1⌉₊ : ℝ) := Nat.le_ceil _
  have hG3 : (0 : ℝ) ≤ G ^ 3 := by positivity
  calc _ ≤ (K2 * G ^ 2) * (2 * K1 * G ^ 3) := mul_le_mul hm hE (by positivity) (by positivity)
    _ ≤ (K2 * G ^ 2) * ((⌈2 * K1⌉₊ : ℝ) * G ^ 3) := by gcongr
    _ = _ := by push_cast; ring

/-- **`(R1)` for the main case** of `redG`, from the bound `c_P` on the outer indices. -/
theorem pairs_main_real (B C : ℕ) (hC : 1 ≤ C) {cP : ℝ} (hcP : 0 < cP) : ∃ c : ℝ, 0 < c ∧
    ∀ x : RedInput, x.Hyp B C → 1 ≤ x.Ngen →
      (∀ b ∈ extBranches (keyData x C) (params x), ((outerSetG x C b).card : ℝ) ≤
        (2 : ℝ) ^ (cP * ((x.Ngen : ℝ) / ell x.Ngen + Real.sqrt x.Ngen * x.lamR *
          Real.logb 2 ((x.Ngen : ℝ) + x.μ' + 2) + 1))) →
      ((GenOut.pairs ⟨KGmax x C, (extBranches (keyData x C) (params x)).toList.map fun b =>
        ((numsG x C b x.μ').H', (List.range ((keyData x C).D * Vmax (keyData x C) (params x) + 1)).map
          fun F => (F, pairsG x C b F))⟩).length : ℝ) ≤ (2 : ℝ) ^ (c * F1G x) := by
  obtain ⟨K, hK⟩ := classes_cases B C hC
  refine ⟨9 * (C + 4) + 9 + K + 5 + cP, by positivity, fun x hx hN hcard => ?_⟩
  rw [length_pairs_main]
  set u := (x.Ngen : ℝ) / Real.logb 2 (x.Ngen + 2)
  set L := Real.logb 2 ((x.Ngen : ℝ) + x.μ' + 2)
  set S := Real.sqrt x.Ngen * x.lamR * L
  obtain ⟨hu0, hL1, hLS⟩ := F1G_parts (x := x) hN
  set O := (2 : ℝ) ^ (cP * ((x.Ngen : ℝ) / ell x.Ngen + S + 1))
  set m := (keyData x C).D * Vmax (keyData x C) (params x) + 1
  -- every branch
  have hb : ∀ b ∈ extBranches (keyData x C) (params x),
      ((m * (2 * (((numsG x C b x.μ').EG + (numsG x C b x.μ').Ymax + 1) *
        (outerSetG x C b).card)) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((K : ℝ) + 5 * L) * O := by
    intro b hb
    have h1 := hK x hx b hb
    have h2 := hcard b hb
    have e : ((m * (2 * (((numsG x C b x.μ').EG + (numsG x C b x.μ').Ymax + 1) *
        (outerSetG x C b).card)) : ℕ) : ℝ) = ((m : ℕ) : ℝ) *
        (2 * (((numsG x C b x.μ').EG + (numsG x C b x.μ').Ymax + 1 : ℕ) : ℝ)) *
        ((outerSetG x C b).card : ℝ) := by push_cast; ring
    rw [e]
    have h3 : (K : ℝ) * ((x.Ngen : ℝ) + x.μ' + 2) ^ 5 ≤ (2 : ℝ) ^ ((K : ℝ) + 5 * L) := by
      have e5 := G_rpow (x := x) 5
      push_cast at e5
      rw [Real.rpow_add (by norm_num), e5]
      exact mul_le_mul_of_nonneg_right (nat_le_two_rpow' K) (by positivity)
    calc _ ≤ ((K : ℝ) * ((x.Ngen : ℝ) + x.μ' + 2) ^ 5) * O :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
  have hsum := Finset.sum_le_card_nsmul _ _ _ hb
  rw [nsmul_eq_mul] at hsum
  have hext := Enc8Strip.card_ext_le_Hext (keyData x C) (params x) (Enc8Final.params_pos hN)
  have hH := hext_real (x := x) hC hN
  push_cast at hsum ⊢
  refine hsum.trans ?_
  calc ((extBranches (keyData x C) (params x)).card : ℝ) * ((2 : ℝ) ^ ((K : ℝ) + 5 * L) * O)
      ≤ (2 : ℝ) ^ (9 * (C + 4) * u + 3 * L + 6) * ((2 : ℝ) ^ ((K : ℝ) + 5 * L) * O) := by
        gcongr
        exact hext.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hH)
    _ = (2 : ℝ) ^ (9 * (C + 4) * u + 3 * L + 6 + ((K : ℝ) + 5 * L) +
          cP * ((x.Ngen : ℝ) / ell x.Ngen + S + 1)) := by
        show (2 : ℝ) ^ (9 * (C + 4) * u + 3 * L + 6) *
            ((2 : ℝ) ^ ((K : ℝ) + 5 * L) * (2 : ℝ) ^ (cP * ((x.Ngen : ℝ) / ell x.Ngen + S + 1)))
            = _
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1
        ring
    _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hNl := N_div_ell_le_u (x := x)
        have hC0 : (0 : ℝ) ≤ C := by positivity
        have hK0 : (0 : ℝ) ≤ K := by positivity
        have hS0 : 0 ≤ S := by linarith
        show _ ≤ (9 * (C + 4) + 9 + K + 5 + cP) * (u + S + 1)
        have e1 : 9 * (C + 4) * u ≤ 9 * (C + 4) * (u + S + 1) := by nlinarith
        have e2 : (K : ℝ) ≤ (K : ℝ) * (u + S + 1) := by nlinarith
        have e3 : cP * ((x.Ngen : ℝ) / ell x.Ngen + S + 1) ≤ cP * (u + S + 1) := by
          have : (x.Ngen : ℝ) / ell x.Ngen + S + 1 ≤ u + S + 1 := by linarith
          exact mul_le_mul_of_nonneg_left this hcP.le
        have e4 : (9 : ℝ) * (u + S + 1) + 5 * (u + S + 1) = 14 * u + 14 * S + 14 := by ring
        nlinarith [hLS, hS0, hu0]

/-! ### `K` -/

/-- **`K = O(Nλ² + λμ')`**, and `K ≥ 1`. -/
theorem KGmax_real (B C : ℕ) (hC : 1 ≤ C) : ∃ c : ℝ, 1 ≤ c ∧ ∀ x : RedInput, x.Hyp B C →
    (KGmax x C : ℝ) ≤ c * ((x.Ngen : ℝ) * (x.lamR : ℝ) ^ 2 + (x.lamR : ℝ) * x.μ' + 1) := by
  obtain ⟨c, hc0, hc⟩ := Enc8ParamsG.orders_gen B C hC
  obtain ⟨cT, hcT⟩ := Enc8ParamsG.ctrG_le B C hC
  refine ⟨c * (cT + 1) + 1, by nlinarith [(Nat.cast_nonneg cT : (0:ℝ) ≤ cT)], fun x hx => ?_⟩
  have hp : (1 : ℝ) ≤ (x.Ngen : ℝ) * (x.lamR : ℝ) ^ 2 + (x.lamR : ℝ) * x.μ' + 1 := by
    have : (0 : ℝ) ≤ (x.Ngen : ℝ) * (x.lamR : ℝ) ^ 2 + (x.lamR : ℝ) * x.μ' := by positivity
    linarith
  have hct : (ctrG x C : ℝ) ≤ cT := by exact_mod_cast (hcT x hx).1
  have hb : ∀ b ∈ extBranches (keyData x C) (params x), ((numsG x C b x.μ').KG : ℝ) ≤
      (c * (cT + 1) + 1) * ((x.Ngen : ℝ) * (x.lamR : ℝ) ^ 2 + (x.lamR : ℝ) * x.μ' + 1) := by
    intro b hb
    have h := (hc x hx (ctrG x C) x.μ' b hb).2.1
    have : c * ((ctrG x C : ℝ) + 1) ≤ c * (cT + 1) := by gcongr
    have hp0 : (0 : ℝ) ≤ (x.Ngen : ℝ) * (x.lamR : ℝ) ^ 2 + (x.lamR : ℝ) * x.μ' + 1 := by linarith
    calc ((numsG x C b x.μ').KG : ℝ) ≤ c * ((ctrG x C : ℝ) + 1) *
          ((x.Ngen : ℝ) * (lam x.Ngen : ℝ) ^ 2 + (lam x.Ngen : ℝ) * x.μ' + 1) := h
      _ ≤ (c * (cT + 1)) * ((x.Ngen : ℝ) * (x.lamR : ℝ) ^ 2 + (x.lamR : ℝ) * x.μ' + 1) :=
          mul_le_mul_of_nonneg_right this hp0
      _ ≤ _ := by nlinarith
  unfold KGmax
  push_cast
  rw [max_le_iff]
  have hcc : (1 : ℝ) ≤ c * (cT + 1) + 1 := by
    nlinarith [(Nat.cast_nonneg cT : (0:ℝ) ≤ (cT : ℝ))]
  have hone : (1 : ℝ) ≤ (c * (cT + 1) + 1) *
      ((x.Ngen : ℝ) * (x.lamR : ℝ) ^ 2 + (x.lamR : ℝ) * x.μ' + 1) := by nlinarith
  refine ⟨hone, ?_⟩
  rcases (extBranches (keyData x C) (params x)).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sup_empty]
    have hz : ((⊥ : ℕ) : ℝ) = 0 := by norm_num
    rw [hz]; linarith
  · obtain ⟨b, hb', hbe⟩ := Finset.exists_mem_eq_sup _ hne (fun b => (numsG x C b x.μ').KG)
    rw [hbe]; exact hb b hb'

end

end PaperII.Batch8.G.Enc8RedG

#print axioms PaperII.Batch8.G.Enc8RedG.pairs_main_real
#print axioms PaperII.Batch8.G.Enc8RedG.KGmax_real
