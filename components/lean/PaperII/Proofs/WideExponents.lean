/-
Proof of `lem:wide-exponents` (`PaperII.Batch1.LemWideExponents`), following the paper:
`ℓ_w ≥ κ log₂(2 + S + L)` with `κ = min{ε, 1/5}`, `ℓ(S) ≤ 2 log₂(2 + S + L)`,
`ℓ(S') ≤ c'' log₂(2 + S + L)` with `c'' = log₂(c + 2) + c + 1`, and monotonicity of
`y ↦ y² / log₂(2y)` for `y ≥ 1`. The constant is `K = √((2 + c'') / κ)`. Does not depend on
`TandonHyp`.
-/
import PaperII.Spec.Batch1

namespace PaperII.Batch1.WideExponentsProof

open Real

/-- `log₂ y ≥ 1` for `y ≥ 2`. -/
lemma one_le_logb_of_two_le {y : ℝ} (hy : 2 ≤ y) : 1 ≤ logb 2 y := by
  rw [← logb_self_eq_one (b := (2 : ℝ)) (by norm_num)]
  exact logb_le_logb_of_le (by norm_num) (by norm_num) hy

/-- `ℓ(S) ≤ log₂(S + 2) + 1`. -/
lemma ell_le (S : ℕ) : (ell S : ℝ) ≤ logb 2 ((S : ℝ) + 2) + 1 := by
  have h := Nat.pow_pred_clog_lt_self 2 (x := S + 2) (by omega)
  have hpos : 1 ≤ Nat.clog 2 (S + 2) := Nat.succ_le_of_lt (Nat.clog_pos (by norm_num) (by omega))
  have h' : ((2 : ℝ) ^ ((Nat.clog 2 (S + 2) - 1 : ℕ) : ℝ)) < (S : ℝ) + 2 := by
    rw [Real.rpow_natCast]; exact_mod_cast h
  rw [← Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)] at h'
  unfold ell
  push_cast [hpos] at h'
  linarith

lemma ell_pos (S : ℕ) : 0 < (ell S : ℝ) := by
  unfold ell; exact_mod_cast Nat.clog_pos (by norm_num) (by omega)

lemma lam_mono {S S' : ℕ} (h : S ≤ S') : lam S ≤ lam S' :=
  Nat.clog_mono_right 2 (Nat.mul_le_mul_left 2 (Nat.clog_mono_right 2 (by omega)))

lemma one_le_lam (S : ℕ) : 1 ≤ lam S := by
  have : 1 ≤ ell S := Nat.clog_pos (by norm_num) (by omega)
  exact Nat.clog_pos (by norm_num) (by omega)

/-- `y ↦ y² / log₂(2y)` is nondecreasing on `[1, ∞)`. -/
lemma sq_div_logb_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a ^ 2 / logb 2 (2 * a) ≤ b ^ 2 / logb 2 (2 * b) := by
  have hb : 1 ≤ b := ha.trans hab
  have l2 := Real.log_two_gt_d9
  have hla : Real.log 2 ≤ Real.log (2 * a) := Real.log_le_log (by norm_num) (by linarith)
  have hlb : 0 < Real.log (2 * b) := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ 2 * b); linarith
  have hla' : 0 < Real.log (2 * a) := by linarith
  have hdiff : Real.log (2 * b) - Real.log (2 * a) ≤ b / a - 1 := by
    rw [← Real.log_div (by positivity) (by positivity)]
    have := Real.log_le_sub_one_of_pos (x := 2 * b / (2 * a)) (by positivity)
    rw [show 2 * b / (2 * a) = b / a by field_simp] at this ⊢; exact this
  unfold logb
  rw [div_div_eq_mul_div, div_div_eq_mul_div, div_le_div_iff₀ hla' hlb]
  have l2pos : 0 < Real.log 2 := by linarith
  have key : a ^ 2 * Real.log (2 * b) ≤ b ^ 2 * Real.log (2 * a) := by
    have h1 : a ^ 2 * (Real.log (2 * b) - Real.log (2 * a)) ≤ a * (b - a) := by
      have : a ^ 2 * (b / a - 1) = a * (b - a) := by field_simp
      rw [← this]; exact mul_le_mul_of_nonneg_left hdiff (by positivity)
    have h2 : a * (b - a) ≤ (b ^ 2 - a ^ 2) * Real.log (2 * a) := by
      have : a ≤ (a + b) * Real.log (2 * a) := by nlinarith
      have hba : 0 ≤ b - a := by linarith
      calc a * (b - a) = (b - a) * a := by ring
        _ ≤ (b - a) * ((a + b) * Real.log (2 * a)) := mul_le_mul_of_nonneg_left this hba
        _ = _ := by ring
    nlinarith
  nlinarith

/-- The lower bound `ℓ_w ≥ κ log₂(2 + S + L)` for `κ = min{ε, 1/5}`. -/
lemma ellW_lower {ε : ℝ} (hε : 0 < ε) (S L Bw : ℕ) (hS : 1 ≤ S)
    (hB : (Bw : ℝ) ≤ ((S : ℝ) + L) ^ (1 - ε)) :
    min ε (1 / 5) * logb 2 (2 + ((S : ℝ) + L)) ≤ ellW S L Bw := by
  set T : ℝ := (S : ℝ) + L with hT
  set κ := min ε (1 / 5) with hκ
  have hT1 : 1 ≤ T := by
    have : (1 : ℝ) ≤ S := by exact_mod_cast hS
    have : (0 : ℝ) ≤ L := by positivity
    linarith
  have hκ0 : 0 < κ := lt_min hε (by norm_num)
  have hκ1 : κ ≤ 1 / 5 := min_le_right _ _
  have hκε : κ ≤ ε := min_le_left _ _
  have hD : max (Bw : ℝ) (T ^ ((4 : ℝ) / 5)) ≤ T ^ (1 - κ) := by
    apply max_le
    · exact hB.trans (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith))
    · exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have hDpos : 0 < max (Bw : ℝ) (T ^ ((4 : ℝ) / 5)) :=
    lt_max_of_lt_right (Real.rpow_pos_of_pos (by linarith) _)
  have hTpos : 0 < T := by linarith
  have hq : T ^ κ ≤ T / max (Bw : ℝ) (T ^ ((4 : ℝ) / 5)) := by
    rw [le_div_iff₀ hDpos]
    calc T ^ κ * max (Bw : ℝ) (T ^ ((4 : ℝ) / 5)) ≤ T ^ κ * T ^ (1 - κ) :=
          mul_le_mul_of_nonneg_left hD (by positivity)
      _ = T := by rw [← Real.rpow_add hTpos]; simp
  have h1 : (2 + T) ^ κ ≤ 2 + T ^ κ := by
    have := Real.rpow_add_le_add_rpow (p := κ) (a := 2) (b := T) (by norm_num) hTpos.le hκ0.le
      (by linarith)
    have h2 : (2 : ℝ) ^ κ ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) (show κ ≤ 1 by linarith)
      simpa using this
    linarith
  unfold ellW
  rw [← hT]
  calc κ * logb 2 (2 + T) = logb 2 ((2 + T) ^ κ) :=
        (Real.logb_rpow_eq_mul_logb_of_pos (by linarith)).symm
    _ ≤ logb 2 (2 + T ^ κ) := logb_le_logb_of_le (by norm_num) (by positivity) h1
    _ ≤ _ := logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)

/-- `X / √ℓ_w ≤ √A' · Y` whenever `X = Y √Q` and `Q ≤ A' ℓ_w`. -/
lemma div_sqrt_le {Y Q A' lw : ℝ} (hY : 0 ≤ Y) (hlw : 0 < lw) (hA : 0 ≤ A') (hQ : Q ≤ A' * lw) :
    Y * Real.sqrt Q / Real.sqrt lw ≤ Real.sqrt A' * Y := by
  have hs : 0 < Real.sqrt lw := Real.sqrt_pos.2 hlw
  rw [div_le_iff₀ hs]
  calc Y * Real.sqrt Q ≤ Y * Real.sqrt (A' * lw) := by gcongr
    _ = Real.sqrt A' * Y * Real.sqrt lw := by rw [Real.sqrt_mul hA]; ring

/-- `ℓ(S') ≤ c'' log₂(2 + T)` for `S' ≤ c T^c`, `T ≥ 1`. -/
lemma ell_le_of_poly {c T : ℝ} (hc : 1 ≤ c) (hT : 1 ≤ T) (S' : ℕ) (hS' : (S' : ℝ) ≤ c * T ^ c) :
    (ell S' : ℝ) ≤ (logb 2 (c + 2) + c + 1) * logb 2 (2 + T) := by
  have hTpos : 0 < T := by linarith
  have h1 : (S' : ℝ) + 2 ≤ (c + 2) * (2 + T) ^ c := by
    have a1 : T ^ c ≤ (2 + T) ^ c := Real.rpow_le_rpow hTpos.le (by linarith) (by linarith)
    have a2 : 1 ≤ (2 + T) ^ c := Real.one_le_rpow (by linarith) (by linarith)
    nlinarith
  have hlg : 1 ≤ logb 2 (2 + T) := one_le_logb_of_two_le (by linarith)
  have hlc : 0 ≤ logb 2 (c + 2) := Real.logb_nonneg (by norm_num) (by linarith)
  have h2 : logb 2 ((S' : ℝ) + 2) ≤ logb 2 (c + 2) + c * logb 2 (2 + T) := by
    calc logb 2 ((S' : ℝ) + 2) ≤ logb 2 ((c + 2) * (2 + T) ^ c) :=
          logb_le_logb_of_le (by norm_num) (by positivity) h1
      _ = _ := by
          rw [Real.logb_mul (by positivity) (by positivity),
            Real.logb_rpow_eq_mul_logb_of_pos (by linarith)]
  have := ell_le S'
  nlinarith

end PaperII.Batch1.WideExponentsProof

open PaperII.Batch1.WideExponentsProof in
/-- **lem:wide-exponents**. Does not depend on `TandonHyp`. -/
theorem PaperII.Batch1.lemWideExponents : PaperII.Batch1.LemWideExponents := by
  intro ε c hε hc
  set κ := min ε (1 / 5) with hκ
  have hκ0 : 0 < κ := lt_min hε (by norm_num)
  set c'' := Real.logb 2 (c + 2) + c + 1 with hc''
  have hc''1 : 1 ≤ c'' := by
    have : 0 ≤ Real.logb 2 (c + 2) := Real.logb_nonneg (by norm_num) (by linarith)
    linarith
  set A' := (2 + c'') / κ with hA'
  have hA'0 : 0 ≤ A' := by positivity
  refine ⟨Real.sqrt A', Real.sqrt_pos.2 (by positivity), ?_⟩
  intro S L Bw S' hS hB hSS' hS'c
  set T : ℝ := (S : ℝ) + L with hT
  have hT1 : 1 ≤ T := by
    have : (1 : ℝ) ≤ S := by exact_mod_cast hS
    have : (0 : ℝ) ≤ L := by positivity
    linarith
  set lw := ellW S L Bw with hlw
  have hlg : 1 ≤ Real.logb 2 (2 + T) := one_le_logb_of_two_le (by linarith)
  have hlow : κ * Real.logb 2 (2 + T) ≤ lw := ellW_lower hε S L Bw hS hB
  have hlw0 : 0 < lw := lt_of_lt_of_le (by positivity) hlow
  -- `Q ≤ q log₂(2+T)` with `q ≤ 2 + c''` gives `Q ≤ A' ℓ_w`.
  have toA : ∀ Q q : ℝ, 0 ≤ q → q ≤ 2 + c'' → Q ≤ q * Real.logb 2 (2 + T) → Q ≤ A' * lw := by
    intro Q q hq0 hq hQ
    have : Real.logb 2 (2 + T) ≤ lw / κ := by rw [le_div_iff₀ hκ0]; linarith
    calc Q ≤ q * Real.logb 2 (2 + T) := hQ
      _ ≤ (2 + c'') * (lw / κ) := mul_le_mul hq this (by positivity) (by positivity)
      _ = A' * lw := by rw [hA']; ring
  -- the `L` term
  have hL2 : 0 < Real.logb 2 (2 + (L : ℝ)) :=
    lt_of_lt_of_le one_pos (one_le_logb_of_two_le (by linarith [(Nat.cast_nonneg L : (0:ℝ) ≤ L)]))
  have hLterm : (L : ℝ) / Real.sqrt lw ≤
      Real.sqrt A' * ((L : ℝ) / Real.sqrt (Real.logb 2 (2 + L))) := by
    have e : (L : ℝ) = (L / Real.sqrt (Real.logb 2 (2 + L))) *
        Real.sqrt (Real.logb 2 (2 + L)) := by
      field_simp
    conv_lhs => rw [e]
    refine div_sqrt_le (by positivity) hlw0 hA'0 (toA _ 1 (by norm_num) (by linarith) ?_)
    rw [one_mul]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity)
      (by linarith [(Nat.cast_nonneg S : (0:ℝ) ≤ S)])
  have hellS : (ell S : ℝ) ≤ 2 * Real.logb 2 (2 + T) := by
    have h1 := ell_le S
    have h2 : Real.logb 2 ((S : ℝ) + 2) ≤ Real.logb 2 (2 + T) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity)
        (by linarith [(Nat.cast_nonneg L : (0:ℝ) ≤ L)])
    have h3 : 1 ≤ Real.logb 2 ((S : ℝ) + 2) :=
      one_le_logb_of_two_le (by linarith [(Nat.cast_nonneg S : (0:ℝ) ≤ S)])
    linarith
  constructor
  · -- `E_w`
    unfold EW
    rw [← hlw, add_div, mul_add]
    refine add_le_add ?_ hLterm
    have e : (S : ℝ) * (lam S : ℝ) ^ 2 = tauHat S * Real.sqrt (ell S) := by
      unfold tauHat
      have := Real.sqrt_pos.2 (ell_pos S)
      field_simp
    rw [e]
    exact div_sqrt_le (by unfold tauHat; positivity) hlw0 hA'0
      (toA _ 2 (by norm_num) (by linarith) hellS)
  · -- `E'_w`
    unfold EW'
    rw [← hlw, add_div, mul_add]
    refine add_le_add ?_ hLterm
    have hlam : (1 : ℝ) ≤ lam S := by exact_mod_cast one_le_lam S
    have hlam' : (lam S : ℝ) ≤ lam S' := by exact_mod_cast lam_mono hSS'
    have hmono := sq_div_logb_mono hlam hlam'
    have hlog' : 0 < Real.logb 2 (2 * (lam S' : ℝ)) :=
      Real.logb_pos (by norm_num) (by linarith)
    have e : (S' : ℝ) * (lam S' : ℝ) ^ 2 / Real.logb 2 (2 * (lam S' : ℝ)) =
        tau S' * Real.sqrt (ell S') := by
      unfold tau tauHat
      have := Real.sqrt_pos.2 (ell_pos S')
      field_simp
    have hnum : (S' : ℝ) * (lam S : ℝ) ^ 2 / Real.logb 2 (2 * (lam S : ℝ)) ≤
        tau S' * Real.sqrt (ell S') := by
      rw [← e, mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hmono (by positivity)
    calc (S' : ℝ) * (lam S : ℝ) ^ 2 / Real.logb 2 (2 * (lam S : ℝ)) / Real.sqrt lw
        ≤ tau S' * Real.sqrt (ell S') / Real.sqrt lw :=
          div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt A' * tau S' :=
          div_sqrt_le (by unfold tau tauHat; positivity) hlw0 hA'0
            (toA _ c'' (by linarith) (by linarith) (ell_le_of_poly hc hT1 S' hS'c))

#print axioms PaperII.Batch1.lemWideExponents
