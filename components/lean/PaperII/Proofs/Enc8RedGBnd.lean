/-
The bounds half of `RedG.EncReductionExplicit` (Paper II, Appendix A, Part G).
-/
import PaperII.Proofs.Enc8RedGCount
import PaperII.Proofs.Enc8RedGId

/-! # Bounds half of `RedG.EncReductionExplicit`

`redG_bounds`: for `B, C ≥ 1` and `N_* ≥ 1`, the reduction `redG B C N_*` with the decoder
`decG B C` has every property of `Batch5.Enc.GenSpec` except the identity `enc:eq-reduction` and
`0 ≤ Z(𝒬^A) < 2^K` (both in `Enc8RedGId.redG_identity_of`): `(R1)`, `K = O(Nλ²+λμ'+1)`,
`K ≤ P^{c_p}`, dyadic coefficients, and for every pair the parameters of the instance. -/

namespace PaperII.Batch8.G.Enc8RedG

open Finset PaperII PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7.RedF
  PaperII.Batch8.G.RedG
open PaperII.Batch7.Proofs (Qp)
open PaperII.Batch7.Proofs.RedBounds (eP poly_P P_two canonX_Qp cons_nat_of_real codeD_small_len
  codeD_empty_len qEmpty_cons_le qEmpty_twoScopes qEmpty_scope_le smallInst_twoScopes Ks Ks_pos)

open Classical

noncomputable section

variable {B C : ℕ} {x : RedInput}

/-! ### The canonical version -/

lemma canonX_Ngen (x : RedInput) : (canonX x).Ngen = x.Ngen := by
  unfold RedInput.Ngen; rw [Batch7.Proofs.RedIdCanon.canonX_r]; rfl

lemma canonX_lamR' (x : RedInput) : (canonX x).lamR = x.lamR :=
  Batch7.Proofs.RedIdCanon.canonX_lamR x

/-! ### The conclusion -/

/-- The size expression of `(R2)`: `Nλ² + λμ' + 1`. -/
abbrev SzG (x : RedInput) : ℝ :=
  (x.Ngen : ℝ) * (x.lamR : ℝ) ^ 2 + (x.lamR : ℝ) * x.μ' + 1

/-- The properties of `GenSpec` for one pair. -/
def PairConcl (B C : ℕ) (c : ℝ) (cp : ℕ) (x : RedInput) (w : Word × ℚ) : Prop :=
  Dyadic w.2 ∧ (decG B C w.1).nY = x.U.card ∧ (decG B C w.1).TwoScopes ∧
    ((decG B C w.1).nX : ℝ) ≤ c * SzG x ∧
    (decG B C w.1).nX ≤ (x.I0.n0 + x.μ' + 1) ^ cp ∧
    (decG B C w.1).cons.length ≤ (x.I0.n0 + x.μ' + 1) ^ cp ∧
    w.1.length ≤ (x.I0.n0 + x.μ' + 1) ^ cp

/-- The properties of `GenSpec` for one input and one output, except the identity
`enc:eq-reduction` with `0 ≤ Z(𝒬^A) < 2^K` (the identity half) and the asymptotic scope bound. -/
def BndConclG (B C : ℕ) (c : ℝ) (cp : ℕ) (x : RedInput) (o : GenOut) : Prop :=
  ((o.pairs.length : ℝ) ≤ (2 : ℝ) ^ (c * F1G x)) ∧
  (o.K : ℝ) ≤ c * SzG x ∧
  o.K ≤ (x.I0.n0 + x.μ' + 1) ^ cp ∧
  ∀ w ∈ o.pairs, PairConcl B C c cp x w

lemma SzG_one_le (x : RedInput) : 1 ≤ SzG x := by
  have : (0 : ℝ) ≤ (x.Ngen : ℝ) * (x.lamR : ℝ) ^ 2 + (x.lamR : ℝ) * x.μ' := by positivity
  unfold SzG; linarith

lemma F1G_nonneg (x : RedInput) : 0 ≤ F1G x := by
  have h1 := one_le_logbN2 (x := x)
  have h2 : 0 ≤ Real.logb 2 ((x.Ngen : ℝ) + x.μ' + 2) :=
    Real.logb_nonneg (by norm_num)
      (by linarith [(Nat.cast_nonneg x.Ngen : (0:ℝ) ≤ _), (Nat.cast_nonneg x.μ' : (0:ℝ) ≤ _)])
  have h3 : 0 ≤ (x.Ngen : ℝ) / Real.logb 2 (x.Ngen + 2) := by positivity
  have h4 : 0 ≤ Real.sqrt x.Ngen * x.lamR * Real.logb 2 ((x.Ngen : ℝ) + x.μ' + 2) := by positivity
  unfold F1G; linarith

lemma BndConclG.mono {c c' : ℝ} {cp cp' : ℕ} {o : GenOut} (x : RedInput) (hc : c ≤ c')
    (hcp : cp ≤ cp') (h : BndConclG B C c cp x o) : BndConclG B C c' cp' x o := by
  have hP : 1 ≤ x.I0.n0 + x.μ' + 1 := by omega
  have pw : ∀ v : ℕ, v ≤ (x.I0.n0 + x.μ' + 1) ^ cp → v ≤ (x.I0.n0 + x.μ' + 1) ^ cp' :=
    fun v hv => hv.trans (Nat.pow_le_pow_right hP hcp)
  have hS : (0 : ℝ) ≤ SzG x := by linarith [SzG_one_le x]
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hc (F1G_nonneg x))),
    h2.trans (mul_le_mul_of_nonneg_right hc hS), pw _ h3, fun w hw => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h4 w hw
  exact ⟨g1, g2, g3, g4.trans (mul_le_mul_of_nonneg_right hc hS), pw _ g5, pw _ g6, pw _ g7⟩


/-! ### From a real bound to a bound in `P` -/

lemma nat_of_real_G (hC : 1 ≤ C) (h : x.Hyp B C) {c1 : ℝ} {v : ℕ} (hv : (v : ℝ) ≤ c1 * SzG x) :
    v ≤ ⌈3 * c1⌉₊ * Qp x ^ 3 := by
  have hQ : 1 ≤ Qp x := Qp_one
  have hQr : (1 : ℝ) ≤ (Qp x : ℝ) := by exact_mod_cast hQ
  have hNr : (x.Ngen : ℝ) ≤ Qp x := by
    exact_mod_cast (show x.Ngen ≤ Qp x by have := Qp_ge (x := x); omega)
  have hlr : (x.lamR : ℝ) ≤ Qp x := by
    exact_mod_cast (show x.lamR ≤ Qp x from lam_le_Qp (x := x))
  have hμr : (x.μ' : ℝ) ≤ Qp x := by
    exact_mod_cast (show x.μ' ≤ Qp x by have := Qp_ge (x := x); omega)
  have a1 : (x.Ngen : ℝ) * (x.lamR : ℝ) ^ 2 ≤ (Qp x : ℝ) ^ 3 := by
    have h2 : (x.lamR : ℝ) ^ 2 ≤ (Qp x : ℝ) ^ 2 := by gcongr <;> positivity
    calc (x.Ngen : ℝ) * (x.lamR : ℝ) ^ 2 ≤ (Qp x : ℝ) * (Qp x : ℝ) ^ 2 := by
          gcongr <;> positivity
      _ = _ := by ring
  have a2 : (x.lamR : ℝ) * x.μ' ≤ (Qp x : ℝ) ^ 3 := by
    have : (x.lamR : ℝ) * x.μ' ≤ (Qp x : ℝ) * Qp x := by
      gcongr <;> positivity
    nlinarith
  have a3 : (1 : ℝ) ≤ (Qp x : ℝ) ^ 3 := one_le_pow₀ hQr
  have hS : SzG x ≤ 3 * (Qp x : ℝ) ^ 3 := by unfold SzG; linarith
  have hc1 : 0 ≤ c1 := by
    rcases lt_or_ge c1 0 with hneg | hpos
    · exfalso
      have h0 : c1 * SzG x < 0 := mul_neg_of_neg_of_pos hneg (by linarith [SzG_one_le x])
      have hv0 : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
      linarith
    · exact hpos
  have h3 : (v : ℝ) ≤ 3 * c1 * (Qp x : ℝ) ^ 3 := by nlinarith
  have h4 : (v : ℝ) ≤ (⌈3 * c1⌉₊ : ℝ) * (Qp x : ℝ) ^ 3 :=
    h3.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  exact_mod_cast h4

/-- `|U| ≤ Nλ² + λμ' + 1`. -/
lemma k_le_SzG {c : ℝ} (hc : 1 ≤ c) : (x.U.card : ℝ) ≤ c * SzG x := by
  have h1 : x.U.card ≤ x.Ngen := by
    have h0 : x.U.card ≤ x.I0.n0 := Batch7.Proofs.k_le x
    unfold RedInput.Ngen; omega
  have h1' : (x.U.card : ℝ) ≤ (x.Ngen : ℝ) := by exact_mod_cast h1
  have hl : (1 : ℝ) ≤ (x.lamR : ℝ) := by exact_mod_cast Batch7.Proofs.lam_pos x
  have hN : (0 : ℝ) ≤ (x.Ngen : ℝ) := by positivity
  have hm : (0 : ℝ) ≤ (x.lamR : ℝ) * x.μ' := by positivity
  have hl2 : (1 : ℝ) ≤ (x.lamR : ℝ) ^ 2 := one_le_pow₀ hl
  have h2 : (x.Ngen : ℝ) ≤ SzG x := by
    have : (x.Ngen : ℝ) * 1 ≤ (x.Ngen : ℝ) * (x.lamR : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hl2 hN
    unfold SzG; linarith
  nlinarith [SzG_one_le x]

lemma k_le_Qp' : x.U.card ≤ 1 * Qp x ^ 1 := by
  have h0 : x.U.card ≤ x.I0.n0 := Batch7.Proofs.k_le x
  have := Qp_ge (x := x)
  rw [pow_one, one_mul]
  unfold RedInput.Ngen at *; omega

/-! ### Dyadic coefficients -/

lemma dyadic_sigma (σ E : ℤ) : Dyadic ((σ : ℚ) * (2 : ℚ) ^ (-E)) := by
  rcases le_or_gt 0 E with h | h
  · refine ⟨E.toNat, σ, ?_⟩
    rw [eq_div_iff (by positivity), ← zpow_natCast (2 : ℚ) E.toNat, Int.toNat_of_nonneg h,
      mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    simp
  · refine ⟨0, σ * 2 ^ (-E).toNat, ?_⟩
    rw [pow_zero, div_one]
    push_cast
    rw [← zpow_natCast (2 : ℚ) (-E).toNat, Int.toNat_of_nonneg (by omega)]

/-! ### The branches without pairs -/

lemma bndG_zero (x : RedInput) (B C : ℕ) : BndConclG B C 1 0 x ⟨1, []⟩ := by
  refine ⟨?_, ?_, by simp, fun w hw => by simp [GenOut.pairs] at hw⟩
  · simp only [GenOut.pairs, List.flatMap_nil, List.length_nil, Nat.cast_zero]
    positivity
  · show ((1 : ℕ) : ℝ) ≤ 1 * SzG x
    rw [one_mul, Nat.cast_one]; exact SzG_one_le x

lemma bndG_degen {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) (hz : ¬ (x.I0.n0 = 0 ∧ x.μ' = 0))
    {cK : ℝ} (hcK : 1 ≤ cK)
    (hK : ∀ y : RedInput, y.Hyp B C → (KGmax y C : ℝ) ≤ cK * SzG y) :
    BndConclG B C cK (eP C ⌈3 * cK⌉₊ 3) x ⟨KGmax (canonX x) C, []⟩ := by
  have h' := Batch7.Proofs.RedIdCanon.canonX_hyp x h
  have hcan := hK (canonX x) h'
  simp only [SzG, canonX_Ngen, canonX_lamR'] at hcan
  have hcan' : (KGmax (canonX x) C : ℝ) ≤ cK * SzG x := hcan
  refine ⟨?_, hcan', ?_, fun w hw => by simp [GenOut.pairs] at hw⟩
  · simp only [GenOut.pairs, List.flatMap_nil, List.length_nil, Nat.cast_zero]
    positivity
  · have h1 : KGmax (canonX x) C ≤ ⌈3 * cK⌉₊ * Qp x ^ 3 := by
      have := nat_of_real_G (x := x) hC h hcan'
      exact this
    exact poly_P x hC h (P_two x hz) h1

/-! ### The small branch -/

lemma bndG_small {B C Nstar : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) (hz : ¬ (x.I0.n0 = 0 ∧ x.μ' = 0))
    (hNs : 1 ≤ Nstar) (hN : x.Ngen < Nstar) :
    BndConclG B C ((Ks C Nstar : ℝ) + 3)
      (eP C (Ks C Nstar + 1) 1 + eP C 1 1 + eP C 454 (2 * C)) x
      ⟨Ksmall C Nstar x, [(Ksmall C Nstar x,
        [(0, [(codeDG (C := C) (DescG.small (canonX x)), 1)])])]⟩ := by
  set x' := canonX x with hx'
  have h' := Batch7.Proofs.RedIdCanon.canonX_hyp x h
  have hd : decG B C (codeDG (C := C) (DescG.small x')) = smallInst x' :=
    redG_decode B C (DescG.small x') (Batch7.Proofs.RedIdCanon.canonX_canonical x)
  have hpairs : GenOut.pairs ⟨Ksmall C Nstar x, [(Ksmall C Nstar x,
      [(0, [(codeDG (C := C) (DescG.small x'), 1)])])]⟩ =
      [(codeDG (C := C) (DescG.small x'), 1)] := by simp [GenOut.pairs]
  have hP := P_two x hz
  set cp := eP C (Ks C Nstar + 1) 1 + eP C 1 1 + eP C 454 (2 * C) with hcp
  have pw : ∀ e v, e ≤ cp → v ≤ (x.I0.n0 + x.μ' + 1) ^ e → v ≤ (x.I0.n0 + x.μ' + 1) ^ cp :=
    fun e v he hv => hv.trans (Nat.pow_le_pow_right (by omega) he)
  have hKs : 1 ≤ Ks C Nstar := Ks_pos (C := C) hNs
  have hKdef : Ksmall C Nstar x = x.μ' + Ks C Nstar := rfl
  have hc1 : (1 : ℝ) ≤ (Ks C Nstar : ℝ) + 3 := by
    have : (0 : ℝ) ≤ (Ks C Nstar : ℝ) := Nat.cast_nonneg _
    linarith
  have hl : (1 : ℝ) ≤ (x.lamR : ℝ) := by exact_mod_cast Batch7.Proofs.lam_pos x
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpairs]
    simp only [List.length_singleton, Nat.cast_one]
    exact Real.one_le_rpow (by norm_num) (by nlinarith [F1G_nonneg x])
  · show ((x.μ' + Ks C Nstar : ℕ) : ℝ) ≤ _
    have h1 : (0 : ℝ) ≤ (x.Ngen : ℝ) * (x.lamR : ℝ) ^ 2 := by positivity
    have h2 : (x.μ' : ℝ) ≤ (x.lamR : ℝ) * x.μ' := by nlinarith [(Nat.cast_nonneg x.μ' : (0:ℝ) ≤ _)]
    have h3 : (0 : ℝ) ≤ (Ks C Nstar : ℝ) := by positivity
    unfold SzG
    push_cast
    nlinarith
  · refine pw _ _ (by omega) (poly_P x hC h hP (K := Ks C Nstar + 1) (a := 1) ?_)
    show x.μ' + Ks C Nstar ≤ _
    rw [pow_one]
    have := Qp_ge (x := x)
    nlinarith [Qp_one (x := x)]
  · intro w hw
    rw [hpairs, List.mem_singleton] at hw
    subst hw
    unfold PairConcl
    simp only
    rw [hd]
    refine ⟨⟨0, 1, by norm_num⟩, rfl, smallInst_twoScopes x', ?_, ?_, ?_, ?_⟩
    · exact k_le_SzG hc1
    · exact pw _ _ (by omega) (poly_P x hC h hP (k_le_Qp' (x := x)))
    · show 1 ≤ _
      exact Nat.one_le_pow _ _ (by omega)
    · have hlen : (codeDG (C := C) (DescG.small x')).length ≤ 454 * Qp x' ^ (2 * C) :=
        codeD_small_len x' hC h'
      rw [canonX_Qp] at hlen
      exact pw _ _ (by omega) (poly_P x hC h hP hlen)

/-! ### The main branch -/

lemma F1G_canonX (x : RedInput) : F1G (canonX x) = F1G x := by
  simp only [F1G, canonX_Ngen, canonX_lamR']
  rfl

lemma codeDG_empty_len (C k' : ℕ) : (codeDG (C := C) (DescG.empty k')).length ≤ 2 * k' + 6 :=
  codeD_empty_len (C := C) k'

/-- A property of both kinds of pair of `pairsG`. -/
lemma pair_props {C : ℕ} {x : RedInput} {b : ExtBranch (keyData x C)} {F : ℕ} (σ E : ℤ)
    (o : OuterIdxG x C b) (P : Word × ℚ → Prop)
    (h1 : KeptG x C b F (σ, E) o → P (codeDG (DescG.inst x b o), (σ : ℚ) * (2 : ℚ) ^ (-E)))
    (h2 : P (codeDG (C := C) (DescG.empty x.U.card), (0 : ℚ))) :
    P (if KeptG x C b F (σ, E) o then (codeDG (DescG.inst x b o), (σ : ℚ) * (2 : ℚ) ^ (-E))
      else (codeDG (C := C) (DescG.empty x.U.card), 0)) := by
  by_cases hk : KeptG x C b F (σ, E) o
  · rw [if_pos hk]; exact h1 hk
  · rw [if_neg hk]; exact h2

/-- **The bounds half for the main branch of `redG`.** -/
theorem bndG_main (B C : ℕ) (hB : 1 ≤ B) (hC : 1 ≤ C) : ∃ (c : ℝ) (cp : ℕ), 0 < c ∧
    ∀ x : RedInput, x.Hyp B C → ¬ (x.I0.n0 = 0 ∧ x.μ' = 0) → 1 ≤ x.Ngen →
      NF.Defined (canonX x) →
      BndConclG B C c cp x ⟨KGmax (canonX x) C,
        (extBranches (keyData (canonX x) C) (params (canonX x))).toList.map fun b =>
          ((numsG (canonX x) C b (canonX x).μ').H',
            (List.range ((keyData (canonX x) C).D *
              Vmax (keyData (canonX x) C) (params (canonX x)) + 1)).map
              fun F => (F, pairsG (canonX x) C b F))⟩ := by
  obtain ⟨cK, hcK1, hKb⟩ := KGmax_real B C hC
  obtain ⟨cP, hcP0, hpar⟩ := Enc8ParamsG.encParametersGM B C hB hC
  obtain ⟨cR, hcR0, hR1⟩ := pairs_main_real B C hC hcP0
  obtain ⟨Klen, alen, hlen⟩ := codeDG_inst_len B C hB hC
  refine ⟨cK + cR + cP + 2, eP C ⌈3 * cK⌉₊ 3 + eP C ⌈3 * cP⌉₊ 3 + 2 * ⌈cP⌉₊ +
    eP C Klen alen + eP C 6 1 + eP C 1 1, by linarith, fun x h hz hN1 hdef => ?_⟩
  set x' := canonX x with hx'
  have h' : x'.Hyp B C := Batch7.Proofs.RedIdCanon.canonX_hyp x h
  have hcan : x'.I0.Canonical := Batch7.Proofs.RedIdCanon.canonX_canonical x
  have hN1' : 1 ≤ x'.Ngen := by rw [hx', canonX_Ngen]; exact hN1
  have hP := P_two x hz
  have hQ2 : 2 ≤ Qp x := by have := Qp_ge (x := x); unfold Qp; omega
  set cp := eP C ⌈3 * cK⌉₊ 3 + eP C ⌈3 * cP⌉₊ 3 + 2 * ⌈cP⌉₊ + eP C Klen alen + eP C 6 1 +
    eP C 1 1 with hcpdef
  have pw : ∀ e v, e ≤ cp → v ≤ (x.I0.n0 + x.μ' + 1) ^ e → v ≤ (x.I0.n0 + x.μ' + 1) ^ cp :=
    fun e v he hv => hv.trans (Nat.pow_le_pow_right (by omega) he)
  have hS : (0 : ℝ) ≤ SzG x := by linarith [SzG_one_le x]
  -- the parameters of `enc:parameters`
  have hsp := hpar x' h' hdef
  simp only at hsp
  -- `K`
  have hKx : (KGmax x' C : ℝ) ≤ cK * SzG x := by
    have := hKb x' h'
    simp only [SzG, hx', canonX_Ngen, canonX_lamR'] at this ⊢
    exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (R1)
    have hcard : ∀ b ∈ extBranches (keyData x' C) (params x'),
        ((outerSetG x' C b).card : ℝ) ≤ (2 : ℝ) ^ (cP * ((x'.Ngen : ℝ) / ell x'.Ngen +
          Real.sqrt x'.Ngen * x'.lamR * Real.logb 2 ((x'.Ngen : ℝ) + x'.μ' + 2) + 1)) :=
      fun b hb => (hsp b hb).2.1
    have := hR1 x' h' hN1' hcard
    rw [F1G_canonX] at this
    refine this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by linarith) (F1G_nonneg x)))
  · exact hKx.trans (mul_le_mul_of_nonneg_right (by linarith) hS)
  · exact pw (eP C ⌈3 * cK⌉₊ 3) _ (by omega)
      (poly_P x hC h hP (nat_of_real_G (x := x) hC h hKx))
  · intro w hw
    simp only [GenOut.pairs, List.flatMap_map, List.mem_flatMap, Finset.mem_toList,
      List.mem_map, List.mem_range] at hw
    obtain ⟨b, hb, F, -, hw⟩ := hw
    obtain ⟨hkept, -, -⟩ := hsp b hb
    unfold pairsG at hw
    simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList] at hw
    obtain ⟨s, -, e, -, o, ho, rfl⟩ := hw
    have heU : x'.U.card = x.U.card := rfl
    refine pair_props _ _ o (PairConcl B C (cK + cR + cP + 2) cp x) (fun hkp => ?_) ?_
    · obtain ⟨k1, k2, k3, -, k5⟩ := hkept F _ o ho hkp
      show PairConcl _ _ _ _ _ _
      unfold PairConcl
      simp only
      rw [redG_decode B C (DescG.inst x' b o) ⟨hcan, hdef, hb, ho⟩]
      simp only [SzG, hx', canonX_Ngen, canonX_lamR'] at k3
      have k3' : ((Qo o).nX : ℝ) ≤ cP * SzG x := by simp only [SzG]; exact k3
      refine ⟨dyadic_sigma _ _, k1, k2, k3'.trans (mul_le_mul_of_nonneg_right (by linarith) hS),
        ?_, ?_, ?_⟩
      · exact pw (eP C ⌈3 * cP⌉₊ 3) _ (by omega)
          (poly_P x hC h hP (nat_of_real_G (x := x) hC h k3'))
      · exact pw (2 * ⌈cP⌉₊) _ (by omega) (cons_nat_of_real x hP k5)
      · have hl2 := hlen x' h' b hb o ho
        have hQe : Qp x' = Qp x := canonX_Qp x
        rw [hQe] at hl2
        exact pw (eP C Klen alen) _ (by omega) (poly_P x hC h hP hl2)
    · show PairConcl _ _ _ _ _ _
      unfold PairConcl
      simp only
      rw [redG_decode B C (DescG.empty x'.U.card) trivial]
      simp only [heU]
      refine ⟨⟨0, 0, by simp⟩, rfl, qEmpty_twoScopes _, ?_, ?_, ?_, ?_⟩
      · show ((x.U.card : ℕ) : ℝ) ≤ _
        exact k_le_SzG (by linarith)
      · exact pw (eP C 1 1) _ (by omega) (poly_P x hC h hP (k_le_Qp' (x := x)))
      · have h1 := qEmpty_cons_le x.U.card
        have h2 : x.U.card + 1 ≤ 1 * Qp x ^ 1 := by
          have h0 : x.U.card ≤ x.I0.n0 := Batch7.Proofs.k_le x
          have := Qp_ge (x := x)
          rw [pow_one, one_mul]
          unfold RedInput.Ngen at *; omega
        refine pw (eP C 1 1) _ (by omega) (poly_P x hC h hP (K := 1) (a := 1) ?_)
        show (NF.qEmpty x.U.card).cons.length ≤ 1 * Qp x ^ 1
        omega
      · have h1 := codeDG_empty_len C x.U.card
        have h2 : x.U.card ≤ Qp x := by
          have h0 : x.U.card ≤ x.I0.n0 := Batch7.Proofs.k_le x
          have := Qp_ge (x := x)
          unfold RedInput.Ngen at *; omega
        have h3 : 2 * x.U.card + 6 ≤ 6 * Qp x ^ 1 := by rw [pow_one]; omega
        exact pw (eP C 6 1) _ (by omega) (poly_P x hC h hP (h1.trans h3))

/-! ### Scopes -/

set_option maxHeartbeats 1000000 in
/-- **`(R2)`, the asymptotic scope bound** for `redG`: for `N` large every scope of every
instance of a pair has at most `N^{3/4+ε}` variables. -/
theorem scope_partG (B C : ℕ) (hB : 1 ≤ B) (hC : 1 ≤ C) (Nstar : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ x : RedInput, x.Hyp B C → N0 ≤ x.Ngen →
      ∀ w ∈ (redG B C Nstar x).pairs, ∀ cc ∈ (decG B C w.1).cons,
        (cc.scope.card : ℝ) ≤ (x.Ngen : ℝ) ^ ((3 : ℝ) / 4 + ε) := by
  intro ε hε
  obtain ⟨cP, hcP0, hpar⟩ := Enc8ParamsG.encParametersGM B C hB hC
  obtain ⟨N1, hN1⟩ := scope_asympG hcP0 hε
  refine ⟨max (max Nstar N1) 1, fun x h hN w hw cc hcc => ?_⟩
  have hNs : Nstar ≤ x.Ngen := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N1 ≤ x.Ngen := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hone : (1 : ℝ) ≤ (x.Ngen : ℝ) ^ ((3 : ℝ) / 4 + ε) :=
    Real.one_le_rpow (by exact_mod_cast (le_trans (le_max_right _ _) hN)) (by positivity)
  revert cc
  by_cases h0 : x.I0.n0 = 0 ∧ x.μ' = 0
  · rw [show redG B C Nstar x = ⟨1, []⟩ by unfold redG; rw [if_pos h0]] at hw
    simp [GenOut.pairs] at hw
  have hNlt : ¬ x.Ngen < Nstar := by omega
  by_cases hE : ¬ NF.Defined (canonX x) ∨ ∃ v, (canonX x).I0.hi v < (canonX x).I0.lo v
  · rw [show redG B C Nstar x = ⟨KGmax (canonX x) C, []⟩ by
      unfold redG; rw [if_neg h0, if_neg hNlt, if_pos hE]] at hw
    simp [GenOut.pairs] at hw
  rw [show redG B C Nstar x = ⟨KGmax (canonX x) C,
      (extBranches (keyData (canonX x) C) (params (canonX x))).toList.map
      fun b => ((numsG (canonX x) C b (canonX x).μ').H',
        (List.range ((keyData (canonX x) C).D *
        Vmax (keyData (canonX x) C) (params (canonX x)) + 1)).map
          fun F => (F, pairsG (canonX x) C b F))⟩ by
    unfold redG; rw [if_neg h0, if_neg hNlt, if_neg hE]] at hw
  have hdef : NF.Defined (canonX x) := by by_contra hc; exact hE (Or.inl hc)
  set x' := canonX x with hx'
  have h' : x'.Hyp B C := Batch7.Proofs.RedIdCanon.canonX_hyp x h
  have hcan : x'.I0.Canonical := Batch7.Proofs.RedIdCanon.canonX_canonical x
  have hNe : x'.Ngen = x.Ngen := canonX_Ngen x
  have hsp := hpar x' h' hdef
  simp only at hsp
  simp only [GenOut.pairs, List.flatMap_map, List.mem_flatMap, Finset.mem_toList,
    List.mem_map, List.mem_range] at hw
  obtain ⟨b, hb, F, -, hw⟩ := hw
  obtain ⟨hkept, -, -⟩ := hsp b hb
  unfold pairsG at hw
  simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList] at hw
  obtain ⟨s, -, e, -, o, ho, rfl⟩ := hw
  refine pair_props _ _ o (fun w => ∀ cc ∈ (decG B C w.1).cons,
    (cc.scope.card : ℝ) ≤ (x.Ngen : ℝ) ^ ((3 : ℝ) / 4 + ε)) (fun hkp => ?_) ?_
  · obtain ⟨-, -, -, k4, -⟩ := hkept F _ o ho hkp
    simp only
    rw [redG_decode B C (DescG.inst x' b o) ⟨hcan, hdef, hb, ho⟩]
    intro cc hcc
    rw [← hNe]
    exact (k4 cc hcc).trans (hN1 x'.Ngen (by omega))
  · simp only
    rw [redG_decode B C (DescG.empty x'.U.card) trivial]
    intro cc hcc
    have h1 := qEmpty_scope_le x'.U.card cc hcc
    have : (cc.scope.card : ℝ) ≤ 1 := by exact_mod_cast h1
    linarith

/-! ### The bounds half -/

/-- **The bounds half of `RedG.EncReductionExplicit`.** For `B, C ≥ 1` and `N_* ≥ 1` there are
`c > 0` and `c_p` such that `redG B C N_*` with the decoder `decG B C` has every property of
`Batch5.Enc.GenSpec` except the identity `enc:eq-reduction` with `0 ≤ Z(𝒬^A) < 2^K`
(`Enc8RedGId.redG_identity_of`). -/
theorem redG_bounds (B C : ℕ) (hB : 1 ≤ B) (hC : 1 ≤ C) (Nstar : ℕ) (hNs : 1 ≤ Nstar) :
    ∃ (c : ℝ) (cp : ℕ), 0 < c ∧
      (∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ x : RedInput, x.Hyp B C → N0 ≤ x.Ngen →
        ∀ w ∈ (redG B C Nstar x).pairs, ∀ cc ∈ (decG B C w.1).cons,
          (cc.scope.card : ℝ) ≤ (x.Ngen : ℝ) ^ ((3 : ℝ) / 4 + ε)) ∧
      ∀ x : RedInput, x.Hyp B C → BndConclG B C c cp x (redG B C Nstar x) := by
  obtain ⟨cK, hcK1, hKb⟩ := KGmax_real B C hC
  obtain ⟨cM, cpM, hcM0, hmain⟩ := bndG_main B C hB hC
  have hKs : (0 : ℝ) ≤ (Ks C Nstar : ℝ) := Nat.cast_nonneg _
  refine ⟨1 + ((Ks C Nstar : ℝ) + 3) + cK + cM,
    (eP C (Ks C Nstar + 1) 1 + eP C 1 1 + eP C 454 (2 * C)) + eP C ⌈3 * cK⌉₊ 3 + cpM,
    by linarith, scope_partG B C hB hC Nstar, fun x h => ?_⟩
  by_cases h0 : x.I0.n0 = 0 ∧ x.μ' = 0
  · rw [show redG B C Nstar x = ⟨1, []⟩ by unfold redG; rw [if_pos h0]]
    exact (bndG_zero x B C).mono x (by linarith) (Nat.zero_le _)
  by_cases hN : x.Ngen < Nstar
  · rw [show redG B C Nstar x = ⟨Ksmall C Nstar x, [(Ksmall C Nstar x,
      [(0, [(codeDG (C := C) (DescG.small (canonX x)), 1)])])]⟩ by
      unfold redG; rw [if_neg h0, if_pos hN]]
    exact (bndG_small hC h h0 hNs hN).mono x (by linarith) (by omega)
  by_cases hE : ¬ NF.Defined (canonX x) ∨ ∃ v, (canonX x).I0.hi v < (canonX x).I0.lo v
  · rw [show redG B C Nstar x = ⟨KGmax (canonX x) C, []⟩ by
      unfold redG; rw [if_neg h0, if_neg hN, if_pos hE]]
    exact (bndG_degen hC h h0 hcK1 hKb).mono x (by linarith) (by omega)
  · rw [show redG B C Nstar x = ⟨KGmax (canonX x) C,
      (extBranches (keyData (canonX x) C) (params (canonX x))).toList.map
      fun b => ((numsG (canonX x) C b (canonX x).μ').H',
        (List.range ((keyData (canonX x) C).D *
        Vmax (keyData (canonX x) C) (params (canonX x)) + 1)).map
          fun F => (F, pairsG (canonX x) C b F))⟩ by
      unfold redG; rw [if_neg h0, if_neg hN, if_neg hE]]
    have hdef : NF.Defined (canonX x) := by by_contra hc; exact hE (Or.inl hc)
    exact (hmain x h h0 (by omega) hdef).mono x (by linarith) (by omega)

end

end PaperII.Batch8.G.Enc8RedG

#print axioms PaperII.Batch8.G.Enc8RedG.redG_bounds
