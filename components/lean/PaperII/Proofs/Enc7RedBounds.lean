import PaperII.Proofs.Enc7RedBoundsReal

/-! # Bounds half of `RedF.EncReductionFixedExplicit`

`redF_bounds`: for `B, C ≥ 1` and every `N_* ≥ 1`, the reduction `redF B C N_*` with the decoder
`decF B C` has every property of `Batch5.Enc.FixedSpec` except the identity `enc:eq-fixed`:
`K ≥ 1`, `0 ≤ Z(𝒬^A) < 2^K` for every pair, (F1), (F2), dyadic coefficients and scopes of at most
`N^{3/4+ε}` variables. It assumes that the decoder decodes the descriptions the reduction outputs
(`DecodesF`), which the identity half needs as well. -/

namespace PaperII.Batch7.Proofs.RedBounds

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.RedF PaperII.Batch7.Proofs

open Classical

noncomputable section

/-- The decoder decodes every description that the reduction outputs. -/
def DecodesF (B C : ℕ) : Prop := ∀ d : Desc C, DescOK B C d → decF B C (codeD d) = build d

/-- The properties of `FixedSpec` for one input and one output, except the identity
`enc:eq-fixed` (and the scope bound, which is asymptotic). -/
def BndConcl (B C : ℕ) (c : ℝ) (cp : ℕ) (x : RedInput) (o : FixedOut) : Prop :=
  1 ≤ o.K ∧
  (∀ A : (Fin x.U.card → Bool) → ℕ, (∀ a, A a < 2 ^ x.μ') →
    ∀ w ∈ o.pairs, 0 ≤ (decF B C w.1).ZA A ∧ (decF B C w.1).ZA A < 2 ^ o.K) ∧
  ((o.pairs.length : ℝ) ≤ (2 : ℝ) ^ (c * ((x.Nfix : ℝ) / Real.logb 2 (x.Nfix + 2) +
        Real.sqrt x.Nfix * x.lamR * Real.logb 2 ((x.Nfix : ℝ) + x.μ' + 2) + 1))) ∧
  (o.K : ℝ) ≤ c * ((x.Nfix : ℝ) * x.lamR + x.μ' + 1) ∧
  o.K ≤ (x.I0.n0 + x.μ' + 1) ^ cp ∧
  ∀ w ∈ o.pairs, Dyadic w.2 ∧ (decF B C w.1).nY = x.U.card ∧ (decF B C w.1).TwoScopes ∧
    ((decF B C w.1).nX : ℝ) ≤ c * (((x.Nfix : ℝ) * (x.lamR : ℝ) ^ 2 + (x.lamR : ℝ) * x.μ') /
      Real.logb 2 (2 * (x.lamR : ℝ)) + 1) ∧
    (decF B C w.1).nX ≤ (x.I0.n0 + x.μ' + 1) ^ cp ∧
    (decF B C w.1).cons.length ≤ (x.I0.n0 + x.μ' + 1) ^ cp ∧
    w.1.length ≤ (x.I0.n0 + x.μ' + 1) ^ cp

variable (x : RedInput)

lemma F1expr_nonneg : 0 ≤ (x.Nfix : ℝ) / Real.logb 2 (x.Nfix + 2) +
    Real.sqrt x.Nfix * x.lamR * Real.logb 2 ((x.Nfix : ℝ) + x.μ' + 2) + 1 := by
  have h1 := one_le_logbN x
  have h2 : 0 ≤ Real.logb 2 ((x.Nfix : ℝ) + x.μ' + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [(Nat.cast_nonneg x.μ' : (0 : ℝ) ≤ x.μ'),
      (Nat.cast_nonneg x.Nfix : (0 : ℝ) ≤ x.Nfix)])
  have : 0 ≤ (x.Nfix : ℝ) / Real.logb 2 (x.Nfix + 2) := by positivity
  positivity

lemma nXexpr_nonneg : 0 ≤ ((x.Nfix : ℝ) * (x.lamR : ℝ) ^ 2 + (x.lamR : ℝ) * x.μ') /
    Real.logb 2 (2 * (x.lamR : ℝ)) + 1 := by
  have := logb_two_lam_pos x
  have : 0 ≤ ((x.Nfix : ℝ) * (x.lamR : ℝ) ^ 2 + (x.lamR : ℝ) * x.μ') /
    Real.logb 2 (2 * (x.lamR : ℝ)) := by positivity
  linarith

lemma BndConcl.mono {B C : ℕ} {c c' : ℝ} {cp cp' : ℕ} {o : FixedOut} (hc : c ≤ c') (hcp : cp ≤ cp')
    (h : BndConcl B C c cp x o) : BndConcl B C c' cp' x o := by
  have hP : 1 ≤ x.I0.n0 + x.μ' + 1 := by omega
  have pw : ∀ v : ℕ, v ≤ (x.I0.n0 + x.μ' + 1) ^ cp → v ≤ (x.I0.n0 + x.μ' + 1) ^ cp' :=
    fun v hv => hv.trans (Nat.pow_le_pow_right hP hcp)
  have hE := F1expr_nonneg x
  have hX := nXexpr_nonneg x
  have hK : (0 : ℝ) ≤ (x.Nfix : ℝ) * x.lamR + x.μ' + 1 := by positivity
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right hc hE)), h4.trans (mul_le_mul_of_nonneg_right hc hK), pw _ h5,
    fun w hw => ?_⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := h6 w hw
  exact ⟨g1, g2, g3, g4.trans (mul_le_mul_of_nonneg_right hc hX), pw _ g5, pw _ g6, pw _ g7⟩

/-! ### Polynomial bounds in `P = n0 + μ' + 1` -/

lemma Qp_le_P {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) :
    Qp x ≤ 5 * (x.I0.n0 + x.μ' + 1) ^ C := by
  have hN := Nfix_le x h
  set P := x.I0.n0 + x.μ' + 1
  have h1 : P ≤ P ^ C := Nat.le_self_pow (by omega) _
  have h2 : x.I0.n0 ^ C ≤ P ^ C := Nat.pow_le_pow_left (by omega) _
  have h3 : 1 ≤ P ^ C := Nat.one_le_pow _ _ (by omega)
  unfold Qp; omega

/-- The exponent of `P` for a bound `K Q^a`. -/
abbrev eP (C K a : ℕ) : ℕ := K * 5 ^ a + C * a

lemma poly_P {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) (hP : 2 ≤ x.I0.n0 + x.μ' + 1) {v K a : ℕ}
    (hv : v ≤ K * Qp x ^ a) : v ≤ (x.I0.n0 + x.μ' + 1) ^ eP C K a := by
  set P := x.I0.n0 + x.μ' + 1
  have h1 : Qp x ^ a ≤ (5 * P ^ C) ^ a := Nat.pow_le_pow_left (Qp_le_P x hC h) a
  have h2 : K * 5 ^ a ≤ P ^ (K * 5 ^ a) :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hP _)
  calc v ≤ K * (5 * P ^ C) ^ a := hv.trans (Nat.mul_le_mul_left _ h1)
    _ = (K * 5 ^ a) * P ^ (C * a) := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ P ^ (K * 5 ^ a) * P ^ (C * a) := Nat.mul_le_mul_right _ h2
    _ = _ := by rw [← pow_add]

lemma canonX_ellR : ellR (canonX x) = ellR x := by
  unfold ellR; rw [canonX_r]; rfl

lemma canonX_Qp : Qp (canonX x) = Qp x := by unfold Qp; rw [canonX_Nfix]; rfl

lemma P_two (h : ¬ (x.I0.n0 = 0 ∧ x.μ' = 0)) : 2 ≤ x.I0.n0 + x.μ' + 1 := by omega

lemma k_le_Qp : x.U.card ≤ 1 * Qp x ^ 1 := by
  have := k_le x; unfold k at this; rw [pow_one]; unfold Qp RedInput.Nfix; omega

lemma k_le_nXbound {c : ℝ} (hc : 2 ≤ c) :
    (x.U.card : ℝ) ≤ c * (((x.Nfix : ℝ) * (x.lamR : ℝ) ^ 2 + (x.lamR : ℝ) * x.μ') /
      Real.logb 2 (2 * (x.lamR : ℝ)) + 1) := by
  have h1 := N_le_nXbound x
  have h2 : (x.U.card : ℝ) ≤ x.Nfix := by
    have := k_le x; unfold k at this; exact_mod_cast (by unfold RedInput.Nfix; omega)
  have h3 := nXexpr_nonneg x
  nlinarith

lemma one_le_two_rpow_mul {c E : ℝ} (hc : 0 ≤ c) (hE : 0 ≤ E) : (1 : ℝ) ≤ (2 : ℝ) ^ (c * E) :=
  Real.one_le_rpow (by norm_num) (mul_nonneg hc hE)

/-! ### The branches of `redF` -/

lemma bnd_zero (B C : ℕ) : BndConcl B C 1 0 x ⟨1, []⟩ := by
  refine ⟨le_rfl, fun A _ w hw => by simp [FixedOut.pairs] at hw, ?_, ?_, by simp,
    fun w hw => by simp [FixedOut.pairs] at hw⟩
  · simp only [FixedOut.pairs, List.flatMap_nil, List.length_nil, Nat.cast_zero]; positivity
  · have : (0 : ℝ) ≤ (x.Nfix : ℝ) * x.lamR + x.μ' := by positivity
    push_cast; linarith

lemma Ks_pos {C Nstar : ℕ} (hN : 1 ≤ Nstar) :
    1 ≤ ⌈(Nstar : ℝ) * Real.logb 2 ((Nstar : ℝ) ^ C + 2)⌉₊ := by
  apply Nat.one_le_iff_ne_zero.2
  rw [Ne, Nat.ceil_eq_zero, not_le]
  have h0 : (0 : ℝ) ≤ (Nstar : ℝ) ^ C := by positivity
  have h1 : (0 : ℝ) < Real.logb 2 ((Nstar : ℝ) ^ C + 2) :=
    Real.logb_pos (by norm_num) (by linarith)
  have : (1 : ℝ) ≤ Nstar := by exact_mod_cast hN
  exact mul_pos (by linarith) h1

/-- The constant `⌈N_* log₂(N_*^C + 2)⌉` of *Small `N`*. -/
abbrev Ks (C Nstar : ℕ) : ℕ := ⌈(Nstar : ℝ) * Real.logb 2 ((Nstar : ℝ) ^ C + 2)⌉₊

lemma bnd_small {B C Nstar : ℕ} (hC : 1 ≤ C) (hdec : DecodesF B C) (hNs : 1 ≤ Nstar)
    (h : x.Hyp B C) (hz : ¬ (x.I0.n0 = 0 ∧ x.μ' = 0)) (hN : x.Nfix < Nstar) :
    BndConcl B C ((Ks C Nstar : ℝ) + 3)
      (eP C (Ks C Nstar + 1) 1 + eP C 1 1 + eP C 454 (2 * C)) x
      ⟨Ksmall C Nstar x, [(0, [(codeD (C := C) (Desc.small (canonX x)), 1)])]⟩ := by
  set x' := canonX x
  have h' := hyp_canonX x h
  have hd : decF B C (codeD (C := C) (Desc.small x')) = smallInst x' :=
    hdec (Desc.small x') (OrderInst.canon_canonical _)
  have hpairs : FixedOut.pairs ⟨Ksmall C Nstar x, [(0, [(codeD (C := C) (Desc.small x'), 1)])]⟩ =
      [(codeD (C := C) (Desc.small x'), 1)] := by simp [FixedOut.pairs]
  have hP := P_two x hz
  set cp := eP C (Ks C Nstar + 1) 1 + eP C 1 1 + eP C 454 (2 * C)
  have pw : ∀ e v, e ≤ cp → v ≤ (x.I0.n0 + x.μ' + 1) ^ e → v ≤ (x.I0.n0 + x.μ' + 1) ^ cp :=
    fun e v he hv => hv.trans (Nat.pow_le_pow_right (by omega) he)
  have hKs : 1 ≤ Ks C Nstar := Ks_pos (C := C) hNs
  have hKdef : Ksmall C Nstar x = x.μ' + Ks C Nstar := rfl
  have hc0 : (0 : ℝ) ≤ (Ks C Nstar : ℝ) + 3 := by positivity
  refine ⟨by show 1 ≤ Ksmall C Nstar x; omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA w hw
    rw [hpairs, List.mem_singleton] at hw
    subst hw
    rw [hd]
    exact smallInst_ZA_bounds x' h' (by rw [canonX_Nfix]; exact hN) A hA
  · rw [hpairs]
    simpa using one_le_two_rpow_mul hc0 (F1expr_nonneg x)
  · show ((x.μ' + Ks C Nstar : ℕ) : ℝ) ≤ _
    have : (0 : ℝ) ≤ (x.Nfix : ℝ) * x.lamR := by positivity
    have : (0 : ℝ) ≤ x.μ' := by positivity
    push_cast; nlinarith
  · refine pw _ _ (by omega) (poly_P x hC h hP (K := Ks C Nstar + 1) (a := 1) ?_)
    show x.μ' + Ks C Nstar ≤ _
    rw [pow_one]; unfold Qp
    nlinarith
  · intro w hw
    rw [hpairs, List.mem_singleton] at hw
    subst hw
    rw [hd]
    refine ⟨⟨0, 1, by norm_num⟩, rfl, smallInst_twoScopes x', ?_, ?_, ?_, ?_⟩
    · have : (0 : ℝ) ≤ Ks C Nstar := by positivity
      exact k_le_nXbound x (by linarith)
    · exact pw _ _ (by omega) (poly_P x hC h hP (k_le_Qp x))
    · show 1 ≤ _; exact Nat.one_le_pow _ _ (by omega)
    · have := codeD_small_len x' hC h'
      rw [canonX_Qp] at this
      exact pw _ _ (by omega) (poly_P x hC h hP this)

lemma Kf_pos (C : ℕ) : 1 ≤ Kf x C := by
  unfold Kf R1; omega

lemma bnd_degen {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) (hz : ¬ (x.I0.n0 = 0 ∧ x.μ' = 0)) :
    BndConcl B C ((144 * K0 B C + 7 : ℕ) : ℝ) (eP C (72 * K0 B C + 7) 2) x
      ⟨Kf (canonX x) C, []⟩ := by
  have h' := hyp_canonX x h
  refine ⟨Kf_pos _ C, fun A _ w hw => by simp [FixedOut.pairs] at hw, ?_, ?_, ?_,
    fun w hw => by simp [FixedOut.pairs] at hw⟩
  · simp only [FixedOut.pairs, List.flatMap_nil, List.length_nil, Nat.cast_zero]; positivity
  · have := Kf_real (canonX x) hC h'
    rwa [canonX_Nfix, canonX_lamR] at this
  · have := Kf_Q (canonX x) hC h'
    rw [canonX_Qp] at this
    exact poly_P x hC h (P_two x hz) this

/-! ### The main branch -/

/-- The constant of `enc:parameters-fixed`. -/
def cPar (B C : ℕ) (hB : 1 ≤ B) (hC : 1 ≤ C) : ℝ := Classical.choose (encParametersFixedM B C hB hC)

lemma cPar_spec (B C : ℕ) (hB : 1 ≤ B) (hC : 1 ≤ C) :
    0 < cPar B C hB hC ∧ ∀ x : RedInput, PFHyp B C x →
    (∀ (F : ℕ) (s : Bool) (E : ℕ), ∀ o ∈ outerSet x C B, Kept x C F s E o →
      (Qo x C o).nY = k x ∧ (Qo x C o).TwoScopes ∧
      ((Qo x C o).nX : ℝ) ≤ cPar B C hB hC * (((x.Nfix : ℝ) * (x.lamR : ℝ) ^ 2 +
        (x.lamR : ℝ) * x.μ') / Real.logb 2 (2 * (x.lamR : ℝ)) + 1) ∧
      (∀ cc ∈ (Qo x C o).cons, (cc.scope.card : ℝ) ≤
        cPar B C hB hC * ((x.Nfix : ℝ) + 1) ^ ((3 : ℝ) / 4) * ((ellR x : ℝ) + 1) ^ cPar B C hB hC) ∧
      ((Qo x C o).cons.length : ℝ) ≤ cPar B C hB hC * ((x.I0.n0 : ℝ) + x.μ' + 1) ^ cPar B C hB hC) ∧
    ((outerSet x C B).card : ℝ) ≤ (2 : ℝ) ^ (cPar B C hB hC * ((x.Nfix : ℝ) / ellR x +
      Real.sqrt x.Nfix * x.lamR * Real.logb 2 ((x.Nfix : ℝ) + x.μ' + 2) + 1)) :=
  Classical.choose_spec (encParametersFixedM B C hB hC)

/-- The constant of the classes factor. -/
abbrev KC (B C : ℕ) : ℕ := (10 * (max B 2) ^ 2 * (C + 2) + 1) * (2 * (23 * K0 B C + 3))

/-- The real constant of the main branch. -/
abbrev cMain (B C : ℕ) (hB : 1 ≤ B) (hC : 1 ≤ C) : ℝ :=
  ((144 * K0 B C + 7 : ℕ) : ℝ) + (cPar B C hB hC * (C + 2) + cPar B C hB hC + (4 : ℕ) + (KC B C : ℕ)) +
    cPar B C hB hC + 2

/-- The exponent of the main branch. -/
abbrev cpMain (B C : ℕ) (hB : 1 ≤ B) (hC : 1 ≤ C) : ℕ :=
  eP C (72 * K0 B C + 7) 2 + eP C ⌈3 * cPar B C hB hC⌉₊ 3 + 2 * ⌈cPar B C hB hC⌉₊ + eP C 1 1 +
    eP C (KI B C) (aI C B) + eP C 6 1

lemma nX_nat_of_real {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) {c1 : ℝ} (hc1 : 0 < c1) {v : ℕ}
    (hv : (v : ℝ) ≤ c1 * (((x.Nfix : ℝ) * (x.lamR : ℝ) ^ 2 + (x.lamR : ℝ) * x.μ') /
      Real.logb 2 (2 * (x.lamR : ℝ)) + 1)) : v ≤ ⌈3 * c1⌉₊ * Qp x ^ 3 := by
  have hl1 := logb_two_lam_pos x
  have hQ := Q_two x hC h
  have hl := lam_Q x hC h
  rw [pow_one, one_mul] at hl
  have hQr : (2 : ℝ) ≤ Qp x := by exact_mod_cast hQ
  have hlr : (x.lamR : ℝ) ≤ Qp x := by exact_mod_cast hl
  have hNr : (x.Nfix : ℝ) ≤ Qp x := by exact_mod_cast (show x.Nfix ≤ Qp x by unfold Qp; omega)
  have hμr : (x.μ' : ℝ) ≤ Qp x := by exact_mod_cast (show x.μ' ≤ Qp x by unfold Qp; omega)
  have hnum : 0 ≤ (x.Nfix : ℝ) * (x.lamR : ℝ) ^ 2 + (x.lamR : ℝ) * x.μ' := by positivity
  have h1 : ((x.Nfix : ℝ) * (x.lamR : ℝ) ^ 2 + (x.lamR : ℝ) * x.μ') /
      Real.logb 2 (2 * (x.lamR : ℝ)) ≤ (x.Nfix : ℝ) * (x.lamR : ℝ) ^ 2 + (x.lamR : ℝ) * x.μ' :=
    div_le_self hnum hl1
  have h2 : (x.Nfix : ℝ) * (x.lamR : ℝ) ^ 2 + (x.lamR : ℝ) * x.μ' + 1 ≤ 3 * (Qp x : ℝ) ^ 3 := by
    have a1 : (x.Nfix : ℝ) * (x.lamR : ℝ) ^ 2 ≤ (Qp x : ℝ) ^ 3 := by
      have : (x.lamR : ℝ) ^ 2 ≤ (Qp x : ℝ) ^ 2 := by gcongr
      calc (x.Nfix : ℝ) * (x.lamR : ℝ) ^ 2 ≤ (Qp x : ℝ) * (Qp x : ℝ) ^ 2 := by gcongr
        _ = _ := by ring
    have a2 : (x.lamR : ℝ) * x.μ' ≤ (Qp x : ℝ) ^ 3 := by
      calc (x.lamR : ℝ) * x.μ' ≤ (Qp x : ℝ) * Qp x := by gcongr
        _ ≤ (Qp x : ℝ) ^ 3 := by nlinarith
    have a3 : (1 : ℝ) ≤ (Qp x : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    linarith
  have h3 : (v : ℝ) ≤ 3 * c1 * (Qp x : ℝ) ^ 3 := by nlinarith
  have h4 : (v : ℝ) ≤ (⌈3 * c1⌉₊ : ℝ) * (Qp x : ℝ) ^ 3 :=
    h3.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  exact_mod_cast h4

lemma cons_nat_of_real (hP2 : 2 ≤ x.I0.n0 + x.μ' + 1) {c1 : ℝ} {v : ℕ}
    (hv : (v : ℝ) ≤ c1 * ((x.I0.n0 : ℝ) + x.μ' + 1) ^ c1) :
    v ≤ (x.I0.n0 + x.μ' + 1) ^ (2 * ⌈c1⌉₊) := by
  set P := x.I0.n0 + x.μ' + 1
  have hP : (1 : ℝ) ≤ P := by exact_mod_cast (show 1 ≤ P by omega)
  have h1 : ((x.I0.n0 : ℝ) + x.μ' + 1) ^ c1 ≤ (P : ℝ) ^ (⌈c1⌉₊ : ℝ) := by
    have : ((x.I0.n0 : ℝ) + x.μ' + 1) = P := by unfold P; push_cast; ring
    rw [this]; exact Real.rpow_le_rpow_of_exponent_le hP (Nat.le_ceil _)
  rw [Real.rpow_natCast] at h1
  have h2 : (v : ℝ) ≤ (⌈c1⌉₊ : ℝ) * (P : ℝ) ^ ⌈c1⌉₊ :=
    hv.trans (mul_le_mul (Nat.le_ceil _) h1 (by positivity) (by positivity))
  have h3 : v ≤ ⌈c1⌉₊ * P ^ ⌈c1⌉₊ := by exact_mod_cast h2
  have h4 : ⌈c1⌉₊ ≤ P ^ ⌈c1⌉₊ :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hP2 _)
  calc v ≤ ⌈c1⌉₊ * P ^ ⌈c1⌉₊ := h3
    _ ≤ P ^ ⌈c1⌉₊ * P ^ ⌈c1⌉₊ := Nat.mul_le_mul_right _ h4
    _ = _ := by rw [← pow_add, two_mul]

lemma mem_pairs_main {B C K m : ℕ} {w : Word × ℚ}
    (hw : w ∈ FixedOut.pairs ⟨K, (List.range m).map fun F => (F, pairsF B C x F)⟩) :
    ∃ F, w ∈ pairsF B C x F := by
  unfold FixedOut.pairs at hw
  obtain ⟨cl, hcl, hw⟩ := List.mem_flatMap.1 hw
  obtain ⟨F, -, rfl⟩ := List.mem_map.1 hcl
  exact ⟨F, hw⟩

lemma canonX_mu : (canonX x).μ' = x.μ' := rfl

lemma canonX_n0 : (canonX x).I0.n0 = x.I0.n0 := rfl

lemma qEmpty_cons_le (k' : ℕ) : (NF.qEmpty k').cons.length ≤ k' + 1 := by
  by_cases hk : k' = 0 <;> simp [NF.qEmpty, hk]

lemma bnd_main {B C : ℕ} (hB : 1 ≤ B) (hC : 1 ≤ C) (hdec : DecodesF B C)
    (h : x.Hyp B C) (hz : ¬ (x.I0.n0 = 0 ∧ x.μ' = 0)) (hN1 : 1 ≤ x.Nfix)
    (hdef : NF.Defined (canonX x)) :
    BndConcl B C (cMain B C hB hC) (cpMain B C hB hC) x
      ⟨Kf (canonX x) C, (List.range (D (canonX x) C * nV (canonX x) + 1)).map
        fun F => (F, pairsF B C (canonX x) F)⟩ := by
  set x' := canonX x with hx'
  have h' := hyp_canonX x h
  have hpf : PFHyp B C x' := ⟨h', hdef⟩
  obtain ⟨hc1, hspec⟩ := cPar_spec B C hB hC
  obtain ⟨hkept, hcard⟩ := hspec x' hpf
  have hP := P_two x hz
  set cp := cpMain B C hB hC
  have pw : ∀ e v, e ≤ cp → v ≤ (x.I0.n0 + x.μ' + 1) ^ e → v ≤ (x.I0.n0 + x.μ' + 1) ^ cp :=
    fun e v he hv => hv.trans (Nat.pow_le_pow_right (by omega) he)
  have hE := F1expr_nonneg x
  have hX := nXexpr_nonneg x
  have hKe : (0 : ℝ) ≤ (x.Nfix : ℝ) * x.lamR + x.μ' + 1 := by positivity
  have hC0 : (0 : ℝ) ≤ C := by positivity
  have hKC0 : (0 : ℝ) ≤ ((KC B C : ℕ) : ℝ) := by positivity
  have hK00 : (0 : ℝ) ≤ ((144 * K0 B C + 7 : ℕ) : ℝ) := by positivity
  have hcF : (cPar B C hB hC) * (C + 2) + (cPar B C hB hC) + (4 : ℕ) + (KC B C : ℕ) ≤ cMain B C hB hC := by
    unfold cMain; nlinarith
  have hcK : ((144 * K0 B C + 7 : ℕ) : ℝ) ≤ cMain B C hB hC := by
    unfold cMain; nlinarith
  have hc1M : (cPar B C hB hC) ≤ cMain B C hB hC := by unfold cMain; nlinarith
  have hc2M : (2 : ℝ) ≤ cMain B C hB hC := by unfold cMain; nlinarith
  have hcan : x'.I0.Canonical := OrderInst.canon_canonical _
  refine ⟨Kf_pos _ C, ?_, ?_, ?_, ?_, ?_⟩
  · -- `0 ≤ Z < 2^K`
    intro A hA w hw
    obtain ⟨F, hw⟩ := mem_pairs_main x' hw
    obtain ⟨o, ho, ⟨s, E, hk, rfl⟩ | rfl⟩ := mem_pairsF x' hw
    · rw [hdec (Desc.inst x' o) ⟨hcan, ho⟩]
      exact Qo_ZA_bounds x' hpf A hA ho hk
    · rw [hdec (Desc.empty (k x')) trivial]
      show 0 ≤ (NF.qEmpty (k x')).ZA A ∧ (NF.qEmpty (k x')).ZA A < 2 ^ Kf x' C
      rw [qEmpty_ZA]; exact ⟨le_rfl, by positivity⟩
  · -- (F1)
    rw [length_pairs_main x' B C]
    have hX : (D x' C * nV x' + 1) * (2 * ((E1 x' C + 1) * (outerSet x' C B).card)) ≤
        KC B C * Qp x' ^ 4 * (outerSet x' C B).card := by
      have := classes_Q x' hC h'
      calc _ = (D x' C * nV x' + 1) * (2 * (E1 x' C + 1)) * (outerSet x' C B).card := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ this
    have := pairs_real x' hC h' (by rw [canonX_Nfix]; exact hN1) hc1 hX hcard
    rw [canonX_Nfix, canonX_lamR, canonX_mu] at this
    push_cast at this ⊢
    refine this.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right ?_ hE))
    exact_mod_cast hcF
  · -- `K = O(Nλ + μ')`
    have := Kf_real x' hC h'
    rw [canonX_Nfix, canonX_lamR] at this
    exact this.trans (mul_le_mul_of_nonneg_right hcK hKe)
  · have := Kf_Q x' hC h'
    rw [canonX_Qp] at this
    exact pw _ _ (by unfold cp cpMain; omega) (poly_P x hC h hP this)
  · intro w hw
    obtain ⟨F, hw⟩ := mem_pairs_main x' hw
    obtain ⟨o, ho, ⟨s, E, hk, rfl⟩ | rfl⟩ := mem_pairsF x' hw
    · rw [hdec (Desc.inst x' o) ⟨hcan, ho⟩]
      show Dyadic (sgn s / 2 ^ E) ∧ (Qo x' C o).nY = x.U.card ∧ (Qo x' C o).TwoScopes ∧ _
      obtain ⟨k1, k2, k3, -, k5⟩ := hkept F s E o ho hk
      rw [canonX_Nfix, canonX_lamR, canonX_mu] at k3
      rw [canonX_n0, canonX_mu] at k5
      refine ⟨⟨E, if s then -1 else 1, by cases s <;> simp [sgn]⟩, k1, k2,
        k3.trans (mul_le_mul_of_nonneg_right hc1M hX), ?_, ?_, ?_⟩
      · exact pw _ _ (by unfold cp cpMain; omega) (poly_P x hC h hP (nX_nat_of_real x hC h hc1 k3))
      · exact pw _ _ (by unfold cp cpMain; omega) (cons_nat_of_real x hP k5)
      · have := codeD_inst_len x' hC h' ho
        rw [canonX_Qp] at this
        exact pw _ _ (by unfold cp cpMain; omega) (poly_P x hC h hP this)
    · rw [hdec (Desc.empty (k x')) trivial]
      show Dyadic 0 ∧ (NF.qEmpty (k x')).nY = x.U.card ∧ (NF.qEmpty (k x')).TwoScopes ∧ _
      refine ⟨⟨0, 0, by simp⟩, rfl, qEmpty_twoScopes _, k_le_nXbound x hc2M, ?_, ?_, ?_⟩
      · exact pw _ _ (by unfold cp cpMain; omega) (poly_P x hC h hP (k_le_Qp x))
      · have h1 := qEmpty_cons_le (k x')
        have e : k x' = x.U.card := rfl
        have h2 : x.U.card + 1 ≤ 1 * Qp x ^ 1 := by
          have := k_le x; unfold k at this; rw [pow_one]; unfold Qp RedInput.Nfix; omega
        exact pw _ _ (by unfold cp cpMain; omega) (poly_P x hC h hP (K := 1) (a := 1)
          (by show (NF.qEmpty (k x')).cons.length ≤ _; omega))
      · have h1 := codeD_empty_len (C := C) (k x')
        have e : k x' = x.U.card := rfl
        have h2 := k_le_Qp x
        have : 2 ≤ Qp x ^ 1 := by have := Q_two x hC h; rw [pow_one]; omega
        exact pw _ _ (by unfold cp cpMain; omega) (poly_P x hC h hP (K := 6) (a := 1)
          (by show (codeD (C := C) (Desc.empty (k x'))).length ≤ _; omega))

lemma qEmpty_scope_le (k' : ℕ) : ∀ cc ∈ (NF.qEmpty k').cons, cc.scope.card ≤ 1 := by
  show ∀ cc : BoolConstraint k' ℤ, cc ∈ (if k' = 0 then [⟨∅, fun _ => 0⟩] else
    List.ofFn fun i : Fin k' => (⟨{i}, fun _ => 0⟩ : BoolConstraint k' ℤ)) → cc.scope.card ≤ 1
  intro cc hcc
  by_cases hk : k' = 0
  · rw [if_pos hk, List.mem_singleton] at hcc
    subst hcc; simp
  · rw [if_neg hk, List.mem_ofFn] at hcc
    obtain ⟨i, rfl⟩ := hcc
    simp

/-! ### Scopes -/

lemma scope_part {B C : ℕ} (hB : 1 ≤ B) (hC : 1 ≤ C) (hdec : DecodesF B C) (Nstar : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ x : RedInput, x.Hyp B C → N0 ≤ x.Nfix →
      ∀ w ∈ (redF B C Nstar x).pairs, ∀ cc ∈ (decF B C w.1).cons,
        (cc.scope.card : ℝ) ≤ (x.Nfix : ℝ) ^ ((3 : ℝ) / 4 + ε) := by
  intro ε hε
  obtain ⟨hc1, hspec⟩ := cPar_spec B C hB hC
  obtain ⟨N1, hN12, hN1⟩ := scope_asymp hc1 hε
  refine ⟨max Nstar N1, fun x h hN w hw => ?_⟩
  have hNs : Nstar ≤ x.Nfix := le_trans (le_max_left _ _) hN
  have hN2 : N1 ≤ x.Nfix := le_trans (le_max_right _ _) hN
  have hone : (1 : ℝ) ≤ (x.Nfix : ℝ) ^ ((3 : ℝ) / 4 + ε) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ x.Nfix by omega)) (by positivity)
  by_cases hz : x.I0.n0 = 0 ∧ x.μ' = 0
  · rw [redF_zero x hz] at hw; simp [FixedOut.pairs] at hw
  have hNs' : ¬ x.Nfix < Nstar := by omega
  by_cases hd : ¬ NF.Defined (canonX x) ∨ ∃ v, (canonX x).I0.hi v < (canonX x).I0.lo v
  · rw [redF_degen x hz hNs' hd] at hw; simp [FixedOut.pairs] at hw
  rw [redF_main x hz hNs' hd] at hw
  have hdef : NF.Defined (canonX x) := by by_contra hc; exact hd (Or.inl hc)
  set x' := canonX x
  have h' := hyp_canonX x h
  have hpf : PFHyp B C x' := ⟨h', hdef⟩
  obtain ⟨hkept, -⟩ := hspec x' hpf
  obtain ⟨F, hw⟩ := mem_pairs_main x' hw
  obtain ⟨o, ho, ⟨s, E, hk, rfl⟩ | rfl⟩ := mem_pairsF x' hw
  · show ∀ cc ∈ (decF B C (codeD (C := C) (Desc.inst x' o))).cons, _
    rw [hdec (Desc.inst x' o) ⟨OrderInst.canon_canonical _, ho⟩]
    intro cc hcc
    have := (hkept F s E o ho hk).2.2.2.1 cc hcc
    rw [canonX_Nfix, canonX_ellR] at this
    exact this.trans (hN1 x hN2)
  · show ∀ cc ∈ (decF B C (codeD (C := C) (Desc.empty (k x')))).cons, _
    rw [hdec (Desc.empty (k x')) trivial]
    intro cc hcc
    have := qEmpty_scope_le (k x') cc hcc
    have : (cc.scope.card : ℝ) ≤ 1 := by exact_mod_cast this
    linarith

/-! ### The bounds half -/

/-- The real constant of the bounds half. -/
abbrev cRed (B C Nstar : ℕ) (hB : 1 ≤ B) (hC : 1 ≤ C) : ℝ :=
  1 + ((Ks C Nstar : ℝ) + 3) + ((144 * K0 B C + 7 : ℕ) : ℝ) + cMain B C hB hC

/-- The exponent of the bounds half. -/
abbrev cpRed (B C Nstar : ℕ) (hB : 1 ≤ B) (hC : 1 ≤ C) : ℕ :=
  (eP C (Ks C Nstar + 1) 1 + eP C 1 1 + eP C 454 (2 * C)) + eP C (72 * K0 B C + 7) 2 +
    cpMain B C hB hC

/-- **The bounds half of `RedF.EncReductionFixedExplicit`.** For `B, C ≥ 1`, assuming that the
decoder `decF B C` decodes the descriptions that the reduction outputs (`DecodesF`), for every
`N_* ≥ 1` there are `c > 0` and `c_p` such that `redF B C N_*` has all properties of
`Batch5.Enc.FixedSpec` except the identity `enc:eq-fixed`: scopes of at most `N^{3/4+ε}`
variables for `N` large, and for every input meeting the hypotheses, `K ≥ 1`,
`0 ≤ Z(𝒬^A) < 2^K` for every pair, (F1), (F2) and dyadic coefficients (`BndConcl`). -/
theorem redF_bounds (B C : ℕ) (hB : 1 ≤ B) (hC : 1 ≤ C) (hdec : DecodesF B C) (Nstar : ℕ)
    (hNs : 1 ≤ Nstar) : ∃ (c : ℝ) (cp : ℕ), 0 < c ∧
      (∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ x : RedInput, x.Hyp B C → N0 ≤ x.Nfix →
        ∀ w ∈ (redF B C Nstar x).pairs, ∀ cc ∈ (decF B C w.1).cons,
          (cc.scope.card : ℝ) ≤ (x.Nfix : ℝ) ^ ((3 : ℝ) / 4 + ε)) ∧
      ∀ x : RedInput, x.Hyp B C → BndConcl B C c cp x (redF B C Nstar x) := by
  have hc1 := (cPar_spec B C hB hC).1
  have hKs : (0 : ℝ) ≤ Ks C Nstar := by positivity
  have hK0 : (0 : ℝ) ≤ ((144 * K0 B C + 7 : ℕ) : ℝ) := by positivity
  have hM : 0 ≤ cMain B C hB hC := by unfold cMain; positivity
  refine ⟨cRed B C Nstar hB hC, cpRed B C Nstar hB hC, by unfold cRed; positivity,
    scope_part hB hC hdec Nstar, fun x h => ?_⟩
  by_cases hz : x.I0.n0 = 0 ∧ x.μ' = 0
  · rw [redF_zero x hz]
    exact (bnd_zero x B C).mono x (by unfold cRed; linarith) (Nat.zero_le _)
  by_cases hN : x.Nfix < Nstar
  · rw [redF_small x hz hN]
    exact (bnd_small x hC hdec hNs h hz hN).mono x (by unfold cRed; linarith)
      (by unfold cpRed; omega)
  by_cases hd : ¬ NF.Defined (canonX x) ∨ ∃ v, (canonX x).I0.hi v < (canonX x).I0.lo v
  · rw [redF_degen x hz hN hd]
    exact (bnd_degen x hC h hz).mono x (by unfold cRed; linarith) (by unfold cpRed; omega)
  · rw [redF_main x hz hN hd]
    have hdef : NF.Defined (canonX x) := by by_contra hc; exact hd (Or.inl hc)
    exact (bnd_main x hB hC hdec h hz (by omega) hdef).mono x (by unfold cRed; linarith)
      (by unfold cpRed; omega)

/-- **Assembly**: the bounds half together with decoding and the identity `enc:eq-fixed` gives
`RedF.EncReductionFixedExplicit`. -/
theorem encReductionFixedExplicit_of
    (hdec : ∀ B C : ℕ, 1 ≤ B → 1 ≤ C → DecodesF B C)
    (hid : ∀ B C : ℕ, 1 ≤ B → 1 ≤ C → ∃ N0 : ℕ, ∀ Nstar : ℕ, N0 ≤ Nstar →
      ∀ x : RedInput, x.Hyp B C → ∀ A : (Fin x.U.card → Bool) → ℕ, (∀ a, A a < 2 ^ x.μ') →
        x.ZA A = (fixedRHS (redF B C Nstar x) fun w => (decF B C w).ZA A : ℚ)) :
    RedF.EncReductionFixedExplicit := by
  intro B C hB hC
  obtain ⟨N0, hN0⟩ := hid B C hB hC
  refine ⟨max N0 1, fun Nstar hNs => ?_⟩
  obtain ⟨c, cp, hc, hscope, hx⟩ :=
    redF_bounds B C hB hC (hdec B C hB hC) Nstar (le_trans (le_max_right _ _) hNs)
  refine ⟨c, cp, hc, hscope, fun x h => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx x h
  exact ⟨h1, fun A hA => ⟨hN0 Nstar (le_trans (le_max_left _ _) hNs) x h A hA, h2 A hA⟩,
    h3, h4, h5, h6⟩

end

end PaperII.Batch7.Proofs.RedBounds

#print axioms PaperII.Batch7.Proofs.RedBounds.redF_bounds
#print axioms PaperII.Batch7.Proofs.RedBounds.encReductionFixedExplicit_of
