module

public import RingCSP.SpecSteps
public import RingCSP.Steps.S05LocEq
public import RingCSP.Steps.S06LocDelta
public import RingCSP.Rcsp.PcN1Mono
public import RingCSP.Rcsp.PcO1Vop

@[expose] public section

namespace RingCSP.Steps

open Finset MvPolynomial RingCSPSpecSteps RingCSP.Rcsp RingCSP.Rcsp.Pc

private lemma FILE_mwt_pos {d : ℕ →₀ ℕ} (hd : d ≠ 0) : 0 < mwt d := by
  have hex : ∃ i, d i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hd (Finsupp.ext fun i => by simpa using h i)
  obtain ⟨i, hi⟩ := hex
  unfold mwt
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_pos' (fun j _ => Nat.zero_le _) ⟨i, Finsupp.mem_support_iff.2 hi, ?_⟩
  rw [smul_eq_mul]
  unfold wt
  exact Nat.mul_pos (Nat.pos_of_ne_zero hi) (Nat.succ_pos i)

/-- Elements of `V_0` are constants. -/
private lemma FILE_eq_C {p : V} (hp : p ∈ VE 0) : p = C (p.coeff 0) := by
  ext d
  rw [MvPolynomial.coeff_C]
  split_ifs with h
  · subst h
    rfl
  · by_contra hc
    have hm : mwt d = 0 := (mem_VE_iff 0 p).mp hp d (MvPolynomial.mem_support_iff.mpr hc)
    have := FILE_mwt_pos (Ne.symm h)
    omega

/-- The monomials of weight `E`. -/
private abbrev FILE_Gen (E : ℕ) : Set V := {x | ∃ m : ℕ →₀ ℕ, mwt m = E ∧ x = monomial m 1}

private lemma FILE_span (E : ℕ) (a : V) (ha : a ∈ VE E) :
    a ∈ Submodule.span ℚ (FILE_Gen E) := by
  rw [MvPolynomial.as_sum a]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hw : mwt m = E := (mem_VE_iff E a).mp ha m hm
  have hmono : monomial m (a.coeff m) = a.coeff m • monomial m (1 : ℚ) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hmono]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hw, rfl⟩)

/-- The two coefficientwise identities of `lem:locality` for a pair `(a, b)`. -/
private abbrev FILE_Pr (h' h : ℕ) (a b : V) : Prop :=
  (∀ P Q : ℤ, locL (h' + h) a h' b h P Q = locR (h' + h) a h' b h P Q) ∧
    ∀ P Q : ℤ, locL (h' + h - 1) a h' b h P Q - locR (h' + h - 1) a h' b h P Q =
      if P + Q = -1 then (vop a (-(h : ℤ)) b).coeff 0 • LinearMap.id else 0

private lemma FILE_tpow (μ ν : Multiset ℕ) (hμ : PosParts μ) (hν : PosParts ν) (h' h : ℕ)
    (hh' : μ.sum = h') (hh : ν.sum = h) (h1 : 1 ≤ h' + h) : FILE_Pr h' h (tpowM μ) (tpowM ν) := by
  subst hh' hh
  exact ⟨fun P Q => loc_mono_eq μ ν hμ hν h1 P Q, fun P Q => loc_mono_delta μ ν hμ hν h1 P Q⟩

private lemma FILE_mono (m m' : ℕ →₀ ℕ) (h' h : ℕ) (hm : mwt m = h') (hm' : mwt m' = h)
    (h1 : 1 ≤ h' + h) : FILE_Pr h' h (monomial m 1) (monomial m' 1) := by
  obtain ⟨e1, p1, s1⟩ := monomial_one_eq_tpowM m
  obtain ⟨e2, p2, s2⟩ := monomial_one_eq_tpowM m'
  rw [e1, e2]
  exact FILE_tpow _ _ p1 p2 h' h (s1.trans hm) (s2.trans hm') h1

private lemma FILE_vop_zero (r : ℤ) : vop (0 : V) r = 0 := by
  simpa using vop_smul (0 : ℚ) (0 : V) r

private lemma FILE_locL_add_left (N h' h : ℕ) (a a' b : V) (P Q : ℤ) :
    locL N (a + a') h' b h P Q = locL N a h' b h P Q + locL N a' h' b h P Q := by
  simp only [locL, vop_add, LinearMap.add_comp, smul_add, Finset.sum_add_distrib]

private lemma FILE_locL_add_right (N h' h : ℕ) (a b b' : V) (P Q : ℤ) :
    locL N a h' (b + b') h P Q = locL N a h' b h P Q + locL N a h' b' h P Q := by
  simp only [locL, vop_add, LinearMap.comp_add, smul_add, Finset.sum_add_distrib]

private lemma FILE_locL_smul_left (N h' h : ℕ) (c : ℚ) (a b : V) (P Q : ℤ) :
    locL N (c • a) h' b h P Q = c • locL N a h' b h P Q := by
  unfold locL
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vop_smul, LinearMap.smul_comp, smul_comm]

private lemma FILE_locL_smul_right (N h' h : ℕ) (c : ℚ) (a b : V) (P Q : ℤ) :
    locL N a h' (c • b) h P Q = c • locL N a h' b h P Q := by
  unfold locL
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vop_smul, LinearMap.comp_smul, smul_comm]

private lemma FILE_locR_add_left (N h' h : ℕ) (a a' b : V) (P Q : ℤ) :
    locR N (a + a') h' b h P Q = locR N a h' b h P Q + locR N a' h' b h P Q := by
  simp only [locR, vop_add, LinearMap.comp_add, smul_add, Finset.sum_add_distrib]

private lemma FILE_locR_add_right (N h' h : ℕ) (a b b' : V) (P Q : ℤ) :
    locR N a h' (b + b') h P Q = locR N a h' b h P Q + locR N a h' b' h P Q := by
  simp only [locR, vop_add, LinearMap.add_comp, smul_add, Finset.sum_add_distrib]

private lemma FILE_locR_smul_left (N h' h : ℕ) (c : ℚ) (a b : V) (P Q : ℤ) :
    locR N (c • a) h' b h P Q = c • locR N a h' b h P Q := by
  unfold locR
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vop_smul, LinearMap.comp_smul, smul_comm]

private lemma FILE_locR_smul_right (N h' h : ℕ) (c : ℚ) (a b : V) (P Q : ℤ) :
    locR N a h' (c • b) h P Q = c • locR N a h' b h P Q := by
  unfold locR
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vop_smul, LinearMap.smul_comp, smul_comm]

private lemma FILE_coeff_add_left (a a' b : V) (r : ℤ) :
    (vop (a + a') r b).coeff 0 = (vop a r b).coeff 0 + (vop a' r b).coeff 0 := by
  rw [vop_add, LinearMap.add_apply, MvPolynomial.coeff_add]

private lemma FILE_coeff_smul_left (c : ℚ) (a b : V) (r : ℤ) :
    (vop (c • a) r b).coeff 0 = c * (vop a r b).coeff 0 := by
  rw [vop_smul, LinearMap.smul_apply, MvPolynomial.coeff_smul, smul_eq_mul]

private lemma FILE_coeff_add_right (a b b' : V) (r : ℤ) :
    (vop a r (b + b')).coeff 0 = (vop a r b).coeff 0 + (vop a r b').coeff 0 := by
  rw [map_add, MvPolynomial.coeff_add]

private lemma FILE_coeff_smul_right (c : ℚ) (a b : V) (r : ℤ) :
    (vop a r (c • b)).coeff 0 = c * (vop a r b).coeff 0 := by
  rw [map_smul, MvPolynomial.coeff_smul, smul_eq_mul]

private lemma FILE_Pr_add_left {h' h : ℕ} {a a' b : V} (h1 : FILE_Pr h' h a b)
    (h2 : FILE_Pr h' h a' b) : FILE_Pr h' h (a + a') b := by
  obtain ⟨e2, e3⟩ := h1
  obtain ⟨f2, f3⟩ := h2
  refine ⟨fun P Q => ?_, fun P Q => ?_⟩
  · rw [FILE_locL_add_left, FILE_locR_add_left, e2 P Q, f2 P Q]
  · rw [FILE_locL_add_left, FILE_locR_add_left, ← sub_add_sub_comm, e3 P Q, f3 P Q,
      FILE_coeff_add_left]
    by_cases hPQ : P + Q = -1 <;> simp [hPQ, add_smul]

private lemma FILE_Pr_add_right {h' h : ℕ} {a b b' : V} (h1 : FILE_Pr h' h a b)
    (h2 : FILE_Pr h' h a b') : FILE_Pr h' h a (b + b') := by
  obtain ⟨e2, e3⟩ := h1
  obtain ⟨f2, f3⟩ := h2
  refine ⟨fun P Q => ?_, fun P Q => ?_⟩
  · rw [FILE_locL_add_right, FILE_locR_add_right, e2 P Q, f2 P Q]
  · rw [FILE_locL_add_right, FILE_locR_add_right, ← sub_add_sub_comm, e3 P Q, f3 P Q,
      FILE_coeff_add_right]
    by_cases hPQ : P + Q = -1 <;> simp [hPQ, add_smul]

private lemma FILE_Pr_smul_left {h' h : ℕ} {a b : V} (c : ℚ) (h1 : FILE_Pr h' h a b) :
    FILE_Pr h' h (c • a) b := by
  obtain ⟨e2, e3⟩ := h1
  refine ⟨fun P Q => ?_, fun P Q => ?_⟩
  · rw [FILE_locL_smul_left, FILE_locR_smul_left, e2 P Q]
  · rw [FILE_locL_smul_left, FILE_locR_smul_left, ← smul_sub, e3 P Q, FILE_coeff_smul_left]
    by_cases hPQ : P + Q = -1 <;> simp [hPQ, smul_smul]

private lemma FILE_Pr_smul_right {h' h : ℕ} {a b : V} (c : ℚ) (h1 : FILE_Pr h' h a b) :
    FILE_Pr h' h a (c • b) := by
  obtain ⟨e2, e3⟩ := h1
  refine ⟨fun P Q => ?_, fun P Q => ?_⟩
  · rw [FILE_locL_smul_right, FILE_locR_smul_right, e2 P Q]
  · rw [FILE_locL_smul_right, FILE_locR_smul_right, ← smul_sub, e3 P Q, FILE_coeff_smul_right]
    by_cases hPQ : P + Q = -1 <;> simp [hPQ, smul_smul]

private lemma FILE_Pr_zero_left (h' h : ℕ) (b : V) : FILE_Pr h' h 0 b := by
  refine ⟨fun P Q => ?_, fun P Q => ?_⟩
  · simp [locL, locR, FILE_vop_zero]
  · simp [locL, locR, FILE_vop_zero]

private lemma FILE_Pr_zero_right (h' h : ℕ) (a : V) : FILE_Pr h' h a 0 := by
  refine ⟨fun P Q => ?_, fun P Q => ?_⟩
  · simp [locL, locR, FILE_vop_zero]
  · simp [locL, locR, FILE_vop_zero]

/-- Induction over the monomials of weight `h'` (in `a`) and `h` (in `b`). -/
private lemma FILE_outer (h' h : ℕ) (hh : 1 ≤ h' + h) (a : V)
    (ha : a ∈ Submodule.span ℚ (FILE_Gen h')) :
    ∀ b ∈ Submodule.span ℚ (FILE_Gen h), FILE_Pr h' h a b := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    intro b hb
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨m', hm', rfl⟩ := hy
      exact FILE_mono m m' h' h hm hm' hh
    | zero => exact FILE_Pr_zero_right h' h _
    | add y z _ _ hy hz => exact FILE_Pr_add_right hy hz
    | smul c y _ hy => exact FILE_Pr_smul_right c hy
  | zero => intro b _; exact FILE_Pr_zero_left h' h b
  | add x y _ _ hx hy => intro b hb; exact FILE_Pr_add_left (hx b hb) (hy b hb)
  | smul c x _ hx => intro b hb; exact FILE_Pr_smul_left c (hx b hb)

theorem lemLocality : LemLocality := by
  intro h h' hh a ha b hb
  have h0 : vop a (-(h : ℤ)) b ∈ VE 0 := by
    have := vop_mem_VE a (-(h : ℤ)) h b hb (by omega)
    simpa using this
  have hP := FILE_outer h' h hh a (FILE_span h' a ha) b (FILE_span h b hb)
  exact ⟨FILE_eq_C h0, hP.1, hP.2⟩

end RingCSP.Steps
