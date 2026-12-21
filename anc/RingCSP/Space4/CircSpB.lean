module

public import RingCSP.Space4.CircSpRuns
public import RingCSP.Space4.CircSpPolyT
public import RingCSP.Circ.ThmB
public import RingCSP.Space2.BridgeSp

@[expose] public section

namespace RingCSP.Space4

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCircuits RingCSPSpecSpace2 RingCSPSpecSpace4 RingCSP.Circ RingCSP.Unif
  Groundwork

private theorem CircSpB_size_bools (l : List Bool) : size l = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hb : size b = 1 := by cases b <;> rfl
    change ((b :: l).map fun x => size x + 1).sum + 1 = _
    change (l.map fun x => size x + 1).sum + 1 = _ at ih
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

private theorem CircSpB_ceil_le (x : ℝ) (hx : 1 ≤ x) : ((⌈x⌉₊ : ℕ) : ℝ) ≤ 2 * x := by
  have := Nat.ceil_lt_add_one (show (0:ℝ) ≤ x by linarith)
  linarith

/-- `⌈2^{a r}⌉^J ≤ 2^J ⌈2^{(aJ+1) r}⌉` (the powers of the running time bound). -/
private theorem CircSpB_ceil_pow (a r : ℝ) (J : ℕ) (ha : 0 ≤ a) (hr : 0 ≤ r) :
    (⌈(2:ℝ) ^ (a * r)⌉₊) ^ J ≤ 2 ^ J * ⌈(2:ℝ) ^ ((a * J + 1) * r)⌉₊ := by
  have h1 : (1:ℝ) ≤ (2:ℝ) ^ (a * r) := Real.one_le_rpow (by norm_num) (mul_nonneg ha hr)
  have hN := CircSpB_ceil_le _ h1
  have hP : ((2:ℝ) ^ (a * r)) ^ J ≤ (2:ℝ) ^ ((a * J + 1) * r) := by
    rw [← Real.rpow_mul_natCast (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith
  have key : ((⌈(2:ℝ) ^ (a * r)⌉₊ : ℕ) : ℝ) ^ J ≤
      2 ^ J * ((⌈(2:ℝ) ^ ((a * J + 1) * r)⌉₊ : ℕ) : ℝ) := by
    calc ((⌈(2:ℝ) ^ (a * r)⌉₊ : ℕ) : ℝ) ^ J ≤ (2 * (2:ℝ) ^ (a * r)) ^ J :=
          pow_le_pow_left₀ (by positivity) hN J
      _ = 2 ^ J * ((2:ℝ) ^ (a * r)) ^ J := mul_pow _ _ _
      _ ≤ 2 ^ J * (2:ℝ) ^ ((a * J + 1) * r) := mul_le_mul_of_nonneg_left hP (by positivity)
      _ ≤ 2 ^ J * ((⌈(2:ℝ) ^ ((a * J + 1) * r)⌉₊ : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
  exact_mod_cast key

/-- `⌈2^{a r}⌉ ⌈2^{b r}⌉ ≤ 4 ⌈2^{(a+b) r}⌉`. -/
private theorem CircSpB_ceil_mul (a b r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    ⌈(2:ℝ) ^ (a * r)⌉₊ * ⌈(2:ℝ) ^ (b * r)⌉₊ ≤ 4 * ⌈(2:ℝ) ^ ((a + b) * r)⌉₊ := by
  have h1 : (1:ℝ) ≤ (2:ℝ) ^ (a * r) := Real.one_le_rpow (by norm_num) (mul_nonneg ha hr)
  have h2 : (1:ℝ) ≤ (2:ℝ) ^ (b * r) := Real.one_le_rpow (by norm_num) (mul_nonneg hb hr)
  have hsplit : (2:ℝ) ^ ((a + b) * r) = (2:ℝ) ^ (a * r) * (2:ℝ) ^ (b * r) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2), add_mul]
  have hc := Nat.le_ceil ((2:ℝ) ^ ((a + b) * r))
  have key : ((⌈(2:ℝ) ^ (a * r)⌉₊ : ℕ) : ℝ) * ((⌈(2:ℝ) ^ (b * r)⌉₊ : ℕ) : ℝ) ≤
      4 * ((⌈(2:ℝ) ^ ((a + b) * r)⌉₊ : ℕ) : ℝ) := by
    calc ((⌈(2:ℝ) ^ (a * r)⌉₊ : ℕ) : ℝ) * ((⌈(2:ℝ) ^ (b * r)⌉₊ : ℕ) : ℝ)
        ≤ (2 * (2:ℝ) ^ (a * r)) * (2 * (2:ℝ) ^ (b * r)) :=
          mul_le_mul (CircSpB_ceil_le _ h1) (CircSpB_ceil_le _ h2) (by positivity) (by positivity)
      _ = 4 * ((2:ℝ) ^ (a * r) * (2:ℝ) ^ (b * r)) := by ring
      _ = 4 * (2:ℝ) ^ ((a + b) * r) := by rw [hsplit]
      _ ≤ 4 * ((⌈(2:ℝ) ^ ((a + b) * r)⌉₊ : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hc (by norm_num)
  exact_mod_cast key

/-- Arithmetic of one run of `cirBM` on the input of part (b). -/
private theorem CircSpB_arith (e1 n m k p L Sw P Lam E t Sz G : ℕ) (hm : 1 ≤ m) (hG : 1 ≤ G)
    (hP : P = 40 * 4 ^ k * (m + 1) * (n + p + 1) ^ 2) (hL : L ≤ P)
    (hE : E ≤ 40 * 2 * 4 ^ k * (m + 1) * (n + (p + L + 1) + 1) ^ 2)
    (hLam : Lam ^ e1 ≤ 2 ^ e1 * G) (ht : t ≤ (Lam * (E + 1)) ^ e1)
    (hSz : Sz ≤ (E + 1) ^ e1) (hSw : Sw = 2 * L + 1) :
    2 * p + 1 + t ≤ (17 + 721 ^ e1 * 2 ^ e1) * G * (P + 1) ^ (3 * e1 + 1) ∧
      max (Sw + 4 * (Sw + p + 2)) Sz + 1 ≤ (17 + 721 ^ e1 * 2 ^ e1) * (P + 1) ^ (3 * e1 + 1) := by
  have hQ : 1 ≤ 4 ^ k * (m + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hX : 1 ≤ n + p + 1 := by omega
  have hX2 : 1 ≤ (n + p + 1) ^ 2 := Nat.one_le_pow _ _ hX
  have hXX : n + p + 1 ≤ (n + p + 1) ^ 2 := by nlinarith
  have hQX : (n + p + 1) ^ 2 ≤ 4 ^ k * (m + 1) * (n + p + 1) ^ 2 :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hXP : n + p + 1 ≤ P := by
    rw [hP]; nlinarith
  have hQP : 4 ^ k * (m + 1) ≤ P + 1 := by
    rw [hP]; nlinarith
  have hpP : p ≤ P := by omega
  have hn3 : n + (p + L + 1) + 1 ≤ 3 * (P + 1) := by omega
  have hX3 : 1 ≤ (P + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hE2 : E ≤ 720 * (P + 1) ^ 3 := by
    have h1 : (n + (p + L + 1) + 1) ^ 2 ≤ (3 * (P + 1)) ^ 2 := Nat.pow_le_pow_left hn3 2
    have h3 : 4 ^ k * (m + 1) * (P + 1) ^ 2 ≤ (P + 1) ^ 3 := by
      calc 4 ^ k * (m + 1) * (P + 1) ^ 2 ≤ (P + 1) * (P + 1) ^ 2 :=
            Nat.mul_le_mul_right _ hQP
        _ = (P + 1) ^ 3 := by ring
    calc E ≤ 40 * 2 * 4 ^ k * (m + 1) * (3 * (P + 1)) ^ 2 :=
          hE.trans (Nat.mul_le_mul_left _ h1)
      _ = 720 * (4 ^ k * (m + 1) * (P + 1) ^ 2) := by ring
      _ ≤ 720 * (P + 1) ^ 3 := Nat.mul_le_mul_left _ h3
  have hEl : E + 1 ≤ 721 * (P + 1) ^ 3 := by linarith
  have hA1 : Lam * (E + 1) ≤ 721 * (P + 1) ^ 3 * Lam := by
    calc Lam * (E + 1) ≤ Lam * (721 * (P + 1) ^ 3) := Nat.mul_le_mul_left _ hEl
      _ = 721 * (P + 1) ^ 3 * Lam := by ring
  have hA2 : (Lam * (E + 1)) ^ e1 ≤ (721 * (P + 1) ^ 3 * Lam) ^ e1 := Nat.pow_le_pow_left hA1 e1
  have hA3 : (721 * (P + 1) ^ 3 * Lam) ^ e1 = 721 ^ e1 * Lam ^ e1 * (P + 1) ^ (3 * e1) := by
    rw [mul_pow, mul_pow, ← pow_mul]; ring
  have hA4 : 721 ^ e1 * Lam ^ e1 * (P + 1) ^ (3 * e1) ≤
      721 ^ e1 * (2 ^ e1 * G) * (P + 1) ^ (3 * e1) := by
    gcongr
  have hK : 721 ^ e1 * (2 ^ e1 * G) * (P + 1) ^ (3 * e1) =
      (721 ^ e1 * 2 ^ e1) * (G * (P + 1) ^ (3 * e1)) := by ring
  have htK : t ≤ (721 ^ e1 * 2 ^ e1) * (G * (P + 1) ^ (3 * e1)) :=
    ht.trans (hA2.trans (hA3 ▸ hA4 |>.trans (le_of_eq hK)))
  have hSK : Sz ≤ 721 ^ e1 * (P + 1) ^ (3 * e1) := by
    calc Sz ≤ (E + 1) ^ e1 := hSz
      _ ≤ (721 * (P + 1) ^ 3) ^ e1 := Nat.pow_le_pow_left hEl e1
      _ = 721 ^ e1 * (P + 1) ^ (3 * e1) := by rw [mul_pow, ← pow_mul]
  have hY1 : (P + 1) ^ (3 * e1 + 1) ≤ G * (P + 1) ^ (3 * e1 + 1) :=
    Nat.le_mul_of_pos_left _ hG
  have hY2 : (P + 1) ^ (3 * e1) ≤ (P + 1) ^ (3 * e1 + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hY3 : (P + 1) ≤ (P + 1) ^ (3 * e1 + 1) := by
    calc P + 1 = (P + 1) ^ 1 := (pow_one _).symm
      _ ≤ (P + 1) ^ (3 * e1 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hGY : G * (P + 1) ^ (3 * e1) ≤ G * (P + 1) ^ (3 * e1 + 1) :=
    Nat.mul_le_mul_left _ hY2
  have hKY : (721 ^ e1 * 2 ^ e1) * (G * (P + 1) ^ (3 * e1)) ≤
      (721 ^ e1 * 2 ^ e1) * (G * (P + 1) ^ (3 * e1 + 1)) :=
    Nat.mul_le_mul_left _ hGY
  have hYY : G * (P + 1) ^ (3 * e1 + 1) ≤ (17 + 721 ^ e1 * 2 ^ e1) * G * (P + 1) ^ (3 * e1 + 1) := by
    have : (G * (P + 1) ^ (3 * e1 + 1)) ≤ (17 + 721 ^ e1 * 2 ^ e1) * (G * (P + 1) ^ (3 * e1 + 1)) :=
      Nat.le_mul_of_pos_left _ (by omega)
    linarith [this]
  constructor
  · have h2 : 2 * p + 1 ≤ 2 * (P + 1) := by omega
    have h3 : 2 * (P + 1) ≤ 2 * (G * (P + 1) ^ (3 * e1 + 1)) :=
      Nat.mul_le_mul_left _ (hY3.trans hY1)
    linarith [htK, hKY, h2, h3, hYY]
  · have hsum : max (Sw + 4 * (Sw + p + 2)) Sz + 1 ≤ 14 * (P + 1) + Sz := by
      have hm' : max (Sw + 4 * (Sw + p + 2)) Sz ≤ (Sw + 4 * (Sw + p + 2)) + Sz :=
        max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      omega
    have h4 : 14 * (P + 1) ≤ 14 * (P + 1) ^ (3 * e1 + 1) := Nat.mul_le_mul_left _ hY3
    have h5 : 721 ^ e1 * (P + 1) ^ (3 * e1) ≤ 721 ^ e1 * 2 ^ e1 * (P + 1) ^ (3 * e1 + 1) :=
      Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (by positivity)) hY2
    have h6 : (17 + 721 ^ e1 * 2 ^ e1) * (P + 1) ^ (3 * e1 + 1) =
        17 * (P + 1) ^ (3 * e1 + 1) + 721 ^ e1 * 2 ^ e1 * (P + 1) ^ (3 * e1 + 1) := by ring
    omega

/-- Final arithmetic: the time of the run of part (b) is at most a time bound of the form
`c₀ ⌈2^{c₀ circExp k m}⌉ (n + p + 1)^e`. -/
private theorem CircSpB_final (c e2 cc : ℕ) (c₀ c₀a r : ℝ) (hc₀ : 0 ≤ c₀) (hc₀a : 0 ≤ c₀a)
    (hr : 0 ≤ r) (k m n p : ℕ) (hm : 1 ≤ m)
    (habs : (4 ^ k * m) ^ e2 ≤ cc * ⌈(2:ℝ) ^ (c₀a * r)⌉₊) :
    c * ⌈(2:ℝ) ^ (c₀ * r)⌉₊ * (40 * 4 ^ k * (m + 1) * (n + p + 1) ^ 2 + 1) ^ e2 ≤
      (4 * c * 82 ^ e2 * cc) * ⌈(2:ℝ) ^ ((c₀ + c₀a) * r)⌉₊ * (n + p + 1) ^ (2 * e2) := by
  have hZ : 0 < 4 ^ k * m * (n + p + 1) ^ 2 :=
    Nat.mul_pos (Nat.mul_pos (by positivity) (by omega)) (by positivity)
  have hq : 4 ^ k * (m + 1) ≤ 2 * (4 ^ k * m) := by
    calc 4 ^ k * (m + 1) ≤ 4 ^ k * (2 * m) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (4 ^ k * m) := by ring
  have hP1 : 40 * 4 ^ k * (m + 1) * (n + p + 1) ^ 2 + 1 ≤ 82 * (4 ^ k * m * (n + p + 1) ^ 2) := by
    have h1 : 40 * 4 ^ k * (m + 1) * (n + p + 1) ^ 2 ≤ 80 * (4 ^ k * m * (n + p + 1) ^ 2) := by
      calc 40 * 4 ^ k * (m + 1) * (n + p + 1) ^ 2 = 40 * (4 ^ k * (m + 1)) * (n + p + 1) ^ 2 := by ring
        _ ≤ 40 * (2 * (4 ^ k * m)) * (n + p + 1) ^ 2 := by gcongr
        _ = 80 * (4 ^ k * m * (n + p + 1) ^ 2) := by ring
    omega
  have hpow : (40 * 4 ^ k * (m + 1) * (n + p + 1) ^ 2 + 1) ^ e2 ≤
      82 ^ e2 * (4 ^ k * m) ^ e2 * (n + p + 1) ^ (2 * e2) := by
    calc (40 * 4 ^ k * (m + 1) * (n + p + 1) ^ 2 + 1) ^ e2
        ≤ (82 * (4 ^ k * m * (n + p + 1) ^ 2)) ^ e2 := Nat.pow_le_pow_left hP1 e2
      _ = 82 ^ e2 * (4 ^ k * m) ^ e2 * (n + p + 1) ^ (2 * e2) := by
        rw [mul_pow, mul_pow, ← pow_mul]; ring
  have hG := CircSpB_ceil_mul c₀ c₀a r hc₀ hc₀a hr
  have hcast : (4 ^ k * m) ^ e2 ≤ cc * ⌈(2:ℝ) ^ (c₀a * r)⌉₊ := habs
  calc c * ⌈(2:ℝ) ^ (c₀ * r)⌉₊ * (40 * 4 ^ k * (m + 1) * (n + p + 1) ^ 2 + 1) ^ e2
      ≤ c * ⌈(2:ℝ) ^ (c₀ * r)⌉₊ * (82 ^ e2 * (cc * ⌈(2:ℝ) ^ (c₀a * r)⌉₊) * (n + p + 1) ^ (2 * e2)) := by
        apply Nat.mul_le_mul_left
        exact hpow.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcast))
    _ = (c * 82 ^ e2 * cc) * (⌈(2:ℝ) ^ (c₀ * r)⌉₊ * ⌈(2:ℝ) ^ (c₀a * r)⌉₊) * (n + p + 1) ^ (2 * e2) := by
        ring
    _ ≤ (c * 82 ^ e2 * cc) * (4 * ⌈(2:ℝ) ^ ((c₀ + c₀a) * r)⌉₊) * (n + p + 1) ^ (2 * e2) := by
        gcongr
    _ = (4 * c * 82 ^ e2 * cc) * ⌈(2:ℝ) ^ ((c₀ + c₀a) * r)⌉₊ * (n + p + 1) ^ (2 * e2) := by
        ring

/-- The size parameter `P` of the bridge is at most `41 (n + m + 4^k + p + 1)^4`. -/
private theorem CircSpB_P_le (n m k p : ℕ) :
    40 * 4 ^ k * (m + 1) * (n + p + 1) ^ 2 + 1 ≤ 41 * (n + m + 4 ^ k + p + 1) ^ 4 := by
  obtain ⟨X, hX⟩ : ∃ X, X = n + m + 4 ^ k + p + 1 := ⟨_, rfl⟩
  rw [← hX]
  have h1 : 4 ^ k ≤ X := by rw [hX]; linarith
  have h2 : m + 1 ≤ X := by rw [hX]; linarith [Nat.zero_le (4 ^ k)]
  have h3 : n + p + 1 ≤ X := by rw [hX]; linarith [Nat.zero_le (4 ^ k)]
  have hX1 : 1 ≤ X := by omega
  have h4 : 1 ≤ X ^ 4 := Nat.one_le_pow _ _ hX1
  have h5 : 40 * 4 ^ k * (m + 1) * (n + p + 1) ^ 2 ≤ 40 * X * X * X ^ 2 := by gcongr
  have h6 : 40 * X * X * X ^ 2 = 40 * X ^ 4 := by ring
  omega

/-- The space bound of the bridge, in the parameters of the statement. -/
private theorem CircSpB_space (c' e' n m k p : ℕ) :
    c' * (40 * 4 ^ k * (m + 1) * (n + p + 1) ^ 2 + 1) ^ e' ≤
      (c' * 41 ^ e') * (n + m + 4 ^ k + p + 1) ^ (4 * e') := by
  calc c' * (40 * 4 ^ k * (m + 1) * (n + p + 1) ^ 2 + 1) ^ e'
      ≤ c' * (41 * (n + m + 4 ^ k + p + 1) ^ 4) ^ e' :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (CircSpB_P_le n m k p) e')
    _ = (c' * 41 ^ e') * (n + m + 4 ^ k + p + 1) ^ (4 * e') := by
        rw [mul_pow, ← pow_mul]; ring

/-- **`thm:circuits`(`it:circ-approx`)** in polynomial space. -/
theorem circApproxSpace : CircApproxSpace := by
  obtain ⟨c1, hc1⟩ := RingCSP.Unif.exists_C1OK
  obtain ⟨cp, htab⟩ := RingCSP.Unif.polyT_tab c1
  obtain ⟨x0, hx0, cM, hcM, hruns⟩ := cirSM_runs c1 hc1 cp
  obtain ⟨hmon, hdeg, hred⟩ := phiI_facts
  have hdeg1 : 1 ≤ (Polynomial.X ^ 2 + 1 : Polynomial ℤ).natDegree := by rw [hdeg]; norm_num
  obtain ⟨e1, he1⟩ := hruns (Polynomial.X ^ 2 + 1) hmon hdeg1
  rw [hdeg, hred] at he1
  obtain ⟨hP⟩ := cirBSM_isPolyT c1 cp x0 hx0 htab
  have hc₁ : 0 < 4 * cM * (e1 : ℝ) + 1 := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hcM.le) (Nat.cast_nonneg e1)
    linarith
  obtain ⟨c₀', hc₀', Γ, i1, i2, i3, i4, TM, enc, c', e2, hinj, hTM⟩ :=
    RingCSP.Space2.io_bridge_space (cirBSM c1 cp x0) (4 * cM * (e1 : ℝ) + 1) hc₁
      (17 + 721 ^ e1 * 2 ^ e1) (3 * e1 + 1)
  obtain ⟨c₀a, cc, hc₀a, habs⟩ := absorb_pow e2
  refine ⟨c₀' + c₀a, by linarith, Γ, i1, i2, i3, i4, TM, enc,
    4 * c' * 82 ^ e2 * cc + c' * 41 ^ e2, 4 * e2, hinj, ?_⟩
  intro T A k s p hT h1 hk hm hc hp hA
  obtain ⟨hAs, hAn, hAm, hAk⟩ := approx_facts p T A hT hA
  have hAk' : A.ArityLE k := hAk k hk
  have hmA : 1 ≤ A.m := by omega
  have hsp : s ≤ p := by omega
  have hEnt := approx_entry_size p T A hT hc hA
  have hL := approx_len_le s p A k hAs hAk' h1 hsp hEnt
  obtain ⟨hCs, hCcl, hCn, hCm, hCk⟩ := bCirc_props p A k hAs hAk'
  have hCh := bCirc_height s p A hAs
  have hbpos : 1 ≤ p + (approxInput s p A).length + 1 := by omega
  obtain ⟨N, D, hD, hNl, hamp, t, Sz, ht, hSz, hrun⟩ :=
    he1 (bCirc p A) (p + (approxInput s p A).length + 1) hCs hCcl hbpos hCh
  obtain ⟨N0, N1, rfl⟩ : ∃ a b : ℤ, N = [a, b] := by
    rcases N with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · simp at hNl
    · simp at hNl
    · exact ⟨a, b, rfl⟩
    · simp at hNl
  -- the run of cirBSM
  have hbt := bTransU_eq s p A hAs
  have hmap : (Stepped.mapIn bTransU (cirSM c1 cp x0 2 [-1, 0])).Runs
      (approxInput s p A, List.replicate p ()) t Sz (exactOutput [N0, N1] D) := by
    apply Stepped.mapIn_runs
    rw [hbt]; exact hrun
  have hpl := bPadLoop_runs (approxInput s p A)
  rw [bPadLen_approx] at hpl
  have hrunB : (cirBSM c1 cp x0).Runs (approxInput s p A) (2 * p + 1 + t)
      (max (size (approxInput s p A) + 4 * (size (approxInput s p A) + p + 2)) Sz + 1)
      (exactOutput [N0, N1] D) := Stepped.bind_runs hpl hmap
  rw [← gaussOutput_eq] at hrunB
  -- the bounds of the run
  have hlam := cirLam_le cM hcM (Polynomial.X ^ 2 + 1) hdeg1 (bCirc p A) k hCs
    (by rw [hdeg]; exact hCcl) hCk h1 (by rw [hCm]; exact hmA)
  rw [hdeg, hred, hCm] at hlam
  have hEb := input_len_le 2 (by norm_num) (bCirc p A) k (p + (approxInput s p A).length + 1)
    hCs hCcl hCk h1 hbpos hCh
  rw [hCn, hCm] at hEb
  have hpow := CircSpB_ceil_pow (4 * cM) (circExp k A.m) e1 (by linarith) (circExp_nonneg k A.m)
  have ht' : t ≤ (⌈(2:ℝ) ^ (4 * cM * circExp k A.m)⌉₊ * ((exactInput (bCirc p A)).length + 1)) ^ e1 :=
    ht.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hlam) e1)
  have hG1 : 1 ≤ ⌈(2:ℝ) ^ ((4 * cM * (e1 : ℝ) + 1) * circExp k A.m)⌉₊ :=
    Nat.one_le_ceil_iff.mpr (by positivity)
  have hLam : (⌈(2:ℝ) ^ (4 * cM * circExp k A.m)⌉₊) ^ e1 ≤
      2 ^ e1 * ⌈(2:ℝ) ^ ((4 * cM * (e1 : ℝ) + 1) * circExp k A.m)⌉₊ := hpow
  obtain ⟨hT1, hS1⟩ := CircSpB_arith e1 A.n A.m k p (approxInput s p A).length
    (size (approxInput s p A)) (40 * 4 ^ k * (A.m + 1) * (A.n + p + 1) ^ 2)
    ⌈(2:ℝ) ^ (4 * cM * circExp k A.m)⌉₊ (exactInput (bCirc p A)).length t Sz
    ⌈(2:ℝ) ^ ((4 * cM * (e1 : ℝ) + 1) * circExp k A.m)⌉₊ hmA hG1 rfl hL hEb hLam ht' hSz
    (CircSpB_size_bools _)
  have hgo := hTM (approxInput s p A) (gaussOutput N0 N1 D) (circExp k A.m)
    (40 * 4 ^ k * (A.m + 1) * (A.n + p + 1) ^ 2) (2 * p + 1 + t)
    (max (size (approxInput s p A) + 4 * (size (approxInput s p A) + p + 2)) Sz + 1)
    (circExp_nonneg k A.m) hL hrunB hT1 hS1
  have hg : gaussVal N0 N1 D = amp (A.map fun a => ((a.1 : ℂ) + (a.2 : ℂ) * Complex.I) / 2 ^ p) :=
    bCirc_amp p A [N0, N1] D hD rfl hamp
  refine ⟨N0, N1, D, hD, ?_, ?_⟩
  · rw [hg]
    exact amp_sub_le T A k s p hT h1 hk hm hc hp hA
  · refine RingCSP.Space2.OutputsWithinTimeSpace.mono hgo ?_ ?_
    · have htm := CircSpB_final c' e2 cc c₀' c₀a (circExp k A.m) hc₀'.le hc₀a.le
        (circExp_nonneg _ _) k A.m A.n p hmA (habs k A.m h1 hmA)
      have hX1 : 1 ≤ A.n + p + 1 := by omega
      have he : (A.n + p + 1) ^ (2 * e2) ≤ (A.n + p + 1) ^ (4 * e2) :=
        Nat.pow_le_pow_right hX1 (by omega)
      unfold approxBound
      calc _ ≤ _ := htm
        _ ≤ (4 * c' * 82 ^ e2 * cc + c' * 41 ^ e2) * ⌈(2:ℝ) ^ ((c₀' + c₀a) * circExp k A.m)⌉₊ *
            (A.n + p + 1) ^ (4 * e2) := by gcongr; omega
    · calc _ ≤ _ := CircSpB_space c' e2 A.n A.m k p
        _ ≤ (4 * c' * 82 ^ e2 * cc + c' * 41 ^ e2) * (A.n + A.m + 4 ^ k + p + 1) ^ (4 * e2) := by
          gcongr; omega

end RingCSP.Space4
