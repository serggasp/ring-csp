module

public import RingCSP.SpaceLogW.SCWTop
public import RingCSP.SpaceLogW.SCWPolyT
public import RingCSP.WFree.BridgeW
public import RingCSP.ContSp.ThmSetCoverSp
public import RingCSP.SpecSpaceLogW

@[expose] public section

namespace RingCSP.SpaceLogW

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.Cont.SC RingCSP.ContSp RingCSP.WFree RingCSP.Unif RingCSPSpecSpaceLogW RingCSPSpecSpace2

/-- Copy of `ContSp.F1_arith` (private there): time arithmetic for `Λ (P + 2)` with `Λ ≤ C 2^{c₀ r} (P+1)^C`. -/
private theorem ThmSetCoverLogW_arith (c C e : ℕ) (c₀ r : ℝ) (hr : 0 ≤ r) (hc₀ : 0 < c₀) (Λ P T : ℕ)
    (hT : T ≤ c * (Λ * (P + 2)) ^ e)
    (hΛ : (Λ : ℝ) ≤ C * (2 : ℝ) ^ (c₀ * r) * ((P : ℝ) + 1) ^ C) :
    T ≤ c * (2 * C) ^ e * ⌈(2 : ℝ) ^ (((e + 1 : ℕ) : ℝ) * c₀ * r)⌉₊ * (P + 1) ^ ((C + 1) * e) := by
  set a : ℝ := (2 : ℝ) ^ (c₀ * r) with ha
  have ha1 : 1 ≤ a := Real.one_le_rpow (by norm_num) (mul_nonneg hc₀.le hr)
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have h1 : (T : ℝ) ≤ c * ((Λ : ℝ) * ((P : ℝ) + 2)) ^ e := by exact_mod_cast hT
  have h2 : (Λ : ℝ) * ((P : ℝ) + 2) ≤ (2 * C) * a * ((P : ℝ) + 1) ^ (C + 1) := by
    calc (Λ : ℝ) * ((P : ℝ) + 2) ≤ (C * a * ((P : ℝ) + 1) ^ C) * (2 * ((P : ℝ) + 1)) :=
          mul_le_mul hΛ (by linarith) (by positivity) (by positivity)
      _ = (2 * C) * a * ((P : ℝ) + 1) ^ (C + 1) := by ring
  have h3 : a ^ e ≤ (2 : ℝ) ^ (((e + 1 : ℕ) : ℝ) * c₀ * r) := by
    calc a ^ e ≤ a ^ (e + 1) := pow_le_pow_right₀ ha1 (by omega)
      _ = (2 : ℝ) ^ (((e + 1 : ℕ) : ℝ) * c₀ * r) := by
        rw [ha, ← Real.rpow_mul_natCast (by norm_num)]
        congr 1
        ring
  have h4 := Nat.le_ceil ((2 : ℝ) ^ (((e + 1 : ℕ) : ℝ) * c₀ * r))
  have h5 : (T : ℝ) ≤ c * (2 * C) ^ e * ⌈(2 : ℝ) ^ (((e + 1 : ℕ) : ℝ) * c₀ * r)⌉₊ *
      ((P : ℝ) + 1) ^ ((C + 1) * e) := by
    calc (T : ℝ) ≤ c * ((2 * C) * a * ((P : ℝ) + 1) ^ (C + 1)) ^ e :=
          h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 e)
            (by positivity))
      _ = c * (2 * C) ^ e * a ^ e * ((P : ℝ) + 1) ^ ((C + 1) * e) := by
        rw [mul_pow, mul_pow, ← pow_mul]; ring
      _ ≤ c * (2 * C) ^ e * ⌈(2 : ℝ) ^ (((e + 1 : ℕ) : ℝ) * c₀ * r)⌉₊ *
          ((P : ℝ) + 1) ^ ((C + 1) * e) := by
        gcongr
        exact h3.trans h4
  exact_mod_cast h5

/-- The one-step bound: `Λ + 1 ≤ (C+1) 2^{c₀ r} (P+1)^{C+1}` from `Λ ≤ C 2^{c₀ r} (P+1)^C`. -/
private theorem ThmSetCoverLogW_succ_le (c₀ r : ℝ) (C s P : ℕ) (hr : 0 ≤ r) (hc₀ : 0 < c₀)
    (hs : (s : ℝ) ≤ C * (2 : ℝ) ^ (c₀ * r) * ((P : ℝ) + 1) ^ C) :
    (((s + 1 : ℕ)) : ℝ) ≤ ((C + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (c₀ * r) * ((P : ℝ) + 1) ^ (C + 1) := by
  have ha1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c₀ * r) := Real.one_le_rpow (by norm_num) (mul_nonneg hc₀.le hr)
  have hQ1 : (1 : ℝ) ≤ (P : ℝ) + 1 := by linarith [(Nat.cast_nonneg P : (0 : ℝ) ≤ P)]
  have hQC : (1 : ℝ) ≤ ((P : ℝ) + 1) ^ C := one_le_pow₀ hQ1
  have hA : (1 : ℝ) ≤ (2 : ℝ) ^ (c₀ * r) * ((P : ℝ) + 1) ^ C := one_le_mul_of_one_le_of_one_le ha1 hQC
  have hQ : ((P : ℝ) + 1) ^ C ≤ ((P : ℝ) + 1) ^ (C + 1) := pow_le_pow_right₀ hQ1 (by omega)
  push_cast
  calc (s : ℝ) + 1 ≤ C * (2 : ℝ) ^ (c₀ * r) * ((P : ℝ) + 1) ^ C
        + (2 : ℝ) ^ (c₀ * r) * ((P : ℝ) + 1) ^ C := by linarith
    _ = ((C : ℝ) + 1) * (2 : ℝ) ^ (c₀ * r) * ((P : ℝ) + 1) ^ C := by ring
    _ ≤ ((C : ℝ) + 1) * (2 : ℝ) ^ (c₀ * r) * ((P : ℝ) + 1) ^ (C + 1) :=
      mul_le_mul_of_nonneg_left hQ (by positivity)

/-- Copy of `ContSp.F1_sqLam` (private there): `Λ² ≤ K 2^{(2c₀) r} (P+1)^K`, `K = C² + 2C + 1`. -/
private theorem ThmSetCoverLogW_sqLam (c₀ r : ℝ) (C Λ P : ℕ)
    (hΛ : (Λ : ℝ) ≤ C * (2 : ℝ) ^ (c₀ * r) * ((P : ℝ) + 1) ^ C) :
    ((Λ ^ 2 : ℕ) : ℝ) ≤ ((C ^ 2 + 2 * C + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((2 * c₀) * r) *
      ((P : ℝ) + 1) ^ (C ^ 2 + 2 * C + 1) := by
  have hL0 : (0 : ℝ) ≤ Λ := Nat.cast_nonneg _
  have hQ1 : (1 : ℝ) ≤ (P : ℝ) + 1 := by linarith [(Nat.cast_nonneg P : (0 : ℝ) ≤ P)]
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have ha2 : (2 : ℝ) ^ ((2 * c₀) * r) = ((2 : ℝ) ^ (c₀ * r)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have ha0 : (0 : ℝ) ≤ (2 : ℝ) ^ (c₀ * r) := by positivity
  have h1 : ((Λ ^ 2 : ℕ) : ℝ) = (Λ : ℝ) ^ 2 := by push_cast; ring
  have h2 : (Λ : ℝ) ^ 2 ≤ (C * (2 : ℝ) ^ (c₀ * r) * ((P : ℝ) + 1) ^ C) ^ 2 :=
    pow_le_pow_left₀ hL0 hΛ 2
  have hCK : (C : ℝ) ^ 2 ≤ ((C ^ 2 + 2 * C + 1 : ℕ) : ℝ) := by
    push_cast; nlinarith
  have hpow : ((P : ℝ) + 1) ^ (2 * C) ≤ ((P : ℝ) + 1) ^ (C ^ 2 + 2 * C + 1) := by
    apply pow_le_pow_right₀ hQ1
    nlinarith [Nat.zero_le (C ^ 2)]
  have hpos : (0 : ℝ) ≤ ((2 : ℝ) ^ (c₀ * r)) ^ 2 := by positivity
  rw [h1, ha2]
  calc (Λ : ℝ) ^ 2 ≤ (C * (2 : ℝ) ^ (c₀ * r) * ((P : ℝ) + 1) ^ C) ^ 2 := h2
    _ = (C : ℝ) ^ 2 * ((2 : ℝ) ^ (c₀ * r)) ^ 2 * ((P : ℝ) + 1) ^ (2 * C) := by ring
    _ ≤ ((C ^ 2 + 2 * C + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (c₀ * r)) ^ 2 *
        ((P : ℝ) + 1) ^ (C ^ 2 + 2 * C + 1) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right hCK hpos) hpow (by positivity)
      positivity

/-- Copy of `ContSp.F1_rate_nonneg` (private there). -/
private theorem ThmSetCoverLogW_rate_nonneg (k n : ℕ) (hκ : (k : ℝ) / Real.sqrt (Real.logb 2 n) ≤ 1 / 3) :
    0 ≤ scRate k n := by
  unfold scRate
  have hκ0 : 0 ≤ (k : ℝ) / Real.sqrt (Real.logb 2 n) := by positivity
  apply mul_nonneg (mul_nonneg hκ0 ?_) (Nat.cast_nonneg n)
  rcases hκ0.eq_or_lt with h | h
  · rw [← h]; simp
  · apply Real.logb_nonneg (by norm_num)
    rw [le_div_iff₀ h]
    linarith

/-- **C8.** `thm:setcover` with time and space polynomial in `n`, `m`, `log W` (space
`c (n + |input| + 1)^e`). -/
theorem thmSetCoverSpaceLogW : ThmSetCoverSpaceLogW := by
  obtain ⟨c1, hc1⟩ := RingCSP.Unif.exists_C1OK
  obtain ⟨cp, htab⟩ := RingCSP.Unif.polyT_tab c1
  obtain ⟨x0, hx0, c', hc', c, e, hrun⟩ := scTopW_runs c1 hc1 cp
  obtain ⟨c₀, hc₀, n0, C, hlam⟩ := scLam_le c' hc'
  obtain ⟨hP⟩ := scTopW_isPolyT c1 cp x0 n0 hx0 htab
  have hD : 0 < ((e + 1 : ℕ) : ℝ) * (2 * c₀) := by positivity
  obtain ⟨c₀'', hc₀'', Γ, i1, i2, i3, i4, TM, enc, c'', e'', hinj, hTM⟩ :=
    RingCSP.WFree.io_bridge_space2 (scTopW c1 cp x0 n0)
      (((e + 1 : ℕ) : ℝ) * (2 * c₀)) hD
      (c * (2 * ((C + 1) ^ 2 + 2 * (C + 1) + 1)) ^ e + c * 2 ^ n0 * 2 ^ e)
      (((C + 1) ^ 2 + 2 * (C + 1) + 1 + 1) * e)
  refine ⟨c₀'', hc₀'', Γ, i1, i2, i3, i4, TM, enc, c'', e'', hinj, ?_⟩
  intro I k hwf hn hk hκ hsets
  obtain ⟨hℓ1, hℓ2⟩ := scL_facts I.n k hn hk hκ
  obtain ⟨hKk, -, -⟩ := scK_le I k hk hsets
  have hpar : n0 ≤ I.n → 1 ≤ scL I.n ∧ 2 * scK I * scL I.n ≤ I.n := by
    intro _
    refine ⟨hℓ1, le_trans ?_ hℓ2⟩
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hKk)
  refine ⟨scAnswer I n0, scAnswer_correct I n0 hwf hpar, ?_⟩
  obtain ⟨T, S, hr, hT, hS⟩ := hrun n0 I hwf hpar
  have hL := hlam I k hwf hn hk hκ hsets
  have hrate := ThmSetCoverLogW_rate_nonneg k I.n hκ
  have hL' : (scLam c' n0 I : ℝ) ≤ C * (2 : ℝ) ^ (c₀ * scRate k I.n) *
      (((I.n + I.W + (encNats I.nats).length : ℕ) : ℝ) + 1) ^ C := by
    push_cast; exact hL
  have hL1 := ThmSetCoverLogW_succ_le c₀ (scRate k I.n) C (scLam c' n0 I)
    (I.n + I.W + (encNats I.nats).length) hrate hc₀ hL'
  have hsq := ThmSetCoverLogW_sqLam c₀ (scRate k I.n) (C + 1) (scLam c' n0 I + 1)
    (I.n + I.W + (encNats I.nats).length) hL1
  have hT0 := ThmSetCoverLogW_arith c ((C + 1) ^ 2 + 2 * (C + 1) + 1) e (2 * c₀)
    (scRate k I.n) hrate (by positivity) ((scLam c' n0 I + 1) ^ 2)
    (I.n + I.W + (encNats I.nats).length) T hT hsq
  have hTb : T ≤ (c * (2 * ((C + 1) ^ 2 + 2 * (C + 1) + 1)) ^ e + c * 2 ^ n0 * 2 ^ e) *
      ⌈(2 : ℝ) ^ ((((e + 1 : ℕ) : ℝ) * (2 * c₀)) * scRate k I.n)⌉₊ *
      (I.n + I.W + (encNats I.nats).length + 1) ^
        (((C + 1) ^ 2 + 2 * (C + 1) + 1 + 1) * e) := by
    refine le_trans hT0 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_add_right _ _) le_rfl) le_rfl)
  have hSP : (I.n + (encNats I.nats).length + 2) ^ e ≤
      2 ^ e * (I.n + (encNats I.nats).length + 1) ^ e := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) e
  have hSe : (I.n + (encNats I.nats).length + 1) ^ e ≤
      (I.n + (encNats I.nats).length + 1) ^ (((C + 1) ^ 2 + 2 * (C + 1) + 1 + 1) * e) :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hSb : S ≤ (c * (2 * ((C + 1) ^ 2 + 2 * (C + 1) + 1)) ^ e + c * 2 ^ n0 * 2 ^ e) *
      (I.n + (encNats I.nats).length + 1) ^
        (((C + 1) ^ 2 + 2 * (C + 1) + 1 + 1) * e) := by
    calc S ≤ c * 2 ^ n0 * (I.n + (encNats I.nats).length + 2) ^ e := hS
      _ ≤ c * 2 ^ n0 * (2 ^ e * (I.n + (encNats I.nats).length + 1) ^ e) :=
          Nat.mul_le_mul_left _ hSP
      _ ≤ c * 2 ^ n0 * (2 ^ e * (I.n + (encNats I.nats).length + 1) ^
            (((C + 1) ^ 2 + 2 * (C + 1) + 1 + 1) * e)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hSe)
      _ = (c * 2 ^ n0 * 2 ^ e) *
            (I.n + (encNats I.nats).length + 1) ^
              (((C + 1) ^ 2 + 2 * (C + 1) + 1 + 1) * e) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have hx : (encNats I.nats).length ≤ I.n + (encNats I.nats).length := by omega
  have hPs : I.n + (encNats I.nats).length ≤ I.n + I.W + (encNats I.nats).length := by omega
  exact hTM (encNats I.nats) (optWord (scAnswer I n0)) (scRate k I.n)
    (I.n + I.W + (encNats I.nats).length) (I.n + (encNats I.nats).length) T S hrate hx hPs
    hr hTb hSb

/-- **C8.** The `log W` statement implies the earlier space statement. -/
theorem impliesSetCoverLogW : ImpliesSetCoverLogW := by
  intro h
  obtain ⟨c₀, hc₀, Γ, i1, i2, i3, i4, M, enc, c, e, hinj, hM⟩ := h
  refine ⟨c₀, hc₀, Γ, i1, i2, i3, i4, M, enc, c, e, hinj, ?_⟩
  intro I k hwf hn hk hκ hsets
  obtain ⟨o, ho, hout⟩ := hM I k hwf hn hk hκ hsets
  refine ⟨o, ho, RingCSP.Space2.OutputsWithinTimeSpace.mono hout le_rfl ?_⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) e)

end RingCSP.SpaceLogW
