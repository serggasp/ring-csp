module

public import RingCSP.Zamir.ZTimeInst
public import RingCSP.Zamir.ZCoreRuns
public import RingCSP.Zamir.ZFamSize
public import RingCSP.Zamir.ZRateFam
public import RingCSP.Zamir.ZSolveRuns
public import RingCSP.Zamir.ZStateSize
public import RingCSP.Zamir.ZSBounds
public import RingCSP.Zamir.ZFamCount
public import RingCSP.Zamir.ZPrime

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC RingCSP.Unif

/-- A product of two ceilings of numbers `≥ 1`. -/
private theorem ZTimeTop_ceil_mul (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ⌈a⌉₊ * ⌈b⌉₊ ≤ 4 * ⌈a * b⌉₊ := by
  have h1 : (⌈a⌉₊ : ℝ) ≤ 2 * a := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ a)
    linarith
  have h2 : (⌈b⌉₊ : ℝ) ≤ 2 * b := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ b)
    linarith
  have h3 : a * b ≤ (⌈a * b⌉₊ : ℝ) := Nat.le_ceil _
  have h4 : (⌈a⌉₊ : ℝ) * (⌈b⌉₊ : ℝ) ≤ (2 * a) * (2 * b) :=
    mul_le_mul h1 h2 (Nat.cast_nonneg _) (by linarith)
  have h5 : ((⌈a⌉₊ * ⌈b⌉₊ : ℕ) : ℝ) ≤ ((4 * ⌈a * b⌉₊ : ℕ) : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast h5

/-- The family bound with the ceiling of the exponent. -/
private theorem ZTimeTop_F_le (m : ℕ) (c₀ : ℝ) (D : ℕ)
    (hF : ((zFamBase m ^ zBm m : ℕ) : ℝ) ≤ D * (2 : ℝ) ^ (c₀ * zRate m) * ((m : ℝ) + 1) ^ D) :
    zFamBase m ^ zBm m ≤ D * ⌈(2 : ℝ) ^ (c₀ * zRate m)⌉₊ * (m + 1) ^ D := by
  have hc := Nat.le_ceil ((2 : ℝ) ^ (c₀ * zRate m))
  have hpos : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ D := by positivity
  have h1 : (D : ℝ) * (2 : ℝ) ^ (c₀ * zRate m) ≤ (D : ℝ) * (⌈(2 : ℝ) ^ (c₀ * zRate m)⌉₊ : ℝ) :=
    mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)
  have h2 : (D : ℝ) * (2 : ℝ) ^ (c₀ * zRate m) * ((m : ℝ) + 1) ^ D ≤
      (D : ℝ) * (⌈(2 : ℝ) ^ (c₀ * zRate m)⌉₊ : ℝ) * ((m : ℝ) + 1) ^ D :=
    mul_le_mul_of_nonneg_right h1 hpos
  have h4 : ((D * ⌈(2 : ℝ) ^ (c₀ * zRate m)⌉₊ * (m + 1) ^ D : ℕ) : ℝ) =
      (D : ℝ) * (⌈(2 : ℝ) ^ (c₀ * zRate m)⌉₊ : ℝ) * ((m : ℝ) + 1) ^ D := by
    push_cast
    ring
  apply (Nat.cast_le (α := ℝ)).1
  rw [h4]
  exact hF.trans h2

/-- The time of the outer loop: `outer · (Fi (Xt+1) + 2) ≤ P³ F (Xt + 3)`. -/
private theorem ZTimeTop_time (outC Fi P Ftot Xt T : ℕ) (hFi : 1 ≤ Fi)
    (hO : outC * Fi = P ^ 3 * Ftot) (hT : T ≤ outC * (Fi * (Xt + 1) + 2)) :
    T ≤ P ^ 3 * Ftot * (Xt + 3) := by
  have h1 : outC ≤ P ^ 3 * Ftot := by
    rw [← hO]
    calc outC = outC * 1 := (mul_one _).symm
      _ ≤ outC * Fi := Nat.mul_le_mul_left _ hFi
  have h2 : outC * (Fi * (Xt + 1) + 2) = (outC * Fi) * (Xt + 1) + 2 * outC := by ring
  rw [h2, hO] at hT
  have h3 : P ^ 3 * Ftot * (Xt + 3) = P ^ 3 * Ftot * (Xt + 1) + 2 * (P ^ 3 * Ftot) := by ring
  rw [h3]
  linarith

/-- The outer polynomial `zP1 ≤ 28 (m + |input| + 1)^3`. -/
private theorem ZTimeTop_P1 (I : LECInst) :
    zP1 (ofLEC I) ≤ 28 * (I.m + (encNats I.nats).length + 1) ^ 3 := by
  have h := (zP1_spec (ofLEC I)).2.2
  have hL := zL_le_enc I
  have hm : zm (ofLEC I) = I.m := rfl
  rw [hm] at h
  have hmY : I.m ≤ I.m + (encNats I.nats).length + 1 := by omega
  have hLY : zL (ofLEC I) + 1 ≤ 3 * (I.m + (encNats I.nats).length + 1) := by omega
  have hA : I.m * I.m * (zL (ofLEC I) + 1) ≤
      (I.m + (encNats I.nats).length + 1) * (I.m + (encNats I.nats).length + 1) *
        (3 * (I.m + (encNats I.nats).length + 1)) :=
    Nat.mul_le_mul (Nat.mul_le_mul hmY hmY) hLY
  have hB : 1 ≤ (I.m + (encNats I.nats).length + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  nlinarith [h, hA, hB]

/-- The space bound of the outer loop, from the bounds of its parts. -/
private theorem ZTimeTop_space (Y x S cs C es e c : ℕ) (hY : 1 ≤ Y) (hx : x + 1 ≤ Y)
    (hes : es ≤ e) (hC : C ≤ e) (he : 1 ≤ e) (hc : cs + 2 * C + 16 ≤ c)
    (hS : S ≤ cs * Y ^ es + 2 * (C * Y ^ C) + 2 * (2 * x + 2) + 12) : S ≤ c * Y ^ e := by
  have h1 : Y ^ es ≤ Y ^ e := Nat.pow_le_pow_right hY hes
  have h2 : Y ^ C ≤ Y ^ e := Nat.pow_le_pow_right hY hC
  have h3 : Y ≤ Y ^ e := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ e := Nat.pow_le_pow_right hY he
  have h4 : 1 ≤ Y ^ e := Nat.one_le_pow _ _ hY
  have h5 : cs * Y ^ es ≤ cs * Y ^ e := Nat.mul_le_mul_left _ h1
  have h6 : C * Y ^ C ≤ C * Y ^ e := Nat.mul_le_mul_left _ h2
  have h8 : (cs + 2 * C + 16) * Y ^ e ≤ c * Y ^ e := Nat.mul_le_mul_right _ hc
  nlinarith [h3, h4, h5, h6, h8, hS, hx]

/-- **The machine's run**: result `optWord (zAns …)`, time `c ⌈2^{c₀ r(m)}⌉ (m + W + |input| + 1)^e`,
space `c (m + |input| + 1)^e`. -/
theorem zTop_bound (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ n0 : ℕ, ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ c e : ℕ, ∀ I : LECInst, I.WellFormed →
      ∃ T S : ℕ, (zTop c1 cp x0 n0).Runs (encNats I.nats) T S (optWord (zAns (ofLEC I) n0)) ∧
        T ≤ c * ⌈(2 : ℝ) ^ (c₀ * zRate I.m)⌉₊ * (I.m + I.W + (encNats I.nats).length + 1) ^ e ∧
        S ≤ c * (I.m + (encNats I.nats).length + 1) ^ e := by
  obtain ⟨x0, hx0, n0, cs0, hcs0, cs, es, hS⟩ := zSolve_bound c1 hc1 cp
  obtain ⟨c₁, hc₁, D, hF⟩ := zFamBase_pow_le
  obtain ⟨C, hC⟩ := zState_size
  refine ⟨x0, hx0, n0, cs0 + c₁, by linarith, 4 * 21952 * D * (cs + 3) + (cs + 2 * C + 16),
    9 + D + C + es + 1, ?_⟩
  intro I hwf
  obtain ⟨hCo, hCi⟩ := hC I hwf
  have hsol : ∀ r ∈ boundedLists (outB (ofLEC I)), zGood (ofLEC I) r = true →
      ∀ r' ∈ boundedLists (inB (ofLEC I) r), ∃ T S : ℕ,
        (zSolveM c1 cp x0 n0).Runs ((ofLEC I, r), r') T S (zCandV (ofLEC I) r r' n0) ∧
        T ≤ cs * ⌈(2 : ℝ) ^ (cs0 * zRate I.m)⌉₊ * (I.m + I.W + (encNats I.nats).length + 1) ^ es ∧
        S ≤ cs * (I.m + (encNats I.nats).length + 1) ^ es :=
    fun r hr hg r' hr' => hS I hwf r hr hg r' hr'
  have hFi : ∀ r ∈ boundedLists (outB (ofLEC I)), zGood (ofLEC I) r = true →
      (boundedLists (inB (ofLEC I) r)).length ≤ zFi I.m :=
    fun r hr hg => inB_length_le (ofLEC I) r hr hg
  obtain ⟨T, S, hR, hT, hS'⟩ := zCoreM_runs c1 cp x0 n0 (ofLEC I)
    (cs * ⌈(2 : ℝ) ^ (cs0 * zRate I.m)⌉₊ * (I.m + I.W + (encNats I.nats).length + 1) ^ es)
    (cs * (I.m + (encNats I.nats).length + 1) ^ es) (zFi I.m)
    (C * (I.m + (encNats I.nats).length + 1) ^ C)
    hsol hFi (fun r hr => hCo r hr) (fun r hr r' hr' => hCi r hr r' hr')
  refine ⟨T, S, zTop_runs c1 cp x0 n0 I T S _ hR, ?_, ?_⟩
  · -- time
    have hm : zm (ofLEC I) = I.m := rfl
    have hO : (boundedLists (outB (ofLEC I))).length * zFi I.m
        = zP1 (ofLEC I) ^ 3 * zFamBase I.m ^ zBm I.m := by
      rw [outB_length, hm, zFamBase_pow]
      ring
    have hFipos : 1 ≤ zFi I.m := by
      unfold zFi
      exact Nat.one_le_pow _ _ (by positivity)
    have hTt := ZTimeTop_time _ _ _ _ _ _ hFipos hO hT
    have hFb := ZTimeTop_F_le I.m c₁ D (hF I.m)
    have hP3 : zP1 (ofLEC I) ^ 3 ≤ 21952 * (I.m + (encNats I.nats).length + 1) ^ 9 := by
      calc zP1 (ofLEC I) ^ 3 ≤ (28 * (I.m + (encNats I.nats).length + 1) ^ 3) ^ 3 :=
            Nat.pow_le_pow_left (ZTimeTop_P1 I) 3
        _ = 21952 * (I.m + (encNats I.nats).length + 1) ^ 9 := by ring
    have hGb1 : 1 ≤ ⌈(2 : ℝ) ^ (cs0 * zRate I.m)⌉₊ := by
      have := Nat.ceil_pos.2 (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (cs0 * zRate I.m))
      omega
    have hQe : 1 ≤ (I.m + I.W + (encNats I.nats).length + 1) ^ es :=
      Nat.one_le_pow _ _ (by omega)
    have hK : 1 ≤ ⌈(2 : ℝ) ^ (cs0 * zRate I.m)⌉₊ * (I.m + I.W + (encNats I.nats).length + 1) ^ es := by
      have := Nat.mul_le_mul hGb1 hQe
      simpa using this
    have hXt : cs * ⌈(2 : ℝ) ^ (cs0 * zRate I.m)⌉₊ * (I.m + I.W + (encNats I.nats).length + 1) ^ es + 3
        ≤ (cs + 3) * ⌈(2 : ℝ) ^ (cs0 * zRate I.m)⌉₊ * (I.m + I.W + (encNats I.nats).length + 1) ^ es := by
      nlinarith [hK]
    have ha1 : 1 ≤ (2 : ℝ) ^ (c₁ * zRate I.m) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg hc₁.le (zRate_nonneg _))
    have hb1 : 1 ≤ (2 : ℝ) ^ (cs0 * zRate I.m) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg hcs0.le (zRate_nonneg _))
    have hab : (2 : ℝ) ^ (c₁ * zRate I.m) * (2 : ℝ) ^ (cs0 * zRate I.m)
        = (2 : ℝ) ^ ((cs0 + c₁) * zRate I.m) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    have hGG := ZTimeTop_ceil_mul _ _ ha1 hb1
    rw [hab] at hGG
    have hYQ : I.m + (encNats I.nats).length + 1 ≤ I.m + I.W + (encNats I.nats).length + 1 := by
      omega
    have hY9 : (I.m + (encNats I.nats).length + 1) ^ 9 ≤ (I.m + I.W + (encNats I.nats).length + 1) ^ 9 :=
      Nat.pow_le_pow_left hYQ 9
    have hmD : (I.m + 1) ^ D ≤ (I.m + I.W + (encNats I.nats).length + 1) ^ D :=
      Nat.pow_le_pow_left (by omega) D
    have hexp : 9 + D + es ≤ 9 + D + C + es + 1 := by omega
    have hcT : 4 * 21952 * D * (cs + 3) ≤ 4 * 21952 * D * (cs + 3) + (cs + 2 * C + 16) :=
      Nat.le_add_right _ _
    calc T ≤ zP1 (ofLEC I) ^ 3 * zFamBase I.m ^ zBm I.m *
          (cs * ⌈(2 : ℝ) ^ (cs0 * zRate I.m)⌉₊ * (I.m + I.W + (encNats I.nats).length + 1) ^ es + 3) :=
          hTt
      _ ≤ (21952 * (I.m + (encNats I.nats).length + 1) ^ 9) *
            (D * ⌈(2 : ℝ) ^ (c₁ * zRate I.m)⌉₊ * (I.m + 1) ^ D) *
            ((cs + 3) * ⌈(2 : ℝ) ^ (cs0 * zRate I.m)⌉₊ * (I.m + I.W + (encNats I.nats).length + 1) ^ es) :=
          Nat.mul_le_mul (Nat.mul_le_mul hP3 hFb) hXt
      _ = (21952 * D * (cs + 3)) * (⌈(2 : ℝ) ^ (c₁ * zRate I.m)⌉₊ * ⌈(2 : ℝ) ^ (cs0 * zRate I.m)⌉₊) *
            ((I.m + 1) ^ D * ((I.m + (encNats I.nats).length + 1) ^ 9 *
              (I.m + I.W + (encNats I.nats).length + 1) ^ es)) := by ring
      _ ≤ (21952 * D * (cs + 3)) * (4 * ⌈(2 : ℝ) ^ ((cs0 + c₁) * zRate I.m)⌉₊) *
            ((I.m + I.W + (encNats I.nats).length + 1) ^ D *
              ((I.m + I.W + (encNats I.nats).length + 1) ^ 9 *
                (I.m + I.W + (encNats I.nats).length + 1) ^ es)) :=
          Nat.mul_le_mul (Nat.mul_le_mul le_rfl hGG)
            (Nat.mul_le_mul hmD (Nat.mul_le_mul hY9 le_rfl))
      _ = (4 * 21952 * D * (cs + 3)) * ⌈(2 : ℝ) ^ ((cs0 + c₁) * zRate I.m)⌉₊ *
            (I.m + I.W + (encNats I.nats).length + 1) ^ (9 + D + es) := by ring
      _ ≤ (4 * 21952 * D * (cs + 3) + (cs + 2 * C + 16)) * ⌈(2 : ℝ) ^ ((cs0 + c₁) * zRate I.m)⌉₊ *
            (I.m + I.W + (encNats I.nats).length + 1) ^ (9 + D + C + es + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul hcT le_rfl)
            (Nat.pow_le_pow_right (by omega) hexp)
  · -- space
    have hsz := size_zMw_le I
    exact ZTimeTop_space (I.m + (encNats I.nats).length + 1) (encNats I.nats).length S cs C es
      (9 + D + C + es + 1) (4 * 21952 * D * (cs + 3) + (cs + 2 * C + 16))
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (Nat.le_add_left _ _) (by linarith [hS', hsz])

end RingCSP.Zamir
