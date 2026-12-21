module

public import RingCSP.ContSp.TTopSp
public import RingCSP.ContSp.TPolyTSp
public import RingCSP.Cont.ThmTsp
public import RingCSP.Space2.BridgeSp

@[expose] public section

namespace RingCSP.ContSp

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecSpace2 RingCSP.Cont RingCSP.Cont.TM RingCSP.Unif RingCSP.Space2 Groundwork

private theorem F2_rate_nonneg (n : ℕ) : 0 ≤ tspRate n := by
  unfold tspRate
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)) (Real.sqrt_nonneg _)

/-- The time arithmetic of `thm:tsp` (as `TT_arith` of `Cont/ThmTsp.lean`). -/
private theorem F2_arith (c C e : ℕ) (c₀ r : ℝ) (hr : 0 ≤ r) (hc₀ : 0 < c₀) (Λ P T : ℕ)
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

/-- The measure `Λ ≤ c_L 2^{c₀ r}` gives `Λ ≤ C 2^{c₀ r} (P+1)^C` for `C ≥ c_L`. -/
private theorem F2_lam (Λ P cL C : ℕ) (c₀ r : ℝ) (hC : cL ≤ C)
    (hL : (Λ : ℝ) ≤ cL * (2 : ℝ) ^ (c₀ * r)) :
    (Λ : ℝ) ≤ (C : ℝ) * (2 : ℝ) ^ (c₀ * r) * ((P : ℝ) + 1) ^ C := by
  have hC' : (cL : ℝ) ≤ C := by exact_mod_cast hC
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (c₀ * r) := by positivity
  have hP1 : (1 : ℝ) ≤ ((P : ℝ) + 1) ^ C :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) P])
  calc (Λ : ℝ) ≤ (cL : ℝ) * (2 : ℝ) ^ (c₀ * r) := hL
    _ ≤ (C : ℝ) * (2 : ℝ) ^ (c₀ * r) := mul_le_mul_of_nonneg_right hC' hpos.le
    _ ≤ (C : ℝ) * (2 : ℝ) ^ (c₀ * r) * ((P : ℝ) + 1) ^ C :=
        le_mul_of_one_le_right (by positivity) hP1

/-- The squared measure: `Λ² ≤ C 2^{2 c₀ r} (P+1)^C` for `C ≥ c_L² + 1` (so `c₀` doubles). -/
private theorem F2_lam_sq (Λ P cL C : ℕ) (c₀ r : ℝ) (hC : cL * cL + 1 ≤ C)
    (hL : (Λ : ℝ) ≤ cL * (2 : ℝ) ^ (c₀ * r)) :
    ((Λ ^ 2 : ℕ) : ℝ) ≤ (C : ℝ) * (2 : ℝ) ^ ((2 * c₀) * r) * ((P : ℝ) + 1) ^ C := by
  have hC' : (cL : ℝ) * cL + 1 ≤ C := by exact_mod_cast hC
  have hpow : ((2 : ℝ) ^ (c₀ * r)) ^ 2 = (2 : ℝ) ^ ((2 * c₀) * r) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  have hP1 : (1 : ℝ) ≤ ((P : ℝ) + 1) ^ C :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) P])
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((2 * c₀) * r) := by positivity
  have hsq : (Λ : ℝ) ^ 2 ≤ ((cL : ℝ) * (2 : ℝ) ^ (c₀ * r)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg Λ) hL 2
  have hcL : (cL : ℝ) ^ 2 ≤ C := by rw [sq]; linarith
  calc ((Λ ^ 2 : ℕ) : ℝ) = (Λ : ℝ) ^ 2 := Nat.cast_pow Λ 2
    _ ≤ ((cL : ℝ) * (2 : ℝ) ^ (c₀ * r)) ^ 2 := hsq
    _ = (cL : ℝ) ^ 2 * (2 : ℝ) ^ ((2 * c₀) * r) := by rw [mul_pow, hpow]
    _ ≤ (C : ℝ) * (2 : ℝ) ^ ((2 * c₀) * r) := mul_le_mul_of_nonneg_right hcL hpos.le
    _ ≤ (C : ℝ) * (2 : ℝ) ^ ((2 * c₀) * r) * ((P : ℝ) + 1) ^ C :=
        le_mul_of_one_le_right (by positivity) hP1

/-- The space arithmetic: `S ≤ c (P+2)^e` gives `S ≤ c (2C)^e (P+1)^{(C+1)e}` for `C ≥ 1`. -/
private theorem F2_space (c C e P S : ℕ) (hC : 1 ≤ C) (hS : S ≤ c * (P + 2) ^ e) :
    S ≤ c * (2 * C) ^ e * (P + 1) ^ ((C + 1) * e) := by
  have h1 : (P + 2) ^ e ≤ (2 * (P + 1)) ^ e := Nat.pow_le_pow_left (by omega) e
  have h2 : (2 * (P + 1)) ^ e = 2 ^ e * (P + 1) ^ e := mul_pow _ _ _
  have h3 : 2 ^ e ≤ (2 * C) ^ e := Nat.pow_le_pow_left (by omega) e
  have h4 : (P + 1) ^ e ≤ (P + 1) ^ ((C + 1) * e) :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  calc S ≤ c * (P + 2) ^ e := hS
    _ ≤ c * (2 ^ e * (P + 1) ^ e) := by rw [← h2]; exact Nat.mul_le_mul_left c h1
    _ ≤ c * ((2 * C) ^ e * (P + 1) ^ ((C + 1) * e)) :=
        Nat.mul_le_mul_left c (Nat.mul_le_mul h3 h4)
    _ = c * (2 * C) ^ e * (P + 1) ^ ((C + 1) * e) := by ring

/-- **F2.** `thm:tsp`, first statement, in polynomial space. -/
theorem thm_tsp_min_space : ThmTspMinSpace := by
  obtain ⟨c1, hc1⟩ := RingCSP.Unif.exists_C1OK
  obtain ⟨cp, htab⟩ := RingCSP.Unif.polyT_tab c1
  obtain ⟨x0, hx0, c', hc', c, e, hrun⟩ := minTopSM_runs c1 hc1 cp
  obtain ⟨hP⟩ := minTopSM_isPolyT c1 cp x0 hx0 htab
  obtain ⟨c₀, hc₀, cL, hlam⟩ := RingCSP.Cont.TM.tMinLam_le c' hc'
  set C : ℕ := cL * cL + 1 with hCdef
  obtain ⟨c₀'', hc₀'', Γ, i1, i2, i3, i4, TM, enc, c'', e'', hinj, hTM⟩ :=
    io_bridge_space (minTopSM c1 cp x0) (((e + 1 : ℕ) : ℝ) * (2 * c₀))
      (mul_pos (by positivity) (by linarith)) (c * (2 * C) ^ e) ((C + 1) * e)
  refine ⟨c₀'', hc₀'', Γ, i1, i2, i3, i4, TM, enc, c'', e'', hinj, ?_⟩
  intro G hwf hn
  obtain ⟨T, S, hr, hT, hS⟩ := hrun G hwf hn
  have hL := hlam G hwf hn
  have hΛ := F2_lam_sq (RingCSP.Cont.TM.tMinLam c' G) (G.n + G.W + (encNats G.nats).length) cL C
    c₀ (tspRate G.n) le_rfl hL
  have hT' := F2_arith c C e (2 * c₀) (tspRate G.n) (F2_rate_nonneg G.n) (by linarith)
    (RingCSP.Cont.TM.tMinLam c' G ^ 2) (G.n + G.W + (encNats G.nats).length) T hT hΛ
  have hS' := F2_space c C e (G.n + G.W + (encNats G.nats).length) S (by omega) hS
  have hfin := hTM (encNats G.nats) (optWord (tspMinL G)) (tspRate G.n)
    (G.n + G.W + (encNats G.nats).length) T S (F2_rate_nonneg G.n) (by omega) hr hT' hS'
  refine ⟨tspMinL G, tspMinL_isOptMin G hwf hn, ?_⟩
  unfold tspBound tspSpace
  have hB : G.n + (encNats G.nats).length + G.W + 1 =
      G.n + G.W + (encNats G.nats).length + 1 := by omega
  rw [hB]
  exact hfin

/-- **F2.** `thm:tsp`, second statement, in polynomial space. -/
theorem thm_tsp_count_space : ThmTspCountSpace := by
  obtain ⟨c1, hc1⟩ := RingCSP.Unif.exists_C1OK
  obtain ⟨cp, htab⟩ := RingCSP.Unif.polyT_tab c1
  obtain ⟨x0, hx0, c', hc', c, e, hrun⟩ := countTopSM_runs c1 hc1 cp
  obtain ⟨hP⟩ := countTopSM_isPolyT c1 cp x0 hx0 htab
  intro a
  obtain ⟨c₀, hc₀, cL, hlam⟩ := RingCSP.Cont.TM.tCountLam_le c' hc' a
  set C : ℕ := cL + 1 with hCdef
  obtain ⟨c₀'', hc₀'', Γ, i1, i2, i3, i4, TM, enc, c'', e'', hinj, hTM⟩ :=
    io_bridge_space (countTopSM c1 cp x0) (((e + 1 : ℕ) : ℝ) * c₀) (mul_pos (by positivity) hc₀)
      (c * (2 * C) ^ e) ((C + 1) * e)
  refine ⟨c₀'', hc₀'', Γ, i1, i2, i3, i4, TM, enc, c'', e'', hinj, ?_⟩
  intro G hwf hn harc
  obtain ⟨T, S, hr, hT, hS⟩ := hrun G hwf hn
  have hL := hlam G hwf hn harc
  have hΛ := F2_lam (RingCSP.Cont.TM.tCountLam c' (RingCSP.Cont.padG G))
    (G.n + G.W + (encNats G.nats).length) cL C c₀ (tspRate G.n) (by omega) hL
  have hT' := F2_arith c C e c₀ (tspRate G.n) (F2_rate_nonneg G.n) hc₀
    (RingCSP.Cont.TM.tCountLam c' (RingCSP.Cont.padG G)) (G.n + G.W + (encNats G.nats).length) T
    hT hΛ
  have hS' := F2_space c C e (G.n + G.W + (encNats G.nats).length) S (by omega) hS
  have hfin := hTM (encNats G.nats) (encNats G.hamCounts) (tspRate G.n)
    (G.n + G.W + (encNats G.nats).length) T S (F2_rate_nonneg G.n) (by omega) hr hT' hS'
  unfold tspBound tspSpace
  have hB : G.n + (encNats G.nats).length + G.W + 1 =
      G.n + G.W + (encNats G.nats).length + 1 := by omega
  rw [hB]
  exact hfin

/-- **F2.** `thm:tsp` in polynomial space. -/
theorem thm_tsp_space : ThmTspSpace := ⟨thm_tsp_min_space, thm_tsp_count_space⟩

end RingCSP.ContSp
