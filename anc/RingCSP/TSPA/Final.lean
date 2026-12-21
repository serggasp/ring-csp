module

public import RingCSP.TSPA.TopRuns
public import RingCSP.TSPA.TopPolyT
public import RingCSP.TSPA.Lam
public import RingCSP.TSPA.MinRef
public import RingCSP.WFree.ThmTspW
public import RingCSP.WFree.ImpliesW
public import RingCSP.ContSp.ImpliesTierB

@[expose] public section

namespace RingCSP.TSPA

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecSpace2 RingCSPSpecSpace3 RingCSP.Cont
  RingCSP.ContSp RingCSP.Cont.TM RingCSP.WFree

private theorem FIN_rate_nonneg (n : ℕ) : 0 ≤ tspRate n := by
  unfold tspRate
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)) (Real.sqrt_nonneg _)

/-- The time arithmetic of `thm:tsp` (copy of `F1_arith`, `RingCSP/WFree/ThmTspW.lean`). -/
private theorem FIN_arith (c C e : ℕ) (c₀ r : ℝ) (hr : 0 ≤ r) (hc₀ : 0 < c₀) (Λ P T : ℕ)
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

/-- The measure `Λ ≤ c_L 2^{c₀ r}` gives `Λ ≤ C 2^{c₀ r} (P+1)^C` for `C ≥ c_L` (copy of `F1_lam`). -/
private theorem FIN_lam (Λ P cL C : ℕ) (c₀ r : ℝ) (hC : cL ≤ C)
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

/-- The space arithmetic (copy of `F1_space`): `S ≤ c (P+2)^e` gives `S ≤ c (2C)^e (P+1)^{(C+1)e}`. -/
private theorem FIN_space (c C e P S : ℕ) (hC : 1 ≤ C) (hS : S ≤ c * (P + 2) ^ e) :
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

/-- **`thm:tsp`, first statement, through the ALSX sparsification**, with `W`-free space. -/
theorem thm_tsp_min_spaceW_alsx : ThmTspMinSpaceW := by
  obtain ⟨c1, hc1⟩ := RingCSP.Unif.exists_C1OK
  obtain ⟨cp, htab⟩ := RingCSP.Unif.polyT_tab c1
  obtain ⟨x0, hx0, c', hc', c, e, hrun⟩ := minTopA_runs c1 hc1 cp
  obtain ⟨hP⟩ := minTopA_isPolyT c1 cp x0 hx0 htab
  obtain ⟨c₀, hc₀, cL, hlam⟩ := aLam_le c' hc'
  set C : ℕ := cL + 1 with hCdef
  obtain ⟨c₀'', hc₀'', Γ, i1, i2, i3, i4, TM, enc, c'', e'', hinj, hTM⟩ :=
    io_bridge_space2 (minTopA c1 cp x0) (((e + 1 : ℕ) : ℝ) * c₀) (mul_pos (by positivity) hc₀)
      (c * (2 * C) ^ e) ((C + 1) * e)
  refine ⟨c₀'', hc₀'', Γ, i1, i2, i3, i4, TM, enc, c'', e'', hinj, ?_⟩
  intro G hwf hn
  obtain ⟨T, S, hr, hT, hS⟩ := hrun G hwf hn
  have hL := hlam G hwf hn
  have hΛ := FIN_lam (aLam c' G) (G.n + G.W + (encNats G.nats).length) cL C c₀ (tspRate G.n)
    (by omega) hL
  have hT' := FIN_arith c C e c₀ (tspRate G.n) (FIN_rate_nonneg G.n) hc₀ (aLam c' G)
    (G.n + G.W + (encNats G.nats).length) T hT hΛ
  have hS' := FIN_space c C e (G.n + (encNats G.nats).length) S (by omega) hS
  have hfin := hTM (encNats G.nats) (optWord (minRefA G)) (tspRate G.n)
    (G.n + G.W + (encNats G.nats).length) (G.n + (encNats G.nats).length) T S
    (FIN_rate_nonneg G.n) (by omega) (by omega) hr hT' hS'
  refine ⟨minRefA G, minRefA_isOptMin G hwf hn, ?_⟩
  unfold tspBound wfSpace
  have hB : G.n + (encNats G.nats).length + G.W + 1 =
      G.n + G.W + (encNats G.nats).length + 1 := by omega
  rw [hB]
  exact hfin

/-- `thm:tsp` with `W`-free space: the first statement through the ALSX sparsification, the second unchanged. -/
theorem thm_tsp_spaceW_alsx : ThmTspSpaceW := ⟨thm_tsp_min_spaceW_alsx, thm_tsp_count_spaceW⟩

/-- `thm:tsp`, first statement, time and space (`RingCSPSpecSpace2`). -/
theorem thm_tsp_min_space_alsx : ThmTspMinSpace := impliesSpace2W.1 thm_tsp_min_spaceW_alsx

/-- `thm:tsp`, time and space (`RingCSPSpecSpace2`). -/
theorem thm_tsp_space_alsx : ThmTspSpace :=
  ⟨thm_tsp_min_space_alsx, impliesSpace2W.2.1 thm_tsp_count_spaceW⟩

/-- `thm:tsp`, time (`RingCSPSpecCont`). -/
theorem thm_tsp_alsx : RingCSPSpecCont.ThmTsp := impliesTierB.2.1 thm_tsp_space_alsx

/-- `thm:tsp`, first statement, time (`RingCSPSpecCont`). -/
theorem thm_tsp_min_alsx : RingCSPSpecCont.ThmTspMin := thm_tsp_alsx.1

/-! The final theorems have exactly the frozen spec types. -/

example : RingCSPSpecSpace3.ThmTspMinSpaceW := thm_tsp_min_spaceW_alsx
example : RingCSPSpecSpace3.ThmTspSpaceW := thm_tsp_spaceW_alsx
example : RingCSPSpecSpace2.ThmTspMinSpace := thm_tsp_min_space_alsx
example : RingCSPSpecSpace2.ThmTspSpace := thm_tsp_space_alsx
example : RingCSPSpecCont.ThmTspMin := thm_tsp_min_alsx
example : RingCSPSpecCont.ThmTsp := thm_tsp_alsx

end RingCSP.TSPA
