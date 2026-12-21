module

public import RingCSP.Cont.TMTopRuns
public import RingCSP.Cont.TMPolyT
public import RingCSP.Cont.TMRate
public import RingCSP.Cont.TMin
public import RingCSP.Cont.IOBridge
public import RingCSP.Unif.UKC1
public import RingCSP.Unif.UPTabPolyT

@[expose] public section

namespace RingCSP.Cont.TM

open Finset RingCSPSpecCont RingCSPSpec RingCSPSpecUniform RingCSP.Cont RingCSP.Unif Groundwork

private theorem TT_arith (c C e : ℕ) (c₀ r : ℝ) (hr : 0 ≤ r) (hc₀ : 0 < c₀) (Λ P T : ℕ)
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

private theorem TT_rate_nonneg (n : ℕ) : 0 ≤ tspRate n := by
  unfold tspRate
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)) (Real.sqrt_nonneg _)

/-- The `ΛP` side condition of `TT_arith`, from a bound `Λ ≤ c_L · 2^{c₀ r}` (the power of
`P + 1` absorbs nothing, it is `≥ 1`). -/
private theorem TT_lam (Λ P cL : ℕ) (c₀ r : ℝ) (hL : (Λ : ℝ) ≤ cL * (2 : ℝ) ^ (c₀ * r)) :
    (Λ : ℝ) ≤ cL * (2 : ℝ) ^ (c₀ * r) * ((P : ℝ) + 1) ^ cL := by
  have hP1 : (1 : ℝ) ≤ ((P : ℝ) + 1) ^ cL :=
    one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) P; linarith)
  have hpos : (0 : ℝ) ≤ cL * (2 : ℝ) ^ (c₀ * r) := by positivity
  calc (Λ : ℝ) ≤ cL * (2 : ℝ) ^ (c₀ * r) := hL
    _ ≤ cL * (2 : ℝ) ^ (c₀ * r) * ((P : ℝ) + 1) ^ cL := le_mul_of_one_le_right hpos hP1

/-- **`thm:tsp`** (time part). -/
theorem thm_tsp : RingCSPSpecCont.ThmTsp := by
  obtain ⟨c1, hc1⟩ := RingCSP.Unif.exists_C1OK
  obtain ⟨cp, htab⟩ := RingCSP.Unif.polyT_tab c1
  refine ⟨?_, ?_⟩
  · -- the minimum: `minTopM` on the Hamiltonian cycles
    obtain ⟨x0, c', hc', c, e, hrun⟩ := minTopM_runs c1 hc1 cp
    obtain ⟨hP⟩ := minTopM_isPolyT c1 cp x0 htab
    obtain ⟨c₀, hc₀, cL, hlam⟩ := tMinLam_le c' hc'
    have hc₀' : 0 < ((e + 1 : ℕ) : ℝ) * c₀ := by positivity
    obtain ⟨c₀'', hc₀'', Γ, i1, i2, i3, i4, TM, enc, c'', e'', hinj, hTM⟩ :=
      io_bridge (minTopM c1 cp x0) (((e + 1 : ℕ) : ℝ) * c₀) hc₀' (c * (2 * cL) ^ e) ((cL + 1) * e)
    refine ⟨c₀'', hc₀'', Γ, i1, i2, i3, i4, TM, enc, c'', e'', hinj, ?_⟩
    intro G hwf hn
    obtain ⟨T, S, hr, hT, hS⟩ := hrun G hwf hn
    have hL := hlam G hwf hn
    have hrate := TT_rate_nonneg G.n
    have hL' := TT_lam (tMinLam c' G) (G.n + G.W + (encNats G.nats).length) cL c₀ (tspRate G.n) hL
    have hT' := TT_arith c cL e c₀ (tspRate G.n) hrate hc₀ (tMinLam c' G)
      (G.n + G.W + (encNats G.nats).length) T hT hL'
    have hS' := TT_arith c cL e c₀ (tspRate G.n) hrate hc₀ (tMinLam c' G)
      (G.n + G.W + (encNats G.nats).length) S hS hL'
    have hfin := hTM (encNats G.nats) (optWord (tspMinL G)) (tspRate G.n)
      (G.n + G.W + (encNats G.nats).length) T S hrate (by omega) hr
      (by simpa [mul_assoc] using hT') (by simpa [mul_assoc] using hS')
    refine ⟨tspMinL G, tspMinL_isOptMin G hwf hn, ?_⟩
    unfold tspBound
    have hB : G.n + (encNats G.nats).length + G.W + 1 =
        G.n + G.W + (encNats G.nats).length + 1 := by omega
    rw [hB]
    exact hfin
  · -- the number of Hamiltonian cycles of each weight, for each `a`
    intro a
    obtain ⟨x0, c', hc', c, e, hrun⟩ := countTopM_runs c1 hc1 cp
    obtain ⟨hP⟩ := countTopM_isPolyT c1 cp x0 htab
    obtain ⟨c₀, hc₀, cL, hlam⟩ := tCountLam_le c' hc' a
    have hc₀' : 0 < ((e + 1 : ℕ) : ℝ) * c₀ := by positivity
    obtain ⟨c₀'', hc₀'', Γ, i1, i2, i3, i4, TM, enc, c'', e'', hinj, hTM⟩ :=
      io_bridge (countTopM c1 cp x0) (((e + 1 : ℕ) : ℝ) * c₀) hc₀' (c * (2 * cL) ^ e) ((cL + 1) * e)
    refine ⟨c₀'', hc₀'', Γ, i1, i2, i3, i4, TM, enc, c'', e'', hinj, ?_⟩
    intro G hwf hn harc
    obtain ⟨T, S, hr, hT, hS⟩ := hrun G hwf hn
    have hL := hlam G hwf hn harc
    have hrate := TT_rate_nonneg G.n
    have hL' := TT_lam (tCountLam c' (padG G)) (G.n + G.W + (encNats G.nats).length) cL c₀
      (tspRate G.n) hL
    have hT' := TT_arith c cL e c₀ (tspRate G.n) hrate hc₀ (tCountLam c' (padG G))
      (G.n + G.W + (encNats G.nats).length) T hT hL'
    have hS' := TT_arith c cL e c₀ (tspRate G.n) hrate hc₀ (tCountLam c' (padG G))
      (G.n + G.W + (encNats G.nats).length) S hS hL'
    have hfin := hTM (encNats G.nats) (encNats G.hamCounts) (tspRate G.n)
      (G.n + G.W + (encNats G.nats).length) T S hrate (by omega) hr
      (by simpa [mul_assoc] using hT') (by simpa [mul_assoc] using hS')
    unfold tspBound
    have hB : G.n + (encNats G.nats).length + G.W + 1 =
        G.n + G.W + (encNats G.nats).length + 1 := by omega
    rw [hB]
    exact hfin

end RingCSP.Cont.TM
