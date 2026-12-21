module

public import RingCSP.Cont.YMachine
public import RingCSP.Cont.YTopPolyT
public import RingCSP.Cont.YRate
public import RingCSP.Cont.YListedM
public import RingCSP.Cont.IOBridge
public import RingCSP.Unif.UKC1
public import RingCSP.Unif.UPTabPolyT

@[expose] public section

namespace RingCSP.Cont.Y

open Finset RingCSPSpecCont RingCSPSpec RingCSPSpecUniform RingCSP.Cont RingCSP.Unif Groundwork

private theorem Y06_arith (c C e : ℕ) (c₀ r : ℝ) (hr : 0 ≤ r) (hc₀ : 0 < c₀) (Λ P T : ℕ)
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

private theorem Y06_rate_nonneg (n : ℕ) : 0 ≤ tspRate n := by
  unfold tspRate
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)) (Real.sqrt_nonneg _)

private theorem Y06_lam (Λ P cL : ℕ) (c₀ r : ℝ) (hL : (Λ : ℝ) ≤ cL * (2 : ℝ) ^ (c₀ * r)) :
    (Λ : ℝ) ≤ cL * (2 : ℝ) ^ (c₀ * r) * ((P : ℝ) + 1) ^ cL := by
  have hP1 : (1 : ℝ) ≤ ((P : ℝ) + 1) ^ cL :=
    one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) P; linarith)
  have hpos : (0 : ℝ) ≤ cL * (2 : ℝ) ^ (c₀ * r) := by positivity
  calc (Λ : ℝ) ≤ cL * (2 : ℝ) ^ (c₀ * r) := hL
    _ ≤ cL * (2 : ℝ) ^ (c₀ * r) * ((P : ℝ) + 1) ^ cL := le_mul_of_one_le_right hpos hP1

/-- **`thm:subset-cycles`** (time part): Longest Cycle, Prize-Collecting TSP, Orienteering. -/
theorem thm_subset_cycles : ThmSubsetCycles := by
  obtain ⟨c1, hc1⟩ := RingCSP.Unif.exists_C1OK
  obtain ⟨cp, htab⟩ := RingCSP.Unif.polyT_tab c1
  obtain ⟨x0, c', hc', c, e, hrun⟩ := yTopM_runs c1 hc1 cp
  obtain ⟨c₀, hc₀, cL, hlam⟩ := yLam_le c' hc'
  have hc₀' : 0 < ((e + 1 : ℕ) : ℝ) * c₀ := by positivity
  -- one machine per mode, with the time bound in `tspBound` form
  have hmode : ∀ mode : YMode, ∃ c₀'' : ℝ, 0 < c₀'' ∧
      ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
        (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c'' e'' : ℕ),
        Function.Injective enc ∧
        ∀ (b : ℕ) (I : VDigraph), I.WellFormed →
          M.OutputsWithinTime ((yInput mode b I).map enc)
            ((optWord (yAnswerM I mode (yB mode b))).map enc)
            (tspBound c₀'' c'' e'' I.G.n I.G.W (yInput mode b I).length) := by
    intro mode
    obtain ⟨hP⟩ := yTopM_isPolyT mode c1 cp x0 htab
    obtain ⟨c₀'', hc₀'', Γ, i1, i2, i3, i4, TM, enc, c'', e'', hinj, hTM⟩ :=
      io_bridge (yTopM mode c1 cp x0) (((e + 1 : ℕ) : ℝ) * c₀) hc₀' (c * (2 * cL) ^ e)
        ((cL + 1) * e)
    refine ⟨c₀'', hc₀'', Γ, i1, i2, i3, i4, TM, enc, c'', e'', hinj, ?_⟩
    intro b I hwf
    obtain ⟨T, S, hr, hT, hS⟩ := hrun mode b I hwf
    have hL := hlam I mode hwf
    have hrate := Y06_rate_nonneg I.G.n
    have hL' := Y06_lam (yLam c' I mode) (I.G.n + I.G.W + (yInput mode b I).length) cL c₀
      (tspRate I.G.n) hL
    have hT' := Y06_arith c cL e c₀ (tspRate I.G.n) hrate hc₀ (yLam c' I mode)
      (I.G.n + I.G.W + (yInput mode b I).length) T hT hL'
    have hS' := Y06_arith c cL e c₀ (tspRate I.G.n) hrate hc₀ (yLam c' I mode)
      (I.G.n + I.G.W + (yInput mode b I).length) S hS hL'
    have hfin := hTM (yInput mode b I) (optWord (yAnswerM I mode (yB mode b))) (tspRate I.G.n)
      (I.G.n + I.G.W + (yInput mode b I).length) T S hrate (by omega) hr
      (by simpa [mul_assoc] using hT') (by simpa [mul_assoc] using hS')
    unfold tspBound
    have hB : I.G.n + (yInput mode b I).length + I.G.W + 1 =
        I.G.n + I.G.W + (yInput mode b I).length + 1 := by omega
    rw [hB]
    exact hfin
  refine ⟨?_, ?_, ?_⟩
  · -- Longest Cycle: budget `yB .long = 0`, input `encNats I.nats`
    obtain ⟨c₀'', hc₀'', Γ, i1, i2, i3, i4, M, enc, c'', e'', hinj, hM⟩ := hmode .long
    refine ⟨c₀'', hc₀'', Γ, i1, i2, i3, i4, M, enc, c'', e'', hinj, ?_⟩
    intro I hwf
    refine ⟨yAnswerM I .long 0, (yAnswerM_correct I hwf 0).1, ?_⟩
    have hB : yB .long 0 = 0 := by simp [yB]
    have hI : yInput .long 0 I = encNats I.nats := by simp [yInput]
    have h := hM 0 I hwf
    rw [hB, hI] at h
    exact h
  · -- Prize-Collecting TSP: budget `yB .pc = 0`, input `encNats I.nats`
    obtain ⟨c₀'', hc₀'', Γ, i1, i2, i3, i4, M, enc, c'', e'', hinj, hM⟩ := hmode .pc
    refine ⟨c₀'', hc₀'', Γ, i1, i2, i3, i4, M, enc, c'', e'', hinj, ?_⟩
    intro I hwf
    refine ⟨yAnswerM I .pc 0, (yAnswerM_correct I hwf 0).2.1, ?_⟩
    have hB : yB .pc 0 = 0 := by simp [yB]
    have hI : yInput .pc 0 I = encNats I.nats := by simp [yInput]
    have h := hM 0 I hwf
    rw [hB, hI] at h
    exact h
  · -- Orienteering: budget `yB .orient b = b`, input `encNats (b :: I.nats)`
    obtain ⟨c₀'', hc₀'', Γ, i1, i2, i3, i4, M, enc, c'', e'', hinj, hM⟩ := hmode .orient
    refine ⟨c₀'', hc₀'', Γ, i1, i2, i3, i4, M, enc, c'', e'', hinj, ?_⟩
    intro b I hwf
    refine ⟨yAnswerM I .orient b, (yAnswerM_correct I hwf b).2.2, ?_⟩
    have hB : yB .orient b = b := by simp [yB]
    have hI : yInput .orient b I = encNats (b :: I.nats) := by simp [yInput]
    have h := hM b I hwf
    rw [hB, hI] at h
    exact h

end RingCSP.Cont.Y
