module

public import RingCSP.Sparse2.TPDefs
public import RingCSP.Sparse2.TSmall
public import RingCSP.Sparse2.TSparse
public import RingCSP.Sparse2.PPLoop
public import RingCSP.Sparse2.PPT
public import RingCSP.Sparse2.PSFold
public import RingCSP.Sparse2.PSOracle
public import RingCSP.Sparse2.PSArith
public import RingCSP.Sparse2.TFamRuns
public import RingCSP.Sparse2.TFamLam
public import RingCSP.Sparse2.TFamSize
public import RingCSP.Sparse2.TRate
public import RingCSP.Sparse2.LField
public import RingCSP.Sparse2.LLen
public import RingCSP.Sparse2.S2Basic
public import RingCSP.Sparse2.PSTop
public import RingCSP.WFree.Prime

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecCont RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree RingCSP.Cont RingCSP.Cont.Pack

/-- The fold bound with body time `1` (as in `PSTop_fold`). -/
noncomputable def TJRuns_E (C5 CO CPT : ℕ) (D : PSD) : ℝ :=
  (C5 : ℝ) * (psHL D : ℝ) *
    ((((psDN (psDd D) (psJ D) (psRho D) : ℝ) ^ psRho D + 1) ^ 2 *
      ((psDN (psDd D) (psJ D) (psRho D) : ℝ) + 2) ^ C5) *
      ((((piSets (psI D)).length : ℝ) + psRho D + 2) ^ C5) *
      (((lopIdxList (psLc D)).length : ℝ) * (CO * (PSTop_PP CPT D : ℝ) + CO) + (CO + 1)) +
      ((((psDN (psDd D) (psJ D) (psRho D) : ℝ) ^ psRho D + 1) ^ 2 *
        ((psDN (psDd D) (psJ D) (psRho D) : ℝ) + 2) ^ C5) * 2)) +
    C5 * ((psHL D : ℝ) + 1)

set_option maxHeartbeats 4000000 in
theorem TJRuns_Ebound (C5 CO CPT : ℕ) : ∃ CT : ℕ, ∀ x : PSD × ℕ, PSTop_FP x →
    TJRuns_E C5 CO CPT x.1 ≤ CT * PSTop_FQ x ^ CT := by
  obtain ⟨CL, hL⟩ := PSArith_L
  obtain ⟨Cp, hp⟩ := PSArith_pp CPT
  obtain ⟨Cd, hdN⟩ := PSArith_dN C5
  -- generic facts
  have hR1 : ∀ x, PSTop_FP x → 1 ≤ PSTop_FR x := fun x hx =>
    one_le_pow₀ (PSTop_r1 x.1 hx.1)
  have hV2 : ∀ x, PSTop_FP x → 2 ≤ PSTop_FV x := fun x _ => by
    unfold PSTop_FV
    have := (Nat.cast_nonneg (α := ℝ) (piN (psI x.1)))
    have := (Nat.cast_nonneg (α := ℝ) (size x.1))
    have := (Nat.cast_nonneg (α := ℝ) (size x.2))
    linarith
  have hQ : ∀ x, PSTop_FP x → 1 ≤ PSTop_FQ x := fun x hx => by
    unfold PSTop_FQ; nlinarith [hR1 x hx, hV2 x hx]
  have hVQ : PSTop_PB PSTop_FP PSTop_FQ PSTop_FV :=
    (PSTop_PB.base PSTop_FP PSTop_FQ).mono fun x hx => by
      unfold PSTop_FQ; nlinarith [hR1 x hx, hV2 x hx]
  have hRQ : PSTop_PB PSTop_FP PSTop_FQ PSTop_FR :=
    (PSTop_PB.base PSTop_FP PSTop_FQ).mono fun x hx => by
      unfold PSTop_FQ; nlinarith [hR1 x hx, hV2 x hx]
  have hV0 : ∀ x, PSTop_FP x → 0 ≤ PSTop_FV x := fun x hx => by linarith [hV2 x hx]
  have hR0 : ∀ x, PSTop_FP x → 0 ≤ PSTop_FR x := fun x hx => by linarith [hR1 x hx]
  -- facts on `x`
  have hfx : ∀ x, PSTop_FP x →
      (piN (psI x.1) : ℝ) ≤ PSTop_FV x ∧ (size x.1 : ℝ) + 2 ≤ PSTop_FV x ∧
        (size x.2 : ℝ) ≤ PSTop_FV x ∧
        ((piSets (psI x.1)).length : ℝ) ≤ size x.1 ∧ (psDd x.1 : ℝ) ≤ size x.1 ∧
        (psJ x.1 : ℝ) ≤ size x.1 ∧ (psRho x.1 : ℝ) ≤ psJ x.1 ∧
        (psHL x.1 : ℝ) ≤ 4 * (piN (psI x.1) : ℝ) ^ 2 := by
    intro x hx
    obtain ⟨_, hm, _, hd, hj, hH⟩ := PSTop_facts x.1 hx.1
    have hρj : psRho x.1 ≤ psJ x.1 := by have := hx.1.2.2.2.1; omega
    have h0 : (0 : ℝ) ≤ size x.2 := Nat.cast_nonneg _
    have h0' : (0 : ℝ) ≤ piN (psI x.1) := Nat.cast_nonneg _
    have h0'' : (0 : ℝ) ≤ size x.1 := Nat.cast_nonneg _
    refine ⟨by unfold PSTop_FV; linarith, by unfold PSTop_FV; linarith,
      by unfold PSTop_FV; linarith, by exact_mod_cast hm, by exact_mod_cast hd,
      by exact_mod_cast hj, by exact_mod_cast hρj, by exact_mod_cast hH⟩
  -- atoms of the time bound
  have tH : PSTop_PB PSTop_FP PSTop_FQ fun x => (psHL x.1 : ℝ) :=
    (PSTop_PB.mul (fun _ _ => by positivity) (fun x hx => pow_nonneg (hV0 x hx) _)
      (PSTop_PB.const PSTop_FP PSTop_FQ 4) (PSTop_PB.pow hV0 hVQ 2)).mono fun x hx => by
      obtain ⟨h1, -, -, -, -, -, -, h8⟩ := hfx x hx
      have : (piN (psI x.1) : ℝ) ^ 2 ≤ PSTop_FV x ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      push_cast; linarith
  have tX : PSTop_PB PSTop_FP PSTop_FQ fun x =>
      (((psDN (psDd x.1) (psJ x.1) (psRho x.1) : ℝ) ^ psRho x.1 + 1) ^ 2 *
        ((psDN (psDd x.1) (psJ x.1) (psRho x.1) : ℝ) + 2) ^ C5) :=
    (PSTop_PB.mul (fun _ _ => by positivity) (fun x hx => pow_nonneg (hR0 x hx) _)
      (PSTop_PB.const PSTop_FP PSTop_FQ Cd) (PSTop_PB.pow hR0 hRQ Cd)).mono fun x hx => by
      obtain ⟨hok, -⟩ := hx
      have h := hdN (psDd x.1) (psJ x.1) (psRho x.1) hok.2.1 hok.2.2.1 hok.2.2.2.1
      rw [PSTop_rpow Cd _ _ _ hok.2.2.1 (by have := hok.2.2.2.1; have := hok.2.2.1; omega)] at h
      exact h
  have tM : PSTop_PB PSTop_FP PSTop_FQ fun x =>
      (((piSets (psI x.1)).length : ℝ) + psRho x.1 + 2) ^ C5 :=
    (PSTop_PB.pow (fun x hx => mul_nonneg (by norm_num) (hV0 x hx))
      (PSTop_PB.mul (fun _ _ => by positivity) hV0 (PSTop_PB.const PSTop_FP PSTop_FQ 3) hVQ)
      C5).mono fun x hx => by
      obtain ⟨-, h2, -, h4, -, h6, h7, -⟩ := hfx x hx
      exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) C5
  have hdjV : ∀ x, PSTop_FP x → (psDd x.1 : ℝ) * psJ x.1 + 2 ≤ PSTop_FV x ^ 2 := by
    intro x hx
    obtain ⟨-, h2, -, -, h5, h6, -, -⟩ := hfx x hx
    have h0 : (0 : ℝ) ≤ psDd x.1 := Nat.cast_nonneg _
    have h0' : (0 : ℝ) ≤ psJ x.1 := Nat.cast_nonneg _
    have h0'' : (0 : ℝ) ≤ size x.1 := Nat.cast_nonneg _
    have : (psDd x.1 : ℝ) * psJ x.1 ≤ (size x.1 : ℝ) * size x.1 := mul_le_mul h5 h6 h0' h0''
    nlinarith
  have tLI : PSTop_PB PSTop_FP PSTop_FQ fun x => ((lopIdxList (psLc x.1)).length : ℝ) :=
    (PSTop_PB.mul (fun x hx => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hR0 x hx) _))
      (fun x hx => pow_nonneg (pow_nonneg (hV0 x hx) _) _)
      (PSTop_PB.mul (fun _ _ => by positivity) (fun x hx => pow_nonneg (hR0 x hx) _)
        (PSTop_PB.const PSTop_FP PSTop_FQ CL) (PSTop_PB.pow hR0 hRQ CL))
      (PSTop_PB.pow (fun x hx => pow_nonneg (hV0 x hx) _) (PSTop_PB.pow hV0 hVQ 2) CL)).mono
      fun x hx => by
      obtain ⟨hok, hlog⟩ := hx
      have h1 := LLen_le (psLc x.1) (PSExchange_ok x.1 hok 0).1
      have e1 : lcN (psLc x.1) = psN (psDd x.1) (psJ x.1) := rfl
      have e2 : lcC (psLc x.1) = psDd x.1 * (psJ x.1 - psRho x.1) := rfl
      have e3 : lcA (psLc x.1) = psDd x.1 * psRho x.1 := rfl
      rw [e1, e2, e3] at h1
      have h2 := hL (psDd x.1) (psJ x.1) (psRho x.1) hok.2.1 hok.2.2.1 hok.2.2.2.1
      rw [PSTop_rpow CL _ _ _ hok.2.2.1 (by have := hok.2.2.2.1; have := hok.2.2.1; omega)] at h2
      have e4 : (lopIdxList (psLc x.1)).length = (lopListC (psLc x.1)).length := by
        unfold lopListC; rw [List.length_map]
      rw [e4]
      have h3 : ((psDd x.1 : ℝ) * psJ x.1 + 2) ^ CL ≤ (PSTop_FV x ^ 2) ^ CL :=
        pow_le_pow_left₀ (by positivity) (hdjV x ⟨hok, hlog⟩) CL
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity :
        (0 : ℝ) ≤ CL * (((psJ x.1 : ℝ) / psRho x.1) ^ (psDd x.1 * psRho x.1)) ^ CL)
      unfold PSTop_FR
      exact le_trans h1 (le_trans h2 h4)
  have tPP : PSTop_PB PSTop_FP PSTop_FQ fun x => (PSTop_PP CPT x.1 : ℝ) :=
    (PSTop_PB.mul (fun _ _ => by positivity)
      (fun x hx => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hR0 x hx) _))
        (pow_nonneg (pow_nonneg (hV0 x hx) _) _))
      (PSTop_PB.const PSTop_FP PSTop_FQ CPT)
      (PSTop_PB.mul (fun x hx => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hR0 x hx) _))
        (fun x hx => pow_nonneg (pow_nonneg (hV0 x hx) _) _)
        (PSTop_PB.mul (fun _ _ => by positivity) (fun x hx => pow_nonneg (hR0 x hx) _)
          (PSTop_PB.const PSTop_FP PSTop_FQ Cp) (PSTop_PB.pow hR0 hRQ Cp))
        (PSTop_PB.pow (fun x hx => pow_nonneg (hV0 x hx) _) (PSTop_PB.pow hV0 hVQ 2) Cp))).mono
      fun x hx => by
      obtain ⟨hok, hlog⟩ := hx
      have h2 := hp (psDd x.1) (psJ x.1) (psRho x.1) hok.2.1 hok.2.2.1 hok.2.2.2.1 hlog
      rw [PSTop_rpow Cp _ _ _ hok.2.2.1 (by have := hok.2.2.2.1; have := hok.2.2.1; omega)] at h2
      have h3 : ((psDd x.1 : ℝ) * psJ x.1 + 2) ^ Cp ≤ (PSTop_FV x ^ 2) ^ Cp :=
        pow_le_pow_left₀ (by positivity) (hdjV x ⟨hok, hlog⟩) Cp
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity :
        (0 : ℝ) ≤ Cp * (((psJ x.1 : ℝ) / psRho x.1) ^ (psDd x.1 * psRho x.1)) ^ Cp)
      have h5 := le_trans h2 h4
      unfold PSTop_PP PSTop_FR
      push_cast
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)
  have tDN : PSTop_PB PSTop_FP PSTop_FQ fun x =>
      ((psDN (psDd x.1) (psJ x.1) (psRho x.1) : ℝ) ^ psRho x.1) :=
    tX.mono fun x hx => by
      set a := ((psDN (psDd x.1) (psJ x.1) (psRho x.1) : ℝ) ^ psRho x.1)
      have ha0 : 0 ≤ a := by positivity
      have ha : a ≤ (a + 1) ^ 2 := by nlinarith
      have hb : 1 ≤ ((psDN (psDd x.1) (psJ x.1) (psRho x.1) : ℝ) + 2) ^ C5 :=
        one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) (psDN (psDd x.1) (psJ x.1) (psRho x.1)); linarith)
      nlinarith
  have tO1 : PSTop_PB PSTop_FP PSTop_FQ fun x =>
      ((lopIdxList (psLc x.1)).length : ℝ) * (CO * (PSTop_PP CPT x.1 : ℝ) + CO) + (CO + 1) :=
    PSTop_PB.add hQ (PSTop_PB.mul (fun _ _ => by positivity) (fun _ _ => by positivity) tLI
      (PSTop_PB.add hQ (PSTop_PB.mul (fun _ _ => by positivity) (fun _ _ => by positivity)
        (PSTop_PB.const PSTop_FP PSTop_FQ CO) tPP) (PSTop_PB.const PSTop_FP PSTop_FQ CO)))
      ((PSTop_PB.const PSTop_FP PSTop_FQ (CO + 1)).mono fun _ _ => by push_cast; rfl)
  have hX0 : ∀ x, PSTop_FP x → (0 : ℝ) ≤
      ((psDN (psDd x.1) (psJ x.1) (psRho x.1) : ℝ) ^ psRho x.1 + 1) ^ 2 *
        ((psDN (psDd x.1) (psJ x.1) (psRho x.1) : ℝ) + 2) ^ C5 := fun _ _ => by positivity
  have tT : PSTop_PB PSTop_FP PSTop_FQ fun x =>
      (C5 : ℝ) * (psHL x.1 : ℝ) *
        ((((psDN (psDd x.1) (psJ x.1) (psRho x.1) : ℝ) ^ psRho x.1 + 1) ^ 2 *
          ((psDN (psDd x.1) (psJ x.1) (psRho x.1) : ℝ) + 2) ^ C5) *
          ((((piSets (psI x.1)).length : ℝ) + psRho x.1 + 2) ^ C5) *
          (((lopIdxList (psLc x.1)).length : ℝ) * (CO * (PSTop_PP CPT x.1 : ℝ) + CO) + (CO + 1)) +
          ((((psDN (psDd x.1) (psJ x.1) (psRho x.1) : ℝ) ^ psRho x.1 + 1) ^ 2 *
            ((psDN (psDd x.1) (psJ x.1) (psRho x.1) : ℝ) + 2) ^ C5) * 2)) +
        C5 * ((psHL x.1 : ℝ) + 1) := by
    refine PSTop_PB.add hQ (PSTop_PB.mul (fun _ _ => by positivity) (fun x hx => ?_)
      (PSTop_PB.mul (fun _ _ => by positivity) (fun _ _ => by positivity)
        (PSTop_PB.const PSTop_FP PSTop_FQ C5) tH)
      (PSTop_PB.add hQ (PSTop_PB.mul (fun x hx => ?_) (fun _ _ => by positivity)
        (PSTop_PB.mul (hX0) (fun _ _ => by positivity) tX tM) tO1)
        (PSTop_PB.mul hX0 (fun _ _ => by positivity) tX (PSTop_PB.const PSTop_FP PSTop_FQ 2))))
      (PSTop_PB.mul (fun _ _ => by positivity) (fun _ _ => by positivity)
        (PSTop_PB.const PSTop_FP PSTop_FQ C5)
        (PSTop_PB.add hQ tH ((PSTop_PB.const PSTop_FP PSTop_FQ 1).mono fun _ _ => by simp)))
    · have := hX0 x hx; positivity
    · have := hX0 x hx; positivity
  obtain ⟨CT, hCT⟩ := PSTop_PB.final hQ tT
  exact ⟨CT, fun x hx => hCT x hx⟩

/-- The oracle space for an accumulator bound `Sc`. -/
def TJRuns_SO (CO : ℕ) (D : PSD) (Sc : ℕ) : ℕ :=
  CO * (size D + size (psHL D) + Sc + (psRho D * ((piSets (psI D)).length + 1) + 1) + 2) ^ CO

set_option maxHeartbeats 4000000 in
/-- `PSFold_runs` with the oracle bound of `PSOracle_runs`, for any body. -/
theorem TJRuns_foldGen : ∃ C5 CO CPT : ℕ, ∀ {β γ : Type} [HasSize β] [HasSize γ]
    (B : Stepped (PSC γ × List ℕ) β) (g : γ → β → γ) (D : PSD) (acc : γ)
    (tB SB Sc : ℕ) (vB : Finset ℕ → β),
    PSDOK D → Real.logb 2 ((psDd D : ℝ) * psJ D) ≤ psRho D →
    (∀ (z : PSC γ) (L : List ℕ), z.1 = D → z.2.1 < psHL D → size z.2.2 ≤ Sc → L.Nodup →
      L.length < 2 * psRho D * psDN (psDd D) (psJ D) (psRho D) →
      (∀ y ∈ L, y < (piSets (psI D)).length) → B.Runs (z, L) tB SB (vB L.toFinset)) →
    (∀ K : Finset ℕ, K ⊆ Finset.range (piSets (psI D)).length → size (vB K) ≤ SB) →
    (∀ l, l <+: (List.range (psHL D)).flatMap (psConts D) →
      size (l.foldl (fun a K => g a (vB K)) acc) ≤ Sc) →
    ∃ T S : ℕ, (psFoldM B g).Runs (D, acc) T S
        (((List.range (psHL D)).flatMap (psConts D)).foldl (fun a K => g a (vB K)) acc) ∧
      (T : ℝ) ≤ ((tB : ℝ) + 1) * TJRuns_E C5 CO CPT D ∧
      S ≤ C5 * (size D + TJRuns_SO CO D Sc + SB + Sc + size (psHL D) +
        ((piSets (psI D)).length + psRho D + size (psDN (psDd D) (psJ D) (psRho D)) + 2) ^ C5) := by
  obtain ⟨C5, hF⟩ := PSFold_runs
  obtain ⟨CO, hO⟩ := PSOracle_runs
  obtain ⟨CPT, hPT⟩ := PPT_le
  refine ⟨C5, CO, CPT, fun {β γ} _ _ B g D acc tB SB Sc vB hD hρ hBod hvB hSc => ?_⟩
  have hOra : ∀ (z : PSC γ) (q : List ℕ), z.1 = D → z.2.1 < psHL D →
      size z.2.2 ≤ Sc → q.length ≤ psRho D → (∀ y ∈ q, y < (piSets (psI D)).length) →
      (psOM (γ := γ)).Runs (z, q) (PSTop_tO CO CPT D) (TJRuns_SO CO D Sc)
        (psMem D z.2.1 q.toFinset) := by
    rintro ⟨D', hi, acc'⟩ q hz hhi hacc hq hqy
    dsimp only at hz hhi hacc
    subst hz
    obtain ⟨T, S, hr, hT, hS⟩ := hO ((D', hi, acc') : PSC γ) q hD hq hqy
    have hpp : ppT (psPpCtx D' hi) (psRho D') (psRho D') ≤ PSTop_PP CPT D' := by
      have h := hPT (psPpCtx D' hi) (psRho D') (PSExchange_ok D' hD hi).2
      have h' : (ppT (psPpCtx D' hi) (psRho D') (psRho D') : ℝ) ≤ (PSTop_PP CPT D' : ℝ) := by
        unfold PSTop_PP
        push_cast
        exact h
      exact_mod_cast h'
    dsimp only at hT hS
    refine hr.mono ?_ ?_
    · unfold PSTop_tO
      have := Nat.mul_le_mul_left CO hpp
      have := Nat.mul_le_mul_left (lopIdxList (psLc D')).length (Nat.add_le_add_right this CO)
      omega
    · have hsz : size ((D', hi, acc') : PSC γ) ≤ size D' + size (psHL D') + Sc := by
        have e1 : size ((D', hi, acc') : PSC γ) = size D' + (size hi + size acc') := rfl
        have : size hi ≤ size (psHL D') := by
          have := Nat.size_le_size hhi.le
          simp only [size_nat]; omega
        omega
      have hsq : size q ≤ psRho D' * ((piSets (psI D')).length + 1) + 1 :=
        size_list_le' q (psRho D') (piSets (psI D')).length hq (fun y hy => by
          have := LTopRuns_size_le y; have := hqy y hy; omega)
      unfold TJRuns_SO
      exact le_trans hS (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  obtain ⟨T, S, hr, hT, hS⟩ := hF B g D acc (PSTop_tO CO CPT D) (TJRuns_SO CO D Sc) tB SB Sc vB
    hD hρ hOra hBod hvB hSc
  refine ⟨T, S, hr, ?_, hS⟩
  set DN := psDN (psDd D) (psJ D) (psRho D) with hDN
  set m := (piSets (psI D)).length with hm
  set ρ := psRho D with hρdef
  set H := psHL D with hH
  have hT' : (T : ℝ) ≤ (C5 : ℝ) * (H : ℝ) *
      (((DN : ℝ) ^ ρ + 1) ^ 2 * ((m : ℝ) + ρ + DN + 2) ^ C5 * ((PSTop_tO CO CPT D : ℝ) + 1) +
        (DN : ℝ) ^ ρ * ((tB : ℝ) + 1)) + C5 * ((H : ℝ) + 1) := by exact_mod_cast hT
  have hmix : ((m : ℝ) + ρ + DN + 2) ^ C5 ≤ ((DN : ℝ) + 2) ^ C5 * ((m : ℝ) + ρ + 2) ^ C5 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have h1 := Nat.cast_nonneg (α := ℝ) DN
    have h2 := Nat.cast_nonneg (α := ℝ) m
    have h3 := Nat.cast_nonneg (α := ℝ) ρ
    nlinarith
  set a := (DN : ℝ) ^ ρ with ha
  have ha0 : 0 ≤ a := by positivity
  have hb : 1 ≤ ((DN : ℝ) + 2) ^ C5 :=
    one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) DN; linarith)
  have hdn : a ≤ (a + 1) ^ 2 * ((DN : ℝ) + 2) ^ C5 := by nlinarith
  have htO : (PSTop_tO CO CPT D : ℝ) + 1 =
      ((lopIdxList (psLc D)).length : ℝ) * (CO * (PSTop_PP CPT D : ℝ) + CO) + (CO + 1) := by
    unfold PSTop_tO; push_cast; ring
  rw [htO] at hT'
  set Y := ((lopIdxList (psLc D)).length : ℝ) * (CO * (PSTop_PP CPT D : ℝ) + CO) + (CO + 1) with hY
  have hY1 : 1 ≤ Y := by
    have : (0 : ℝ) ≤ ((lopIdxList (psLc D)).length : ℝ) * (CO * (PSTop_PP CPT D : ℝ) + CO) := by
      positivity
    linarith
  set Z := ((DN : ℝ) + 2) ^ C5 with hZ
  set M := ((m : ℝ) + ρ + 2) ^ C5 with hMdef
  have hM1 : 1 ≤ M := one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) m; linarith)
  have htB : (1 : ℝ) ≤ (tB : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) tB; linarith
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have hC0 : (0 : ℝ) ≤ C5 := Nat.cast_nonneg _
  unfold TJRuns_E
  rw [← hDN, ← hm, ← hρdef, ← hH, ← ha, ← hY, ← hZ, ← hMdef]
  have h1 : (a + 1) ^ 2 * ((m : ℝ) + ρ + DN + 2) ^ C5 * Y ≤ (a + 1) ^ 2 * Z * M * Y := by
    have := mul_le_mul_of_nonneg_left hmix (by positivity : (0 : ℝ) ≤ (a + 1) ^ 2)
    have := mul_le_mul_of_nonneg_right this (by linarith : (0 : ℝ) ≤ Y)
    calc _ ≤ (a + 1) ^ 2 * (Z * M) * Y := this
      _ = _ := by ring
  have h2 : a * ((tB : ℝ) + 1) ≤ ((tB : ℝ) + 1) * ((a + 1) ^ 2 * Z * 2) := by nlinarith
  have hP0 : (0 : ℝ) ≤ (a + 1) ^ 2 * Z * M * Y := by positivity
  have h3 : (a + 1) ^ 2 * Z * M * Y ≤ ((tB : ℝ) + 1) * ((a + 1) ^ 2 * Z * M * Y) := by nlinarith
  have h4 : (C5 : ℝ) * H * ((a + 1) ^ 2 * ((m : ℝ) + ρ + DN + 2) ^ C5 * Y + a * ((tB : ℝ) + 1)) ≤
      (C5 : ℝ) * H * (((tB : ℝ) + 1) * ((a + 1) ^ 2 * Z * M * Y + (a + 1) ^ 2 * Z * 2)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  have h5 : (C5 : ℝ) * ((H : ℝ) + 1) ≤ ((tB : ℝ) + 1) * ((C5 : ℝ) * ((H : ℝ) + 1)) := by
    have : (0 : ℝ) ≤ (C5 : ℝ) * ((H : ℝ) + 1) := by positivity
    nlinarith
  calc (T : ℝ) ≤ _ := hT'
    _ ≤ _ := add_le_add h4 h5
    _ = _ := by ring
theorem TJRuns_size_mono {a b : ℕ} (h : a ≤ b) : size a ≤ size b := by
  simp only [size_nat]; have := Nat.size_le_size h; omega

theorem TJRuns_size_mul (a b : ℕ) : size (a * b) ≤ size a + size b := by
  have h := PSTop_size_mulpow a b 1
  simpa using h

theorem TJRuns_size_succ (a : ℕ) : size (a + 1) ≤ size a + 1 := by
  have h : a + 1 < 2 ^ (Nat.size a + 1) := by
    have := Nat.lt_size_self a
    rw [pow_succ]; omega
  have := Nat.size_le.2 h
  simp only [size_nat]; omega

/-- `o` is `none` or at most `V`. -/
def TJRuns_le (V : ℕ) (o : Option ℕ) : Prop := ∀ a, o = some a → a ≤ V

theorem TJRuns_le_optMax {V : ℕ} {a b : Option ℕ} (ha : TJRuns_le V a) (hb : TJRuns_le V b) :
    TJRuns_le V (optMax a b) := by
  intro c hc
  rcases a with _ | a <;> rcases b with _ | b <;> simp [optMax] at hc
  · exact hb c (by rw [hc])
  · exact ha c (by rw [hc])
  · rw [← hc]; exact max_le (ha a rfl) (hb b rfl)

theorem TJRuns_le_fold {α : Type} {V : ℕ} (f : α → Option ℕ) (hf : ∀ x, TJRuns_le V (f x)) :
    ∀ (l : List α) (acc : Option ℕ), TJRuns_le V acc →
      TJRuns_le V (l.foldl (fun a x => optMax a (f x)) acc) := by
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons x l ih => intro acc h; exact ih _ (TJRuns_le_optMax h (hf x))

theorem TJRuns_le_fold' {α : Type} {V : ℕ} (f : α → Option ℕ) :
    ∀ (l : List α) (acc : Option ℕ), (∀ x ∈ l, TJRuns_le V (f x)) → TJRuns_le V acc →
      TJRuns_le V (l.foldl (fun a x => optMax a (f x)) acc) := by
  intro l
  induction l with
  | nil => intro acc _ h; exact h
  | cons x l ih =>
    intro acc hl h
    exact ih _ (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      (TJRuns_le_optMax h (hl x List.mem_cons_self))

theorem TJRuns_le_size {V : ℕ} {o : Option ℕ} (h : TJRuns_le V o) : size o ≤ size V + 1 := by
  rcases o with _ | a
  · simp
  · simp only [size_some]; have := TJRuns_size_mono (h a rfl); omega

theorem TJRuns_le_mono {V V' : ℕ} {o : Option ℕ} (h : TJRuns_le V o) (hV : V ≤ V') :
    TJRuns_le V' o := fun a ha => le_trans (h a ha) hV

/-- `wtL w F ≤ |F| W`. -/
theorem TJRuns_wtL_le (w : List ℕ) (W : ℕ) (hw : ∀ x ∈ w, x ≤ W) :
    ∀ F : List ℕ, wtL w F ≤ F.length * W := by
  intro F
  induction F with
  | nil => simp [wtL]
  | cons i F ih =>
    have h1 : w.getD i 0 ≤ W := by
      rcases lt_or_ge i w.length with h | h
      · rw [List.getD_eq_getElem _ _ h]; exact hw _ (List.getElem_mem h)
      · rw [List.getD_eq_default _ _ h]; omega
    have e : wtL w (i :: F) = w.getD i 0 + wtL w F := by simp [wtL]
    rw [e, List.length_cons]
    nlinarith

theorem TJRuns_len_le (L : List ℕ) (u : ℕ) (hn : L.Nodup) (hu : ∀ y ∈ L, y < u) : L.length ≤ u := by
  rw [← List.toFinset_card_of_nodup hn]
  have : L.toFinset ⊆ Finset.range u := fun y hy =>
    Finset.mem_range.2 (hu y (List.mem_toFinset.1 hy))
  simpa using Finset.card_le_card this

/-- The value of the family evaluator is below `B`. -/
theorem TJRuns_famVal_lt (I : PI) (j : ℕ) (F : List ℕ) (a : ℕ) (h : famVal I j F = some a) :
    a < bigBL (piWt I) F := by
  have key : ∀ (l : List ℕ) (acc : Option ℕ), (∀ b ∈ l, b < bigBL (piWt I) F) →
      (∀ b, acc = some b → b < bigBL (piWt I) F) →
      ∀ b, l.foldl (fun acc a =>
        if gfCoef tabEv (tpFamB I j F) (a + j * bigBL (piWt I) F) = 0 then acc else some a) acc =
          some b → b < bigBL (piWt I) F := by
    intro l
    induction l with
    | nil => intro acc _ h; exact h
    | cons x l ih =>
      intro acc hl h
      refine ih _ (fun b hb => hl b (List.mem_cons_of_mem _ hb)) ?_
      intro b hb
      dsimp only at hb
      split_ifs at hb with hc
      · exact h b hb
      · cases hb; exact hl x List.mem_cons_self
  exact key _ none (fun b hb => List.mem_range.1 hb) (fun b hb => by cases hb) a h

/-- The family evaluator is at most `m W` on duplicate-free lists of indices `< m`. -/
theorem TJRuns_famVal_le (I : PI) (j : ℕ) (F : List ℕ) (hw : ∀ x ∈ piWt I, x ≤ piW I)
    (hn : F.Nodup) (hu : ∀ y ∈ F, y < (piSets I).length) :
    TJRuns_le ((piSets I).length * piW I) (famVal I j F) := by
  intro a ha
  have h1 := TJRuns_famVal_lt I j F a ha
  have h2 := TJRuns_wtL_le (piWt I) (piW I) hw F
  have h3 := TJRuns_len_le F _ hn hu
  unfold bigBL at h1
  have := Nat.mul_le_mul_right (piW I) h3
  omega

/-- `famVal` depends on the set of the indices only. -/
theorem TJRuns_famVal_perm (I : PI) (j : ℕ) (F F' : List ℕ) (hw : (piWt I).length = (piSets I).length)
    (hF : F.Nodup) (hF' : F'.Nodup) (hlt : ∀ i ∈ F, i < (piSets I).length)
    (hlt' : ∀ i ∈ F', i < (piSets I).length) (he : F.toFinset = F'.toFinset) :
    famVal I j F = famVal I j F' := by
  have s1 := TFamVal_spec I j F hF hlt hw
  have s2 := TFamVal_spec I j F' hF' hlt' hw
  rw [he] at s1
  rcases h1 : famVal I j F with _ | a
  · exact (s2.1.2 (s1.1.1 h1)).symm
  · rcases h2 : famVal I j F' with _ | b
    · exact absurd (s1.1.2 (s2.1.1 h2)) (by rw [h1]; simp)
    · have m1 := s1.2 a h1
      have m2 := s2.2 b h2
      obtain ⟨⟨Q1, hQ1, hw1⟩, hm1⟩ := m1
      obtain ⟨⟨Q2, hQ2, hw2⟩, hm2⟩ := m2
      have := hm1 Q2 hQ2
      have := hm2 Q1 hQ1
      congr 1
      omega

/-- The hypotheses on `x = (z, j − 1)` (common to both cases). -/
def TJRuns_H (d : ℕ) (x : TC × ℕ) : Prop :=
  TCOK x.1 ∧ tcD x.1 = d ∧ (∀ A ∈ piSets (tcI x.1), A.length ≤ d) ∧
    (∀ w ∈ piWt (tcI x.1), w ≤ piW (tcI x.1)) ∧ x.2 + 1 ≤ min (tcK x.1) (piSets (tcI x.1)).length

theorem TJRuns_basic (d : ℕ) (x : TC × ℕ) (hx : TJRuns_H d x) :
    (piSets (tcI x.1)).length ≤ size x.1 ∧ (tcPad x.1).length ≤ size x.1 ∧
      psN d (x.2 + 1) ≤ (tcPad x.1).length ∧ 1 ≤ piN (tcI x.1) ∧
      1 ≤ psN d (x.2 + 1) ∧ size (piW (tcI x.1)) ≤ size x.1 ∧ size (tcI x.1) ≤ size x.1 ∧
      x.2 + 1 ≤ (piSets (tcI x.1)).length ∧ x.2 + 1 ≤ tcK x.1 ∧ 2 ≤ d ∧
      tpPadLen d (piSets (tcI x.1)).length ≤ (tcPad x.1).length := by
  obtain ⟨hz, hdz, -, -, hjm⟩ := hx
  obtain ⟨hI, hd2, -, hpad, -⟩ := hz
  rw [hdz] at hpad hd2
  have hsz : size x.1 = size (tcPad x.1) + (size (tcI x.1) + size x.1.2.2) := rfl
  have hm : (piSets (tcI x.1)).length ≤ size (tcI x.1) :=
    le_trans (PPFrame_length_le_size _) (PSOracle_sz_sets _)
  have hp := LField_size_pad (tcPad x.1)
  have hj : x.2 + 1 ≤ (piSets (tcI x.1)).length := le_trans hjm (min_le_right _ _)
  have hk : x.2 + 1 ≤ tcK x.1 := le_trans hjm (min_le_left _ _)
  have hN : psN d (x.2 + 1) ≤ (tcPad x.1).length := by
    refine le_trans ?_ hpad
    unfold tpPadLen psPadLen psN
    have : (d * (x.2 + 1)) ^ 2 ≤ (d * (piSets (tcI x.1)).length) ^ 2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hj) 2
    omega
  have hn : 1 ≤ piN (tcI x.1) := by
    obtain ⟨A, hA⟩ : ∃ A, A ∈ piSets (tcI x.1) := by
      cases h : piSets (tcI x.1) with
      | nil => rw [h] at hj; simp at hj
      | cons A t => exact ⟨A, by simp⟩
    obtain ⟨hne, -, hv⟩ := hI.2 A hA
    obtain ⟨v, hv'⟩ := List.exists_mem_of_ne_nil A hne
    have := hv v hv'
    omega
  have hN1 : 1 ≤ psN d (x.2 + 1) := by
    unfold psN; exact Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (by omega))
  have hW := PSOracle_sz_W (tcI x.1)
  refine ⟨by omega, by omega, hN, hn, hN1, by omega, by omega, hj, hk, hd2, hpad⟩

/-- The facts of the sparse case on `D = tpPSDv z j`. -/
theorem TJRuns_sfacts (d : ℕ) (x : TC × ℕ) (hx : TJRuns_H d x)
    (hs : tpSmall d (tcB x.1) (x.2 + 1) = false) :
    PSDOK (tpPSDv x.1 (x.2 + 1)) ∧
      Real.logb 2 ((psDd (tpPSDv x.1 (x.2 + 1)) : ℝ) * psJ (tpPSDv x.1 (x.2 + 1))) ≤
        psRho (tpPSDv x.1 (x.2 + 1)) ∧
      psDd (tpPSDv x.1 (x.2 + 1)) = d ∧ psJ (tpPSDv x.1 (x.2 + 1)) = x.2 + 1 ∧
      psRho (tpPSDv x.1 (x.2 + 1)) = tpRho d (bParL d (tcK x.1)) (x.2 + 1) ∧
      psI (tpPSDv x.1 (x.2 + 1)) = tcI x.1 ∧
      size (tpPSDv x.1 (x.2 + 1)) ≤ 6 * size x.1 + 6 ∧
      psHL (tpPSDv x.1 (x.2 + 1)) ≤ 4 * piN (tcI x.1) ^ 2 := by
  obtain ⟨hm, hpl, hN, hn, hN1, -, -, hj, -, hd2, -⟩ := TJRuns_basic d x hx
  have hx' := hx
  obtain ⟨hz, hdz, -, -, -⟩ := hx'
  have hB : tcB x.1 = bParL d (tcK x.1) := by rw [hz.2.2.1, hdz]
  have hs' : tpSmall (tcD x.1) (tcB x.1) (x.2 + 1) = false := by rw [hdz]; exact hs
  have hok := (TSparse_spec x.1 hz (x.2 + 1) (by omega) hj hs').1
  set D := tpPSDv x.1 (x.2 + 1) with hD
  have hDd : psDd D = d := hdz
  have hJ : psJ D = x.2 + 1 := rfl
  have hR : psRho D = tpRho d (bParL d (tcK x.1)) (x.2 + 1) := by
    show tpRho (tcD x.1) (tcB x.1) (x.2 + 1) = _
    rw [hdz, hB]
  have hlog : Real.logb 2 ((psDd D : ℝ) * psJ D) ≤ psRho D := by
    have hclρ : Nat.clog 2 (psDd D * psJ D) ≤ psRho D := by
      rw [hR, hDd, hJ]; exact le_max_right _ _
    have hdjρ : psDd D * psJ D ≤ 2 ^ psRho D :=
      (Nat.le_pow_clog (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) hclρ)
    have hpos : (0 : ℝ) < (psDd D : ℝ) * (psJ D : ℝ) := by
      have : 0 < psDd D * psJ D := Nat.mul_pos (by rw [hDd]; omega) (by rw [hJ]; omega)
      exact_mod_cast this
    rw [Real.logb_le_iff_le_rpow (by norm_num) hpos, Real.rpow_natCast]
    exact_mod_cast hdjρ
  have hfacts := PSTop_facts D hok
  obtain ⟨-, -, hr1, hj2, -, hpad, hPn, hPN, hfl⟩ := id hok
  have hsizeD : size D = size (tcPad x.1) + (size (tcI x.1) + (size (tcD x.1) + (size (x.2 + 1) +
      (size (psRho D) + (size (tcPn x.1) + (size (psPN D) + size (psFl D))))))) := rfl
  have hsz : size x.1 = size (tcPad x.1) + (size (tcI x.1) + (size (tcD x.1) + (size (tcK x.1) +
      (size (tcB x.1) + size (tcPn x.1))))) := rfl
  have h1 := LTopRuns_size_le (x.2 + 1)
  have h2 := LTopRuns_size_le (psRho D)
  have h3 := LTopRuns_size_le (psPN D)
  have hPN2 : psPN D ≤ 2 * psN (psDd D) (psJ D) := by
    rw [hPN]; exact S2Basic_leastPrime_le _ (by rw [hDd, hJ]; exact hN1)
  have hfl' : size (psFl D) = 2 * lMu (psN (psDd D) (psJ D)) (psDd D * psRho D) + 1 := by
    rw [hfl, LField_size_fl, LField_fieldOf_len]
  have hpadD : (psPad D).length = (tcPad x.1).length := rfl
  have hμ : 2 * lMu (psN (psDd D) (psJ D)) (psDd D * psRho D) ≤ (tcPad x.1).length := by
    unfold lMu; unfold psPadLen at hpad; omega
  have hNj : psN (psDd D) (psJ D) ≤ (tcPad x.1).length := by rw [hDd, hJ]; exact hN
  have hp := LField_size_pad (tcPad x.1)
  refine ⟨hok, hlog, hDd, hJ, hR, rfl,
    ?_, hfacts.2.2.2.2.2⟩
  omega

/-- `Λ`: the bound on `ptLam` (from `TFamLam_le` and `TRate_le`). -/
noncomputable def TJRuns_Lam (Cr : ℝ) (d k : ℕ) : ℕ := ⌈(2 : ℝ) ^ (Cr * pkRate d k + Cr)⌉₊ + 1

/-- The size bound of the engine instance. -/
def TJRuns_Sb (Cs : ℕ) (x : TC × ℕ) : ℕ :=
  Cs * (size (tcI x.1) + ((piSets (tcI x.1)).length * ((piSets (tcI x.1)).length + 1) + 1) +
    size (x.2 + 1) + 2) ^ Cs

/-- The body time. -/
noncomputable def TJRuns_tB (CR e' Cs : ℕ) (Cr : ℝ) (d : ℕ) (x : TC × ℕ) : ℕ :=
  CR * ((piSets (tcI x.1)).length * piW (tcI x.1) + 2) *
    (TJRuns_Lam Cr d (tcK x.1) * (TJRuns_Sb Cs x +
      ((piSets (tcI x.1)).length + 1) * ((piSets (tcI x.1)).length * piW (tcI x.1) + 1) + 2)) ^ e' + CR

/-- The accumulator size. -/
def TJRuns_Sc (x : TC × ℕ) : ℕ := size ((piSets (tcI x.1)).length * piW (tcI x.1)) + 1

/-- The body space. -/
def TJRuns_SB (CR e' Cs : ℕ) (x : TC × ℕ) : ℕ :=
  CR * (size (tcI x.1) + size (x.2 + 1) +
    ((piSets (tcI x.1)).length * ((piSets (tcI x.1)).length + 1) + 1) + TJRuns_Sb Cs x +
    size (((piSets (tcI x.1)).length + 1) * ((piSets (tcI x.1)).length * piW (tcI x.1) + 1)) + 2) ^ e' +
  TJRuns_Sc x

set_option maxHeartbeats 4000000 in
/-- The fold of the sparse case, on abstract data `D`. -/
theorem TJRuns_sfold (d : ℕ) (hd : 2 ≤ d) (c1 : ℕ) (hc1 : RingCSP.Unif.C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ (CR e' Cs C5 CO CPT : ℕ) (Cr : ℝ), 0 < Cr ∧
      (∀ k j : ℕ, 1 ≤ j → j ≤ k → 2 * tpRho d (bParL d k) j ≤ j →
        (d : ℝ) * tpRho d (bParL d k) j * Real.logb 2 ((j : ℝ) / tpRho d (bParL d k) j) ≤
          Cr * pkRate d k + Cr) ∧
      ∀ (x : TC × ℕ) (D : PSD), TJRuns_H d x → PSDOK D →
        Real.logb 2 ((psDd D : ℝ) * psJ D) ≤ psRho D → psDd D = d → psJ D = x.2 + 1 →
        psRho D = tpRho d (bParL d (tcK x.1)) (x.2 + 1) → psI D = tcI x.1 →
      ∃ T S : ℕ, (psFoldM (famBodyB c1 cp x0) optMax).Runs (D, (none : Option ℕ)) T S
          ((psList D).foldl (fun acc F => optMax acc (famVal (tcI x.1) (x.2 + 1) F)) none) ∧
        (T : ℝ) ≤ ((TJRuns_tB CR e' Cs Cr d x : ℝ) + 1) * TJRuns_E C5 CO CPT D ∧
        S ≤ C5 * (size D + TJRuns_SO CO D (TJRuns_Sc x) + TJRuns_SB CR e' Cs x + TJRuns_Sc x +
            size (psHL D) + ((piSets (tcI x.1)).length + psRho D +
              size (psDN d (x.2 + 1) (psRho D)) + 2) ^ C5) := by
  obtain ⟨x0, hx0, c, hc, e', CR, hR⟩ := TFamRuns_runs c1 hc1 cp
  obtain ⟨Cs, hCs⟩ := TFamSize_le d
  obtain ⟨Cr, hCr0, hCr⟩ := TRate_le d hd c hc
  obtain ⟨C5, CO, CPT, hG⟩ := TJRuns_foldGen
  refine ⟨x0, hx0, CR, e', Cs, C5, CO, CPT, Cr, hCr0, fun k j h1 h2 h3 => (hCr k j h1 h2 h3).1,
    fun x D hx hok hlog hDd hJ hR' hDI => ?_⟩
  obtain ⟨hm, hpl, hN, hn, hN1, hWs, hIs, hj, hk, hd2, -⟩ := TJRuns_basic d x hx
  have hx' := hx
  obtain ⟨hz, hdz, hlen, hwW, -⟩ := hx'
  generalize hIdef : tcI x.1 = I at *
  generalize hmdef : (piSets I).length = m at *
  generalize hWdef : piW I = W at *
  generalize hKdef : tcK x.1 = k at *
  generalize hρdef : psRho D = ρ at *
  generalize hDNdef : psDN d (x.2 + 1) ρ = DN at *
  have hDN' : psDN (psDd D) (psJ D) ρ = DN := by rw [hDd, hJ, hDNdef]
  have hm' : (piSets (psI D)).length = m := by rw [hDI, hmdef]
  have hcov := PSCover_spec D hok (by rw [hρdef]; exact hlog)
  rw [hm', hρdef, hDN', hDI, hJ] at hcov
  -- the body value
  set vB : Finset ℕ → Option ℕ := fun K => famVal I (x.2 + 1) (sortL K) with hvBdef
  have hsortlt : ∀ K : Finset ℕ, (∀ i ∈ K, i < m) → ∀ i ∈ sortL K, i < m := fun K hK i hi =>
    hK i (by rw [← sortL_toFinset K]; exact List.mem_toFinset.2 hi)
  have hrho2 : 2 * tpRho d (bParL d k) (x.2 + 1) ≤ x.2 + 1 := by
    rw [← hR']; have := hok.2.2.2.1; rw [hρdef, hJ] at this; exact this
  have hsB : ∀ (L : List ℕ), L.Nodup → L.length < 2 * ρ * DN → (∀ y ∈ L, y < m) →
      ∃ T S, (famEvM c1 cp x0).Runs ((I, x.2 + 1), L) T S (famVal I (x.2 + 1) L) ∧
        T ≤ TJRuns_tB CR e' Cs Cr d x ∧ S ≤ TJRuns_SB CR e' Cs x := by
    intro L hL hLlen hLy
    have hLm := TJRuns_len_le L m hL hLy
    obtain ⟨B, hBdef⟩ : ∃ B, B = bigBL (piWt I) L := ⟨_, rfl⟩
    have hB : B ≤ m * W + 1 := by
      have := TJRuns_wtL_le (piWt I) W hwW L
      have := Nat.mul_le_mul_right W hLm
      unfold bigBL at hBdef; omega
    -- `Λ`
    have hΛ : ∀ a < bigBL (piWt I) L, ptLam c tabEv (tpFamB I (x.2 + 1) L)
        (a + (x.2 + 1) * bigBL (piWt I) L) ≤ TJRuns_Lam Cr d k := by
      intro a ha
      rw [← hBdef] at ha ⊢
      obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = max 9 (((d + 1) * (2 * tpRho d (bParL d k) (x.2 + 1) *
          psDN d (x.2 + 1) (tpRho d (bParL d k) (x.2 + 1))) : ℕ) : ℝ) := ⟨_, rfl⟩
      have hM9 : 9 ≤ M := by rw [hMdef]; exact le_max_left _ _
      have hnv : (((d + 1) * L.length : ℕ) : ℝ) ≤ M := by
        rw [hMdef]
        refine le_trans ?_ (le_max_right _ _)
        have : (d + 1) * L.length ≤ (d + 1) * (2 * tpRho d (bParL d k) (x.2 + 1) *
            psDN d (x.2 + 1) (tpRho d (bParL d k) (x.2 + 1))) := by
          apply Nat.mul_le_mul_left
          rw [← hR', hDNdef]
          exact hLlen.le
        exact_mod_cast this
      have he : a + (x.2 + 1) * B ≤ (x.2 + 1 + 1) * bigBL (piWt I) L := by
        rw [← hBdef]
        have e : (x.2 + 1 + 1) * B = (x.2 + 1) * B + B := by ring
        omega
      have h1 := TFamLam_le c hc d I hlen (x.2 + 1) L M hM9 hnv (a + (x.2 + 1) * B) he
      have h2 := (hCr k (x.2 + 1) (by omega) hk hrho2).2 M hM9 (le_of_eq hMdef)
      have h3 : (2 : ℝ) ^ (c * Real.sqrt 2 * 3 * M / Real.sqrt (1 / 2 * Real.logb 2 M)) ≤
          (2 : ℝ) ^ (Cr * pkRate d k + Cr) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
      have h4 := Nat.le_ceil ((2 : ℝ) ^ (Cr * pkRate d k + Cr))
      have h5 : (ptLam c tabEv (tpFamB I (x.2 + 1) L) (a + (x.2 + 1) * B) : ℝ) ≤
          (TJRuns_Lam Cr d k : ℝ) := by
        unfold TJRuns_Lam; push_cast; linarith
      exact_mod_cast h5
    obtain ⟨T, S, hr, hT, hS⟩ := hR I (x.2 + 1) L (TJRuns_Lam Cr d k) hΛ
    rw [← hBdef] at hT hS
    have hsL := PSTop_size_nodup L m hL hLy
    have hsb := hCs I (x.2 + 1) L hlen
    have hsb' : size (tpFamB I (x.2 + 1) L) ≤ TJRuns_Sb Cs x := by
      unfold TJRuns_Sb
      rw [hIdef, hmdef]
      exact le_trans hsb (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hjB : (x.2 + 1 + 1) * B ≤ (m + 1) * (m * W + 1) :=
      Nat.mul_le_mul (by omega) hB
    refine ⟨T, S, hr, ?_, ?_⟩
    · unfold TJRuns_tB
      rw [hIdef, hmdef, hWdef, hKdef]
      exact le_trans hT (Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _)) _)
    · unfold TJRuns_SB
      rw [hIdef, hmdef, hWdef]
      have hs3 : size ((x.2 + 1 + 1) * B) ≤ size ((m + 1) * (m * W + 1)) := TJRuns_size_mono hjB
      have e1 : size ((I, x.2 + 1), L) = size I + size (x.2 + 1) + size L := rfl
      refine le_trans hS (le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        (Nat.le_add_right _ _))
  -- the body
  have hBod : ∀ (zc : PSC (Option ℕ)) (L : List ℕ), zc.1 = D → zc.2.1 < psHL D →
      size zc.2.2 ≤ TJRuns_Sc x → L.Nodup →
      L.length < 2 * psRho D * psDN (psDd D) (psJ D) (psRho D) →
      (∀ y ∈ L, y < (piSets (psI D)).length) →
      (famBodyB c1 cp x0).Runs (zc, L) (TJRuns_tB CR e' Cs Cr d x) (TJRuns_SB CR e' Cs x)
        (vB L.toFinset) := by
    rintro ⟨D', hi, acc⟩ L hzc _ _ hL hLlen hLy
    dsimp only at hzc
    subst hzc
    rw [hρdef, hDN'] at hLlen
    rw [hm'] at hLy
    obtain ⟨T, S, hr, hT, hS⟩ := hsB L hL hLlen hLy
    have hval : famVal I (x.2 + 1) L = vB L.toFinset := by
      rw [hvBdef]
      exact TJRuns_famVal_perm I (x.2 + 1) L (sortL L.toFinset) (by have h0 := hz.1.1; rw [hIdef] at h0; exact h0) hL
        (Finset.sort_nodup _ _) (by rw [hmdef]; exact hLy)
        (by rw [hmdef]; exact hsortlt _ (fun i hi => hLy i (List.mem_toFinset.1 hi)))
        (sortL_toFinset _).symm
    rw [hval] at hr
    have hr' := Stepped.mapIn_runs (f := fun p : PSC (Option ℕ) × List ℕ => ((psI p.1.1, psJ p.1.1), p.2))
      (M := famEvM c1 cp x0) (a := ((D', hi, acc), L)) (t := T) (S := S) (c := vB L.toFinset)
      (by rw [hDI, hJ]; exact hr)
    unfold famBodyB
    exact hr'.mono hT hS
  have hvB : ∀ K : Finset ℕ, K ⊆ Finset.range (piSets (psI D)).length →
      size (vB K) ≤ TJRuns_SB CR e' Cs x := by
    intro K hK
    rw [hm'] at hK
    have h1 := TJRuns_famVal_le I (x.2 + 1) (sortL K) (by rw [hWdef]; exact hwW)
      (Finset.sort_nodup _ _) (by rw [hmdef]; exact hsortlt K (fun i hi => Finset.mem_range.1 (hK hi)))
    rw [hmdef, hWdef] at h1
    have := TJRuns_le_size h1
    unfold TJRuns_SB TJRuns_Sc
    rw [hIdef, hmdef, hWdef]
    exact le_trans this (Nat.le_add_left _ _)
  have hSc : ∀ l, l <+: (List.range (psHL D)).flatMap (psConts D) →
      size (l.foldl (fun a K => optMax a (vB K)) none) ≤ TJRuns_Sc x := by
    intro l hl
    have h := TJRuns_le_fold' (V := m * W) vB l none (fun K hK => by
      have hK' : K ∈ (List.range (psHL D)).flatMap (psConts D) := hl.subset hK
      obtain ⟨hi, hhi, hKi⟩ := List.mem_flatMap.1 hK'
      have hs : sortL K ∈ psList D := by
        unfold psList
        exact List.mem_flatMap.2 ⟨hi, hhi, List.mem_map.2 ⟨K, hKi, rfl⟩⟩
      have h0 := TJRuns_famVal_le I (x.2 + 1) (sortL K) (by rw [hWdef]; exact hwW) (hcov.1 _ hs).1
        (by rw [hmdef]; exact (hcov.1 _ hs).2.1)
      rw [hmdef, hWdef] at h0
      exact h0)
      (fun a ha => by cases ha)
    have := TJRuns_le_size h
    unfold TJRuns_Sc
    rw [hIdef, hmdef, hWdef]
    exact this
  obtain ⟨Tf, Sf, hrf, hTf, hSf⟩ := hG (famBodyB c1 cp x0) optMax D (none : Option ℕ)
    (TJRuns_tB CR e' Cs Cr d x) (TJRuns_SB CR e' Cs x) (TJRuns_Sc x) vB hok (by rw [hρdef]; exact hlog) hBod hvB hSc
  have hval : ((List.range (psHL D)).flatMap (psConts D)).foldl (fun a K => optMax a (vB K)) none =
      (psList D).foldl (fun acc F => optMax acc (famVal I (x.2 + 1) F)) none := by
    unfold psList
    rw [← List.foldl_map (f := sortL)
      (g := fun acc F => optMax acc (famVal I (x.2 + 1) F)), List.map_flatMap]
  rw [hval] at hrf
  refine ⟨Tf, Sf, hrf, hTf, ?_⟩
  rw [hm', hρdef, hDN'] at hSf
  exact hSf

set_option maxHeartbeats 4000000 in
theorem TJRuns_sparseRaw (d : ℕ) (hd : 2 ≤ d) (c1 : ℕ) (hc1 : RingCSP.Unif.C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ (CR e' Cs C5 CO CPT CF : ℕ) (Cr : ℝ), 0 < Cr ∧
      (∀ k j : ℕ, 1 ≤ j → j ≤ k → 2 * tpRho d (bParL d k) j ≤ j →
        (d : ℝ) * tpRho d (bParL d k) j * Real.logb 2 ((j : ℝ) / tpRho d (bParL d k) j) ≤
          Cr * pkRate d k + Cr) ∧
      ∀ x : TC × ℕ, TJRuns_H d x → tpSmall d (tcB x.1) (x.2 + 1) = false →
      ∃ T S : ℕ, (tpSparseM c1 cp x0).Runs (x, leastPrimeAbove (psN (tcD x.1) (x.2 + 1))) T S
          (tpSparseVal x.1 (x.2 + 1)) ∧
        (T : ℝ) ≤ (CF * fieldT (lMu (psN d (x.2 + 1)) (d * psRho (tpPSDv x.1 (x.2 + 1)))) + 1 : ℕ) +
          ((TJRuns_tB CR e' Cs Cr d x : ℝ) + 1) * TJRuns_E C5 CO CPT (tpPSDv x.1 (x.2 + 1)) ∧
        S ≤ size x.1 + size x.2 + size (leastPrimeAbove (psN d (x.2 + 1))) +
          CF * ((tcPad x.1).length + 2) ^ CF +
          C5 * (size (tpPSDv x.1 (x.2 + 1)) +
            TJRuns_SO CO (tpPSDv x.1 (x.2 + 1)) (TJRuns_Sc x) + TJRuns_SB CR e' Cs x + TJRuns_Sc x +
            size (psHL (tpPSDv x.1 (x.2 + 1))) +
            ((piSets (tcI x.1)).length + psRho (tpPSDv x.1 (x.2 + 1)) +
              size (psDN d (x.2 + 1) (psRho (tpPSDv x.1 (x.2 + 1)))) + 2) ^ C5) + 1 := by
  obtain ⟨x0, hx0, CR, e', Cs, C5, CO, CPT, Cr, hCr0, hCr, hfold⟩ := TJRuns_sfold d hd c1 hc1 cp
  obtain ⟨CF, hF⟩ := LField_runs
  refine ⟨x0, hx0, CR, e', Cs, C5, CO, CPT, CF, Cr, hCr0, hCr, fun x hx hs => ?_⟩
  obtain ⟨hok, hlog, hDd, hJ, hR', hDI, -, -⟩ := TJRuns_sfacts d x hx hs
  have hx' := hx
  obtain ⟨hz, hdz, -, -, -⟩ := hx'
  obtain ⟨Tf, Sf, hrf, hTf, hSf⟩ := hfold x (tpPSDv x.1 (x.2 + 1)) hx hok hlog hDd hJ hR' hDI
  have hval : (psList (tpPSDv x.1 (x.2 + 1))).foldl
      (fun acc F => optMax acc (famVal (tcI x.1) (x.2 + 1) F)) none = tpSparseVal x.1 (x.2 + 1) := rfl
  rw [hval] at hrf
  -- the field
  have hμe : lMu (psN (tcD x.1) (tjJ x)) (tcD x.1 * tpRho (tcD x.1) (tcB x.1) (tjJ x)) =
      lMu (psN d (x.2 + 1)) (d * psRho (tpPSDv x.1 (x.2 + 1))) := by
    rw [hR', hdz, hz.2.2.1, hdz]; rfl
  generalize hμ : lMu (psN d (x.2 + 1)) (d * psRho (tpPSDv x.1 (x.2 + 1))) = μ at hμe ⊢
  have hN1 := (TJRuns_basic d x hx).2.2.2.2.1
  have hpad2 : 2 * μ + 2 ≤ (tcPad x.1).length := by
    have := hok.2.2.2.2.2.1
    rw [hDd, hJ] at this
    have hp : (psPad (tpPSDv x.1 (x.2 + 1))).length = (tcPad x.1).length := rfl
    rw [hp] at this
    unfold psPadLen at this
    rw [← hμ]; unfold lMu; omega
  obtain ⟨T4, S4, hr4, hT4, hS4⟩ := hF (tcPad x.1) μ hpad2
  have hr4' := Stepped.mapIn_runs (f := fun q : TJ × ℕ => (tcPad q.1.1,
      lMu (psN (tcD q.1.1) (tjJ q.1)) (tcD q.1.1 * tpRho (tcD q.1.1) (tcB q.1.1) (tjJ q.1))))
    (M := fieldM) (a := (x, leastPrimeAbove (psN (tcD x.1) (x.2 + 1)))) (t := T4) (S := S4)
    (c := fieldOf μ) (by
      show fieldM.Runs (tcPad x.1, lMu (psN (tcD x.1) (tjJ x))
        (tcD x.1 * tpRho (tcD x.1) (tcB x.1) (tjJ x))) T4 S4 (fieldOf μ)
      rw [hμe]; exact hr4)
  have hD : tpPSD (x.1, x.2) (leastPrimeAbove (psN (tcD x.1) (x.2 + 1))) (fieldOf μ) =
      tpPSDv x.1 (x.2 + 1) := by
    unfold tpPSDv
    rw [← hμe]
    rfl
  have hrf' := Stepped.mapIn_runs
    (f := fun q : (TJ × ℕ) × List Bool => (tpPSD q.1.1 q.1.2 q.2, (none : Option ℕ)))
    (M := psFoldM (famBodyB c1 cp x0) optMax)
    (a := ((x, leastPrimeAbove (psN (tcD x.1) (x.2 + 1))), fieldOf μ)) (t := Tf) (S := Sf)
    (c := tpSparseVal x.1 (x.2 + 1)) (by
      show (psFoldM (famBodyB c1 cp x0) optMax).Runs
        (tpPSD (x.1, x.2) (leastPrimeAbove (psN (tcD x.1) (x.2 + 1))) (fieldOf μ), none) Tf Sf _
      rw [hD]; exact hrf)
  have hrun := Stepped.bind_runs hr4' hrf'
  refine ⟨_, _, hrun, ?_, ?_⟩
  · have e : ((T4 + 1 + Tf : ℕ) : ℝ) = (T4 : ℝ) + 1 + Tf := by push_cast; ring
    rw [e]
    have : ((T4 + 1 : ℕ) : ℝ) ≤ ((CF * fieldT μ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    push_cast at this ⊢
    linarith
  · have e1 : size (x, leastPrimeAbove (psN (tcD x.1) (x.2 + 1))) =
        size x.1 + size x.2 + size (leastPrimeAbove (psN (tcD x.1) (x.2 + 1))) := rfl
    rw [e1, hdz]
    have := max_le_add_of_nonneg (a := size x.1 + size x.2 + size (leastPrimeAbove (psN d (x.2 + 1))) + S4)
      (b := Sf) (Nat.zero_le _) (Nat.zero_le _)
    omega

/-- `2^{pkRate}`. -/
noncomputable def TJRuns_X (d : ℕ) (x : TC × ℕ) : ℝ := (2 : ℝ) ^ (pkRate d (tcK x.1))
/-- The polynomial base of the time. -/
noncomputable def TJRuns_V (x : TC × ℕ) : ℝ :=
  (size x.1 : ℝ) + piN (tcI x.1) + piW (tcI x.1) + 2

theorem TJRuns_pk_nonneg (d k : ℕ) : 0 ≤ pkRate d k := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : 0 ≤ Real.logb 2 ((k : ℝ) + 2) := Real.logb_nonneg (by norm_num) (by linarith)
  have h4 : (1 : ℝ) ≤ Real.logb 2 ((k : ℝ) + 4) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    linarith
  have h2 : 0 ≤ Real.logb 2 (Real.logb 2 ((k : ℝ) + 4)) := Real.logb_nonneg (by norm_num) h4
  unfold pkRate
  dsimp only
  exact div_nonneg (mul_nonneg hk (Real.rpow_nonneg h2 _)) (Real.rpow_nonneg h1 _)

theorem TJRuns_X1 (d : ℕ) (x : TC × ℕ) : 1 ≤ TJRuns_X d x :=
  Real.one_le_rpow (by norm_num) (TJRuns_pk_nonneg _ _)

/-- `2^{C r + C} ≤ 2^{⌈C⌉} X^{⌈C⌉}`. -/
theorem TJRuns_rpowX (d : ℕ) (x : TC × ℕ) (Cr : ℝ) (hCr : 0 < Cr) :
    (2 : ℝ) ^ (Cr * pkRate d (tcK x.1) + Cr) ≤
      (2 : ℝ) ^ (⌈Cr⌉₊ : ℕ) * TJRuns_X d x ^ (⌈Cr⌉₊ : ℕ) := by
  have hpk := TJRuns_pk_nonneg d (tcK x.1)
  have hC : Cr ≤ (⌈Cr⌉₊ : ℝ) := Nat.le_ceil Cr
  have h1 : (2 : ℝ) ^ (Cr * pkRate d (tcK x.1) + Cr) ≤
      (2 : ℝ) ^ ((⌈Cr⌉₊ : ℝ) * pkRate d (tcK x.1) + (⌈Cr⌉₊ : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have := mul_le_mul_of_nonneg_right hC hpk
    linarith
  refine le_trans h1 (le_of_eq ?_)
  rw [Real.rpow_add (by norm_num), mul_comm (⌈Cr⌉₊ : ℝ), Real.rpow_mul (by norm_num),
    Real.rpow_natCast, Real.rpow_natCast, mul_comm]
  rfl

set_option maxHeartbeats 2000000 in
/-- Real facts of the sparse case. -/
theorem TJRuns_rf (d : ℕ) (Cr : ℝ) (hCr0 : 0 < Cr)
    (hCr : ∀ k j : ℕ, 1 ≤ j → j ≤ k → 2 * tpRho d (bParL d k) j ≤ j →
        (d : ℝ) * tpRho d (bParL d k) j * Real.logb 2 ((j : ℝ) / tpRho d (bParL d k) j) ≤
          Cr * pkRate d k + Cr)
    (x : TC × ℕ) (hx : TJRuns_H d x) (hs : tpSmall d (tcB x.1) (x.2 + 1) = false) :
    2 ≤ TJRuns_V x ∧ ((piSets (tcI x.1)).length : ℝ) ≤ TJRuns_V x ∧
      (piW (tcI x.1) : ℝ) ≤ TJRuns_V x ∧ (size (tcI x.1) : ℝ) ≤ TJRuns_V x ∧
      ((x.2 + 1 : ℕ) : ℝ) ≤ TJRuns_V x ∧ (size (x.2 + 1) : ℝ) ≤ TJRuns_V x + 1 ∧
      (psN d (x.2 + 1) : ℝ) ≤ TJRuns_V x ∧
      PSTop_FR (tpPSDv x.1 (x.2 + 1), 0) ≤ (2 : ℝ) ^ (⌈Cr⌉₊ : ℕ) * TJRuns_X d x ^ (⌈Cr⌉₊ : ℕ) ∧
      1 ≤ PSTop_FR (tpPSDv x.1 (x.2 + 1), 0) ∧
      PSTop_FV (tpPSDv x.1 (x.2 + 1), 0) ≤ 12 * TJRuns_V x ∧
      (TJRuns_Lam Cr d (tcK x.1) : ℝ) ≤ (2 : ℝ) ^ (⌈Cr⌉₊ : ℕ) * TJRuns_X d x ^ (⌈Cr⌉₊ : ℕ) + 2 ∧
      (fieldT (lMu (psN d (x.2 + 1)) (d * psRho (tpPSDv x.1 (x.2 + 1)))) : ℝ) ≤
        64 * TJRuns_V x ^ 2 * PSTop_FR (tpPSDv x.1 (x.2 + 1), 0) ^ 4 + 16 := by
  obtain ⟨hm, hpl, hN, hn, hN1, hWs, hIs, hj, hk, hd2, -⟩ := TJRuns_basic d x hx
  obtain ⟨hok, hlog, hDd, hJ, hR', hDI, hsD, hHL⟩ := TJRuns_sfacts d x hx hs
  generalize hDg : tpPSDv x.1 (x.2 + 1) = D at *
  have hV : TJRuns_V x = (size x.1 : ℝ) + piN (tcI x.1) + piW (tcI x.1) + 2 := rfl
  have h0 := Nat.cast_nonneg (α := ℝ) (size x.1)
  have h0' := Nat.cast_nonneg (α := ℝ) (piN (tcI x.1))
  have h0'' := Nat.cast_nonneg (α := ℝ) (piW (tcI x.1))
  have hV2 : 2 ≤ TJRuns_V x := by rw [hV]; linarith
  have hmV : ((piSets (tcI x.1)).length : ℝ) ≤ TJRuns_V x := by
    have : ((piSets (tcI x.1)).length : ℝ) ≤ size x.1 := by exact_mod_cast hm
    rw [hV]; linarith
  have hWV : (piW (tcI x.1) : ℝ) ≤ TJRuns_V x := by rw [hV]; linarith
  have hIV : (size (tcI x.1) : ℝ) ≤ TJRuns_V x := by
    have : (size (tcI x.1) : ℝ) ≤ size x.1 := by exact_mod_cast hIs
    rw [hV]; linarith
  have hjV : ((x.2 + 1 : ℕ) : ℝ) ≤ TJRuns_V x := le_trans (by exact_mod_cast hj) hmV
  have hsj : (size (x.2 + 1) : ℝ) ≤ TJRuns_V x + 1 := by
    have : (size (x.2 + 1) : ℝ) ≤ ((x.2 + 1 : ℕ) : ℝ) + 1 := by exact_mod_cast LTopRuns_size_le _
    linarith
  have hNV : (psN d (x.2 + 1) : ℝ) ≤ TJRuns_V x := by
    have : (psN d (x.2 + 1) : ℝ) ≤ size x.1 := by exact_mod_cast le_trans hN hpl
    rw [hV]; linarith
  -- `FR`
  set ρ := psRho D with hρ
  have hρ1 : 1 ≤ ρ := hok.2.2.1
  have hρj : 2 * ρ ≤ x.2 + 1 := by have := hok.2.2.2.1; rw [hJ] at this; exact this
  have hFR : PSTop_FR (D, 0) = (((x.2 + 1 : ℕ) : ℝ) / ρ) ^ (d * ρ) := by
    unfold PSTop_FR; dsimp only; rw [hDd, hJ]
  have hr2 : (2 : ℝ) ≤ ((x.2 + 1 : ℕ) : ℝ) / ρ := PSArith_r2 _ ρ hρ1 hρj
  have hFR1 : 1 ≤ PSTop_FR (D, 0) := by rw [hFR]; exact one_le_pow₀ (by linarith)
  have hFRX : PSTop_FR (D, 0) ≤ (2 : ℝ) ^ (⌈Cr⌉₊ : ℕ) * TJRuns_X d x ^ (⌈Cr⌉₊ : ℕ) := by
    have h1 := PSTop_rpow 1 d (x.2 + 1) ρ hρ1 (by omega)
    rw [pow_one] at h1
    rw [hFR, ← h1]
    refine le_trans ?_ (TJRuns_rpowX d x Cr hCr0)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h2 := hCr (tcK x.1) (x.2 + 1) (by omega) hk (by rw [← hR']; exact hρj)
    rw [← hR'] at h2
    push_cast at h2 ⊢
    linarith
  -- `FV`
  have hFV : PSTop_FV (D, 0) ≤ 12 * TJRuns_V x := by
    unfold PSTop_FV; dsimp only
    rw [hDI]
    have : (size D : ℝ) ≤ 6 * size x.1 + 6 := by exact_mod_cast hsD
    have h00 : (size (0 : ℕ) : ℝ) = 1 := by simp
    rw [h00, hV]; linarith
  -- `Λ`
  have hLam : (TJRuns_Lam Cr d (tcK x.1) : ℝ) ≤ (2 : ℝ) ^ (⌈Cr⌉₊ : ℕ) * TJRuns_X d x ^ (⌈Cr⌉₊ : ℕ) + 2 := by
    unfold TJRuns_Lam
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (2 : ℝ) ^ (Cr * pkRate d (tcK x.1) + Cr) by positivity)
    have h2 := TJRuns_rpowX d x Cr hCr0
    push_cast
    linarith
  -- the field
  have hfield : (fieldT (lMu (psN d (x.2 + 1)) (d * ρ)) : ℝ) ≤
      64 * TJRuns_V x ^ 2 * PSTop_FR (D, 0) ^ 4 + 16 := by
    have h4 : 4 ^ lMu (psN d (x.2 + 1)) (d * ρ) ≤ 4 * psN d (x.2 + 1) ^ 2 * 2 ^ (4 * (d * ρ)) := by
      unfold lMu
      have hc := PSTop_clog (psN d (x.2 + 1)) hN1
      have e : (4 : ℕ) ^ (Nat.clog 2 (psN d (x.2 + 1)) + 2 * (d * ρ)) =
          (2 ^ Nat.clog 2 (psN d (x.2 + 1))) ^ 2 * 2 ^ (4 * (d * ρ)) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
        congr 1; ring
      rw [e]
      have : (2 ^ Nat.clog 2 (psN d (x.2 + 1))) ^ 2 ≤ (2 * psN d (x.2 + 1)) ^ 2 :=
        Nat.pow_le_pow_left hc 2
      have e2 : (2 * psN d (x.2 + 1)) ^ 2 = 4 * psN d (x.2 + 1) ^ 2 := by ring
      exact Nat.mul_le_mul_right _ (by omega)
    have h4' : ((4 ^ lMu (psN d (x.2 + 1)) (d * ρ) : ℕ) : ℝ) ≤
        4 * (psN d (x.2 + 1) : ℝ) ^ 2 * (2 : ℝ) ^ (4 * (d * ρ)) := by exact_mod_cast h4
    have h2F : (2 : ℝ) ^ (4 * (d * ρ)) ≤ PSTop_FR (D, 0) ^ 4 := by
      rw [hFR]
      calc (2 : ℝ) ^ (4 * (d * ρ)) = ((2 : ℝ) ^ (d * ρ)) ^ 4 := by rw [← pow_mul, mul_comm]
        _ ≤ ((((x.2 + 1 : ℕ) : ℝ) / ρ) ^ (d * ρ)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hr2 _) 4
    have hN2 : (psN d (x.2 + 1) : ℝ) ^ 2 ≤ TJRuns_V x ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hNV 2
    unfold fieldT
    push_cast
    have : 4 * (psN d (x.2 + 1) : ℝ) ^ 2 * (2 : ℝ) ^ (4 * (d * ρ)) ≤
        4 * TJRuns_V x ^ 2 * PSTop_FR (D, 0) ^ 4 :=
      mul_le_mul (by linarith) h2F (by positivity) (by positivity)
    push_cast at h4'
    linarith
  exact ⟨hV2, hmV, hWV, hIV, hjV, hsj, hNV, hFRX, hFR1, hFV, hLam, hfield⟩

/-- Positivity after unfolding the bases. -/
macro "tjpos" : tactic => `(tactic| ((try simp only [TJRuns_V, TJRuns_X, PSTop_FQ, PSTop_FR, PSTop_FV]) <;> positivity))

/-- The space bound of the sparse case, as a polynomial in `U = size z + n + 2`. -/
def TJRuns_G (d CR e' Cs C5 CO CF U : ℕ) : ℕ :=
  4 * U + CF * (U + 2) ^ CF + C5 * (6 * U + 6 + CO * (5 * U ^ 2 + 9 * U + 12) ^ CO +
    (CR * (U ^ 2 + 6 * U + 8 + Cs * (U ^ 2 + 3 * U + 4) ^ Cs) ^ e' + 2 * U + 2) + (2 * U + 2) +
    (4 * U ^ 2 + 1) + ((50 * d + 2) * U + 18) ^ C5) + 1

set_option maxHeartbeats 2000000 in
theorem TJRuns_sbound (d : ℕ) (CR e' Cs C5 CO CF : ℕ) (x : TC × ℕ) (hx : TJRuns_H d x)
    (hs : tpSmall d (tcB x.1) (x.2 + 1) = false) (S : ℕ)
    (hS : S ≤ size x.1 + size x.2 + size (leastPrimeAbove (psN d (x.2 + 1))) +
          CF * ((tcPad x.1).length + 2) ^ CF +
          C5 * (size (tpPSDv x.1 (x.2 + 1)) +
            TJRuns_SO CO (tpPSDv x.1 (x.2 + 1)) (TJRuns_Sc x) + TJRuns_SB CR e' Cs x + TJRuns_Sc x +
            size (psHL (tpPSDv x.1 (x.2 + 1))) +
            ((piSets (tcI x.1)).length + psRho (tpPSDv x.1 (x.2 + 1)) +
              size (psDN d (x.2 + 1) (psRho (tpPSDv x.1 (x.2 + 1)))) + 2) ^ C5) + 1) :
    S ≤ TJRuns_G d CR e' Cs C5 CO CF (size x.1 + piN (tcI x.1) + 2) := by
  obtain ⟨hm, hpl, hN, hn, hN1, hWs, hIs, hj, hk, hd2, -⟩ := TJRuns_basic d x hx
  obtain ⟨hok, hlog, hDd, hJ, hR', hDI, hsD, hHL⟩ := TJRuns_sfacts d x hx hs
  generalize hDg : tpPSDv x.1 (x.2 + 1) = D at *
  generalize hU : size x.1 + piN (tcI x.1) + 2 = U
  have hρj : psRho D ≤ x.2 + 1 := by have := hok.2.2.2.1; rw [hJ] at this; omega
  have hρ1 : 1 ≤ psRho D := hok.2.2.1
  have s2 : size x.2 ≤ x.2 + 1 := LTopRuns_size_le _
  have s3 : size (leastPrimeAbove (psN d (x.2 + 1))) ≤ 2 * psN d (x.2 + 1) + 1 :=
    le_trans (LTopRuns_size_le _) (by have := S2Basic_leastPrime_le _ hN1; omega)
  have s6 : size (psHL D) ≤ 4 * piN (tcI x.1) ^ 2 + 1 :=
    le_trans (LTopRuns_size_le _) (by omega)
  have hnU : piN (tcI x.1) ≤ U := by omega
  have hn2 : piN (tcI x.1) ^ 2 ≤ U ^ 2 := Nat.pow_le_pow_left hnU 2
  have hmU : (piSets (tcI x.1)).length ≤ U := by omega
  have sm : size (piSets (tcI x.1)).length ≤ (piSets (tcI x.1)).length + 1 := LTopRuns_size_le _
  have s7 : TJRuns_Sc x ≤ 2 * U + 2 := by
    unfold TJRuns_Sc
    have := TJRuns_size_mul (piSets (tcI x.1)).length (piW (tcI x.1))
    omega
  have hmm : (piSets (tcI x.1)).length * ((piSets (tcI x.1)).length + 1) ≤ U * (U + 1) :=
    Nat.mul_le_mul hmU (by omega)
  have hρm : psRho D * ((piSets (tcI x.1)).length + 1) ≤ U * (U + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have eU2 : U * (U + 1) = U ^ 2 + U := by ring
  have s9 : TJRuns_Sb Cs x ≤ Cs * (U ^ 2 + 3 * U + 4) ^ Cs := by
    unfold TJRuns_Sb
    have := LTopRuns_size_le (x.2 + 1)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have s10 : size (((piSets (tcI x.1)).length + 1) *
      ((piSets (tcI x.1)).length * piW (tcI x.1) + 1)) ≤ 3 * U + 4 := by
    have h1 := TJRuns_size_mul ((piSets (tcI x.1)).length + 1)
      ((piSets (tcI x.1)).length * piW (tcI x.1) + 1)
    have h2 := TJRuns_size_succ ((piSets (tcI x.1)).length * piW (tcI x.1))
    have h3 := TJRuns_size_mul (piSets (tcI x.1)).length (piW (tcI x.1))
    have h4 := LTopRuns_size_le ((piSets (tcI x.1)).length + 1)
    omega
  have sSB : TJRuns_SB CR e' Cs x ≤
      CR * (U ^ 2 + 6 * U + 8 + Cs * (U ^ 2 + 3 * U + 4) ^ Cs) ^ e' + 2 * U + 2 := by
    unfold TJRuns_SB
    have := LTopRuns_size_le (x.2 + 1)
    have h := Nat.mul_le_mul_left CR (Nat.pow_le_pow_left
      (show size (tcI x.1) + size (x.2 + 1) +
        ((piSets (tcI x.1)).length * ((piSets (tcI x.1)).length + 1) + 1) + TJRuns_Sb Cs x +
        size (((piSets (tcI x.1)).length + 1) * ((piSets (tcI x.1)).length * piW (tcI x.1) + 1)) + 2 ≤
        U ^ 2 + 6 * U + 8 + Cs * (U ^ 2 + 3 * U + 4) ^ Cs by omega) e')
    omega
  have sSO : TJRuns_SO CO D (TJRuns_Sc x) ≤ CO * (5 * U ^ 2 + 9 * U + 12) ^ CO := by
    unfold TJRuns_SO
    rw [hDI]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have sDN : size (psDN d (x.2 + 1) (psRho D)) ≤ 16 + 50 * d * (x.2 + 1) :=
    PSTop_size_dN d (x.2 + 1) (psRho D) hρ1 hρj
  have hdj : 50 * d * (x.2 + 1) ≤ 50 * d * U := Nat.mul_le_mul_left _ (by omega)
  have sM : ((piSets (tcI x.1)).length + psRho D + size (psDN d (x.2 + 1) (psRho D)) + 2) ^ C5 ≤
      ((50 * d + 2) * U + 18) ^ C5 := by
    apply Nat.pow_le_pow_left
    have e : (50 * d + 2) * U = 50 * d * U + 2 * U := by ring
    omega
  have hpad : (tcPad x.1).length + 2 ≤ U + 2 := by omega
  have sF := Nat.mul_le_mul_left CF (Nat.pow_le_pow_left hpad CF)
  have sC := Nat.mul_le_mul_left C5 (show size D + TJRuns_SO CO D (TJRuns_Sc x) +
      TJRuns_SB CR e' Cs x + TJRuns_Sc x + size (psHL D) +
      ((piSets (tcI x.1)).length + psRho D + size (psDN d (x.2 + 1) (psRho D)) + 2) ^ C5 ≤
      6 * U + 6 + CO * (5 * U ^ 2 + 9 * U + 12) ^ CO +
      (CR * (U ^ 2 + 6 * U + 8 + Cs * (U ^ 2 + 3 * U + 4) ^ Cs) ^ e' + 2 * U + 2) + (2 * U + 2) +
      (4 * U ^ 2 + 1) + ((50 * d + 2) * U + 18) ^ C5 by omega)
  unfold TJRuns_G
  have hNp : psN d (x.2 + 1) ≤ size x.1 := le_trans hN hpl
  omega

/-- The predicate of the sparse case. -/
def TJRuns_SP (d : ℕ) (x : TC × ℕ) : Prop :=
  TJRuns_H d x ∧ tpSmall d (tcB x.1) (x.2 + 1) = false

/-- The space base. -/
noncomputable def TJRuns_U (x : TC × ℕ) : ℝ := (size x.1 : ℝ) + piN (tcI x.1) + 2

set_option maxHeartbeats 4000000 in
theorem TJRuns_sparse (d : ℕ) (hd : 2 ≤ d) (c1 : ℕ) (hc1 : RingCSP.Unif.C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ C : ℕ, ∀ x : TC × ℕ, TJRuns_SP d x →
      ∃ T S : ℕ, (tpSparseM c1 cp x0).Runs (x, leastPrimeAbove (psN (tcD x.1) (x.2 + 1))) T S
          (tpSparseVal x.1 (x.2 + 1)) ∧
        (T : ℝ) ≤ C * (TJRuns_X d x * TJRuns_V x) ^ C ∧ (S : ℝ) ≤ C * TJRuns_U x ^ C := by
  obtain ⟨x0, hx0, CR, e', Cs, C5, CO, CPT, CF, Cr, hCr0, hCr, hraw⟩ := TJRuns_sparseRaw d hd c1 hc1 cp
  obtain ⟨CT, hCT⟩ := TJRuns_Ebound C5 CO CPT
  set Cn := ⌈Cr⌉₊ with hCn
  set P := TJRuns_SP d with hP
  set Q : TC × ℕ → ℝ := fun x => TJRuns_X d x * TJRuns_V x with hQdef
  have hrf : ∀ x, P x → _ := fun x hx => TJRuns_rf d Cr hCr0 hCr x hx.1 hx.2
  have hX1 : ∀ x, P x → 1 ≤ TJRuns_X d x := fun x _ => TJRuns_X1 d x
  have hV2 : ∀ x, P x → 2 ≤ TJRuns_V x := fun x hx => (hrf x hx).1
  have hV0 : ∀ x, P x → 0 ≤ TJRuns_V x := fun x hx => by linarith [hV2 x hx]
  have hQ : ∀ x, P x → 1 ≤ Q x := fun x hx => by
    simp only [hQdef]; nlinarith [hX1 x hx, hV2 x hx]
  have pV : PSTop_PB P Q TJRuns_V := (PSTop_PB.base P Q).mono fun x hx => by
    simp only [hQdef]; nlinarith [hX1 x hx, hV2 x hx]
  have pX : PSTop_PB P Q (TJRuns_X d) := (PSTop_PB.base P Q).mono fun x hx => by
    simp only [hQdef]; nlinarith [hX1 x hx, hV2 x hx]
  have hR0 : ∀ x, P x → 0 ≤ (2 : ℝ) ^ Cn * TJRuns_X d x ^ Cn := fun x hx => by
    tjpos
  have pR : PSTop_PB P Q fun x => (2 : ℝ) ^ Cn * TJRuns_X d x ^ Cn := by
    have := PSTop_PB.cmul (2 ^ Cn) (PSTop_PB.pow (fun x hx => by linarith [hX1 x hx]) pX Cn)
    exact this.mono fun x _ => by push_cast; rfl
  -- `FQ`
  have pFQ : PSTop_PB P Q fun x => (CT : ℝ) * PSTop_FQ (tpPSDv x.1 (x.2 + 1), 0) ^ CT := by
    refine (PSTop_PB.cmul CT (PSTop_PB.pow (fun x hx => by tjpos)
      (PSTop_PB.mul hR0 (fun x hx => by tjpos) pR (PSTop_PB.cmul 12 pV)) CT)).mono ?_
    intro x hx
    obtain ⟨-, -, -, -, -, -, -, hFR, hFR1, hFV, -, -⟩ := hrf x hx
    have hFV0 : 0 ≤ PSTop_FV (tpPSDv x.1 (x.2 + 1), 0) := by
      unfold PSTop_FV; positivity
    have : PSTop_FQ (tpPSDv x.1 (x.2 + 1), 0) ≤
        (2 : ℝ) ^ Cn * TJRuns_X d x ^ Cn * (12 * TJRuns_V x) := by
      unfold PSTop_FQ
      exact mul_le_mul hFR hFV hFV0 (hR0 x hx)
    have h0 : 0 ≤ PSTop_FQ (tpPSDv x.1 (x.2 + 1), 0) := by tjpos
    push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 this CT) (Nat.cast_nonneg _)
  -- the field
  have pF : PSTop_PB P Q fun x =>
      ((CF * fieldT (lMu (psN d (x.2 + 1)) (d * psRho (tpPSDv x.1 (x.2 + 1)))) + 1 : ℕ) : ℝ) := by
    refine (PSTop_PB.addc hQ 1 (PSTop_PB.cmul CF (PSTop_PB.addc hQ 16 (PSTop_PB.mul
      (fun x hx => by tjpos) (fun x hx => pow_nonneg (hR0 x hx) _)
      (PSTop_PB.cmul 64 (PSTop_PB.pow hV0 pV 2)) (PSTop_PB.pow hR0 pR 4))))).mono ?_
    intro x hx
    obtain ⟨-, -, -, -, -, -, -, hFR, hFR1, -, -, hfield⟩ := hrf x hx
    have h4 : PSTop_FR (tpPSDv x.1 (x.2 + 1), 0) ^ 4 ≤ ((2 : ℝ) ^ Cn * TJRuns_X d x ^ Cn) ^ 4 :=
      pow_le_pow_left₀ (by linarith) hFR 4
    have : (fieldT (lMu (psN d (x.2 + 1)) (d * psRho (tpPSDv x.1 (x.2 + 1)))) : ℝ) ≤
        64 * TJRuns_V x ^ 2 * ((2 : ℝ) ^ Cn * TJRuns_X d x ^ Cn) ^ 4 + 16 := by
      have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 64 * TJRuns_V x ^ 2)
      linarith
    push_cast
    have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) CF)
    linarith
  -- the body time
  have pB : PSTop_PB P Q fun x => (TJRuns_tB CR e' Cs Cr d x : ℝ) + 1 := by
    refine (PSTop_PB.addc hQ 1 (PSTop_PB.addc hQ CR (PSTop_PB.mul (fun x hx => by tjpos)
      (fun x hx => by tjpos)
      (PSTop_PB.cmul CR (PSTop_PB.addc hQ 2 (PSTop_PB.pow hV0 pV 2)))
      (PSTop_PB.pow (fun x hx => by tjpos)
        (PSTop_PB.mul (fun x hx => by tjpos)
          (fun x hx => by tjpos)
          (PSTop_PB.addc hQ 2 pR)
          (PSTop_PB.addc hQ 2 (PSTop_PB.add hQ
            (PSTop_PB.cmul Cs (PSTop_PB.pow (fun x hx => by tjpos)
              (PSTop_PB.cmul 6 (PSTop_PB.pow hV0 pV 2)) Cs))
            (PSTop_PB.cmul 3 (PSTop_PB.pow hV0 pV 3))))) e')))).mono ?_
    intro x hx
    obtain ⟨hV2', hmV, hWV, hIV, hjV, hsj, -, -, -, -, hLam, -⟩ := hrf x hx
    set V := TJRuns_V x
    have hm0 := Nat.cast_nonneg (α := ℝ) (piSets (tcI x.1)).length
    have hW0 := Nat.cast_nonneg (α := ℝ) (piW (tcI x.1))
    have hmW : ((piSets (tcI x.1)).length : ℝ) * piW (tcI x.1) ≤ V ^ 2 := by
      rw [pow_two]; exact mul_le_mul hmV hWV hW0 (by linarith)
    have hSb : (TJRuns_Sb Cs x : ℝ) ≤ Cs * (6 * V ^ 2) ^ Cs := by
      unfold TJRuns_Sb
      push_cast
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply pow_le_pow_left₀ (by positivity)
      have : ((piSets (tcI x.1)).length : ℝ) * (((piSets (tcI x.1)).length : ℝ) + 1) ≤ V * (V + 1) :=
        mul_le_mul hmV (by linarith) (by linarith) (by linarith)
      nlinarith
    have hmm : (((piSets (tcI x.1)).length : ℝ) + 1) * (((piSets (tcI x.1)).length : ℝ) *
        piW (tcI x.1) + 1) ≤ 3 * V ^ 3 := by
      have : (((piSets (tcI x.1)).length : ℝ) + 1) * (((piSets (tcI x.1)).length : ℝ) *
          piW (tcI x.1) + 1) ≤ (V + 1) * (V ^ 2 + 1) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      nlinarith
    have hLam0 := Nat.cast_nonneg (α := ℝ) (TJRuns_Lam Cr d (tcK x.1))
    have hin : (TJRuns_Lam Cr d (tcK x.1) : ℝ) * ((TJRuns_Sb Cs x : ℝ) +
        (((piSets (tcI x.1)).length : ℝ) + 1) * (((piSets (tcI x.1)).length : ℝ) *
          piW (tcI x.1) + 1) + 2) ≤
        ((2 : ℝ) ^ Cn * TJRuns_X d x ^ Cn + 2) * (Cs * (6 * V ^ 2) ^ Cs + 3 * V ^ 3 + 2) :=
      mul_le_mul hLam (by linarith) (by positivity) (by have := hR0 x hx; linarith)
    unfold TJRuns_tB
    push_cast
    have h1 : (CR : ℝ) * (((piSets (tcI x.1)).length : ℝ) * piW (tcI x.1) + 2) ≤
        CR * (V ^ 2 + 2) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have h2 := pow_le_pow_left₀ (by positivity) hin e'
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith
  -- the time
  have pT : PSTop_PB P Q fun x =>
      ((CF * fieldT (lMu (psN d (x.2 + 1)) (d * psRho (tpPSDv x.1 (x.2 + 1)))) + 1 : ℕ) : ℝ) +
        ((TJRuns_tB CR e' Cs Cr d x : ℝ) + 1) *
          ((CT : ℝ) * PSTop_FQ (tpPSDv x.1 (x.2 + 1), 0) ^ CT) :=
    PSTop_PB.add hQ pF (PSTop_PB.mul (fun x hx => by tjpos)
      (fun x hx => by tjpos) pB pFQ)
  obtain ⟨KT, hKT⟩ := PSTop_PB.final hQ pT
  -- the space
  have hU2 : ∀ x, P x → 2 ≤ TJRuns_U x := fun x _ => by
    unfold TJRuns_U
    have := Nat.cast_nonneg (α := ℝ) (size x.1)
    have := Nat.cast_nonneg (α := ℝ) (piN (tcI x.1))
    linarith
  have hU1 : ∀ x, P x → 1 ≤ TJRuns_U x := fun x hx => by linarith [hU2 x hx]
  have hU0 : ∀ x, P x → 0 ≤ TJRuns_U x := fun x hx => by linarith [hU2 x hx]
  have pu : PSTop_PB P TJRuns_U TJRuns_U := PSTop_PB.base _ _
  have pu2 : PSTop_PB P TJRuns_U fun x => TJRuns_U x ^ 2 := PSTop_PB.pow hU0 pu 2
  have nn : ∀ x, P x → 0 ≤ TJRuns_U x ^ 2 := fun x hx => pow_nonneg (hU0 x hx) 2
  have pS : PSTop_PB P TJRuns_U fun x =>
      4 * TJRuns_U x + CF * (TJRuns_U x + 2) ^ CF + C5 * (6 * TJRuns_U x + 6 +
        CO * (5 * TJRuns_U x ^ 2 + 9 * TJRuns_U x + 12) ^ CO +
        (CR * (TJRuns_U x ^ 2 + 6 * TJRuns_U x + 8 + Cs * (TJRuns_U x ^ 2 + 3 * TJRuns_U x + 4) ^ Cs)
          ^ e' + 2 * TJRuns_U x + 2) + (2 * TJRuns_U x + 2) +
        (4 * TJRuns_U x ^ 2 + 1) + ((50 * d + 2) * TJRuns_U x + 18) ^ C5) + 1 := by
    have l1 : ∀ (a b c : ℕ), PSTop_PB P TJRuns_U fun x =>
        (a : ℝ) * TJRuns_U x ^ 2 + b * TJRuns_U x + c := fun a b c =>
      PSTop_PB.addc hU1 c (PSTop_PB.add hU1 (PSTop_PB.cmul a pu2) (PSTop_PB.cmul b pu))
    have l1n : ∀ (a b c : ℕ) x, P x → 0 ≤ (a : ℝ) * TJRuns_U x ^ 2 + b * TJRuns_U x + c :=
      fun a b c x hx => by have := hU0 x hx; positivity
    have hA := PSTop_PB.cmul 4 pu
    have hB := PSTop_PB.cmul CF (PSTop_PB.pow (l1n 0 1 2) (l1 0 1 2) CF)
    have hSO := PSTop_PB.cmul CO (PSTop_PB.pow (l1n 5 9 12) (l1 5 9 12) CO)
    have hSb := PSTop_PB.cmul Cs (PSTop_PB.pow (l1n 1 3 4) (l1 1 3 4) Cs)
    have hSB := PSTop_PB.add hU1 (PSTop_PB.cmul CR (PSTop_PB.pow (fun x hx => by
        have := l1n 1 6 8 x hx; have := l1n 1 3 4 x hx; positivity)
      (PSTop_PB.add hU1 (l1 1 6 8) hSb) e')) (l1 0 2 2)
    have hM := PSTop_PB.pow (l1n 0 (50 * d + 2) 18) (l1 0 (50 * d + 2) 18) C5
    have hin := PSTop_PB.add hU1 (PSTop_PB.add hU1 (PSTop_PB.add hU1 (PSTop_PB.add hU1
      (PSTop_PB.add hU1 (l1 0 6 6) hSO) hSB) (l1 0 2 2)) (l1 4 0 1)) hM
    refine (PSTop_PB.addc hU1 1 (PSTop_PB.add hU1 (PSTop_PB.add hU1 hA hB)
      (PSTop_PB.cmul C5 hin))).mono ?_
    intro x hx
    apply le_of_eq
    push_cast
    ring
  obtain ⟨KS, hKS⟩ := PSTop_PB.final hU1 pS
  refine ⟨x0, hx0, KT + KS, fun x hx => ?_⟩
  obtain ⟨T, S, hr, hT, hS⟩ := hraw x hx.1 hx.2
  obtain ⟨hok, hlog, -⟩ := TJRuns_sfacts d x hx.1 hx.2
  have hE := hCT (tpPSDv x.1 (x.2 + 1), 0) ⟨hok, hlog⟩
  refine ⟨T, S, hr, ?_, ?_⟩
  · have h1 : (T : ℝ) ≤ ((CF * fieldT (lMu (psN d (x.2 + 1)) (d * psRho (tpPSDv x.1 (x.2 + 1)))) + 1 : ℕ) : ℝ) +
        ((TJRuns_tB CR e' Cs Cr d x : ℝ) + 1) *
          ((CT : ℝ) * PSTop_FQ (tpPSDv x.1 (x.2 + 1), 0) ^ CT) := by
      have hE' : TJRuns_E C5 CO CPT (tpPSDv x.1 (x.2 + 1)) ≤
          CT * PSTop_FQ (tpPSDv x.1 (x.2 + 1), 0) ^ CT := hE
      have h0 : (0 : ℝ) ≤ (TJRuns_tB CR e' Cs Cr d x : ℝ) + 1 := by positivity
      have := mul_le_mul_of_nonneg_left hE' h0
      linarith
    have h2 := le_trans h1 (hKT x hx)
    have hQ1 := hQ x hx
    have hpw : Q x ^ KT ≤ Q x ^ (KT + KS) := pow_le_pow_right₀ hQ1 (by omega)
    have hc : (KT : ℝ) ≤ ((KT + KS : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right KT KS
    exact le_trans h2 (mul_le_mul hc hpw (by positivity) (Nat.cast_nonneg _))
  · have h1 := TJRuns_sbound d CR e' Cs C5 CO CF x hx.1 hx.2 S hS
    have h1' : (S : ℝ) ≤ (TJRuns_G d CR e' Cs C5 CO CF (size x.1 + piN (tcI x.1) + 2) : ℝ) := by
      exact_mod_cast h1
    have e : (TJRuns_G d CR e' Cs C5 CO CF (size x.1 + piN (tcI x.1) + 2) : ℝ) =
        4 * TJRuns_U x + CF * (TJRuns_U x + 2) ^ CF + C5 * (6 * TJRuns_U x + 6 +
        CO * (5 * TJRuns_U x ^ 2 + 9 * TJRuns_U x + 12) ^ CO +
        (CR * (TJRuns_U x ^ 2 + 6 * TJRuns_U x + 8 + Cs * (TJRuns_U x ^ 2 + 3 * TJRuns_U x + 4) ^ Cs)
          ^ e' + 2 * TJRuns_U x + 2) + (2 * TJRuns_U x + 2) +
        (4 * TJRuns_U x ^ 2 + 1) + ((50 * d + 2) * TJRuns_U x + 18) ^ C5) + 1 := by
      unfold TJRuns_G TJRuns_U; push_cast; ring
    rw [e] at h1'
    have h2 := le_trans h1' (hKS x hx)
    have hpw : TJRuns_U x ^ KS ≤ TJRuns_U x ^ (KT + KS) := pow_le_pow_right₀ (hU1 x hx) (by omega)
    have hc : (KS : ℝ) ≤ ((KT + KS : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left KS KT
    exact le_trans h2 (mul_le_mul hc hpw (pow_nonneg (hU0 x hx) _) (Nat.cast_nonneg _))

/-! ### The small case -/

theorem TJRuns_cube (j : ℕ) (hj : 10 ≤ j) : j ^ 3 ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have h1 : 10 * j ^ 2 ≤ j ^ 3 := by
      calc 10 * j ^ 2 = j ^ 2 * 10 := by ring
        _ ≤ j ^ 2 * j := Nat.mul_le_mul_left _ hj
        _ = j ^ 3 := by ring
    have h2 : (j + 1) ^ 3 = j ^ 3 + 3 * j ^ 2 + 3 * j + 1 := by ring
    have h3 : j ≤ j ^ 2 := by rw [pow_two]; exact Nat.le_mul_self j
    have h : (j + 1) ^ 3 ≤ 2 * j ^ 3 := by omega
    rw [pow_succ 2 j]; omega

/-- In the small case `j < 64 d²`. -/
theorem TJRuns_jbound (d b j : ℕ) (hd : 2 ≤ d) (hb : 2 ≤ b) (hj : 1 ≤ j)
    (h : j < 2 * tpRho d b j) : j < 64 * d ^ 2 := by
  unfold tpRho at h
  have hjb : 2 * (j / b) ≤ j := by
    have := Nat.div_mul_le_self j b
    have : 2 * (j / b) ≤ b * (j / b) := Nat.mul_le_mul_right _ hb
    nlinarith [Nat.div_mul_le_self j b]
  have hc : j < 2 * Nat.clog 2 (d * j) := by
    rcases le_total (j / b) (Nat.clog 2 (d * j)) with h' | h'
    · rw [max_eq_right h'] at h; exact h
    · rw [max_eq_left h'] at h; omega
  have hdj : 1 ≤ d * j := Nat.mul_pos (by omega) hj
  have h2 := PSTop_clog (d * j) hdj
  have h3 : 2 ^ (j + 1) ≤ (2 ^ Nat.clog 2 (d * j)) ^ 2 := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : (2 ^ Nat.clog 2 (d * j)) ^ 2 ≤ (2 * (d * j)) ^ 2 := Nat.pow_le_pow_left h2 2
  by_contra hcon
  push_neg at hcon
  have hj10 : 10 ≤ j := by nlinarith
  have h5 := TJRuns_cube j hj10
  have h6 : 2 * 2 ^ j ≤ 4 * (d * j) ^ 2 := by
    have e : (2 * (d * j)) ^ 2 = 4 * (d * j) ^ 2 := by ring
    rw [pow_succ] at h3; omega
  have h7 : j ^ 3 ≤ 2 * d ^ 2 * j ^ 2 := by
    have e : (d * j) ^ 2 = d ^ 2 * j ^ 2 := by ring
    nlinarith
  have h8 : j ≤ 2 * d ^ 2 := by
    have hj2 : 0 < j ^ 2 := by positivity
    have e : j ^ 3 = j * j ^ 2 := by ring
    rw [e] at h7
    exact Nat.le_of_mul_le_mul_right (by linarith) hj2
  omega

theorem TJRuns_rangeP (pad : List Unit) (N : ℕ) (h : N ≤ pad.length) :
    rangeP pad N = (List.range' 0 N).map (· + 1) := by
  unfold rangeP
  have h1 : ((pad.take N).zipIdx.map fun p => p.2 + 1) =
      ((pad.take N).zipIdx.map fun p => p.2).map (· + 1) := by
    rw [List.map_map]; rfl
  rw [h1, List.zipIdx_map_snd, List.length_take, min_eq_left h]

theorem TJRuns_size_rangeP (pad : List Unit) (N : ℕ) (h : N ≤ pad.length) :
    size (rangeP pad N) ≤ N * (N + 2) + 1 := by
  rw [TJRuns_rangeP pad N h]
  refine size_list_le' _ N (N + 1) (by simp) (fun v hv => ?_)
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
  rw [List.mem_range'_1] at ha
  have := LTopRuns_size_le (a + 1)
  omega

/-- The preferred-packing contexts of the small case are reachable. -/
theorem TJRuns_ctx (d : ℕ) (x : TC × ℕ) (hx : TJRuns_H d x) (hi : ℕ) :
    PCtxOK (tpPpCtx x (leastPrimeAbove (psN (tcD x.1) (x.2 + 1))) hi) (x.2 + 1) := by
  obtain ⟨hm, hpl, hN, hn, hN1, hWs, hIs, hj, hk, hd2, hpad⟩ := TJRuns_basic d x hx
  obtain ⟨hz, hdz, -, -, -⟩ := hx
  obtain ⟨hI, -, -, -, -⟩ := hz
  have hpp : ppPadLen (psN d (x.2 + 1)) d (x.2 + 1) ≤ (tcPad x.1).length := by
    refine le_trans ?_ hpad
    unfold ppPadLen tpPadLen psPadLen psN
    have h1 : (d * (x.2 + 1)) ^ 2 ≤ (d * (piSets (tcI x.1)).length) ^ 2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hj) 2
    have h2 := Nat.clog_mono_right 2 h1
    have h3 : d * (x.2 + 1) ≤ d * (piSets (tcI x.1)).length := Nat.mul_le_mul_left _ hj
    omega
  unfold PCtxOK tpPpCtx
  rw [hdz] at hI ⊢
  refine ⟨PSImage_ok (tcI x.1) d _ _ hi hI hN1, (by show 1 ≤ d; omega), by omega, ?_, hpp, rfl⟩
  show x.2 + 1 ≤ psN d (x.2 + 1)
  unfold psN
  have h1 : x.2 + 1 ≤ d * (x.2 + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : d * (x.2 + 1) ≤ (d * (x.2 + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  omega

/-- The space bound of the small case. -/
def TJRuns_Gs (d CP U : ℕ) : ℕ :=
  13 * U ^ 2 + 18 * U + 13 + CP * ((d + 1) * U ^ 2 + (2 * d + 8) * U + 5) ^ CP

set_option maxHeartbeats 4000000 in
theorem TJRuns_smallRaw (d : ℕ) (hd : 2 ≤ d) : ∃ CP KP : ℕ, ∀ x : TC × ℕ, TJRuns_H d x →
    tpSmall d (tcB x.1) (x.2 + 1) = true →
    ∃ T S : ℕ, tpSmallM.Runs (x, leastPrimeAbove (psN (tcD x.1) (x.2 + 1))) T S
        (tpSmallVal x.1 (x.2 + 1)) ∧
      T ≤ 4 * (size x.1 + piN (tcI x.1) + 2) ^ 2 * (CP * KP + CP + 3) ∧
      S ≤ TJRuns_Gs d CP (size x.1 + piN (tcI x.1) + 2) := by
  obtain ⟨CP, hCP⟩ := PPLoop_runs
  obtain ⟨CT, hCT⟩ := PPT_le
  set J := 64 * d ^ 2 with hJ
  set KP := CT * ((d * J) ^ 2 + 2) ^ (CT * (1 + J)) * 2 ^ (CT * d * J) with hKP
  refine ⟨CP, KP, fun x hx hs => ?_⟩
  obtain ⟨hm, hpl, hN, hn, hN1, hWs, hIs, hj, hk, hd2, hpad⟩ := TJRuns_basic d x hx
  have hx' := hx
  obtain ⟨hz, hdz, hlen, hwW, -⟩ := hx'
  have hjJ : x.2 + 1 < J := by
    have hb : 2 ≤ tcB x.1 := by rw [hz.2.2.1]; exact le_max_left _ _
    have h := hs
    unfold tpSmall at h
    exact TJRuns_jbound d (tcB x.1) (x.2 + 1) hd hb (by omega) (of_decide_eq_true h)
  set PN := leastPrimeAbove (psN (tcD x.1) (x.2 + 1)) with hPN
  set g := rangeP (tcPad x.1) (psN (tcD x.1) (tjJ x)) with hg
  set U := size x.1 + piN (tcI x.1) + 2 with hU
  -- one hash index
  have hone : ∀ hi, hi < (tcPn x.1 - 1) * tcPn x.1 → ∃ t Sm,
      t ≤ CP * KP + CP + 2 ∧ Sm ≤ 9 * U ^ 2 + 12 * U + 8 +
        CP * ((d + 1) * U ^ 2 + (2 * d + 8) * U + 5) ^ CP ∧
      (Stepped.bind
        (Stepped.mapIn (fun p : (TJ × ℕ) × ℕ =>
            (tpPpCtx p.1.1 p.1.2 p.2, tjJ p.1.1, rangeP (tcPad p.1.1.1) (psN (tcD p.1.1.1) (tjJ p.1.1))))
          ppM)
        (Stepped.ofFun fun r : ((TJ × ℕ) × ℕ) × Option (List ℕ) =>
          r.2.map (wtL (piWt (tcI r.1.1.1.1))))).Runs ((x, PN), hi) t Sm
        ((ppVal (tpPpCtx x PN hi) (x.2 + 1) g).map (wtL (piWt (tcI x.1)))) := by
    intro hi hhi
    have hok : PCtxOK (tpPpCtx x PN hi) (x.2 + 1) := TJRuns_ctx d x hx hi
    obtain ⟨Tp, Sp, hr, hTp, hSp⟩ := hCP _ (x.2 + 1) g hok
    have hr1 := Stepped.mapIn_runs (f := fun p : (TJ × ℕ) × ℕ =>
        (tpPpCtx p.1.1 p.1.2 p.2, tjJ p.1.1, rangeP (tcPad p.1.1.1) (psN (tcD p.1.1.1) (tjJ p.1.1))))
      (M := ppM) (a := ((x, PN), hi)) hr
    have hr2 := Stepped.ofFun_runs (fun r : ((TJ × ℕ) × ℕ) × Option (List ℕ) =>
          r.2.map (wtL (piWt (tcI r.1.1.1.1)))) (((x, PN), hi), ppVal (tpPpCtx x PN hi) (x.2 + 1) g)
    have hrun := Stepped.bind_runs hr1 hr2
    refine ⟨_, _, ?_, ?_, hrun⟩
    · -- time
      have hpt := hCT _ (x.2 + 1) hok
      have hN' : piN (tpPpCtx x PN hi).2.1 = psN d (x.2 + 1) := by
        show psN (tcD x.1) (x.2 + 1) = _; rw [hdz]
      have hd' : (tpPpCtx x PN hi).2.2.1 = d := hdz
      rw [hN', hd'] at hpt
      have hNJ : psN d (x.2 + 1) ≤ (d * J) ^ 2 := by
        unfold psN; exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hjJ.le) 2
      have hlog : Nat.log 2 (x.2 + 1) ≤ J := le_trans (Nat.log_le_self 2 _) hjJ.le
      have hb1 : ((psN d (x.2 + 1) : ℝ) + 2) ^ (CT * (1 + Nat.log 2 (x.2 + 1))) ≤
          (((d * J) ^ 2 + 2 : ℕ) : ℝ) ^ (CT * (1 + J)) := by
        calc ((psN d (x.2 + 1) : ℝ) + 2) ^ (CT * (1 + Nat.log 2 (x.2 + 1)))
            ≤ (((d * J) ^ 2 + 2 : ℕ) : ℝ) ^ (CT * (1 + Nat.log 2 (x.2 + 1))) :=
              pow_le_pow_left₀ (by positivity) (by push_cast; exact_mod_cast (by omega)) _
          _ ≤ _ := pow_le_pow_right₀ (by have := sq_nonneg ((d : ℝ) * J); push_cast; linarith)
              (Nat.mul_le_mul_left _ (by omega))
      have hb2 : (2 : ℝ) ^ (CT * d * (x.2 + 1)) ≤ (2 : ℝ) ^ (CT * d * J) :=
        pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hjJ.le)
      have hppT : (ppT (tpPpCtx x PN hi) (x.2 + 1) (x.2 + 1) : ℝ) ≤ KP := by
        rw [hKP]; push_cast
        refine le_trans hpt ?_
        push_cast at hb1
        have := mul_le_mul hb1 hb2 (by positivity) (by positivity)
        calc (CT : ℝ) * ((psN d (x.2 + 1) : ℝ) + 2) ^ (CT * (1 + Nat.log 2 (x.2 + 1))) *
              (2 : ℝ) ^ (CT * d * (x.2 + 1))
            = CT * (((psN d (x.2 + 1) : ℝ) + 2) ^ (CT * (1 + Nat.log 2 (x.2 + 1))) *
              (2 : ℝ) ^ (CT * d * (x.2 + 1))) := by ring
          _ ≤ CT * ((((d : ℝ) * J) ^ 2 + 2) ^ (CT * (1 + J)) * (2 : ℝ) ^ (CT * d * J)) :=
              mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
          _ = _ := by ring
      have hppT' : ppT (tpPpCtx x PN hi) (x.2 + 1) (x.2 + 1) ≤ KP := by exact_mod_cast hppT
      have := Nat.mul_le_mul_left CP hppT'
      omega
    · -- space
      have hI : PIOK (tcI x.1) d := by rw [← hdz]; exact hz.1
      have hPn : tcPn x.1 = leastPrimeAbove (piN (tcI x.1)) := hz.2.2.2.2
      have hPn2 : tcPn x.1 ≤ 2 * piN (tcI x.1) := by rw [hPn]; exact S2Basic_leastPrime_le _ hn
      have hHL : (tcPn x.1 - 1) * tcPn x.1 ≤ 4 * piN (tcI x.1) ^ 2 := by
        have : (tcPn x.1 - 1) * tcPn x.1 ≤ (2 * piN (tcI x.1)) * (2 * piN (tcI x.1)) :=
          Nat.mul_le_mul (by omega) hPn2
        nlinarith
      have hsi : size hi ≤ 4 * piN (tcI x.1) ^ 2 := le_trans (LTopRuns_size_le hi) (by omega)
      have hsx2 : size x.2 ≤ x.2 + 1 := LTopRuns_size_le _
      have hsPN : size PN ≤ 2 * psN d (x.2 + 1) + 1 := by
        rw [hPN, hdz]
        exact le_trans (LTopRuns_size_le _) (by have := S2Basic_leastPrime_le _ hN1; omega)
      have himg := PSOracle_img_size (tcI x.1) d (psN d (x.2 + 1)) (tcPn x.1) hi hI hN1
      have himg' : size (tpPpCtx x PN hi).2.1 ≤ psN d (x.2 + 1) + 2 + 2 * size (tcI x.1) +
          size (tcI x.1) * (d * (psN d (x.2 + 1) + 2) + 1 + 1) := by
        show size (imgInst (tcI x.1) (psN (tcD x.1) (x.2 + 1)) (tcPn x.1) hi) ≤ _
        rw [hdz]; exact himg
      have hpad' : (tpPpCtx x PN hi).1.length = (tcPad x.1).length := rfl
      have hgs : size g ≤ psN d (x.2 + 1) * (psN d (x.2 + 1) + 2) + 1 := by
        rw [hg]
        show size (rangeP (tcPad x.1) (psN (tcD x.1) (x.2 + 1))) ≤ _
        rw [hdz]; exact TJRuns_size_rangeP _ _ hN
      have hgood := PPFrame_rec_good (tpPpCtx x PN hi) (x.2 + 1) (x.2 + 1) g
      have hmimg : (piSets (tpPpCtx x PN hi).2.1).length = (piSets (tcI x.1)).length := by
        show ((piSets (tcI x.1)).map _).length = _; rw [List.length_map]
      rw [hmimg] at hgood
      have hpv : size (ppVal (tpPpCtx x PN hi) (x.2 + 1) g) ≤
          (x.2 + 1) * ((piSets (tcI x.1)).length + 2) + 2 :=
        PPFrame_good_size hgood (L := x.2 + 1) (by omega)
      have hv : TJRuns_le ((piSets (tcI x.1)).length * piW (tcI x.1))
          ((ppVal (tpPpCtx x PN hi) (x.2 + 1) g).map (wtL (piWt (tcI x.1)))) := by
        intro a ha
        obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 ha
        have h1 := TJRuns_wtL_le (piWt (tcI x.1)) (piW (tcI x.1)) hwW l
        have h2 := (hgood l hl).1
        have := Nat.mul_le_mul_right (piW (tcI x.1)) (show l.length ≤ (piSets (tcI x.1)).length by omega)
        exact le_trans h1 this
      have hvs := TJRuns_le_size hv
      have hmW := TJRuns_size_mul (piSets (tcI x.1)).length (piW (tcI x.1))
      have hsm := LTopRuns_size_le (piSets (tcI x.1)).length
      have e1 : size ((x, PN), hi) = size x.1 + size x.2 + size PN + size hi := rfl
      have e2 : size (((x, PN), hi), ppVal (tpPpCtx x PN hi) (x.2 + 1) g) =
          size ((x, PN), hi) + size (ppVal (tpPpCtx x PN hi) (x.2 + 1) g) := rfl
      have hNU : psN d (x.2 + 1) ≤ U := by omega
      have hsU : size (tcI x.1) ≤ U := by omega
      have hnU : piN (tcI x.1) ≤ U := by omega
      have hjU : x.2 + 1 ≤ U := by omega
      have hmU : (piSets (tcI x.1)).length ≤ U := by omega
      have p1 : size (tcI x.1) * (d * (psN d (x.2 + 1) + 2) + 1 + 1) ≤ U * (d * (U + 2) + 2) :=
        Nat.mul_le_mul hsU (by have := Nat.mul_le_mul_left d (show psN d (x.2 + 1) + 2 ≤ U + 2 by omega); omega)
      have p2 : psN d (x.2 + 1) * (psN d (x.2 + 1) + 2) ≤ U * (U + 2) := Nat.mul_le_mul hNU (by omega)
      have p3 : piN (tcI x.1) ^ 2 ≤ U ^ 2 := Nat.pow_le_pow_left hnU 2
      have p4 : (x.2 + 1) * ((piSets (tcI x.1)).length + 2) ≤ U * (U + 2) :=
        Nat.mul_le_mul hjU (by omega)
      have hSp' : Sp ≤ CP * ((d + 1) * U ^ 2 + (2 * d + 8) * U + 5) ^ CP := by
        refine le_trans hSp (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
        rw [hpad']
        have e3 : U * (d * (U + 2) + 2) = d * U ^ 2 + 2 * d * U + 2 * U := by ring
        have e4 : U * (U + 2) = U ^ 2 + 2 * U := by ring
        have e5 : (d + 1) * U ^ 2 + (2 * d + 8) * U + 5 = d * U ^ 2 + 2 * d * U + U ^ 2 + 8 * U + 5 := by ring
        omega
      have e4 : U * (U + 2) = U ^ 2 + 2 * U := by ring
      have hmax : ∀ a b : ℕ, max a b ≤ a + b := fun a b => max_le (by omega) (by omega)
      have := hmax (size ((x, PN), hi) + Sp) (max (size (((x, PN), hi),
        ppVal (tpPpCtx x PN hi) (x.2 + 1) g)) (size ((fun r : ((TJ × ℕ) × ℕ) × Option (List ℕ) =>
          r.2.map (wtL (piWt (tcI r.1.1.1.1)))) (((x, PN), hi), ppVal (tpPpCtx x PN hi) (x.2 + 1) g))) + 1)
      have := hmax (size (((x, PN), hi), ppVal (tpPpCtx x PN hi) (x.2 + 1) g))
        (size ((fun r : ((TJ × ℕ) × ℕ) × Option (List ℕ) =>
          r.2.map (wtL (piWt (tcI r.1.1.1.1)))) (((x, PN), hi), ppVal (tpPpCtx x PN hi) (x.2 + 1) g)))
      have hfr : size ((fun r : ((TJ × ℕ) × ℕ) × Option (List ℕ) =>
          r.2.map (wtL (piWt (tcI r.1.1.1.1)))) (((x, PN), hi), ppVal (tpPpCtx x PN hi) (x.2 + 1) g)) ≤
          2 * U + 2 := by
        show size ((ppVal (tpPpCtx x PN hi) (x.2 + 1) g).map (wtL (piWt (tcI x.1)))) ≤ _
        omega
      have hsa : size ((x, PN), hi) ≤ 4 * U ^ 2 + 4 * U + 1 := by
        rw [e1]
        have : size x.1 ≤ U := by omega
        omega
      have hsr : size (((x, PN), hi), ppVal (tpPpCtx x PN hi) (x.2 + 1) g) ≤ 5 * U ^ 2 + 6 * U + 3 := by
        rw [e2]; omega
      dsimp only
      have m1 := hmax (size ((x, PN), hi) + Sp) (max (size (((x, PN), hi),
        ppVal (tpPpCtx x PN hi) (x.2 + 1) g))
          (size ((ppVal (tpPpCtx x PN hi) (x.2 + 1) g).map (wtL (piWt (tcI x.1))))) + 1)
      have m2 := hmax (size (((x, PN), hi), ppVal (tpPpCtx x PN hi) (x.2 + 1) g))
        (size ((ppVal (tpPpCtx x PN hi) (x.2 + 1) g).map (wtL (piWt (tcI x.1)))))
      have hfr' : size ((ppVal (tpPpCtx x PN hi) (x.2 + 1) g).map (wtL (piWt (tcI x.1)))) ≤
          2 * U + 2 := hfr
      omega
  -- the fold over the hash entries
  set v : ℕ → Option ℕ := fun hi => (ppVal (tpPpCtx x PN hi) (x.2 + 1) g).map (wtL (piWt (tcI x.1)))
    with hvdef
  set Sm := 9 * U ^ 2 + 12 * U + 8 + CP * ((d + 1) * U ^ 2 + (2 * d + 8) * U + 5) ^ CP with hSm
  have hM : ∀ hi < (tcPn (x, PN).1.1 - 1) * tcPn (x, PN).1.1,
      (Stepped.bind
        (Stepped.mapIn (fun p : (TJ × ℕ) × ℕ =>
            (tpPpCtx p.1.1 p.1.2 p.2, tjJ p.1.1, rangeP (tcPad p.1.1.1) (psN (tcD p.1.1.1) (tjJ p.1.1))))
          ppM)
        (Stepped.ofFun fun r : ((TJ × ℕ) × ℕ) × Option (List ℕ) =>
          r.2.map (wtL (piWt (tcI r.1.1.1.1))))).Runs ((x, PN), hi) (CP * KP + CP + 2) Sm (v hi) := by
    intro hi hhi
    obtain ⟨t, S', ht, hS', hr⟩ := hone hi hhi
    exact hr.mono ht hS'
  have hvle : ∀ hi, TJRuns_le ((piSets (tcI x.1)).length * piW (tcI x.1)) (v hi) := by
    intro hi a ha
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 ha
    have hgood := PPFrame_rec_good (tpPpCtx x PN hi) (x.2 + 1) (x.2 + 1) g
    have hmimg : (piSets (tpPpCtx x PN hi).2.1).length = (piSets (tcI x.1)).length := by
      show ((piSets (tcI x.1)).map _).length = _; rw [List.length_map]
    have h1 := TJRuns_wtL_le (piWt (tcI x.1)) (piW (tcI x.1)) hwW l
    have h2 := (hgood l hl).1
    have := Nat.mul_le_mul_right (piW (tcI x.1)) (show l.length ≤ (piSets (tcI x.1)).length by omega)
    exact le_trans h1 this
  have hsmW := TJRuns_size_mul (piSets (tcI x.1)).length (piW (tcI x.1))
  have hsm := LTopRuns_size_le (piSets (tcI x.1)).length
  have hc : ∀ k ≤ (tcPn (x, PN).1.1 - 1) * tcPn (x, PN).1.1,
      size ((List.range k).foldl (fun c y => (fun acc (_ : ℕ) o => optMax acc o) c y (v y))
        ((fun _ : TJ × ℕ => (none : Option ℕ)) (x, PN))) ≤ 2 * U + 2 := by
    intro k _
    have h := TJRuns_le_fold' v (List.range k) none (fun y _ => hvle y) (fun a ha => by cases ha)
    have := TJRuns_le_size h
    dsimp only
    omega
  have hrun := Stepped.foldRange_runs (N := fun q : TJ × ℕ => (tcPn q.1.1 - 1) * tcPn q.1.1)
    (g := fun acc (_ : ℕ) o => optMax acc o) (c₀ := fun _ : TJ × ℕ => (none : Option ℕ))
    (a := (x, PN)) (fun _ => CP * KP + CP + 2) v (2 * U + 2) Sm hM hc
  have hval : (List.range ((tcPn (x, PN).1.1 - 1) * tcPn (x, PN).1.1)).foldl
      (fun c y => (fun acc (_ : ℕ) o => optMax acc o) c y (v y))
        ((fun _ : TJ × ℕ => (none : Option ℕ)) (x, PN)) = tpSmallVal x.1 (x.2 + 1) := by
    unfold tpSmallVal
    rw [List.foldl_map]
    rfl
  rw [hval] at hrun
  refine ⟨_, _, hrun, ?_, ?_⟩
  · have hPn : tcPn x.1 = leastPrimeAbove (piN (tcI x.1)) := hz.2.2.2.2
    have hPn2 : tcPn x.1 ≤ 2 * piN (tcI x.1) := by rw [hPn]; exact S2Basic_leastPrime_le _ hn
    have hHL : (tcPn x.1 - 1) * tcPn x.1 ≤ 4 * U ^ 2 := by
      have : (tcPn x.1 - 1) * tcPn x.1 ≤ (2 * piN (tcI x.1)) * (2 * piN (tcI x.1)) :=
        Nat.mul_le_mul (by omega) hPn2
      have h3 : piN (tcI x.1) ^ 2 ≤ U ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact Nat.mul_le_mul (by exact hHL) le_rfl
  · have hPn : tcPn x.1 = leastPrimeAbove (piN (tcI x.1)) := hz.2.2.2.2
    have hPn2 : tcPn x.1 ≤ 2 * piN (tcI x.1) := by rw [hPn]; exact S2Basic_leastPrime_le _ hn
    have hHL : (tcPn x.1 - 1) * tcPn x.1 ≤ 4 * U ^ 2 := by
      have : (tcPn x.1 - 1) * tcPn x.1 ≤ (2 * piN (tcI x.1)) * (2 * piN (tcI x.1)) :=
        Nat.mul_le_mul (by omega) hPn2
      have h3 : piN (tcI x.1) ^ 2 ≤ U ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    have hsH := le_trans (LTopRuns_size_le ((tcPn x.1 - 1) * tcPn x.1)) (Nat.add_le_add_right hHL 1)
    have e1 : size (x, PN) = size x.1 + size x.2 + size PN := rfl
    have hsx2 : size x.2 ≤ x.2 + 1 := LTopRuns_size_le _
    have hsPN : size PN ≤ 2 * psN d (x.2 + 1) + 1 := by
      rw [hPN, hdz]
      exact le_trans (LTopRuns_size_le _) (by have := S2Basic_leastPrime_le _ hN1; omega)
    unfold TJRuns_Gs
    dsimp only
    rw [e1]
    omega
/-- The polynomial `TJRuns_Gs` is at most `K U^K`. -/
theorem TJRuns_Gs_le (d CP U : ℕ) (hU : 1 ≤ U) :
    TJRuns_Gs d CP U ≤ (44 + CP * (3 * d + 14) ^ CP) * U ^ (2 * CP + 2) := by
  unfold TJRuns_Gs
  have h1 : (d + 1) * U ^ 2 + (2 * d + 8) * U + 5 ≤ (3 * d + 14) * U ^ 2 := by
    have : U ≤ U ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ hU
    have : 1 ≤ U ^ 2 := Nat.one_le_pow _ _ hU
    nlinarith
  have h2 : ((3 * d + 14) * U ^ 2) ^ CP = (3 * d + 14) ^ CP * U ^ (2 * CP) := by
    rw [mul_pow, ← pow_mul]
  have h3 : U ^ (2 * CP) ≤ U ^ (2 * CP + 2) := Nat.pow_le_pow_right hU (by omega)
  have h4 : U ^ 2 ≤ U ^ (2 * CP + 2) := Nat.pow_le_pow_right hU (by omega)
  have h5 : U ≤ U ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ hU
  have h6 : 1 ≤ U ^ 2 := Nat.one_le_pow _ _ hU
  have h7 := Nat.mul_le_mul_left CP (Nat.pow_le_pow_left h1 CP)
  rw [h2] at h7
  have h8 : CP * ((3 * d + 14) ^ CP * U ^ (2 * CP)) ≤
      CP * (3 * d + 14) ^ CP * U ^ (2 * CP + 2) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_left _ h3
  have e : (44 + CP * (3 * d + 14) ^ CP) * U ^ (2 * CP + 2) =
      44 * U ^ (2 * CP + 2) + CP * (3 * d + 14) ^ CP * U ^ (2 * CP + 2) := by ring
  rw [e]
  nlinarith

set_option maxHeartbeats 4000000 in
theorem TJRuns_main (d : ℕ) (hd : 2 ≤ d) (c1 : ℕ) (hc1 : RingCSP.Unif.C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ C : ℕ, ∀ x : TC × ℕ, TJRuns_H d x →
      ∃ T S : ℕ, (tpJM c1 cp x0).Runs x T S (tpJVal x.1 (x.2 + 1)) ∧
        (T : ℝ) ≤ C * (TJRuns_X d x * TJRuns_V x) ^ C ∧ (S : ℝ) ≤ C * TJRuns_U x ^ C := by
  obtain ⟨x0, hx0, Cs, hsp⟩ := TJRuns_sparse d hd c1 hc1 cp
  obtain ⟨CP, KP, hsm⟩ := TJRuns_smallRaw d hd
  set K0 := CP * KP + CP + 3 with hK0
  set KG := 44 + CP * (3 * d + 14) ^ CP with hKG
  set C := 129 + 4 * K0 + Cs + 2 + 70 + KG + 2 * CP + 2 with hC
  refine ⟨x0, hx0, C, fun x hx => ?_⟩
  obtain ⟨hm, hpl, hN, hn, hN1, hWs, hIs, hj, hk, hd2, -⟩ := TJRuns_basic d x hx
  have hx' := hx
  obtain ⟨hz, hdz, -, -, -⟩ := hx'
  -- the prime
  obtain ⟨T1, S1, hP0, hT1, hS1⟩ := primeFromM_runs (psN (tcD x.1) (x.2 + 1) + 1)
  rw [S2Basic_primeFrom] at hP0
  have hP := Stepped.mapIn_runs (f := fun z : TJ => psN (tcD z.1) (tjJ z) + 1) (M := primeFromM)
    (a := x) hP0
  -- reals
  have hX1 := TJRuns_X1 d x
  have hV : TJRuns_V x = (size x.1 : ℝ) + piN (tcI x.1) + piW (tcI x.1) + 2 := rfl
  have hU : TJRuns_U x = (size x.1 : ℝ) + piN (tcI x.1) + 2 := rfl
  have h0 := Nat.cast_nonneg (α := ℝ) (size x.1)
  have h0' := Nat.cast_nonneg (α := ℝ) (piN (tcI x.1))
  have h0'' := Nat.cast_nonneg (α := ℝ) (piW (tcI x.1))
  have hUV : TJRuns_U x ≤ TJRuns_V x := by rw [hU, hV]; linarith
  have hU2 : 2 ≤ TJRuns_U x := by rw [hU]; linarith
  have hQ1 : 1 ≤ TJRuns_X d x * TJRuns_V x := by nlinarith
  have hUQ : TJRuns_U x ≤ TJRuns_X d x * TJRuns_V x := by nlinarith
  have hN' : psN (tcD x.1) (x.2 + 1) ≤ size x.1 := by rw [hdz]; omega
  have hT1' : (T1 : ℝ) + 1 ≤ 129 * TJRuns_U x ^ 2 := by
    have : (T1 : ℝ) ≤ 8 * ((psN (tcD x.1) (x.2 + 1) : ℝ) + 1 + 2) ^ 2 := by exact_mod_cast hT1
    have h2 : ((psN (tcD x.1) (x.2 + 1) : ℝ) + 1 + 2) ≤ 2 * TJRuns_U x := by
      have : (psN (tcD x.1) (x.2 + 1) : ℝ) ≤ size x.1 := by exact_mod_cast hN'
      rw [hU]; linarith
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    nlinarith
  have hS1' : S1 ≤ 8 * (size x.1 + piN (tcI x.1) + 2) + 40 := by
    have := LTopRuns_size_le (psN (tcD x.1) (x.2 + 1) + 1)
    omega
  have hsx : size x ≤ 2 * (size x.1 + piN (tcI x.1) + 2) := by
    have e : size x = size x.1 + size x.2 := rfl
    have := LTopRuns_size_le x.2
    omega
  have hQC : ∀ a : ℕ, a ≤ C → (TJRuns_X d x * TJRuns_V x) ^ a ≤ (TJRuns_X d x * TJRuns_V x) ^ C :=
    fun a ha => pow_le_pow_right₀ hQ1 ha
  have hUC : ∀ a : ℕ, a ≤ C → TJRuns_U x ^ a ≤ TJRuns_U x ^ C :=
    fun a ha => pow_le_pow_right₀ (by linarith) ha
  have hU2Q : TJRuns_U x ^ 2 ≤ (TJRuns_X d x * TJRuns_V x) ^ C :=
    le_trans (pow_le_pow_left₀ (by linarith) hUQ 2) (hQC 2 (by omega))
  have hUnat : ((size x.1 + piN (tcI x.1) + 2 : ℕ) : ℝ) = TJRuns_U x := by rw [hU]; push_cast; ring
  have hU1C : TJRuns_U x ≤ TJRuns_U x ^ C := by
    calc TJRuns_U x = TJRuns_U x ^ 1 := (pow_one _).symm
      _ ≤ _ := hUC 1 (by omega)
  have hCr : (0 : ℝ) ≤ (TJRuns_U x) ^ C := by positivity
  by_cases hs : tpSmall d (tcB x.1) (x.2 + 1) = true
  · obtain ⟨T2, S2, hr2, hT2, hS2⟩ := hsm x hx hs
    have hsel : (fun q : TJ × ℕ =>
        if tpSmall (tcD q.1.1) (tcB q.1.1) (tjJ q.1) then Sum.inl q else Sum.inr q)
        (x, leastPrimeAbove (psN (tcD x.1) (x.2 + 1))) =
          Sum.inl (x, leastPrimeAbove (psN (tcD x.1) (x.2 + 1))) := by
      show (if tpSmall (tcD x.1) (tcB x.1) (x.2 + 1) then _ else _) = _
      rw [hdz, hs]; rfl
    have hb := Stepped.branch_runs_inl (M₂ := tpSparseM c1 cp x0)
      (sel := fun q : TJ × ℕ =>
        if tpSmall (tcD q.1.1) (tcB q.1.1) (tjJ q.1) then Sum.inl q else Sum.inr q)
      (a := (x, leastPrimeAbove (psN (tcD x.1) (x.2 + 1)))) hsel hr2
    have hrun := Stepped.bind_runs hP hb
    have hval : tpJVal x.1 (x.2 + 1) = tpSmallVal x.1 (x.2 + 1) := by
      unfold tpJVal; rw [hdz, hs]; rfl
    rw [hval]
    refine ⟨_, _, hrun, ?_, ?_⟩
    · have hT2' : (T2 : ℝ) ≤ 4 * K0 * TJRuns_U x ^ 2 := by
        have : (T2 : ℝ) ≤ ((4 * (size x.1 + piN (tcI x.1) + 2) ^ 2 * K0 : ℕ) : ℝ) := by
          exact_mod_cast hT2
        rw [show ((4 * (size x.1 + piN (tcI x.1) + 2) ^ 2 * K0 : ℕ) : ℝ) =
          4 * K0 * ((size x.1 + piN (tcI x.1) + 2 : ℕ) : ℝ) ^ 2 by push_cast; ring, hUnat] at this
        exact this
      have e : ((T1 + 1 + T2 : ℕ) : ℝ) = (T1 : ℝ) + 1 + T2 := by push_cast; ring
      rw [e]
      have hK : (129 : ℝ) + 4 * K0 ≤ C := by rw [hC]; push_cast; linarith
      have := mul_le_mul_of_nonneg_right hK (le_trans (by positivity) hU2Q)
      have h4 : (4 * K0 : ℝ) * TJRuns_U x ^ 2 ≤ 4 * K0 * (TJRuns_X d x * TJRuns_V x) ^ C :=
        mul_le_mul_of_nonneg_left hU2Q (by positivity)
      have h5 : (129 : ℝ) * TJRuns_U x ^ 2 ≤ 129 * (TJRuns_X d x * TJRuns_V x) ^ C :=
        mul_le_mul_of_nonneg_left hU2Q (by positivity)
      nlinarith
    · have hG := TJRuns_Gs_le d CP (size x.1 + piN (tcI x.1) + 2) (by omega)
      rw [← hKG] at hG
      have hSn : max (size x + S1) (S2 + 1) + 1 ≤
          10 * (size x.1 + piN (tcI x.1) + 2) + 42 + KG * (size x.1 + piN (tcI x.1) + 2) ^ (2 * CP + 2) := by
        have := max_le_add_of_nonneg (a := size x + S1) (b := S2 + 1) (Nat.zero_le _) (Nat.zero_le _)
        omega
      have hSr : ((max (size x + S1) (S2 + 1) + 1 : ℕ) : ℝ) ≤
          10 * TJRuns_U x + 42 + KG * TJRuns_U x ^ (2 * CP + 2) := by
        have := (Nat.cast_le (α := ℝ)).2 hSn
        rw [← hUnat]; push_cast at this ⊢; linarith
      have h1 : (10 : ℝ) * TJRuns_U x ≤ 10 * TJRuns_U x ^ C := by linarith
      have h2 : (42 : ℝ) ≤ 42 * TJRuns_U x ^ C := by
        have : (1 : ℝ) ≤ TJRuns_U x ^ C := one_le_pow₀ (by linarith); linarith
      have h3 : (KG : ℝ) * TJRuns_U x ^ (2 * CP + 2) ≤ KG * TJRuns_U x ^ C :=
        mul_le_mul_of_nonneg_left (hUC _ (by omega)) (Nat.cast_nonneg _)
      have hK : (10 : ℝ) + 42 + KG ≤ C := by rw [hC]; push_cast; linarith
      have := mul_le_mul_of_nonneg_right hK hCr
      linarith
  · have hs' : tpSmall d (tcB x.1) (x.2 + 1) = false := by simpa using hs
    obtain ⟨T2, S2, hr2, hT2, hS2⟩ := hsp x ⟨hx, hs'⟩
    have hsel : (fun q : TJ × ℕ =>
        if tpSmall (tcD q.1.1) (tcB q.1.1) (tjJ q.1) then Sum.inl q else Sum.inr q)
        (x, leastPrimeAbove (psN (tcD x.1) (x.2 + 1))) =
          Sum.inr (x, leastPrimeAbove (psN (tcD x.1) (x.2 + 1))) := by
      show (if tpSmall (tcD x.1) (tcB x.1) (x.2 + 1) then _ else _) = _
      rw [hdz, hs']; rfl
    have hb := Stepped.branch_runs_inr (M₁ := tpSmallM)
      (sel := fun q : TJ × ℕ =>
        if tpSmall (tcD q.1.1) (tcB q.1.1) (tjJ q.1) then Sum.inl q else Sum.inr q)
      (a := (x, leastPrimeAbove (psN (tcD x.1) (x.2 + 1)))) hsel hr2
    have hrun := Stepped.bind_runs hP hb
    have hval : tpJVal x.1 (x.2 + 1) = tpSparseVal x.1 (x.2 + 1) := by
      unfold tpJVal; rw [hdz, hs']; rfl
    rw [hval]
    refine ⟨_, _, hrun, ?_, ?_⟩
    · have e : ((T1 + 1 + T2 : ℕ) : ℝ) = (T1 : ℝ) + 1 + T2 := by push_cast; ring
      rw [e]
      have h5 : (129 : ℝ) * TJRuns_U x ^ 2 ≤ 129 * (TJRuns_X d x * TJRuns_V x) ^ C :=
        mul_le_mul_of_nonneg_left hU2Q (by positivity)
      have h6 : (Cs : ℝ) * (TJRuns_X d x * TJRuns_V x) ^ Cs ≤
          Cs * (TJRuns_X d x * TJRuns_V x) ^ C :=
        mul_le_mul_of_nonneg_left (hQC Cs (by omega)) (Nat.cast_nonneg _)
      have hK : (129 : ℝ) + Cs ≤ C := by rw [hC]; push_cast; linarith
      have hQ0 : (0 : ℝ) ≤ (TJRuns_X d x * TJRuns_V x) ^ C := by positivity
      have := mul_le_mul_of_nonneg_right hK hQ0
      nlinarith
    · have hSn : max (size x + S1) (S2 + 1) + 1 ≤
          10 * (size x.1 + piN (tcI x.1) + 2) + 42 + S2 := by
        have := max_le_add_of_nonneg (a := size x + S1) (b := S2 + 1) (Nat.zero_le _) (Nat.zero_le _)
        omega
      have hSr : ((max (size x + S1) (S2 + 1) + 1 : ℕ) : ℝ) ≤ 10 * TJRuns_U x + 42 + S2 := by
        have := (Nat.cast_le (α := ℝ)).2 hSn
        rw [← hUnat]; push_cast at this ⊢; linarith
      have h1 : (10 : ℝ) * TJRuns_U x ≤ 10 * TJRuns_U x ^ C := by linarith
      have h2 : (42 : ℝ) ≤ 42 * TJRuns_U x ^ C := by
        have : (1 : ℝ) ≤ TJRuns_U x ^ C := one_le_pow₀ (by linarith); linarith
      have h3 : (Cs : ℝ) * TJRuns_U x ^ Cs ≤ Cs * TJRuns_U x ^ C :=
        mul_le_mul_of_nonneg_left (hUC _ (by omega)) (Nat.cast_nonneg _)
      have hK : (10 : ℝ) + 42 + Cs ≤ C := by rw [hC]; push_cast; linarith
      have := mul_le_mul_of_nonneg_right hK hCr
      linarith
theorem TJRuns_runs (d : ℕ) (hd : 2 ≤ d) (c1 : ℕ) (hc1 : RingCSP.Unif.C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ C : ℕ, ∀ (z : TC) (j : ℕ), TCOK z → tcD z = d →
      (∀ A ∈ piSets (tcI z), A.length ≤ d) →
      (∀ w ∈ piWt (tcI z), w ≤ piW (tcI z)) → 1 ≤ j → j ≤ min (tcK z) (piSets (tcI z)).length →
      ∃ T S : ℕ, (tpJM c1 cp x0).Runs (z, j - 1) T S (tpJVal z j) ∧
        (T : ℝ) ≤ C * (2 : ℝ) ^ (C * pkRate d (tcK z)) *
          ((size z : ℝ) + piN (tcI z) + piW (tcI z) + 2) ^ C ∧
        S ≤ C * (size z + piN (tcI z) + 2) ^ C := by
  obtain ⟨x0, hx0, C, hC⟩ := TJRuns_main d hd c1 hc1 cp
  refine ⟨x0, hx0, C, fun z j hz hdz hlen hw hj hjm => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y, j = y + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨T, S, hr, hT, hS⟩ := hC (z, y) ⟨hz, hdz, hlen, hw, hjm⟩
  refine ⟨T, S, hr, ?_, ?_⟩
  · have e : (TJRuns_X d (z, y) * TJRuns_V (z, y)) ^ C =
        (2 : ℝ) ^ ((C : ℝ) * pkRate d (tcK z)) *
          ((size z : ℝ) + piN (tcI z) + piW (tcI z) + 2) ^ C := by
      rw [mul_pow]
      congr 1
      unfold TJRuns_X
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
    rw [e, ← mul_assoc] at hT
    exact hT
  · have e : TJRuns_U (z, y) = ((size z + piN (tcI z) + 2 : ℕ) : ℝ) := by
      unfold TJRuns_U; push_cast; rfl
    rw [e] at hS
    exact_mod_cast hS

end RingCSP.Sparse2
