module

public import RingCSP.SpecRatesA
public import RingCSP.RA.KOf
public import RingCSP.RA.PreEnc
public import RingCSP.RA.PhiShape
public import RingCSP.RA.PhiCount
public import RingCSP.RA.Post
public import RingCSP.RA.PolyTs
public import RingCSP.RA.RateArith
public import RingCSP.RA.FinalArith
public import CountedRoute.Main
public import Wrap.Main

@[expose] public section

namespace RingCSP.RA

open RingCSP.Front Algolean.Problems.SAT

theorem cor_rates_a : RingCSPSpecRatesA.CorRatesA := by
  obtain ⟨M, C, hfin, hM⟩ := CountedRoute.boundInMHolds
  obtain ⟨N, q, hNfin, hW⟩ :=
    Wrap.everyMachineCanBeWrapped M hfin preRA postRA preRA_polyT postRA_polyT
  refine ⟨((4 * (q + 1) * (C + 1) : ℕ) : ℝ), 2 * q + 2, by positivity, fun k hk => ?_⟩
  have hrun : ∀ F, RingCSPSpec.IsKCNF k F →
      Nonempty (Turing.TM2OutputsInTime N.tm
        (((encoding.encode F).flatMap code8).map N.inputAlphabet.symm)
        (some ((RingCSPSpec.natWord (RingCSPSpec.countSat F)).map N.outputAlphabet.symm))
        (q * (MinOfBounds.timeM C (kOf (ren F)) ((ren F).length + 2) +
          8 * RingCSP.Main.encLen F + 1) ^ q)) := by
    intro F _
    have h1 := hM (kOf (ren F)) (nVars F + 2) (phiOf F) (kOf_pos _) (phiOf_isKCNF F)
      (by rw [phiOf_length]; omega) (phiOf_allOccur F)
    rw [phiOf_length] at h1
    unfold MainTheoremForms.CountsWithin at h1
    rw [numSat_phiOf] at h1
    have h2 : Wrap.Outputs M (preRA (RingCSP.Main.encWord F))
        (SatK.binary (nVars F + 2) (RingCSPSpec.countSat F))
        (MinOfBounds.timeM C (kOf (ren F)) ((ren F).length + 2)) := by
      rw [preRA_encWord]; exact h1
    have hlt : RingCSPSpec.countSat F < 2 ^ (nVars F + 2 + 1) := by
      have h := countSat_le F
      rw [vars_card] at h
      have : 2 ^ nVars F < 2 ^ (nVars F + 2 + 1) :=
        Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    have h3 := hW _ _ _ h2
    rw [postRA_binary _ _ hlt, RingCSP.Main.length_encWord] at h3
    exact h3
  obtain ⟨Γ, i1, i2, i3, i4, Mst, out, C₀, hinj, hcw⟩ :=
    RingCSP.TM.countsWithin_of_tm2 N hNfin code8 length_code8 k _ hrun
  refine ⟨Γ, i1, i2, i3, i4, Mst, out,
    C₀ * (q + 1) ^ 2 * (2 * 2 ^ (4 * C * k)) ^ (2 * q), hinj, fun F hF => ?_⟩
  refine Relation.RelatesWithinSteps.mono ?_ (hcw F hF)
  have hk' : kOf (ren F) ≤ k := kOf_le _ k (by omega) (ren_isKCNF k F hF)
  have hm' : (ren F).length + 2 ≤ F.length + 2 := by have := ren_length_le F; omega
  have ht := timeM_le C k (kOf (ren F)) F.length ((ren F).length + 2) hk' (by omega) hm'
  have hfa := final_arith C₀ q (RingCSP.Main.encLen F)
    (MinOfBounds.timeM C (kOf (ren F)) ((ren F).length + 2)) (2 ^ (4 * C * k))
    ((2 * C : ℝ) * k * F.length / Real.sqrt (Real.logb 2 (2 + F.length)))
    (((4 * (q + 1) * (C + 1) : ℕ) : ℝ) * k * F.length / Real.sqrt (Real.logb 2 (2 + F.length)))
    (Nat.one_le_two_pow) (rate_nonneg C k F.length) (by exact_mod_cast ht)
    (exp_le q C k F.length)
  unfold RingCSPSpecRatesA.ratesABound
  beta_reduce
  rw [RingCSP.Main.length_encodingOver]
  exact hfa

end RingCSP.RA
