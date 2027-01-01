module

public import RingCSP.Zamir.ZParse
public import RingCSP.Zamir.ZDefsM

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC RingCSP.SpaceLogW

theorem decOpt_optWord (o : Option ℕ) : decOpt (optWord o) = o := by
  cases o with
  | none => simp [decOpt, optWord]
  | some w =>
    have hb : Groundwork.PolyT.bval (natWord w) = w := Groundwork.PolyT.bval_bits w
    unfold decOpt optWord
    simp [hb]

/-- Candidates are below `Mw`. -/
theorem zCand_lt (t : LECT) (r : List ℕ) (o : Option ℕ) (w : ℕ) (h : zCand t r o = some w) :
    w < zMw t := by
  unfold zCand at h
  cases o with
  | none => simp at h
  | some v =>
    simp only [Option.elim_some] at h
    split_ifs at h with hc
    cases h
    omega

/-- The solver: `scTopW`'s run, then one step for the hand-over and one for the candidate. -/
theorem zSolveM_runs (c1 cp x0 n0 : ℕ) (z : ZI) (T S : ℕ) (o : Option ℕ)
    (h : (scTopW c1 cp x0 n0).Runs (zEnc z) T S (optWord o)) :
    (zSolveM c1 cp x0 n0).Runs z (T + 2)
      (max (size z + S) (max (size (z, optWord o)) (size (zCand z.1.1 z.1.2 o)) + 1) + 1)
      (zCand z.1.1 z.1.2 o) := by
  have hM := Stepped.mapIn_runs (f := zEnc) (a := z) h
  have hN := Stepped.ofFun_runs zCandF (z, optWord o)
  have hB := Stepped.bind_runs hM hN
  have hc : zCandF (z, optWord o) = zCand z.1.1 z.1.2 o := by
    unfold zCandF
    rw [decOpt_optWord]
  rw [hc] at hB
  unfold zSolveM
  refine hB.mono ?_ ?_
  · omega
  · exact le_rfl

/-- The top machine: the hand-over decodes the instance, no further step. -/
theorem zTop_runs (c1 cp x0 n0 : ℕ) (I : LECInst) (T S : ℕ) (o : Option ℕ)
    (h : (zCoreM c1 cp x0 n0).Runs (ofLEC I) T S o) :
    (zTop c1 cp x0 n0).Runs (encNats I.nats) T S (optWord o) := by
  have h' : (zCoreM c1 cp x0 n0).Runs (decLEC (encNats I.nats)) T S o := by
    rw [decLEC_enc]
    exact h
  unfold zTop
  exact Stepped.mapOut_runs (Stepped.mapIn_runs h')

end RingCSP.Zamir
