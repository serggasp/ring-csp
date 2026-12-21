module

public import RingCSP.Value.Parse
public import RingCSP.Value.PrepSem
public import RingCSP.Value.Transfer
public import RingCSP.Value.TabFacts
public import RingCSP.Value.GenFun
public import RingCSP.Value.EnvAgree
public import RingCSP.Unif.UNCorrect
public import RingCSP.Unif.SInstr

@[expose] public section

namespace RingCSP.Value

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Unif RingCSP.Rcsp Groundwork

/-- `orun` depends on the oracle only at the queries of the program. -/
private theorem CoreValue_foldl_congr {O R : Type} [CommRing R] (e1 e2 : O → R)
    (P : List (OInstr O)) (hP : ∀ q, OInstr.eval q ∈ P → e1 q = e2 q) (regs : List R) :
    P.foldl (fun regs ins => regs ++ [ostep e1 regs ins]) regs =
      P.foldl (fun regs ins => regs ++ [ostep e2 regs ins]) regs := by
  induction P generalizing regs with
  | nil => rfl
  | cons i P ih =>
    simp only [List.foldl_cons]
    have hi : ostep e1 regs i = ostep e2 regs i := by
      cases i with
      | eval q => exact hP q List.mem_cons_self
      | _ => rfl
    rw [hi]
    exact ih (fun q hq => hP q (List.mem_cons_of_mem _ hq)) _

private theorem CoreValue_orun_congr {O R : Type} [CommRing R] (e1 e2 : O → R)
    (P : List (OInstr O)) (hP : ∀ q, OInstr.eval q ∈ P → e1 q = e2 q) :
    orun e1 P = orun e2 P :=
  CoreValue_foldl_congr e1 e2 P hP []

/-- **V15a.** -/
theorem core_value (c1 : ℕ) (hc1 : C1OK c1) (x0 h : ℕ) (I : VInst) (hh : 1 ≤ h)
    (hI : I.WellFormed) (p : VPrep) (hp : vPrepT (h, toVT I) = .inr p) :
    decide (p.K * p.h' < Nat.size ((orun (vEnv p) (progU c1 x0 p.sd)).getLastD 0).val) =
      vAns h I := by
  obtain ⟨hk, hR, -, hpe⟩ := vPrepT_inr hp
  have hwf : VWF I.dom (toVT I).2.2 := toVT_wf I hI
  have hdom : (toVT I).2.1 = I.dom := rfl
  rw [hdom] at hk hR hpe
  generalize hκ : kapV h I.dom (toVT I).2.2 = κ at hk hR hpe
  generalize hRdef : remV (h - κ) I.dom (toVT I).2.2 = R at hR hpe
  have hvalid := sdV_valid I.dom (toVT I).2.2 (h - κ) hwf (hRdef ▸ hR)
  rw [hRdef] at hvalid
  have hsd : sdata (vS I.dom R) = sdV I.dom R := sdata_shapeOfSD _ hvalid
  have hred : (vS I.dom R).Reduced := shapeOfSD_reduced _ hvalid
  have hm : (vS I.dom R).m = R.length := rfl
  have hpsd : p.sd = sdata (vS I.dom R) := by rw [hsd, hpe]; rfl
  have hpK : p.K = KV (sdata (vS I.dom R)) := by rw [hsd, hpe]; rfl
  have hph : p.h' = h - κ := by rw [hpe]; rfl
  have hpdom : p.dom = I.dom := by rw [hpe]; rfl
  have hpR : p.R = R := by rw [hpe]; rfl
  have hpN : p.N = p.K * (R.length * (h - κ) + 1) := by rw [hpe]; rfl
  have hcard : Fintype.card (vS I.dom R).FullAssign < 2 ^ p.K := hpK ▸ card_full_lt _
  obtain ⟨hcorr, hleaf⟩ := progU_correct c1 hc1 x0 (vS I.dom R) hred
  have hrun := hcorr (ZMod (2 ^ p.N))
    (fun c y => (2 : ZMod (2 ^ p.N)) ^ (p.K * costF (vS I.dom R) I.dom R c y))
  rw [runSLP_map_toInstr, partitionFn_pow] at hrun
  rw [hpsd]
  have hcong : orun (vEnv p) (progU c1 x0 (sdata (vS I.dom R))) =
      orun (envS (vS I.dom R)
        (fun c y => (2 : ZMod (2 ^ p.N)) ^ (p.K * costF (vS I.dom R) I.dom R c y)))
        (progU c1 x0 (sdata (vS I.dom R))) := by
    apply CoreValue_orun_congr
    intro q hq
    have hq' : QueryOK (vS I.dom R) q := hleaf _ hq
    have := oracle_envS (vS I.dom R) I.dom R p.N p.K q hq'
    rw [← this, vEnv, hpdom, hpR]
  rw [hcong, List.getLastD_eq_getLast?, hrun, Option.getD_some]
  have hlt : gZ (vS I.dom R) p.K (costF (vS I.dom R) I.dom R) < 2 ^ p.N := by
    have := gZ_lt (vS I.dom R) p.K (h - κ) (costF (vS I.dom R) I.dom R) hcard
      (fun c y => by
        have := costF_le (vS I.dom R) I.dom (toVT I).2.2 (h - κ) c y
        rwa [hRdef] at this)
    rwa [hm, ← hpN] at this
  rw [ZMod.val_natCast_of_lt hlt, hph]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, vAns_eq_true, Nat.lt_size, gZ_ge_iff _ _ _ _ hcard,
    hasCost_iff_costR h I hI (hκ ▸ hk), hκ, hRdef]
  have := (transfer_iff I.dom (toVT I).2.2 (h - κ) (h - κ) hwf (hRdef ▸ hR)).symm
  rwa [hRdef] at this

end RingCSP.Value
