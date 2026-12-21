module

public import RingCSP.Par.ParDefs
public import RingCSP.Prog.Translate

@[expose] public section

namespace RingCSP.Par

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecParity

private theorem sub_iCost_substI {Q Q' : Type} (cm co off z : ℕ) (σ : Q → QRef) (ins : OInstr Q) :
    RingCSP.Prog.iCost cm co (substI off z σ ins : OInstr Q') = RingCSP.Prog.iCost cm co ins := by
  cases ins with
  | zero => rfl
  | one => rfl
  | neg i => rfl
  | add i j => rfl
  | mul i j => rfl
  | query q => rcases hq : σ q with _ | _ | r <;> simp [substI, hq, RingCSP.Prog.iCost]

theorem length_substQ {Q Q' : Type} (off z : ℕ) (σ : Q → QRef) (P : List (OInstr Q)) :
    (substQ off z σ P : List (OInstr Q')).length = P.length := by
  simp [substQ]

theorem iCost_substQ {Q Q' : Type} (cm co off z : ℕ) (σ : Q → QRef) (P : List (OInstr Q)) :
    ((substQ off z σ P : List (OInstr Q')).map (RingCSP.Prog.iCost cm co)).sum =
      (P.map (RingCSP.Prog.iCost cm co)).sum := by
  simp only [substQ, List.map_map, Function.comp_def, sub_iCost_substI]

private theorem sub_length_foldl {Q R : Type} [CommRing R] (h : Q → R) (P : List (OInstr Q)) :
    ∀ regs : List R, (P.foldl (RingCSP.Prog.oStep h) regs).length = regs.length + P.length := by
  induction P with
  | nil => intro regs; rfl
  | cons ins P ih =>
    intro regs
    rw [List.foldl_cons, ih]
    simp [RingCSP.Prog.oStep]
    omega

private theorem sub_step {Q Q' R : Type} [CommRing R] (h : Q' → R) (σ : Q → QRef)
    (L : ℕ) (regs0 : List R) (hL : regs0.length = L) (hpos : 0 < L)
    (hz : regs0.getD 0 0 = 0) (hσ : ∀ q r, σ q = .reg r → r < L) (X : List R) (ins : OInstr Q) :
    RingCSP.Prog.oStep h (regs0 ++ X) (substI L 0 σ ins : OInstr Q') =
      regs0 ++ RingCSP.Prog.oStep (fun q => (σ q).val regs0) X ins := by
  have hX : ∀ i, (regs0 ++ X).getD (i + L) 0 = X.getD i 0 := by
    intro i
    rw [List.getD_append_right _ _ _ _ (by omega), hL, Nat.add_sub_cancel]
  cases ins with
  | zero => simp only [RingCSP.Prog.oStep, substI, List.append_assoc]
  | one => simp only [RingCSP.Prog.oStep, substI, List.append_assoc]
  | neg i => simp only [RingCSP.Prog.oStep, substI, hX, List.append_assoc]
  | add i j => simp only [RingCSP.Prog.oStep, substI, hX, List.append_assoc]
  | mul i j => simp only [RingCSP.Prog.oStep, substI, hX, List.append_assoc]
  | query q =>
    rcases hq : σ q with _ | _ | r
    · simp [RingCSP.Prog.oStep, substI, hq, QRef.val, List.append_assoc]
    · simp [RingCSP.Prog.oStep, substI, hq, QRef.val, List.append_assoc]
    · have hr : r < L := hσ q r hq
      have h1 : (regs0 ++ X).getD r 0 = regs0.getD r 0 :=
        List.getD_append _ _ _ _ (by omega)
      have h2 : (regs0 ++ X).getD 0 0 = 0 := by
        rw [List.getD_append _ _ _ _ (by omega)]
        exact hz
      simp only [RingCSP.Prog.oStep, substI, hq, QRef.val, h1, h2, List.append_assoc, add_zero]

private theorem sub_foldl {Q Q' R : Type} [CommRing R] (h : Q' → R) (σ : Q → QRef)
    (L : ℕ) (regs0 : List R) (hL : regs0.length = L) (hpos : 0 < L)
    (hz : regs0.getD 0 0 = 0) (hσ : ∀ q r, σ q = .reg r → r < L) (P : List (OInstr Q)) :
    ∀ X : List R, (substQ L 0 σ P : List (OInstr Q')).foldl (RingCSP.Prog.oStep h) (regs0 ++ X) =
      regs0 ++ P.foldl (RingCSP.Prog.oStep (fun q => (σ q).val regs0)) X := by
  induction P with
  | nil => intro X; simp [substQ]
  | cons ins P ih =>
    intro X
    have e : (substQ L 0 σ (ins :: P) : List (OInstr Q')) =
        substI L 0 σ ins :: substQ L 0 σ P := rfl
    rw [e]
    simp only [List.foldl_cons]
    rw [sub_step h σ L regs0 hL hpos hz hσ X ins, ih]

theorem runO_append_substQ {Q Q' R : Type} [CommRing R] (h : Q' → R) (P0 : List (OInstr Q'))
    (σ : Q → QRef) (P : List (OInstr Q)) (hpos : 0 < P0.length)
    (hz : (runO R h P0).getD 0 0 = 0) (hσ : ∀ q r, σ q = .reg r → r < P0.length) :
    runO R h (P0 ++ substQ P0.length 0 σ P) =
      runO R h P0 ++ runO R (fun q => (σ q).val (runO R h P0)) P := by
  have hL : (runO R h P0).length = P0.length := by
    rw [RingCSP.Prog.runO_eq_foldl, sub_length_foldl]
    simp
  simp only [RingCSP.Prog.runO_eq_foldl]
  rw [List.foldl_append]
  have key := sub_foldl h σ P0.length (P0.foldl (RingCSP.Prog.oStep h) []) hL hpos hz hσ P []
  simp only [List.append_nil] at key
  exact key

end RingCSP.Par
