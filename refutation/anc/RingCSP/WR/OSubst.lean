module

public import RingCSP.WR.OSLP

@[expose] public section

namespace RingCSP.WR

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate Finset

variable {Q Q' : Type} [DecidableEq Q']

open RingCSP.Prog in
private theorem WRO3_oStep_eq {R : Type} [CommRing R] {Q : Type} (h : Q → R) (regs : List R)
    (ins : OInstr Q) : oStep h regs ins = regs ++ [match ins with
    | .zero => 0
    | .one => 1
    | .neg i => -(regs.getD i 0)
    | .add i j => regs.getD i 0 + regs.getD j 0
    | .mul i j => regs.getD i 0 * regs.getD j 0
    | .query q => h q] := rfl

private theorem WRO3_getD_app_right {R : Type} [Zero R] (l₁ l₂ : List R) (j : ℕ) :
    (l₁ ++ l₂).getD (l₁.length + j) 0 = l₂.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

private theorem WRO3_getD_app_right' {R : Type} [Zero R] (l₁ l₂ : List R) (j : ℕ) :
    (l₁ ++ l₂).getD (j + l₁.length) 0 = l₂.getD j 0 := by
  rw [Nat.add_comm]; exact WRO3_getD_app_right l₁ l₂ j

omit [DecidableEq Q'] in
theorem length_oPre (σ : Q' → List (OInstr Q)) (qs : List Q') :
    (oPre σ qs).length = 1 + (qs.map fun q => (σ q).length).sum := by
  induction qs with
  | nil => rfl
  | cons q l ih =>
    simp only [oPre, List.length_append, length_oshift, ih, List.map_cons, List.sum_cons]
    omega

theorem length_oSubst (σ : Q' → List (OInstr Q)) (qs : List Q') (P : List (OInstr Q')) :
    (oSubst σ qs P).length = 1 + (qs.map fun q => (σ q).length).sum + P.length := by
  simp [oSubst, length_oPre]

/-- The prefix computes `w q` at `oLoc σ q qs` and `0` at index `0`. -/
private theorem WRO3_pre (σ : Q' → List (OInstr Q)) (w : Q' → OVal Q) (R : Type) [CommRing R]
    (h : Q → R) : ∀ (qs : List Q'), (∀ q ∈ qs, OComputes (σ q) (w q)) →
    (runO R h (oPre σ qs)).getD 0 0 = 0 ∧
    ∀ q₀ ∈ qs, oLoc σ q₀ qs < (oPre σ qs).length ∧
      (runO R h (oPre σ qs)).getD (oLoc σ q₀ qs) 0 = w q₀ R h
  | [], _ => by
    refine ⟨rfl, fun q₀ hq₀ => by simp at hq₀⟩
  | q :: l, hσ => by
    have ih := WRO3_pre σ w R h l (fun q' hq' => hσ q' (List.mem_cons_of_mem _ hq'))
    have hpos : 0 < (oPre σ l).length := by rw [length_oPre]; omega
    have hne : σ q ≠ [] := (hσ q List.mem_cons_self).ne_nil
    have hlen : 0 < (σ q).length := List.length_pos_iff.mpr hne
    have hrun : runO R h (oPre σ (q :: l)) = runO R h (oPre σ l) ++ runO R h (σ q) := by
      simp only [oPre]; exact runO_append_oshift R h _ _
    have hlr : (runO R h (oPre σ l)).length = (oPre σ l).length := length_runO R h _
    refine ⟨?_, fun q₀ hq₀ => ?_⟩
    · rw [hrun, List.getD_append _ _ _ _ (by omega)]; exact ih.1
    · by_cases hqq : q = q₀
      · subst hqq
        have hloc : oLoc σ q (q :: l) = (oPre σ l).length + ((σ q).length - 1) := by
          simp only [oLoc, ite_true, oPre, List.length_append, length_oshift]; omega
        refine ⟨?_, ?_⟩
        · rw [hloc]; simp only [oPre, List.length_append, length_oshift]; omega
        · rw [hloc, hrun, ← hlr, WRO3_getD_app_right]
          exact (hσ q List.mem_cons_self).getD_last R h
      · have hq₀l : q₀ ∈ l := by
          rcases List.mem_cons.mp hq₀ with h' | h'
          · exact absurd h'.symm hqq
          · exact h'
        have hloc : oLoc σ q₀ (q :: l) = oLoc σ q₀ l := by simp [oLoc, hqq]
        obtain ⟨hlt, hval⟩ := ih.2 q₀ hq₀l
        refine ⟨?_, ?_⟩
        · rw [hloc]; simp only [oPre, List.length_append, length_oshift]; omega
        · rw [hloc, hrun, List.getD_append _ _ _ _ (by omega)]; exact hval

open RingCSP.Prog in
/-- The translated program after the prefix registers `regs`. -/
private theorem WRO3_main (σ : Q' → List (OInstr Q)) (qs : List Q') (w : Q' → OVal Q)
    (R : Type) [CommRing R] (h : Q → R) (regs : List R)
    (h0 : regs.getD 0 0 = 0)
    (hloc : ∀ q₀ ∈ qs, oLoc σ q₀ qs < regs.length ∧ regs.getD (oLoc σ q₀ qs) 0 = w q₀ R h)
    (hpos : 0 < regs.length) :
    ∀ (P : List (OInstr Q')) (L : List R), (∀ q, OInstr.query q ∈ P → q ∈ qs) →
    (P.map (transQ regs.length fun q => oLoc σ q qs)).foldl (oStep h) (regs ++ L) =
      regs ++ P.foldl (oStep (fun q => w q R h)) L
  | [], _, _ => rfl
  | ins :: P, L, hq => by
    rw [List.map_cons, List.foldl_cons, List.foldl_cons,
      ← WRO3_main σ qs w R h regs h0 hloc hpos P _
        (fun q hq' => hq q (List.mem_cons_of_mem _ hq'))]
    congr 1
    cases ins with
    | query q =>
      have hqm : q ∈ qs := hq q List.mem_cons_self
      obtain ⟨hlt, hv⟩ := hloc q hqm
      simp only [transQ, WRO3_oStep_eq, List.append_assoc,
        List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hpos, hv, h0, add_zero]
    | _ => simp only [transQ, WRO3_oStep_eq, List.append_assoc, WRO3_getD_app_right']

/-- Substitution: if every `σ q`, `q ∈ qs`, computes `w q`, every query of `P` is in `qs`, and `P`
computes `v`, then `oSubst σ qs P` computes `v` at the oracle `q ↦ w q`. -/
theorem ocomputes_oSubst (σ : Q' → List (OInstr Q)) (qs : List Q') (P : List (OInstr Q'))
    (w : Q' → OVal Q) (v : OVal Q') (hσ : ∀ q ∈ qs, OComputes (σ q) (w q))
    (hq : ∀ q, OInstr.query q ∈ P → q ∈ qs) (hP : OComputes P v) :
    OComputes (oSubst σ qs P) (fun R _ h => v R fun q => w q R h) := by
  intro R _ h
  obtain ⟨h0, hloc⟩ := WRO3_pre σ w R h qs hσ
  have hlr : (runO R h (oPre σ qs)).length = (oPre σ qs).length := length_runO R h _
  have hpos : 0 < (runO R h (oPre σ qs)).length := by rw [hlr, length_oPre]; omega
  have hloc' : ∀ q₀ ∈ qs, oLoc σ q₀ qs < (runO R h (oPre σ qs)).length ∧
      (runO R h (oPre σ qs)).getD (oLoc σ q₀ qs) 0 = w q₀ R h := by
    intro q₀ hq₀; rw [hlr]; exact hloc q₀ hq₀
  have key := WRO3_main σ qs w R h _ h0 hloc' hpos P [] hq
  rw [hlr, List.append_nil] at key
  have hrun : runO R h (oSubst σ qs P) =
      runO R h (oPre σ qs) ++ runO R (fun q => w q R h) P := by
    rw [oSubst, RingCSP.Prog.runO_eq_foldl, List.foldl_append, ← RingCSP.Prog.runO_eq_foldl, key]
    rfl
  rw [hrun, List.getLast?_append, hP R (fun q => w q R h)]
  rfl

end RingCSP.WR
