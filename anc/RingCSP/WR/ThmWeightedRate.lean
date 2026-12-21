module

public import RingCSP.WR.CoreRate
public import RingCSP.WR.Unary
public import RingCSP.WR.UnarySize
public import RingCSP.WR.ArithTop

@[expose] public section

namespace RingCSP.WR

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate Finset
open Groundwork Groundwork.Prog PaddedDescent.F VariableBound VariableBound.Net
open ClauseBound.ParityChecks (LD Vof)
open PaddedDescent.F.Mark (qv WfL occ)

private theorem WRT2_getD_last {Q R : Type} [CommRing R] {h : Q → R} {P : List (OInstr Q)} {a : R}
    (hP : (runO R h P).getLast? = some a) : (runO R h P).getD (P.length - 1) 0 = a := by
  rw [List.getLast?_eq_getElem?, length_runO] at hP
  rw [List.getD_eq_getElem?_getD, hP]
  rfl

private theorem WRT2_ne_nil {Q R : Type} [CommRing R] {h : Q → R} {P : List (OInstr Q)} {a : R}
    (hP : (runO R h P).getLast? = some a) : P ≠ [] := by
  rintro rfl
  simp [runO] at hP

private theorem WRT2_mul {Q R : Type} [CommRing R] (h : Q → R) {P P' : List (OInstr Q)} {a b : R}
    (hP : (runO R h P).getLast? = some a) (hP' : (runO R h P').getLast? = some b) :
    (runO R h (obinop .mul P P')).getLast? = some (a * b) := by
  have hp := List.length_pos_of_ne_nil (WRT2_ne_nil hP)
  have hq := List.length_pos_of_ne_nil (WRT2_ne_nil hP')
  unfold obinop
  have hsnoc : ∀ (X : List (OInstr Q)) (i j : ℕ),
      runO R h (X ++ [.mul i j]) = runO R h X ++ [(runO R h X).getD i 0 * (runO R h X).getD j 0] := by
    intro X i j
    simp only [RingCSP.Prog.runO_eq_foldl, List.foldl_append]
    rfl
  rw [hsnoc, List.getLast?_concat]
  have e1 : (runO R h (P ++ oshift P.length P')).getD (P.length - 1) 0 = a := by
    have hlt : P.length - 1 < (runO R h P).length := by rw [length_runO]; omega
    rw [runO_append_oshift, List.getD_append _ _ _ _ hlt, WRT2_getD_last hP]
  have e2 : (runO R h (P ++ oshift P.length P')).getD (P.length + P'.length - 1) 0 = b := by
    have hge : (runO R h P).length ≤ P.length + P'.length - 1 := by
      rw [length_runO]; omega
    rw [runO_append_oshift, List.getD_append_right _ _ _ _ hge, length_runO]
    have e : P.length + P'.length - 1 - P.length = P'.length - 1 := by omega
    rw [e, WRT2_getD_last hP']
  rw [e1, e2]

/-- The program of the constraints with empty scope. -/
private noncomputable def WRT2_cProg (I : WRInst) : List (OInstr I.Query) :=
  oprodProg (fun c => if I.scope c = ∅ then [.query ⟨c, fun _ => false⟩] else [.one])
    (List.finRange I.m)

private theorem WRT2_cProg_val (I : WRInst) (R : Type) [CommRing R] (f : I.Vals R) :
    (runO R (I.oracle f) (WRT2_cProg I)).getLast? = some (Unary.cU I R f) := by
  have hc : ∀ c ∈ List.finRange I.m,
      OComputes ((fun c : Fin I.m => if I.scope c = ∅ then
          ([.query ⟨c, fun _ => false⟩] : List (OInstr I.Query)) else [.one]) c)
        (fun R _ h => if I.scope c = ∅ then h ⟨c, fun _ => false⟩ else 1) := by
    intro c _
    by_cases hs : I.scope c = ∅
    · simpa [hs] using ocomputes_query (⟨c, fun _ => false⟩ : I.Query)
    · simpa [hs] using (ocomputes_one (Q := I.Query))
  rw [WRT2_cProg, ocomputes_oprodProg _ hc R (I.oracle f)]
  congr 1

private theorem WRT2_cProg_len (I : WRInst) : (WRT2_cProg I).length = 2 * I.m + 1 := by
  unfold WRT2_cProg
  rw [length_oprodProg]
  have : ∀ c : Fin I.m, ((if I.scope c = ∅ then
      ([.query ⟨c, fun _ => false⟩] : List (OInstr I.Query)) else [.one])).length = 1 := by
    intro c; split_ifs <;> rfl
  simp only [this, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
  omega

theorem thm_weighted_rate : ThmWeightedRate := by
  classical
  intro k hk
  obtain ⟨c, hc, hcore⟩ := core_rate (k + 1) (by omega)
  obtain ⟨c', hc', htop⟩ := arith_top k (by omega) c hc
  have hex : ∀ (I : WRInst) (ν : ℕ), ((∀ cl ∈ I.F, cl ≠ []) ∧ I.IsKCNF k ∧ I.WidthLE k ∧ 1 ≤ ν) →
      ∃ P : List (OInstr I.Query), (P.length : ℝ) ≤ wrBound c (Unary.nU I) ν ∧
        WRCorrect P ν (Unary.nU I) (Unary.ψU I) (Unary.wU I) := by
    rintro I ν ⟨hF, hK, hW, hν⟩
    exact hcore I.Query (Unary.nU I) ν (Unary.ψU I) (Unary.wU I) hν
      (wf_ψU I k (by omega) hF hK hW)
  let A : WRAlg := fun I ν =>
    if h : (∀ cl ∈ I.F, cl ≠ []) ∧ I.IsKCNF k ∧ I.WidthLE k ∧ 1 ≤ ν then
      obinop .mul (WRT2_cProg I) (Classical.choose (hex I ν h))
    else [.zero]
  refine ⟨c', hc', A, ?_⟩
  intro I ν hν hK hW
  have hB1 : 1 ≤ wrBound c' I.size ν := one_le_wrBound hc'.le _ _
  have hm0 : (0 : ℝ) ≤ 2 * I.m := by positivity
  by_cases hF : ∀ cl ∈ I.F, cl ≠ []
  · have h : (∀ cl ∈ I.F, cl ≠ []) ∧ I.IsKCNF k ∧ I.WidthLE k ∧ 1 ≤ ν := ⟨hF, hK, hW, hν⟩
    have hA : A I ν = obinop .mul (WRT2_cProg I) (Classical.choose (hex I ν h)) := dif_pos h
    obtain ⟨hlen, hcor⟩ := Classical.choose_spec (hex I ν h)
    refine ⟨?_, ?_⟩
    · rw [hA, length_obinop, WRT2_cProg_len]
      have h1 : I.size ≤ k * Unary.nU I := size_le_nU I k (by omega) hW
      have h2 : Unary.nU I ≤ 2 ^ k * I.size := by
        have := nU_le I k hW
        have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        unfold WRInst.size
        nlinarith
      have ht := htop I.size (Unary.nU I) ν hν h1 h2
      push_cast
      linarith
    · intro R _ h2 f
      rw [hA, WRT2_mul _ (WRT2_cProg_val I R f) (hcor R h2 (I.oracle f)), unary_Z]
  · have hA : A I ν = [.zero] := dif_neg (fun h => hF h.1)
    refine ⟨?_, ?_⟩
    · rw [hA]
      simp only [List.length_singleton, Nat.cast_one]
      linarith
    · intro R _ _ f
      rw [hA]
      push Not at hF
      obtain ⟨cl, hcl, rfl⟩ := hF
      have hZ : I.Z R f = 0 := by
        unfold WRInst.Z
        refine Finset.sum_eq_zero fun φ _ => ?_
        rw [if_neg]
        intro hs
        obtain ⟨l, hl, _⟩ := hs [] hcl
        simp at hl
      rw [hZ]
      simp [runO]

end RingCSP.WR
