module

public import RingCSP.Sparse2.TPDefs
public import RingCSP.Cont.PMTab
public import RingCSP.Cont.PSolve
public import RingCSP.Cont.PMGlue

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecCont RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree RingCSP.Cont RingCSP.Cont.Pack

private theorem TFamVal_fold (f : ℕ → ℕ) : ∀ B : ℕ,
    (((List.range B).foldl (fun acc a => if f a = 0 then acc else some a) none = none) ↔
        ∀ a < B, f a = 0) ∧
      ∀ a, (List.range B).foldl (fun acc a => if f a = 0 then acc else some a) none = some a →
        a < B ∧ f a ≠ 0 ∧ ∀ b < B, f b ≠ 0 → b ≤ a
  | 0 => by simp
  | B + 1 => by
    obtain ⟨ih1, ih2⟩ := TFamVal_fold f B
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hB : f B = 0
    · simp only [hB, ite_true]
      refine ⟨ih1.trans ⟨fun h a ha => ?_, fun h a ha => h a (by omega)⟩, fun a ha => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl
        · exact h a ha
        · exact hB
      · obtain ⟨h1, h2, h3⟩ := ih2 a ha
        refine ⟨by omega, h2, fun b hb hfb => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | rfl
        · exact h3 b hb hfb
        · exact absurd hB hfb
    · simp only [hB, ite_false]
      refine ⟨⟨fun h => (by cases h), fun h => absurd (h B (by omega)) hB⟩, fun a ha => ?_⟩
      cases ha
      exact ⟨by omega, hB, fun b hb _ => by omega⟩

open Classical in
private theorem TFamVal_coef (I : PI) (j : ℕ) (F : List ℕ) (hF : F.Nodup) (a : ℕ)
    (ha : a < bigBL (piWt I) F) :
    gfCoef tabEv (tpFamB I j F) (a + j * bigBL (piWt I) F) =
      (F.toFinset.powerset.filter fun Q : Finset ℕ =>
        Q.card = j ∧ (Q : Set ℕ).PairwiseDisjoint (setsF (piSets I)) ∧
          setWt (wtF (piWt I)) Q = a).card := by
  classical
  unfold tpFamB famBCsp
  rw [gfCoef_toBCspU, pkCspL_eq]
  have hB : setWt (wtF (piWt I)) F.toFinset < bigBL (piWt I) F := by
    unfold bigBL
    rw [wtL_eq _ _ hF]
    omega
  rw [pcCount_pkCsp _ _ _ F hF hB j a ha]

theorem TFamVal_spec (I : PI) (j : ℕ) (F : List ℕ) (hF : F.Nodup)
    (hlt : ∀ i ∈ F, i < (piSets I).length) (hw : (piWt I).length = (piSets I).length) :
    (famVal I j F = none ↔
        ∀ Q ⊆ F.toFinset, Q.card = j → ¬ (Q : Set ℕ).PairwiseDisjoint (toSP I).setOf) ∧
      ∀ a, famVal I j F = some a →
        IsMax a (fun Q : Finset ℕ => Q ⊆ F.toFinset ∧ Q.card = j ∧
          (Q : Set ℕ).PairwiseDisjoint (toSP I).setOf) (toSP I).weight := by
  classical
  set B := bigBL (piWt I) F with hBdef
  have hwlt : ∀ Q ⊆ F.toFinset, setWt (wtF (piWt I)) Q < B := by
    intro Q hQ
    have h1 := Finset.sum_le_sum_of_subset (f := wtF (piWt I)) hQ
    have h2 : bigBL (piWt I) F = setWt (wtF (piWt I)) F.toFinset + 1 := by
      unfold bigBL; rw [wtL_eq _ _ hF]
    unfold setWt at *
    omega
  have hset : (toSP I).setOf = setsF (piSets I) := rfl
  have hwt : ∀ Q, (toSP I).weight Q = setWt (wtF (piWt I)) Q := fun Q => rfl
  -- nonzero coefficient iff a packing of weight `a`
  have hnz : ∀ a < B, gfCoef tabEv (tpFamB I j F) (a + j * B) ≠ 0 ↔
      ∃ Q ⊆ F.toFinset, Q.card = j ∧ (Q : Set ℕ).PairwiseDisjoint (toSP I).setOf ∧
        setWt (wtF (piWt I)) Q = a := by
    intro a ha
    rw [TFamVal_coef I j F hF a ha, hset]
    constructor
    · intro h
      obtain ⟨Q, hQ⟩ := Finset.card_ne_zero.1 h
      rw [Finset.mem_filter, Finset.mem_powerset] at hQ
      exact ⟨Q, hQ.1, hQ.2⟩
    · rintro ⟨Q, hQF, hQ⟩
      exact Finset.card_ne_zero.2 ⟨Q, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hQF, hQ⟩⟩
  obtain ⟨h1, h2⟩ := TFamVal_fold (fun a => gfCoef tabEv (tpFamB I j F) (a + j * B)) B
  have hfv : famVal I j F = (List.range B).foldl (fun acc a =>
      if gfCoef tabEv (tpFamB I j F) (a + j * B) = 0 then acc else some a) none := rfl
  rw [hfv]
  refine ⟨h1.trans ⟨fun h Q hQF hQc hQPD => ?_, fun h a ha => ?_⟩, fun a ha => ?_⟩
  · have := (hnz _ (hwlt Q hQF)).2 ⟨Q, hQF, hQc, hQPD, rfl⟩
    exact this (h _ (hwlt Q hQF))
  · by_contra hne
    obtain ⟨Q, hQF, hQc, hQPD, _⟩ := (hnz a ha).1 hne
    exact h Q hQF hQc hQPD
  · obtain ⟨haB, hfa, hmax⟩ := h2 a ha
    obtain ⟨Q, hQF, hQc, hQPD, hQw⟩ := (hnz a haB).1 hfa
    refine ⟨⟨Q, ⟨hQF, hQc, hQPD⟩, by rw [hwt]; exact hQw⟩, fun R hR => ?_⟩
    obtain ⟨hRF, hRc, hRPD⟩ := hR
    rw [hwt]
    exact hmax _ (hwlt R hRF) ((hnz _ (hwlt R hRF)).2 ⟨R, hRF, hRc, hRPD, rfl⟩)

end RingCSP.Sparse2
