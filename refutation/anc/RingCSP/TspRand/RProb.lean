module

public import RingCSP.TspRand.RDefs
public import RingCSP.TspRand.RIsoOpt
public import RingCSP.TspRand.RArcIdx
public import RingCSP.TspRand.RDecodeIO
public import RingCSP.Par.Isolation

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp

/-- C07 helper: `prob` is monotone (the copy of `RingCSP.Par.prob_mono` that is not imported here). -/
theorem RProb_prob_mono {n : ℕ} {E E' : (Fin n → Fin (2 * n)) → Prop}
    (h : ∀ ω, E ω → E' ω) :
    RingCSPSpecParity.prob E ≤ RingCSPSpecParity.prob E' := by
  classical
  unfold RingCSPSpecParity.prob
  have hc : (Finset.univ.filter E).card ≤ (Finset.univ.filter E').card :=
    Finset.card_le_card fun ω hω => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      exact h ω hω
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hc

/-- C07 helper: a property that holds for every `ω` has `prob = 1`. -/
theorem RProb_prob_all {n : ℕ} (E : (Fin n → Fin (2 * n)) → Prop) (h : ∀ ω, E ω) :
    RingCSPSpecParity.prob E = 1 := by
  classical
  unfold RingCSPSpecParity.prob
  have hf : Finset.univ.filter E = Finset.univ :=
    Finset.filter_true_of_mem fun ω _ => h ω
  have hc : 0 < Fintype.card (Fin n → Fin (2 * n)) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, by omega⟩⟩
  rw [hf, Finset.card_univ]
  exact div_self (by exact_mod_cast hc.ne')

/-- **C07.** -/
theorem rAns_prob (G : Digraph) (hwf : G.WellFormed) (hn : 2 ≤ G.n) :
    1 / 2 ≤ RingCSPSpecParity.prob (n := G.arcs.length)
      (fun ρ => IsOptMin (rAns G (rhoList ρ)) G.IsHam G.hamWt) := by
  by_cases hex : ∃ s, G.IsHam s
  · have hne := hamFamMin_nonempty G hex
    refine (RingCSP.Par.prob_isoUnique _ hne).trans (RProb_prob_mono fun ρ hiso => ?_)
    exact rAns_isOpt G hwf hn ρ hiso
  · have hall : ∀ ρ : Fin G.arcs.length → Fin (2 * G.arcs.length),
        IsOptMin (rAns G (rhoList ρ)) G.IsHam G.hamWt := by
      intro ρ
      have hone := rAns_oneSided G hwf hn (rhoList ρ) (rhoList_lt ρ)
      have hnone : rAns G (rhoList ρ) = none := by
        cases h : rAns G (rhoList ρ) with
        | none => rfl
        | some w =>
          obtain ⟨s, hs, -⟩ := hone w h
          exact absurd ⟨s, hs⟩ hex
      rw [hnone]
      exact ⟨iff_of_true rfl (fun x hx => hex ⟨x, hx⟩), fun w hw => by cases hw⟩
    rw [RProb_prob_all (fun ρ => IsOptMin (rAns G (rhoList ρ)) G.IsHam G.hamWt) hall]
    norm_num

end RingCSP.TspRand
