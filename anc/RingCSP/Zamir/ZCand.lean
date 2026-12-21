module

public import RingCSP.Zamir.ZInstWF
public import RingCSP.Zamir.ZSound
public import RingCSP.Zamir.ZComplete
public import RingCSP.Zamir.ZFamCount
public import RingCSP.Cont.SCAnswer

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC

/-- A proper colouring has cost at most `m W` (each picked entry costs at most `W`). -/
theorem ZCand_cost_le (t : LECT) (hwf : (toLEC t).WellFormed) (χ : ℕ → ℕ)
    (hχ : (toLEC t).IsProper χ) : (toLEC t).cost χ ≤ zm t * zW t := by
  have hsum : (toLEC t).cost χ ≤ ∑ i ∈ Finset.range (toLEC t).m, zW t := by
    unfold LECInst.cost
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i < (toLEC t).m := Finset.mem_range.mp hi
    have hi'' : i < (toLEC t).edges.length := hi'
    have hlt : χ i < ((toLEC t).edge i).2.2.length := hχ.1 i hi'
    have hpm : (toLEC t).pick χ i ∈ ((toLEC t).edge i).2.2 := by
      unfold LECInst.pick
      rw [List.getD_eq_getElem _ _ hlt]
      exact List.getElem_mem hlt
    have hed : (toLEC t).edge i ∈ (toLEC t).edges := by
      unfold LECInst.edge
      rw [List.getD_eq_getElem _ _ hi'']
      exact List.getElem_mem hi''
    exact (hwf _ hed).2.2.2 _ hpm
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  have hm : (toLEC t).m = zm t := rfl
  rw [hm] at hsum
  exact hsum

theorem zCandV_sound (t : LECT) (hwf : (toLEC t).WellFormed) (r : List ℕ)
    (hr : r ∈ boundedLists (outB t)) (r' : List ℕ) (n0 w : ℕ) (h : zCandV t r r' n0 = some w) :
    ∃ χ : ℕ → ℕ, (toLEC t).IsProper χ ∧ (toLEC t).cost χ = w := by
  have hlen := (outB_mem t r hr).2.1
  have hW := zInst_wf t hwf r hlen r'
  have hopt := scAnswer_correct (zInst t r r') n0 hW.1
    (fun _ => ⟨hW.2.2.2.2.2.1, hW.2.2.2.2.2.2⟩)
  have h' : zCand t r (scAnswer (zInst t r r') n0) = some w := h
  obtain ⟨v, hv⟩ : ∃ v, scAnswer (zInst t r r') n0 = some v := by
    cases hs : scAnswer (zInst t r r') n0 with
    | none => rw [hs] at h'; simp [zCand] at h'
    | some v => exact ⟨v, rfl⟩
  rw [hv] at h'
  change (if zBase t r ≤ v ∧ v < zBase t r + zMw t then some (v - zBase t r) else none) = some w
    at h'
  by_cases hb : zBase t r ≤ v ∧ v < zBase t r + zMw t
  · rw [if_pos hb] at h'
    have hc : v - zBase t r = w := Option.some.inj h'
    obtain ⟨⟨S, hS, hSv⟩, _⟩ := hopt.2 v hv
    have hlt : (zInst t r r').weight S < zBase t r + zMw t := by
      rw [hSv]; exact hb.2
    obtain ⟨χ, hχ, hcost⟩ := zInst_sound t r r' hlen S hS hlt
    refine ⟨χ, hχ, ?_⟩
    rw [hSv] at hcost
    omega
  · rw [if_neg hb] at h'
    simp at h'

theorem zCandV_complete (t : LECT) (hwf : (toLEC t).WellFormed) (r : List ℕ)
    (hr : r ∈ boundedLists (outB t)) (r' : List ℕ) (n0 : ℕ) (χ : ℕ → ℕ)
    (hχ : (toLEC t).IsProper χ) (hinj : Set.InjOn (zHash t r r') (↑(zX t χ) : Set ℕ)) :
    ∃ w, zCandV t r r' n0 = some w ∧ w ≤ (toLEC t).cost χ := by
  have hlen := (outB_mem t r hr).2.1
  have hW := zInst_wf t hwf r hlen r'
  have hopt := scAnswer_correct (zInst t r r') n0 hW.1
    (fun _ => ⟨hW.2.2.2.2.2.1, hW.2.2.2.2.2.2⟩)
  obtain ⟨S, hS, hSw⟩ := zInst_complete t hwf r r' hlen χ hχ hinj
  have hne : scAnswer (zInst t r r') n0 ≠ none := by
    intro h0
    exact (hopt.1.mp h0 S) hS
  obtain ⟨v, hv⟩ : ∃ v, scAnswer (zInst t r r') n0 = some v := by
    cases hs : scAnswer (zInst t r r') n0 with
    | none => exact absurd hs hne
    | some v => exact ⟨v, rfl⟩
  obtain ⟨⟨x, hx, hfx⟩, hmin⟩ := hopt.2 v hv
  have hge : zBase t r ≤ v := by
    rw [← hfx]; exact zInst_weight_ge t r r' hlen x hx
  have hle : v ≤ zBase t r + (toLEC t).cost χ := by
    have h1 := hmin S hS
    rw [hSw] at h1
    exact h1
  have hcost := ZCand_cost_le t hwf χ hχ
  have hMw : zMw t = zm t * zW t + 1 := rfl
  have hlt : v < zBase t r + zMw t := by
    rw [hMw]; omega
  refine ⟨v - zBase t r, ?_, ?_⟩
  · show zCand t r (scAnswer (zInst t r r') n0) = some (v - zBase t r)
    simp [zCand, hv, hge, hlt]
  · omega

end RingCSP.Zamir
