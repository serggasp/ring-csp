module

public import RingCSP.Sparse2.TPDefs
public import RingCSP.Sparse2.TSmall
public import RingCSP.Sparse2.TSparse

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecCont RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree RingCSP.Cont RingCSP.Cont.Pack

/-- Largest-value fold over a list: the result is the initial value or an attained value, and
dominates every `g y` for `y` in the list. -/
theorem TValSpec_fold {α : Type} (g : α → ℕ) (L : List α) : ∀ init : ℕ,
    init ≤ L.foldl (fun acc y => max acc (g y)) init ∧
    (∀ y ∈ L, g y ≤ L.foldl (fun acc y => max acc (g y)) init) ∧
    (L.foldl (fun acc y => max acc (g y)) init = init ∨
      ∃ y ∈ L, L.foldl (fun acc y => max acc (g y)) init = g y) := by
  induction L with
  | nil => intro init; simp
  | cons a L ih =>
    intro init
    obtain ⟨h1, h2, h3⟩ := ih (max init (g a))
    simp only [List.foldl_cons]
    refine ⟨le_trans (le_max_left _ _) h1, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact le_trans (le_max_right _ _) h1
      · exact h2 y hy
    · rcases h3 with h | ⟨y, hy, h⟩
      · rcases max_choice init (g a) with h' | h'
        · left; rw [h, h']
        · right; exact ⟨a, by simp, by rw [h, h']⟩
      · right; exact ⟨y, List.mem_cons_of_mem a hy, h⟩

theorem TValSpec_isMax (z : TC) (hz : TCOK z) :
    IsMax (tpVal z)
      (fun F => (toSP (tcI z)).IsPackIn (Finset.Icc 1 (piN (tcI z))) F ∧ F.card ≤ tcK z)
      (toSP (tcI z)).weight := by
  -- per-`j` facts, from the small and the sparse case
  have hJ : ∀ j, 1 ≤ j → j ≤ (piSets (tcI z)).length →
      (tpJVal z j = none ↔
        ∀ F, (toSP (tcI z)).IsPackIn (Finset.Icc 1 (piN (tcI z))) F → F.card ≠ j) ∧
      ∀ w, tpJVal z j = some w →
        IsMax w (fun F => (toSP (tcI z)).IsPackIn (Finset.Icc 1 (piN (tcI z))) F ∧ F.card = j)
          (toSP (tcI z)).weight := by
    intro j hj1 hjm
    unfold tpJVal
    split_ifs with hs
    · exact TSmall_spec z hz j hj1 hjm
    · have hs' : tpSmall (tcD z) (tcB z) j = false := by simpa using hs
      exact (TSparse_spec z hz j hj1 hjm hs').2
  -- the fold defining `tpVal`
  obtain ⟨h1, h2, h3⟩ := TValSpec_fold (fun y => (tpJVal z (y + 1)).getD 0)
    (List.range (min (tcK z) (piSets (tcI z)).length)) 0
  have hM1 : min (tcK z) (piSets (tcI z)).length ≤ tcK z := min_le_left _ _
  have hM2 : min (tcK z) (piSets (tcI z)).length ≤ (piSets (tcI z)).length := min_le_right _ _
  unfold tpVal
  unfold RingCSPSpecCont.IsMax
  refine ⟨?_, ?_⟩
  · -- attained: the empty packing, or the optimum of some `j`
    by_cases hV0 : (List.range (min (tcK z) (piSets (tcI z)).length)).foldl
        (fun acc y => max acc ((tpJVal z (y + 1)).getD 0)) 0 = 0
    · refine ⟨∅, ⟨⟨fun i hi => by simp at hi, by simp⟩, by simp⟩, ?_⟩
      simp [SPInst.weight, hV0]
    · rcases h3 with hV | ⟨y, hy, hVy⟩
      · exact absurd hV hV0
      · have hy' := List.mem_range.mp hy
        cases hc : tpJVal z (y + 1) with
        | none => exact absurd (by simp [hVy, hc]) hV0
        | some w =>
          have hw : w = (List.range (min (tcK z) (piSets (tcI z)).length)).foldl
              (fun acc y => max acc ((tpJVal z (y + 1)).getD 0)) 0 := by
            rw [hVy, hc]; rfl
          obtain ⟨x, ⟨hx, hxc⟩, hxw⟩ := ((hJ (y + 1) (by omega) (by omega)).2 w hc).1
          refine ⟨x, ⟨hx, by omega⟩, ?_⟩
          rw [hxw, hw]
  · -- every packing of at most `k` sets has weight at most the fold
    intro F hFP
    obtain ⟨hF, hk⟩ := hFP
    rcases Nat.eq_zero_or_pos F.card with h0 | hpos
    · have hE : F = ∅ := Finset.card_eq_zero.mp h0
      subst hE
      simp [SPInst.weight]
    · have h1le : 1 ≤ F.card := hpos
      have hsub : F ⊆ Finset.range (piSets (tcI z)).length := fun i hi =>
        Finset.mem_range.mpr (hF.1 i hi).1
      have hjm : F.card ≤ (piSets (tcI z)).length := by
        have := Finset.card_le_card hsub
        rwa [Finset.card_range] at this
      have hle : F.card ≤ min (tcK z) (piSets (tcI z)).length := le_min hk hjm
      obtain ⟨w, hw⟩ : ∃ w, tpJVal z F.card = some w := by
        cases hc : tpJVal z F.card with
        | none => exact absurd rfl ((hJ F.card h1le hjm).1.mp hc F hF)
        | some w => exact ⟨w, rfl⟩
      have hWM : (toSP (tcI z)).weight F ≤ w :=
        ((hJ F.card h1le hjm).2 w hw).2 F ⟨hF, rfl⟩
      have hy := h2 (F.card - 1) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel h1le, hw] at hy
      simp only [Option.getD_some] at hy
      exact le_trans hWM hy

end RingCSP.Sparse2
