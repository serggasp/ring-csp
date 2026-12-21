module

public import RingCSP.TSPA.Defs
public import RingCSP.Cont.TPad

@[expose] public section

namespace RingCSP.TSPA

open RingCSPSpecCont RingCSP.Cont

/-! Private helpers. -/

theorem PadDeg_cnt_aux (L : List (ℕ × ℕ × ℕ)) (v : ℕ) :
    ((List.range L.length).filter fun i => decide ((L.getD i (0, 0, 0)).1 = v)).length =
      (L.filter fun a => decide (a.1 = v)).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map, List.filter_cons]
    split_ifs with h1 h2 h2
    · simp only [List.length_cons, List.length_map]
      exact congrArg Nat.succ ih
    · exact absurd h1 h2
    · exact absurd h2 h1
    · simp only [List.length_map]
      exact ih

theorem PadDeg_outIdx_len (G : Digraph) (v : ℕ) :
    (outIdx G v).length = (G.arcs.filter fun a => decide (a.1 = v)).length :=
  PadDeg_cnt_aux G.arcs v

theorem PadDeg_le_one (l : List ℕ) (hnd : l.Nodup) (h : ∀ x ∈ l, ∀ y ∈ l, x = y) : l.length ≤ 1 := by
  rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
  · simp
  · simp
  · exfalso
    have hab := h a (by simp) b (by simp)
    subst hab
    exact (List.nodup_cons.1 hnd).1 (by simp)

/-- The out-degree of `v` in the padded digraph, split into the part from the arcs of `H`
(moved or not) and the part from the path. -/
theorem PadDeg_padG_len (H : Digraph) (v : ℕ) :
    (outIdx (padG H) v).length =
      (H.arcs.filter fun a => decide ((if a.1 = 0 ∧ H.n < padN H.n then padN H.n - 1 else a.1) = v)).length +
        ((List.range (padN H.n - H.n)).filter fun j =>
          decide ((if j = 0 then 0 else H.n + j - 1) = v)).length := by
  rw [PadDeg_outIdx_len]
  simp only [padG, List.filter_append, List.length_append, List.filter_map, List.length_map,
    Function.comp_def]

theorem outIdx_padG_le {H : Digraph} (hwf : H.WellFormed) (h2 : 2 ≤ H.n) {D : ℕ} (hD : 1 ≤ D)
    (hdeg : ∀ v, (outIdx H v).length ≤ D) (v : ℕ) : (outIdx (padG H) v).length ≤ D := by
  rw [PadDeg_padG_len H v]
  by_cases hH : H.n < padN H.n
  · have hp3 : 3 ≤ padN H.n := by omega
    by_cases hv0 : v = 0
    · subst hv0
      have T1 : (H.arcs.filter fun a =>
          decide ((if a.1 = 0 ∧ H.n < padN H.n then padN H.n - 1 else a.1) = 0)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro a _
        by_cases ha : a.1 = 0
        · rw [if_pos ⟨ha, hH⟩]
          simp only [decide_eq_true_eq]
          omega
        · rw [if_neg (fun h => ha h.1)]
          simp only [decide_eq_true_eq]
          omega
      have T2 : ((List.range (padN H.n - H.n)).filter fun j =>
          decide ((if j = 0 then 0 else H.n + j - 1) = 0)).length ≤ 1 := by
        apply PadDeg_le_one
        · exact (List.nodup_range).filter _
        · intro x hx y hy
          simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hx hy
          split_ifs at hx hy <;> omega
      omega
    · by_cases hvn : v < H.n
      · have T2 : ((List.range (padN H.n - H.n)).filter fun j =>
            decide ((if j = 0 then 0 else H.n + j - 1) = v)).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro j _
          simp only [decide_eq_true_eq]
          split_ifs <;> omega
        have T1 : (H.arcs.filter fun a =>
            decide ((if a.1 = 0 ∧ H.n < padN H.n then padN H.n - 1 else a.1) = v)).length =
              (outIdx H v).length := by
          rw [PadDeg_outIdx_len]
          congr 1
          apply List.filter_congr
          intro a ha
          have := (hwf.1 a ha).1
          simp only [decide_eq_decide]
          split_ifs with hc <;> constructor <;> intro h <;> omega
        have := hdeg v
        omega
      · by_cases hvp : v = padN H.n - 1
        · subst hvp
          have T2 : ((List.range (padN H.n - H.n)).filter fun j =>
              decide ((if j = 0 then 0 else H.n + j - 1) = padN H.n - 1)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro j hj
            simp only [List.mem_range] at hj
            simp only [decide_eq_true_eq]
            split_ifs <;> omega
          have T1 : (H.arcs.filter fun a =>
              decide ((if a.1 = 0 ∧ H.n < padN H.n then padN H.n - 1 else a.1) = padN H.n - 1)).length =
                (outIdx H 0).length := by
            rw [PadDeg_outIdx_len]
            congr 1
            apply List.filter_congr
            intro a ha
            have := (hwf.1 a ha).1
            simp only [decide_eq_decide]
            split_ifs with hc <;> constructor <;> intro h <;> omega
          have := hdeg 0
          omega
        · have T1 : (H.arcs.filter fun a =>
              decide ((if a.1 = 0 ∧ H.n < padN H.n then padN H.n - 1 else a.1) = v)).length = 0 := by
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro a ha
            have := (hwf.1 a ha).1
            simp only [decide_eq_true_eq]
            split_ifs <;> omega
          have T2 : ((List.range (padN H.n - H.n)).filter fun j =>
              decide ((if j = 0 then 0 else H.n + j - 1) = v)).length ≤ 1 := by
            apply PadDeg_le_one
            · exact (List.nodup_range).filter _
            · intro x hx y hy
              simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hx hy
              split_ifs at hx hy <;> omega
          omega
  · have hk : padN H.n - H.n = 0 := by
      have := (TPad.padN_ge H.n h2).1
      omega
    have T1 : (H.arcs.filter fun a =>
        decide ((if a.1 = 0 ∧ H.n < padN H.n then padN H.n - 1 else a.1) = v)).length =
          (outIdx H v).length := by
      rw [PadDeg_outIdx_len]
      congr 1
      apply List.filter_congr
      intro a _
      simp only [hH, and_false, ite_false]
    rw [hk, List.range_zero, List.filter_nil, List.length_nil, T1]
    exact hdeg v

theorem highV_padG_nil {H : Digraph} (hwf : H.WellFormed) (h2 : 2 ≤ H.n)
    (hdeg : ∀ v, (outIdx H v).length ≤ tDeg H.n) : highV (padG H) = [] := by
  have hD : 0 < tDeg H.n := by unfold tDeg; positivity
  have hmono : tDeg H.n ≤ tDeg (padN H.n) := by
    unfold tDeg
    apply Nat.pow_le_pow_left
    apply Nat.succ_le_succ
    exact Nat.log_mono_right (TPad.padN_ge H.n h2).1
  unfold highV
  rw [List.filter_eq_nil_iff]
  intro v _
  have h1 := outIdx_padG_le hwf h2 hD hdeg v
  simp only [decide_eq_true_eq, not_lt]
  show (outIdx (padG H) v).length ≤ tDeg (padN H.n)
  omega

theorem tBranches_padG_length {H : Digraph} (hwf : H.WellFormed) (h2 : 2 ≤ H.n)
    (hdeg : ∀ v, (outIdx H v).length ≤ tDeg H.n) : (tBranches (padG H)).length = 1 := by
  unfold tBranches
  rw [highV_padG_nil hwf h2 hdeg]
  simp [choiceLists]

end RingCSP.TSPA
