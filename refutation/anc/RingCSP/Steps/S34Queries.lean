module

public import RingCSP.Steps.ChkDefsB

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps PaddedDescent.F Groundwork

/-- The fold of `argminD` with a general accumulator reads the keys only on `fam`. -/
theorem S34_foldl_congr (key key' : List ℕ → ℤ) : ∀ (fam : List (List ℕ)) (b : Option (List ℕ × ℤ)),
    (∀ l ∈ fam, key' l = key l) →
    fam.foldl (fun (best : Option (List ℕ × ℤ)) l => match best with
      | none => some (l, key' l)
      | some b => if key' l < b.2 then some (l, key' l) else some b) b =
    fam.foldl (fun (best : Option (List ℕ × ℤ)) l => match best with
      | none => some (l, key l)
      | some b => if key l < b.2 then some (l, key l) else some b) b
  | [], _, _ => rfl
  | a :: fam, b, h => by
    simp only [List.foldl_cons]
    rw [h a (by simp)]
    exact S34_foldl_congr key key' fam _ (fun l hl => h l (by simp [hl]))

/-- `argminD` reads the key only on the candidates. -/
theorem S34_argminD_congr (key key' : List ℕ → ℤ) (fam : List (List ℕ))
    (h : ∀ l ∈ fam, key' l = key l) : VariableBound.argminD key' fam = VariableBound.argminD key fam := by
  unfold VariableBound.argminD
  exact congrArg (fun o => Option.elim o [] fun b => b.1) (S34_foldl_congr key key' fam none h)

/-- The lists on which round `j < r̄` evaluates the oracle: the state, and its extensions. -/
theorem S34_mem_queries (pad : List Unit) (evX : List (List ℕ) → ℤ) (fam : List (List ℕ))
    (m nb β rb tb j : ℕ) (hj : j < rb) :
    stateAt pad evX fam m nb β rb tb j ∈ queriesD pad evX fam m nb β rb tb := by
  unfold queriesD
  rw [List.mem_flatMap]
  refine ⟨j, List.mem_range.2 hj, ?_⟩
  split_ifs with hz
  · simp
  · simp

/-- The extensions of the state by a candidate, when the oracle is not `0` there. -/
theorem S34_mem_ext (pad : List Unit) (evX : List (List ℕ) → ℤ) (fam : List (List ℕ))
    (m nb β rb tb j : ℕ) (l : List ℕ) (hj : j < rb)
    (hz : ¬ evX (stateAt pad evX fam m nb β rb tb j) = 0) (hl : l ∈ fam) :
    stateAt pad evX fam m nb β rb tb j ++ [l] ∈ queriesD pad evX fam m nb β rb tb := by
  unfold queriesD
  rw [List.mem_flatMap]
  refine ⟨j, List.mem_range.2 hj, ?_⟩
  rw [if_neg hz]
  exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨l, hl, rfl⟩)

theorem S34_stateAt_succ (pad : List Unit) (evX : List (List ℕ) → ℤ) (fam : List (List ℕ))
    (m nb β rb tb j : ℕ) : stateAt pad evX fam m nb β rb tb (j + 1) =
      stepS pad evX fam m nb β rb tb (stateAt pad evX fam m nb β rb tb j) := by
  unfold stateAt
  rw [List.range_succ, List.foldl_append]
  rfl

theorem searchD_congr (pad : List Unit) (evX evX' : List (List ℕ) → ℤ) (fam : List (List ℕ))
    (m nb β rb tb : ℕ) (h : ∀ L ∈ queriesD pad evX fam m nb β rb tb, evX' L = evX L) :
    VariableBound.searchD pad evX' fam m nb β rb tb = VariableBound.searchD pad evX fam m nb β rb tb := by
  have hst : ∀ j, j ≤ rb → stateAt pad evX' fam m nb β rb tb j = stateAt pad evX fam m nb β rb tb j := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [S34_stateAt_succ, S34_stateAt_succ, ih (by omega)]
      set S := stateAt pad evX fam m nb β rb tb j with hSdef
      have hS : evX' S = evX S := h S (S34_mem_queries pad evX fam m nb β rb tb j (by omega))
      have hround : VariableBound.roundD evX' fam m nb β rb tb S =
          VariableBound.roundD evX fam m nb β rb tb S := by
        unfold VariableBound.roundD
        rw [hS]
        split_ifs with hz
        · rfl
        · congr 2
          apply S34_argminD_congr
          intro l hl
          congr 1
          apply h
          exact S34_mem_ext pad evX fam m nb β rb tb j l (by omega) hz hl
      unfold stepS
      rw [hround]
  have e : ∀ e : List (List ℕ) → ℤ, VariableBound.searchD pad e fam m nb β rb tb =
      stateAt pad e fam m nb β rb tb rb := fun _ => rfl
  rw [e, e, hst rb le_rfl]

theorem queriesD_length (pad : List Unit) (evX : List (List ℕ) → ℤ) (fam : List (List ℕ))
    (m nb β rb tb : ℕ) : (queriesD pad evX fam m nb β rb tb).length ≤ rb * (fam.length + 1) := by
  unfold queriesD
  rw [List.length_flatMap]
  refine le_trans (List.sum_le_length_nsmul _ (fam.length + 1) ?_) ?_
  · intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
    split_ifs <;> simp
  · simp

end RingCSP.Steps
