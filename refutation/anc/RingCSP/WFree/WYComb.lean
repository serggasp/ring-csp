module

public import RingCSP.WFree.WAppDefs

@[expose] public section

namespace RingCSP.WFree

open Finset Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Unif RingCSP.UnifSeg RingCSP.Cont
  RingCSP.ContSp RingCSP.Cont.TM RingCSP.Cont.Y

/-- one more degree at the end of a `foldl` over `range` -/
private theorem Y1_range_succ {α : Type} (f : α → ℕ → α) (a : α) (k : ℕ) :
    (List.range (k + 1)).foldl f a = f ((List.range k).foldl f a) k := by
  rw [List.range_succ, List.foldl_append]
  rfl

/-- `find?` over one more index -/
private theorem Y1_find_succ (p : ℕ → Bool) (k : ℕ) :
    (List.range (k + 1)).find? p = ((List.range k).find? p).or (if p k then some k else none) := by
  rw [List.range_succ, List.find?_append]
  cases h : p k <;> simp [h]

/-- The `pc`/`long` accumulator after `k` degrees is the `find?` of the prefix. -/
private theorem Y1_fold_find (mode : YMode) (hm : mode ≠ .orient) (n : ℕ) (vs b : ℕ)
    (cs : List ℕ) (k : ℕ) :
    (List.range k).foldl (fun s e => yStep mode s e (cs.getD e 0)) ((n, vs, b), none)
      = ((n, vs, b), (List.range k).find? (fun e => cs.getD e 0 ≠ 0)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Y1_range_succ, ih, Y1_find_succ]
    generalize (List.range k).find? (fun e => cs.getD e 0 ≠ 0) = F
    generalize cs.getD k 0 = v
    by_cases h : v = 0
    · cases mode
      · simp [yStep, h]
      · simp [yStep, h]
      · exact absurd rfl hm
    · cases mode
      · cases F <;> simp [yStep, h]
      · cases F <;> simp [yStep, h]
      · exact absurd rfl hm

/-- The `orient` accumulator after `k` degrees is the `foldl optMax` of the filtered prefix. -/
private theorem Y1_fold_orient (n : ℕ) (vs b : ℕ) (cs : List ℕ) (k : ℕ) :
    (List.range k).foldl (fun s e => yStep .orient s e (cs.getD e 0)) ((n, vs, b), none)
      = ((n, vs, b), ((List.range k).filter fun e => cs.getD e 0 ≠ 0 ∧ e / (vs + 1) ≤ b).foldl
          (fun acc e => optMax acc (some (vs - e % (vs + 1)))) none) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Y1_range_succ, ih, List.range_succ, List.filter_append, List.foldl_append]
    simp only [List.filter_cons, List.filter_nil, yStep]
    generalize cs.getD k 0 = v
    by_cases h1 : v = 0 <;> by_cases h2 : k / (vs + 1) ≤ b <;> simp [h1, h2, optMax]

/-- **Y1.** Streaming `yComb` over the degrees gives `yComb`. -/
theorem yStep_fold (I : VDigraph) (mode : YMode) (b : ℕ) (cs : List ℕ) :
    yFin mode ((List.range cs.length).foldl (fun s e => yStep mode s e (cs.getD e 0))
      ((I.G.n, vwSum I, b), none)) = yComb I mode b cs := by
  cases mode with
  | pc => rw [Y1_fold_find .pc (by simp)]; simp [yFin, yComb]
  | long => rw [Y1_fold_find .long (by simp)]; simp [yFin, yComb]
  | orient => rw [Y1_fold_orient]; simp [yFin, yComb]

end RingCSP.WFree
