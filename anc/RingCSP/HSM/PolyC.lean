module

public import RingCSP.HSM.Defs
public import ToTuring.Lib.List3
public import ToTuring.Lib.Unary
public import ToTuring.Lib.Nat2
public import ToTuring.Lib.Int
public import ToTuring.Lib.Table

@[expose] public section

namespace RingCSP.HSM

open RingCSPSpecHamSparse RingCSPSpecUniform Groundwork

/-! ### Lengths of the pure pieces -/

private theorem B10_len_bool (b : Bool) : len b = 1 := by
  simp [len, wd_bool]

private theorem B10_getD_len {β : Type} [Enc β] (l : List β) (j : ℕ) (d : β) :
    len (l.getD j d) ≤ len l + len d := by
  by_cases h : j < l.length
  · rw [List.getD_eq_getElem _ _ h]
    have := len_le_of_mem (List.getElem_mem h)
    omega
  · have hn : l.length ≤ j := by omega
    rw [List.getD_eq_default _ _ hn]
    omega

private theorem B10_snd_len (x : ℕ × ℕ × ℤ) : len x.2.1 ≤ len x := by
  obtain ⟨t, u, w⟩ := x
  simp only [len_pair]
  omega

private theorem B10_len_hd (I : HI) (j : ℕ) :
    len (hdI I j) ≤ len I + len ((0 : ℕ), (0 : ℕ), (0 : ℤ)) := by
  obtain ⟨r, n, a⟩ := I
  have h1 := B10_getD_len a j ((0 : ℕ), (0 : ℕ), (0 : ℤ))
  have h2 := B10_snd_len (a.getD j ((0 : ℕ), (0 : ℕ), (0 : ℤ)))
  have h3 : len a ≤ len ((r, n, a) : HI) := by
    simp only [len_pair]
    omega
  unfold hdI
  dsimp only
  omega

private theorem B10_len_headOf (I : HI) (N : List ℕ) (v : ℕ) :
    len (headOfL I N v) ≤ len I + len ((0 : ℕ), (0 : ℕ), (0 : ℤ)) + len (0 : ℕ) := by
  unfold headOfL
  cases h : N.find? (fun j => tlI I j == v) with
  | none => simp
  | some j =>
    have := B10_len_hd I j
    simp only [Option.map_some, Option.getD_some]
    omega

private theorem B10_len_rhoF (ρL : List (ℕ × ℕ)) (y : ℕ) :
    len (rhoF ρL y) ≤ len ρL + len y := by
  unfold rhoF
  cases h : ρL.find? (fun p => p.1 == y) with
  | none => simp
  | some p =>
    have hm := len_le_of_mem (List.mem_of_find?_eq_some h)
    obtain ⟨a, b⟩ := p
    simp only [len_pair] at hm
    simp only [Option.map_some, Option.getD_some]
    omega

/-- The value of `σ` has a length bounded by the length of the context, whatever the input. -/
private theorem B10_len_sigma : ∃ K : ℕ, ∀ (I : HI) (N : List ℕ) (ρL : List (ℕ × ℕ)) (v : ℕ),
    len (sigmaL I N ρL v) ≤ len (I, N, ρL) + K :=
  ⟨len ((0 : ℕ), (0 : ℕ), (0 : ℤ)) + len (0 : ℕ), fun I N ρL v => by
    unfold sigmaL
    have h1 := B10_len_rhoF ρL (headOfL I N v)
    have h2 := B10_len_headOf I N v
    simp only [len_pair] at h1 h2 ⊢
    omega⟩

/-! ### Polynomial time of `σ` and of the fold of the iterates -/

/-- `σ` in polynomial time (on the context `(I, N, ρL)` and the input `v`). -/
private theorem B10_sigma_polyT :
    PolyT fun q : (HI × List ℕ × List (ℕ × ℕ)) × ℕ => sigmaL q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  unfold sigmaL headOfL rhoF tlI hdI
  fun_prop

/-- The fold of the iterates: `n` steps from `(x, false)`, the flag records whether some earlier
iterate (index `< n`) equals `x'`. -/
private theorem B10_iter_fold (I : HI) (N : List ℕ) (ρL : List (ℕ × ℕ)) (x x' n : ℕ) :
    (List.replicate n ()).foldr (fun _ st => (sigmaL I N ρL st.1, st.2 || (st.1 == x'))) (x, false)
      = (iterL I N ρL n x, (List.range n).any fun k => iterL I N ρL k x == x') := by
  induction n with
  | zero => simp [iterL]
  | succ n ih =>
    rw [List.replicate_succ, List.foldr_cons, ih]
    have hit : iterL I N ρL (n + 1) x = sigmaL I N ρL (iterL I N ρL n x) := by
      simp [iterL, List.replicate_succ]
    rw [hit, List.range_succ, List.any_append]
    simp

/-- The flag computed by the fold on the context `((I, N, ρL), x, x')`. -/
private def B10_fold (p : (HI × List ℕ × List (ℕ × ℕ)) × ℕ × ℕ) : Bool :=
  ((List.replicate p.1.2.1.length ()).foldr
    (fun _ st => (sigmaL p.1.1 p.1.2.1 p.1.2.2 st.1, st.2 || (st.1 == p.2.2))) (p.2.1, false)).2

private theorem B10_fold_eq (I : HI) (N : List ℕ) (ρL : List (ℕ × ℕ)) (x x' : ℕ) :
    B10_fold ((I, N, ρL), x, x') = (List.range N.length).any fun k => iterL I N ρL k x == x' := by
  unfold B10_fold
  dsimp only
  rw [B10_iter_fold]

private theorem B10_fold_polyT : PolyT B10_fold := by
  obtain ⟨K, hK⟩ := B10_len_sigma
  have hl : Unary fun p : (HI × List ℕ × List (ℕ × ℕ)) × ℕ × ℕ => p.1.2.1.length :=
    Unary.of_length (w := fun p : (HI × List ℕ × List (ℕ × ℕ)) × ℕ × ℕ => p.1.2.1) (by fun_prop)
  have ha : PolyT fun p : (HI × List ℕ × List (ℕ × ℕ)) × ℕ × ℕ => (p.2.1, false) := by
    fun_prop
  have hg : PolyT fun q : ((HI × List ℕ × List (ℕ × ℕ)) × ℕ × ℕ) × Unit × (ℕ × Bool) =>
      (sigmaL q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.2.2.1, q.2.2.2 || (q.2.2.1 == q.1.2.2)) := by
    refine PolyT.prodMk ?_ ?_
    · exact PolyT.comp (f := fun t : (HI × List ℕ × List (ℕ × ℕ)) × ℕ =>
        sigmaL t.1.1 t.1.2.1 t.1.2.2 t.2) (g := fun q : ((HI × List ℕ × List (ℕ × ℕ)) × ℕ × ℕ) ×
          Unit × (ℕ × Bool) => (q.1.1, q.2.2.1)) B10_sigma_polyT (by fun_prop)
    · exact PolyT.or' (f := fun q : ((HI × List ℕ × List (ℕ × ℕ)) × ℕ × ℕ) × Unit × (ℕ × Bool) =>
        q.2.2.2) (g := fun q => (q.2.2.1 == q.1.2.2)) (by fun_prop)
        (PolyT.beq' (by fun_prop) (by fun_prop))
  have hF : PolyT fun p : (HI × List ℕ × List (ℕ × ℕ)) × ℕ × ℕ =>
      (List.replicate p.1.2.1.length ()).foldr
        (fun _ st => (sigmaL p.1.1 p.1.2.1 p.1.2.2 st.1, st.2 || (st.1 == p.2.2))) (p.2.1, false) :=
    PolyT.foldr_add (l := fun p : (HI × List ℕ × List (ℕ × ℕ)) × ℕ × ℕ =>
        List.replicate p.1.2.1.length ())
      (a := fun p => (p.2.1, false))
      (g := fun p _ st => (sigmaL p.1.1 p.1.2.1 p.1.2.2 st.1, st.2 || (st.1 == p.2.2))) hl ha hg
      ⟨fun n => n + (K + 3), PB.id'.add (PB.const _), fun p c _ _ => by
        obtain ⟨⟨I, N, ρ⟩, x, x'⟩ := p
        obtain ⟨v, b⟩ := c
        have h1 := hK I N ρ v
        simp only [len_pair, B10_len_bool] at h1 ⊢
        omega⟩
  unfold B10_fold
  exact PolyT.comp (f := fun q : ℕ × Bool => q.2) (g := fun p : (HI × List ℕ × List (ℕ × ℕ)) × ℕ × ℕ =>
    (List.replicate p.1.2.1.length ()).foldr
      (fun _ st => (sigmaL p.1.1 p.1.2.1 p.1.2.2 st.1, st.2 || (st.1 == p.2.2))) (p.2.1, false))
    (by fun_prop) hF

/-! ### Insertion sort (copied from `RingCSP/Cont/TMStepPolyT.lean`) -/

private theorem B10_oi_polyT :
    PolyT fun p : List ℕ × ℕ => p.1.orderedInsert (· ≤ ·) p.2 := by
  refine (show PolyT fun p : List ℕ × ℕ => p.1.takeWhile (fun b => decide (b < p.2)) ++
      p.2 :: p.1.dropWhile (fun b => decide (b < p.2)) by fun_prop).congr ?_
  intro p; rw [List.orderedInsert_eq_take_drop]; simp

private theorem B10_len_oi (c : List ℕ) (a : ℕ) :
    len (c.orderedInsert (· ≤ ·) a) = len (a :: c) := by
  rw [len_list, len_list, ((List.perm_orderedInsert (· ≤ ·) a c).map _).sum_eq]

private theorem B10_isort_eq (l : List ℕ) :
    l.insertionSort (· ≤ ·) = l.reverse.foldl (fun c a => c.orderedInsert (· ≤ ·) a) [] := by
  rw [List.foldl_reverse]
  induction l with
  | nil => exact List.insertionSort_nil _
  | cons a l ih => simp [ih]

private theorem B10_isort_polyT {α : Type} [Enc α] {l : α → List ℕ} (hl : PolyT l) :
    PolyT fun x => (l x).insertionSort (· ≤ ·) := by
  obtain ⟨s, hs, _, hls⟩ := PolyT.len_bound hl
  have h : PolyT fun x => (l x).reverse.foldl (fun c a => c.orderedInsert (· ≤ ·) a) [] := by
    refine PolyT.foldl_add (g := fun _ (c : List ℕ) (a : ℕ) => c.orderedInsert (· ≤ ·) a)
      (by fun_prop) (by fun_prop) ?_ ⟨fun n => s n + 2, hs.add (PB.const 2), ?_⟩
    · exact PolyT.comp (g := fun p : α × List ℕ × ℕ => (p.2.1, p.2.2)) B10_oi_polyT (by fun_prop)
    intro x c e he
    rw [List.mem_reverse] at he
    have := (len_le_of_mem he).trans (hls x)
    rw [B10_len_oi, len_cons]
    dsimp only
    omega
  exact h.congr fun x => (B10_isort_eq _).symm

/-! ### `posC`, `negC`, `headListL`, `lexLtB` -/

private theorem B10_posC_polyT :
    PolyT fun t : HI × List ℕ => posC t.1 t.2 := by
  unfold posC cstI
  fun_prop

private theorem B10_negC_polyT :
    PolyT fun t : HI × List ℕ => negC t.1 t.2 := by
  unfold negC cstI
  fun_prop

private theorem B10_headOf_polyT :
    PolyT fun p : (HI × List ℕ) × ℕ => headOfL p.1.1 p.1.2 p.2 := by
  unfold headOfL tlI hdI
  fun_prop

private theorem B10_headL_polyT :
    PolyT fun t : HI × List ℕ => headListL t.1 t.2 := by
  have hf : PolyT fun p : (HI × List ℕ) × ℕ => tlI p.1.1 p.2 := by
    unfold tlI
    fun_prop
  have hs : PolyT fun t : HI × List ℕ => t.2.map (tlI t.1) :=
    PolyT.map (f := fun (t : HI × List ℕ) (j : ℕ) => tlI t.1 j) (l := fun t : HI × List ℕ => t.2)
      hf (by fun_prop)
  have hsort := B10_isort_polyT hs
  have hm : PolyT fun t : HI × List ℕ =>
      ((t.2.map (tlI t.1)).insertionSort (· ≤ ·)).map (headOfL t.1 t.2) :=
    PolyT.map (f := fun (t : HI × List ℕ) (j : ℕ) => headOfL t.1 t.2 j)
      (l := fun t : HI × List ℕ => (t.2.map (tlI t.1)).insertionSort (· ≤ ·))
      B10_headOf_polyT hsort
  unfold headListL
  exact hm

private theorem B10_lexLt_polyT :
    PolyT fun t : List ℕ × List ℕ => lexLtB t.1 t.2 := by
  unfold lexLtB
  fun_prop

/-! ### The two pure tests -/

theorem complB_polyT :
    PolyT fun q : HI × List ℕ × List (ℕ × ℕ) => complB q.1 q.2.1 q.2.2 := by
  have hB : PolyT fun p : ((HI × List ℕ × List (ℕ × ℕ)) × ℕ) × ℕ => B10_fold (p.1.1, p.1.2, p.2) :=
    PolyT.comp (f := B10_fold) (g := fun p : ((HI × List ℕ × List (ℕ × ℕ)) × ℕ) × ℕ =>
      (p.1.1, p.1.2, p.2)) B10_fold_polyT (by fun_prop)
  have h2 : PolyT fun q : (HI × List ℕ × List (ℕ × ℕ)) × ℕ =>
      (q.1.2.1.map (tlI q.1.1)).all fun x' => B10_fold (q.1, q.2, x') :=
    PolyT.all (f := fun (q : (HI × List ℕ × List (ℕ × ℕ)) × ℕ) (x' : ℕ) => B10_fold (q.1, q.2, x'))
      hB (PolyT.map (f := fun (q : (HI × List ℕ × List (ℕ × ℕ)) × ℕ) (j : ℕ) => tlI q.1.1 j)
        (l := fun q => q.1.2.1) (by unfold tlI; fun_prop) (by fun_prop))
  have h3 : PolyT fun c : HI × List ℕ × List (ℕ × ℕ) =>
      (c.2.1.map (tlI c.1)).all fun x => (c.2.1.map (tlI c.1)).all fun x' => B10_fold (c, x, x') :=
    PolyT.all (f := fun (c : HI × List ℕ × List (ℕ × ℕ)) (x : ℕ) =>
        (c.2.1.map (tlI c.1)).all fun x' => B10_fold (c, x, x')) h2
      (PolyT.map (f := fun (c : HI × List ℕ × List (ℕ × ℕ)) (j : ℕ) => tlI c.1 j)
        (l := fun c => c.2.1) (by unfold tlI; fun_prop) (by fun_prop))
  refine h3.congr fun c => ?_
  obtain ⟨I, N, ρ⟩ := c
  simp only [complB, B10_fold_eq]

theorem precB_polyT : PolyT fun q : HI × List ℕ × List ℕ => precB q.1 q.2.1 q.2.2 := by
  have pP : PolyT fun q : HI × List ℕ × List ℕ => posC q.1 q.2.1 :=
    PolyT.comp (f := fun t : HI × List ℕ => posC t.1 t.2)
      (g := fun q : HI × List ℕ × List ℕ => (q.1, q.2.1)) B10_posC_polyT (by fun_prop)
  have pQ : PolyT fun q : HI × List ℕ × List ℕ => posC q.1 q.2.2 :=
    PolyT.comp (f := fun t : HI × List ℕ => posC t.1 t.2)
      (g := fun q : HI × List ℕ × List ℕ => (q.1, q.2.2)) B10_posC_polyT (by fun_prop)
  have nP : PolyT fun q : HI × List ℕ × List ℕ => negC q.1 q.2.1 :=
    PolyT.comp (f := fun t : HI × List ℕ => negC t.1 t.2)
      (g := fun q : HI × List ℕ × List ℕ => (q.1, q.2.1)) B10_negC_polyT (by fun_prop)
  have nQ : PolyT fun q : HI × List ℕ × List ℕ => negC q.1 q.2.2 :=
    PolyT.comp (f := fun t : HI × List ℕ => negC t.1 t.2)
      (g := fun q : HI × List ℕ × List ℕ => (q.1, q.2.2)) B10_negC_polyT (by fun_prop)
  have hP : PolyT fun q : HI × List ℕ × List ℕ => headListL q.1 q.2.1 :=
    PolyT.comp (f := fun t : HI × List ℕ => headListL t.1 t.2)
      (g := fun q : HI × List ℕ × List ℕ => (q.1, q.2.1)) B10_headL_polyT (by fun_prop)
  have hQ : PolyT fun q : HI × List ℕ × List ℕ => headListL q.1 q.2.2 :=
    PolyT.comp (f := fun t : HI × List ℕ => headListL t.1 t.2)
      (g := fun q : HI × List ℕ × List ℕ => (q.1, q.2.2)) B10_headL_polyT (by fun_prop)
  have hlex : PolyT fun q : HI × List ℕ × List ℕ =>
      lexLtB (headListL q.1 q.2.1) (headListL q.1 q.2.2) :=
    PolyT.comp (f := fun t : List ℕ × List ℕ => lexLtB t.1 t.2)
      (g := fun q : HI × List ℕ × List ℕ => (headListL q.1 q.2.1, headListL q.1 q.2.2))
      B10_lexLt_polyT (PolyT.prodMk hP hQ)
  unfold precB
  exact PolyT.or' (PolyT.decide_lt (PolyT.add pP nQ) (PolyT.add pQ nP))
    (PolyT.and' (PolyT.decide_eq (PolyT.add pP nQ) (PolyT.add pQ nP)) hlex)

end RingCSP.HSM
