module

public import RingCSP.Cont.KMDefs
public import QueryMachines.Poly
public import ToTuring.Lib.List3

@[expose] public section

namespace RingCSP.Cont

open Groundwork QueryMachines

private theorem KMCP_oi_polyT :
    PolyT fun p : List ℕ × ℕ => p.1.orderedInsert (· ≤ ·) p.2 := by
  refine (show PolyT fun p : List ℕ × ℕ => p.1.takeWhile (fun b => decide (b < p.2)) ++
      p.2 :: p.1.dropWhile (fun b => decide (b < p.2)) by fun_prop).congr ?_
  intro p; rw [List.orderedInsert_eq_take_drop]; simp

private theorem KMCP_len_oi (c : List ℕ) (a : ℕ) : len (c.orderedInsert (· ≤ ·) a) = len (a :: c) := by
  rw [len_list, len_list, ((List.perm_orderedInsert (· ≤ ·) a c).map _).sum_eq]

private theorem KMCP_isort_eq (l : List ℕ) :
    l.insertionSort (· ≤ ·) = l.reverse.foldl (fun c a => c.orderedInsert (· ≤ ·) a) [] := by
  rw [List.foldl_reverse]
  induction l with
  | nil => exact List.insertionSort_nil _
  | cons a l ih => simp [ih]

private theorem KMCP_isort_polyT {α : Type} [Enc α] {l : α → List ℕ} (hl : PolyT l) :
    PolyT fun x => (l x).insertionSort (· ≤ ·) := by
  obtain ⟨s, hs, _, hls⟩ := PolyT.len_bound hl
  have h : PolyT fun x => (l x).reverse.foldl (fun c a => c.orderedInsert (· ≤ ·) a) [] := by
    refine PolyT.foldl_add (g := fun _ (c : List ℕ) (a : ℕ) => c.orderedInsert (· ≤ ·) a) (by fun_prop) (by fun_prop)
      ?_ ⟨fun n => s n + 2, hs.add (PB.const 2), ?_⟩
    · exact PolyT.comp (g := fun p : α × List ℕ × ℕ => (p.2.1, p.2.2)) KMCP_oi_polyT (by fun_prop)
    intro x c e he
    rw [List.mem_reverse] at he
    have := (len_le_of_mem he).trans (hls x)
    rw [KMCP_len_oi, len_cons]
    dsimp only
    omega
  exact h.congr fun x => (KMCP_isort_eq _).symm

/-- The listed elements `< u`, increasing, once each. -/
private def KMCP_srt (u : ℕ) (L : List (List ℕ)) : List ℕ :=
  ((L.flatten.filter fun x => decide (x < u)).dedup).insertionSort (· ≤ ·)

private theorem KMCP_mem_srt {u : ℕ} {L : List (List ℕ)} {x : ℕ} :
    x ∈ KMCP_srt u L ↔ x ∈ L.flatten ∧ x < u := by
  unfold KMCP_srt
  rw [(List.perm_insertionSort _ _).mem_iff, List.mem_dedup, List.mem_filter]
  simp

private theorem KMCP_srt_pw (u : ℕ) (L : List (List ℕ)) :
    (KMCP_srt u L).Pairwise (· < ·) := by
  have h1 := List.pairwise_insertionSort (· ≤ ·)
    ((L.flatten.filter fun x => decide (x < u)).dedup)
  have h2 : (KMCP_srt u L).Nodup :=
    (List.perm_insertionSort _ _).nodup_iff.2 (List.nodup_dedup _)
  exact (h1.and h2).imp fun h => lt_of_le_of_ne h.1 h.2

private theorem KMCP_range_filter {u : ℕ} {L : List (List ℕ)} {p : ℕ → Bool}
    (h : ∀ x < u, p x = true → x ∈ L.flatten) :
    (List.range u).filter p = (KMCP_srt u L).filter p := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) (List.pairwise_lt_range.filter _)
    ((KMCP_srt_pw u L).filter _) fun x => ?_
  simp only [List.mem_filter, List.mem_range, KMCP_mem_srt]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h x h1 h2, h1⟩, h2⟩
  · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩

private theorem KMCP_memL_cons {L : List (List ℕ)} {x : ℕ} {F : List ℕ}
    (h : memL L (x :: F) = true) : x ∈ L.flatten := by
  unfold memL at h
  obtain ⟨T, hT, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  exact List.mem_flatten.2 ⟨T, hT, h.2 x (by simp)⟩

private theorem KMCP_activeL_eq (u : ℕ) (L : List (List ℕ)) (F R : List ℕ) :
    activeL u L F R = (KMCP_srt u L).filter
      (fun x => !F.contains x && !R.contains x && memL L (x :: F)) := by
  unfold activeL
  refine KMCP_range_filter fun x _ hx => ?_
  simp only [Bool.and_eq_true] at hx
  exact KMCP_memL_cons hx.2

private theorem KMCP_chooseL_eq (u : ℕ) (L : List (List ℕ)) (F R : List ℕ) :
    chooseL u L F R = (KMCP_srt u L).find? (fun v => (activeL u L F R).contains v &&
      (activeL u L F R).all fun x => decide (degL L F R v ≤ degL L F R x)) := by
  unfold chooseL
  rw [← List.head?_filter, ← List.head?_filter]
  congr 1
  refine KMCP_range_filter fun x hu hx => ?_
  simp only [Bool.and_eq_true, List.contains_iff_mem] at hx
  have := hx.1
  rw [activeL, List.mem_filter] at this
  simp only [Bool.and_eq_true] at this
  exact KMCP_memL_cons this.2.2

private theorem KMCP_srt_polyT : PolyT fun p : ℕ × List (List ℕ) => KMCP_srt p.1 p.2 := by
  unfold KMCP_srt
  exact KMCP_isort_polyT (by fun_prop)

private theorem KMCP_memL_polyT : PolyT fun p : List (List ℕ) × List ℕ => memL p.1 p.2 := by
  unfold memL; fun_prop

private theorem KMCP_activeL_polyT :
    PolyT fun p : (ℕ × List (List ℕ)) × List ℕ × List ℕ => activeL p.1.1 p.1.2 p.2.1 p.2.2 := by
  have h1 := KMCP_srt_polyT
  have h2 := KMCP_memL_polyT
  refine (show PolyT fun p : (ℕ × List (List ℕ)) × List ℕ × List ℕ => (KMCP_srt p.1.1 p.1.2).filter
      (fun x => !p.2.1.contains x && !p.2.2.contains x && memL p.1.2 (x :: p.2.1)) by
    fun_prop).congr fun p => (KMCP_activeL_eq _ _ _ _).symm

private theorem KMCP_degL_polyT :
    PolyT fun p : (List (List ℕ) × List ℕ × List ℕ) × ℕ => degL p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  unfold degL; fun_prop

private theorem KMCP_chooseL_polyT :
    PolyT fun p : (ℕ × List (List ℕ)) × List ℕ × List ℕ => chooseL p.1.1 p.1.2 p.2.1 p.2.2 := by
  have h1 := KMCP_srt_polyT
  have h2 := KMCP_activeL_polyT
  have h3 := KMCP_degL_polyT
  have hd : PolyT fun q : (((ℕ × List (List ℕ)) × List ℕ × List ℕ) × ℕ) × ℕ =>
      decide (degL q.1.1.1.2 q.1.1.2.1 q.1.1.2.2 q.1.2 ≤ degL q.1.1.1.2 q.1.1.2.1 q.1.1.2.2 q.2) :=
    PolyT.decide_le
      (PolyT.comp (f := fun p : (List (List ℕ) × List ℕ × List ℕ) × ℕ => degL p.1.1 p.1.2.1 p.1.2.2 p.2)
        (g := fun q : (((ℕ × List (List ℕ)) × List ℕ × List ℕ) × ℕ) × ℕ =>
          ((q.1.1.1.2, q.1.1.2.1, q.1.1.2.2), q.1.2)) h3 (by fun_prop))
      (PolyT.comp (f := fun p : (List (List ℕ) × List ℕ × List ℕ) × ℕ => degL p.1.1 p.1.2.1 p.1.2.2 p.2)
        (g := fun q : (((ℕ × List (List ℕ)) × List ℕ × List ℕ) × ℕ) × ℕ =>
          ((q.1.1.1.2, q.1.1.2.1, q.1.1.2.2), q.2)) h3 (by fun_prop))
  have hA : PolyT fun q : ((ℕ × List (List ℕ)) × List ℕ × List ℕ) × ℕ =>
      activeL q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 :=
    PolyT.comp (f := fun p : (ℕ × List (List ℕ)) × List ℕ × List ℕ => activeL p.1.1 p.1.2 p.2.1 p.2.2)
      (g := fun q : ((ℕ × List (List ℕ)) × List ℕ × List ℕ) × ℕ => q.1) h2 (by fun_prop)
  have ha : PolyT fun q : ((ℕ × List (List ℕ)) × List ℕ × List ℕ) × ℕ =>
      (activeL q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2).all fun x =>
        decide (degL q.1.1.2 q.1.2.1 q.1.2.2 q.2 ≤ degL q.1.1.2 q.1.2.1 q.1.2.2 x) :=
    PolyT.all hd hA
  have hc : PolyT fun q : ((ℕ × List (List ℕ)) × List ℕ × List ℕ) × ℕ =>
      ((activeL q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2).contains q.2 &&
      (activeL q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2).all fun x =>
        decide (degL q.1.1.2 q.1.2.1 q.1.2.2 q.2 ≤ degL q.1.1.2 q.1.2.1 q.1.2.2 x)) :=
    PolyT.and' (PolyT.contains (by fun_prop) hA) ha
  exact (PolyT.find? hc (by fun_prop)).congr fun p => (KMCP_chooseL_eq _ _ _ _).symm

private abbrev KMCP_X : Type := ((ℕ × ℕ × ℕ) × List (List ℕ)) × List ℕ

private theorem KMCP_fgStepL_polyT :
    PolyT fun p : KMCP_X × (List ℕ × List ℕ) =>
      fgStepL p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2 p.1.2 p.2 := by
  have hA : PolyT fun p : KMCP_X × (List ℕ × List ℕ) => activeL p.1.1.1.1 p.1.1.2 p.2.1 p.2.2 :=
    PolyT.comp (f := fun p : (ℕ × List (List ℕ)) × List ℕ × List ℕ => activeL p.1.1 p.1.2 p.2.1 p.2.2)
      (g := fun p : KMCP_X × (List ℕ × List ℕ) => ((p.1.1.1.1, p.1.1.2), p.2.1, p.2.2))
      KMCP_activeL_polyT (by fun_prop)
  have hC : PolyT fun p : KMCP_X × (List ℕ × List ℕ) => chooseL p.1.1.1.1 p.1.1.2 p.2.1 p.2.2 :=
    PolyT.comp (f := fun p : (ℕ × List (List ℕ)) × List ℕ × List ℕ => chooseL p.1.1 p.1.2 p.2.1 p.2.2)
      (g := fun p : KMCP_X × (List ℕ × List ℕ) => ((p.1.1.1.1, p.1.1.2), p.2.1, p.2.2))
      KMCP_chooseL_polyT (by fun_prop)
  refine (show PolyT fun p : KMCP_X × (List ℕ × List ℕ) =>
      if p.1.1.1.2.1 * p.1.1.1.2.2 < (activeL p.1.1.1.1 p.1.1.2 p.2.1 p.2.2).length then
        (chooseL p.1.1.1.1 p.1.1.2 p.2.1 p.2.2).elim p.2 (fun v =>
          if p.1.2.contains v = true then (v :: p.2.1, p.2.2) else (p.2.1, v :: p.2.2))
      else p.2 by fun_prop).congr fun p => ?_
  unfold fgStepL
  split_ifs <;> [cases chooseL p.1.1.1.1 p.1.1.2 p.2.1 p.2.2 <;> rfl; rfl]

private theorem KMCP_chooseL_mem {u : ℕ} {L : List (List ℕ)} {F R : List ℕ} {v : ℕ}
    (h : chooseL u L F R = some v) : v < u ∧ v ∉ F ∧ v ∉ R ∧ v ∈ L.flatten := by
  unfold chooseL at h
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  simp only [Bool.and_eq_true, List.contains_iff_mem] at h2
  have h3 := h2.1
  rw [activeL, List.mem_filter] at h3
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h3
  refine ⟨List.mem_range.1 h1, ?_, ?_, KMCP_memL_cons h3.2.2⟩
  · intro hv; have := h3.2.1.1; simp [hv] at this
  · intro hv; have := h3.2.1.2; simp [hv] at this

private theorem KMCP_foldl_range {σ : Type} (f : σ → σ) (s : σ) (n : ℕ) :
    (List.range n).foldl (fun st _ => f st) s = f^[n] s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, Function.iterate_succ_apply']; rfl

private theorem KMCP_iter_stable {σ : Type} (f : σ → σ) (I : σ → Prop) (μ : σ → ℕ) (m : ℕ)
    (hμ : ∀ s, I s → μ s ≤ m) (hstep : ∀ s, I s → f s = s ∨ (I (f s) ∧ μ s < μ (f s)))
    (s0 : σ) (h0 : I s0) (n : ℕ) : f^[n] s0 = f^[min n m] s0 := by
  have hfix : ∃ j ≤ m, f (f^[j] s0) = f^[j] s0 := by
    by_contra hne
    push Not at hne
    have key : ∀ j ≤ m + 1, I (f^[j] s0) ∧ j ≤ μ (f^[j] s0) := by
      intro j
      induction j with
      | zero => intro _; exact ⟨h0, Nat.zero_le _⟩
      | succ j ih =>
        intro hj
        obtain ⟨hI, hle⟩ := ih (by omega)
        rcases hstep _ hI with h | ⟨h1, h2⟩
        · exact absurd h (hne j (by omega))
        · rw [Function.iterate_succ_apply']; exact ⟨h1, by omega⟩
    obtain ⟨hI, hle⟩ := key (m + 1) le_rfl
    have := hμ _ hI
    omega
  obtain ⟨j, hj, hf⟩ := hfix
  have hk : ∀ k, j ≤ k → f^[k] s0 = f^[j] s0 := by
    intro k hk
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_fixed hf]
  rcases le_total n m with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, hk n (by omega), hk m hj]

private theorem KMCP_fgStepL_inv (u ℓ d : ℕ) (L : List (List ℕ)) (S : List ℕ) (st : List ℕ × List ℕ)
    (hI : (st.1 ++ st.2).Nodup ∧ ∀ y ∈ st.1 ++ st.2, y ∈ L.flatten) :
    fgStepL u ℓ d L S st = st ∨ (((fgStepL u ℓ d L S st).1 ++ (fgStepL u ℓ d L S st).2).Nodup ∧
      (∀ y ∈ (fgStepL u ℓ d L S st).1 ++ (fgStepL u ℓ d L S st).2, y ∈ L.flatten)) ∧
      (st.1 ++ st.2).length < ((fgStepL u ℓ d L S st).1 ++ (fgStepL u ℓ d L S st).2).length := by
  unfold fgStepL
  split_ifs with h1
  · rcases hc : chooseL u L st.1 st.2 with _ | v
    · left; rfl
    · obtain ⟨-, hF, hR, hv⟩ := KMCP_chooseL_mem hc
      right
      dsimp only
      split_ifs with h2
      · refine ⟨⟨?_, ?_⟩, ?_⟩
        · simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or]
          exact ⟨⟨hF, hR⟩, hI.1⟩
        · intro y hy
          simp only [List.cons_append, List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact hv
          · exact hI.2 y hy
        · simp
      · refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [List.nodup_append_comm]
          simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or]
          exact ⟨⟨hR, hF⟩, List.nodup_append_comm.1 hI.1⟩
        · intro y hy
          simp only [List.mem_append, List.mem_cons] at hy
          rcases hy with hy | rfl | hy
          · exact hI.2 y (List.mem_append_left _ hy)
          · exact hv
          · exact hI.2 y (List.mem_append_right _ hy)
        · simp
  · left; rfl

private theorem KMCP_fgRunL_eq (u ℓ d : ℕ) (L : List (List ℕ)) (S : List ℕ) :
    fgRunL u ℓ d L S = (List.range (min u L.flatten.length)).foldl
      (fun st _ => fgStepL u ℓ d L S st) ([], []) := by
  unfold fgRunL
  rw [KMCP_foldl_range, KMCP_foldl_range]
  refine KMCP_iter_stable _ (fun st => (st.1 ++ st.2).Nodup ∧ ∀ y ∈ st.1 ++ st.2, y ∈ L.flatten)
    (fun st => (st.1 ++ st.2).length) _ (fun st hI => ?_) (KMCP_fgStepL_inv u ℓ d L S)
    ([], []) ⟨List.nodup_nil, by simp⟩ u
  exact (hI.1.subperm hI.2).length_le

private theorem KMCP_len_fgStepL (u ℓ d : ℕ) (L : List (List ℕ)) (S : List ℕ)
    (st : List ℕ × List ℕ) : len (fgStepL u ℓ d L S st) ≤ len st + (len u + 2) := by
  unfold fgStepL
  split_ifs with h1
  · rcases hc : chooseL u L st.1 st.2 with _ | v
    · dsimp only; omega
    · obtain ⟨hu, -⟩ := KMCP_chooseL_mem hc
      have := len_nat_mono hu.le
      dsimp only
      split_ifs
      · obtain ⟨F, R⟩ := st; simp only [len_pair, len_cons]; omega
      · obtain ⟨F, R⟩ := st; simp only [len_pair, len_cons]; omega
  · omega

private theorem KMCP_fgRunL_polyT :
    PolyT fun x : KMCP_X => fgRunL x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2 x.2 := by
  have hl : PolyT fun x : KMCP_X => List.range (min x.1.1.1 x.1.2.flatten.length) :=
    PolyT.range (PolyT.unary_min_length (by fun_prop) (by fun_prop))
  have hg : PolyT fun p : KMCP_X × (List ℕ × List ℕ) × ℕ =>
      fgStepL p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2 p.1.2 p.2.1 :=
    PolyT.comp (f := fun p : KMCP_X × (List ℕ × List ℕ) =>
      fgStepL p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2 p.1.2 p.2)
      (g := fun p : KMCP_X × (List ℕ × List ℕ) × ℕ => (p.1, p.2.1)) KMCP_fgStepL_polyT (by fun_prop)
  refine (PolyT.foldl_add (l := fun x : KMCP_X => List.range (min x.1.1.1 x.1.2.flatten.length))
    (a := fun _ => (([] : List ℕ), ([] : List ℕ)))
    (g := fun x st _ => fgStepL x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2 x.2 st) hl (by fun_prop) hg
    ⟨fun n => n + 2, PB.id'.add (PB.const 2), fun x c e _ => ?_⟩).congr fun x => ?_
  · obtain ⟨⟨⟨u, ℓ, d⟩, L⟩, S⟩ := x
    have h1 := KMCP_len_fgStepL u ℓ d L S c
    have h2 : len u ≤ len (((u, ℓ, d), L), S) := by simp only [len_pair]; omega
    dsimp only at h1 ⊢
    omega
  · exact (KMCP_fgRunL_eq _ _ _ _ _).symm

private theorem KMCP_contOfL_polyT :
    PolyT fun x : KMCP_X => contOfL x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2 x.2 := by
  have hR := KMCP_fgRunL_polyT
  have hA : PolyT fun x : KMCP_X => activeL x.1.1.1 x.1.2
      (fgRunL x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2 x.2).1 (fgRunL x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2 x.2).2 :=
    PolyT.comp (f := fun p : (ℕ × List (List ℕ)) × List ℕ × List ℕ => activeL p.1.1 p.1.2 p.2.1 p.2.2)
      (g := fun x : KMCP_X => ((x.1.1.1, x.1.2), (fgRunL x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2 x.2).1,
        (fgRunL x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2 x.2).2)) KMCP_activeL_polyT (by fun_prop)
  unfold contOfL
  exact PolyT.append (by fun_prop) hA

theorem contsL_polyT :
    PolyT fun q : (ℕ × ℕ × ℕ) × List (List ℕ) => contsL q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  have h := KMCP_contOfL_polyT
  unfold contsL
  exact PolyT.map (f := fun (q : (ℕ × ℕ × ℕ) × List (List ℕ)) X => contOfL q.1.1 q.1.2.1 q.1.2.2 q.2 X)
    h (by fun_prop)

end RingCSP.Cont
