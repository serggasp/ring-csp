module

public import RingCSP.Alg.EvalDefs
public import RingCSP.Alg.TreeSem

@[expose] public section

namespace RingCSP.Alg.TreeSpec

open Groundwork

variable {Node : Type} (T : TreeSpec Node)

private theorem EvalStep_comp {α : Type} (f : α → α) (P : α → Prop) {x y z : α} {t1 t2 : ℕ}
    (h1 : f^[t1] x = y) (p1 : ∀ i < t1, P (f^[i] x))
    (h2 : f^[t2] y = z) (p2 : ∀ i < t2, P (f^[i] y)) :
    f^[t1 + t2] x = z ∧ ∀ i < t1 + t2, P (f^[i] x) := by
  refine ⟨?_, ?_⟩
  · rw [add_comm, Function.iterate_add_apply, h1, h2]
  · intro i hi
    by_cases hit : i < t1
    · exact p1 i hit
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + t1 := ⟨i - t1, by omega⟩
      rw [Function.iterate_add_apply, h1]
      exact p2 j (by omega)

private theorem EvalStep_one {α : Type} (f : α → α) (P : α → Prop) {x y : α}
    (h : f x = y) (p : P x) : f^[1] x = y ∧ ∀ i < 1, P (f^[i] x) := by
  refine ⟨h, ?_⟩
  intro i hi
  obtain rfl : i = 0 := by omega
  exact p

private theorem EvalStep_unpack (n : Node) (h : T.HeightOK n) :
    (T.kind n ≠ Kind.leaf → 0 < T.height n ∧ ∀ k < T.arity n, T.height (T.child n k) < T.height n) ∧
      (T.kind n = Kind.choose → 0 < T.arity n) := by
  unfold TreeSpec.HeightOK at h
  exact h

private theorem EvalStep_valF_succ {R : Type} [CommRing R] (root : Node)
    (hh : ∀ n, T.Reach root n → T.HeightOK n)
    (f : ℕ) : ∀ n, T.Reach root n → T.height n ≤ f → (T.valF (f + 1) n : R) = T.valF f n := by
  induction f with
  | zero =>
    intro n hn hf
    have hleaf : T.kind n = Kind.leaf := by
      by_contra hne
      have := ((EvalStep_unpack T n (hh n hn)).1 hne).1
      omega
    simp [TreeSpec.valF, hleaf]
  | succ f ih =>
    intro n hn hf
    have hhn := EvalStep_unpack T n (hh n hn)
    have hchild : T.kind n ≠ Kind.leaf → ∀ k < T.arity n,
        T.Reach root (T.child n k) ∧ T.height (T.child n k) ≤ f := by
      intro hnl k hk
      refine ⟨TreeSpec.Reach.step k hn hnl hk, ?_⟩
      have := (hhn.1 hnl).2 k hk
      omega
    rcases hkn : T.kind n with _ | _ | _ | _
    · have hnl : T.kind n ≠ Kind.leaf := by rw [hkn]; exact fun h => by cases h
      simp only [TreeSpec.valF, hkn]
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨h1, h2⟩ := hchild hnl k (Finset.mem_range.mp hk)
      exact ih _ h1 h2
    · have hnl : T.kind n ≠ Kind.leaf := by rw [hkn]; exact fun h => by cases h
      simp only [TreeSpec.valF, hkn]
      apply Finset.prod_congr rfl
      intro k hk
      obtain ⟨h1, h2⟩ := hchild hnl k (Finset.mem_range.mp hk)
      exact ih _ h1 h2
    · simp [TreeSpec.valF, hkn]
    · have hnl : T.kind n ≠ Kind.leaf := by rw [hkn]; exact fun h => by cases h
      have hpos := hhn.2 hkn
      have hlt := T.argminIdx_lt n hpos
      obtain ⟨h1, h2⟩ := hchild hnl _ hlt
      simp only [TreeSpec.valF, hkn]
      exact ih _ h1 h2

private theorem EvalStep_valF_stable {R : Type} [CommRing R] (root : Node)
    (hh : ∀ n, T.Reach root n → T.HeightOK n) :
    ∀ n, T.Reach root n → ∀ f, T.height n ≤ f → (T.valF f n : R) = T.valF (T.height n) n := by
  intro n hn f hf
  induction f, hf using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [EvalStep_valF_succ T root hh m n hn hm]
    exact ih

private def EvalStep_Good (M : ℕ) (m : Node) : Prop :=
  ∀ rest : List (EvFrame Node), ∃ t, t + 1 ≤ 2 * T.tsize (T.height m) m ∧
    (T.evStep M)^[t] (.inl (T.frame0 M m :: rest)) =
      T.deliver M ((T.valF (T.height m) m : ZMod M).val) rest ∧
    ∀ i < t, ∃ l : List (EvFrame Node), l ≠ [] ∧
      (T.evStep M)^[i] (.inl (T.frame0 M m :: rest)) = .inl (l ++ rest)

/-- Run a child on top of the frame `fr`. -/
private theorem EvalStep_child (M : ℕ) (c : Node) (hc : EvalStep_Good T M c)
    (fr : EvFrame Node) (rest : List (EvFrame Node)) :
    ∃ t, t + 1 ≤ 2 * T.tsize (T.height c) c ∧
      (T.evStep M)^[t] (.inl (T.frame0 M c :: fr :: rest)) =
        .inl (T.absorb M fr ((T.valF (T.height c) c : ZMod M).val) :: rest) ∧
      ∀ i < t, ∃ l : List (EvFrame Node), l ≠ [] ∧
        (T.evStep M)^[i] (.inl (T.frame0 M c :: fr :: rest)) = .inl (l ++ rest) := by
  obtain ⟨t, ht, e, p⟩ := hc (fr :: rest)
  refine ⟨t, ht, e, ?_⟩
  intro i hi
  obtain ⟨l, hl, he⟩ := p i hi
  exact ⟨l ++ [fr], by simp, by rw [he]; simp⟩

private theorem EvalStep_sum_loop (M : ℕ) [NeZero M] (n : Node) (hk : T.kind n = Kind.sum)
    (hg : ∀ k < T.arity n, EvalStep_Good T M (T.child n k)) (rest : List (EvFrame Node)) :
    ∀ k ≤ T.arity n, ∃ t, t ≤ 2 * ∑ j ∈ Finset.range k, T.tsize (T.height (T.child n j)) (T.child n j) ∧
      (T.evStep M)^[t] (.inl (T.frame0 M n :: rest)) =
        .inl ((n, k, (∑ j ∈ Finset.range k,
          (T.valF (T.height (T.child n j)) (T.child n j) : ZMod M)).val, 0) :: rest) ∧
      ∀ i < t, ∃ l : List (EvFrame Node), l ≠ [] ∧
        (T.evStep M)^[i] (.inl (T.frame0 M n :: rest)) = .inl (l ++ rest) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨0, by simp, ?_, by simp⟩
    simp [TreeSpec.frame0, TreeSpec.acc0, hk]
  | succ k ih =>
    intro hka
    obtain ⟨t1, ht1, e1, p1⟩ := ih (by omega)
    set acc := (∑ j ∈ Finset.range k,
          (T.valF (T.height (T.child n j)) (T.child n j) : ZMod M)).val with hacc
    have hstep : T.evStep M (.inl ((n, k, acc, 0) :: rest)) =
        .inl (T.frame0 M (T.child n k) :: (n, k, acc, 0) :: rest) := by
      simp [TreeSpec.evStep, hk, show k < T.arity n by omega]
    obtain ⟨s1, f1⟩ := EvalStep_one (T.evStep M)
      (fun s => ∃ l : List (EvFrame Node), l ≠ [] ∧ s = .inl (l ++ rest)) hstep
      ⟨[(n, k, acc, 0)], by simp, by simp⟩
    obtain ⟨t2, ht2, e2, p2⟩ := EvalStep_child T M (T.child n k) (hg k (by omega)) (n, k, acc, 0) rest
    obtain ⟨c1, q1⟩ := EvalStep_comp (T.evStep M) (fun s => ∃ l : List (EvFrame Node), l ≠ [] ∧ s = .inl (l ++ rest)) e1 p1 s1 f1
    obtain ⟨c2, q2⟩ := EvalStep_comp (T.evStep M) (fun s => ∃ l : List (EvFrame Node), l ≠ [] ∧ s = .inl (l ++ rest)) c1 q1 e2 p2
    refine ⟨t1 + 1 + t2, ?_, ?_, q2⟩
    · rw [Finset.sum_range_succ]; omega
    · rw [c2]
      simp only [TreeSpec.absorb, hk, Finset.sum_range_succ, ZMod.val_add, hacc]

private theorem EvalStep_prod_loop (M : ℕ) [NeZero M] (n : Node) (hk : T.kind n = Kind.prod)
    (hg : ∀ k < T.arity n, EvalStep_Good T M (T.child n k)) (rest : List (EvFrame Node)) :
    ∀ k ≤ T.arity n, ∃ t, t ≤ 2 * ∑ j ∈ Finset.range k, T.tsize (T.height (T.child n j)) (T.child n j) ∧
      (T.evStep M)^[t] (.inl (T.frame0 M n :: rest)) =
        .inl ((n, k, (∏ j ∈ Finset.range k,
          (T.valF (T.height (T.child n j)) (T.child n j) : ZMod M)).val, 0) :: rest) ∧
      ∀ i < t, ∃ l : List (EvFrame Node), l ≠ [] ∧
        (T.evStep M)^[i] (.inl (T.frame0 M n :: rest)) = .inl (l ++ rest) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨0, by simp, ?_, by simp⟩
    simp [TreeSpec.frame0, TreeSpec.acc0, hk, ZMod.val_one_eq_one_mod]
  | succ k ih =>
    intro hka
    obtain ⟨t1, ht1, e1, p1⟩ := ih (by omega)
    set acc := (∏ j ∈ Finset.range k,
          (T.valF (T.height (T.child n j)) (T.child n j) : ZMod M)).val with hacc
    have hstep : T.evStep M (.inl ((n, k, acc, 0) :: rest)) =
        .inl (T.frame0 M (T.child n k) :: (n, k, acc, 0) :: rest) := by
      simp [TreeSpec.evStep, hk, show k < T.arity n by omega]
    obtain ⟨s1, f1⟩ := EvalStep_one (T.evStep M)
      (fun s => ∃ l : List (EvFrame Node), l ≠ [] ∧ s = .inl (l ++ rest)) hstep
      ⟨[(n, k, acc, 0)], by simp, by simp⟩
    obtain ⟨t2, ht2, e2, p2⟩ := EvalStep_child T M (T.child n k) (hg k (by omega)) (n, k, acc, 0) rest
    obtain ⟨c1, q1⟩ := EvalStep_comp (T.evStep M) (fun s => ∃ l : List (EvFrame Node), l ≠ [] ∧ s = .inl (l ++ rest)) e1 p1 s1 f1
    obtain ⟨c2, q2⟩ := EvalStep_comp (T.evStep M) (fun s => ∃ l : List (EvFrame Node), l ≠ [] ∧ s = .inl (l ++ rest)) c1 q1 e2 p2
    refine ⟨t1 + 1 + t2, ?_, ?_, q2⟩
    · rw [Finset.sum_range_succ]; omega
    · rw [c2]
      simp only [TreeSpec.absorb, hk, Finset.prod_range_succ, ZMod.val_mul, hacc]

private theorem EvalStep_scan (M : ℕ) (n : Node) (hk : T.kind n = Kind.choose)
    (rest : List (EvFrame Node)) :
    ∀ k ≤ T.arity n, (T.evStep M)^[k] (.inl (T.frame0 M n :: rest)) =
        .inl ((n, k, T.acc0 M n, (List.range k).foldl
          (fun best k => if T.score n k < T.score n best then k else best) 0) :: rest) ∧
      ∀ i < k, ∃ l : List (EvFrame Node), l ≠ [] ∧
        (T.evStep M)^[i] (.inl (T.frame0 M n :: rest)) = .inl (l ++ rest) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨?_, by simp⟩
    simp [TreeSpec.frame0]
  | succ k ih =>
    intro hka
    obtain ⟨e1, p1⟩ := ih (by omega)
    have hstep : T.evStep M (.inl ((n, k, T.acc0 M n, (List.range k).foldl
          (fun best k => if T.score n k < T.score n best then k else best) 0) :: rest)) =
        .inl ((n, k + 1, T.acc0 M n, (List.range (k + 1)).foldl
          (fun best k => if T.score n k < T.score n best then k else best) 0) :: rest) := by
      simp [TreeSpec.evStep, hk, show k < T.arity n by omega, List.range_succ, List.foldl_append]
    obtain ⟨s1, f1⟩ := EvalStep_one (T.evStep M)
      (fun s => ∃ l : List (EvFrame Node), l ≠ [] ∧ s = .inl (l ++ rest)) hstep
      ⟨[_], by simp, rfl⟩
    exact EvalStep_comp (T.evStep M) (fun s => ∃ l : List (EvFrame Node), l ≠ [] ∧ s = .inl (l ++ rest)) e1 p1 s1 f1

private theorem EvalStep_node (M : ℕ) [NeZero M] (root n : Node)
    (hh : ∀ m, T.Reach root m → T.HeightOK m) (hn : T.Reach root n)
    (hg : T.kind n ≠ Kind.leaf → ∀ k < T.arity n, EvalStep_Good T M (T.child n k)) :
    EvalStep_Good T M n := by
  intro rest
  have hhn := EvalStep_unpack T n (hh n hn)
  have hnl_facts : T.kind n ≠ Kind.leaf → ∃ h', T.height n = h' + 1 ∧
      ∀ k < T.arity n, T.Reach root (T.child n k) ∧ T.height (T.child n k) ≤ h' := by
    intro hnl
    obtain ⟨hpos, hlt⟩ := hhn.1 hnl
    refine ⟨T.height n - 1, by omega, fun k hk => ⟨TreeSpec.Reach.step k hn hnl hk, ?_⟩⟩
    have := hlt k hk
    omega
  rcases hkn : T.kind n with _ | _ | _ | _
  · -- sum
    have hnl : T.kind n ≠ Kind.leaf := by rw [hkn]; exact fun h => by cases h
    obtain ⟨h', hH, hc⟩ := hnl_facts hnl
    obtain ⟨t1, ht1, e1, p1⟩ := EvalStep_sum_loop T M n hkn (hg hnl) rest (T.arity n) le_rfl
    have hstep : ∀ acc : ℕ, T.evStep M (.inl ((n, T.arity n, acc, 0) :: rest)) =
        T.deliver M acc rest := by
      intro acc
      simp [TreeSpec.evStep, hkn]
    obtain ⟨s1, f1⟩ := EvalStep_one (T.evStep M)
      (fun s => ∃ l : List (EvFrame Node), l ≠ [] ∧ s = .inl (l ++ rest)) (hstep _)
      ⟨[_], by simp, rfl⟩
    obtain ⟨c1, q1⟩ := EvalStep_comp (T.evStep M)
      (fun s => ∃ l : List (EvFrame Node), l ≠ [] ∧ s = .inl (l ++ rest)) e1 p1 s1 f1
    have hts : T.tsize (T.height n) n = 1 + ∑ k ∈ Finset.range (T.arity n),
        T.tsize (T.height (T.child n k)) (T.child n k) := by
      rw [hH]
      simp only [TreeSpec.tsize, hkn]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨a, b⟩ := hc k (Finset.mem_range.mp hk)
      exact T.tsize_stable root hh _ a _ b
    have hval : (T.valF (T.height n) n : ZMod M) = ∑ k ∈ Finset.range (T.arity n),
        (T.valF (T.height (T.child n k)) (T.child n k) : ZMod M) := by
      rw [hH]
      simp only [TreeSpec.valF, hkn]
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨a, b⟩ := hc k (Finset.mem_range.mp hk)
      exact EvalStep_valF_stable T root hh _ a _ b
    refine ⟨t1 + 1, ?_, ?_, q1⟩
    · rw [hts]; omega
    · rw [c1, hval]
  · -- prod
    have hnl : T.kind n ≠ Kind.leaf := by rw [hkn]; exact fun h => by cases h
    obtain ⟨h', hH, hc⟩ := hnl_facts hnl
    obtain ⟨t1, ht1, e1, p1⟩ := EvalStep_prod_loop T M n hkn (hg hnl) rest (T.arity n) le_rfl
    have hstep : ∀ acc : ℕ, T.evStep M (.inl ((n, T.arity n, acc, 0) :: rest)) =
        T.deliver M acc rest := by
      intro acc
      simp [TreeSpec.evStep, hkn]
    obtain ⟨s1, f1⟩ := EvalStep_one (T.evStep M)
      (fun s => ∃ l : List (EvFrame Node), l ≠ [] ∧ s = .inl (l ++ rest)) (hstep _)
      ⟨[_], by simp, rfl⟩
    obtain ⟨c1, q1⟩ := EvalStep_comp (T.evStep M)
      (fun s => ∃ l : List (EvFrame Node), l ≠ [] ∧ s = .inl (l ++ rest)) e1 p1 s1 f1
    have hts : T.tsize (T.height n) n = 1 + ∑ k ∈ Finset.range (T.arity n),
        T.tsize (T.height (T.child n k)) (T.child n k) := by
      rw [hH]
      simp only [TreeSpec.tsize, hkn]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨a, b⟩ := hc k (Finset.mem_range.mp hk)
      exact T.tsize_stable root hh _ a _ b
    have hval : (T.valF (T.height n) n : ZMod M) = ∏ k ∈ Finset.range (T.arity n),
        (T.valF (T.height (T.child n k)) (T.child n k) : ZMod M) := by
      rw [hH]
      simp only [TreeSpec.valF, hkn]
      apply Finset.prod_congr rfl
      intro k hk
      obtain ⟨a, b⟩ := hc k (Finset.mem_range.mp hk)
      exact EvalStep_valF_stable T root hh _ a _ b
    refine ⟨t1 + 1, ?_, ?_, q1⟩
    · rw [hts]; omega
    · rw [c1, hval]
  · -- leaf
    have hstep : T.evStep M (.inl (T.frame0 M n :: rest)) = T.deliver M (T.leafMod M n) rest := by
      simp [TreeSpec.evStep, TreeSpec.frame0, hkn]
    obtain ⟨s1, f1⟩ := EvalStep_one (T.evStep M)
      (fun s => ∃ l : List (EvFrame Node), l ≠ [] ∧ s = .inl (l ++ rest)) hstep
      ⟨[_], by simp, rfl⟩
    have hval : ∀ f, (T.valF f n : ZMod M) = (T.leaf n : ZMod M) := by
      intro f
      cases f <;> simp [TreeSpec.valF, hkn]
    have hmod : T.leafMod M n = ((T.leaf n : ZMod M)).val := by
      have h1 := ZMod.val_intCast (n := M) (T.leaf n)
      unfold TreeSpec.leafMod
      rw [← h1]
      omega
    refine ⟨1, ?_, ?_, f1⟩
    · rw [T.tsize_leaf _ _ hkn]
    · rw [s1, hval, hmod]
  · -- choose
    have hnl : T.kind n ≠ Kind.leaf := by rw [hkn]; exact fun h => by cases h
    obtain ⟨h', hH, hc⟩ := hnl_facts hnl
    have hpos := hhn.2 hkn
    have hlt := T.argminIdx_lt n hpos
    obtain ⟨e1, p1⟩ := EvalStep_scan T M n hkn rest (T.arity n) le_rfl
    have e1' : (T.evStep M)^[T.arity n] (.inl (T.frame0 M n :: rest)) =
        .inl ((n, T.arity n, T.acc0 M n, T.argminIdx n) :: rest) := e1
    have hpush : T.evStep M (.inl ((n, T.arity n, T.acc0 M n, T.argminIdx n) :: rest)) =
        .inl (T.frame0 M (T.child n (T.argminIdx n)) ::
          (n, T.arity n, T.acc0 M n, T.argminIdx n) :: rest) := by
      simp [TreeSpec.evStep, hkn]
    obtain ⟨s1, f1⟩ := EvalStep_one (T.evStep M)
      (fun s => ∃ l : List (EvFrame Node), l ≠ [] ∧ s = .inl (l ++ rest)) hpush
      ⟨[_], by simp, rfl⟩
    obtain ⟨t2, ht2, e2, p2⟩ := EvalStep_child T M (T.child n (T.argminIdx n))
      (hg hnl _ hlt) (n, T.arity n, T.acc0 M n, T.argminIdx n) rest
    have hpop : ∀ v : ℕ, T.evStep M (.inl (T.absorb M (n, T.arity n, T.acc0 M n, T.argminIdx n) v
        :: rest)) = T.deliver M v rest := by
      intro v
      simp [TreeSpec.evStep, TreeSpec.absorb, hkn]
    obtain ⟨s3, f3⟩ := EvalStep_one (T.evStep M)
      (fun s => ∃ l : List (EvFrame Node), l ≠ [] ∧ s = .inl (l ++ rest)) (hpop _)
      ⟨[_], by simp, rfl⟩
    obtain ⟨c1, q1⟩ := EvalStep_comp (T.evStep M)
      (fun s => ∃ l : List (EvFrame Node), l ≠ [] ∧ s = .inl (l ++ rest)) e1' p1 s1 f1
    obtain ⟨c2, q2⟩ := EvalStep_comp (T.evStep M)
      (fun s => ∃ l : List (EvFrame Node), l ≠ [] ∧ s = .inl (l ++ rest)) c1 q1 e2 p2
    obtain ⟨c3, q3⟩ := EvalStep_comp (T.evStep M)
      (fun s => ∃ l : List (EvFrame Node), l ≠ [] ∧ s = .inl (l ++ rest)) c2 q2 s3 f3
    obtain ⟨a, b⟩ := hc _ hlt
    have hts : T.tsize (T.height n) n = T.arity n + 1 +
        T.tsize (T.height (T.child n (T.argminIdx n))) (T.child n (T.argminIdx n)) := by
      rw [hH]
      simp only [TreeSpec.tsize, hkn]
      rw [T.tsize_stable root hh _ a _ b]
    have hval : (T.valF (T.height n) n : ZMod M) =
        (T.valF (T.height (T.child n (T.argminIdx n))) (T.child n (T.argminIdx n)) : ZMod M) := by
      rw [hH]
      simp only [TreeSpec.valF, hkn]
      exact EvalStep_valF_stable T root hh _ a _ b
    refine ⟨T.arity n + 1 + t2 + 1, ?_, ?_, q3⟩
    · rw [hts]; omega
    · rw [c3, hval]

private theorem EvalStep_good_all (M : ℕ) [NeZero M] (root : Node)
    (hh : ∀ m, T.Reach root m → T.HeightOK m) :
    ∀ h, ∀ n, T.Reach root n → T.height n = h → EvalStep_Good T M n := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro n hn hH
    apply EvalStep_node T M root n hh hn
    intro hnl k hk
    have := ((EvalStep_unpack T n (hh n hn)).1 hnl).2 k hk
    exact ih _ (by omega) _ (TreeSpec.Reach.step k hn hnl hk) rfl

private theorem EvalStep_reaches {α β : Type} (Mc : Stepped α β) (S : ℕ) (b : β) :
    ∀ t (x : Mc.σ) t', t ≤ t' → (∀ i < t, Mc.out (Mc.step^[i] x) = none) →
      Mc.out (Mc.step^[t] x) = some b → (∀ i, size (Mc.step^[i] x) ≤ S) → Mc.Reaches S b x t' := by
  intro t
  induction t with
  | zero =>
    intro x t' _ _ ho hs
    exact Stepped.Reaches.halt ho (hs 0)
  | succ t ih =>
    intro x t' ht hn ho hs
    obtain ⟨t'', rfl⟩ : ∃ t'', t' = t'' + 1 := ⟨t' - 1, by omega⟩
    refine Stepped.Reaches.step (hn 0 (by omega)) (hs 0) ?_
    refine ih _ _ (by omega) (fun i hi => ?_) ?_ (fun i => ?_)
    · have := hn (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this
    · rwa [Function.iterate_succ_apply] at ho
    · have := hs (i + 1)
      rwa [Function.iterate_succ_apply] at this

private theorem EvalStep_iter (M : ℕ) (g : EvState Node → EvState Node)
    (hg : ∀ p, g p = (p.1, T.evStep p.1 p.2)) (x : EvRun Node) :
    ∀ i, g^[i] (M, x) = (M, (T.evStep M)^[i] x) := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hg]

/-- **Big-step lemma.** -/
theorem evStep_big (M : ℕ) [NeZero M] (n : Node) (hh : ∀ m, T.Reach n m → T.HeightOK m)
    (rest : List (EvFrame Node)) :
    ∃ t ≤ 2 * T.tsize (T.height n) n,
      (T.evStep M)^[t] (.inl (T.frame0 M n :: rest)) =
        T.deliver M ((T.valF (T.height n) n : ZMod M).val) rest ∧
      ∀ i < t, ∃ l : List (EvFrame Node), l ≠ [] ∧
        (T.evStep M)^[i] (.inl (T.frame0 M n :: rest)) = .inl (l ++ rest) := by
  obtain ⟨t, ht, e, p⟩ := EvalStep_good_all T M n hh _ n TreeSpec.Reach.refl rfl rest
  exact ⟨t, by omega, e, p⟩

/-- The evaluator runs to the value of the root within `2·tsize` steps. -/
theorem evalM_runs [HasSize Node] (M : ℕ) [NeZero M] (root : Node)
    (hh : ∀ m, T.Reach root m → T.HeightOK m) (S : ℕ)
    (hS : ∀ i, size ((T.evalM).step^[i] ((T.evalM).init (M, root))) ≤ S) :
    (T.evalM).Runs (M, root) (2 * T.tsize (T.height root) root) S
      ((T.valF (T.height root) root : ZMod M).val) := by
  obtain ⟨t, ht, e, p⟩ := EvalStep_good_all T M root hh _ root TreeSpec.Reach.refl rfl []
  unfold Stepped.Runs
  have hinit : (T.evalM).init (M, root) = ((M, .inl [T.frame0 M root]) : EvState Node) := rfl
  rw [hinit] at hS ⊢
  refine EvalStep_reaches T.evalM S _ t _ _ (by omega) (fun i hi => ?_) ?_ hS
  · obtain ⟨l, _, hl⟩ := p i hi
    erw [EvalStep_iter T M (T.evalM).step (fun _ => rfl)]
    simp only [List.append_nil] at hl
    rw [hl]
    rfl
  · erw [EvalStep_iter T M (T.evalM).step (fun _ => rfl)]
    rw [e]
    rfl

end RingCSP.Alg.TreeSpec
