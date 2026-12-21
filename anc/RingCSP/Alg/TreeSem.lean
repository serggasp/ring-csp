module

public import RingCSP.Alg.TreeDefs

@[expose] public section

namespace RingCSP.Alg.TreeSpec

variable {Node : Type} (T : TreeSpec Node)

private theorem TreeSem_foldl_lt (n : Node) (N : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x < N) :
    ∀ b, b < N → l.foldl (fun best k => if T.score n k < T.score n best then k else best) b < N := by
  induction l with
  | nil => intro b hb; simpa using hb
  | cons x l ih =>
    intro b hb
    simp only [List.foldl_cons]
    refine ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) _ ?_
    split_ifs
    · exact hl x (by simp)
    · exact hb

private theorem TreeSem_foldl_le (n : Node) (l : List ℕ) :
    ∀ b, (l.foldl (fun best k => if T.score n k < T.score n best then k else best) b
        |> T.score n) ≤ T.score n b ∧
      ∀ k ∈ l, (l.foldl (fun best k => if T.score n k < T.score n best then k else best) b
        |> T.score n) ≤ T.score n k := by
  induction l with
  | nil => intro b; simp
  | cons x l ih =>
    intro b
    simp only [List.foldl_cons]
    by_cases hx : T.score n x < T.score n b
    · obtain ⟨h1, h2⟩ := ih x
      rw [if_pos hx]
      refine ⟨le_trans h1 hx.le, ?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact h1
      · exact h2 k hk
    · rw [if_neg hx]
      obtain ⟨h1, h2⟩ := ih b
      refine ⟨h1, ?_⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact le_trans h1 (not_lt.mp hx)
      · exact h2 k hk

theorem argminIdx_lt (n : Node) (h : 0 < T.arity n) : T.argminIdx n < T.arity n := by
  unfold TreeSpec.argminIdx
  exact TreeSem_foldl_lt T n (T.arity n) (List.range (T.arity n))
    (fun x hx => by simpa using hx) 0 h

theorem argminIdx_le (n : Node) (k : ℕ) (hk : k < T.arity n) :
    T.score n (T.argminIdx n) ≤ T.score n k := by
  unfold TreeSpec.argminIdx
  exact (TreeSem_foldl_le T n (List.range (T.arity n)) 0).2 k (by simpa using hk)

private theorem TreeSem_unpack (n : Node) (h : T.HeightOK n) :
    (T.kind n ≠ Kind.leaf → 0 < T.height n ∧ ∀ k < T.arity n, T.height (T.child n k) < T.height n) ∧
      (T.kind n = Kind.choose → 0 < T.arity n) := by
  unfold TreeSpec.HeightOK at h
  exact h

private theorem TreeSem_valF_eq_mean {R : Type} [CommRing R] (mean : Node → R) (root : Node)
    (hrec : ∀ n, T.Reach root n → T.LocalRec mean n)
    (hh : ∀ n, T.Reach root n → T.HeightOK n) (f : ℕ) :
    ∀ n, T.Reach root n → T.height n ≤ f → T.valF f n = mean n := by
  induction f with
  | zero =>
    intro n hn hf
    have hleaf : T.kind n = Kind.leaf := by
      by_contra hne
      have := ((TreeSem_unpack T n (hh n hn)).1 hne).1
      omega
    have hrn := hrec n hn
    simp only [TreeSpec.LocalRec, hleaf] at hrn
    simp only [TreeSpec.valF, hleaf, if_true]
    exact hrn.symm
  | succ f ih =>
    intro n hn hf
    have hhn := TreeSem_unpack T n (hh n hn)
    have hrn := hrec n hn
    have hchild : T.kind n ≠ Kind.leaf → ∀ k < T.arity n,
        T.Reach root (T.child n k) ∧ T.height (T.child n k) ≤ f := by
      intro hnl k hk
      refine ⟨TreeSpec.Reach.step k hn hnl hk, ?_⟩
      have := (hhn.1 hnl).2 k hk
      omega
    rcases hkn : T.kind n with _ | _ | _ | _
    · -- sum
      have hnl : T.kind n ≠ Kind.leaf := by rw [hkn]; exact fun h => by cases h
      simp only [TreeSpec.LocalRec, hkn] at hrn
      simp only [TreeSpec.valF, hkn]
      rw [hrn]
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨h1, h2⟩ := hchild hnl k (Finset.mem_range.mp hk)
      exact ih _ h1 h2
    · -- prod
      have hnl : T.kind n ≠ Kind.leaf := by rw [hkn]; exact fun h => by cases h
      simp only [TreeSpec.LocalRec, hkn] at hrn
      simp only [TreeSpec.valF, hkn]
      rw [hrn]
      apply Finset.prod_congr rfl
      intro k hk
      obtain ⟨h1, h2⟩ := hchild hnl k (Finset.mem_range.mp hk)
      exact ih _ h1 h2
    · -- leaf
      simp only [TreeSpec.LocalRec, hkn] at hrn
      simp only [TreeSpec.valF, hkn]
      exact hrn.symm
    · -- choose
      have hnl : T.kind n ≠ Kind.leaf := by rw [hkn]; exact fun h => by cases h
      have hpos := hhn.2 hkn
      have hlt := T.argminIdx_lt n hpos
      simp only [TreeSpec.LocalRec, hkn] at hrn
      obtain ⟨h1, h2⟩ := hchild hnl _ hlt
      simp only [TreeSpec.valF, hkn]
      rw [ih _ h1 h2]
      exact hrn.2 _ hlt

/-- **Semantics lemma.** -/
theorem valF_eq_mean {R : Type} [CommRing R] (mean : Node → R) (root : Node)
    (hrec : ∀ n, T.Reach root n → T.LocalRec mean n)
    (hh : ∀ n, T.Reach root n → T.HeightOK n) :
    ∀ n, T.Reach root n → ∀ f, T.height n ≤ f → T.valF f n = mean n := by
  intro n hn f hf
  exact TreeSem_valF_eq_mean T mean root hrec hh f n hn hf

theorem valF_root_eq_mean {R : Type} [CommRing R] (mean : Node → R) (root : Node)
    (hrec : ∀ n, T.Reach root n → T.LocalRec mean n)
    (hh : ∀ n, T.Reach root n → T.HeightOK n) :
    T.valF (T.height root) root = mean root :=
  valF_eq_mean T mean root hrec hh root TreeSpec.Reach.refl (T.height root) (le_refl _)

private theorem TreeSem_tsize_succ (root : Node) (hh : ∀ n, T.Reach root n → T.HeightOK n)
    (f : ℕ) : ∀ n, T.Reach root n → T.height n ≤ f → T.tsize (f + 1) n = T.tsize f n := by
  induction f with
  | zero =>
    intro n hn hf
    have hleaf : T.kind n = Kind.leaf := by
      by_contra hne
      have := ((TreeSem_unpack T n (hh n hn)).1 hne).1
      omega
    simp [TreeSpec.tsize, hleaf]
  | succ f ih =>
    intro n hn hf
    have hhn := TreeSem_unpack T n (hh n hn)
    have hchild : T.kind n ≠ Kind.leaf → ∀ k < T.arity n,
        T.Reach root (T.child n k) ∧ T.height (T.child n k) ≤ f := by
      intro hnl k hk
      refine ⟨TreeSpec.Reach.step k hn hnl hk, ?_⟩
      have := (hhn.1 hnl).2 k hk
      omega
    rcases hkn : T.kind n with _ | _ | _ | _
    · -- sum
      have hnl : T.kind n ≠ Kind.leaf := by rw [hkn]; exact fun h => by cases h
      have e1 : T.tsize (f + 1 + 1) n = 1 + ∑ k ∈ Finset.range (T.arity n), T.tsize (f + 1) (T.child n k) := by
        simp only [TreeSpec.tsize, hkn]
      have e2 : T.tsize (f + 1) n = 1 + ∑ k ∈ Finset.range (T.arity n), T.tsize f (T.child n k) := by
        simp only [TreeSpec.tsize, hkn]
      rw [e1, e2]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨h1, h2⟩ := hchild hnl k (Finset.mem_range.mp hk)
      exact ih _ h1 h2
    · -- prod
      have hnl : T.kind n ≠ Kind.leaf := by rw [hkn]; exact fun h => by cases h
      have e1 : T.tsize (f + 1 + 1) n = 1 + ∑ k ∈ Finset.range (T.arity n), T.tsize (f + 1) (T.child n k) := by
        simp only [TreeSpec.tsize, hkn]
      have e2 : T.tsize (f + 1) n = 1 + ∑ k ∈ Finset.range (T.arity n), T.tsize f (T.child n k) := by
        simp only [TreeSpec.tsize, hkn]
      rw [e1, e2]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨h1, h2⟩ := hchild hnl k (Finset.mem_range.mp hk)
      exact ih _ h1 h2
    · -- leaf
      simp [TreeSpec.tsize, hkn]
    · -- choose
      have hnl : T.kind n ≠ Kind.leaf := by rw [hkn]; exact fun h => by cases h
      have hpos := hhn.2 hkn
      have hlt := T.argminIdx_lt n hpos
      obtain ⟨h1, h2⟩ := hchild hnl _ hlt
      have e1 : T.tsize (f + 1 + 1) n
          = T.arity n + 1 + T.tsize (f + 1) (T.child n (T.argminIdx n)) := by
        simp only [TreeSpec.tsize, hkn]
      have e2 : T.tsize (f + 1) n = T.arity n + 1 + T.tsize f (T.child n (T.argminIdx n)) := by
        simp only [TreeSpec.tsize, hkn]
      rw [e1, e2, ih _ h1 h2]

theorem tsize_stable (root : Node) (hh : ∀ n, T.Reach root n → T.HeightOK n) :
    ∀ n, T.Reach root n → ∀ f, T.height n ≤ f → T.tsize f n = T.tsize (T.height n) n := by
  intro n hn f hf
  induction f, hf using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [TreeSem_tsize_succ T root hh m n hn hm]
    exact ih

theorem one_le_tsize (f : ℕ) (n : Node) : 1 ≤ T.tsize f n := by
  cases f with
  | zero => simp [TreeSpec.tsize]
  | succ f =>
    simp only [TreeSpec.tsize]
    split <;> omega

theorem tsize_leaf (f : ℕ) (n : Node) (h : T.kind n = Kind.leaf) : T.tsize f n = 1 := by
  cases f with
  | zero => rfl
  | succ f => simp [TreeSpec.tsize, h]

theorem tsize_sum_le (f : ℕ) (n : Node) (h : T.kind n = Kind.sum ∨ T.kind n = Kind.prod)
    (t : ℕ) (ht : ∀ k < T.arity n, T.tsize f (T.child n k) ≤ t) :
    T.tsize (f + 1) n ≤ 1 + T.arity n * t := by
  have hsum : ∑ k ∈ Finset.range (T.arity n), T.tsize f (T.child n k) ≤ T.arity n * t := by
    calc ∑ k ∈ Finset.range (T.arity n), T.tsize f (T.child n k)
        ≤ ∑ _k ∈ Finset.range (T.arity n), t :=
          Finset.sum_le_sum (fun k hk => ht k (Finset.mem_range.mp hk))
      _ = T.arity n * t := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rcases h with h | h <;> simp only [TreeSpec.tsize, h] <;> exact Nat.add_le_add_left hsum 1

theorem tsize_choose_le (f : ℕ) (n : Node) (h : T.kind n = Kind.choose) (hpos : 0 < T.arity n)
    (t : ℕ) (ht : ∀ k < T.arity n, T.tsize f (T.child n k) ≤ t) :
    T.tsize (f + 1) n ≤ T.arity n + 1 + t := by
  have hlt := T.argminIdx_lt n hpos
  simp only [TreeSpec.tsize, h]
  have := ht _ hlt
  omega

end RingCSP.Alg.TreeSpec
