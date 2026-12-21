module

public import RingCSP.Unif.UDefs

@[expose] public section

namespace RingCSP.Unif.UTree

private theorem USem_const_pos {O : Type} (z : ℤ) : 1 ≤ (emitConst (O := O) z 0).length := by
  unfold emitConst emitNat
  split_ifs <;> simp

variable {Node O : Type} (T : UTree Node O)

private theorem USem_unpack (n : Node) (h : T.HeightOK n) :
    (¬ T.IsLeaf n → 0 < T.height n ∧ ∀ k < T.arity n, T.height (T.child n k) < T.height n) ∧
      (T.kind n = UKind.choose → 0 < T.arity n) :=
  h

private theorem USem_foldl_lt (n : Node) (N : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x < N) :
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

private theorem USem_foldl_le (n : Node) (l : List ℕ) :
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

/-- **E06.** The scan returns a child. -/
theorem argminIdx_lt (n : Node) (h : 0 < T.arity n) : T.argminIdx n < T.arity n := by
  unfold UTree.argminIdx
  exact USem_foldl_lt T n (T.arity n) (List.range (T.arity n))
    (fun x hx => by simpa using hx) 0 h

/-- **E06.** The scan returns a child of least score. -/
theorem argminIdx_le (n : Node) (k : ℕ) (hk : k < T.arity n) :
    T.score n (T.argminIdx n) ≤ T.score n k := by
  unfold UTree.argminIdx
  exact (USem_foldl_le T n (List.range (T.arity n)) 0).2 k (by simpa using hk)

private theorem USem_valU_aux {R : Type} [CommRing R] (env : O → R) (mean : Node → R)
    (root : Node)
    (hrec : ∀ n, T.Reach root n → T.LocalRec env mean n)
    (hh : ∀ n, T.Reach root n → T.HeightOK n) (f : ℕ) :
    ∀ n, T.Reach root n → T.height n ≤ f → T.valU env f n = mean n := by
  induction f with
  | zero =>
    intro n hn hf
    have hleaf : T.IsLeaf n := by
      by_contra hne
      have := ((USem_unpack T n (hh n hn)).1 hne).1
      omega
    have hrn := hrec n hn
    unfold UTree.IsLeaf at hleaf
    rcases hleaf with hk | hk
    · simp only [UTree.LocalRec, hk] at hrn
      simp only [UTree.valU, hk]
      exact hrn.symm
    · simp only [UTree.LocalRec, hk] at hrn
      simp only [UTree.valU, hk]
      exact hrn.symm
  | succ f ih =>
    intro n hn hf
    have hhn := USem_unpack T n (hh n hn)
    have hchild : ¬ T.IsLeaf n → ∀ k < T.arity n,
        T.Reach root (T.child n k) ∧ T.height (T.child n k) ≤ f := by
      intro hnl k hk
      refine ⟨UTree.Reach.step k hn hnl hk, ?_⟩
      have := (hhn.1 hnl).2 k hk
      omega
    rcases hkn : T.kind n with _ | _ | _ | _ | _
    · -- sum
      have hnl : ¬ T.IsLeaf n := by simp [UTree.IsLeaf, hkn]
      have hr := hrec n hn
      simp only [UTree.LocalRec, hkn] at hr
      simp only [UTree.valU, hkn]
      rw [hr]
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨h1, h2⟩ := hchild hnl k (Finset.mem_range.mp hk)
      exact ih _ h1 h2
    · -- prod
      have hnl : ¬ T.IsLeaf n := by simp [UTree.IsLeaf, hkn]
      have hr := hrec n hn
      simp only [UTree.LocalRec, hkn] at hr
      simp only [UTree.valU, hkn]
      rw [hr]
      apply Finset.prod_congr rfl
      intro k hk
      obtain ⟨h1, h2⟩ := hchild hnl k (Finset.mem_range.mp hk)
      exact ih _ h1 h2
    · -- const
      have hr := hrec n hn
      simp only [UTree.LocalRec, hkn] at hr
      simp only [UTree.valU, hkn]
      exact hr.symm
    · -- eval
      have hr := hrec n hn
      simp only [UTree.LocalRec, hkn] at hr
      simp only [UTree.valU, hkn]
      exact hr.symm
    · -- choose
      have hnl : ¬ T.IsLeaf n := by simp [UTree.IsLeaf, hkn]
      have hpos := hhn.2 hkn
      have hlt := T.argminIdx_lt n hpos
      have hr := hrec n hn
      simp only [UTree.LocalRec, hkn] at hr
      obtain ⟨h1, h2⟩ := hchild hnl _ hlt
      simp only [UTree.valU, hkn]
      rw [ih _ h1 h2]
      exact hr.2 _ hlt

/-- **E06.** The fuel value is the meaning, once the fuel reaches the height. -/
theorem valU_eq_mean {R : Type} [CommRing R] (env : O → R) (mean : Node → R) (root : Node)
    (hrec : ∀ n, T.Reach root n → T.LocalRec env mean n)
    (hh : ∀ n, T.Reach root n → T.HeightOK n) :
    ∀ n, T.Reach root n → ∀ f, T.height n ≤ f → T.valU env f n = mean n := by
  intro n hn f hf
  exact USem_valU_aux T env mean root hrec hh f n hn hf

private theorem USem_ulen_step (root : Node) (hh : ∀ n, T.Reach root n → T.HeightOK n)
    (f : ℕ) : ∀ n, T.Reach root n → T.height n ≤ f → T.ulen (f + 1) n = T.ulen f n := by
  induction f with
  | zero =>
    intro n hn hf
    have hleaf : T.IsLeaf n := by
      by_contra hne
      have := ((USem_unpack T n (hh n hn)).1 hne).1
      omega
    unfold UTree.IsLeaf at hleaf
    rcases hleaf with hk | hk <;> simp only [UTree.ulen, hk]
  | succ f ih =>
    intro n hn hf
    have hhn := USem_unpack T n (hh n hn)
    have hchild : ¬ T.IsLeaf n → ∀ k < T.arity n,
        T.Reach root (T.child n k) ∧ T.height (T.child n k) ≤ f := by
      intro hnl k hk
      refine ⟨UTree.Reach.step k hn hnl hk, ?_⟩
      have := (hhn.1 hnl).2 k hk
      omega
    rcases hkn : T.kind n with _ | _ | _ | _ | _
    · -- sum
      have hnl : ¬ T.IsLeaf n := by simp [UTree.IsLeaf, hkn]
      have hsum : ∑ k ∈ Finset.range (T.arity n), T.ulen (f + 1) (T.child n k)
          = ∑ k ∈ Finset.range (T.arity n), T.ulen f (T.child n k) :=
        Finset.sum_congr rfl (fun k hk => by
          obtain ⟨h1, h2⟩ := hchild hnl k (Finset.mem_range.mp hk)
          exact ih _ h1 h2)
      have hL : T.ulen (f + 1 + 1) n = (if T.arity n = 0 then 1 else
          ∑ k ∈ Finset.range (T.arity n), T.ulen (f + 1) (T.child n k) + (T.arity n - 1)) := by
        simp only [UTree.ulen, hkn]
      have hR : T.ulen (f + 1) n = (if T.arity n = 0 then 1 else
          ∑ k ∈ Finset.range (T.arity n), T.ulen f (T.child n k) + (T.arity n - 1)) := by
        simp only [UTree.ulen, hkn]
      rw [hL, hR, hsum]
    · -- prod
      have hnl : ¬ T.IsLeaf n := by simp [UTree.IsLeaf, hkn]
      have hsum : ∑ k ∈ Finset.range (T.arity n), T.ulen (f + 1) (T.child n k)
          = ∑ k ∈ Finset.range (T.arity n), T.ulen f (T.child n k) :=
        Finset.sum_congr rfl (fun k hk => by
          obtain ⟨h1, h2⟩ := hchild hnl k (Finset.mem_range.mp hk)
          exact ih _ h1 h2)
      have hL : T.ulen (f + 1 + 1) n = (if T.arity n = 0 then 1 else
          ∑ k ∈ Finset.range (T.arity n), T.ulen (f + 1) (T.child n k) + (T.arity n - 1)) := by
        simp only [UTree.ulen, hkn]
      have hR : T.ulen (f + 1) n = (if T.arity n = 0 then 1 else
          ∑ k ∈ Finset.range (T.arity n), T.ulen f (T.child n k) + (T.arity n - 1)) := by
        simp only [UTree.ulen, hkn]
      rw [hL, hR, hsum]
    · simp [UTree.ulen, hkn]
    · simp [UTree.ulen, hkn]
    · -- choose
      have hnl : ¬ T.IsLeaf n := by simp [UTree.IsLeaf, hkn]
      have hpos := hhn.2 hkn
      have hlt := T.argminIdx_lt n hpos
      obtain ⟨h1, h2⟩ := hchild hnl _ hlt
      simp only [UTree.ulen, hkn]
      exact ih _ h1 h2

private theorem USem_uwork_step (root : Node) (hh : ∀ n, T.Reach root n → T.HeightOK n)
    (f : ℕ) : ∀ n, T.Reach root n → T.height n ≤ f → T.uwork (f + 1) n = T.uwork f n := by
  induction f with
  | zero =>
    intro n hn hf
    have hleaf : T.IsLeaf n := by
      by_contra hne
      have := ((USem_unpack T n (hh n hn)).1 hne).1
      omega
    unfold UTree.IsLeaf at hleaf
    rcases hleaf with hk | hk <;> simp only [UTree.uwork, hk]
  | succ f ih =>
    intro n hn hf
    have hhn := USem_unpack T n (hh n hn)
    have hchild : ¬ T.IsLeaf n → ∀ k < T.arity n,
        T.Reach root (T.child n k) ∧ T.height (T.child n k) ≤ f := by
      intro hnl k hk
      refine ⟨UTree.Reach.step k hn hnl hk, ?_⟩
      have := (hhn.1 hnl).2 k hk
      omega
    rcases hkn : T.kind n with _ | _ | _ | _ | _
    · -- sum
      have hnl : ¬ T.IsLeaf n := by simp [UTree.IsLeaf, hkn]
      have hsum : ∑ k ∈ Finset.range (T.arity n), T.uwork (f + 1) (T.child n k)
          = ∑ k ∈ Finset.range (T.arity n), T.uwork f (T.child n k) :=
        Finset.sum_congr rfl (fun k hk => by
          obtain ⟨h1, h2⟩ := hchild hnl k (Finset.mem_range.mp hk)
          exact ih _ h1 h2)
      have hL : T.uwork (f + 1 + 1) n
          = 1 + ∑ k ∈ Finset.range (T.arity n), T.uwork (f + 1) (T.child n k) := by
        simp only [UTree.uwork, hkn]
      have hR : T.uwork (f + 1) n = 1 + ∑ k ∈ Finset.range (T.arity n), T.uwork f (T.child n k) := by
        simp only [UTree.uwork, hkn]
      rw [hL, hR, hsum]
    · -- prod
      have hnl : ¬ T.IsLeaf n := by simp [UTree.IsLeaf, hkn]
      have hsum : ∑ k ∈ Finset.range (T.arity n), T.uwork (f + 1) (T.child n k)
          = ∑ k ∈ Finset.range (T.arity n), T.uwork f (T.child n k) :=
        Finset.sum_congr rfl (fun k hk => by
          obtain ⟨h1, h2⟩ := hchild hnl k (Finset.mem_range.mp hk)
          exact ih _ h1 h2)
      have hL : T.uwork (f + 1 + 1) n
          = 1 + ∑ k ∈ Finset.range (T.arity n), T.uwork (f + 1) (T.child n k) := by
        simp only [UTree.uwork, hkn]
      have hR : T.uwork (f + 1) n = 1 + ∑ k ∈ Finset.range (T.arity n), T.uwork f (T.child n k) := by
        simp only [UTree.uwork, hkn]
      rw [hL, hR, hsum]
    · simp [UTree.uwork, hkn]
    · simp [UTree.uwork, hkn]
    · -- choose
      have hnl : ¬ T.IsLeaf n := by simp [UTree.IsLeaf, hkn]
      have hpos := hhn.2 hkn
      have hlt := T.argminIdx_lt n hpos
      obtain ⟨h1, h2⟩ := hchild hnl _ hlt
      have hL : T.uwork (f + 1 + 1) n
          = T.arity n + 1 + T.uwork (f + 1) (T.child n (T.argminIdx n)) := by
        simp only [UTree.uwork, hkn]
      have hR : T.uwork (f + 1) n
          = T.arity n + 1 + T.uwork f (T.child n (T.argminIdx n)) := by
        simp only [UTree.uwork, hkn]
      rw [hL, hR, ih _ h1 h2]

/-- **E06.** The program length is stable once the fuel reaches the height. -/
theorem ulen_stable (root : Node) (hh : ∀ n, T.Reach root n → T.HeightOK n) :
    ∀ n, T.Reach root n → ∀ f, T.height n ≤ f → T.ulen f n = T.ulen (T.height n) n := by
  intro n hn f hf
  induction f, hf using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [USem_ulen_step T root hh m n hn hm]
    exact ih

/-- **E06.** The work is stable once the fuel reaches the height. -/
theorem uwork_stable (root : Node) (hh : ∀ n, T.Reach root n → T.HeightOK n) :
    ∀ n, T.Reach root n → ∀ f, T.height n ≤ f → T.uwork f n = T.uwork (T.height n) n := by
  intro n hn f hf
  induction f, hf using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [USem_uwork_step T root hh m n hn hm]
    exact ih

/-- **E06.** The program is at most twice the work. -/
theorem ulen_succ_le_uwork (f : ℕ) (n : Node) : T.ulen f n + 1 ≤ 2 * T.uwork f n := by
  induction f generalizing n with
  | zero =>
    rcases hk : T.kind n with _ | _ | _ | _ | _
    · have := USem_const_pos (O := O) (T.cval n)
      simp only [UTree.ulen, UTree.uwork, hk] <;> omega
    · simp only [UTree.ulen, UTree.uwork, hk] <;> omega
    · have := USem_const_pos (O := O) (T.cval n)
      simp only [UTree.ulen, UTree.uwork, hk] <;> omega
    · simp only [UTree.ulen, UTree.uwork, hk] <;> omega
    · simp only [UTree.ulen, UTree.uwork, hk] <;> omega
  | succ f ih =>
    rcases hk : T.kind n with _ | _ | _ | _ | _
    · -- sum
      have hS : ∑ k ∈ Finset.range (T.arity n), (T.ulen f (T.child n k) + 1)
          ≤ ∑ k ∈ Finset.range (T.arity n), 2 * T.uwork f (T.child n k) :=
        Finset.sum_le_sum (fun k _ => ih _)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hS
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hS
      simp only [UTree.ulen, UTree.uwork, hk]
      split_ifs with h0
      · omega
      · omega
    · -- prod
      have hS : ∑ k ∈ Finset.range (T.arity n), (T.ulen f (T.child n k) + 1)
          ≤ ∑ k ∈ Finset.range (T.arity n), 2 * T.uwork f (T.child n k) :=
        Finset.sum_le_sum (fun k _ => ih _)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hS
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hS
      simp only [UTree.ulen, UTree.uwork, hk]
      split_ifs with h0
      · omega
      · omega
    · -- const
      have := USem_const_pos (O := O) (T.cval n)
      simp only [UTree.ulen, UTree.uwork, hk] <;> omega
    · -- eval
      simp only [UTree.ulen, UTree.uwork, hk] <;> omega
    · -- choose
      have := ih (T.child n (T.argminIdx n))
      simp only [UTree.ulen, UTree.uwork, hk] <;> omega

end RingCSP.Unif.UTree
