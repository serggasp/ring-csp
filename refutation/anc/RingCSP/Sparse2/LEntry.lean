module

public import RingCSP.Sparse2.LDefs

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree

/-- The step of the fold in `lopEntry`, with the test `T` on the index `v`. -/
def LEntry_step (fl ξ η : List Bool) (T : ℕ → Bool) (st : List Bool × ℕ × List ℕ) (_ : Unit) :
    List Bool × ℕ × List ℕ :=
  (gfMul fl st.1 ξ, st.2.1 + 1,
    if T (st.2.1 + 1) && gfIp (gfMul fl st.1 ξ) η then st.2.2 ++ [st.2.1 + 1] else st.2.2)

theorem LEntry_pow2P (pad : List Unit) (k : ℕ) (hk : k ≤ pad.length) : pow2P pad k = 2 ^ k := by
  have key : ∀ (l : List Unit) (c : ℕ), l.foldl (fun a _ => 2 * a) c = c * 2 ^ l.length := by
    intro l
    induction l with
    | nil => intro c; simp
    | cons a l ih => intro c; simp only [List.foldl_cons, ih, List.length_cons]; ring
  unfold pow2P
  rw [key, one_mul, List.length_take, Nat.min_eq_left hk]

theorem LEntry_fold (fl ξ η : List Bool) (T : ℕ → Bool) (L : List Unit) :
    ∀ (k : ℕ) (s : List Bool) (l : List ℕ), s = gfPow fl ξ k →
      (L.foldl (LEntry_step fl ξ η T) (s, k, l)).2.1 = k + L.length ∧
      ∀ v, v ∈ (L.foldl (LEntry_step fl ξ η T) (s, k, l)).2.2 ↔
        v ∈ l ∨ (k + 1 ≤ v ∧ v ≤ k + L.length ∧ T v = true ∧ gfIp (gfPow fl ξ v) η = true) := by
  induction L with
  | nil =>
    intro k s l _
    refine ⟨rfl, fun v => ⟨fun h => Or.inl h, fun h => ?_⟩⟩
    rcases h with h | ⟨h1, h2, -, -⟩
    · exact h
    · simp only [List.length_nil, Nat.add_zero] at h2; omega
  | cons a L ih =>
    intro k s l hs
    have hs' : gfMul fl s ξ = gfPow fl ξ (k + 1) := by
      rw [hs]; unfold gfPow; rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := ih (k + 1) (gfMul fl s ξ)
      (if T (k + 1) && gfIp (gfMul fl s ξ) η then l ++ [k + 1] else l) hs'
    have hstep : LEntry_step fl ξ η T (s, k, l) a =
        (gfMul fl s ξ, k + 1, if T (k + 1) && gfIp (gfMul fl s ξ) η then l ++ [k + 1] else l) := rfl
    rw [List.foldl_cons, hstep]
    refine ⟨?_, fun v => ?_⟩
    · rw [h1, List.length_cons]; omega
    · rw [h2 v, List.length_cons, hs']
      split_ifs with hc
      · simp only [Bool.and_eq_true] at hc
        obtain ⟨hT, hG⟩ := hc
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro ((h | h) | ⟨h1', h2', h3, h4⟩)
          · exact Or.inl h
          · subst h; exact Or.inr ⟨by omega, by omega, hT, hG⟩
          · exact Or.inr ⟨by omega, by omega, h3, h4⟩
        · rintro (h | ⟨h1', h2', h3, h4⟩)
          · exact Or.inl (Or.inl h)
          · rcases Nat.lt_or_ge v (k + 2) with hlt | hge
            · have hv : v = k + 1 := by omega
              subst hv; exact Or.inl (Or.inr rfl)
            · exact Or.inr ⟨hge, by omega, h3, h4⟩
      · simp only [Bool.and_eq_true] at hc
        constructor
        · rintro (h | ⟨h1', h2', h3, h4⟩)
          · exact Or.inl h
          · exact Or.inr ⟨by omega, by omega, h3, h4⟩
        · rintro (h | ⟨h1', h2', h3, h4⟩)
          · exact Or.inl h
          · rcases Nat.lt_or_ge v (k + 2) with hlt | hge
            · have hv : v = k + 1 := by omega
              subst hv; exact absurd ⟨h3, h4⟩ hc
            · exact Or.inr ⟨hge, by omega, h3, h4⟩

theorem LEntry_mem (lc : LCtx) (hN : lcN lc ≤ (lcPad lc).length)
    (hfl : (lcFl lc).length ≤ (lcPad lc).length) (x : LIdx) (v : ℕ) :
    v ∈ lopEntry lc x ↔ 1 ≤ v ∧ v ≤ lcN lc ∧ hashP (lcP lc) (lcC lc) x.1 v ∈ x.2.1 ∧
      gfIp (gfPow (lcFl lc) (candOf (lcFl lc).length (x.2.2 / 2 ^ (lcFl lc).length)) v)
        (candOf (lcFl lc).length (x.2.2 % 2 ^ (lcFl lc).length)) = true := by
  have hL : ((lcPad lc).take (lcN lc)).length = lcN lc := by
    rw [List.length_take]; exact Nat.min_eq_left hN
  unfold lopEntry
  dsimp only
  rw [LEntry_pow2P (lcPad lc) (lcFl lc).length hfl]
  have key := (LEntry_fold (lcFl lc)
    (candOf (lcFl lc).length (x.2.2 / 2 ^ (lcFl lc).length))
    (candOf (lcFl lc).length (x.2.2 % 2 ^ (lcFl lc).length))
    (fun w => x.2.1.contains (hashP (lcP lc) (lcC lc) x.1 w))
    ((lcPad lc).take (lcN lc)) 0 (gfOne (lcFl lc)) [] rfl).2 v
  refine key.trans ?_
  simp only [hL, List.not_mem_nil, false_or, Nat.zero_add, List.contains, List.elem_eq_mem,
    decide_eq_true_eq]

end RingCSP.Sparse2
