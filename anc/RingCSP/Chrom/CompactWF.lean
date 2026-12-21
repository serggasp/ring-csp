module

public import RingCSP.Chrom.ChDefs

@[expose] public section

namespace RingCSP.Chrom

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSPSpecChrom RingCSP.Value RingCSP.Unif Groundwork

private theorem CompactWF_idxIn_cons (y : ℕ) (ys : List ℕ) (x : ℕ) :
    idxIn (y :: ys) x = if y = x then 0 else idxIn ys x + 1 := by
  unfold idxIn
  by_cases h : y = x
  · subst h; simp
  · simp [h]

/-- `idxIn vs` is injective on the members of a list without repetition, with values `< |vs|`. -/
theorem idxIn_lt {vs : List ℕ} {x : ℕ} (hx : x ∈ vs) : idxIn vs x < vs.length := by
  induction vs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [CompactWF_idxIn_cons]
    split_ifs with h
    · simp
    · have : x ∈ ys := by
        rcases List.mem_cons.mp hx with h' | h'
        · exact absurd h'.symm h
        · exact h'
      simpa using ih this

theorem idxIn_inj {vs : List ℕ} (hvs : vs.Nodup) {x y : ℕ} (hx : x ∈ vs) (hy : y ∈ vs)
    (h : idxIn vs x = idxIn vs y) : x = y := by
  induction vs with
  | nil => simp at hx
  | cons z zs ih =>
    rw [CompactWF_idxIn_cons, CompactWF_idxIn_cons] at h
    have hnd := List.nodup_cons.mp hvs
    by_cases hzx : z = x
    · by_cases hzy : z = y
      · exact hzx.symm.trans hzy
      · split_ifs at h
    · by_cases hzy : z = y
      · split_ifs at h
      · split_ifs at h
        replace h := Nat.add_right_cancel h
        have hx' : x ∈ zs := by
          rcases List.mem_cons.mp hx with h' | h'
          · exact absurd h'.symm hzx
          · exact h'
        have hy' : y ∈ zs := by
          rcases List.mem_cons.mp hy with h' | h'
          · exact absurd h'.symm hzy
          · exact h'
        exact ih hnd.2 hx' hy' h

private theorem CompactWF_mem_endpts {E : List (ℕ × ℕ)} {e : ℕ × ℕ} (he : e ∈ E) :
    e.1 ∈ endpts E ∧ e.2 ∈ endpts E := by
  unfold endpts
  constructor <;> rw [List.mem_dedup, List.mem_flatMap] <;> exact ⟨e, he, by simp⟩

private theorem CompactWF_length_flat (E : List (ℕ × ℕ)) :
    (E.flatMap fun e => [e.1, e.2]).length = 2 * E.length := by
  induction E with
  | nil => simp
  | cons e E ih => simp [List.flatMap_cons] at ih ⊢; omega

/-- **H02.** -/
theorem compact_ok (E : List (ℕ × ℕ)) (hE : ∀ e ∈ E, e.1 ≠ e.2) :
    CGOK (compact E) ∧ (compact E).2.length = E.length ∧ (compact E).1 ≤ 2 * E.length := by
  refine ⟨?_, ?_, ?_⟩
  · intro e' he'
    simp only [compact, renum, List.mem_map] at he'
    obtain ⟨e, he, rfl⟩ := he'
    obtain ⟨h1, h2⟩ := CompactWF_mem_endpts he
    refine ⟨idxIn_lt h1, idxIn_lt h2, fun h => hE e he ?_⟩
    exact idxIn_inj (List.nodup_dedup _) h1 h2 h
  · simp [compact, renum]
  · simp only [compact, endpts]
    calc _ ≤ (E.flatMap fun e => [e.1, e.2]).length := (List.dedup_sublist _).length_le
      _ = 2 * E.length := CompactWF_length_flat E

end RingCSP.Chrom
