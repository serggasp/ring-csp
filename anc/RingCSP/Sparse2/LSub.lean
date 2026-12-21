module

public import RingCSP.Sparse2.LDefs

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree

/-- The step function of the fold in `lopEntry` (same expression, named). -/
def LSub_step (lc : LCtx) (x : LIdx) (st : List Bool × ℕ × List ℕ) (_ : Unit) :
    List Bool × ℕ × List ℕ :=
  let B := pow2P (lcPad lc) (lcFl lc).length
  let ξ := (Nat.bits (B + x.2.2 / B)).dropLast
  let η := (Nat.bits (B + x.2.2 % B)).dropLast
  (gfMul (lcFl lc) st.1 ξ, st.2.1 + 1,
    if x.2.1.contains (hashP (lcP lc) (lcC lc) x.1 (st.2.1 + 1)) && gfIp (gfMul (lcFl lc) st.1 ξ) η
    then st.2.2 ++ [st.2.1 + 1] else st.2.2)

theorem LSub_step_ok (lc : LCtx) (x : LIdx) (s : List Bool × ℕ × List ℕ) (u : Unit)
    (hs : s.2.2.Pairwise (· < ·) ∧ ∀ v ∈ s.2.2, 1 ≤ v ∧ v ≤ s.2.1) :
    ((LSub_step lc x s u).2.2.Pairwise (· < ·) ∧
      ∀ v ∈ (LSub_step lc x s u).2.2, 1 ≤ v ∧ v ≤ (LSub_step lc x s u).2.1) ∧
    (LSub_step lc x s u).2.1 = s.2.1 + 1 := by
  unfold LSub_step
  dsimp only
  refine ⟨?_, rfl⟩
  split
  · refine ⟨?_, fun v hv => ?_⟩
    · rw [List.pairwise_append]
      refine ⟨hs.1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      rw [List.mem_singleton] at hb
      subst hb
      have := (hs.2 a ha).2
      omega
    · rcases List.mem_append.1 hv with h | h
      · have := hs.2 v h
        exact ⟨this.1, by omega⟩
      · rw [List.mem_singleton] at h
        subst h
        omega
  · refine ⟨hs.1, fun v hv => ?_⟩
    have := hs.2 v hv
    exact ⟨this.1, by omega⟩

theorem LSub_fold {σ : Type} (f : List Bool × ℕ × List ℕ → σ → List Bool × ℕ × List ℕ)
    (hf : ∀ (s : List Bool × ℕ × List ℕ) (u : σ),
      (s.2.2.Pairwise (· < ·) ∧ ∀ v ∈ s.2.2, 1 ≤ v ∧ v ≤ s.2.1) →
      ((f s u).2.2.Pairwise (· < ·) ∧ ∀ v ∈ (f s u).2.2, 1 ≤ v ∧ v ≤ (f s u).2.1) ∧
      (f s u).2.1 = s.2.1 + 1)
    (l : List σ) : ∀ s : List Bool × ℕ × List ℕ,
      (s.2.2.Pairwise (· < ·) ∧ ∀ v ∈ s.2.2, 1 ≤ v ∧ v ≤ s.2.1) →
      ((l.foldl f s).2.2.Pairwise (· < ·) ∧
        ∀ v ∈ (l.foldl f s).2.2, 1 ≤ v ∧ v ≤ (l.foldl f s).2.1) ∧
      (l.foldl f s).2.1 = s.2.1 + l.length := by
  induction l with
  | nil =>
    intro s hs
    exact ⟨hs, rfl⟩
  | cons u l ih =>
    intro s hs
    obtain ⟨h1, h2⟩ := hf s u hs
    obtain ⟨h3, h4⟩ := ih (f s u) h1
    simp only [List.foldl_cons, List.length_cons]
    refine ⟨h3, ?_⟩
    rw [h4, h2]
    omega

theorem LSub_entry (lc : LCtx) (x : LIdx) :
    (lopEntry lc x).Pairwise (· < ·) ∧ ∀ v ∈ lopEntry lc x, 1 ≤ v ∧ v ≤ lcN lc := by
  have hE : lopEntry lc x =
      (((lcPad lc).take (lcN lc)).foldl (LSub_step lc x) (gfOne (lcFl lc), 0, [])).2.2 := rfl
  have hinit : ((gfOne (lcFl lc), 0, ([] : List ℕ)) : List Bool × ℕ × List ℕ).2.2.Pairwise (· < ·) ∧
      ∀ v ∈ ((gfOne (lcFl lc), 0, ([] : List ℕ)) : List Bool × ℕ × List ℕ).2.2,
        1 ≤ v ∧ v ≤ ((gfOne (lcFl lc), 0, ([] : List ℕ)) : List Bool × ℕ × List ℕ).2.1 := by
    refine ⟨List.Pairwise.nil, fun v hv => ?_⟩
    simp at hv
  obtain ⟨h1, h2⟩ := LSub_fold (LSub_step lc x) (LSub_step_ok lc x)
    ((lcPad lc).take (lcN lc)) _ hinit
  have hlen : ((lcPad lc).take (lcN lc)).length ≤ lcN lc := by
    rw [List.length_take]
    exact min_le_left _ _
  rw [hE]
  refine ⟨h1.1, fun v hv => ⟨(h1.2 v hv).1, le_trans (h1.2 v hv).2 ?_⟩⟩
  rw [h2]
  simp only [zero_add]
  exact hlen

theorem LSub_sub (lc : LCtx) : ∀ g ∈ (lopListC lc).map List.toFinset, g ⊆ Finset.Icc 1 (lcN lc) := by
  have hmem : ∀ e ∈ lopListC lc, e.Pairwise (· < ·) ∧ ∀ v ∈ e, 1 ≤ v ∧ v ≤ lcN lc := by
    intro e he
    unfold lopListC at he
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 he
    exact LSub_entry lc x
  intro g hg
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hg
  intro v hv
  rw [List.mem_toFinset] at hv
  rw [Finset.mem_Icc]
  exact (hmem e he).2 v hv

theorem LSub_sort (lc : LCtx) (i : ℕ) :
    (((lopListC lc).map List.toFinset)[i]?).map (fun g => g.sort (· ≤ ·)) = (lopListC lc)[i]? := by
  have hmem : ∀ e ∈ lopListC lc, e.Pairwise (· < ·) ∧ ∀ v ∈ e, 1 ≤ v ∧ v ≤ lcN lc := by
    intro e he
    unfold lopListC at he
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 he
    exact LSub_entry lc x
  rw [List.getElem?_map, Option.map_map]
  cases h : (lopListC lc)[i]? with
  | none => rfl
  | some e =>
    have he : e ∈ lopListC lc := List.mem_of_getElem? h
    have hp : e.Pairwise (· < ·) := (hmem e he).1
    have hnd : e.Nodup := hp.imp (fun hab => ne_of_lt hab)
    have hsort : (e.toFinset).sort (· ≤ ·) = e :=
      (List.toFinset_sort (r := (· ≤ ·)) hnd).2 (hp.imp (fun hab => le_of_lt hab))
    simp only [Option.map_some, Function.comp_apply, hsort]

end RingCSP.Sparse2
