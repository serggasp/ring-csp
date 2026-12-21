module

public import RingCSP.Chrom.ChDefs
public import RingCSP.Chrom.CompactWF

@[expose] public section

namespace RingCSP.Chrom

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSPSpecChrom RingCSP.Value RingCSP.Unif Groundwork

private theorem CompactCol_idxIn_cons (y : ℕ) (ys : List ℕ) (x : ℕ) :
    idxIn (y :: ys) x = if y = x then 0 else idxIn ys x + 1 := by
  unfold idxIn
  by_cases h : y = x
  · subst h; simp
  · simp [h]

private theorem CompactCol_getD_idxIn {vs : List ℕ} {x : ℕ} (hx : x ∈ vs) :
    vs.getD (idxIn vs x) 0 = x := by
  induction vs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [CompactCol_idxIn_cons]
    split_ifs with h
    · simp [h]
    · have : x ∈ ys := by
        rcases List.mem_cons.mp hx with h' | h'
        · exact absurd h'.symm h
        · exact h'
      simpa using ih this

private theorem CompactCol_mem_endpts {E : List (ℕ × ℕ)} {e : ℕ × ℕ} (he : e ∈ E) :
    e.1 ∈ endpts E ∧ e.2 ∈ endpts E := by
  unfold endpts
  constructor <;> rw [List.mem_dedup, List.mem_flatMap] <;> exact ⟨e, he, by simp⟩

private theorem CompactCol_endpts_lt (G : Graph) (hG : G.WellFormed) {x : ℕ}
    (hx : x ∈ endpts G.E) : x < G.n := by
  unfold endpts at hx
  rw [List.mem_dedup, List.mem_flatMap] at hx
  obtain ⟨e, he, hx⟩ := hx
  have := hG.1 e he
  simp at hx
  rcases hx with rfl | rfl
  · exact this.1
  · exact this.2.1

/-- **H03.** -/
theorem colourable_compact (G : Graph) (hG : G.WellFormed) (hE : G.E ≠ []) (q : ℕ) :
    G.Colourable q ↔ (toGraph (compact G.E)).Colourable q := by
  constructor
  · rintro ⟨φ, hφ1, hφ2⟩
    refine ⟨fun i => φ ((endpts G.E).getD i 0), ?_, ?_⟩
    · intro i hi
      simp only [toGraph, compact] at hi
      apply hφ1
      apply CompactCol_endpts_lt G hG
      rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
    · intro e' he'
      simp only [toGraph, compact, renum, List.mem_map] at he'
      obtain ⟨e, he, rfl⟩ := he'
      obtain ⟨h1, h2⟩ := CompactCol_mem_endpts he
      simp only [CompactCol_getD_idxIn h1, CompactCol_getD_idxIn h2]
      exact hφ2 e he
  · rintro ⟨ψ, hψ1, hψ2⟩
    have hq : 0 < q := by
      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hE
      have h1 := (CompactCol_mem_endpts he).1
      have := hψ1 (idxIn (endpts G.E) e.1) (idxIn_lt h1)
      omega
    classical
    refine ⟨fun x => if x ∈ endpts G.E then ψ (idxIn (endpts G.E) x) else 0, ?_, ?_⟩
    · intro x _
      dsimp only
      split_ifs with h
      · exact hψ1 _ (idxIn_lt h)
      · exact hq
    · intro e he
      obtain ⟨h1, h2⟩ := CompactCol_mem_endpts he
      simp only [h1, h2, ite_true]
      apply hψ2 (idxIn (endpts G.E) e.1, idxIn (endpts G.E) e.2)
      simp only [toGraph, compact, renum, List.mem_map]
      exact ⟨e, he, rfl⟩

end RingCSP.Chrom
