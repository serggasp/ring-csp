module

public import RingCSP.Par.Pairs

@[expose] public section

namespace RingCSP.Par

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecParity

private theorem baseClauses_len_le {a : ℕ} (ha : 2 ≤ a) (G : SimpleGraph (Fin n)) (r : Fin n) :
    ∀ cl ∈ baseClauses a ha G r, cl.length ≤ 4 := by
  intro cl hcl
  unfold baseClauses at hcl
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.mem_nil_iff, or_false] at hcl
  rcases hcl with ((h | h) | ⟨v, _, hv⟩) | ⟨p, _, hp⟩
  · subst h; simp
  · subst h; simp
  · subst hv; simp
  · subst hp; simp

private theorem cvc_extra_len_le (G : SimpleGraph (Fin n)) :
    ∀ cl ∈ (adjPairs G).map (fun p : Fin n × Fin n => [(vIdx 2 0 (by norm_num) p.1, true),
      (vIdx 2 0 (by norm_num) p.2, true)]), cl.length ≤ 4 := by
  intro cl hcl
  simp only [List.mem_map] at hcl
  obtain ⟨p, _, hp⟩ := hcl
  subst hp
  simp

private theorem cds_extra_len_le (G : SimpleGraph (Fin n)) :
    ∀ cl ∈ (closedPairs G).map (fun p : Fin n × Fin n => [(vIdx 3 0 (by norm_num) p.1, false),
      (vIdx 3 2 (by norm_num) p.2, false)]), cl.length ≤ 4 := by
  intro cl hcl
  simp only [List.mem_map] at hcl
  obtain ⟨p, _, hp⟩ := hcl
  subst hp
  simp

private theorem st_extra_len_le (R : Finset (Fin n)) :
    ∀ cl ∈ ((List.finRange n).filter (· ∈ R)).map
      (fun v : Fin n => [(vIdx 2 0 (by norm_num) v, true)]), cl.length ≤ 4 := by
  intro cl hcl
  simp only [List.mem_map] at hcl
  obtain ⟨v, _, hv⟩ := hcl
  subst hv
  simp

private theorem baseClauses_length {a : ℕ} (ha : 2 ≤ a) (G : SimpleGraph (Fin n)) (r : Fin n) :
    (baseClauses a ha G r).length = 2 + n + 2 * G.edgeSet.ncard := by
  unfold baseClauses
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_finRange, length_adjPairs]

theorem kForm_isKCNF {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) (p : ConnProb n) :
    (kForm G r p).IsKCNF 4 := by
  unfold PInst.IsKCNF
  cases p with
  | cds =>
    intro cl hcl
    simp only [kForm, cdsClauses] at hcl
    rcases List.mem_append.mp hcl with h | h
    · exact baseClauses_len_le (by norm_num) G r cl h
    · exact cds_extra_len_le G cl h
  | cvc =>
    intro cl hcl
    simp only [kForm, cvcClauses] at hcl
    rcases List.mem_append.mp hcl with h | h
    · exact baseClauses_len_le le_rfl G r cl h
    · exact cvc_extra_len_le G cl h
  | steiner R =>
    intro cl hcl
    simp only [kForm, stClauses] at hcl
    rcases List.mem_append.mp hcl with h | h
    · exact baseClauses_len_le le_rfl G r cl h
    · exact st_extra_len_le R cl h

theorem kForm_N_le {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) (p : ConnProb n) :
    (kForm G r p).N ≤ 3 * n := by
  cases p with
  | cds => simp only [kForm]; omega
  | cvc => simp only [kForm]; omega
  | steiner R => simp only [kForm]; omega

theorem kForm_length_le {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) (p : ConnProb n) :
    (kForm G r p).F.length ≤ 2 + 2 * n + 4 * G.edgeSet.ncard := by
  cases p with
  | cds =>
    simp only [kForm, cdsClauses, List.length_append, List.length_map, length_closedPairs,
      baseClauses_length]
    omega
  | cvc =>
    simp only [kForm, cvcClauses, List.length_append, List.length_map, length_adjPairs,
      baseClauses_length]
    omega
  | steiner R =>
    simp only [kForm, stClauses, List.length_append, List.length_map, baseClauses_length]
    have hf : ((List.finRange n).filter (· ∈ R)).length ≤ n := by
      refine (List.length_filter_le _ _).trans ?_
      simp
    omega

end RingCSP.Par
