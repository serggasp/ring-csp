module

public import RingCSP.Chrom.ChDefs

@[expose] public section

namespace RingCSP.Chrom

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSPSpecChrom RingCSP.Value RingCSP.Unif Groundwork

private theorem CoreSem_lowV_some {s : CoreSt} {v : ℕ} (h : lowV s = some v) :
    v ∈ s.2.1 ∧ degIn s.2.2 v < s.1 := by
  unfold lowV at h
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  exact ⟨h1, by simpa using h2⟩

/-- **H10a.** -/
theorem coreStep_inv (s : CoreSt) (h : StInv s) : StInv (coreStep s) := by
  obtain ⟨q, V, E⟩ := s
  obtain ⟨hV, hE⟩ := h
  unfold coreStep
  split
  · rename_i v hv
    refine ⟨hV.filter _, ?_⟩
    intro e he
    simp only [List.mem_filter, Bool.not_or, Bool.and_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne, bne_iff_ne, ne_eq] at he ⊢
    obtain ⟨he, h1, h2⟩ := he
    obtain ⟨a, b, c⟩ := hE e he
    exact ⟨⟨a, h1⟩, ⟨b, h2⟩, c⟩
  · exact ⟨hV, hE⟩

/-- **H10b.** -/
theorem stCol_coreStep (s : CoreSt) (h : StInv s) : StCol (coreStep s) ↔ StCol s := by
  obtain ⟨q, V, E⟩ := s
  obtain ⟨hV, hE⟩ := h
  unfold coreStep
  split
  · rename_i v hv
    obtain ⟨hvV, hdeg⟩ := CoreSem_lowV_some hv
    simp only at hvV hdeg
    constructor
    · rintro ⟨φ, hφV, hφE⟩
      let L : List ℕ := (E.filter fun e => e.1 == v || e.2 == v).map
        fun e => if e.1 = v then φ e.2 else φ e.1
      have hL : L.toFinset.card < (Finset.range q).card := by
        rw [Finset.card_range]
        calc L.toFinset.card ≤ L.length := List.toFinset_card_le L
          _ = degIn E v := by simp [L, degIn]
          _ < q := hdeg
      obtain ⟨c, hc, hcL⟩ := Finset.exists_mem_notMem_of_card_lt_card hL
      rw [Finset.mem_range] at hc
      refine ⟨fun x => if x = v then c else φ x, ?_, ?_⟩
      · intro x hx
        simp only
        split_ifs with hxv
        · exact hc
        · apply hφV
          simp [List.mem_filter, hx, hxv]
      · intro e he
        obtain ⟨_, _, hne⟩ := hE e he
        simp only
        by_cases h1 : e.1 = v
        · have h2 : e.2 ≠ v := fun h2 => hne (h1.trans h2.symm)
          rw [ite_eq_left h1, ite_eq_right h2]
          intro hce
          apply hcL
          rw [List.mem_toFinset]
          refine List.mem_map.2 ⟨e, ?_, ?_⟩
          · simp [List.mem_filter, he, h1]
          · simp [h1, hce]
        · by_cases h2 : e.2 = v
          · rw [ite_eq_right h1, ite_eq_left h2]
            intro hce
            apply hcL
            rw [List.mem_toFinset]
            refine List.mem_map.2 ⟨e, ?_, ?_⟩
            · simp [List.mem_filter, he, h2]
            · simp [h1, hce]
          · rw [ite_eq_right h1, ite_eq_right h2]
            apply hφE
            simp [List.mem_filter, he, h1, h2]
    · rintro ⟨φ, hφV, hφE⟩
      refine ⟨φ, ?_, ?_⟩
      · intro x hx
        exact hφV x (List.mem_of_mem_filter hx)
      · intro e he
        exact hφE e (List.mem_of_mem_filter he)
  · exact Iff.rfl

private theorem CoreSem_mem_endpts {E : List (ℕ × ℕ)} {e : ℕ × ℕ} (he : e ∈ E) :
    e.1 ∈ endpts E ∧ e.2 ∈ endpts E := by
  unfold endpts
  simp only [List.mem_dedup, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨⟨e, he, Or.inl rfl⟩, ⟨e, he, Or.inr rfl⟩⟩

/-- **H10c.** -/
theorem stInv_init (g : CG) (hg : CGOK g) (q : ℕ) : StInv (q, endpts g.2, g.2) := by
  refine ⟨List.nodup_dedup _, ?_⟩
  intro e he
  obtain ⟨h1, h2⟩ := CoreSem_mem_endpts he
  exact ⟨h1, h2, (hg e he).2.2⟩

/-- **H10d.** -/
theorem stCol_init (g : CG) (hg : CGOK g) (q : ℕ) (hq : 1 ≤ q) :
    StCol (q, endpts g.2, g.2) ↔ (toGraph g).Colourable q := by
  constructor
  · rintro ⟨φ, hφV, hφE⟩
    classical
    refine ⟨fun x => if x ∈ endpts g.2 then φ x else 0, ?_, ?_⟩
    · intro x _
      simp only
      split_ifs with hx
      · exact hφV x hx
      · omega
    · intro e he
      obtain ⟨h1, h2⟩ := CoreSem_mem_endpts he
      simp only [toGraph] at he ⊢
      rw [ite_eq_left (CoreSem_mem_endpts he).1, ite_eq_left (CoreSem_mem_endpts he).2]
      exact hφE e he
  · rintro ⟨φ, hφV, hφE⟩
    refine ⟨φ, ?_, hφE⟩
    intro x hx
    unfold endpts at hx
    simp only [List.mem_dedup, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    obtain ⟨e, he, hx⟩ := hx
    apply hφV
    simp only [toGraph]
    rcases hx with rfl | rfl
    · exact (hg e he).1
    · exact (hg e he).2.1

end RingCSP.Chrom
