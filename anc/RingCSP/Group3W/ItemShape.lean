module

public import RingCSP.Group3W.ItemDecode

@[expose] public section

namespace RingCSP.Group3W

open RingCSP.Front RingCSP.Alg

/-- The deduplicated variables of a nonempty clause form a nonempty list. -/
private theorem ItemShape_dedup_ne_nil (cl : List (ℕ × Bool)) (hcl : cl ≠ []) :
    (cl.map Prod.fst).dedup ≠ [] := by
  intro h
  have h1 : cl.map Prod.fst ≠ [] := fun h2 => hcl (List.map_eq_nil_iff.mp h2)
  exact h1 ((List.dedup_eq_nil _).mp h)

/-- The item of a nonempty clause with `≤ k` variables has the expected shape. -/
private theorem ItemShape_clause (k n : ℕ) (G : RCNF) (hG : G.WF n)
    (c : List (ℕ × Bool)) (hc : c ∈ G) (hcne : c ≠ []) (hclen : c.length ≤ k) :
    clauseItem k c ≠ [] ∧ (∀ l ∈ clauseItem k c, l.1 < n) ∧
      ((clauseItem k c).map Prod.fst).dedup.length ≤ k := by
  have hs : (c.map Prod.fst).dedup ≠ [] := ItemShape_dedup_ne_nil c hcne
  have hnd : ((c.map Prod.fst).dedup).Nodup := List.nodup_dedup _
  have hsc : itemScope (clauseItem k c) = (c.map Prod.fst).dedup := by
    unfold clauseItem
    exact itemScope_wEnc _ _ hs hnd
  refine ⟨?_, ?_, ?_⟩
  · unfold clauseItem
    exact wEnc_ne_nil _ _ hs
  · intro l hl
    have hl' : l ∈ wEnc (c.map Prod.fst).dedup (clauseTab k c (c.map Prod.fst).dedup) := hl
    have hmem := fst_mem_of_mem_wEnc _ _ hs l hl'
    rw [List.mem_dedup, List.mem_map] at hmem
    obtain ⟨a, ha, hal⟩ := hmem
    rw [← hal]
    exact hG c hc a ha
  · have hscope : ((clauseItem k c).map Prod.fst).dedup = (c.map Prod.fst).dedup := hsc
    rw [hscope]
    have hsub := (List.dedup_sublist (c.map Prod.fst)).length_le
    rw [List.length_map] at hsub
    omega

theorem wLeafH_ok (k n : ℕ) (G Ct : RCNF) (hG : G.WF n)
    (hGk : ∀ cl ∈ G, cl ≠ [] ∧ cl.length ≤ k) (hC : CtOK k n Ct) :
    (wLeafH k G Ct).WF n ∧ (wLeafH k G Ct).Covers n ∧
      (∀ cl ∈ wLeafH k G Ct, cl ≠ [] ∧ (cl.map Prod.fst).dedup.length ≤ k) ∧
      wLeafH k G Ct ≠ [] ∧ (wLeafH k G Ct).length = G.length + Ct.length := by
  obtain ⟨hCne, hCWF, hCCov, hCk⟩ := hC
  have hGitem : ∀ cl ∈ G.map (clauseItem k),
      cl ≠ [] ∧ (∀ l ∈ cl, l.1 < n) ∧ (cl.map Prod.fst).dedup.length ≤ k := by
    intro cl hcl
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcl
    obtain ⟨hcne, hclen⟩ := hGk c hc
    exact ItemShape_clause k n G hG c hc hcne hclen
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- variables are `< n`
    intro cl hcl l hl
    rcases List.mem_append.mp hcl with h | h
    · exact (hGitem cl h).2.1 l hl
    · exact hCWF cl h l hl
  · -- covering
    intro v hv
    obtain ⟨cl, hcl, l, hl, hlv⟩ := hCCov v hv
    exact ⟨cl, List.mem_append_right _ hcl, l, hl, hlv⟩
  · -- nonempty items with at most `k` variables
    intro cl hcl
    rcases List.mem_append.mp hcl with h | h
    · exact ⟨(hGitem cl h).1, (hGitem cl h).2.2⟩
    · exact hCk cl h
  · -- nonempty
    intro h
    apply hCne
    exact (List.append_eq_nil_iff.mp h).2
  · -- length
    simp [wLeafH, List.length_append, List.length_map]

end RingCSP.Group3W
