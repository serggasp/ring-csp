module

public import RingCSP.Group3W.WMachDefs
public import RingCSP.Group3W.ItemDecode

@[expose] public section

namespace RingCSP.Group3W

open RingCSPSpecGroup3 RingCSP.Front

theorem PrepOK_filter_len (C : List WConstr) :
    ((C.map fun c => (c.scope, c.table)).filter fun c => !c.1.isEmpty).length ≤
      (C.map fun c => c.scope.length).sum := by
  induction C with
  | nil => simp
  | cons c C ih =>
    by_cases h : c.scope = []
    · simp [h] at ih ⊢
      omega
    · have h1 : 1 ≤ c.scope.length := List.length_pos_iff.2 h
      have h2 : c.scope.isEmpty = false := by simpa using h
      simp [h2] at ih ⊢
      omega

theorem ctOf_ok (k : ℕ) (hk : 1 ≤ k) (I : WInst) (hI : I.WellFormed)
    (hw : ∀ c ∈ I.C, c.scope.length ≤ k) :
    CtOK k (I.n + 1) (ctOf I.n (toWT I).2.2) ∧
      (ctOf I.n (toWT I).2.2).length ≤ I.n + I.totalWidth + 1 := by
  unfold WInst.WellFormed at hI
  obtain ⟨_, hC⟩ := hI
  have hmem : ∀ it ∈ ctOf I.n (toWT I).2.2, ∃ s t, it = wEnc s t ∧ s ≠ [] ∧ s.Nodup ∧
      (∀ x ∈ s, x < I.n + 1) ∧ s.length ≤ k := by
    intro it hit
    unfold ctOf at hit
    simp only [toWT, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
      List.mem_singleton] at hit
    rcases hit with ((⟨a, ⟨⟨c, hc, rfl⟩, hne⟩, rfl⟩ | ⟨x, hx, rfl⟩) | rfl)
    · have hne' : c.scope ≠ [] := by
        intro h
        simp [h] at hne
      obtain ⟨hv, hnd, _⟩ := hC c hc
      refine ⟨c.scope, c.table, rfl, hne', hnd, fun y hy => ?_, hw c hc⟩
      have := hv y hy
      omega
    · refine ⟨[x], [1, 1], rfl, by simp, by simp, fun y hy => ?_, by simpa using hk⟩
      simp only [List.mem_singleton] at hy
      subst hy
      omega
    · refine ⟨[I.n], _, rfl, by simp, by simp, fun y hy => ?_, by simpa using hk⟩
      simp only [List.mem_singleton] at hy
      subst hy
      omega
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro h
    unfold ctOf at h
    simp at h
  · intro cl hcl l hl
    obtain ⟨s, t, rfl, hs, _, hv, _⟩ := hmem cl hcl
    exact hv _ (fst_mem_of_mem_wEnc s t hs l hl)
  · intro v hv
    by_cases hvn : v < I.n
    · refine ⟨wEnc [v] [1, 1], ?_, (v, true), by simp [wEnc], rfl⟩
      unfold ctOf
      simp only [toWT, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
        List.mem_singleton]
      exact Or.inl (Or.inr ⟨v, hvn, rfl⟩)
    · have hvn' : v = I.n := by omega
      subst hvn'
      refine ⟨wEnc [I.n] [kapOf (I.C.map fun c => (c.scope, c.table)), 0], ?_, (I.n, true), by simp [wEnc], rfl⟩
      unfold ctOf
      simp only [toWT, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
        List.mem_singleton]
      exact Or.inr trivial
  · intro cl hcl
    obtain ⟨s, t, rfl, hs, hnd, _, hk'⟩ := hmem cl hcl
    refine ⟨wEnc_ne_nil s t hs, ?_⟩
    have := itemScope_wEnc s t hs hnd
    unfold itemScope at this
    rw [this]
    exact hk'
  · unfold ctOf
    simp only [List.length_append, List.length_map, List.length_range, List.length_singleton,
      toWT]
    have := PrepOK_filter_len I.C
    unfold WInst.totalWidth
    exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right this I.n) 1) (by omega)

end RingCSP.Group3W
