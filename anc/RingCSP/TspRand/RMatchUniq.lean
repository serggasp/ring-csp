module

public import RingCSP.TspRand.RDefs
public import RingCSP.TspRand.RCode

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp

theorem RMatchUniq_tZ_pos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ tZ n := by
  unfold tZ
  rcases h : (List.range (n + 1)).find? (fun z => decide (n ≤ z ^ 3)) with _ | a
  · simp only [Option.getD_none]
    exact hn
  · have ha := List.find?_some h
    simp only [decide_eq_true_eq] at ha
    simp only [Option.getD_some]
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0
      simp at ha
      omega
    · exact h0

theorem RMatchUniq_mem_rDom (P : Digraph) (p q i : ℕ) (c : Bool) (hi : i < P.arcs.length)
    (h1 : (arcAt P i).1 % tZ P.n = p) (h2 : (arcAt P i).2 % tZ P.n = q) :
    (i, c) ∈ rDom P p q := by
  unfold rDom
  simp only [List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq]
  refine ⟨i, ⟨hi, h1, h2⟩, ?_⟩
  cases c <;> simp

theorem RMatchUniq_arc_idx (P : Digraph) (s : Fin P.n → Fin P.n) (κ : Fin P.n → Bool)
    (hc : ColCover P s κ) (v : Fin P.n) :
    ∃ i, i < P.arcs.length ∧ arcAt P i = ((v : ℕ), (s v : ℕ)) := by
  obtain ⟨w, hw⟩ := hc.1 v
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hw
  refine ⟨i, hi, ?_⟩
  simp [arcAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, he]

/-- **M06.** -/
theorem match_cover_unique (P : Digraph) (hwf : P.WellFormed) (r : List ℕ) (φ : ℕ → ℕ)
    (s s' : Fin P.n → Fin P.n) (κ κ' : Fin P.n → Bool) (hc : ColCover P s κ)
    (hc' : ColCover P s' κ') (hm : RMatch P r φ s κ) (hm' : RMatch P r φ s' κ') :
    s = s' ∧ κ = κ' := by
  have hsame : ∀ v : Fin P.n, s' v = s v ∧ κ' v = κ v := by
    intro v
    have hz : 1 ≤ tZ P.n := RMatchUniq_tZ_pos P.n (by have := v.2; omega)
    have hb : ((v : ℕ) % tZ P.n, (s v : ℕ) % tZ P.n) ∈ rBList (tZ P.n) := by
      rw [rBList_mem]
      exact ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩
    obtain ⟨i, hi, hiv⟩ := RMatchUniq_arc_idx P s κ hc v
    -- the same block code gives equal blocks of the two covers
    obtain ⟨L, hL, hLf⟩ := hm _ hb
    obtain ⟨L', hL', hLf'⟩ := hm' _ hb
    rw [hL] at hL'
    cases hL'
    -- the pair `(i, κ v)` lies in the block of the first cover
    have hmem : (i, κ v) ∈ coverBlock P s κ ((v : ℕ) % tZ P.n, (s v : ℕ) % tZ P.n) := by
      unfold coverBlock
      rw [Finset.mem_filter, List.mem_toFinset]
      exact ⟨RMatchUniq_mem_rDom P _ _ i (κ v) hi (by rw [hiv]) (by rw [hiv]), v, hiv, rfl⟩
    rw [← hLf, hLf'] at hmem
    obtain ⟨_, ⟨v', hv', hk'⟩⟩ := Finset.mem_filter.1 hmem
    have hv'' : ((v : ℕ), (s v : ℕ)) = ((v' : ℕ), (s' v' : ℕ)) := by
      rw [← hiv]
      exact hv'
    have hvv : v' = v := Fin.ext (Prod.mk.inj hv'').1.symm
    have hs2 : s v = s' v' := Fin.ext (Prod.mk.inj hv'').2
    have hk2 : κ v = κ' v' := hk'
    rw [hvv] at hs2 hk2
    exact ⟨hs2.symm, hk2.symm⟩
  refine ⟨funext fun v => (hsame v).1.symm, funext fun v => (hsame v).2.symm⟩

/-- **M06.** -/
theorem match_phi_unique (P : Digraph) (r : List ℕ) (φ φ' : ℕ → ℕ) (hφ : ∀ x, φ x ≤ 1)
    (hφ' : ∀ x, φ' x ≤ 1) (s : Fin P.n → Fin P.n) (κ : Fin P.n → Bool) (hm : RMatch P r φ s κ)
    (hm' : RMatch P r φ' s κ) : ∀ x < rNv P r, φ x = φ' x := by
  intro x hx
  obtain ⟨b, hb, i, hi, rfl⟩ := rOff_cover P r x hx
  obtain ⟨L, hL, hLf⟩ := hm b hb
  obtain ⟨L', hL', hLf'⟩ := hm' b hb
  exact rBSet_inj P r φ φ' hφ hφ' b L L' hL hL' (by rw [hLf, hLf']) i hi

end RingCSP.TspRand
