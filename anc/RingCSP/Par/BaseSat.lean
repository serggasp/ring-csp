module

public import RingCSP.Par.Pairs

@[expose] public section

namespace RingCSP.Par

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecParity

theorem sat_baseClauses {n : ℕ} (a : ℕ) (ha : 2 ≤ a) (G : SimpleGraph (Fin n)) (r : Fin n)
    (φ : Fin (a * n) → Bool) :
    (∀ cl ∈ baseClauses a ha G r, ∃ l ∈ cl, φ l.1 = l.2) ↔
      φ (vIdx a 0 (by omega) r) = true ∧ φ (vIdx a 1 (by omega) r) = false ∧
      (∀ v, φ (vIdx a 0 (by omega) v) = false → φ (vIdx a 1 (by omega) v) = false) ∧
      ∀ u v, G.Adj u v → φ (vIdx a 0 (by omega) u) = true → φ (vIdx a 0 (by omega) v) = true →
        φ (vIdx a 1 (by omega) u) = φ (vIdx a 1 (by omega) v) := by
  classical
  constructor
  · intro hx
    have h1 := hx [(vIdx a 0 (by omega) r, true)] (by simp [baseClauses])
    have h2 := hx [(vIdx a 1 (by omega) r, false)] (by simp [baseClauses])
    have hv : ∀ v, φ (vIdx a 0 (by omega) v) = false → φ (vIdx a 1 (by omega) v) = false := by
      intro v hv0
      have hmem : [(vIdx a 0 (by omega) v, true), (vIdx a 1 (by omega) v, false)] ∈
          baseClauses a ha G r := by
        unfold baseClauses
        apply List.mem_append_left
        apply List.mem_append_right
        exact List.mem_map.2 ⟨v, List.mem_finRange v, rfl⟩
      obtain ⟨l, hl, hφ⟩ := hx _ hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · simp_all
      · simpa using hφ
    have key : ∀ u v : Fin n, G.Adj u v → φ (vIdx a 0 (by omega) u) = true →
        φ (vIdx a 0 (by omega) v) = true → φ (vIdx a 1 (by omega) u) = true →
        φ (vIdx a 1 (by omega) v) = false → False := by
      intro u v huv hu hv' h3 h4
      have hmem : [(vIdx a 0 (by omega) u, false), (vIdx a 0 (by omega) v, false),
          (vIdx a 1 (by omega) u, false), (vIdx a 1 (by omega) v, true)] ∈
          baseClauses a ha G r := by
        unfold baseClauses
        apply List.mem_append_right
        exact List.mem_map.2 ⟨(u, v), (mem_adjPairs G (u, v)).2 huv, rfl⟩
      obtain ⟨l, hl, hφ⟩ := hx _ hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;> simp_all
    have hadj : ∀ u v, G.Adj u v → φ (vIdx a 0 (by omega) u) = true →
        φ (vIdx a 0 (by omega) v) = true →
        φ (vIdx a 1 (by omega) u) = φ (vIdx a 1 (by omega) v) := by
      intro u v huv hu hv'
      have k1 : φ (vIdx a 1 (by omega) u) = true → φ (vIdx a 1 (by omega) v) = false → False :=
        fun h3 h4 => key u v huv hu hv' h3 h4
      have k2 : φ (vIdx a 1 (by omega) v) = true → φ (vIdx a 1 (by omega) u) = false → False :=
        fun h3 h4 => key v u huv.symm hv' hu h3 h4
      by_cases h5 : φ (vIdx a 1 (by omega) u) = true <;>
        by_cases h6 : φ (vIdx a 1 (by omega) v) = true
      · simp [h5, h6]
      · exact (k1 h5 (by simpa using h6)).elim
      · exact (k2 h6 (by simpa using h5)).elim
      · simp only [Bool.not_eq_true] at h5 h6
        rw [h5, h6]
    exact ⟨by simpa using h1, by simpa using h2, hv, hadj⟩
  · rintro ⟨h1, h2, h3, h4⟩ cl hcl
    simp only [baseClauses, List.mem_append, List.mem_map, List.mem_finRange, true_and,
      List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with ((rfl | rfl) | ⟨v, rfl⟩) | ⟨p, hp, rfl⟩
    · exact ⟨(vIdx a 0 (by omega) r, true), by simp, by simpa using h1⟩
    · exact ⟨(vIdx a 1 (by omega) r, false), by simp, by simpa using h2⟩
    · by_cases hv0 : φ (vIdx a 0 (by omega) v) = true
      · exact ⟨(vIdx a 0 (by omega) v, true), by simp, by simpa using hv0⟩
      · have hf : φ (vIdx a 0 (by omega) v) = false := by simpa using hv0
        exact ⟨(vIdx a 1 (by omega) v, false), by simp, by simp [h3 v hf]⟩
    · rw [mem_adjPairs] at hp
      by_cases hu : φ (vIdx a 0 (by omega) p.1) = true
      · by_cases hw : φ (vIdx a 0 (by omega) p.2) = true
        · have e := h4 p.1 p.2 hp hu hw
          by_cases hc : φ (vIdx a 1 (by omega) p.1) = true
          · exact ⟨(vIdx a 1 (by omega) p.2, true), by simp, by simp [← e, hc]⟩
          · have hf : φ (vIdx a 1 (by omega) p.1) = false := by simpa using hc
            exact ⟨(vIdx a 1 (by omega) p.1, false), by simp, by simp [hf]⟩
        · have hf : φ (vIdx a 0 (by omega) p.2) = false := by simpa using hw
          exact ⟨(vIdx a 0 (by omega) p.2, false), by simp, by simp [hf]⟩
      · have hf : φ (vIdx a 0 (by omega) p.1) = false := by simpa using hu
        exact ⟨(vIdx a 0 (by omega) p.1, false), by simp, by simp [hf]⟩
end RingCSP.Par
