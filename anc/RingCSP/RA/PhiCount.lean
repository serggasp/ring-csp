module

public import RingCSP.RA.PreEnc

@[expose] public section

namespace RingCSP.RA

open RingCSP.Front

private theorem PhiCount_exists_mem_map {α β : Type} (l : List α) (f : α → β) (P : β → Prop) :
    (∃ x ∈ l.map f, P x) ↔ ∃ y ∈ l, P (f y) := by
  constructor
  · rintro ⟨x, hx, hp⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact ⟨y, hy, hp⟩
  · rintro ⟨y, hy, hp⟩
    exact ⟨f y, List.mem_map_of_mem hy, hp⟩

private theorem PhiCount_sat_iff (F : RingCSPSpec.Formula) (a : Fin (nVars F + 2) → Bool) :
    (∀ C ∈ phiOf F, ∃ l ∈ C, a l.1 = l.2) ↔
      (a ⟨nVars F, by omega⟩ = true ∧ a ⟨nVars F + 1, by omega⟩ = true) ∧
      (ren F).eval (fun v => if h : v < nVars F then a (Fin.castLE (by omega) ⟨v, h⟩) else false)
        = true := by
  have hWF := ren_WF F
  simp only [phiOf, pad2, List.forall_mem_map, PhiCount_exists_mem_map, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, RCNF.eval, RCNF.clauseEval, List.all_eq_true,
    List.any_eq_true, beq_iff_eq]
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · obtain ⟨l, hl, he⟩ := h _ (Or.inr (Or.inl rfl))
      simp only [List.mem_singleton] at hl; subst hl
      simpa [Fin.ofNat, Nat.mod_eq_of_lt (show nVars F < nVars F + 2 by omega)] using he
    · obtain ⟨l, hl, he⟩ := h _ (Or.inr (Or.inr rfl))
      simp only [List.mem_singleton] at hl; subst hl
      simpa [Fin.ofNat, Nat.mod_eq_of_lt (show nVars F + 1 < nVars F + 2 by omega)] using he
    · intro cl hcl
      obtain ⟨l, hl, he⟩ := h cl (Or.inl hcl)
      have hlt := hWF cl hcl l hl
      refine ⟨l, hl, ?_⟩
      simp only [hlt, ↓reduceDIte]
      convert he using 2
      ext; simp [Fin.ofNat, Nat.mod_eq_of_lt (show l.1 < nVars F + 2 by omega)]
  · rintro ⟨⟨h1, h2⟩, h⟩ C hC
    rcases hC with hC | hC | hC
    · obtain ⟨l, hl, he⟩ := h C hC
      have hlt := hWF C hC l hl
      refine ⟨l, hl, ?_⟩
      simp only [hlt, ↓reduceDIte] at he
      convert he using 2
      ext; simp [Fin.ofNat, Nat.mod_eq_of_lt (show l.1 < nVars F + 2 by omega)]
    · subst hC
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      simpa [Fin.ofNat, Nat.mod_eq_of_lt (show nVars F < nVars F + 2 by omega)] using h1
    · subst hC
      refine ⟨_, List.mem_singleton_self _, ?_⟩
      simpa [Fin.ofNat, Nat.mod_eq_of_lt (show nVars F + 1 < nVars F + 2 by omega)] using h2

theorem numSat_phiOf (F : RingCSPSpec.Formula) : SatK.numSat (phiOf F) = RingCSPSpec.countSat F := by
  rw [countSat_eq_numSat, SatK.numSat, RCNF.numSat]
  refine Finset.card_bij' (fun a _ => fun i : Fin (nVars F) => a (Fin.castLE (by omega) i))
    (fun b _ => fun i : Fin (nVars F + 2) => if h : i.val < nVars F then b ⟨i, h⟩ else true) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ((PhiCount_sat_iff F a).1 ha).2
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    refine (PhiCount_sat_iff F
      (fun i : Fin (nVars F + 2) => if h : i.val < nVars F then b ⟨i, h⟩ else true)).2 ?_
    refine ⟨⟨by simp, by simp⟩, ?_⟩
    convert hb using 3 with v
    by_cases hv : v < nVars F <;> simp [hv]
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨⟨h1, h2⟩, -⟩ := (PhiCount_sat_iff F a).1 ha
    funext i
    by_cases h : i.val < nVars F
    · simp [h]
    · simp only [h, dite_false]
      have : i.val = nVars F ∨ i.val = nVars F + 1 := by omega
      rcases this with e | e
      · rw [← h1]; congr 1; ext; exact e.symm
      · rw [← h2]; congr 1; ext; exact e.symm
  · intro b _
    funext i
    simp

end RingCSP.RA
