import PaperII.Spec.Batch8h

/-! `enc:bijection` (Part G): **the instructions of the data at a requested position are valid.**
For every `pc ∈ trCodeSet` every instruction of `insOf pc` carries, if any, a valid code of the
width of its prefix test (`InsValid`), so that instruction words are decoded uniquely. -/

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ}

lemma mem_codeLists_cons {L : ℕ} {Ls : List ℕ} {cs : List Codes.Code} (h : cs ∈ codeLists (L :: Ls)) :
    ∃ κ cs', cs = κ :: cs' ∧ κ ∈ Batch7.PF.codeSet L ∧ cs' ∈ codeLists Ls := by
  simp only [codeLists, Finset.mem_image, Finset.mem_product] at h
  obtain ⟨⟨κ, cs'⟩, ⟨h1, h2⟩, rfl⟩ := h
  exact ⟨κ, cs', rfl, h1, h2⟩

lemma obWidth_of_mem_pref {o1 o2 : Opnd} {L : ℕ} {i : Instr} (h : i ∈ obInstrs (.pref o1 o2 L)) :
    obWidth i.ob = L := by
  simp only [obInstrs, List.mem_append] at h
  rcases h with h | h
  · rcases o1 with ⟨_ | hm, _⟩ <;> simp at h; subst h; rfl
  · rcases o2 with ⟨_ | hm, _⟩ <;> simp at h; subst h; rfl

/-- **Valid codes give valid instructions.** -/
theorem instrsC_valid : ∀ (obs : List Oblig) (cs : List Codes.Code),
    cs ∈ codeLists ((prefTests obs).map fun e => e.2.2) → ∀ ins ∈ instrsC obs cs, InsValid ins
  | [], _, _, ins, h => by simp [instrsC] at h
  | .sread hm d v :: obs, cs, hcs, ins, h => by
    have hp : prefTests (.sread hm d v :: obs) = prefTests obs := by simp [prefTests]
    rw [hp] at hcs
    simp only [instrsC, List.mem_append, List.mem_map] at h
    rcases h with ⟨i, -, rfl⟩ | h
    · intro κ hκ; simp at hκ
    · exact instrsC_valid obs cs hcs ins h
  | .half o j bit :: obs, cs, hcs, ins, h => by
    have hp : prefTests (.half o j bit :: obs) = prefTests obs := by simp [prefTests]
    rw [hp] at hcs
    simp only [instrsC, List.mem_append, List.mem_map] at h
    rcases h with ⟨i, -, rfl⟩ | h
    · intro κ hκ; simp at hκ
    · exact instrsC_valid obs cs hcs ins h
  | .pref o1 o2 L :: obs, cs, hcs, ins, h => by
    have hp : prefTests (.pref o1 o2 L :: obs) = (o1, o2, L) :: prefTests obs := by simp [prefTests]
    rw [hp, List.map_cons] at hcs
    obtain ⟨κ, cs', rfl, hκ, hcs'⟩ := mem_codeLists_cons hcs
    simp only [instrsC, List.mem_append, List.mem_map, List.head?_cons, List.tail_cons] at h
    rcases h with ⟨i, hi, rfl⟩ | h
    · intro κ' hκ'
      simp only [Option.some.injEq] at hκ'
      subst hκ'
      rw [obWidth_of_mem_pref hi]; exact hκ
    · exact instrsC_valid obs cs' hcs' ins h

/-- **Every instruction of the data at a requested position is valid.** -/
theorem insOf_valid {pc : List TItem × List Codes.Code} (hpc : pc ∈ trCodeSet x C) :
    ∀ ins ∈ insOf (x := x) (C := C) pc, InsValid ins := by
  obtain ⟨t, cs⟩ := pc
  simp only [trCodeSet, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq] at hpc
  obtain ⟨t', -, cs', hcs', rfl, rfl⟩ := hpc
  unfold insOf prefLs at *
  simp only at hcs' ⊢
  split at hcs'
  · next obs bits h => exact instrsC_valid obs cs' hcs'
  · simp

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.insOf_valid
