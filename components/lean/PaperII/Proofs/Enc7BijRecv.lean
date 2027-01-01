import PaperII.Proofs.Enc7TreePart
import PaperII.Proofs.Enc7Payload

/-! `enc:bijection-fixed`, first step: the payloads received by a vertex in a term of `ℒ_{F,𝔛}`
are those of the raw vertex values (`rcEz`, `rcAz`). -/

namespace PaperII.Batch7.Proofs.Bij

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.Proofs PaperII.Batch7.Proofs.TreePart

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ}

/-- The raw vertex values of a term. -/
abbrev zOf (tm : (δ : Cell x) → LV x C δ) : Fin (nV x) → Prim x C × Comp x C :=
  fun w => ((tm (.inl w) : LV x C (.inl w)) : VVal (C := C) w).1

/-- The received payloads of a term at a cell. -/
abbrev rcOf (tm : (δ : Cell x) → LV x C δ) (δ : Cell x) : Recv δ :=
  fun ψ => pay x C ψ.1 (tm (snd x ψ.1))

lemma recvE_eq (tm : (δ : Cell x) → LV x C δ) (v : Fin (nV x)) :
    recvE (rcOf tm (.inl v)) = rcEz (zOf tm) v := by
  funext e
  unfold recvE rcEz
  by_cases hc : IsCopy x e
  · simp [hc]
  · rw [dif_pos hc]
    by_cases he : (ends x e).2 = v
    · have h2 : rcv x (edgeLink e hc) = (Sum.inl v : Cell x) := by
        simp [rcv, edgeLink, he]
      rw [dif_pos h2, if_pos ⟨hc, he⟩]
      rfl
    · have h2 : ¬ rcv x (edgeLink e hc) = (Sum.inl v : Cell x) := by
        simp [rcv, edgeLink, he]
      rw [dif_neg h2, if_neg (fun h => he h.2)]

lemma recvA_eq (tm : (δ : Cell x) → LV x C δ) (v : Fin (nV x)) :
    recvA (rcOf tm (.inl v)) = rcAz (zOf tm) v := by
  ext q
  rw [mem_rcAz]
  unfold recvA
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨⟨l, hl⟩, hr⟩, ⟨⟨kk, w, p, hψ⟩, hs⟩, rfl⟩
    simp only at hψ
    subst hψ
    have hp : p = v := by simpa [rcv] using hr
    subst hp
    have hptr := asm_pay_spec tm kk w p hl hs
    refine ⟨kk, w, hl, hptr, ?_⟩
    simp only [rcOf, pay, hptr, if_true]
    rfl
  · rintro ⟨kk, w, hl, hptr, rfl⟩
    have hr : rcv x (⟨.inr (.inr (kk, w, v)), hl⟩ : Link x) = (Sum.inl v : Cell x) := rfl
    have hs : (pay x C ⟨.inr (.inr (kk, w, v)), hl⟩
        (tm (snd x ⟨.inr (.inr (kk, w, v)), hl⟩))).isSome = true := by
      show (if (zOf tm w).2.ptr = some (v, kk) then _ else none).isSome = true
      rw [if_pos hptr]; rfl
    refine ⟨⟨⟨.inr (.inr (kk, w, v)), hl⟩, hr⟩, ⟨⟨kk, w, v, rfl⟩, ?_⟩, ?_⟩
    · exact hs
    · show (w, (kk : ℕ), ((if (zOf tm w).2.ptr = some (v, kk) then _ else none).getD [])) = _
      rw [if_pos hptr]
      rfl

end

end PaperII.Batch7.Proofs.Bij
