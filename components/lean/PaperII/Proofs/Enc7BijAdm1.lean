import PaperII.Proofs.Enc7BijRecv

/-! `enc:bijection-fixed`, admissibility: counts and lengths of messages over sets of channels are
bounded by the sent links (for any local system). -/

namespace PaperII.Batch7.Proofs.Bij

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.Proofs

open Classical

noncomputable section

namespace LS

variable {nU : ℕ} (L : Loc.LocalSystem nU) (t : L.Term)

/-- The links sent by a term. -/
def SL : Finset L.Link := Finset.univ.filter fun ψ => (L.pay ψ (t (L.snd ψ))).isSome

/-- The payload length of a link. -/
def plen (ψ : L.Link) : ℕ := ((L.pay ψ (t (L.snd ψ))).getD []).length

lemma filter_eq_inter (γ : L.Chan) :
    ((L.potLinks γ).filter fun ψ => (L.pay ψ (t (L.snd ψ))).isSome) = L.potLinks γ ∩ SL L t := by
  ext ψ
  rw [Finset.mem_filter, Finset.mem_inter]
  unfold SL
  rw [Finset.mem_filter]
  exact ⟨fun h => ⟨h.1, Finset.mem_univ _, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

lemma cnt_eq (γ : L.Chan) : (L.outer t).cnt γ = (L.potLinks γ ∩ SL L t).card := by
  show (L.msg t γ).card = _
  unfold Loc.LocalSystem.msg
  rw [Finset.card_image_of_injOn (fun a _ b _ h => (Prod.mk.inj h).1), filter_eq_inter]

lemma len_eq (γ : L.Chan) : (L.outer t).len γ = ∑ ψ ∈ L.potLinks γ ∩ SL L t, plen L t ψ := by
  show ∑ e ∈ L.msg t γ, e.2.length = _
  unfold Loc.LocalSystem.msg
  rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1), filter_eq_inter]
  rfl

lemma mem_potLinks {γ : L.Chan} {ψ : L.Link} :
    ψ ∈ L.potLinks γ ↔ L.ty ψ = γ.1.2.2 ∧ L.blk (L.snd ψ) = γ.1.1 ∧ L.blk (L.rcv ψ) = γ.1.2.1 := by
  unfold Loc.LocalSystem.potLinks
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma potLinks_disj (γ γ' : L.Chan) (h : γ ≠ γ') : Disjoint (L.potLinks γ) (L.potLinks γ') := by
  rw [Finset.disjoint_left]
  intro ψ h1 h2
  rw [mem_potLinks] at h1 h2
  apply h
  apply Subtype.ext
  ext
  · rw [← h1.2.1, ← h2.2.1]
  · rw [← h1.2.2, ← h2.2.2]
  · rw [← h1.1, ← h2.1]

lemma sum_cnt_le (S : Finset L.Chan) (P : L.Link → Prop)
    (hP : ∀ γ ∈ S, ∀ ψ ∈ L.potLinks γ, P ψ) :
    ∑ γ ∈ S, (L.outer t).cnt γ ≤ ((SL L t).filter P).card := by
  rw [Finset.sum_congr rfl fun γ _ => cnt_eq L t γ]
  rw [← Finset.card_biUnion (fun γ _ γ' _ h =>
    Finset.disjoint_of_subset_left Finset.inter_subset_left
      (Finset.disjoint_of_subset_right Finset.inter_subset_left (potLinks_disj L γ γ' h)))]
  refine Finset.card_le_card fun ψ hψ => ?_
  obtain ⟨γ, hγ, hψ⟩ := Finset.mem_biUnion.1 hψ
  rw [Finset.mem_inter] at hψ
  exact Finset.mem_filter.2 ⟨hψ.2, hP γ hγ ψ hψ.1⟩

lemma sum_len_le (S : Finset L.Chan) (P : L.Link → Prop)
    (hP : ∀ γ ∈ S, ∀ ψ ∈ L.potLinks γ, P ψ) :
    ∑ γ ∈ S, (L.outer t).len γ ≤ ∑ ψ ∈ (SL L t).filter P, plen L t ψ := by
  rw [Finset.sum_congr rfl fun γ _ => len_eq L t γ]
  rw [← Finset.sum_biUnion (fun γ _ γ' _ h =>
    Finset.disjoint_of_subset_left Finset.inter_subset_left
      (Finset.disjoint_of_subset_right Finset.inter_subset_left (potLinks_disj L γ γ' h)))]
  refine Finset.sum_le_sum_of_subset fun ψ hψ => ?_
  obtain ⟨γ, hγ, hψ⟩ := Finset.mem_biUnion.1 hψ
  rw [Finset.mem_inter] at hψ
  exact Finset.mem_filter.2 ⟨hψ.2, hP γ hγ ψ hψ.1⟩

/-- A count of sent links by cells: at most `m` per cell meeting `Q`. -/
lemma card_by_cells (P : L.Link → Prop) (Q : L.Cell → Prop) (f : L.Link → L.Cell)
    (hf : ∀ ψ ∈ (SL L t).filter P, Q (f ψ)) (m : ℕ)
    (hm : ∀ δ, Q δ → (((SL L t).filter P).filter fun ψ => f ψ = δ).card ≤ m) :
    ((SL L t).filter P).card ≤ m * (Finset.univ.filter Q).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ.filter Q)
    (fun ψ hψ => Finset.mem_filter.2 ⟨Finset.mem_univ _, hf ψ hψ⟩)]
  rw [mul_comm]
  refine (Finset.sum_le_sum fun δ hδ => hm δ (Finset.mem_filter.1 hδ).2).trans ?_
  rw [Finset.sum_const, smul_eq_mul]

end LS

end

end PaperII.Batch7.Proofs.Bij
