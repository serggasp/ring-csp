import PaperII.Proofs.Enc8BijGAdmGen

/-! `enc:bijection` (Part G): **channel totals are bounded by link totals.** The counts (lengths) of
the channels whose type satisfies a predicate add up to at most the number (total payload length)
of the paid links of such types: every paid link lies in at most one channel. -/

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {nU : ℕ} (L : Loc.LocalSystem nU)

/-- The paid links whose type satisfies `P`. -/
def paidP (t : L.Term) (P : L.Ty → Prop) : Finset L.Link :=
  univ.filter fun ψ => P (L.ty ψ) ∧ (L.pay ψ (t (L.snd ψ))).isSome

lemma paidOn_disj (t : L.Term) {γ γ' : L.Chan} (h : γ ≠ γ') : Disjoint (paidOn L t γ) (paidOn L t γ') := by
  rw [Finset.disjoint_left]
  intro ψ h1 h2
  rw [mem_paidOn] at h1 h2
  apply h
  apply Subtype.ext
  obtain ⟨⟨a, b, c⟩, _⟩ := γ
  obtain ⟨⟨a', b', c'⟩, _⟩ := γ'
  simp only at h1 h2 ⊢
  rw [← h1.1, ← h2.1, ← h1.2.1, ← h2.2.1, ← h1.2.2.1, ← h2.2.2.1]

lemma biUnion_paidOn_sub (t : L.Term) (P : L.Ty → Prop) :
    (univ.filter fun γ : L.Chan => P γ.1.2.2).biUnion (paidOn L t) ⊆ paidP L t P := by
  intro ψ hψ
  simp only [mem_biUnion, mem_filter, mem_univ, true_and] at hψ
  obtain ⟨γ, hP, hψ⟩ := hψ
  rw [mem_paidOn] at hψ
  simp only [paidP, mem_filter, mem_univ, true_and]
  exact ⟨hψ.1 ▸ hP, hψ.2.2.2⟩

/-- **The channel counts of a set of types are at most the number of paid links of those types.** -/
theorem sum_cnt_le (t : L.Term) (P : L.Ty → Prop) :
    ∑ γ ∈ univ.filter (fun γ : L.Chan => P γ.1.2.2), (L.outer t).cnt γ ≤ (paidP L t P).card := by
  simp only [cnt_eq]
  rw [← card_biUnion fun γ _ γ' _ h => paidOn_disj L t h]
  exact card_le_card (biUnion_paidOn_sub L t P)

/-- **The channel lengths of a set of types are at most the total payload of the paid links of
those types.** -/
theorem sum_len_le (t : L.Term) (P : L.Ty → Prop) :
    ∑ γ ∈ univ.filter (fun γ : L.Chan => P γ.1.2.2), (L.outer t).len γ ≤
      ∑ ψ ∈ paidP L t P, plen L t ψ := by
  simp only [len_eq]
  rw [← sum_biUnion fun γ _ γ' _ h => paidOn_disj L t h]
  exact sum_le_sum_of_subset (biUnion_paidOn_sub L t P)

end

end PaperII.Batch8.G.BijG
