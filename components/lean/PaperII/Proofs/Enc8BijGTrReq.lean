import PaperII.Proofs.Enc8BijGAdmLinks
import PaperII.Proofs.Enc8PayloadG12

/-! `enc:bijection` (Part G): **the request kind of the trial system.** The paid *request* links of a
trial term are those `(ς, q)` with `pos(q) ∈ Y_ς`; they number at most `Σ_ς |Y_ς|` and carry empty
payloads. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {S : List (Row (keyData x C))}

/-- The row of a trial term at `ς`. -/
def rowT (t : (Ltr b S).Term) (ς : Fin S.length) : Row (keyData x C) :=
  t (.inr (.inr (.inr (.inr (.inl ς)))))

/-- The key of a *request* link. -/
def reqKey {m : ℕ} : RL x C b m → Option (Fin m × (Fin (keyData x C).n × Fin (keyData x C).n))
  | .request ς q => some (ς, posOf b q)
  | _ => none

lemma kind5_req {m : ℕ} (l : RL x C b m) (h : kindT (tyR l) = 5) :
    ∃ ς q, l = .request ς q := by
  cases l with
  | request ς q => exact ⟨ς, q, rfl⟩
  | _ => simp [tyR, tyMk, kindT] at h

lemma paid_req (t : (Ltr b S).Term) (ψ : (Ltr b S).Link) (ς : Fin S.length) (q : Fin (M0 (params x) b))
    (hψ : ψ.1 = .request ς q) :
    (Ltr b S).pay ψ (t ((Ltr b S).snd ψ)) = payRow q (rowT t ς) := by
  obtain ⟨l, hl⟩ := ψ
  simp only at hψ
  subst hψ
  rfl

/-- **The request kind of a trial term: count.** -/
theorem trial_req_cnt (t : (Ltr b S).Term) :
    ∑ γ ∈ univ.filter (fun γ : (Ltr b S).Chan => kindT γ.1.2.2 = 5), ((Ltr b S).outer t).cnt γ ≤
      ∑ ς, (rowT t ς).card := by
  have h1 := sum_cnt_le (Ltr b S) t (fun ϑ => kindT ϑ = 5)
  refine le_trans (by convert h1 using 2; ext γ; simp) ?_
  let T : Finset (Fin S.length × (Fin (keyData x C).n × Fin (keyData x C).n)) :=
    univ.biUnion fun ς => (rowT t ς).image fun p => (ς, p)
  have hT : T.card ≤ ∑ ς, (rowT t ς).card :=
    card_biUnion_le.trans (sum_le_sum fun ς _ => card_image_le)
  refine le_trans ?_ ((card_map (Function.Embedding.some)).le.trans hT)
  refine card_le_card_of_injOn (fun ψ => reqKey ψ.1) ?_ ?_
  · intro ψ hψ
    simp only [paidP, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hψ
    obtain ⟨ς, q, hq⟩ := kind5_req ψ.1 hψ.1
    have hp := hψ.2
    rw [paid_req t ψ ς q hq] at hp
    simp only [payRow] at hp
    split_ifs at hp with hm
    · simp only [mem_coe, mem_map, Function.Embedding.some_apply, Option.some.injEq]
      refine ⟨(ς, posOf b q), ?_, by rw [hq]; rfl⟩
      simp only [T, mem_biUnion, mem_univ, true_and, mem_image]
      exact ⟨ς, posOf b q, hm, rfl⟩
    · simp at hp
  · intro ψ hψ ψ' hψ' he
    simp only [paidP, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hψ hψ'
    obtain ⟨ς, q, hq⟩ := kind5_req ψ.1 hψ.1
    obtain ⟨ς', q', hq'⟩ := kind5_req ψ'.1 hψ'.1
    simp only [hq, hq', reqKey, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    have := Enc8PayloadG.posOf_inj he
    subst this
    exact Subtype.ext (hq.trans hq'.symm)

/-- **The request kind of a trial term: length `0`.** -/
theorem trial_req_len (t : (Ltr b S).Term) :
    ∑ γ ∈ univ.filter (fun γ : (Ltr b S).Chan => kindT γ.1.2.2 = 5), ((Ltr b S).outer t).len γ = 0 := by
  have h1 := sum_len_le (Ltr b S) t (fun ϑ => kindT ϑ = 5)
  refine Nat.eq_zero_of_le_zero (le_trans (by convert h1 using 2; ext γ; simp) ?_)
  refine le_of_eq (sum_eq_zero fun ψ hψ => ?_)
  simp only [paidP, mem_filter, mem_univ, true_and] at hψ
  obtain ⟨ς, q, hq⟩ := kind5_req ψ.1 hψ.1
  simp only [plen, paid_req t ψ ς q hq, payRow]
  split_ifs <;> rfl

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.trial_req_cnt
#print axioms PaperII.Batch8.G.BijG.trial_req_len
