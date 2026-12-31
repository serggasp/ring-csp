import PaperII.Proofs.Enc8BijGTrReq
import PaperII.Proofs.Enc8BijGTrEnc

/-! `enc:bijection` (Part G): **the count of the base kind of the trial system.** The paid *base* links
of a trial term are those `(s, q)` whose position value carries a transcript: at most twice the
number of such positions; for the encoding of a trial term, at most `2|Req| ≤ 2(k_* + H_𝔟 + |S|)`,
hence at most `2q_max` under `RowHyp`. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {S : List (Row (keyData x C))}

/-- The key of a *base* link. -/
def baseKey {m : ℕ} : RL x C b m → Option (ℕ × Fin (M0 (params x) b))
  | .base s q => some (sideN s, q)
  | _ => none

lemma kind6_base {m : ℕ} (l : RL x C b m) (h : kindT (tyR l) = 6) :
    ∃ s q, l = .base s q := by
  cases l with
  | base s q => exact ⟨s, q, rfl⟩
  | _ => simp [tyR, tyMk, kindT] at h

lemma paid_base (t : (Ltr b S).Term) (ψ : (Ltr b S).Link) (s : Side) (q : Fin (M0 (params x) b))
    (hψ : ψ.1 = .base s q) :
    (Ltr b S).pay ψ (t ((Ltr b S).snd ψ)) = payPos s (posvOf t q) := by
  obtain ⟨l, hl⟩ := ψ
  simp only at hψ
  subst hψ
  rfl

lemma sideN_lt (s : Side) : sideN s < 2 := by cases s <;> simp [sideN]

/-- **The base kind of a trial term: count.** -/
theorem trial_base_cnt (t : (Ltr b S).Term) :
    ∑ γ ∈ univ.filter (fun γ : (Ltr b S).Chan => kindT γ.1.2.2 = 6), ((Ltr b S).outer t).cnt γ ≤
      2 * (univ.filter fun q => ((posvOf t q).2).isSome).card := by
  have h1 := sum_cnt_le (Ltr b S) t (fun ϑ => kindT ϑ = 6)
  refine le_trans (by convert h1 using 2; ext γ; simp) ?_
  let T := range 2 ×ˢ (univ.filter fun q => ((posvOf t q).2).isSome)
  have hT : T.card = 2 * (univ.filter fun q => ((posvOf t q).2).isSome).card := by
    simp [T, card_product]
  rw [← hT, ← card_map (Function.Embedding.some (α := ℕ × Fin (M0 (params x) b)))]
  refine card_le_card_of_injOn (fun ψ => baseKey ψ.1) ?_ ?_
  · intro ψ hψ
    simp only [paidP, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hψ
    obtain ⟨s, q, hq⟩ := kind6_base ψ.1 hψ.1
    have hp := hψ.2
    rw [paid_base t ψ s q hq] at hp
    simp only [payPos, Option.isSome_map] at hp
    simp only [mem_coe, mem_map, Function.Embedding.some_apply]
    refine ⟨(sideN s, q), ?_, by rw [hq]; rfl⟩
    simp only [T, mem_product, mem_range, mem_filter, mem_univ, true_and]
    exact ⟨sideN_lt s, hp⟩
  · intro ψ hψ ψ' hψ' he
    simp only [paidP, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hψ hψ'
    obtain ⟨s, q, hq⟩ := kind6_base ψ.1 hψ.1
    obtain ⟨s', q', hq'⟩ := kind6_base ψ'.1 hψ'.1
    simp only [hq, hq', baseKey, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨hs, rfl⟩ := he
    have := sideN_inj hs
    subst this
    exact Subtype.ext (hq.trans hq'.symm)

lemma card_Req_le (τ : TrialTerm (keyData x C) (params x) S) :
    τ.Req.card ≤ τ.M.card + ∑ k, (τ.Y k).card := by
  unfold TrialTerm.Req
  exact (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)

/-- **The base kind of the encoding of a trial term: count at most `2|Req|`.** -/
theorem encT_base_cnt {B : ℕ} (hH : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x))
    (τ : TrialTerm (keyData x C) (params x) S) (hc : CondD b τ) :
    ∑ γ ∈ univ.filter (fun γ : (Ltr b S).Chan => kindT γ.1.2.2 = 6),
      ((Ltr b S).outer (encT b hb τ)).cnt γ ≤ 2 * τ.Req.card := by
  refine (trial_base_cnt _).trans (Nat.mul_le_mul_left _ ?_)
  rw [posvOf_encT]
  refine card_le_card_of_injOn (posOf b) ?_ (fun q _ q' _ e => Enc8PayloadG.posOf_inj e)
  intro q hq
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hq
  exact (pvT_isSome hH hc q).1 hq

/-- **Under `RowHyp`, `2|Req| ≤ 2q_max` (numbers at `μ' = 0`).** -/
theorem req_le_qmax (τ : TrialTerm (keyData x C) (params x) S)
    (hc : τ.Cond b S (numsG x C b 0).Rpf) (hS : RowHyp (P := params x) b S) :
    2 * τ.Req.card ≤ 2 * (numsG x C b 0).qmax := by
  refine Nat.mul_le_mul_left _ ((card_Req_le τ).trans ?_)
  obtain ⟨-, hM, -, -, -, hY, -⟩ := hc
  have hS1 := hS.1
  simp only [numsG, nums]
  omega

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.trial_base_cnt
#print axioms PaperII.Batch8.G.BijG.encT_base_cnt
#print axioms PaperII.Batch8.G.BijG.req_le_qmax
