import PaperII.Proofs.Enc8BijGTrLenA
import PaperII.Proofs.Enc8BijGTrBase

/-! `enc:bijection` (Part G): **the length of the base kind of the trial encodings.** The paid
*base* links of a trial term are the pairs `(s, q)` whose position value carries a transcript, and
the two sides together carry the instruction word of that transcript; so the base kind has at most
the sum over the requested positions of their instruction words, which is at most
`|Req| (I_0 + 6c_tr λ + 4c_0(h+1)) + 4R_pf ≤ q_max I_0 + 2b_pf = I_max`. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C B : ℕ} {b : ExtBranch (keyData x C)} {S : List (Row (keyData x C))}

lemma univ_side : (univ : Finset Side) = {.tl, .hd} := by
  ext s; cases s <;> simp

/-- The two sides of an instruction list together give its word. -/
lemma word_sides (l : List InsC) :
    (insListWord (l.filter fun ins => decide (ins.1.side = .tl))).length +
      (insListWord (l.filter fun ins => decide (ins.1.side = .hd))).length = (insListWord l).length := by
  simp only [Enc8PayloadG.insListWord_length]
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases a with ⟨⟨s, lvl, ob⟩, c⟩
    cases s <;> simp [List.filter_cons] <;> omega

/-- The base word of a position value (both sides). -/
def baseW (pv : PosV x C) : ℕ :=
  match pv.2 with
  | some pc => (insListWord (insOf (x := x) (C := C) pc.1)).length
  | none => 0

lemma sum_sides (pv : PosV x C) :
    ∑ s : Side, ((payPos s pv).getD []).length = baseW pv := by
  rw [univ_side, sum_pair (by simp)]
  unfold baseW payPos
  rcases pv with ⟨m, _ | pc⟩
  · simp
  · simpa using word_sides (insOf (x := x) (C := C) pc.1)

/-- The key of a *base* link, with its side. -/
def baseKey' {m : ℕ} : RL x C b m → Option (Side × Fin (M0 (params x) b))
  | .base s q => some (s, q)
  | _ => none

/-- **The base kind of a trial term: length at most the base words of the position values.** -/
theorem trial_base_len (t : (Ltr b S).Term) :
    ∑ γ ∈ univ.filter (fun γ : (Ltr b S).Chan => kindT γ.1.2.2 = 6), ((Ltr b S).outer t).len γ ≤
      ∑ q, baseW (posvOf t q) := by
  have h1 := sum_len_le (Ltr b S) t (fun ϑ => kindT ϑ = 6)
  refine le_trans (by convert h1 using 2; ext γ; simp) ?_
  let F : Option (Side × Fin (M0 (params x) b)) → ℕ := fun o => match o with
    | some (s, q) => ((payPos s (posvOf t q)).getD []).length
    | none => 0
  have hA : ∀ ψ ∈ paidP (Ltr b S) t (fun ϑ => kindT ϑ = 6), plen (Ltr b S) t ψ = F (baseKey' ψ.1) := by
    intro ψ hψ
    simp only [paidP, mem_filter, mem_univ, true_and] at hψ
    obtain ⟨s, q, hq⟩ := kind6_base ψ.1 hψ.1
    simp only [plen, paid_base t ψ s q hq, F, hq, baseKey']
    cases payPos s (posvOf t q) <;> rfl
  rw [sum_congr rfl hA]
  have hinj : Set.InjOn (fun ψ : (Ltr b S).Link => baseKey' ψ.1)
      (paidP (Ltr b S) t (fun ϑ => kindT ϑ = 6)) := by
    intro ψ hψ ψ' hψ' he
    simp only [paidP, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hψ hψ'
    obtain ⟨s, q, hq⟩ := kind6_base ψ.1 hψ.1
    obtain ⟨s', q', hq'⟩ := kind6_base ψ'.1 hψ'.1
    simp only [hq, hq', baseKey', Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact Subtype.ext (hq.trans hq'.symm)
  rw [← sum_image (f := F) hinj]
  refine (sum_le_sum_of_subset (subset_univ _)).trans (le_of_eq ?_)
  rw [Fintype.sum_option]
  simp only [F, zero_add]
  rw [Fintype.sum_prod_type_right]
  exact sum_congr rfl fun q _ => sum_sides (posvOf t q)

/-- The grade total of the codes at a position (`0` if not requested). -/
def rhoAt (τ : TrialTerm (keyData x C) (params x) S) (p : Fin (keyData x C).n × Fin (keyData x C).n) : ℕ :=
  if h : p ∈ τ.Req then ((τ.req p h).codes.map Codes.Code.ρ).sum else 0

/-- **The instruction words of a trial term total at most `I_max`.** -/
theorem sum_baseW_le (hH : x.Hyp B C) (hS : RowHyp (P := params x) b S)
    (τ : TrialTerm (keyData x C) (params x) S) (hc : τ.Cond b S (numsG x C b 0).Rpf) :
    ∑ q, baseW (pvT b τ q) ≤ ImaxG x C (numsG x C b 0) := by
  set Q := univ.filter fun q : Fin (M0 (params x) b) => posOf b q ∈ τ.Req with hQ
  set A := I0G x C + 2 * (3 * ctrG x C * (params x).lam + 2 * 10 * ((params x).h + 1)) with hA
  have hpt : ∀ q, baseW (pvT b τ q) ≤ if posOf b q ∈ τ.Req then A + 4 * rhoAt τ (posOf b q) else 0 := by
    intro q
    unfold baseW
    rcases e : (pvT b τ q).2 with _ | pc
    · exact Nat.zero_le _
    · obtain ⟨h, hpc⟩ := pvT_eq e
      rw [if_pos h]
      have := insOf_len hH pc.2
      show (insListWord (insOf (x := x) (C := C) pc.1)).length ≤ _
      rw [hpc] at this ⊢
      simp only [rhoAt, dif_pos h]
      unfold posBound at this
      simp only at this
      omega
  refine (sum_le_sum fun q _ => hpt q).trans ?_
  rw [← sum_filter, ← hQ, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum]
  have hQc : Q.card ≤ τ.Req.card := by
    refine card_le_card_of_injOn (posOf b) ?_ (fun q _ q' _ e => Enc8PayloadG.posOf_inj e)
    intro q hq
    simp only [hQ, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq
    exact hq
  have hRq := req_le_qmax τ hc hS
  have hρ : ∑ q ∈ Q, rhoAt τ (posOf b q) ≤ (numsG x C b 0).Rpf := by
    rw [← sum_image (f := rhoAt τ) (fun q _ q' _ e => Enc8PayloadG.posOf_inj e)]
    refine (sum_le_sum_of_subset (t := τ.Req) (fun p hp => ?_)).trans ?_
    · simp only [mem_image, hQ, mem_filter, mem_univ, true_and] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      exact hq
    · rw [← sum_attach]
      have hK3 := hc.2.2.2.2.2.2
      refine le_trans (le_of_eq (sum_congr rfl fun p _ => ?_)) hK3
      simp only [rhoAt, dif_pos p.2]
  have hM : (numsG x C b 0).Mpf = 2 * 10 * ((params x).h + 1) * (numsG x C b 0).qmax := rfl
  have hQq : Q.card ≤ (numsG x C b 0).qmax := by omega
  unfold ImaxG bpfG
  rw [hM]
  have := Nat.mul_le_mul_right A hQq
  rw [hA] at this ⊢
  nlinarith

/-- **The base kind of the encoding of a trial term: length at most `I_max`.** -/
theorem encT_base_len (hH : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x))
    (hS : RowHyp (P := params x) b S) (τ : TrialTerm (keyData x C) (params x) S)
    (hc : τ.Cond b S (numsG x C b 0).Rpf) :
    ∑ γ ∈ univ.filter (fun γ : (Ltr b S).Chan => kindT γ.1.2.2 = 6),
      ((Ltr b S).outer (encT b hb τ)).len γ ≤ ImaxG x C (numsG x C b 0) := by
  refine (trial_base_len _).trans ?_
  rw [posvOf_encT]
  exact sum_baseW_le hH hS τ hc

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.trial_base_len
#print axioms PaperII.Batch8.G.BijG.sum_baseW_le
#print axioms PaperII.Batch8.G.BijG.encT_base_len
