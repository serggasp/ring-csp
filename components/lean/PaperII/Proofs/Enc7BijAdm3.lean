import PaperII.Proofs.Enc7BijAdm2
import PaperII.Proofs.Enc7BijNode

/-! `enc:bijection-fixed`, admissibility: the caps per block and the counts per channel. -/

namespace PaperII.Batch7.Proofs.Bij

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.Proofs

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ}

lemma SL_eq' {X : Expo.Cand (nV x)} (t : (Lsys x C X).Term) :
    LS.SL (Lsys x C X) t = SLx (C := C) t := rfl

lemma mem_SL {X : Expo.Cand (nV x)} (t : (Lsys x C X).Term) {ψ : (Lsys x C X).Link}
    (h : ψ ∈ LS.SL (Lsys x C X) t) : (show Link x from ψ) ∈ SLx (C := C) t := h

/-- The cap on the counts from block `g`. -/
lemma cap_from (B : ℕ) {X : Expo.Cand (nV x)} (t : (Lsys x C X).Term) (g : Fin (J x)) :
    ∑ γ ∈ Finset.univ.filter (fun γ : (Lsys x C X).Chan => γ.1.1 = g),
      ((Lsys x C X).outer t).cnt γ ≤ ΔF x B * blkSize x g := by
  refine (LS.sum_cnt_le (Lsys x C X) t _ (fun ψ => (Lsys x C X).blk ((Lsys x C X).snd ψ) = g)
    fun γ hγ ψ hψ => ?_).trans ?_
  · rw [LS.mem_potLinks] at hψ
    rw [← (Finset.mem_filter.1 hγ).2]; exact hψ.2.1
  · apply from_block_le (C := C) t g
    intro (ψ : (Lsys x C X).Link) hψ
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hψ
    exact ⟨h1, h2⟩

/-- The cap on the counts into block `g`. -/
lemma cap_into {B : ℕ} (hx : x.Hyp B C) {X : Expo.Cand (nV x)} (t : (Lsys x C X).Term)
    (hv : (Lsys x C X).Valid t) (g : Fin (J x)) :
    ∑ γ ∈ Finset.univ.filter (fun γ : (Lsys x C X).Chan => γ.1.2.1 = g),
      ((Lsys x C X).outer t).cnt γ ≤ ΔF x B * blkSize x g := by
  refine (LS.sum_cnt_le (Lsys x C X) t _ (fun ψ => (Lsys x C X).blk ((Lsys x C X).rcv ψ) = g)
    fun γ hγ ψ hψ => ?_).trans ?_
  · rw [LS.mem_potLinks] at hψ
    rw [← (Finset.mem_filter.1 hγ).2]; exact hψ.2.2
  · apply into_block_le hx t hv g
    intro (ψ : (Lsys x C X).Link) hψ
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hψ
    exact ⟨h1, h2⟩

/-- A sent payload is at most `maxPay` of its type. -/
lemma pay_le_maxPay (tm : (δ : Cell x) → LV x C δ) (ψ : Link x)
    (hs : (pay x C ψ (tm (snd x ψ))).isSome) :
    ((pay x C ψ (tm (snd x ψ))).getD []).length ≤ maxPay x C (ty x ψ) := by
  have hsup : ∀ ϑ : Ty x, ty x ψ = ϑ → (∀ kk, ϑ ≠ some (some kk)) →
      ((pay x C ψ (tm (snd x ψ))).getD []).length ≤ maxPay x C ϑ := by
    intro ϑ hϑ hk
    have hm : maxPay x C ϑ = (Finset.univ : Finset (Σ ψ : Link x, LV x C (snd x ψ))).sup fun q =>
        if ty x q.1 = ϑ then ((pay x C q.1 q.2).map List.length).getD 0 else 0 := by
      rcases ϑ with _ | _ | kk
      · rfl
      · rfl
      · exact absurd rfl (hk kk)
    rw [hm]
    refine le_trans ?_ (Finset.le_sup (f := fun q : (Σ ψ : Link x, LV x C (snd x ψ)) =>
        if ty x q.1 = ϑ then ((pay x C q.1 q.2).map List.length).getD 0 else 0)
      (Finset.mem_univ ⟨ψ, tm (snd x ψ)⟩))
    simp only [hϑ, if_true]
    cases pay x C ψ (tm (snd x ψ)) <;> simp
  obtain ⟨l, hl⟩ := ψ
  rcases l with e | t | ⟨kk, v, p⟩
  · exact hsup _ rfl fun kk h => by simp [ty] at h
  · exact hsup _ rfl fun kk h => by simp [ty] at h
  · have hptr := asm_pay_spec tm kk v p hl hs
    show _ ≤ 2 ^ (kk : ℕ) * (rmax x C + 3)
    set z := ((tm (snd x ⟨.inr (.inr (kk, v, p)), hl⟩) : LV x C _) : VVal (C := C) v) with hz
    have hpay : pay x C ⟨.inr (.inr (kk, v, p)), hl⟩ (tm (snd x ⟨.inr (.inr (kk, v, p)), hl⟩)) =
        some (nodeWord x v (z.1.2.out v) z.1.2.recs) := by
      simp only [pay]
      rw [if_pos hptr]
    rw [hpay, Option.getD_some]
    refine (nodeWord_len3 v _ _ (rmax x C) (recs_len z.1.2)).trans ?_
    have hc := (z.2.2.2.2.2.2.2.2 p kk hptr).2.2.2
    rw [mul_comm]
    refine Nat.mul_le_mul_right _ ((Finset.card_insert_le _ _).trans ?_)
    omega

lemma card_le_pot (t : (δ : Cell x) → LV x C δ) (g g' : Fin (J x)) (ϑ : Ty x)
    (A : Finset (Link x)) (hA : ∀ ψ ∈ A, ψ ∈ SLx t ∧ ty x ψ = ϑ ∧ blk x (snd x ψ) = g ∧
      blk x (rcv x ψ) = g') : A.card ≤ potCells x g g' ϑ := by
  unfold potCells
  apply Finset.card_le_card_of_injOn (snd x)
  · intro ψ hψ
    obtain ⟨_, a1, a2, a3⟩ := hA ψ hψ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    exact ⟨a2, ψ, rfl, a1, a3⟩
  · intro a ha b hb hab
    obtain ⟨ha2, a1, _⟩ := hA a ha
    obtain ⟨hb2, b1, _⟩ := hA b hb
    have hB : ∀ ψ ∈ ({a, b} : Finset (Link x)), ψ ∈ SLx t ∧
        kindOf (ty x ψ) = kindOf (ty x a) ∧ snd x ψ = snd x a := by
      intro ψ hψ
      rcases Finset.mem_insert.1 hψ with rfl | hψ
      · exact ⟨ha2, rfl, rfl⟩
      · rw [Finset.mem_singleton.1 hψ]
        refine ⟨hb2, ?_, hab.symm⟩
        rw [a1, b1]
    have := send_le_one t (snd x a) _ _ hB
    exact Finset.card_le_one.1 this a (Finset.mem_insert_self _ _) b
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

lemma sum_le_pay (t : (δ : Cell x) → LV x C δ) (ϑ : Ty x) (A : Finset (Link x))
    (hA : ∀ ψ ∈ A, ψ ∈ SLx t ∧ ty x ψ = ϑ) :
    ∑ ψ ∈ A, ((pay x C ψ (t (snd x ψ))).getD []).length ≤ A.card * maxPay x C ϑ := by
  refine Finset.sum_le_card_nsmul _ _ _ fun ψ hψ => ?_
  obtain ⟨h1, h2⟩ := hA ψ hψ
  have h4 := pay_le_maxPay t ψ (mem_SLx.1 h1)
  rw [h2] at h4
  exact h4

def chSet (t : (δ : Cell x) → LV x C δ) (g g' : Fin (J x)) (ϑ : Ty x) : Finset (Link x) :=
  Finset.univ.filter fun ψ => (pay x C ψ (t (snd x ψ))).isSome ∧ ty x ψ = ϑ ∧
      blk x (snd x ψ) = g ∧ blk x (rcv x ψ) = g'
lemma mem_chSet (t : (δ : Cell x) → LV x C δ) (g g' : Fin (J x)) (ϑ : Ty x) (ψ : Link x) :
    ψ ∈ chSet t g g' ϑ ↔ (pay x C ψ (t (snd x ψ))).isSome ∧ ty x ψ = ϑ ∧
      blk x (snd x ψ) = g ∧ blk x (rcv x ψ) = g' := by
  unfold chSet; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma cntSet_eq {X : Expo.Cand (nV x)} (t : (Lsys x C X).Term) (γ : (Lsys x C X).Chan) :
    ((Lsys x C X).potLinks γ ∩ LS.SL (Lsys x C X) t) = chSet (C := C) t γ.1.1 γ.1.2.1 γ.1.2.2 := by
  refine Finset.ext fun (ψ : (Lsys x C X).Link) => ?_
  have e2 := mem_chSet (C := C) t γ.1.1 γ.1.2.1 γ.1.2.2 ψ
  have e1 : ψ ∈ ((Lsys x C X).potLinks γ ∩ LS.SL (Lsys x C X) t) ↔
      ((Lsys x C X).ty ψ = γ.1.2.2 ∧ (Lsys x C X).blk ((Lsys x C X).snd ψ) = γ.1.1 ∧
        (Lsys x C X).blk ((Lsys x C X).rcv ψ) = γ.1.2.1) ∧
      ((Lsys x C X).pay ψ (t ((Lsys x C X).snd ψ))).isSome := by
    unfold Loc.LocalSystem.potLinks LS.SL
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
  refine e1.trans (Iff.trans ?_ e2.symm)
  exact ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨b, a⟩ => ⟨a, b⟩⟩
/-- The count of a channel is at most the number of potential senders. -/
lemma cnt_le_pot {X : Expo.Cand (nV x)} (t : (Lsys x C X).Term) (γ : (Lsys x C X).Chan) :
    ((Lsys x C X).outer t).cnt γ ≤ potCells x γ.1.1 γ.1.2.1 γ.1.2.2 := by
  rw [LS.cnt_eq, cntSet_eq]
  refine card_le_pot (C := C) t _ _ _ _ fun ψ hψ => ?_
  obtain ⟨a, b, c, d⟩ := (mem_chSet t _ _ _ ψ).1 hψ
  exact ⟨mem_SLx.2 a, b, c, d⟩

/-- The length of a channel is at most the count times the largest payload. -/
lemma len_le_pay {X : Expo.Cand (nV x)} (t : (Lsys x C X).Term) (γ : (Lsys x C X).Chan) :
    ((Lsys x C X).outer t).len γ ≤ ((Lsys x C X).outer t).cnt γ * maxPay x C γ.1.2.2 := by
  rw [LS.len_eq, LS.cnt_eq, cntSet_eq]
  refine sum_le_pay (C := C) t _ _ fun ψ hψ => ?_
  obtain ⟨a, b, _, _⟩ := (mem_chSet t _ _ _ ψ).1 hψ
  exact ⟨mem_SLx.2 a, b⟩

end

end PaperII.Batch7.Proofs.Bij

#print axioms PaperII.Batch7.Proofs.Bij.cap_from
#print axioms PaperII.Batch7.Proofs.Bij.cap_into
#print axioms PaperII.Batch7.Proofs.Bij.cnt_le_pot
#print axioms PaperII.Batch7.Proofs.Bij.len_le_pay
