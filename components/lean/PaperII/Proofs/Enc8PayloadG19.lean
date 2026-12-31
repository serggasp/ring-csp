/-
Paper II, Appendix A, Part G, `enc:payload`, part (c): the numbers of links received, the loads of
the cells and `W_G` of `ℒ_{𝔟,F,𝔛}` and of the trial system.
-/
import PaperII.Proofs.Enc8PayloadG18

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace PaperII.Batch8

namespace G

namespace Enc8PayloadG

open Finset PaperII.Batch5.Enc PaperII.Batch6

open Classical

variable {B C : ℕ} {x : RedInput} {b : ExtBranch (keyData x C)}

lemma card_split {α : Type} (s : Finset α) (f g : α → Bool) :
    s.card ≤ (s.filter fun a => f a = true).card + (s.filter fun a => g a = true).card +
      (s.filter fun a => f a = false ∧ g a = false).card := by
  refine (card_le_card ?_).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  intro a ha
  simp only [mem_union, mem_filter]
  cases hf : f a <;> cases hg : g a <;> simp [ha]

lemma vcell_cases {m : ℕ} (p : PV x C b) :
    (∃ v, (vcell p : GCell x C b m) = .inl v) ∨ ∃ q, (vcell p : GCell x C b m) = .inr (.inl q) := by
  unfold vcell
  split
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl ⟨_, rfl⟩

lemma card_recv_asm {S : List (Row (keyData x C))} {X : Expo.Cand (nPV x C b)}
    (hb : b ∈ extBranches (keyData x C) (params x)) {t : (Lsys b S X).Term} (ht : (Lsys b S X).Valid t)
    (δ : GCell x C b S.length) :
    ((recvSet (Lsys b S X) t δ).filter fun ψ => isAsm ψ.1 = true).card +
      ((recvSet (Lsys b S X) t δ).filter fun ψ => isEdgeH ψ.1 = true).card ≤ 3 * Q B C x ^ 6 := by
  have h4 : 4096 ≤ Q B C x := Q_ge B C x 4096 le_rfl
  have e6 : Q B C x ^ 6 = Q B C x * Q B C x ^ 5 := by ring
  have e5 : Q B C x ^ 5 = Q B C x * Q B C x ^ 4 := by ring
  have hq4 : 1 ≤ Q B C x ^ 4 := Nat.one_le_pow _ _ (Q_pos B C x)
  have hk : Q B C x ^ 4 * Q B C x * ((Q B C x + 1) * 2) + Q B C x ^ 4 ≤ 3 * Q B C x ^ 6 := by
    have : Q B C x ^ 4 * Q B C x * ((Q B C x + 1) * 2) = 2 * Q B C x ^ 6 + 2 * Q B C x ^ 5 := by ring
    have a1 : 4096 * Q B C x ^ 5 ≤ Q B C x ^ 6 := by rw [e6]; exact Nat.mul_le_mul_right _ h4
    have a2 : 4096 * Q B C x ^ 4 ≤ Q B C x ^ 5 := by rw [e5]; exact Nat.mul_le_mul_right _ h4
    rw [this]; omega
  -- links that are not received by a task cell are neither hosted *edge* links
  have hE : ∀ (δ : GCell x C b S.length), (∀ v, δ ≠ .inl v) →
      ((recvSet (Lsys b S X) t δ).filter fun ψ => isEdgeH ψ.1 = true) = ∅ := by
    intro δ hδ
    refine filter_eq_empty_iff.2 fun ψ hψ he => ?_
    simp only [recvSet, mem_filter, mem_univ, true_and] at hψ
    obtain ⟨z, z', e⟩ := isEdgeH_spec he
    have h1 := hψ.1
    simp only [Lsys] at h1
    rw [e] at h1
    exact hδ _ h1.symm
  have hA : ∀ (δ : GCell x C b S.length), (∀ v, δ ≠ .inl v) → (∀ q, δ ≠ .inr (.inl q)) →
      ((recvSet (Lsys b S X) t δ).filter fun ψ => isAsm ψ.1 = true) = ∅ := by
    intro δ hδ hδ'
    refine filter_eq_empty_iff.2 fun ψ hψ ha => ?_
    simp only [recvSet, mem_filter, mem_univ, true_and] at hψ
    have h1 := hψ.1
    simp only [Lsys] at h1
    obtain ⟨l, hl⟩ := ψ
    cases l
    case asmT kk z p =>
      rcases vcell_cases (m := S.length) p with ⟨v, hv⟩ | ⟨q, hq⟩
      · exact hδ v (h1.symm.trans hv)
      · exact hδ' q (h1.symm.trans hq)
    case asmP kk q' p =>
      rcases vcell_cases (m := S.length) p with ⟨v, hv⟩ | ⟨q, hq⟩
      · exact hδ v (h1.symm.trans hv)
      · exact hδ' q (h1.symm.trans hq)
    all_goals exact absurd ha (by simp [isAsm])
  rcases δ with v | q | c | u | ς | q
  · have := card_recv_asm_task hb ht v (B := B)
    have := card_recv_edgeH hb t v (B := B)
    omega
  · have := card_recv_asm_port ht q (B := B)
    rw [hE _ (fun v h => by cases h)]
    simp only [card_empty, add_zero]
    refine this.trans ?_
    have : Q B C x * ((Q B C x + 1) * 2) ≤ Q B C x ^ 4 * Q B C x * ((Q B C x + 1) * 2) :=
      Nat.mul_le_mul_right _ (by nlinarith)
    omega
  all_goals (rw [hE _ (fun v h => by cases h), hA _ (fun v h => by cases h) (fun q h => by cases h)]; simp)

lemma card_recv_rest {S : List (Row (keyData x C))} {X : Expo.Cand (nPV x C b)} (t : (Lsys b S X).Term)
    (δ : GCell x C b S.length) :
    ((recvSet (Lsys b S X) t δ).filter fun ψ => isAsm ψ.1 = false ∧ isEdgeH ψ.1 = false).card ≤
      (restSet b S δ).card := by
  refine card_le_card_of_injOn (fun ψ => ψ.1) (fun ψ hψ => ?_) (fun ψ _ ψ' _ e => Subtype.ext e)
  simp only [recvSet, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hψ
  exact mem_coe.2 (rest_mem δ ψ.1 ψ.2 hψ.1.1 hψ.2.1 hψ.2.2)

theorem recv_Lsys (hx : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x))
    {S : List (Row (keyData x C))} {Lm : ℕ} (hS : ∀ p, load S p ≤ Lm) {X : Expo.Cand (nPV x C b)}
    {t : (Lsys b S X).Term} (ht : (Lsys b S X).Valid t) (δ : GCell x C b S.length) :
    (recvSet (Lsys b S X) t δ).card ≤ 3 * Q B C x ^ 6 + 8 * Q B C x ^ 5 + Lm := by
  have h1 := card_split (recvSet (Lsys b S X) t δ) (fun ψ => isAsm ψ.1) (fun ψ => isEdgeH ψ.1)
  have h2 := card_recv_asm hb ht δ (B := B)
  have h3 := (card_recv_rest t δ).trans (card_restSet hx hb hS δ)
  omega

theorem recv_Ltr (hx : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x))
    {S : List (Row (keyData x C))} {Lm : ℕ} (hS : ∀ p, load S p ≤ Lm) (t : (Ltr b S).Term)
    (δ : GCell x C b S.length) :
    (recvSet (Ltr b S) t δ).card ≤ 8 * Q B C x ^ 5 + Lm := by
  refine (card_le_card_of_injOn (fun ψ => ψ.1) (fun ψ hψ => ?_) (fun ψ _ ψ' _ e => Subtype.ext e)).trans
    (card_restSet hx hb hS δ)
  have hψ' := (mem_filter.1 (mem_coe.1 hψ)).2
  obtain ⟨l, ⟨hl, hk⟩⟩ := ψ
  refine mem_coe.2 (rest_mem δ l hl hψ'.1 ?_ ?_)
  · cases l <;> first | rfl | exact hk.elim
  · cases l <;> first | rfl | exact hk.elim

/-! ### Loads -/

lemma sum_plen_le {nU : ℕ} (L : Loc.LocalSystem nU) (t : L.Term) (s : Finset L.Link) {M : ℕ}
    (h : ∀ ψ, plen L t ψ ≤ M) : ∑ ψ ∈ s, plen L t ψ ≤ s.card * M := by
  have := sum_le_card_nsmul s (plen L t) M (fun ψ _ => h ψ)
  simpa using this

lemma cellLoad_le {nU : ℕ} (L : Loc.LocalSystem nU) (t : L.Term) (δ : L.Cell) {M R : ℕ}
    (hM : ∀ ψ, plen L t ψ ≤ M) (hs : (sentSet L t δ).card ≤ R) (hr : (recvSet L t δ).card ≤ R) (hM1 : 1 ≤ M) :
    cellLoad L t δ ≤ R * M := by
  have h1 := sum_plen_le L t (sentSet L t δ) hM
  have h2 := sum_plen_le L t (recvSet L t δ) hM
  have h3 : (sentSet L t δ).card * M ≤ R * M := Nat.mul_le_mul_right _ hs
  have h4 : (recvSet L t δ).card * M ≤ R * M := Nat.mul_le_mul_right _ hr
  have h5 : R ≤ R * M := Nat.le_mul_of_pos_right _ hM1
  unfold cellLoad
  simp only [max_le_iff]
  omega

lemma WGof_le {nU : ℕ} (L : Loc.LocalSystem nU) {M : ℕ} (h : ∀ t, L.Valid t → ∀ δ, cellLoad L t δ ≤ M) :
    WGof L ≤ M := by
  unfold WGof
  refine Finset.sup_le fun t ht => Finset.sup_le fun δ _ => h t ?_ δ
  simpa using ht

theorem WG_Lsys (hx : x.Hyp B C) (hC : 1 ≤ C) (hb : b ∈ extBranches (keyData x C) (params x))
    {S : List (Row (keyData x C))} (hSc : ∀ ς ∈ S, ς.card ≤ dc (P := params x) b) {Lm : ℕ}
    (hS : ∀ p, load S p ≤ Lm) (X : Expo.Cand (nPV x C b)) :
    WGof (Lsys b S X) ≤ (Q B C x ^ 7 + Lm) * Q B C x ^ 11 := by
  have h4 : 4096 ≤ Q B C x := Q_ge B C x 4096 le_rfl
  have hq5 : 1 ≤ Q B C x ^ 5 := Nat.one_le_pow _ _ (Q_pos B C x)
  have e7 : Q B C x ^ 7 = Q B C x * Q B C x ^ 6 := by ring
  have e6 : Q B C x ^ 6 = Q B C x * Q B C x ^ 5 := by ring
  have a1 : 4096 * Q B C x ^ 6 ≤ Q B C x ^ 7 := by rw [e7]; exact Nat.mul_le_mul_right _ h4
  have a2 : 4096 * Q B C x ^ 5 ≤ Q B C x ^ 6 := by rw [e6]; exact Nat.mul_le_mul_right _ h4
  have hR : 3 * Q B C x ^ 6 + 8 * Q B C x ^ 5 ≤ Q B C x ^ 7 := by omega
  refine WGof_le _ fun t ht δ => cellLoad_le _ t δ (fun ψ => ?_) ?_ ?_ (Nat.one_le_pow _ _ (Q_pos B C x))
  · exact optLen_le fun w h => payM_len hx hC hb S.length ψ.1 _ w h
  · have := sent_Lsys (B := B) hb S hSc X t δ
    have : Q B C x ^ 6 ≤ Q B C x ^ 7 := Nat.pow_le_pow_right (Q_pos B C x) (by norm_num)
    omega
  · have := recv_Lsys hx hb hS ht δ
    omega

theorem WG_Ltr (hx : x.Hyp B C) (hC : 1 ≤ C) (hb : b ∈ extBranches (keyData x C) (params x))
    {S : List (Row (keyData x C))} (hSc : ∀ ς ∈ S, ς.card ≤ dc (P := params x) b) {Lm : ℕ}
    (hS : ∀ p, load S p ≤ Lm) :
    WGof (Ltr b S) ≤ (Q B C x ^ 7 + Lm) * Q B C x ^ 11 := by
  have h4 : 4096 ≤ Q B C x := Q_ge B C x 4096 le_rfl
  have e7 : Q B C x ^ 7 = Q B C x * Q B C x ^ 6 := by ring
  have e6 : Q B C x ^ 6 = Q B C x * Q B C x ^ 5 := by ring
  have a1 : 4096 * Q B C x ^ 6 ≤ Q B C x ^ 7 := by rw [e7]; exact Nat.mul_le_mul_right _ h4
  have a2 : 4096 * Q B C x ^ 5 ≤ Q B C x ^ 6 := by rw [e6]; exact Nat.mul_le_mul_right _ h4
  have hR : 8 * Q B C x ^ 5 ≤ Q B C x ^ 7 := by omega
  refine WGof_le _ fun t ht δ => cellLoad_le _ t δ (fun ψ => ?_) ?_ ?_ (Nat.one_le_pow _ _ (Q_pos B C x))
  · exact optLen_le fun w h => payT_len hC S.length ψ.1 _ w h
  · have := sent_Ltr (B := B) hb S hSc t δ
    have : Q B C x ^ 6 ≤ Q B C x ^ 7 := Nat.pow_le_pow_right (Q_pos B C x) (by norm_num)
    omega
  · have := recv_Ltr hx hb hS t δ
    omega

end Enc8PayloadG

end G

end PaperII.Batch8
