/-
Paper II, Appendix A, Part G, `enc:payload`, part (a): every cell of `ℒ_{𝔟,F,𝔛}` and of the trial
system has at most `2^{Q^{14}}` values that pass its check.
-/
import PaperII.Proofs.Enc8PayloadG9

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false
set_option linter.deprecated false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace PaperII.Batch8

namespace G

namespace Enc8PayloadG

open Finset PaperII.Batch5.Enc PaperII.Batch6

open Classical

variable {B C : ℕ} {x : RedInput} {b : ExtBranch (keyData x C)}

lemma card_filter_le' {α β : Type*} [Fintype α] [Fintype β] (p : α → Prop) [DecidablePred p] (f : α → β)
    (hf : ∀ a, p a → ∀ a', p a' → f a = f a' → a = a') : (univ.filter p).card ≤ Fintype.card β := by
  refine card_le_card_of_injOn f (fun _ _ => mem_coe.2 (mem_univ _)) ?_
  intro a ha a' ha' e
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ha ha'
  exact hf a ha a' ha' e

lemma card_filter_le_fs {α β : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] (f : α → β)
    (T : Finset β) (hf : ∀ a, p a → f a ∈ T) (hinj : ∀ a a', f a = f a' → a = a') :
    (univ.filter p).card ≤ T.card := by
  refine card_le_card_of_injOn f (fun a ha => ?_) (fun a _ a' _ e => hinj a a' e)
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ha
  exact hf a ha

lemma card_VS_le (hx : x.Hyp B C) (hC : 1 ≤ C) (hb : b ∈ extBranches (keyData x C) (params x))
    (v : Fin (keyData x C).n) : Fintype.card (VS b v) ≤ 2 ^ (Q B C x ^ 8) := by
  refine bits_mono (bits_pi (ι := AtTask b v) fun z => bits_option (card_VValG_le hx hC hb z.1)) ?_
  have h1 := card_atTask hb v (B := B)
  have h2 : Fintype.card (AtTask b v) * (Q B C x ^ 3 + 1) ≤ Q B C x ^ 4 * (Q B C x ^ 3 + 1) :=
    Nat.mul_le_mul_right _ h1
  have h3 : Q B C x ^ 4 * (Q B C x ^ 3 + 1) ≤ Q B C x ^ 8 := by
    have : Q B C x ^ 3 + 1 ≤ Q B C x ^ 4 := by
      have := Nat.pow_lt_pow_right (by have := Q_ge B C x 2 (by norm_num); omega : 1 < Q B C x)
        (by norm_num : 3 < 4)
      omega
    calc Q B C x ^ 4 * (Q B C x ^ 3 + 1) ≤ Q B C x ^ 4 * Q B C x ^ 4 := Nat.mul_le_mul_left _ this
      _ = Q B C x ^ 8 := by rw [← pow_add]
  omega

lemma card_PX_le (hx : x.Hyp B C) (hC : 1 ≤ C) (hb : b ∈ extBranches (keyData x C) (params x))
    (p : ℕ) : Fintype.card (PX b p) ≤ 2 ^ (Q B C x ^ 3) := by
  refine bits_mono (bits_pi (ι := AtPort b p) fun z => card_VValG_le hx hC hb z.1) ?_
  have := card_atPort (b := b) p
  calc Fintype.card (AtPort b p) * Q B C x ^ 3 ≤ 1 * Q B C x ^ 3 := Nat.mul_le_mul_right _ this
    _ = _ := one_mul _

lemma card_PosV_le (hC : 1 ≤ C) : Fintype.card (PosV x C) ≤ 2 ^ (Q B C x ^ 9 + 2) := by
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_option, Fintype.card_coe]
  have := card_trCodeSet_le (B := B) (x := x) hC
  have := Nat.one_le_two_pow (n := Q B C x ^ 9)
  rw [pow_add]; omega

lemma card_rows_le (R : Row (keyData x C)) :
    (univ.filter fun Y : Row (keyData x C) => Y ⊆ R).card ≤ 2 ^ R.card := by
  rw [← card_powerset]
  exact card_le_card fun Y hY => mem_powerset.2 (mem_filter.1 hY).2

lemma clog_le_of {m E : ℕ} (h : m ≤ 2 ^ E) : Nat.clog 2 m ≤ E := Nat.clog_le_of_le_pow h

lemma pow_le_14 {k : ℕ} (hk : k ≤ 13) : Q B C x ^ k + 2 ≤ Q B C x ^ 14 := by
  have h1 : Q B C x ^ k ≤ Q B C x ^ 13 := Nat.pow_le_pow_right (Q_pos B C x) hk
  have := le_pow_succ_of (B := B) (C := C) (x := x) (a := Q B C x ^ 13) le_rfl 2 (by norm_num)
  simp only [Nat.reduceAdd] at this
  have : Q B C x ≤ Q B C x ^ 13 := Nat.le_self_pow (by norm_num) _
  have := Q_ge B C x 2 (by norm_num)
  omega

lemma row_bound (hb : b ∈ extBranches (keyData x C) (params x)) {S : List (Row (keyData x C))}
    (hS : ∀ ς ∈ S, ς.card ≤ dc (P := params x) b) (ς : Fin S.length) :
    2 ^ (S.get ς).card ≤ 2 ^ (Q B C x ^ 14) := by
  apply Nat.pow_le_pow_right (by norm_num)
  have h1 := hS _ (List.get_mem S ς)
  have h2 := dc_le_Q (B := B) hb
  have h3 : Q B C x ≤ Q B C x ^ 14 := Nat.le_self_pow (by norm_num) _
  omega

/-- **Part (a) for `ℒ_{𝔟,F,𝔛}`.** -/
theorem vals_Lsys (hx : x.Hyp B C) (hC : 1 ≤ C) (hb : b ∈ extBranches (keyData x C) (params x))
    (S : List (Row (keyData x C))) (hS : ∀ ς ∈ S, ς.card ≤ dc (P := params x) b)
    (X : Expo.Cand (nPV x C b)) (δ : (Lsys b S X).Cell) :
    Nat.clog 2 ((univ : Finset ((Lsys b S X).X δ)).filter
      fun z => ∃ rc, (Lsys b S X).chk δ z rc = true).card ≤ Q B C x ^ 14 := by
  apply clog_le_of
  rcases δ with v | p | c | u | ς | q
  · -- task cell
    refine (card_filter_le' _ (fun z : TaskCore x C × VS b v => (encT z.1, z.2)) ?_).trans ?_
    · rintro z ⟨rc, hz⟩ z' ⟨rc', hz'⟩ e
      have h1 : CoreDom z.1 := coreDom_of (of_decide_eq_true hz).1
      have h2 : CoreDom z'.1 := coreDom_of (of_decide_eq_true hz').1
      simp only [Prod.mk.injEq] at e
      exact Prod.ext (encT_inj h1 h2 e.1) e.2
    · refine bits_mono (bits_prod (card_TCE_le (B := B) hC) (card_VS_le hx hC hb v)) ?_
      have h8 : Q B C x ^ 8 ≤ Q B C x ^ 13 := Nat.pow_le_pow_right (Q_pos B C x) (by norm_num)
      exact add_le_pow (B := B) (C := C) (x := x) (le_refl (Q B C x ^ 13)) h8
  · refine (card_filter_le _ _).trans ?_
    refine (card_PX_le hx hC hb p).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    exact Nat.pow_le_pow_right (Q_pos B C x) (by norm_num)
  · refine (card_filter_le _ _).trans ?_
    show Fintype.card Unit ≤ _
    simp only [Fintype.card_unit]; exact Nat.one_le_two_pow
  · refine (card_filter_le _ _).trans ?_
    show Fintype.card Batch7.PF.Rel ≤ _
    have : Fintype.card Batch7.PF.Rel = 3 := rfl
    rw [this]
    have := pow_le_14 (B := B) (C := C) (x := x) (k := 0) (by norm_num)
    calc 3 ≤ 2 ^ 2 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  · refine (card_filter_le_fs _ (fun Y : Row (keyData x C) => Y) (univ.filter fun Y => Y ⊆ S.get ς)
      (fun Y hY => by
        obtain ⟨rc, h⟩ := hY
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        have h' := of_decide_eq_true (inst := propDecidable _) h
        exact h') (fun _ _ e => e)).trans ?_
    exact (card_rows_le _).trans (row_bound hb hS ς)
  · refine (card_filter_le _ _).trans ?_
    refine (card_PosV_le (B := B) hC).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    exact pow_le_14 (by norm_num)

/-- **Part (a) for the trial system.** -/
theorem vals_Ltr (hC : 1 ≤ C) (hb : b ∈ extBranches (keyData x C) (params x))
    (S : List (Row (keyData x C))) (hS : ∀ ς ∈ S, ς.card ≤ dc (P := params x) b)
    (δ : (Ltr b S).Cell) :
    Nat.clog 2 ((univ : Finset ((Ltr b S).X δ)).filter
      fun z => ∃ rc, (Ltr b S).chk δ z rc = true).card ≤ Q B C x ^ 14 := by
  apply clog_le_of
  rcases δ with v | p | c | u | ς | q
  · refine (card_filter_le' _ (fun z : TaskCore x C => encT z) ?_).trans ?_
    · rintro z ⟨rc, hz⟩ z' ⟨rc', hz'⟩ e
      simp only [Ltr, ChkT] at hz hz'
      exact encT_inj (coreDom_of (of_decide_eq_true hz)) (coreDom_of (of_decide_eq_true hz')) e
    · exact bits_mono (card_TCE_le (B := B) hC) (Nat.pow_le_pow_right (Q_pos B C x) (by norm_num))
  · refine (card_filter_le _ _).trans ?_
    show Fintype.card Unit ≤ _
    simp only [Fintype.card_unit]; exact Nat.one_le_two_pow
  · refine (card_filter_le _ _).trans ?_
    show Fintype.card Unit ≤ _
    simp only [Fintype.card_unit]; exact Nat.one_le_two_pow
  · refine (card_filter_le _ _).trans ?_
    show Fintype.card Unit ≤ _
    simp only [Fintype.card_unit]; exact Nat.one_le_two_pow
  · refine (card_filter_le_fs _ (fun Y : Row (keyData x C) => Y) (univ.filter fun Y => Y ⊆ S.get ς)
      (fun Y hY => by
        obtain ⟨rc, h⟩ := hY
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        exact of_decide_eq_true (inst := propDecidable _) h) (fun _ _ e => e)).trans ?_
    exact (card_rows_le _).trans (row_bound hb hS ς)
  · refine (card_filter_le _ _).trans ?_
    refine (card_PosV_le (B := B) hC).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    exact pow_le_14 (by norm_num)

end Enc8PayloadG

end G

end PaperII.Batch8
