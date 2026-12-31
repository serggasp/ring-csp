import PaperII.Proofs.Enc8BijGTrBase
import PaperII.Proofs.Enc8BijGRecCnt

/-! `enc:bijection` (Part G): **the counts of the array and junction kind of the trial system.** A
paid *array* link `(s, j, v, y)` is determined by `(s, j, v)` (the entry `y` is the array entry), a
paid *junction* link `(s, v, w)` by `(s, v)`; second-segment links leave only tasks with a second
segment. Hence at most `2(h̄n + (h-h̄)|V_as| + n)` such links, at most `n` of one array or junction
type, and at most `|V_as|` of one second-segment array type; for the encoding, `V_as ⊆ V_h̄(𝔯)`. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {S : List (Row (keyData x C))}

/-- The tasks with a second segment. -/
def Vas (t : (Ltr b S).Term) : Finset (Fin (keyData x C).n) :=
  univ.filter fun v => ((coresOf t v).as).isSome

/-- The key of an array or junction link. -/
def arrKey {m : ℕ} : RL x C b m → Option (ℕ × ℕ × ℕ × Fin (keyData x C).n)
  | .arrF s j v _ => some (0, sideN s, j, v)
  | .arrS s j v _ => some (1, sideN s, j, v)
  | .junc s v _ => some (2, sideN s, 0, v)
  | _ => none

/-- The sender task of an array or junction link. -/
def arrSnd {m : ℕ} : RL x C b m → Option (Fin (keyData x C).n)
  | .arrF _ _ v _ => some v
  | .arrS _ _ v _ => some v
  | .junc _ v _ => some v
  | _ => none

lemma kind7_arr {m : ℕ} (l : RL x C b m) (h : kindT (tyR l) = 7) :
    (∃ s j v y, l = .arrF s j v y) ∨ (∃ s j v y, l = .arrS s j v y) ∨ (∃ s v w, l = .junc s v w) := by
  cases l with
  | arrF s j v y => exact Or.inl ⟨s, j, v, y, rfl⟩
  | arrS s j v y => exact Or.inr (Or.inl ⟨s, j, v, y, rfl⟩)
  | junc s v w => exact Or.inr (Or.inr ⟨s, v, w, rfl⟩)
  | _ => simp [tyR, tyMk, kindT] at h

lemma paid_arrF (t : (Ltr b S).Term) (ψ : (Ltr b S).Link) {s j v y} (hψ : ψ.1 = .arrF s j v y)
    (hp : ((Ltr b S).pay ψ (t ((Ltr b S).snd ψ))).isSome) : (coresOf t v).af s j = some y := by
  obtain ⟨l, hl⟩ := ψ
  simp only at hψ
  subst hψ
  change (payTask b (m := S.length) (.arrF s j v y) (coresOf t v)).isSome at hp
  simp only [payTask] at hp
  by_contra h
  rw [if_neg h] at hp
  simp at hp

lemma paid_arrS (t : (Ltr b S).Term) (ψ : (Ltr b S).Link) {s j v y} (hψ : ψ.1 = .arrS s j v y)
    (hp : ((Ltr b S).pay ψ (t ((Ltr b S).snd ψ))).isSome) :
    ∃ g, (coresOf t v).as = some g ∧ g s j = some y := by
  obtain ⟨l, hl⟩ := ψ
  simp only at hψ
  subst hψ
  change (payTask b (m := S.length) (.arrS s j v y) (coresOf t v)).isSome at hp
  simp only [payTask] at hp
  revert hp
  cases (coresOf t v).as with
  | none => simp
  | some g =>
    intro hp
    simp only at hp
    by_cases h : g s j = some y
    · exact ⟨g, rfl, h⟩
    · rw [if_neg h] at hp
      simp at hp

lemma paid_junc (t : (Ltr b S).Term) (ψ : (Ltr b S).Link) {s v w} (hψ : ψ.1 = .junc s v w)
    (hp : ((Ltr b S).pay ψ (t ((Ltr b S).snd ψ))).isSome) : jtgt (coresOf t v) v s = some w := by
  obtain ⟨l, hl⟩ := ψ
  simp only at hψ
  subst hψ
  change (payTask b (m := S.length) (.junc s v w) (coresOf t v)).isSome at hp
  simp only [payTask] at hp
  by_contra h
  rw [if_neg h] at hp
  simp at hp

lemma tyMk_inj {a a' c c' : ℕ} (h : tyMk (x := x) a c = tyMk a' c') (ha : a < 16) (ha' : a' < 16)
    (hc : c < tyB x) (hc' : c' < tyB x) : a = a' ∧ c = c' := by
  simp only [tyMk, Prod.mk.injEq, Fin.mk.injEq] at h
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc'] at h
  exact h

lemma idxF_lt (s : Side) (j : Fin (params x).hbar) : 2 * ((j : ℕ) + 1) + sideN s < tyB x := by
  have := sideN_lt s; have := hbar_le (x := x); have := j.2; unfold tyB; omega

lemma idxS_lt (s : Side) (j : Fin ((params x).h - (params x).hbar)) :
    2 * ((params x).hbar + 1 + j) + sideN s < tyB x := by
  have := sideN_lt s; have := hbar_le (x := x); have := j.2; unfold tyB; omega

/-- **The array and junction kind of a trial term: count.** -/
theorem trial_arr_cnt (t : (Ltr b S).Term) :
    ∑ γ ∈ univ.filter (fun γ : (Ltr b S).Chan => kindT γ.1.2.2 = 7), ((Ltr b S).outer t).cnt γ ≤
      2 * ((params x).hbar * (keyData x C).n + ((params x).h - (params x).hbar) * (Vas t).card +
        (keyData x C).n) := by
  have h1 := sum_cnt_le (Ltr b S) t (fun ϑ => kindT ϑ = 7)
  refine le_trans (by convert h1 using 2; ext γ; simp) ?_
  let n := (keyData x C).n
  let TF : Finset (ℕ × ℕ × ℕ × Fin n) := {0} ×ˢ (range 2 ×ˢ (range (params x).hbar ×ˢ univ))
  let TS : Finset (ℕ × ℕ × ℕ × Fin n) :=
    {1} ×ˢ (range 2 ×ˢ (range ((params x).h - (params x).hbar) ×ˢ Vas t))
  let TJ : Finset (ℕ × ℕ × ℕ × Fin n) := {2} ×ˢ (range 2 ×ˢ ({0} ×ˢ univ))
  have hT : (TF ∪ TS ∪ TJ).card ≤ 2 * ((params x).hbar * n +
      ((params x).h - (params x).hbar) * (Vas t).card + n) := by
    refine (card_union_le _ _).trans ?_
    refine (Nat.add_le_add_right (card_union_le _ _) _).trans ?_
    simp only [TF, TS, TJ, card_product, card_singleton, card_range, card_univ, Fintype.card_fin]
    ring_nf; omega
  refine le_trans ?_ ((card_map (Function.Embedding.some)).le.trans hT)
  refine card_le_card_of_injOn (fun ψ => arrKey ψ.1) ?_ ?_
  · intro ψ hψ
    simp only [paidP, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hψ
    simp only [mem_coe, mem_map, Function.Embedding.some_apply]
    rcases kind7_arr ψ.1 hψ.1 with ⟨s, j, v, y, hq⟩ | ⟨s, j, v, y, hq⟩ | ⟨s, v, w, hq⟩
    · refine ⟨(0, sideN s, j, v), ?_, by rw [hq]; rfl⟩
      refine mem_union_left _ (mem_union_left _ ?_)
      simp [TF, j.2, Nat.le_of_lt_succ (sideN_lt s)]
    · obtain ⟨g, hg, -⟩ := paid_arrS t ψ hq hψ.2
      refine ⟨(1, sideN s, j, v), ?_, by rw [hq]; rfl⟩
      refine mem_union_left _ (mem_union_right _ ?_)
      simp [TS, j.2, Nat.le_of_lt_succ (sideN_lt s), Vas, hg]
    · refine ⟨(2, sideN s, 0, v), ?_, by rw [hq]; rfl⟩
      refine mem_union_right _ ?_
      simp [TJ, Nat.le_of_lt_succ (sideN_lt s)]
  · intro ψ hψ ψ' hψ' he
    simp only [paidP, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hψ hψ'
    apply Subtype.ext
    rcases kind7_arr ψ.1 hψ.1 with ⟨s, j, v, y, hq⟩ | ⟨s, j, v, y, hq⟩ | ⟨s, v, w, hq⟩ <;>
    rcases kind7_arr ψ'.1 hψ'.1 with ⟨s', j', v', y', hq'⟩ | ⟨s', j', v', y', hq'⟩ | ⟨s', v', w', hq'⟩ <;>
    simp only [hq, hq', arrKey, Option.some.injEq, Prod.mk.injEq] at he <;>
    (try omega)
    · obtain ⟨-, hs, hj, rfl⟩ := he
      have hs := sideN_inj hs; subst hs
      have hj : j = j' := Fin.ext hj; subst hj
      have e1 := paid_arrF t ψ hq hψ.2
      have e2 := paid_arrF t ψ' hq' hψ'.2
      rw [e1] at e2; cases e2
      rw [hq, hq']
    · obtain ⟨-, hs, hj, rfl⟩ := he
      have hs := sideN_inj hs; subst hs
      have hj : j = j' := Fin.ext hj; subst hj
      obtain ⟨g, hg, e1⟩ := paid_arrS t ψ hq hψ.2
      obtain ⟨g', hg', e2⟩ := paid_arrS t ψ' hq' hψ'.2
      rw [hg] at hg'; cases hg'
      rw [e1] at e2; cases e2
      rw [hq, hq']
    · obtain ⟨-, hs, -, rfl⟩ := he
      have hs := sideN_inj hs; subst hs
      have e1 := paid_junc t ψ hq hψ.2
      have e2 := paid_junc t ψ' hq' hψ'.2
      rw [e1] at e2; cases e2
      rw [hq, hq']

/-- **The links of one array type (tag `11`) in a trial term**: at most `n`, and at most `|V_as|`
for a second-segment type (index `i` with `⌊i/2⌋ > h̄`). -/
theorem trial_arr_ty (t : (Ltr b S).Term) (ϑ : TyG x) (h11 : (ϑ.1 : ℕ) = 11) :
    ∑ γ ∈ univ.filter (fun γ : (Ltr b S).Chan => γ.1.2.2 = ϑ), ((Ltr b S).outer t).cnt γ ≤
      if (ϑ.2 : ℕ) / 2 ≤ (params x).hbar then (keyData x C).n else (Vas t).card := by
  have h1 := sum_cnt_le (Ltr b S) t (fun ϑ' => ϑ' = ϑ)
  refine le_trans (by convert h1 using 2) ?_
  have hkind : ∀ ψ : (Ltr b S).Link, tyR ψ.1 = ϑ →
      (∃ s j v y, ψ.1 = .arrF s j v y ∧ 2 * ((j : ℕ) + 1) + sideN s = ϑ.2) ∨
      (∃ s j v y, ψ.1 = .arrS s j v y ∧ 2 * ((params x).hbar + 1 + j) + sideN s = ϑ.2) := by
    intro ψ hty
    have hk : kindT (tyR ψ.1) = 7 := by rw [hty]; simp [kindT, h11]
    rcases kind7_arr ψ.1 hk with ⟨s, j, v, y, hq⟩ | ⟨s, j, v, y, hq⟩ | ⟨s, v, w, hq⟩
    · refine Or.inl ⟨s, j, v, y, hq, ?_⟩
      rw [hq] at hty; rw [← hty]; simp only [tyR, tyMk]; exact (Nat.mod_eq_of_lt (idxF_lt s j)).symm
    · refine Or.inr ⟨s, j, v, y, hq, ?_⟩
      rw [hq] at hty; rw [← hty]; simp only [tyR, tyMk]; exact (Nat.mod_eq_of_lt (idxS_lt s j)).symm
    · rw [hq] at hty; rw [← hty] at h11; simp [tyR, tyMk] at h11
  have hinj : Set.InjOn (fun ψ : (Ltr b S).Link => (arrSnd ψ.1).getD ⟨0, nT_pos x C⟩)
      (paidP (Ltr b S) t (fun ϑ' => ϑ' = ϑ) : Set (Ltr b S).Link) := by
    intro ψ hψ ψ' hψ' he
    have hp := (mem_filter.1 hψ).2.2
    have hp' := (mem_filter.1 hψ').2.2
    apply Subtype.ext
    have hsn : ∀ s : Side, sideN s < 2 := sideN_lt
    have k2 := hkind ψ' (mem_filter.1 hψ').2.1
    rcases hkind ψ (mem_filter.1 hψ).2.1 with ⟨s, j, v, y, hq, hi⟩ | ⟨s, j, v, y, hq, hi⟩
    · rcases k2 with ⟨s', j', v', y', hq', hi'⟩ | ⟨s', j', v', y', hq', hi'⟩
      · have hv : v = v' := by simpa only [hq, hq', arrSnd, Option.getD_some] using he
        subst hv
        have h1 := hsn s; have h2 := hsn s'
        have hs : s = s' := sideN_inj (by omega)
        subst hs
        have hj : j = j' := Fin.ext (by omega)
        subst hj
        have e1 := paid_arrF t ψ hq hp
        have e2 := paid_arrF t ψ' hq' hp'
        rw [e1] at e2; cases e2
        rw [hq, hq']
      · have h1 := hsn s; have h2 := hsn s'
        have hj : (j : ℕ) < (params x).hbar := j.isLt
        have e := hi.trans hi'.symm
        omega
    · rcases k2 with ⟨s', j', v', y', hq', hi'⟩ | ⟨s', j', v', y', hq', hi'⟩
      · have h1 := hsn s; have h2 := hsn s'
        have hj' : (j' : ℕ) < (params x).hbar := j'.isLt
        have e := hi.trans hi'.symm
        omega
      · have hv : v = v' := by simpa only [hq, hq', arrSnd, Option.getD_some] using he
        subst hv
        have h1 := hsn s; have h2 := hsn s'
        have hs : s = s' := sideN_inj (by omega)
        subst hs
        have hj : j = j' := Fin.ext (by omega)
        subst hj
        obtain ⟨g, hg, e1⟩ := paid_arrS t ψ hq hp
        obtain ⟨g', hg', e2⟩ := paid_arrS t ψ' hq' hp'
        rw [hg] at hg'; cases hg'
        rw [e1] at e2; cases e2
        rw [hq, hq']
  split_ifs with hle
  · exact (card_le_card_of_injOn _ (fun _ _ => mem_coe.2 (mem_univ _)) hinj).trans
      (by rw [card_univ, Fintype.card_fin])
  · refine card_le_card_of_injOn _ ?_ hinj
    intro ψ hψ
    rcases hkind ψ (mem_filter.1 hψ).2.1 with ⟨s, j, v, y, hq, hi⟩ | ⟨s, j, v, y, hq, hi⟩
    · have := sideN_lt s; have := j.2; omega
    · obtain ⟨g, hg, -⟩ := paid_arrS t ψ hq (mem_filter.1 hψ).2.2
      simp only [hq, arrSnd, Option.getD_some, mem_coe, Vas, mem_filter, mem_univ, true_and, hg,
        Option.isSome_some]

/-- **The links of one junction type (tag `12`) in a trial term: at most `n`.** -/
theorem trial_junc_ty (t : (Ltr b S).Term) (ϑ : TyG x) (h12 : (ϑ.1 : ℕ) = 12) :
    ∑ γ ∈ univ.filter (fun γ : (Ltr b S).Chan => γ.1.2.2 = ϑ), ((Ltr b S).outer t).cnt γ ≤
      (keyData x C).n := by
  have h1 := sum_cnt_le (Ltr b S) t (fun ϑ' => ϑ' = ϑ)
  refine le_trans (by convert h1 using 2) ?_
  have hkind : ∀ ψ ∈ paidP (Ltr b S) t (fun ϑ' => ϑ' = ϑ),
      ∃ s v w, ψ.1 = .junc s v w ∧ sideN s = ϑ.2 := by
    intro ψ hψ
    simp only [paidP, mem_filter, mem_univ, true_and] at hψ
    have hty : tyR ψ.1 = ϑ := hψ.1
    have hk : kindT (tyR ψ.1) = 7 := by rw [hty]; simp [kindT, h12]
    rcases kind7_arr ψ.1 hk with ⟨s, j, v, y, hq⟩ | ⟨s, j, v, y, hq⟩ | ⟨s, v, w, hq⟩
    · rw [hq] at hty; rw [← hty] at h12; simp [tyR, tyMk] at h12
    · rw [hq] at hty; rw [← hty] at h12; simp [tyR, tyMk] at h12
    · refine ⟨s, v, w, hq, ?_⟩
      have hl : sideN s < tyB x := by have := sideN_lt s; unfold tyB; omega
      rw [hq] at hty; rw [← hty]; simp only [tyR, tyMk]; exact (Nat.mod_eq_of_lt hl).symm
  have hinj : Set.InjOn (fun ψ : (Ltr b S).Link => (arrSnd ψ.1).getD ⟨0, nT_pos x C⟩)
      (paidP (Ltr b S) t (fun ϑ' => ϑ' = ϑ) : Set (Ltr b S).Link) := by
    intro ψ hψ ψ' hψ' he
    have hp := (mem_filter.1 hψ).2.2
    have hp' := (mem_filter.1 hψ').2.2
    apply Subtype.ext
    obtain ⟨s, v, w, hq, hi⟩ := hkind ψ hψ
    obtain ⟨s', v', w', hq', hi'⟩ := hkind ψ' hψ'
    simp only [hq, hq', arrSnd, Option.getD_some] at he
    subst he
    have hs : s = s' := sideN_inj (by omega)
    subst hs
    have e1 := paid_junc t ψ hq hp
    have e2 := paid_junc t ψ' hq' hp'
    rw [e1] at e2; cases e2
    rw [hq, hq']
  exact (card_le_card_of_injOn _ (fun _ _ => mem_coe.2 (mem_univ _)) hinj).trans
    (by rw [card_univ, Fintype.card_fin])

/-- **For the canonical cores, the tasks with a second segment number at most `⌊n/P_h̄⌋`.** -/
theorem card_Vas_encT (hb : b ∈ extBranches (keyData x C) (params x))
    (τ : TrialTerm (keyData x C) (params x) S) (hr : τ.r ∈ recs (P := params x) b) :
    (Vas (encT b hb τ)).card ≤ nP (keyData x C) (params x) (params x).hbar := by
  have hr' := hr
  simp only [recs, mem_filter, mem_univ, true_and] at hr'
  obtain ⟨-, hD, -⟩ := hr'
  refine le_trans (card_le_card ?_) (Enc8Retained.card_Vr_le hD (fun i => Enc8Retained.tStd_pos i) _)
  intro v hv
  simp only [Vas, mem_filter, mem_univ, true_and, coresOf_encT] at hv
  by_contra hn
  simp [coreC, coreP, Enc8Paths.A0, hn] at hv

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.trial_arr_cnt
#print axioms PaperII.Batch8.G.BijG.trial_arr_ty
#print axioms PaperII.Batch8.G.BijG.trial_junc_ty
#print axioms PaperII.Batch8.G.BijG.card_Vas_encT
