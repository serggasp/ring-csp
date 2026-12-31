/-
Paper II, Appendix A, Part G, `enc:parameters`: the potential links of `ℒ_{𝔟,F,𝔛}` and of the
trial systems, by type ("the number `s`" of the proof): for every type `ϑ` the potential links of
`ϑ` are at most `a_ϑ 2^{m_ϑ}`, with `a_ϑ` an anchor count (`n`, `r'`, `n_rw`, …) and `m_ϑ` the
width of the rest (ball indices, thresholds, ranks).
-/
import PaperII.Proofs.Enc8ParamsG13
import PaperII.Proofs.Enc8AsmPotMain
import PaperII.Proofs.Enc8PayloadG12

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.multiGoal false

namespace PaperII.Batch8

namespace G

namespace Enc8ParamsG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 Enc8PayloadG

open Classical

noncomputable section

variable {B C : ℕ} {x : RedInput} {b : ExtBranch (keyData x C)} {m : ℕ}

/-! ### The tag and the index of a raw link -/

/-- The tag of a raw link (the first entry of its type). -/
def tagOf : RL x C b m → ℕ
  | .notice .. => 0
  | .copyL .. => 1
  | .copyW .. => 2
  | .cert .. => 3
  | .edgeH .. => 4
  | .edgeP _ => 5
  | .dummy _ => 5
  | .copy _ => 6
  | .outcome _ => 7
  | .asmT .. => 8
  | .asmP .. => 8
  | .request .. => 9
  | .base .. => 10
  | .arrF .. => 11
  | .arrS .. => 11
  | .junc .. => 12

/-- The index of a raw link (the second entry of its type, before the reduction mod `tyB`). -/
def idxOf : RL x C b m → ℕ
  | .notice i _ _ => i
  | .copyL i _ _ => i
  | .copyW i _ _ => i
  | .cert i _ _ _ _ _ => i
  | .edgeH z _ => pCls z
  | .edgeP _ => 0
  | .dummy _ => 0
  | .copy _ => 0
  | .outcome _ => 0
  | .asmT kk _ _ => kk
  | .asmP kk _ _ => kk
  | .request _ _ => 0
  | .base s _ => sideN s
  | .arrF s j _ _ => 2 * ((j : ℕ) + 1) + sideN s
  | .arrS s j _ _ => 2 * ((params x).hbar + 1 + j) + sideN s
  | .junc s _ _ => sideN s

lemma tyB_pos : 0 < tyB x := by unfold tyB; omega

lemma tyR_fst (l : RL x C b m) : ((tyR l).1 : ℕ) = tagOf l := by
  cases l <;> simp [tyR, tyMk, tagOf]

lemma tyR_snd (l : RL x C b m) : ((tyR l).2 : ℕ) = idxOf l % tyB x := by
  cases l <;> simp [tyR, tyMk, idxOf]

/-- Every index is below `tyB`. -/
lemma idxOf_lt (l : RL x C b m) : idxOf l < tyB x := by
  have hK : ∀ s : Side, sideN s ≤ 1 := fun s => by cases s <;> simp [sideN]
  cases l with
  | notice i _ _ => have := i.2; simp only [idxOf]; unfold tyB; omega
  | copyL i _ _ => have := i.2; simp only [idxOf]; unfold tyB; omega
  | copyW i _ _ => have := i.2; simp only [idxOf]; unfold tyB; omega
  | cert i _ _ _ _ _ => have := i.2; simp only [idxOf]; unfold tyB; omega
  | edgeH z _ => have := pCls_le (x := x) (C := C) (b := b) z; simp only [idxOf]; unfold tyB; omega
  | edgeP _ => simp only [idxOf]; unfold tyB; omega
  | dummy _ => simp only [idxOf]; unfold tyB; omega
  | copy _ => simp only [idxOf]; unfold tyB; omega
  | outcome _ => simp only [idxOf]; unfold tyB; omega
  | asmT kk _ _ => have := kk.2; simp only [idxOf]; unfold tyB; omega
  | asmP kk _ _ => have := kk.2; simp only [idxOf]; unfold tyB; omega
  | request _ _ => simp only [idxOf]; unfold tyB; omega
  | base s _ => have := hK s; simp only [idxOf]; unfold tyB; omega
  | arrF s j _ _ =>
      have := hK s; have := j.2
      have : (params x).hbar ≤ (params x).h := Nat.div_le_self _ _
      simp only [idxOf]; unfold tyB; omega
  | arrS s j _ _ =>
      have := hK s; have := j.2
      have : (params x).hbar ≤ (params x).h := Nat.div_le_self _ _
      simp only [idxOf]; unfold tyB; omega
  | junc s _ _ => have := hK s; simp only [idxOf]; unfold tyB; omega

lemma idxOf_eq {l : RL x C b m} {ϑ : TyG x} (h : tyR l = ϑ) : idxOf l = (ϑ.2 : ℕ) := by
  have := tyR_snd l
  rw [h] at this
  rw [this, Nat.mod_eq_of_lt (idxOf_lt l)]

lemma tagOf_eq {l : RL x C b m} {ϑ : TyG x} (h : tyR l = ϑ) : tagOf l = (ϑ.1 : ℕ) := by
  have := tyR_fst l
  rw [h] at this
  exact this.symm

/-! ### The potential links of a type -/

variable (S : List (Row (keyData x C)))

/-- The potential raw links of a type. -/
def potFin (ϑ : TyG x) : Finset (RL x C b S.length) :=
  univ.filter fun l => OKpot S l ∧ tyR l = ϑ

variable {S}

lemma mem_potFin {ϑ : TyG x} {l : RL x C b S.length} (hl : l ∈ potFin S ϑ) :
    OKpot S l ∧ tyR l = ϑ := by
  simpa [potFin] using hl

/-- A bound for the types whose links are a pair of tasks at distance at most `R`. -/
lemma card_ball_pairs (hb : b ∈ extBranches (keyData x C) (params x)) (R : ℕ)
    (T : Finset (RL x C b m)) (f : RL x C b m → Fin (keyData x C).n × Fin (keyData x C).n)
    (hf : Set.InjOn f T) (hmem : ∀ l ∈ T, (f l).2 ∈ ball (params x) b R (f l).1) :
    T.card ≤ (keyData x C).n * 2 ^ ((2 * lam x.Ngen + 1) * R) := by
  classical
  have hsub : ∀ l ∈ T, f l ∈ (univ : Finset (Fin (keyData x C).n)).biUnion
      fun v => (ball (params x) b R v).image fun w => (v, w) := fun l hl =>
    mem_biUnion.2 ⟨(f l).1, mem_univ _, mem_image.2 ⟨(f l).2, hmem l hl, rfl⟩⟩
  calc T.card ≤ ((univ : Finset (Fin (keyData x C).n)).biUnion
        fun v => (ball (params x) b R v).image fun w => (v, w)).card :=
        card_le_card_of_injOn f hsub hf
    _ ≤ ∑ _v : Fin (keyData x C).n, 2 ^ ((2 * lam x.Ngen + 1) * R) :=
        card_biUnion_le.trans (sum_le_sum fun v _ =>
          card_image_le.trans (Enc8PayloadG.card_ball_le (N := x.Ngen) hb R v))
    _ = (keyData x C).n * 2 ^ ((2 * lam x.Ngen + 1) * R) := by simp [mul_comm]

/-- The default task. -/
def dTask : Fin (keyData x C).n := ⟨0, nT_pos x C⟩

/-- The pair of tasks of a link of a ball type. -/
def pairOf : RL x C b m → Fin (keyData x C).n × Fin (keyData x C).n
  | .notice _ v w => (v, w)
  | .copyL _ u v => (u, v)
  | .copyW _ u y => (u, y)
  | .arrF _ _ v y => (v, y)
  | .arrS _ _ v y => (v, y)
  | .junc _ v w => (v, w)
  | _ => (dTask, dTask)

lemma tag_notice {ϑ : TyG x} (htag : (ϑ.1 : ℕ) = 0) {l : RL x C b S.length}
    (hl : l ∈ potFin S ϑ) : ∃ i v w, l = .notice i v w ∧ (i : ℕ) = (ϑ.2 : ℕ) ∧
      w ∈ ball (params x) b (4 ^ ((ϑ.2 : ℕ))) v := by
  obtain ⟨hok, hty⟩ := mem_potFin hl
  have ht := tagOf_eq hty
  have hi := idxOf_eq hty
  rw [htag] at ht
  cases l with
  | notice i v w =>
      refine ⟨i, v, w, rfl, by simpa [idxOf] using hi, ?_⟩
      rw [← (by simpa [idxOf] using hi : (i : ℕ) = (ϑ.2 : ℕ))]
      exact hok
  | _ => simp [tagOf] at ht

lemma tag_copyL {ϑ : TyG x} (htag : (ϑ.1 : ℕ) = 1) {l : RL x C b S.length}
    (hl : l ∈ potFin S ϑ) : ∃ i u v, l = .copyL i u v ∧ (i : ℕ) = (ϑ.2 : ℕ) ∧
      v ∈ ball (params x) b (4 ^ ((ϑ.2 : ℕ))) u := by
  obtain ⟨hok, hty⟩ := mem_potFin hl
  have ht := tagOf_eq hty
  have hi := idxOf_eq hty
  rw [htag] at ht
  cases l with
  | copyL i u v =>
      refine ⟨i, u, v, rfl, by simpa [idxOf] using hi, ?_⟩
      rw [← (by simpa [idxOf] using hi : (i : ℕ) = (ϑ.2 : ℕ))]
      exact hok
  | _ => simp [tagOf] at ht

lemma tag_copyW {ϑ : TyG x} (htag : (ϑ.1 : ℕ) = 2) {l : RL x C b S.length}
    (hl : l ∈ potFin S ϑ) : ∃ i u y, l = .copyW i u y ∧ (i : ℕ) = (ϑ.2 : ℕ) ∧
      y ∈ ball (params x) b (4 ^ ((ϑ.2 : ℕ))) u := by
  obtain ⟨hok, hty⟩ := mem_potFin hl
  have ht := tagOf_eq hty
  have hi := idxOf_eq hty
  rw [htag] at ht
  cases l with
  | copyW i u y =>
      refine ⟨i, u, y, rfl, by simpa [idxOf] using hi, ?_⟩
      rw [← (by simpa [idxOf] using hi : (i : ℕ) = (ϑ.2 : ℕ))]
      exact hok
  | _ => simp [tagOf] at ht

lemma card_tag012 (hb : b ∈ extBranches (keyData x C) (params x)) {ϑ : TyG x}
    (htag : (ϑ.1 : ℕ) = 0 ∨ (ϑ.1 : ℕ) = 1 ∨ (ϑ.1 : ℕ) = 2) :
    (potFin (b := b) S ϑ).card ≤
      (keyData x C).n * 2 ^ ((2 * lam x.Ngen + 1) * 4 ^ ((ϑ.2 : ℕ))) := by
  refine card_ball_pairs hb _ _ pairOf ?_ ?_
  · intro l hl l' hl' he
    rcases htag with h | h | h
    · obtain ⟨i, v, w, rfl, hi, -⟩ := tag_notice h hl
      obtain ⟨i', v', w', rfl, hi', -⟩ := tag_notice h hl'
      have : i = i' := Fin.ext (by omega)
      simp only [pairOf, Prod.mk.injEq] at he
      subst this; rw [he.1, he.2]
    · obtain ⟨i, v, w, rfl, hi, -⟩ := tag_copyL h hl
      obtain ⟨i', v', w', rfl, hi', -⟩ := tag_copyL h hl'
      have : i = i' := Fin.ext (by omega)
      simp only [pairOf, Prod.mk.injEq] at he
      subst this; rw [he.1, he.2]
    · obtain ⟨i, v, w, rfl, hi, -⟩ := tag_copyW h hl
      obtain ⟨i', v', w', rfl, hi', -⟩ := tag_copyW h hl'
      have : i = i' := Fin.ext (by omega)
      simp only [pairOf, Prod.mk.injEq] at he
      subst this; rw [he.1, he.2]
  · intro l hl
    rcases htag with h | h | h
    · obtain ⟨i, v, w, rfl, hi, hball⟩ := tag_notice h hl; exact hball
    · obtain ⟨i, v, w, rfl, hi, hball⟩ := tag_copyL h hl; exact hball
    · obtain ⟨i, v, w, rfl, hi, hball⟩ := tag_copyW h hl; exact hball

lemma sideN_inj' {s s' : Side} (h : sideN s = sideN s') : s = s' := by
  cases s <;> cases s' <;> simp [sideN] at h ⊢

lemma tag_arr {ϑ : TyG x} (htag : (ϑ.1 : ℕ) = 11) {l : RL x C b S.length}
    (hl : l ∈ potFin S ϑ) :
    (∃ (s : Side) (j : Fin (params x).hbar) (v y : Fin (keyData x C).n),
        l = .arrF s j v y ∧ 2 * ((j : ℕ) + 1) + sideN s = (ϑ.2 : ℕ) ∧
        y ∈ ball (params x) b (4 ^ ((ϑ.2 : ℕ) / 2)) v) ∨
    (∃ (s : Side) (j : Fin ((params x).h - (params x).hbar)) (v y : Fin (keyData x C).n),
        l = .arrS s j v y ∧ 2 * ((params x).hbar + 1 + (j : ℕ)) + sideN s = (ϑ.2 : ℕ) ∧
        y ∈ ball (params x) b (4 ^ ((ϑ.2 : ℕ) / 2)) v) := by
  obtain ⟨hok, hty⟩ := mem_potFin hl
  have ht := tagOf_eq hty
  have hi := idxOf_eq hty
  rw [htag] at ht
  cases l with
  | arrF s j v y =>
      have hidx : 2 * ((j : ℕ) + 1) + sideN s = (ϑ.2 : ℕ) := by simpa [idxOf] using hi
      have hs := Enc8ParamsG.sideN_le s
      have hdiv : (ϑ.2 : ℕ) / 2 = (j : ℕ) + 1 := by omega
      exact Or.inl ⟨s, j, v, y, rfl, hidx, by rw [hdiv]; exact hok⟩
  | arrS s j v y =>
      have hidx : 2 * ((params x).hbar + 1 + (j : ℕ)) + sideN s = (ϑ.2 : ℕ) := by simpa [idxOf] using hi
      have hs := Enc8ParamsG.sideN_le s
      have hdiv : (ϑ.2 : ℕ) / 2 = (params x).hbar + 1 + (j : ℕ) := by omega
      exact Or.inr ⟨s, j, v, y, rfl, hidx, by rw [hdiv]; exact hok⟩
  | _ => simp [tagOf] at ht

lemma card_tag11 (hb : b ∈ extBranches (keyData x C) (params x)) {ϑ : TyG x}
    (htag : (ϑ.1 : ℕ) = 11) :
    (potFin (b := b) S ϑ).card ≤
      (keyData x C).n * 2 ^ ((2 * lam x.Ngen + 1) * 4 ^ ((ϑ.2 : ℕ) / 2)) := by
  refine card_ball_pairs hb _ _ pairOf ?_ ?_
  · intro l hl l' hl' he
    rcases tag_arr htag hl with ⟨s, j, v, y, rfl, hidx, -⟩ | ⟨s, j, v, y, rfl, hidx, -⟩ <;>
      rcases tag_arr htag hl' with ⟨s', j', v', y', rfl, hidx', -⟩ | ⟨s', j', v', y', rfl, hidx', -⟩ <;>
      simp only [pairOf, Prod.mk.injEq] at he
    · have hs := Enc8ParamsG.sideN_le s; have hs' := Enc8ParamsG.sideN_le s'
      have hj : (j : ℕ) = (j' : ℕ) := by omega
      have : s = s' := sideN_inj' (by omega)
      subst this
      have : j = j' := Fin.ext hj
      subst this; rw [he.1, he.2]
    · have hs := Enc8ParamsG.sideN_le s; have hs' := Enc8ParamsG.sideN_le s'
      have := j.2
      omega
    · have hs := Enc8ParamsG.sideN_le s; have hs' := Enc8ParamsG.sideN_le s'
      have := j'.2
      omega
    · have hs := Enc8ParamsG.sideN_le s; have hs' := Enc8ParamsG.sideN_le s'
      have hj : (j : ℕ) = (j' : ℕ) := by omega
      have : s = s' := sideN_inj' (by omega)
      subst this
      have : j = j' := Fin.ext hj
      subst this; rw [he.1, he.2]
  · intro l hl
    rcases tag_arr htag hl with ⟨s, j, v, y, rfl, hidx, hball⟩ | ⟨s, j, v, y, rfl, hidx, hball⟩ <;>
      exact hball

lemma tag_junc {ϑ : TyG x} (htag : (ϑ.1 : ℕ) = 12) {l : RL x C b S.length}
    (hl : l ∈ potFin S ϑ) :
    ∃ (s : Side) (v w : Fin (keyData x C).n), l = .junc s v w ∧ sideN s = (ϑ.2 : ℕ) ∧
      w ∈ ball (params x) b (4 ^ (params x).hbar) v := by
  obtain ⟨hok, hty⟩ := mem_potFin hl
  have ht := tagOf_eq hty
  have hi := idxOf_eq hty
  rw [htag] at ht
  cases l with
  | junc s v w => exact ⟨s, v, w, rfl, by simpa [idxOf] using hi, hok.2⟩
  | _ => simp [tagOf] at ht

lemma card_tag12 (hb : b ∈ extBranches (keyData x C) (params x)) {ϑ : TyG x}
    (htag : (ϑ.1 : ℕ) = 12) :
    (potFin (b := b) S ϑ).card ≤
      (keyData x C).n * 2 ^ ((2 * lam x.Ngen + 1) * 4 ^ (params x).hbar) := by
  refine card_ball_pairs hb _ _ pairOf ?_ ?_
  · intro l hl l' hl' he
    obtain ⟨s, v, w, rfl, hs, -⟩ := tag_junc htag hl
    obtain ⟨s', v', w', rfl, hs', -⟩ := tag_junc htag hl'
    have : s = s' := sideN_inj' (by omega)
    subst this
    simp only [pairOf, Prod.mk.injEq] at he
    rw [he.1, he.2]
  · intro l hl
    obtain ⟨s, v, w, rfl, hs, hball⟩ := tag_junc htag hl
    exact hball

/-! ### Certificate steps -/

lemma card_insert2 {α : Type} [DecidableEq α] (a a' : α) (s : Finset α) :
    (insert a (insert a' s)).card ≤ s.card + 2 := by
  have h1 := card_insert_le a' s
  have h2 := card_insert_le a (insert a' s)
  omega

lemma tag_cert {ϑ : TyG x} (htag : (ϑ.1 : ℕ) = 3) {l : RL x C b S.length}
    (hl : l ∈ potFin S ϑ) :
    ∃ (i : Fin (params x).h) (kd : Option (Option (Fin (keyData x C).n)))
      (u : Fin (keyData x C).n) (j : Fin (params x).h) (role : Bool) (y : Fin (keyData x C).n),
      l = .cert i kd u j role y ∧ (i : ℕ) = (ϑ.2 : ℕ) ∧
      y ∈ ball (params x) b (3 * 4 ^ ((ϑ.2 : ℕ))) u ∧
      ∀ v, kd = some (some v) → v ∈ ball (params x) b (4 ^ ((ϑ.2 : ℕ))) u := by
  obtain ⟨hok, hty⟩ := mem_potFin hl
  have ht := tagOf_eq hty
  have hi := idxOf_eq hty
  rw [htag] at ht
  cases l with
  | cert i kd u j role y =>
      have hii : (i : ℕ) = (ϑ.2 : ℕ) := by simpa [idxOf] using hi
      refine ⟨i, kd, u, j, role, y, rfl, hii, ?_, ?_⟩
      · rw [← hii]; exact hok.2.1
      · rw [← hii]; exact hok.2.2
  | _ => simp [tagOf] at ht

/-- A code of a claim: `0` owner, `1` witness, `v + 2` the listed entry `v`. -/
def kdCode {n : ℕ} : Option (Option (Fin n)) → ℕ
  | none => 0
  | some none => 1
  | some (some v) => (v : ℕ) + 2

lemma kdCode_inj {n : ℕ} : Function.Injective (kdCode (n := n)) := by
  rintro (_ | (_ | v)) (_ | (_ | w)) h <;> simp [kdCode] at h ⊢
  omega

lemma card_tag3 (hb : b ∈ extBranches (keyData x C) (params x)) {ϑ : TyG x}
    (htag : (ϑ.1 : ℕ) = 3) :
    (potFin (b := b) S ϑ).card ≤ (keyData x C).n *
      2 ^ (4 * ((2 * lam x.Ngen + 1) * 4 ^ ((ϑ.2 : ℕ))) + (params x).h + 2) := by
  classical
  set c := (ϑ.2 : ℕ) with hc
  set L := 2 * lam x.Ngen + 1 with hL
  set f : RL x C b S.length →
      Fin (keyData x C).n × (ℕ × ℕ × Bool × Fin (keyData x C).n) := fun l =>
    match l with
    | .cert _ kd u j role y => (u, kdCode kd, (j : ℕ), role, y)
    | _ => (dTask, 0, 0, false, dTask) with hf
  set Rest : Fin (keyData x C).n → Finset (ℕ × ℕ × Bool × Fin (keyData x C).n) := fun u =>
    (insert 0 (insert 1 ((ball (params x) b (4 ^ c) u).image
      fun v : Fin (keyData x C).n => (v : ℕ) + 2))) ×ˢ
      ((range (params x).h) ×ˢ ((univ : Finset Bool) ×ˢ ball (params x) b (3 * 4 ^ c) u))
    with hRest
  set Tgt : Finset (Fin (keyData x C).n × (ℕ × ℕ × Bool × Fin (keyData x C).n)) :=
    (univ : Finset (Fin (keyData x C).n)).biUnion fun u => (Rest u).image fun t => (u, t) with hTgt
  have hmaps : ∀ l ∈ potFin (b := b) S ϑ, f l ∈ Tgt := by
    intro l hl
    obtain ⟨i, kd, u, j, role, y, rfl, hii, hy, hkd⟩ := tag_cert htag hl
    refine mem_biUnion.2 ⟨u, mem_univ _, mem_image.2 ⟨(kdCode kd, (j : ℕ), role, y), ?_, rfl⟩⟩
    refine mem_product.2 ⟨?_, mem_product.2 ⟨mem_range.2 j.2, mem_product.2 ⟨mem_univ _, hy⟩⟩⟩
    rcases kd with _ | kd'
    · exact mem_insert_self _ _
    · rcases kd' with _ | v
      · exact mem_insert_of_mem (mem_insert_self _ _)
      · refine mem_insert_of_mem (mem_insert_of_mem ?_)
        simpa [kdCode] using
          mem_image_of_mem (fun v : Fin (keyData x C).n => (v : ℕ) + 2) (hkd v rfl)
  have hinj : Set.InjOn f (potFin (b := b) S ϑ) := by
    intro l hl l' hl' he
    obtain ⟨i, kd, u, j, role, y, rfl, hii, -, -⟩ := tag_cert htag hl
    obtain ⟨i', kd', u', j', role', y', rfl, hii', -, -⟩ := tag_cert htag hl'
    have hieq : i = i' := Fin.ext (by omega)
    simp only [hf, Prod.mk.injEq] at he
    have hjeq : j = j' := Fin.ext he.2.2.1
    have hkdeq : kd = kd' := kdCode_inj he.2.1
    subst hieq; subst hjeq; subst hkdeq
    rw [he.1, he.2.2.2.1, he.2.2.2.2]
  have hcard := card_le_card_of_injOn f hmaps hinj
  refine hcard.trans ?_
  have hrest : ∀ u : Fin (keyData x C).n,
      (Rest u).card ≤ 2 ^ (4 * (L * 4 ^ c) + (params x).h + 2) := by
    intro u
    have hb1 : (ball (params x) b (4 ^ c) u).card ≤ 2 ^ (L * 4 ^ c) :=
      Enc8PayloadG.card_ball_le (N := x.Ngen) hb _ u
    have hb3 : (ball (params x) b (3 * 4 ^ c) u).card ≤ 2 ^ (L * (3 * 4 ^ c)) :=
      Enc8PayloadG.card_ball_le (N := x.Ngen) hb _ u
    have h2 : ((ball (params x) b (4 ^ c) u).image fun v : Fin (keyData x C).n =>
        (v : ℕ) + 2).card ≤ (ball (params x) b (4 ^ c) u).card := card_image_le
    have h1 : (insert 0 (insert 1 ((ball (params x) b (4 ^ c) u).image
        fun v : Fin (keyData x C).n => (v : ℕ) + 2))).card ≤
        ((ball (params x) b (4 ^ c) u).image fun v : Fin (keyData x C).n => (v : ℕ) + 2).card + 2 :=
      card_insert2 _ _ _
    have hLpos : 1 ≤ L * 4 ^ c := by
      have h4 : 1 ≤ 4 ^ c := Nat.one_le_pow _ _ (by norm_num)
      have : 1 ≤ L := by omega
      exact Nat.one_le_iff_ne_zero.2 (by positivity)
    have h2L : 2 ≤ 2 ^ (L * 4 ^ c) := by
      calc (2 : ℕ) = 2 ^ 1 := rfl
        _ ≤ 2 ^ (L * 4 ^ c) := Nat.pow_le_pow_right (by norm_num) hLpos
    have hKle : (insert 0 (insert 1 ((ball (params x) b (4 ^ c) u).image
        fun v : Fin (keyData x C).n => (v : ℕ) + 2))).card ≤ 2 ^ (L * 4 ^ c + 1) := by
      rw [pow_succ]; omega
    have hhle : (params x).h ≤ 2 ^ (params x).h := Nat.le_of_lt (Nat.lt_two_pow_self)
    have hcardR : (Rest u).card =
        (insert 0 (insert 1 ((ball (params x) b (4 ^ c) u).image
          fun v : Fin (keyData x C).n => (v : ℕ) + 2))).card * ((range (params x).h).card *
          (((univ : Finset Bool)).card * (ball (params x) b (3 * 4 ^ c) u).card)) := by
      simp [hRest, card_product, mul_assoc]
    rw [hcardR]
    have hsnd : (range (params x).h).card * (((univ : Finset Bool)).card *
        (ball (params x) b (3 * 4 ^ c) u).card) ≤
        2 ^ (params x).h * (2 * 2 ^ (L * (3 * 4 ^ c))) := by
      rw [card_range]
      have hbool : ((univ : Finset Bool)).card = 2 := rfl
      rw [hbool]
      exact Nat.mul_le_mul hhle (Nat.mul_le_mul_left _ hb3)
    calc _ ≤ 2 ^ (L * 4 ^ c + 1) * (2 ^ (params x).h * (2 * 2 ^ (L * (3 * 4 ^ c)))) :=
          Nat.mul_le_mul hKle hsnd
      _ = 2 ^ (L * 4 ^ c + 1 + ((params x).h + (1 + L * (3 * 4 ^ c)))) := by
          rw [← pow_succ', ← pow_add, ← pow_add]; ring_nf
      _ ≤ 2 ^ (4 * (L * 4 ^ c) + (params x).h + 2) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          have : L * (3 * 4 ^ c) = 3 * (L * 4 ^ c) := by ring
          omega
  calc Tgt.card ≤ ∑ u : Fin (keyData x C).n, ((Rest u).image fun t => (u, t)).card :=
        card_biUnion_le
    _ ≤ ∑ _u : Fin (keyData x C).n, 2 ^ (4 * (L * 4 ^ c) + (params x).h + 2) :=
        sum_le_sum fun u _ => card_image_le.trans (hrest u)
    _ = (keyData x C).n * 2 ^ (4 * (L * 4 ^ c) + (params x).h + 2) := by simp [mul_comm]

/-! ### Edges of test pairs and dummy edges, copies, outcomes, base links -/

lemma card_tag5 {ϑ : TyG x} (htag : (ϑ.1 : ℕ) = 5) :
    (potFin (b := b) S ϑ).card ≤ (keyData x C).r' + (keyData x C).n := by
  classical
  have hsub : potFin (b := b) S ϑ ⊆
      ((univ : Finset (Fin (keyData x C).r')).image fun t => (RL.edgeP t : RL x C b S.length)) ∪
      ((univ : Finset (Fin (keyData x C).n)).image fun v => (RL.dummy v : RL x C b S.length)) := by
    intro l hl
    obtain ⟨hok, hty⟩ := mem_potFin hl
    have ht := tagOf_eq hty
    rw [htag] at ht
    cases l with
    | edgeP t => exact mem_union_left _ (mem_image.2 ⟨t, mem_univ _, rfl⟩)
    | dummy v => exact mem_union_right _ (mem_image.2 ⟨v, mem_univ _, rfl⟩)
    | _ => simp [tagOf] at ht
  calc (potFin (b := b) S ϑ).card ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ (keyData x C).r' + (keyData x C).n := by
        have h1 := card_image_le (s := (univ : Finset (Fin (keyData x C).r')))
          (f := fun t => (RL.edgeP t : RL x C b S.length))
        have h2 := card_image_le (s := (univ : Finset (Fin (keyData x C).n)))
          (f := fun v => (RL.dummy v : RL x C b S.length))
        simp only [card_univ, Fintype.card_fin] at h1 h2
        omega

lemma card_tag6 {ϑ : TyG x} (htag : (ϑ.1 : ℕ) = 6) :
    (potFin (b := b) S ϑ).card ≤ (keyData x C).n := by
  classical
  have hsub : potFin (b := b) S ϑ ⊆
      ((univ : Finset (Fin (keyData x C).n)).image fun v => (RL.copy v : RL x C b S.length)) := by
    intro l hl
    obtain ⟨hok, hty⟩ := mem_potFin hl
    have ht := tagOf_eq hty
    rw [htag] at ht
    cases l with
    | copy v => exact mem_image.2 ⟨v, mem_univ _, rfl⟩
    | _ => simp [tagOf] at ht
  have h1 := card_image_le (s := (univ : Finset (Fin (keyData x C).n)))
    (f := fun v => (RL.copy v : RL x C b S.length))
  simp only [card_univ, Fintype.card_fin] at h1
  exact (card_le_card hsub).trans h1

lemma card_tag7 {ϑ : TyG x} (htag : (ϑ.1 : ℕ) = 7) :
    (potFin (b := b) S ϑ).card ≤ (keyData x C).r' := by
  classical
  have hsub : potFin (b := b) S ϑ ⊆
      ((univ : Finset (Fin (keyData x C).r')).image
        fun t => (RL.outcome t : RL x C b S.length)) := by
    intro l hl
    obtain ⟨hok, hty⟩ := mem_potFin hl
    have ht := tagOf_eq hty
    rw [htag] at ht
    cases l with
    | outcome t => exact mem_image.2 ⟨t, mem_univ _, rfl⟩
    | _ => simp [tagOf] at ht
  have h1 := card_image_le (s := (univ : Finset (Fin (keyData x C).r')))
    (f := fun t => (RL.outcome t : RL x C b S.length))
  simp only [card_univ, Fintype.card_fin] at h1
  exact (card_le_card hsub).trans h1

lemma card_tag10 {ϑ : TyG x} (htag : (ϑ.1 : ℕ) = 10) :
    (potFin (b := b) S ϑ).card ≤ 2 * M0 (params x) b := by
  classical
  have hsub : potFin (b := b) S ϑ ⊆
      (univ : Finset Side).biUnion fun s =>
        (univ : Finset (Fin (M0 (params x) b))).image
          fun q => (RL.base s q : RL x C b S.length) := by
    intro l hl
    obtain ⟨hok, hty⟩ := mem_potFin hl
    have ht := tagOf_eq hty
    rw [htag] at ht
    cases l with
    | base s q => exact mem_biUnion.2 ⟨s, mem_univ _, mem_image.2 ⟨q, mem_univ _, rfl⟩⟩
    | _ => simp [tagOf] at ht
  calc (potFin (b := b) S ϑ).card ≤ _ := card_le_card hsub
    _ ≤ ∑ _s : Side, M0 (params x) b := by
        refine card_biUnion_le.trans (sum_le_sum fun s _ => ?_)
        have h1 := card_image_le (s := (univ : Finset (Fin (M0 (params x) b))))
          (f := fun q => (RL.base s q : RL x C b S.length))
        simpa using h1
    _ = 2 * M0 (params x) b := by
        have : Fintype.card Side = 2 := by decide
        simp [this, mul_comm]

/-! ### Request links -/

lemma card_tag9 {ϑ : TyG x} (htag : (ϑ.1 : ℕ) = 9) :
    (potFin (b := b) S ϑ).card ≤ ∑ ς : Fin S.length, (S.get ς).card := by
  classical
  have hsub : potFin (b := b) S ϑ ⊆
      (univ : Finset (Fin S.length)).biUnion fun ς =>
        ((univ : Finset (Fin (M0 (params x) b))).filter fun q => posOf b q ∈ S.get ς).image
          fun q => (RL.request ς q : RL x C b S.length) := by
    intro l hl
    obtain ⟨hok, hty⟩ := mem_potFin hl
    have ht := tagOf_eq hty
    rw [htag] at ht
    cases l with
    | request ς q =>
        exact mem_biUnion.2 ⟨ς, mem_univ _,
          mem_image.2 ⟨q, mem_filter.2 ⟨mem_univ _, hok⟩, rfl⟩⟩
    | _ => simp [tagOf] at ht
  refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun ς _ => ?_))
  refine card_image_le.trans ?_
  refine card_le_card_of_injOn (fun q => posOf b q) ?_ ?_
  · intro q hq; exact (mem_filter.1 hq).2
  · intro q _ q' _ h; exact Enc8PayloadG.posOf_inj h

/-! ### Assembly links -/

lemma card_tag8 {ϑ : TyG x} (htag : (ϑ.1 : ℕ) = 8)
    (hfin : (potPairs x C b ((ϑ.2 : ℕ))).Finite) :
    (potFin (b := b) S ϑ).card ≤ 2 * (potPairs x C b ((ϑ.2 : ℕ))).ncard := by
  classical
  set c := (ϑ.2 : ℕ) with hc
  set f : RL x C b S.length →
      ((ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) × Bool := fun l =>
    match l with
    | .asmT _ z p => ((pcode z, pcode p), false)
    | .asmP _ q p => (((1, (q : ℕ), 0, 0, 0, 0), pcode p), true)
    | _ => (((0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0)), true) with hf
  have hmaps : ∀ l ∈ potFin (b := b) S ϑ, f l ∈ hfin.toFinset ×ˢ (univ : Finset Bool) := by
    intro l hl
    obtain ⟨hok, hty⟩ := mem_potFin hl
    have ht := tagOf_eq hty
    have hi := idxOf_eq hty
    rw [htag] at ht
    cases l with
    | asmT kk z p =>
        have hkk : (kk : ℕ) = c := by simpa [idxOf] using hi
        refine mem_product.2 ⟨?_, mem_univ _⟩
        simp only [hf, Set.Finite.mem_toFinset]
        have := hok.2.2
        rwa [hkk] at this
    | asmP kk q p =>
        have hkk : (kk : ℕ) = c := by simpa [idxOf] using hi
        obtain ⟨z, hz1, hz2, hz3⟩ := hok.2
        refine mem_product.2 ⟨?_, mem_univ _⟩
        simp only [hf, Set.Finite.mem_toFinset]
        have hcode : pcode z = (1, (q : ℕ), 0, 0, 0, 0) := by
          have hk := pKind_eq z
          have ha := pA_eq z
          rcases Enc8PayloadG.mem_Vpot_cases (Enc8PayloadG.pcode_spec z).1 with
            ⟨v, -, he⟩ | ⟨p', -, he⟩ | ⟨i, -, ρ, -, y, w, k, -, -, -, he⟩
          · rw [he] at hk; rw [hz1] at hk; simp at hk
          · rw [he] at ha ⊢; simp only at ha; rw [← hz2, ha]
          · rw [he] at hk; rw [hz1] at hk; simp at hk
        rw [← hcode, ← hkk]
        exact hz3
    | _ => simp [tagOf] at ht
  have hinj : Set.InjOn f (potFin (b := b) S ϑ) := by
    intro l hl l' hl' he
    obtain ⟨hok, hty⟩ := mem_potFin hl
    obtain ⟨hok', hty'⟩ := mem_potFin hl'
    have ht := tagOf_eq hty
    have ht' := tagOf_eq hty'
    have hi := idxOf_eq hty
    have hi' := idxOf_eq hty'
    rw [htag] at ht ht'
    cases l with
    | asmT kk z p =>
        have hkk : (kk : ℕ) = c := by simpa [idxOf] using hi
        cases l' with
        | asmT kk' z' p' =>
            have hkk' : (kk' : ℕ) = c := by simpa [idxOf] using hi'
            simp only [hf, Prod.mk.injEq] at he
            have h1 : z = z' := Enc8PayloadG.pcode_inj he.1.1
            have h2 : p = p' := Enc8PayloadG.pcode_inj he.1.2
            have h3 : kk = kk' := Fin.ext (by omega)
            rw [h1, h2, h3]
        | asmP kk' q' p' => simp only [hf, Prod.mk.injEq] at he; exact absurd he.2 (by simp)
        | _ => simp [tagOf] at ht'
    | asmP kk q p =>
        have hkk : (kk : ℕ) = c := by simpa [idxOf] using hi
        cases l' with
        | asmT kk' z' p' => simp only [hf, Prod.mk.injEq] at he; exact absurd he.2 (by simp)
        | asmP kk' q' p' =>
            have hkk' : (kk' : ℕ) = c := by simpa [idxOf] using hi'
            simp only [hf, Prod.mk.injEq] at he
            have h2 : p = p' := Enc8PayloadG.pcode_inj he.1.2
            have hq : (q : ℕ) = (q' : ℕ) := he.1.1.2.1
            have h3 : kk = kk' := Fin.ext (by omega)
            rw [h2, h3, Fin.ext hq]
        | _ => simp [tagOf] at ht'
    | _ => simp [tagOf] at ht
  calc (potFin (b := b) S ϑ).card ≤ (hfin.toFinset ×ˢ (univ : Finset Bool)).card :=
        card_le_card_of_injOn f hmaps hinj
    _ = 2 * (potPairs x C b c).ncard := by
        rw [card_product, Set.ncard_eq_toFinset_card _ hfin]
        have h2 : (univ : Finset Bool).card = 2 := rfl
        rw [h2, mul_comm]

/-! ### Edge links of retained arcs -/

/-- The shape of a potential hosted port. -/
lemma hosted_shape {z : PV x C b} (hk : pKind z = 2) :
    ∃ (i ρ k : ℕ) (y w : Fin (keyData x C).n), i < (params x).h ∧ ρ < 4 ∧ 1 ≤ k ∧
      k ≤ (params x).t i ∧ w ∈ ball (params x) b (2 * 4 ^ i) y ∧
      pcode z = (2, i, ρ, (y : ℕ), k, (w : ℕ)) ∧
      pkey z = [2, i, ρ, (y : ℕ), k, hostSide ρ (y : ℕ) (w : ℕ), (w : ℕ)] ∧
      pCls z = i ∧ (pTask z : ℕ) = (w : ℕ) := by
  have hk' := pKind_eq z
  have ha := pA_eq z
  rcases Enc8PayloadG.mem_Vpot_cases (Enc8PayloadG.pcode_spec z).1 with
    ⟨v, -, he⟩ | ⟨p', -, he⟩ | ⟨i, hi, ρ, hρ, y, w, k, hk1, hk2, hdist, he⟩
  · rw [he] at hk'; rw [hk] at hk'; simp at hk'
  · rw [he] at hk'; rw [hk] at hk'; simp at hk'
  · refine ⟨i, ρ, k, y, w, hi, hρ, hk1, ?_, ?_, he, ?_, ?_, ?_⟩
    · have := Enc8RecId.params_t x i
      split_ifs at hk2 <;> omega
    · simpa [ball] using hdist
    · have hkey := (Enc8PayloadG.pcode_spec z).2
      rw [he] at hkey
      rw [← hkey]
      simp [potKey]
    · have : pA z = i := by rw [ha, he]
      unfold pCls; rw [hk, this]; simp
    · have hne : pKind z ≠ 1 := by rw [hk]; omega
      rw [Enc8PayloadG.pTask_eq hne, he]
      simp [potTask]

/-- The issuers' ports of a mass class. -/
lemma card_issuer (c : ℕ) :
    ((univ : Finset (PV x C b)).filter fun z => IsIssuerPort z ∧ pCls z = c).card ≤
      4 * ((params x).t c * (keyData x C).n) := by
  classical
  set T := (univ : Finset (PV x C b)).filter fun z => IsIssuerPort z ∧ pCls z = c with hT
  have hmaps : ∀ z ∈ T, (fun z : PV x C b =>
      ((pkey z).getD 2 0, (pkey z).getD 4 0, (pkey z).getD 6 0)) z ∈
      (range 4) ×ˢ ((Icc 1 ((params x).t c)) ×ˢ (range (keyData x C).n)) := by
    intro z hz
    obtain ⟨-, hiss, hcls⟩ := mem_filter.1 hz
    obtain ⟨i, ρ, k, y, w, hi, hρ, hk1, hk2, hball, hcode, hkey, hcl, htask⟩ :=
      hosted_shape hiss.1
    have hic : i = c := by rw [← hcl, hcls]
    subst hic
    simp only []
    rw [hkey]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    refine mem_product.2 ⟨mem_range.2 hρ, mem_product.2 ⟨mem_Icc.2 ⟨hk1, hk2⟩, ?_⟩⟩
    exact mem_range.2 w.2
  have hinj : Set.InjOn (fun z : PV x C b =>
      ((pkey z).getD 2 0, (pkey z).getD 4 0, (pkey z).getD 6 0)) T := by
    intro z hz z' hz' he
    obtain ⟨-, hiss, hcls⟩ := mem_filter.1 hz
    obtain ⟨-, hiss', hcls'⟩ := mem_filter.1 hz'
    obtain ⟨i, ρ, k, y, w, hi, hρ, hk1, hk2, hball, hcode, hkey, hcl, htask⟩ :=
      hosted_shape hiss.1
    obtain ⟨i', ρ', k', y', w', hi', hρ', hk1', hk2', hball', hcode', hkey', hcl', htask'⟩ :=
      hosted_shape hiss'.1
    have hyw : (y : ℕ) = (w : ℕ) := by
      have := hiss.2; rw [hkey] at this; simpa using this
    have hyw' : (y' : ℕ) = (w' : ℕ) := by
      have := hiss'.2; rw [hkey'] at this; simpa using this
    have hic : i = c := by rw [← hcl, hcls]
    have hic' : i' = c := by rw [← hcl', hcls']
    simp only [hkey, hkey', List.getD_cons_succ, List.getD_cons_zero, Prod.mk.injEq] at he
    apply Enc8PayloadG.pkey_inj
    rw [hkey, hkey', hic, hic', hyw, hyw', he.1, he.2.1, he.2.2]
  calc T.card ≤ ((range 4) ×ˢ ((Icc 1 ((params x).t c)) ×ˢ (range (keyData x C).n))).card :=
        card_le_card_of_injOn _ hmaps hinj
    _ = 4 * ((params x).t c * (keyData x C).n) := by
        simp [card_product]

lemma tag_edgeH {ϑ : TyG x} (htag : (ϑ.1 : ℕ) = 4) {l : RL x C b S.length}
    (hl : l ∈ potFin S ϑ) :
    ∃ z z' : PV x C b, l = .edgeH z z' ∧ IsIssuerPort z ∧ pCls z = (ϑ.2 : ℕ) ∧
      pKind z' = 2 ∧ (pkey z).take 5 = (pkey z').take 5 := by
  obtain ⟨hok, hty⟩ := mem_potFin hl
  have ht := tagOf_eq hty
  have hi := idxOf_eq hty
  rw [htag] at ht
  cases l with
  | edgeH z z' =>
      exact ⟨z, z', rfl, hok.1, by simpa [idxOf] using hi, hok.2.1, hok.2.2.1⟩
  | _ => simp [tagOf] at ht

set_option maxHeartbeats 1000000 in
lemma card_tag4 (hb : b ∈ extBranches (keyData x C) (params x)) {ϑ : TyG x}
    (htag : (ϑ.1 : ℕ) = 4) :
    (potFin (b := b) S ϑ).card ≤
      (4 * ((params x).t ((ϑ.2 : ℕ)) * (keyData x C).n)) *
        2 ^ ((2 * lam x.Ngen + 1) * (2 * 4 ^ ((ϑ.2 : ℕ)))) := by
  classical
  set c := (ϑ.2 : ℕ) with hc
  set Iss := (univ : Finset (PV x C b)).filter fun z => IsIssuerPort z ∧ pCls z = c with hIss
  set f : RL x C b S.length → ℕ × ℕ := fun l =>
    match l with
    | .edgeH z z' => ((z : ℕ), (pTask z' : ℕ))
    | _ => (0, 0) with hf
  have hends : ∀ l ∈ potFin (b := b) S ϑ, ∃ z z' : PV x C b, l = .edgeH z z' ∧ z ∈ Iss ∧
      pKind z' = 2 ∧ (pkey z).take 5 = (pkey z').take 5 ∧
      pTask z' ∈ ball (params x) b (2 * 4 ^ c) (pTask z) ∧
      (∀ z'' : PV x C b, pKind z'' = 2 → (pkey z).take 5 = (pkey z'').take 5 →
        pTask z'' = pTask z' → z'' = z') := by
    intro l hl
    obtain ⟨z, z', rfl, hiss, hcls, hk2, hpre⟩ := tag_edgeH htag hl
    refine ⟨z, z', rfl, mem_filter.2 ⟨mem_univ _, hiss, hcls⟩, hk2, hpre, ?_, ?_⟩
    · obtain ⟨i, ρ, k, y, w, hi, hρ, hk1, hk2', hball, hcode, hkey, hcl, htask⟩ :=
        hosted_shape hiss.1
      obtain ⟨i', ρ', k', y', w', hi'', hρ', hk1', hk2'', hball', hcode', hkey', hcl', htask'⟩ :=
        hosted_shape hk2
      have hyw : (y : ℕ) = (w : ℕ) := by
        have := hiss.2; rw [hkey] at this; simpa using this
      have hpre' := hpre
      rw [hkey, hkey'] at hpre'
      simp only [List.take_succ_cons, List.take_zero] at hpre'
      have hi1 : i = i' := by simpa using congrArg (fun t : List ℕ => t.getD 1 0) hpre'
      have hy1 : (y : ℕ) = (y' : ℕ) := by
        simpa using congrArg (fun t : List ℕ => t.getD 3 0) hpre'
      have hic : i = c := by rw [← hcl, hcls]
      have hz : pTask z = y := Fin.ext (by rw [htask, hyw])
      have hz' : pTask z' = w' := Fin.ext htask'
      have hyy : y = y' := Fin.ext hy1
      rw [hz, hz', hyy, ← hic, hi1]
      exact hball'
    · intro z'' hk'' hpre'' htask''
      obtain ⟨i', ρ', k', y', w', hi'', hρ', hk1', hk2'', hball', hcode', hkey', hcl', htask'⟩ :=
        hosted_shape hk2
      obtain ⟨i2, ρ2, k2, y2, w2, hi2, hρ2, hk12, hk22, hball2, hcode2, hkey2, hcl2, htask2⟩ :=
        hosted_shape hk''
      apply Enc8PayloadG.pkey_inj
      have hw : (w2 : ℕ) = (w' : ℕ) := by rw [← htask2, ← htask', htask'']
      have hpre3 : (pkey z'').take 5 = (pkey z').take 5 := by rw [← hpre'', hpre]
      rw [hkey2, hkey'] at hpre3
      simp only [List.take_succ_cons, List.take_zero] at hpre3
      have e1 : i2 = i' := by simpa using congrArg (fun t : List ℕ => t.getD 1 0) hpre3
      have e2 : ρ2 = ρ' := by simpa using congrArg (fun t : List ℕ => t.getD 2 0) hpre3
      have e3 : (y2 : ℕ) = (y' : ℕ) := by
        simpa using congrArg (fun t : List ℕ => t.getD 3 0) hpre3
      have e4 : k2 = k' := by simpa using congrArg (fun t : List ℕ => t.getD 4 0) hpre3
      rw [hkey2, hkey', e1, e2, e3, e4, hw]
  have hmaps : ∀ l ∈ potFin (b := b) S ϑ, f l ∈
      Iss.biUnion fun z => (ball (params x) b (2 * 4 ^ c) (pTask z)).image
        fun w : Fin (keyData x C).n => ((z : ℕ), (w : ℕ)) := by
    intro l hl
    obtain ⟨z, z', rfl, hz, -, -, hball, -⟩ := hends l hl
    exact mem_biUnion.2 ⟨z, hz, mem_image.2 ⟨pTask z', hball, rfl⟩⟩
  have hinj : Set.InjOn f (potFin (b := b) S ϑ) := by
    intro l hl l' hl' he
    obtain ⟨z, z', hl1, hz, -, -, hball, huniq⟩ := hends l hl
    obtain ⟨w, w', hl2, hw, hk2w, hprew, hballw, -⟩ := hends l' hl'
    subst hl1; subst hl2
    simp only [hf, Prod.mk.injEq] at he
    have hzw : z = w := Fin.ext he.1
    subst hzw
    have : w' = z' := huniq w' hk2w hprew (Fin.ext he.2.symm)
    rw [this]
  calc (potFin (b := b) S ϑ).card ≤ _ := card_le_card_of_injOn f hmaps hinj
    _ ≤ ∑ z ∈ Iss, 2 ^ ((2 * lam x.Ngen + 1) * (2 * 4 ^ c)) :=
        card_biUnion_le.trans (sum_le_sum fun z _ =>
          card_image_le.trans (Enc8PayloadG.card_ball_le (N := x.Ngen) hb _ _))
    _ = Iss.card * 2 ^ ((2 * lam x.Ngen + 1) * (2 * 4 ^ c)) := by simp [mul_comm]
    _ ≤ (4 * ((params x).t c * (keyData x C).n)) *
          2 ^ ((2 * lam x.Ngen + 1) * (2 * 4 ^ c)) :=
        Nat.mul_le_mul_right _ (card_issuer c)

end

end Enc8ParamsG

end G

end PaperII.Batch8
