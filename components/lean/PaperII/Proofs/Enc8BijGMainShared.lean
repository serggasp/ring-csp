import PaperII.Proofs.Enc8BijGTrArr
import PaperII.Proofs.Enc8BijGTrRec

/-! `enc:bijection` (Part G): **the kinds that `ℒ_{𝔟,F,𝔛}` shares with the trial system.** The
record, request, base, array and junction links of `ℒ_{𝔟,F,𝔛}` carry the payloads of the task
cores (the first component of a task value), the rows and the position values, exactly as in the
trial system; so the counts of `Enc8BijGTrRec`, `Enc8BijGTrReq`, `Enc8BijGTrBase` and
`Enc8BijGTrArr` hold for every term of `ℒ_{𝔟,F,𝔛}`. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {S : List (Row (keyData x C))}
  {X : Expo.Cand (nPV x C b)}

/-- The task cores of a term of `ℒ_{𝔟,F,𝔛}`. -/
def coresM (t : (Lsys b S X).Term) : Fin (keyData x C).n → TaskCore x C := fun v => (t (.inl v)).1

/-- The position values of a term of `ℒ_{𝔟,F,𝔛}`. -/
def posvM (t : (Lsys b S X).Term) : Fin (M0 (params x) b) → PosV x C :=
  fun q => t (.inr (.inr (.inr (.inr (.inr q)))))

/-- The row of a term of `ℒ_{𝔟,F,𝔛}` at `ς`. -/
def rowM (t : (Lsys b S X).Term) (ς : Fin S.length) : Row (keyData x C) :=
  t (.inr (.inr (.inr (.inr (.inl ς)))))

/-! ### Record links -/

lemma pay_rec_eqM (t : (Lsys b S X).Term) (ψ : (Lsys b S X).Link) {i : Fin (params x).h} (hi : recLvl i ψ.1) :
    (Lsys b S X).pay ψ (t ((Lsys b S X).snd ψ)) = payRec b (coresM t) ψ.1 := by
  obtain ⟨l, hl⟩ := ψ
  cases l <;> simp only [recLvl] at hi <;> rfl

/-- The paid record links of level `i`. -/
def recBM (t : (Lsys b S X).Term) (i : Fin (params x).h) : Finset (Lsys b S X).Link :=
  univ.filter fun ψ => recLvl i ψ.1 ∧ ((Lsys b S X).pay ψ (t ((Lsys b S X).snd ψ))).isSome

lemma card_recBM (t : (Lsys b S X).Term) (hr : recOf (coresM t) ∈ recs (P := params x) b)
    (i : Fin (params x).h) :
    (recBM t i).card ≤ 2 * ((i : ℕ) + 1) * ((params x).t i + 2) * nP (keyData x C) (params x) i := by
  have key := card_rec_le (coresM t) hr i ((recBM t i).map (Function.Embedding.subtype _)) ?_
  · exact le_trans (le_of_eq (card_map _).symm) key
  intro l hl
  obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_map.1 hl
  obtain ⟨hi, hp⟩ := (Finset.mem_filter.1 hψ).2
  exact ⟨hi, by
    show (payRec b (coresM t) ψ.1).isSome = true
    rwa [← pay_rec_eqM t ψ hi]⟩

lemma len_recBM (t : (Lsys b S X).Term) (i : Fin (params x).h) (ψ : (Lsys b S X).Link) (hψ : ψ ∈ recBM t i) :
    plen (Lsys b S X) t ψ ≤ recPayMax x C b i := by
  simp only [recBM, mem_filter, mem_univ, true_and] at hψ
  obtain ⟨hi, hp⟩ := hψ
  have he := pay_rec_eqM t ψ hi
  rw [he] at hp
  obtain ⟨pl, hpl⟩ := Option.isSome_iff_exists.1 hp
  simp only [plen, he, hpl, Option.map_some, Option.getD_some]
  exact recPay_len (coresM t) i ψ.1 hi hpl

lemma paidP_rec_subM (t : (Lsys b S X).Term) :
    paidP (Lsys b S X) t (fun ϑ => kindT ϑ = 0) ⊆ univ.biUnion (recBM t) := by
  intro ψ hψ
  simp only [paidP, mem_filter, mem_univ, true_and] at hψ
  obtain ⟨i, hi⟩ := recLvl_of_kind ψ.1 hψ.1
  simp only [mem_biUnion, mem_univ, true_and, recBM, mem_filter]
  exact ⟨i, hi, hψ.2⟩

lemma recB_disjM (t : (Lsys b S X).Term) :
    ((univ : Finset (Fin (params x).h)) : Set (Fin (params x).h)).PairwiseDisjoint (recBM t) := by
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro ψ h1 h2
  simp only [recBM, mem_filter, mem_univ, true_and] at h1 h2
  exact hij (recLvl_uniq h1.1 h2.1)

/-- **The record kind of a term of `ℒ_{𝔟,F,𝔛}`: count.** -/
theorem main_rec_cnt (t : (Lsys b S X).Term) (hr : recOf (coresM t) ∈ recs (P := params x) b) :
    ∑ γ ∈ univ.filter (fun γ : (Lsys b S X).Chan => kindT γ.1.2.2 = 0), ((Lsys b S X).outer t).cnt γ ≤
      ∑ i ∈ range (params x).h, 2 * (i + 1) * ((params x).t i + 2) * nP (keyData x C) (params x) i := by
  have h1 := sum_cnt_le (Lsys b S X) t (fun ϑ => kindT ϑ = 0)
  refine le_trans (by convert h1 using 2; ext γ; simp) ?_
  refine (card_le_card (paidP_rec_subM t)).trans ?_
  rw [card_biUnion (recB_disjM t)]
  rw [← Fin.sum_univ_eq_sum_range (fun i => 2 * (i + 1) * ((params x).t i + 2) * nP (keyData x C) (params x) i)]
  exact sum_le_sum fun i _ => card_recBM t hr i

/-- **The record kind of a term of `ℒ_{𝔟,F,𝔛}`: length.** -/
theorem main_rec_len (t : (Lsys b S X).Term) (hr : recOf (coresM t) ∈ recs (P := params x) b) :
    ∑ γ ∈ univ.filter (fun γ : (Lsys b S X).Chan => kindT γ.1.2.2 = 0), ((Lsys b S X).outer t).len γ ≤
      ∑ i ∈ range (params x).h,
        2 * (i + 1) * ((params x).t i + 2) * nP (keyData x C) (params x) i * recPayMax x C b i := by
  have h1 := sum_len_le (Lsys b S X) t (fun ϑ => kindT ϑ = 0)
  refine le_trans (by convert h1 using 2; ext γ; simp) ?_
  refine (sum_le_sum_of_subset (paidP_rec_subM t)).trans ?_
  rw [sum_biUnion (recB_disjM t)]
  rw [← Fin.sum_univ_eq_sum_range (fun i => 2 * (i + 1) * ((params x).t i + 2) *
    nP (keyData x C) (params x) i * recPayMax x C b i)]
  refine sum_le_sum fun i _ => ?_
  refine (sum_le_sum fun ψ hψ => len_recBM t i ψ hψ).trans ?_
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_recBM t hr i)

/-- **The record links of one type `record_{i,ρ}` in a term of `ℒ_{𝔟,F,𝔛}`.** -/
theorem main_rec_ty (t : (Lsys b S X).Term) (hr : recOf (coresM t) ∈ recs (P := params x) b)
    (ϑ : TyG x) (h4 : (ϑ.1 : ℕ) < 4) (hh : (ϑ.2 : ℕ) < (params x).h) :
    ∑ γ ∈ univ.filter (fun γ : (Lsys b S X).Chan => γ.1.2.2 = ϑ), ((Lsys b S X).outer t).cnt γ ≤
      2 * ((ϑ.2 : ℕ) + 1) * ((params x).t ϑ.2 + 2) * nP (keyData x C) (params x) ϑ.2 := by
  refine (sum_cnt_le (Lsys b S X) t (fun ϑ' => ϑ' = ϑ)).trans ?_
  refine le_trans (card_le_card ?_) (card_recBM t hr ⟨ϑ.2, hh⟩)
  intro ψ hψ
  simp only [paidP, mem_filter, mem_univ, true_and] at hψ
  simp only [recBM, mem_filter, mem_univ, true_and]
  exact ⟨recLvl_of_ty ψ.1 ϑ hψ.1 h4 hh, hψ.2⟩

/-- **A type of level at least `h` with tag `< 4` carries no link.** -/
theorem main_rec_ty_high (t : (Lsys b S X).Term) (ϑ : TyG x) (h4 : (ϑ.1 : ℕ) < 4)
    (hh : ¬ (ϑ.2 : ℕ) < (params x).h) :
    ∑ γ ∈ univ.filter (fun γ : (Lsys b S X).Chan => γ.1.2.2 = ϑ), ((Lsys b S X).outer t).cnt γ = 0 := by
  refine Nat.eq_zero_of_le_zero ((sum_cnt_le (Lsys b S X) t (fun ϑ' => ϑ' = ϑ)).trans ?_)
  rw [Nat.le_zero, card_eq_zero, eq_empty_iff_forall_notMem]
  intro ψ hψ
  simp only [paidP, mem_filter, mem_univ, true_and] at hψ
  obtain ⟨l, hl⟩ := ψ
  have hty := hψ.1
  change tyR l = ϑ at hty
  subst hty
  cases l with
  | notice i _ _ => exact hh (by simp only [tyR]; rw [tyMk_snd]; exact i.2)
  | copyL i _ _ => exact hh (by simp only [tyR]; rw [tyMk_snd]; exact i.2)
  | copyW i _ _ => exact hh (by simp only [tyR]; rw [tyMk_snd]; exact i.2)
  | cert i _ _ _ _ _ => exact hh (by simp only [tyR]; rw [tyMk_snd]; exact i.2)
  | _ => simp [tyR, tyMk] at h4

/-! ### Request links -/

lemma paid_reqM (t : (Lsys b S X).Term) (ψ : (Lsys b S X).Link) (ς : Fin S.length) (q : Fin (M0 (params x) b))
    (hψ : ψ.1 = .request ς q) :
    (Lsys b S X).pay ψ (t ((Lsys b S X).snd ψ)) = payRow q (rowM t ς) := by
  obtain ⟨l, hl⟩ := ψ
  simp only at hψ
  subst hψ
  rfl

/-- **The request kind of a term of `ℒ_{𝔟,F,𝔛}`: count.** -/
theorem main_req_cnt (t : (Lsys b S X).Term) :
    ∑ γ ∈ univ.filter (fun γ : (Lsys b S X).Chan => kindT γ.1.2.2 = 5), ((Lsys b S X).outer t).cnt γ ≤
      ∑ ς, (rowM t ς).card := by
  have h1 := sum_cnt_le (Lsys b S X) t (fun ϑ => kindT ϑ = 5)
  refine le_trans (by convert h1 using 2; ext γ; simp) ?_
  let T : Finset (Fin S.length × (Fin (keyData x C).n × Fin (keyData x C).n)) :=
    univ.biUnion fun ς => (rowM t ς).image fun p => (ς, p)
  have hT : T.card ≤ ∑ ς, (rowM t ς).card :=
    card_biUnion_le.trans (sum_le_sum fun ς _ => card_image_le)
  refine le_trans ?_ ((card_map (Function.Embedding.some)).le.trans hT)
  refine card_le_card_of_injOn (fun ψ => reqKey ψ.1) ?_ ?_
  · intro ψ hψ
    simp only [paidP, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hψ
    obtain ⟨ς, q, hq⟩ := kind5_req ψ.1 hψ.1
    have hp := hψ.2
    rw [paid_reqM t ψ ς q hq] at hp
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

/-- **The request kind of a term of `ℒ_{𝔟,F,𝔛}`: length `0`.** -/
theorem main_req_len (t : (Lsys b S X).Term) :
    ∑ γ ∈ univ.filter (fun γ : (Lsys b S X).Chan => kindT γ.1.2.2 = 5), ((Lsys b S X).outer t).len γ = 0 := by
  have h1 := sum_len_le (Lsys b S X) t (fun ϑ => kindT ϑ = 5)
  refine Nat.eq_zero_of_le_zero (le_trans (by convert h1 using 2; ext γ; simp) ?_)
  refine le_of_eq (sum_eq_zero fun ψ hψ => ?_)
  simp only [paidP, mem_filter, mem_univ, true_and] at hψ
  obtain ⟨ς, q, hq⟩ := kind5_req ψ.1 hψ.1
  simp only [plen, paid_reqM t ψ ς q hq, payRow]
  split_ifs <;> rfl

/-! ### Base links -/

lemma paid_baseM (t : (Lsys b S X).Term) (ψ : (Lsys b S X).Link) (s : Side) (q : Fin (M0 (params x) b))
    (hψ : ψ.1 = .base s q) :
    (Lsys b S X).pay ψ (t ((Lsys b S X).snd ψ)) = payPos s (posvM t q) := by
  obtain ⟨l, hl⟩ := ψ
  simp only at hψ
  subst hψ
  rfl

/-- **The base kind of a term of `ℒ_{𝔟,F,𝔛}`: count.** -/
theorem main_base_cnt (t : (Lsys b S X).Term) :
    ∑ γ ∈ univ.filter (fun γ : (Lsys b S X).Chan => kindT γ.1.2.2 = 6), ((Lsys b S X).outer t).cnt γ ≤
      2 * (univ.filter fun q => ((posvM t q).2).isSome).card := by
  have h1 := sum_cnt_le (Lsys b S X) t (fun ϑ => kindT ϑ = 6)
  refine le_trans (by convert h1 using 2; ext γ; simp) ?_
  let T := range 2 ×ˢ (univ.filter fun q => ((posvM t q).2).isSome)
  have hT : T.card = 2 * (univ.filter fun q => ((posvM t q).2).isSome).card := by
    simp [T, card_product]
  rw [← hT, ← card_map (Function.Embedding.some (α := ℕ × Fin (M0 (params x) b)))]
  refine card_le_card_of_injOn (fun ψ => baseKey ψ.1) ?_ ?_
  · intro ψ hψ
    simp only [paidP, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hψ
    obtain ⟨s, q, hq⟩ := kind6_base ψ.1 hψ.1
    have hp := hψ.2
    rw [paid_baseM t ψ s q hq] at hp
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

/-! ### Array and junction links -/

/-- The tasks with a second segment. -/
def VasM (t : (Lsys b S X).Term) : Finset (Fin (keyData x C).n) :=
  univ.filter fun v => ((coresM t v).as).isSome

lemma paid_arrFM (t : (Lsys b S X).Term) (ψ : (Lsys b S X).Link) {s j v y} (hψ : ψ.1 = .arrF s j v y)
    (hp : ((Lsys b S X).pay ψ (t ((Lsys b S X).snd ψ))).isSome) : (coresM t v).af s j = some y := by
  obtain ⟨l, hl⟩ := ψ
  simp only at hψ
  subst hψ
  change (payTask b (m := S.length) (.arrF s j v y) (coresM t v)).isSome at hp
  simp only [payTask] at hp
  by_contra h
  rw [if_neg h] at hp
  simp at hp

lemma paid_arrSM (t : (Lsys b S X).Term) (ψ : (Lsys b S X).Link) {s j v y} (hψ : ψ.1 = .arrS s j v y)
    (hp : ((Lsys b S X).pay ψ (t ((Lsys b S X).snd ψ))).isSome) :
    ∃ g, (coresM t v).as = some g ∧ g s j = some y := by
  obtain ⟨l, hl⟩ := ψ
  simp only at hψ
  subst hψ
  change (payTask b (m := S.length) (.arrS s j v y) (coresM t v)).isSome at hp
  simp only [payTask] at hp
  revert hp
  cases (coresM t v).as with
  | none => simp
  | some g =>
    intro hp
    simp only at hp
    by_cases h : g s j = some y
    · exact ⟨g, rfl, h⟩
    · rw [if_neg h] at hp
      simp at hp

lemma paid_juncM (t : (Lsys b S X).Term) (ψ : (Lsys b S X).Link) {s v w} (hψ : ψ.1 = .junc s v w)
    (hp : ((Lsys b S X).pay ψ (t ((Lsys b S X).snd ψ))).isSome) : jtgt (coresM t v) v s = some w := by
  obtain ⟨l, hl⟩ := ψ
  simp only at hψ
  subst hψ
  change (payTask b (m := S.length) (.junc s v w) (coresM t v)).isSome at hp
  simp only [payTask] at hp
  by_contra h
  rw [if_neg h] at hp
  simp at hp

/-- **The array and junction kind of a term of `ℒ_{𝔟,F,𝔛}`: count.** -/
theorem main_arr_cnt (t : (Lsys b S X).Term) :
    ∑ γ ∈ univ.filter (fun γ : (Lsys b S X).Chan => kindT γ.1.2.2 = 7), ((Lsys b S X).outer t).cnt γ ≤
      2 * ((params x).hbar * (keyData x C).n + ((params x).h - (params x).hbar) * (VasM t).card +
        (keyData x C).n) := by
  have h1 := sum_cnt_le (Lsys b S X) t (fun ϑ => kindT ϑ = 7)
  refine le_trans (by convert h1 using 2; ext γ; simp) ?_
  let n := (keyData x C).n
  let TF : Finset (ℕ × ℕ × ℕ × Fin n) := {0} ×ˢ (range 2 ×ˢ (range (params x).hbar ×ˢ univ))
  let TS : Finset (ℕ × ℕ × ℕ × Fin n) :=
    {1} ×ˢ (range 2 ×ˢ (range ((params x).h - (params x).hbar) ×ˢ VasM t))
  let TJ : Finset (ℕ × ℕ × ℕ × Fin n) := {2} ×ˢ (range 2 ×ˢ ({0} ×ˢ univ))
  have hT : (TF ∪ TS ∪ TJ).card ≤ 2 * ((params x).hbar * n +
      ((params x).h - (params x).hbar) * (VasM t).card + n) := by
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
    · obtain ⟨g, hg, -⟩ := paid_arrSM t ψ hq hψ.2
      refine ⟨(1, sideN s, j, v), ?_, by rw [hq]; rfl⟩
      refine mem_union_left _ (mem_union_right _ ?_)
      simp [TS, j.2, Nat.le_of_lt_succ (sideN_lt s), VasM, hg]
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
      have e1 := paid_arrFM t ψ hq hψ.2
      have e2 := paid_arrFM t ψ' hq' hψ'.2
      rw [e1] at e2; cases e2
      rw [hq, hq']
    · obtain ⟨-, hs, hj, rfl⟩ := he
      have hs := sideN_inj hs; subst hs
      have hj : j = j' := Fin.ext hj; subst hj
      obtain ⟨g, hg, e1⟩ := paid_arrSM t ψ hq hψ.2
      obtain ⟨g', hg', e2⟩ := paid_arrSM t ψ' hq' hψ'.2
      rw [hg] at hg'; cases hg'
      rw [e1] at e2; cases e2
      rw [hq, hq']
    · obtain ⟨-, hs, -, rfl⟩ := he
      have hs := sideN_inj hs; subst hs
      have e1 := paid_juncM t ψ hq hψ.2
      have e2 := paid_juncM t ψ' hq' hψ'.2
      rw [e1] at e2; cases e2
      rw [hq, hq']

/-- **The links of one array type (tag `11`) in a term of `ℒ_{𝔟,F,𝔛}`**: at most `n`, and at most `|V_as|`
for a second-segment type (index `i` with `⌊i/2⌋ > h̄`). -/
theorem main_arr_ty (t : (Lsys b S X).Term) (ϑ : TyG x) (h11 : (ϑ.1 : ℕ) = 11) :
    ∑ γ ∈ univ.filter (fun γ : (Lsys b S X).Chan => γ.1.2.2 = ϑ), ((Lsys b S X).outer t).cnt γ ≤
      if (ϑ.2 : ℕ) / 2 ≤ (params x).hbar then (keyData x C).n else (VasM t).card := by
  have h1 := sum_cnt_le (Lsys b S X) t (fun ϑ' => ϑ' = ϑ)
  refine le_trans (by convert h1 using 2) ?_
  have hkind : ∀ ψ : (Lsys b S X).Link, tyR ψ.1 = ϑ →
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
  have hinj : Set.InjOn (fun ψ : (Lsys b S X).Link => (arrSnd ψ.1).getD ⟨0, nT_pos x C⟩)
      (paidP (Lsys b S X) t (fun ϑ' => ϑ' = ϑ) : Set (Lsys b S X).Link) := by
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
        have e1 := paid_arrFM t ψ hq hp
        have e2 := paid_arrFM t ψ' hq' hp'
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
        obtain ⟨g, hg, e1⟩ := paid_arrSM t ψ hq hp
        obtain ⟨g', hg', e2⟩ := paid_arrSM t ψ' hq' hp'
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
    · obtain ⟨g, hg, -⟩ := paid_arrSM t ψ hq (mem_filter.1 hψ).2.2
      simp only [hq, arrSnd, Option.getD_some, mem_coe, VasM, mem_filter, mem_univ, true_and, hg,
        Option.isSome_some]

/-- **The links of one junction type (tag `12`) in a term of `ℒ_{𝔟,F,𝔛}`: at most `n`.** -/
theorem main_junc_ty (t : (Lsys b S X).Term) (ϑ : TyG x) (h12 : (ϑ.1 : ℕ) = 12) :
    ∑ γ ∈ univ.filter (fun γ : (Lsys b S X).Chan => γ.1.2.2 = ϑ), ((Lsys b S X).outer t).cnt γ ≤
      (keyData x C).n := by
  have h1 := sum_cnt_le (Lsys b S X) t (fun ϑ' => ϑ' = ϑ)
  refine le_trans (by convert h1 using 2) ?_
  have hkind : ∀ ψ ∈ paidP (Lsys b S X) t (fun ϑ' => ϑ' = ϑ),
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
  have hinj : Set.InjOn (fun ψ : (Lsys b S X).Link => (arrSnd ψ.1).getD ⟨0, nT_pos x C⟩)
      (paidP (Lsys b S X) t (fun ϑ' => ϑ' = ϑ) : Set (Lsys b S X).Link) := by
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
    have e1 := paid_juncM t ψ hq hp
    have e2 := paid_juncM t ψ' hq' hp'
    rw [e1] at e2; cases e2
    rw [hq, hq']
  exact (card_le_card_of_injOn _ (fun _ _ => mem_coe.2 (mem_univ _)) hinj).trans
    (by rw [card_univ, Fintype.card_fin])

end

end PaperII.Batch8.G.BijG
#print axioms PaperII.Batch8.G.BijG.main_rec_cnt
#print axioms PaperII.Batch8.G.BijG.main_rec_len
#print axioms PaperII.Batch8.G.BijG.main_rec_ty
#print axioms PaperII.Batch8.G.BijG.main_rec_ty_high
#print axioms PaperII.Batch8.G.BijG.main_req_cnt
#print axioms PaperII.Batch8.G.BijG.main_req_len
#print axioms PaperII.Batch8.G.BijG.main_base_cnt
#print axioms PaperII.Batch8.G.BijG.main_arr_cnt
#print axioms PaperII.Batch8.G.BijG.main_arr_ty
#print axioms PaperII.Batch8.G.BijG.main_junc_ty
