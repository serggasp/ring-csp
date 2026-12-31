import PaperII.Proofs.Enc8BijGMainBase
import PaperII.Proofs.Enc8BijGTrLenD

/-! `enc:bijection` (Part G): **the array and junction kind of a locally valid kept term of
`ℒ_{𝔟,F,𝔛}` has length at most `2I_max + B_arr`.** A paid array link `(s, j, v, y)` carries the
next entry of the segment and the list `L^s_j(v)`, a second-segment link the next entry and
`L'^s_j(v)`, a junction link `L^s_jn(v)` (`main_arr_len_key`). The entries total at most `B_arr`
(`entries_le`, with `|V_as| ≤ ⌊n/P_h̄⌋` by (L4)). By (L5) the lists of a task are the parts by
level of the instructions received on its base links, resp. on its junction links (and its own
junction list if its junction is itself); every task has one junction per side; so the lists
carry every base instruction at most twice (`main_lists_le`), and the base words total at most
`I_max` (`main_baseW_le`). -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C B : ℕ} {b : ExtBranch (keyData x C)} {S : List (Row (keyData x C))}
  {X : Expo.Cand (nPV x C b)}

/-! ### The array and junction links by key -/

/-- **The array and junction kind of a term of `ℒ_{𝔟,F,𝔛}`: length by key.** -/
theorem main_arr_len_key (t : (Lsys b S X).Term) :
    ∑ γ ∈ univ.filter (fun γ : (Lsys b S X).Chan => kindT γ.1.2.2 = 7), ((Lsys b S X).outer t).len γ ≤
      ∑ k : K7 x C, F7 b (coresM t) (some k) := by
  have h1 := sum_len_le (Lsys b S X) t (fun ϑ => kindT ϑ = 7)
  refine le_trans (by convert h1 using 2; ext γ; simp) ?_
  have hA : ∀ ψ ∈ paidP (Lsys b S X) t (fun ϑ => kindT ϑ = 7),
      plen (Lsys b S X) t ψ = F7 b (coresM t) (key7 ψ.1) := by
    intro ψ hψ
    simp only [paidP, mem_filter, mem_univ, true_and] at hψ
    rcases kind7_arr ψ.1 hψ.1 with ⟨s, j, v, y, hq⟩ | ⟨s, j, v, y, hq⟩ | ⟨s, v, w, hq⟩
    · have hy := paid_arrFM t ψ hq hψ.2
      obtain ⟨l, hl⟩ := ψ
      simp only at hq
      subst hq
      unfold plen
      show (Option.map List.length (payTask b (m := S.length) (.arrF s j v y) (coresM t v))).getD 0 =
        F7 b (coresM t) (key7 (RL.arrF s j v y))
      simp only [payTask, if_pos hy, key7, F7, entF, Option.map_some, Option.getD_some, List.length_append]
    · obtain ⟨g, hg, hy⟩ := paid_arrSM t ψ hq hψ.2
      obtain ⟨l, hl⟩ := ψ
      simp only at hq
      subst hq
      unfold plen
      show (Option.map List.length (payTask b (m := S.length) (.arrS s j v y) (coresM t v))).getD 0 =
        F7 b (coresM t) (key7 (RL.arrS s j v y))
      simp only [payTask, hg, if_pos hy, key7, F7, entS, Option.map_some, Option.getD_some, List.length_append]
    · have hy := paid_juncM t ψ hq hψ.2
      obtain ⟨l, hl⟩ := ψ
      simp only at hq
      subst hq
      unfold plen
      show (Option.map List.length (payTask b (m := S.length) (.junc s v w) (coresM t v))).getD 0 =
        F7 b (coresM t) (key7 (RL.junc s v w))
      simp only [payTask, if_pos hy, key7, F7, Option.map_some, Option.getD_some]
  rw [sum_congr rfl hA]
  have hinj : Set.InjOn (fun ψ : (Lsys b S X).Link => key7 ψ.1)
      (paidP (Lsys b S X) t (fun ϑ => kindT ϑ = 7)) := by
    intro ψ hψ ψ' hψ' he
    simp only [paidP, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hψ hψ'
    apply Subtype.ext
    rcases kind7_arr ψ.1 hψ.1 with ⟨s, j, v, y, hq⟩ | ⟨s, j, v, y, hq⟩ | ⟨s, v, w, hq⟩ <;>
    rcases kind7_arr ψ'.1 hψ'.1 with ⟨s', j', v', y', hq'⟩ | ⟨s', j', v', y', hq'⟩ | ⟨s', v', w', hq'⟩ <;>
    simp only [hq, hq', key7, Option.some.injEq, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq] at he
    · obtain ⟨rfl, rfl, rfl⟩ := he
      have e1 := paid_arrFM t ψ hq hψ.2
      have e2 := paid_arrFM t ψ' hq' hψ'.2
      rw [e1] at e2; cases e2
      rw [hq, hq']
    · obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨g, hg, e1⟩ := paid_arrSM t ψ hq hψ.2
      obtain ⟨g', hg', e2⟩ := paid_arrSM t ψ' hq' hψ'.2
      rw [hg] at hg'; cases hg'
      rw [e1] at e2; cases e2
      rw [hq, hq']
    · obtain ⟨rfl, rfl⟩ := he
      have e1 := paid_juncM t ψ hq hψ.2
      have e2 := paid_juncM t ψ' hq' hψ'.2
      rw [e1] at e2; cases e2
      rw [hq, hq']
  rw [← sum_image (f := F7 b (coresM t)) hinj]
  refine (sum_le_sum_of_subset (subset_univ _)).trans (le_of_eq ?_)
  rw [Fintype.sum_option]
  simp only [F7, zero_add]

/-! ### The lists of a locally valid term -/

/-- A decoded instruction list has the word it was decoded from. -/
lemma len_bind_decIns (o : Option (List Bool)) :
    (insListWord ((o.bind decIns).getD [])).length ≤ (o.getD []).length := by
  rcases o with _ | w
  · simp [insListWord]
  · rcases h : decIns w with _ | l
    · simp [h, insListWord]
    · simp only [Option.bind_some, h, Option.getD_some]
      rw [(decIns_spec h).2]

lemma hPart_eq (pvq : PosV x C) (s : Side) : hPart pvq s = ((payPos s pvq).getD []).length := by
  unfold hPart payPos
  rcases pvq with ⟨m, _ | pc⟩ <;> simp [insListWord]

/-- The instructions received at `v` on base links of side `s` (as in `CoreChk`). -/
def baseInsM (t : (Lsys b S X).Term) (v : Fin (keyData x C).n) (s : Side) : List InsC :=
  (List.finRange (M0 (params x) b)).flatMap fun q => ((rcvM t (.inl v) (.base s q)).bind decIns).getD []

/-- The instructions received at `v` on junction links of side `s`, with its own junction list if
its junction is itself (as in `CoreChk`). -/
def jInsM (t : (Lsys b S X).Term) (v : Fin (keyData x C).n) (s : Side) : List InsC :=
  (if jtgt (coresM t v) v s = some v then (decIns ((coresM t v).ljn s).toL).getD [] else []) ++
    (List.finRange (keyData x C).n).flatMap fun w => ((rcvM t (.inl v) (.junc s w v)).bind decIns).getD []

/-- (L5) at a task of a locally valid term. -/
lemma l5M {t : (Lsys b S X).Term} (hv : (Lsys b S X).Valid t) (v : Fin (keyData x C).n) :
    (∀ s k, ((coresM t v).lf s k).toL =
      insListWord ((baseInsM t v s).filter fun ins => ins.1.lvl = (k : ℕ) + 1)) ∧
    (∀ s, ((coresM t v).ljn s).toL =
      insListWord ((baseInsM t v s).filter fun ins => (params x).hbar < ins.1.lvl)) ∧
    (∀ s k, ((coresM t v).ls s k).toL =
      insListWord ((jInsM t v s).filter fun ins => ins.1.lvl = (params x).hbar + 1 + k)) := by
  have h := coreChk_of_validM hv v
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, l5a, l5b, l5c, -⟩ := h
  exact ⟨l5a, l5b, l5c⟩

/-- The base instructions at `v`, side `s`: at most the base words of the positions with base `v`. -/
lemma baseInsM_le (t : (Lsys b S X).Term) (v : Fin (keyData x C).n) (s : Side) :
    (insListWord (baseInsM t v s)).length ≤
      ∑ q, if baseTask (posOf b q) s = v then hPart (posvM t q) s else 0 := by
  unfold baseInsM
  rw [word_flatMap, ← Fin.sum_univ_def]
  refine sum_le_sum fun q _ => (len_bind_decIns _).trans ?_
  unfold rcvM
  split_ifs with h1 h2
  · rw [hPart_eq]; exact le_refl _
  · exfalso; apply h2
    have := h1.2
    simp only [rcvR] at this
    exact (Sum.inl.inj this)
  all_goals simp

/-- The junction instructions at `v`, side `s`: at most the junction lists of the tasks whose
junction is `v`. -/
lemma jInsM_le (t : (Lsys b S X).Term) (v : Fin (keyData x C).n) (s : Side) :
    (insListWord (jInsM t v s)).length ≤
      ∑ w, if jtgt (coresM t w) w s = some v then ((coresM t w).ljn s).toL.length else 0 := by
  unfold jInsM
  rw [insListWord_append, List.length_append, word_flatMap, ← Fin.sum_univ_def]
  rw [← add_sum_erase _ _ (mem_univ v), ← add_sum_erase _ _ (mem_univ v)]
  have hown : (insListWord (if jtgt (coresM t v) v s = some v then
      (decIns ((coresM t v).ljn s).toL).getD [] else [])).length ≤
      if jtgt (coresM t v) v s = some v then ((coresM t v).ljn s).toL.length else 0 := by
    split_ifs
    · exact len_bind_decIns (some _)
    · simp [insListWord]
  have hv0 : (insListWord ((rcvM t (.inl v) (.junc s v v)).bind decIns |>.getD [])).length = 0 := by
    unfold rcvM
    rw [dif_neg]
    · simp [insListWord]
    · rintro ⟨⟨-, hne⟩, -⟩
      exact hne rfl
  have hw : ∀ w ∈ univ.erase v, (insListWord ((rcvM t (.inl v) (.junc s w v)).bind decIns |>.getD [])).length ≤
      if jtgt (coresM t w) w s = some v then ((coresM t w).ljn s).toL.length else 0 := by
    intro w _
    refine (len_bind_decIns _).trans ?_
    unfold rcvM
    split_ifs with h1 h2
    · show ((payTask b (m := S.length) (.junc s w v) (coresM t w)).getD []).length ≤ _
      simp only [payTask, if_pos h2, Option.getD_some, le_refl]
    · show ((payTask b (m := S.length) (.junc s w v) (coresM t w)).getD []).length ≤ _
      simp only [payTask, if_neg h2, Option.getD_none, List.length_nil, le_refl]
    all_goals simp
  rw [hv0]
  have := sum_le_sum hw
  omega

/-- **The instruction lists of a locally valid term total at most twice its base words.** -/
theorem main_lists_le {t : (Lsys b S X).Term} (hv : (Lsys b S X).Valid t) :
    (∑ s : Side, ∑ j : Fin (params x).hbar, ∑ v, ((coresM t v).lf s j).toL.length) +
      (∑ s : Side, ∑ j : Fin ((params x).h - (params x).hbar), ∑ v, ((coresM t v).ls s j).toL.length) +
      (∑ s : Side, ∑ v, ((coresM t v).ljn s).toL.length) ≤ 2 * ∑ q, baseW (posvM t q) := by
  -- per task: first segment and junction lists
  have hFJ : ∀ v s, ∑ j : Fin (params x).hbar, ((coresM t v).lf s j).toL.length +
      ((coresM t v).ljn s).toL.length ≤ (insListWord (baseInsM t v s)).length := by
    intro v s
    let P : Option (Fin (params x).hbar) → InsC → Bool := fun k ins => match k with
      | none => decide ((params x).hbar < ins.1.lvl)
      | some j => decide (ins.1.lvl = (j : ℕ) + 1)
    have hP : ∀ ins, (univ.filter fun k => P k ins = true).card ≤ 1 := by
      intro ins
      refine card_le_one.2 fun k hk k' hk' => ?_
      simp only [mem_filter, mem_univ, true_and] at hk hk'
      rcases k with _ | j <;> rcases k' with _ | j' <;> simp only [P, decide_eq_true_eq] at hk hk'
      · rfl
      · have := j'.2; omega
      · have := j.2; omega
      · exact congrArg some (Fin.ext (by omega))
    have h := sum_filter_word P hP (baseInsM t v s)
    rw [Fintype.sum_option] at h
    obtain ⟨l5a, l5b, -⟩ := l5M hv v
    have e1 : ((coresM t v).ljn s).toL = insListWord ((baseInsM t v s).filter (P none)) := l5b s
    have e2 : ∀ j, ((coresM t v).lf s j).toL = insListWord ((baseInsM t v s).filter (P (some j))) :=
      fun j => l5a s j
    simp only [e1, e2]
    omega
  have hS : ∀ v s, ∑ j : Fin ((params x).h - (params x).hbar), ((coresM t v).ls s j).toL.length ≤
      (insListWord (jInsM t v s)).length := by
    intro v s
    let P : Fin ((params x).h - (params x).hbar) → InsC → Bool := fun k ins =>
      decide (ins.1.lvl = (params x).hbar + 1 + (k : ℕ))
    have hP : ∀ ins, (univ.filter fun k => P k ins = true).card ≤ 1 := by
      intro ins
      refine card_le_one.2 fun k hk k' hk' => ?_
      simp only [mem_filter, mem_univ, true_and, P, decide_eq_true_eq] at hk hk'
      exact Fin.ext (by omega)
    obtain ⟨-, -, l5c⟩ := l5M hv v
    have e : ∀ j, ((coresM t v).ls s j).toL = insListWord ((jInsM t v s).filter (P j)) := fun j => l5c s j
    simp only [e]
    exact sum_filter_word P hP _
  -- sums over the tasks
  have hB : ∀ s : Side, ∑ v, (insListWord (baseInsM t v s)).length ≤ ∑ q, hPart (posvM t q) s := by
    intro s
    refine (sum_le_sum fun v _ => baseInsM_le t v s).trans (le_of_eq ?_)
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [sum_ite_eq]
    simp
  have hJ : ∀ s : Side, ∑ v, (insListWord (jInsM t v s)).length ≤ ∑ w, ((coresM t w).ljn s).toL.length := by
    intro s
    refine (sum_le_sum fun v _ => jInsM_le t v s).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun w _ => ?_
    rcases jtgt (coresM t w) w s with _ | v0
    · simp
    · simp
  have h1 : ∀ s : Side, ∑ j : Fin (params x).hbar, ∑ v, ((coresM t v).lf s j).toL.length +
      ∑ v, ((coresM t v).ljn s).toL.length ≤ ∑ q, hPart (posvM t q) s := by
    intro s
    rw [sum_comm, ← sum_add_distrib]
    exact (sum_le_sum fun v _ => hFJ v s).trans (hB s)
  have h2 : ∀ s : Side, ∑ j : Fin ((params x).h - (params x).hbar), ∑ v,
      ((coresM t v).ls s j).toL.length ≤ ∑ q, hPart (posvM t q) s := by
    intro s
    rw [sum_comm]
    refine (sum_le_sum fun v _ => hS v s).trans ((hJ s).trans ?_)
    have := h1 s
    omega
  have e : ∑ q, baseW (posvM t q) = ∑ s : Side, ∑ q, hPart (posvM t q) s := by
    rw [sum_comm]; exact sum_congr rfl fun q _ => (sum_hPart (posvM t q)).symm
  rw [e, univ_side, sum_pair (by simp), sum_pair (by simp), sum_pair (by simp), sum_pair (by simp)]
  have := h1 .tl; have := h1 .hd; have := h2 .tl; have := h2 .hd
  omega

/-! ### The array and junction kind -/

/-- **The array and junction kind of a locally valid term whose record lies in `𝓡_𝔟`: length at
most twice its base words plus `B_arr`.** -/
theorem main_arr_len_base (hb : b ∈ extBranches (keyData x C) (params x)) {t : (Lsys b S X).Term}
    (hv : (Lsys b S X).Valid t) (hr : recOf (coresM t) ∈ recs (P := params x) b) :
    ∑ γ ∈ univ.filter (fun γ : (Lsys b S X).Chan => kindT γ.1.2.2 = 7), ((Lsys b S X).outer t).len γ ≤
      2 * ∑ q, baseW (posvM t q) + BarrG x C := by
  refine (main_arr_len_key t).trans ?_
  have hent := entries_le hb (coresM t) (VasM t)
    (fun v hv => by simp only [VasM, mem_filter, mem_univ, true_and]; exact hv) (card_VasM_le hv hr)
  have hlist := main_lists_le hv
  set cr := coresM t
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type]
  have h2 := sum_le_sum fun s (_ : s ∈ (univ : Finset Side)) => sum_le_sum fun j
    (_ : j ∈ (univ : Finset (Fin ((params x).h - (params x).hbar)))) => sum_le_sum fun v
    (_ : v ∈ (univ : Finset (Fin (keyData x C).n))) => F7_S_le (b := b) cr s j v
  have eF : ∀ s j v, F7 b cr (some (.inl (s, j, v))) =
      (entF b (cr v) s j v).length + ((cr v).lf s j).toL.length := fun _ _ _ => rfl
  have eJ : ∀ s v, F7 b cr (some (.inr (.inr (s, v)))) = ((cr v).ljn s).toL.length := fun _ _ => rfl
  simp only [eF, eJ]
  simp only [sum_add_distrib] at h2 ⊢
  omega

/-- **The array and junction kind of a locally valid kept term of `ℒ_{𝔟,F,𝔛}`** whose record lies in
`𝓡_𝔟`: length at most `2I_max + B_arr`, the total `lTm 7`. -/
theorem main_arr_len_le (hH : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x)) {F : ℕ}
    {σE : ℤ × ℤ} {X : Expo.Cand (nPV x C b)}
    {t : (Lsys b (rowsOf (P := params x) b) X).Term} (hv : (Lsys b (rowsOf (P := params x) b) X).Valid t)
    (hr : recOf (coresM t) ∈ recs (P := params x) b)
    (hK : KeptG x C b F σE ⟨X, (Lsys b (rowsOf (P := params x) b) X).outer t⟩) :
    ∑ γ ∈ univ.filter (fun γ : (Lsys b (rowsOf (P := params x) b) X).Chan => kindT γ.1.2.2 = 7),
      ((Lsys b (rowsOf (P := params x) b) X).outer t).len γ ≤ lTm x C b (numsG x C b x.μ') 7 := by
  refine (main_arr_len_base hb hv hr).trans ?_
  have := main_baseW_le hH hv hK
  simp only [lTm]
  omega

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.main_arr_len_key
#print axioms PaperII.Batch8.G.BijG.main_lists_le
#print axioms PaperII.Batch8.G.BijG.main_arr_len_le
