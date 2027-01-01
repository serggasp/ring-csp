import PaperII.Proofs.Enc8BijGLen

/-! `enc:bijection` (Part G): **every instruction reaches its home and passes (H) there.** In a term
whose task cells pass `RestChk` (with the payloads that the cells send), every instruction of the
transcript at a position cell is delivered along its route: on the *base* link to the base task,
by (L5) into the list of its level, which by (L5) has a target, then on an *array* link (first
segment), or on the *junction* link to the junction and by (L5) into a second-segment list and on an
*array* link of the second segment, to the task `homeTask` of its side and level (by the array
checks, `enc:paths` (i)); there (H) holds, which is the check of the instruction at `𝔯`
(`homeOK_iff`). So no instruction is dropped: every instruction passes `InsOK`. -/

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

/-! ### Instructions of obligations -/

lemma mem_instrsC : ∀ {obs : List Oblig} {cs : List Codes.Code} {ins : InsC},
    ins ∈ instrsC obs cs → ∃ ob ∈ obs, ins.1 ∈ obInstrs ob
  | [], _, _, h => by simp [instrsC] at h
  | .sread hm d v :: obs, cs, ins, h => by
    simp only [instrsC, List.mem_append, List.mem_map] at h
    rcases h with ⟨i, hi, rfl⟩ | h
    · exact ⟨_, List.mem_cons_self .., hi⟩
    · obtain ⟨ob, hob, h⟩ := mem_instrsC h; exact ⟨ob, List.mem_cons_of_mem _ hob, h⟩
  | .half o j bit :: obs, cs, ins, h => by
    simp only [instrsC, List.mem_append, List.mem_map] at h
    rcases h with ⟨i, hi, rfl⟩ | h
    · exact ⟨_, List.mem_cons_self .., hi⟩
    · obtain ⟨ob, hob, h⟩ := mem_instrsC h; exact ⟨ob, List.mem_cons_of_mem _ hob, h⟩
  | .pref o1 o2 L :: obs, cs, ins, h => by
    simp only [instrsC, List.mem_append, List.mem_map] at h
    rcases h with ⟨i, hi, rfl⟩ | h
    · exact ⟨_, List.mem_cons_self .., hi⟩
    · obtain ⟨ob, hob, h⟩ := mem_instrsC h; exact ⟨ob, List.mem_cons_of_mem _ hob, h⟩

lemma homeFit_of {ob : Oblig} {ins : InsC} (h : ins.1 ∈ obInstrs ob) : HomeFit ins := by
  obtain ⟨⟨s, l, ob'⟩, κ⟩ := ins
  cases ob with
  | sread hm d v =>
    simp only [obInstrs, List.mem_singleton, Instr.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  | half o j bit =>
    rcases o with ⟨_ | hm, de⟩
    · simp [obInstrs] at h
    · simp only [obInstrs, List.mem_singleton, Instr.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
  | pref o1 o2 L =>
    have hall : ∀ i ∈ obInstrs (.pref o1 o2 L), i.ob = .pref o1 o2 L := by
      intro i hi
      simp only [obInstrs, List.mem_append] at hi
      rcases hi with hi | hi
      · rcases o1 with ⟨_ | hm1, de1⟩ <;> simp at hi; subst hi; rfl
      · rcases o2 with ⟨_ | hm2, de2⟩ <;> simp at hi; subst hi; rfl
    have : ob' = .pref o1 o2 L := hall _ h
    subst this
    trivial

lemma homeTask_eq {K : KeyData} {P : GParams} (r : ORec K P) (p : Fin K.n × Fin K.n) (s : Side)
    (j : ℕ) : homeTask r p (s, j) = pathFrom r s 0 (baseTask p s) j := by
  cases s <;> rfl

lemma insListWord_ne_nil {l : List InsC} {ins : InsC} (h : ins ∈ l) : insListWord l ≠ [] := by
  intro e
  have := List.flatMap_eq_nil_iff.1 e ins h
  exact insWord_ne_nil ins this

lemma mem_decIns_getD {l : List InsC} (hl : ∀ i ∈ l, InsValid i) {ins : InsC} (h : ins ∈ l) :
    ins ∈ (decIns (insListWord l)).getD [] := by
  rw [decIns_word hl]; exact h

lemma jInsF_valid {m : ℕ} (core : TaskCore x C) (v : Fin (keyData x C).n)
    (rd : RL x C b m → Option (List Bool)) (s : Side) : ∀ ins ∈ jInsF b core v rd s, InsValid ins := by
  intro ins hins
  unfold jInsF at hins
  simp only [List.mem_append] at hins
  rcases hins with hins | hins
  · split_ifs at hins
    · exact valid_getD _ ins hins
    · simp at hins
  · exact valid_flatMap _ _ ins hins

/-! ### Delivery -/

variable {m : ℕ} {cr : Fin (keyData x C).n → TaskCore x C} {pv : Fin (M0 (params x) b) → PosV x C}

/-- An instruction in the decoded list of an array payload sent from `x0` to `y` passes (H) at
`y`. -/
lemma home_of_arrF {rdv : Fin (keyData x C).n → RL x C b m → Option (List Bool)}
    (H : ∀ v, RdRest b cr pv v (rdv v)) (hrest : ∀ v, RestChk b m v (cr v) (rdv v))
    {x0 y : Fin (keyData x C).n} {s : Side} {k : Fin (params x).hbar} (hy : (cr x0).af s k = some y)
    (hne : y ≠ x0) {l : List InsC} (hl : ∀ i ∈ l, InsValid i) (hle : ((cr x0).lf s k).toL = insListWord l)
    {ins : InsC} (hins : ins ∈ l) : HomeOK b (cr y).sl y ins := by
  have hb := (hrest x0).1 s k y hy
  have hpl := rd_arrF (H y) hb (fun e => hne e.symm) hy
  obtain ⟨ol, hol, -, hH⟩ := (hrest y).2.2.2.2.2.2.2.2.1 s k x0 _ hpl
  rw [hle] at hol
  by_cases hk1 : (k : ℕ) + 1 < (params x).hbar
  · have hin : InBall b (4 ^ ((k : ℕ) + 2)) x0 ((cr x0).af s ⟨k + 1, hk1⟩) := fun z hz =>
      (hrest x0).1 s ⟨k + 1, hk1⟩ z hz
    obtain ⟨o', ho', -⟩ := decArr_word b true hin hl
    simp only [dif_pos hk1, decide_eq_true hk1] at hol
    simp only [if_true] at ho'
    rw [hol] at ho'
    cases ho'
    exact hH ins hins
  · have hin : InBall b (4 ^ ((k : ℕ) + 2)) x0 none := fun z hz => by cases hz
    obtain ⟨o', ho', -⟩ := decArr_word b false hin hl
    simp only [dif_neg hk1, decide_eq_false hk1] at hol
    simp only [Bool.false_eq_true, if_false] at ho'
    rw [hol] at ho'
    cases ho'
    exact hH ins hins

/-- The same for the second segment. -/
lemma home_of_arrS {rdv : Fin (keyData x C).n → RL x C b m → Option (List Bool)}
    (H : ∀ v, RdRest b cr pv v (rdv v)) (hrest : ∀ v, RestChk b m v (cr v) (rdv v))
    {w y : Fin (keyData x C).n} {s : Side} {k : Fin ((params x).h - (params x).hbar)}
    {g : Side → Fin ((params x).h - (params x).hbar) → Option (Fin (keyData x C).n)}
    (hg : (cr w).as = some g) (hy : g s k = some y)
    (hne : y ≠ w) {l : List InsC} (hl : ∀ i ∈ l, InsValid i) (hle : ((cr w).ls s k).toL = insListWord l)
    {ins : InsC} (hins : ins ∈ l) : HomeOK b (cr y).sl y ins := by
  have hb := (hrest w).2.1 g hg s k y hy
  have hpl := rd_arrS (H y) hb (fun e => hne e.symm) hg hy
  obtain ⟨ol, hol, -, hH⟩ := (hrest y).2.2.2.2.2.2.2.2.2.1 s k w _ hpl
  rw [hle] at hol
  by_cases hk1 : (k : ℕ) + 1 < (params x).h - (params x).hbar
  · have hin : InBall b (4 ^ ((params x).hbar + 2 + k)) w (g s ⟨k + 1, hk1⟩) := fun z hz => by
      have := (hrest w).2.1 g hg s ⟨k + 1, hk1⟩ z hz
      have e : (params x).hbar + 1 + ((k : ℕ) + 1) = (params x).hbar + 2 + k := by omega
      simpa only [Fin.val_mk, e] using this
    obtain ⟨o', ho', -⟩ := decArr_word b true hin hl
    simp only [dif_pos hk1, decide_eq_true hk1] at hol
    simp only [if_true] at ho'
    rw [hol] at ho'
    cases ho'
    exact hH ins hins
  · have hin : InBall b (4 ^ ((params x).hbar + 2 + k)) w none := fun z hz => by cases hz
    obtain ⟨o', ho', -⟩ := decArr_word b false hin hl
    simp only [dif_neg hk1, decide_eq_false hk1] at hol
    simp only [Bool.false_eq_true, if_false] at ho'
    rw [hol] at ho'
    cases ho'
    exact hH ins hins

/-- **Every instruction of a transcript at a position cell passes its check at `𝔯`.** -/
theorem insOK_all {rdv : Fin (keyData x C).n → RL x C b m → Option (List Bool)}
    (H : ∀ v, RdRest b cr pv v (rdv v)) (hrest : ∀ v, RestChk b m v (cr v) (rdv v))
    (q : Fin (M0 (params x) b)) {pc : {pc // pc ∈ trCodeSet x C}} (hpc : (pv q).2 = some pc) :
    ∀ ins ∈ insOf (x := x) (C := C) pc.1, InsOK b (recOf cr) (posOf b q) ins := by
  intro ins hins
  have hA := arrayChecks_of rdv H hrest
  have hrep : ∃ obs bits, replay (params x) (keyData x C) (checkProg (params x)) pc.1.1 =
      some (obs, bits) ∧ ins ∈ instrsC obs pc.1.2 := by
    unfold insOf at hins
    split at hins
    · next obs bits h => exact ⟨obs, bits, h, hins⟩
    · simp at hins
  obtain ⟨obs, bits, hrep, hmem⟩ := hrep
  obtain ⟨ob, hob, hio⟩ := mem_instrsC hmem
  have hfit := homeFit_of hio
  have hlvl : ins.1.lvl ≤ (params x).h := instr_lvl_le hrep ins.1 (List.mem_flatMap.2 ⟨ob, hob, hio⟩)
  obtain ⟨⟨s, lv, ob'⟩, κo⟩ := ins
  simp only at hlvl
  set x0 := baseTask (posOf b q) s with hx0
  have hl := valid_filter (insOf_valid pc.2) (fun i => decide (i.1.side = s))
  have hbase : ((⟨s, lv, ob'⟩, κo) : InsC) ∈ baseInsF b (rdv x0) s := by
    unfold baseInsF
    refine List.mem_flatMap.2 ⟨q, List.mem_finRange q, ?_⟩
    rw [(H x0).1 s q, if_pos rfl]
    simp only [payPos, hpc, Option.map_some, Option.bind_some]
    rw [decIns_word hl]
    simp only [Option.getD_some]
    exact List.mem_filter.2 ⟨hins, by simp⟩
  have hbv : ∀ i ∈ baseInsF b (rdv x0) s, InsValid i := valid_flatMap _ _
  suffices ∃ y, homeTask (recOf cr) (posOf b q) (s, lv) = some y ∧ HomeOK b (cr y).sl y (⟨s, lv, ob'⟩, κo) by
    obtain ⟨y, hy, hok⟩ := this
    exact (homeOK_iff cr _ _ hfit hy).1 hok
  simp only [homeTask_eq]
  rw [← hx0]
  rcases Nat.eq_zero_or_pos lv with h0 | hpos
  · -- level 0: checked at the base task
    subst h0
    refine ⟨x0, Enc8Paths.pathFrom_zero _ _ _ _, ?_⟩
    exact (hrest x0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s _ hbase rfl
  by_cases hle : lv ≤ (params x).hbar
  · -- first segment
    let k : Fin (params x).hbar := ⟨lv - 1, by omega⟩
    have hk : (k : ℕ) + 1 = lv := by simp [k]; omega
    set l := (baseInsF b (rdv x0) s).filter fun i => decide (i.1.lvl = (k : ℕ) + 1) with hldef
    have hin : ((⟨s, lv, ob'⟩, κo) : InsC) ∈ l := List.mem_filter.2 ⟨hbase, by simp [hk]⟩
    have hlv : ∀ i ∈ l, InsValid i := valid_filter hbv _
    have hlf : ((cr x0).lf s k).toL = insListWord l := (hrest x0).2.2.2.2.2.2.2.2.2.2.2.1 s k
    have hne : ((cr x0).lf s k).toL ≠ [] := by rw [hlf]; exact insListWord_ne_nil hin
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((hrest x0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s k hne)
    have hpath : pathFrom (recOf cr) s 0 x0 lv = some y := by
      rw [← hk, ← Enc8Paths.checks_first (recOf cr) (arrOf cr) hA s k x0]; exact hy
    refine ⟨y, hpath, ?_⟩
    by_cases hyx : y = x0
    · rw [hyx] at hy ⊢
      refine (hrest x0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s k hy _ ?_
      rw [hlf]; exact mem_decIns_getD hlv hin
    · exact home_of_arrF H hrest hy hyx hlv hlf hin
  · -- second segment, through the junction
    have hle : (params x).hbar < lv := by omega
    set l := (baseInsF b (rdv x0) s).filter fun i => decide ((params x).hbar < i.1.lvl) with hldef
    have hin : ((⟨s, lv, ob'⟩, κo) : InsC) ∈ l := List.mem_filter.2 ⟨hbase, by simp [hle]⟩
    have hlv : ∀ i ∈ l, InsValid i := valid_filter hbv _
    have hlj : ((cr x0).ljn s).toL = insListWord l := (hrest x0).2.2.2.2.2.2.2.2.2.2.2.2.1 s
    have hne : ((cr x0).ljn s).toL ≠ [] := by rw [hlj]; exact insListWord_ne_nil hin
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 ((hrest x0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s hne)
    have hpw : pathFrom (recOf cr) s 0 x0 (params x).hbar = some w := by
      rw [← hw]; unfold jtgt
      split_ifs with h0
      · have := Enc8Paths.checks_first (recOf cr) (arrOf cr) hA s ⟨(params x).hbar - 1, by omega⟩ x0
        simp only [Fin.val_mk] at this
        rw [Nat.sub_add_cancel h0] at this
        exact this.symm
      · rw [show (params x).hbar = 0 by omega]; exact Enc8Paths.pathFrom_zero _ _ _ _
    -- the instruction lies in the second-segment instructions of `w`
    have hinj : ((⟨s, lv, ob'⟩, κo) : InsC) ∈ jInsF b (cr w) w (rdv w) s := by
      unfold jInsF
      by_cases hwx : w = x0
      · subst hwx
        refine List.mem_append_left _ ?_
        rw [if_pos hw, hlj]; exact mem_decIns_getD hlv hin
      · refine List.mem_append_right _ (List.mem_flatMap.2 ⟨x0, List.mem_finRange _, ?_⟩)
        have h1 : 1 ≤ (params x).hbar := by
          by_contra h0
          unfold jtgt at hw
          rw [dif_neg (by omega)] at hw
          exact hwx (Option.some.inj hw).symm
        have hb : w ∈ ball (params x) b (4 ^ (params x).hbar) x0 := by
          unfold jtgt at hw
          rw [dif_pos (by omega)] at hw
          have := (hrest x0).1 s _ w hw
          simpa only [Fin.val_mk, Nat.sub_add_cancel h1] using this
        rw [rd_junc (H w) h1 hb (fun e => hwx e.symm) hw, Option.bind_some, hlj]
        exact mem_decIns_getD hlv hin
    let k : Fin ((params x).h - (params x).hbar) := ⟨lv - (params x).hbar - 1, by omega⟩
    have hk : (params x).hbar + 1 + (k : ℕ) = lv := by simp [k]; omega
    set l2 := (jInsF b (cr w) w (rdv w) s).filter fun i => decide (i.1.lvl = (params x).hbar + 1 + k)
      with hl2def
    have hin2 : ((⟨s, lv, ob'⟩, κo) : InsC) ∈ l2 := List.mem_filter.2 ⟨hinj, by simp [hk]⟩
    have hlv2 : ∀ i ∈ l2, InsValid i := valid_filter (jInsF_valid _ _ _ _) _
    have hls : ((cr w).ls s k).toL = insListWord l2 := (hrest w).2.2.2.2.2.2.2.2.2.2.2.2.2.1 s k
    have hne2 : ((cr w).ls s k).toL ≠ [] := by rw [hls]; exact insListWord_ne_nil hin2
    obtain ⟨g, hg, hgs⟩ := (hrest w).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s k hne2
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hgs
    have hpath : pathFrom (recOf cr) s 0 x0 lv = some y := by
      have e := Enc8Paths.pathFrom_add (recOf cr) s 0 x0 (params x).hbar (lv - (params x).hbar)
      rw [Nat.add_sub_cancel' hle.le, hpw, Option.bind_some, zero_add] at e
      rw [e, ← hy, Enc8Paths.checks_second (recOf cr) (arrOf cr) hA w g hg s k]
      congr 1; simp [k]; omega
    refine ⟨y, hpath, ?_⟩
    by_cases hyw : y = w
    · subst hyw
      refine (hrest y).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 g hg s k hy _ ?_
      rw [hls]; exact mem_decIns_getD hlv2 hin2
    · exact home_of_arrS H hrest hg hy hyw hlv2 hls hin2

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.insOK_all
