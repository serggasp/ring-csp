import PaperII.Proofs.Enc8BijGCanon

/-! `enc:bijection` (Part G): **completeness of the array and list checks.** For a record
`𝔯 ∈ 𝓡_𝔟` and position values whose transcripts are locally consistent with `𝔯` and pass the
evaluation checks of their codes (`PosGood`), the canonical cores (`coreC`) pass `RestChk` at every
task, with the payloads that the cells send: the array fields are those of the paths
(`enc:paths` (i)), every instruction has a home (`enc:paths` (iii), `Enc8Routing`), and at its home
(H) is the check of the instruction (`homeOK_iff`), which holds by `checks_iff`. -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

variable (b) in
/-- The transcripts at the positions are locally consistent with `𝔯` and their codes pass the
evaluation checks. -/
def PosGood (r : ORec (keyData x C) (params x)) (pv : Fin (M0 (params x) b) → PosV x C) : Prop :=
  ∀ q pc, (pv q).2 = some pc → ∃ obs bits,
    replay (params x) (keyData x C) (checkProg (params x)) pc.1.1 = some (obs, bits) ∧
    FinalOK b r (posOf b q) obs pc.1.2 ∧ pc.1.2.length = (prefTests obs).length

lemma mem_cBase {pv : Fin (M0 (params x) b) → PosV x C} {v : Fin (keyData x C).n} {s : Side} {ins : InsC}
    (h : ins ∈ cBase b pv v s) : ∃ q pc, baseTask (posOf b q) s = v ∧ (pv q).2 = some pc ∧
      ins ∈ insOf (x := x) (C := C) pc.1 ∧ ins.1.side = s := by
  simp only [cBase, List.mem_flatMap, List.mem_finRange, true_and] at h
  obtain ⟨q, hq⟩ := h
  split_ifs at hq with hb
  · rcases hp : (pv q).2 with _ | pc
    · rw [hp] at hq; simp at hq
    · rw [hp] at hq
      simp only [Option.map_some, Option.getD_some, List.mem_filter, decide_eq_true_eq] at hq
      exact ⟨q, pc, hb, hp, hq.1, hq.2⟩
  · simp at hq

/-- The instructions of a transcript at a good position have a home and pass their check. -/
lemma ins_facts {r : ORec (keyData x C) (params x)} (hr : r ∈ recs (P := params x) b)
    {pv : Fin (M0 (params x) b) → PosV x C} (hpv : PosGood b r pv) {q : Fin (M0 (params x) b)}
    {pc : {pc // pc ∈ trCodeSet x C}} (hpc : (pv q).2 = some pc) {ins : InsC}
    (hins : ins ∈ insOf (x := x) (C := C) pc.1) :
    (∃ y, homeTask r (posOf b q) (ins.1.side, ins.1.lvl) = some y) ∧ InsOK b r (posOf b q) ins ∧
      HomeFit ins := by
  obtain ⟨obs, bits, hrep, hfin, hlen⟩ := hpv q pc hpc
  have hmem : ins ∈ instrsC obs pc.1.2 := by
    unfold insOf at hins; rw [hrep] at hins; exact hins
  obtain ⟨ob, hob, hio⟩ := mem_instrsC hmem
  have hr' := hr
  simp only [recs, mem_filter, mem_univ, true_and] at hr'
  obtain ⟨-, hD, -⟩ := hr'
  have hreads : ∀ hm d v, Oblig.sread hm d v ∈ obs → evalS r (posOf b q) hm d = some v :=
    fun hm d v h => hfin.1 _ h
  have hsafe := Enc8Routing.safeP_progFrom hD (params x).h (params x).h 0
    (by simp [homeTask, tl, tlFrom]) (by simp [homeTask, hd, hdFrom]) pc.1.1 obs bits hrep hreads
  have hne := hsafe ob hob ins.1 hio
  exact ⟨Option.ne_none_iff_exists'.mp hne,
    ((checks_iff r (posOf b q) obs pc.1.2 hlen).2 hfin).1 ins hmem, homeFit_of hio⟩

/-- A base instruction at `x0` has its home on the path of its side from `x0`, and (H) holds there
at the canonical core. -/
lemma base_home (hb : b ∈ extBranches (keyData x C) (params x)) {r : ORec (keyData x C) (params x)}
    (hr : r ∈ recs (P := params x) b) {pv : Fin (M0 (params x) b) → PosV x C} (hpv : PosGood b r pv)
    {x0 : Fin (keyData x C).n} {s : Side} {ins : InsC} (h : ins ∈ cBase b pv x0 s) :
    ∃ y, pathFrom r s 0 x0 ins.1.lvl = some y ∧ HomeOK b (coreC b hb r pv y).sl y ins := by
  obtain ⟨q, pc, hbt, hpc, hins, hs⟩ := mem_cBase h
  obtain ⟨⟨y, hy⟩, hok, hfit⟩ := ins_facts hr hpv hpc hins
  refine ⟨y, ?_, ?_⟩
  · rw [Enc8Routing.homeTask_eq_pathFrom, hs, hbt] at hy; exact hy
  · exact (homeOK_iff (coreC b hb r pv) (posOf b q) ins hfit hy).2 hok

lemma path_ball {r : ORec (keyData x C) (params x)} (hr : r ∈ recs (P := params x) b) {s : Side}
    {j0 : ℕ} {v : Fin (keyData x C).n} {k : ℕ} {y : Fin (keyData x C).n} (h : pathFrom r s j0 v k = some y) :
    y ∈ ball (params x) b (4 ^ (j0 + k)) v := by
  have hr' := hr
  simp only [recs, mem_filter, mem_univ, true_and] at hr'
  obtain ⟨hI, hD, -⟩ := hr'
  obtain ⟨d, hd, hdb⟩ := Enc8Paths.pathFrom_dist hI hD s j0 v k y h
  simp only [ball, mem_filter, mem_univ, true_and]
  refine hd.trans ?_
  have : d ≤ 4 ^ (j0 + k) := by
    have := Nat.one_le_two_pow (n := 2 * j0)
    omega
  exact_mod_cast this

lemma path_Vr {r : ORec (keyData x C) (params x)} {s : Side} {j0 : ℕ} {v : Fin (keyData x C).n} {k : ℕ}
    {y : Fin (keyData x C).n} (h : pathFrom r s j0 v (k + 1) = some y) : v ∈ Vr r j0 := by
  rw [Nat.add_comm, Enc8Paths.pathFrom_add, Enc8Paths.pathFrom_succ, Enc8Paths.pathFrom_zero,
    Option.bind_some, Nat.add_zero] at h
  unfold pstep at h
  split_ifs at h with h1 h2 <;> first | assumption | simp at h

lemma jtgt_coreC_eq (hb : b ∈ extBranches (keyData x C) (params x)) (r : ORec (keyData x C) (params x))
    (pv : Fin (M0 (params x) b) → PosV x C) (v : Fin (keyData x C).n) (s : Side) :
    jtgt (coreC b hb r pv v) v s = pathFrom r s 0 v (params x).hbar := by
  unfold jtgt
  split_ifs with h
  · show pathFrom r s 0 v ((params x).hbar - 1 + 1) = _
    congr 1; omega
  · rw [show (params x).hbar = 0 by omega, Enc8Paths.pathFrom_zero]

lemma cJ_src {hb : b ∈ extBranches (keyData x C) (params x)} {r : ORec (keyData x C) (params x)}
    {pv : Fin (M0 (params x) b) → PosV x C} {v : Fin (keyData x C).n} {s : Side} {ins : InsC}
    (h : ins ∈ cJ b hb r pv v s) : ∃ x0, ins ∈ cBase b pv x0 s ∧ (params x).hbar < ins.1.lvl ∧
      pathFrom r s 0 x0 (params x).hbar = some v := by
  unfold cJ at h
  rw [List.mem_append] at h
  rcases h with h | h
  · split_ifs at h with hj
    · rw [List.mem_filter, decide_eq_true_eq] at h
      exact ⟨v, h.1, h.2, by rw [← jtgt_coreC_eq hb r pv v s]; exact hj⟩
    · simp at h
  · simp only [List.mem_flatMap, List.mem_finRange, true_and] at h
    obtain ⟨w, hw⟩ := h
    split_ifs at hw with hc hj
    · rw [List.mem_filter, decide_eq_true_eq] at hw
      exact ⟨w, hw.1, hw.2, by rw [← jtgt_coreC_eq hb r pv w s]; exact hj⟩
    · simp at hw
    · simp at hw

lemma cJ_valid {hb : b ∈ extBranches (keyData x C) (params x)} {r : ORec (keyData x C) (params x)}
    {pv : Fin (M0 (params x) b) → PosV x C} {v : Fin (keyData x C).n} {s : Side} :
    ∀ ins ∈ cJ b hb r pv v s, InsValid ins := by
  intro ins h
  obtain ⟨x0, h1, -, -⟩ := cJ_src h
  exact cBase_valid pv x0 s ins h1

/-- The home of a second-segment instruction at `v` lies on the path started at level `h̄` from
`v`. -/
lemma cJ_home (hb : b ∈ extBranches (keyData x C) (params x)) {r : ORec (keyData x C) (params x)}
    (hr : r ∈ recs (P := params x) b) {pv : Fin (M0 (params x) b) → PosV x C} (hpv : PosGood b r pv)
    {v : Fin (keyData x C).n} {s : Side} {ins : InsC} (h : ins ∈ cJ b hb r pv v s) :
    (params x).hbar < ins.1.lvl ∧ ∃ y, pathFrom r s (params x).hbar v (ins.1.lvl - (params x).hbar) = some y ∧
      HomeOK b (coreC b hb r pv y).sl y ins := by
  obtain ⟨x0, h1, h2, h3⟩ := cJ_src h
  obtain ⟨y, hy, hok⟩ := base_home hb hr hpv h1
  refine ⟨h2, y, ?_, hok⟩
  have hadd := Enc8Paths.pathFrom_add r s 0 x0 (params x).hbar (ins.1.lvl - (params x).hbar)
  rw [Nat.add_sub_cancel' h2.le, hy, h3, Option.bind_some, Nat.zero_add] at hadd
  exact hadd.symm

lemma lf_toL (hb : b ∈ extBranches (keyData x C) (params x)) (r : ORec (keyData x C) (params x))
    (pv : Fin (M0 (params x) b) → PosV x C) (v : Fin (keyData x C).n) (s : Side) (k : Fin (params x).hbar) :
    ((coreC b hb r pv v).lf s k).toL =
      insListWord ((cBase b pv v s).filter fun ins => ins.1.lvl = (k : ℕ) + 1) :=
  toBW_toL _ (cBase_filter_len hb pv v s _)

lemma ljn_toL (hb : b ∈ extBranches (keyData x C) (params x)) (r : ORec (keyData x C) (params x))
    (pv : Fin (M0 (params x) b) → PosV x C) (v : Fin (keyData x C).n) (s : Side) :
    ((coreC b hb r pv v).ljn s).toL =
      insListWord ((cBase b pv v s).filter fun ins => (params x).hbar < ins.1.lvl) :=
  toBW_toL _ (cBase_filter_len hb pv v s _)

lemma ls_toL (hb : b ∈ extBranches (keyData x C) (params x)) (r : ORec (keyData x C) (params x))
    (pv : Fin (M0 (params x) b) → PosV x C) (v : Fin (keyData x C).n) (s : Side)
    (k : Fin ((params x).h - (params x).hbar)) :
    ((coreC b hb r pv v).ls s k).toL =
      insListWord ((cJ b hb r pv v s).filter fun ins => ins.1.lvl = (params x).hbar + 1 + (k : ℕ)) :=
  toBW_toL _ ((word_filter_le _ _).trans (cJ_len hb r pv v s))

lemma exists_of_word_ne {l : List InsC} (h : insListWord l ≠ []) : ∃ ins, ins ∈ l := by
  rcases l with _ | ⟨a, l⟩
  · exact absurd rfl h
  · exact ⟨a, List.mem_cons_self⟩

/-- **The canonical cores pass `RestChk` at every task** (with the payloads that the cells send). -/
theorem restChk_coreC (hb : b ∈ extBranches (keyData x C) (params x)) {r : ORec (keyData x C) (params x)}
    (hr : r ∈ recs (P := params x) b) {pv : Fin (M0 (params x) b) → PosV x C} (hpv : PosGood b r pv)
    {m : ℕ} (v : Fin (keyData x C).n) {rd : RL x C b m → Option (List Bool)}
    (H : RdRest b (coreC b hb r pv) pv v rd) :
    RestChk b m v (coreC b hb r pv v) rd := by
  have hA := Enc8Paths.A0_checks r
  have hpl : ∀ s j, pstepL (coreC b hb r pv v).sl s j v = pstep r s j v :=
    fun s j => pstepL_eq (coreC b hb r pv) s j v
  have hbase : baseInsF b rd = cBase b pv v := funext fun s => baseInsF_eq H s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- entry domains
  · intro s k y h
    have := path_ball hr (j0 := 0) (k := (k : ℕ) + 1) h
    rwa [Nat.zero_add] at this
  · intro g hg s k y h
    rw [Enc8Paths.checks_second r _ hA v g hg s k] at h
    have := path_ball hr h
    rwa [show (params x).hbar + ((k : ℕ) + 1) = (params x).hbar + 1 + k by omega] at this
  -- (L1)
  · intro s h0; rw [hpl]; exact hA.1 s v h0
  · intro g hg s h0; rw [hpl]; exact hA.2.1 v g hg s h0
  -- (L2)
  · intro s k hk h; exact hA.2.2.1 s v k hk h
  · intro g hg s k hk h; exact hA.2.2.2.1 v g hg s k hk h
  -- (L3) at the task itself
  · intro s k hk h; rw [hpl]; exact hA.2.2.2.2.1 s v k hk v h
  · intro g hg s k hk h; rw [hpl]; exact hA.2.2.2.2.2.1 v g hg s k hk v h
  -- (L3) and (H) on received first-segment array links
  · intro s k w pl hpl'
    have hc : v ∈ ball (params x) b (4 ^ ((k : ℕ) + 1)) w ∧ w ≠ v := by
      by_contra hn; rw [H.2.2.1 s k w, if_neg hn] at hpl'; cases hpl'
    have ha : (coreC b hb r pv w).af s k = some v := by
      by_contra hn; rw [H.2.2.1 s k w, if_pos hc] at hpl'; simp [payTask, hn] at hpl'
    rw [rd_arrF H hc.1 hc.2 ha] at hpl'
    cases hpl'
    have hl := valid_filter (cBase_valid pv w s) (fun ins => decide (ins.1.lvl = (k : ℕ) + 1))
    have hins : ∀ ins ∈ (cBase b pv w s).filter (fun ins => decide (ins.1.lvl = (k : ℕ) + 1)),
        HomeOK b (coreC b hb r pv v).sl v ins := by
      intro ins hi
      rw [List.mem_filter, decide_eq_true_eq] at hi
      obtain ⟨y, hy, hok⟩ := base_home hb hr hpv hi.1
      rw [hi.2] at hy
      have ha' : pathFrom r s 0 w ((k : ℕ) + 1) = some v := ha
      rw [ha'] at hy
      cases hy
      exact hok
    rw [lf_toL]
    by_cases hk : (k : ℕ) + 1 < (params x).hbar
    · rw [dif_pos hk]
      have hin : InBall b (4 ^ ((k : ℕ) + 2)) w ((coreC b hb r pv w).af s ⟨k + 1, hk⟩) := by
        intro z hz
        have := path_ball hr (j0 := 0) (k := (k : ℕ) + 1 + 1) hz
        rwa [Nat.zero_add] at this
      obtain ⟨o', ho', ho'e⟩ := decArr_word b true hin hl
      simp only [if_true] at ho'
      refine ⟨(o', _), ?_, fun _ => ?_, hins⟩
      · rw [decide_eq_true hk]; exact ho'
      · simp only
        rw [ho'e rfl, hpl]
        exact hA.2.2.2.2.1 s w k hk v ha
    · rw [dif_neg hk]
      obtain ⟨o', ho', -⟩ := decArr_word b (R := 4 ^ ((k : ℕ) + 2)) (u := w) false (o := none)
        (fun z hz => by cases hz) hl
      refine ⟨(o', _), ?_, fun h => absurd h hk, hins⟩
      rw [decide_eq_false hk]
      simpa using ho'
  -- (L3) and (H) on received second-segment array links
  · intro s k w pl hpl'
    have hc : v ∈ ball (params x) b (4 ^ ((params x).hbar + 1 + k)) w ∧ w ≠ v := by
      by_contra hn; rw [H.2.2.2 s k w, if_neg hn] at hpl'; cases hpl'
    cases hasw : (coreC b hb r pv w).as with
    | none => rw [H.2.2.2 s k w, if_pos hc] at hpl'; simp [payTask, hasw] at hpl'
    | some g =>
    have ha : g s k = some v := by
      by_contra hn; rw [H.2.2.2 s k w, if_pos hc] at hpl'; simp [payTask, hasw, hn] at hpl'
    rw [rd_arrS H hc.1 hc.2 hasw ha] at hpl'
    cases hpl'
    have hg := Enc8Paths.checks_second r _ hA w g hasw
    have hl := valid_filter (cJ_valid (hb := hb) (r := r) (pv := pv) (v := w) (s := s))
      (fun ins => decide (ins.1.lvl = (params x).hbar + 1 + (k : ℕ)))
    have hins : ∀ ins ∈ (cJ b hb r pv w s).filter
        (fun ins => decide (ins.1.lvl = (params x).hbar + 1 + (k : ℕ))),
        HomeOK b (coreC b hb r pv v).sl v ins := by
      intro ins hi
      rw [List.mem_filter, decide_eq_true_eq] at hi
      obtain ⟨-, y, hy, hok⟩ := cJ_home hb hr hpv hi.1
      rw [hi.2, show (params x).hbar + 1 + (k : ℕ) - (params x).hbar = (k : ℕ) + 1 by omega,
        ← hg s k, ha] at hy
      cases hy
      exact hok
    rw [ls_toL]
    by_cases hk : (k : ℕ) + 1 < (params x).h - (params x).hbar
    · rw [dif_pos hk]
      have hin : InBall b (4 ^ ((params x).hbar + 2 + k)) w (g s ⟨k + 1, hk⟩) := by
        intro z hz
        rw [hg] at hz
        have := path_ball hr hz
        rwa [show (params x).hbar + ((k : ℕ) + 1 + 1) = (params x).hbar + 2 + k by omega] at this
      obtain ⟨o', ho', ho'e⟩ := decArr_word b true hin hl
      simp only [if_true] at ho'
      refine ⟨(o', _), ?_, fun _ => ?_, hins⟩
      · rw [decide_eq_true hk]; exact ho'
      · simp only
        rw [ho'e rfl, hpl]
        exact hA.2.2.2.2.2.1 w g hasw s k hk v ha
    · rw [dif_neg hk]
      obtain ⟨o', ho', -⟩ := decArr_word b (R := 4 ^ ((params x).hbar + 2 + k)) (u := w) false (o := none)
        (fun z hz => by cases hz) hl
      refine ⟨(o', _), ?_, fun h => absurd h hk, hins⟩
      rw [decide_eq_false hk]
      simpa using ho'
  -- (L4)
  · rw [← mem_Vr_InV (coreC b hb r pv) v hbar_le]
    exact hA.2.2.2.2.2.2 v
  -- (L5)
  · intro s k
    rw [lf_toL]
    change _ = insListWord ((baseInsF b rd s).filter _)
    rw [hbase]
  · intro s
    rw [ljn_toL]
    change _ = insListWord ((baseInsF b rd s).filter _)
    rw [hbase]
  · intro s k
    rw [ls_toL]
    change _ = insListWord ((jInsF b (coreC b hb r pv v) v rd s).filter _)
    rw [jInsF_eq hb r pv H]
  · intro s k hne
    rw [lf_toL] at hne
    obtain ⟨ins, hi⟩ := exists_of_word_ne hne
    rw [List.mem_filter, decide_eq_true_eq] at hi
    obtain ⟨y, hy, -⟩ := base_home hb hr hpv hi.1
    rw [hi.2] at hy
    show (pathFrom r s 0 v ((k : ℕ) + 1)).isSome
    rw [hy]; rfl
  · intro s hne
    rw [ljn_toL] at hne
    obtain ⟨ins, hi⟩ := exists_of_word_ne hne
    rw [List.mem_filter, decide_eq_true_eq] at hi
    obtain ⟨y, hy, -⟩ := base_home hb hr hpv hi.1
    rw [jtgt_coreC_eq]
    have hadd := Enc8Paths.pathFrom_add r s 0 v (params x).hbar (ins.1.lvl - (params x).hbar)
    rw [Nat.add_sub_cancel' hi.2.le, hy] at hadd
    cases hp : pathFrom r s 0 v (params x).hbar with
    | none => rw [hp] at hadd; cases hadd
    | some _ => rfl
  · intro s k hne
    rw [ls_toL] at hne
    obtain ⟨ins, hi⟩ := exists_of_word_ne hne
    rw [List.mem_filter, decide_eq_true_eq] at hi
    obtain ⟨-, y, hy, -⟩ := cJ_home hb hr hpv hi.1
    rw [hi.2, show (params x).hbar + 1 + (k : ℕ) - (params x).hbar = (k : ℕ) + 1 by omega] at hy
    have hv := path_Vr hy
    refine ⟨fun s k => pathFrom r s (params x).hbar v (k + 1), ?_, ?_⟩
    · show (if v ∈ Vr r (params x).hbar then _ else none) = _
      rw [if_pos hv]
    · show (pathFrom r s (params x).hbar v ((k : ℕ) + 1)).isSome
      rw [hy]; rfl
  -- (H)
  · intro s ins hins h0
    change ins ∈ baseInsF b rd s at hins
    rw [hbase] at hins
    obtain ⟨y, hy, hok⟩ := base_home hb hr hpv hins
    rw [h0, Enc8Paths.pathFrom_zero] at hy
    cases hy
    exact hok
  · intro s k ha ins hins
    rw [lf_toL, decIns_word (valid_filter (cBase_valid pv v s) _)] at hins
    rw [Option.getD_some, List.mem_filter, decide_eq_true_eq] at hins
    obtain ⟨y, hy, hok⟩ := base_home hb hr hpv hins.1
    rw [hins.2] at hy
    have ha' : pathFrom r s 0 v ((k : ℕ) + 1) = some v := ha
    rw [ha'] at hy
    cases hy
    exact hok
  · intro g hg s k ha ins hins
    rw [ls_toL, decIns_word (valid_filter cJ_valid _)] at hins
    rw [Option.getD_some, List.mem_filter, decide_eq_true_eq] at hins
    obtain ⟨-, y, hy, hok⟩ := cJ_home hb hr hpv hins.1
    rw [hins.2, show (params x).hbar + 1 + (k : ℕ) - (params x).hbar = (k : ℕ) + 1 by omega,
      ← Enc8Paths.checks_second r _ hA v g hg s k, ha] at hy
    cases hy
    exact hok

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.restChk_coreC
