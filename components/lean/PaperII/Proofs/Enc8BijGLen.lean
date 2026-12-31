import PaperII.Proofs.Enc8BijGArr
import PaperII.Proofs.Enc8BijGIns
import PaperII.Proofs.Enc8PayloadG12

/-! `enc:bijection` (Part G): **the instruction lists fit in `W_L` bits.** At a task `v` the
instructions received on *base* links come from the at most `Δ_s` positions of `G_0^𝔟` with base
`v` on the side (`enc:strip` (iii)), each at most `I_1` bits; those received on *junction* links
come from the tasks `w` with `v ∈ Ball_{4^h̄}(w)`, at most `(2Δ_s+1)^{4^h̄}` of them, each at most
the bound of a junction list. So every list that (L5) determines has at most
`W_L = 2Δ_s I_1 (1 + 2(2Δ_s+1)^{4^h̄})` bits. -/

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

/-! ### Words of lists -/

lemma insListWord_append (l l' : List InsC) :
    insListWord (l ++ l') = insListWord l ++ insListWord l' := by
  simp [insListWord]

lemma word_filter_le (l : List InsC) (p : InsC → Bool) :
    (insListWord (l.filter p)).length ≤ (insListWord l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases hp : p a = true
    · simp only [List.filter_cons, hp, ite_true, insListWord, List.flatMap_cons, List.length_append] at ih ⊢
      omega
    · simp only [List.filter_cons, hp, insListWord, List.flatMap_cons, List.length_append] at ih ⊢
      simp only [Bool.false_eq_true, ite_false]
      omega

lemma word_flatMap {α : Type*} (L : List α) (f : α → List InsC) :
    (insListWord (L.flatMap f)).length = (L.map fun a => (insListWord (f a)).length).sum := by
  induction L with
  | nil => simp [insListWord]
  | cons a L ih =>
    rw [List.flatMap_cons, insListWord_append, List.length_append, ih, List.map_cons, List.sum_cons]

/-! ### Positions with a given base -/

/-- `enc:strip` (iii): at most `Δ_s` positions of `G_0^𝔟` have the base `v` on a side. -/
lemma card_base_le (hb : b ∈ extBranches (keyData x C) (params x)) (s : Side) (v : Fin (keyData x C).n) :
    (univ.filter fun q : Fin (M0 (params x) b) => baseTask (posOf b q) s = v).card ≤ (params x).Δs := by
  obtain ⟨st, h1, h2⟩ := Enc8Locality.G0_of_ext hb
  have hdeg := Enc8Locality.final_deg h1 v
  have hmem : ∀ q : Fin (M0 (params x) b), posOf b q ∈ G0 (params x) b := fun q => by
    rw [Enc8PayloadG.posOf_eq]; exact Enc8Rows.pos_mem q
  cases s with
  | tl =>
    refine le_trans ?_ hdeg.1
    refine card_le_card_of_injOn (fun q => (posOf b q).2) ?_ ?_
    · intro q hq
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hq
      simp only [StripState.outN, coe_image, coe_filter, Set.mem_image, Set.mem_ofPred_eq]
      refine ⟨posOf b q, ⟨h2 ▸ hmem q, hq⟩, rfl⟩
    · intro q hq q' hq' e
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hq hq'
      exact Enc8PayloadG.posOf_inj (Prod.ext (by simp only [baseTask] at hq hq'; rw [hq, hq']) e)
  | hd =>
    refine le_trans ?_ hdeg.2
    refine card_le_card_of_injOn (fun q => (posOf b q).1) ?_ ?_
    · intro q hq
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hq
      simp only [StripState.inN, coe_image, coe_filter, Set.mem_image, Set.mem_ofPred_eq]
      refine ⟨posOf b q, ⟨h2 ▸ hmem q, hq⟩, rfl⟩
    · intro q hq q' hq' e
      simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hq hq'
      exact Enc8PayloadG.posOf_inj (Prod.ext e (by simp only [baseTask] at hq hq'; rw [hq, hq']))

/-! ### The received instructions -/

variable (b) in
/-- The instructions received on *base* links of side `s` (as in `CoreChk`). -/
def baseInsF {m : ℕ} (rd : RL x C b m → Option (List Bool)) (s : Side) : List InsC :=
  (List.finRange (M0 (params x) b)).flatMap fun q => ((rd (.base s q)).bind decIns).getD []

variable (b) in
/-- The instructions of the second segments of side `s` (as in `CoreChk`). -/
def jInsF {m : ℕ} (core : TaskCore x C) (v : Fin (keyData x C).n) (rd : RL x C b m → Option (List Bool))
    (s : Side) : List InsC :=
  (if jtgt core v s = some v then (decIns (core.ljn s).toL).getD [] else []) ++
    (List.finRange (keyData x C).n).flatMap fun w => ((rd (.junc s w v)).bind decIns).getD []

lemma getD_word_le {w : List Bool} {B : ℕ} (h : ∃ l, (∀ ins ∈ l, InsValid ins) ∧ w = insListWord l)
    (hB : w.length ≤ B) : (insListWord ((decIns w).getD [])).length ≤ B := by
  obtain ⟨l, hv, rfl⟩ := h
  rw [decIns_word hv]; exact hB

variable {m : ℕ} {cr : Fin (keyData x C).n → TaskCore x C} {pv : Fin (M0 (params x) b) → PosV x C}

/-- **The base instructions at a task have at most `Δ_s I_1` bits.** -/
theorem baseIns_len (hb : b ∈ extBranches (keyData x C) (params x)) {v : Fin (keyData x C).n}
    {rd : RL x C b m → Option (List Bool)} (H : RdRest b cr pv v rd) (s : Side) :
    (insListWord (baseInsF b rd s)).length ≤ (params x).Δs * I1G x C := by
  unfold baseInsF
  rw [word_flatMap]
  have hterm : ∀ q : Fin (M0 (params x) b),
      (insListWord (((rd (.base s q)).bind decIns).getD [])).length ≤
        if baseTask (posOf b q) s = v then I1G x C else 0 := by
    intro q
    rw [H.1 s q]
    split_ifs
    · unfold payPos
      rcases (pv q).2 with _ | ⟨pc, hpc⟩
      · simp [insListWord]
      · simp only [Option.map_some, Option.bind_some]
        have hv := valid_filter (insOf_valid hpc) (fun ins => decide (ins.1.side = s))
        rw [decIns_word hv]
        exact (word_filter_le _ _).trans (Finset.le_sup (f := fun pc => (insListWord (insOf (x := x) (C := C) pc)).length) hpc)
    · simp [insListWord]
  calc ((List.finRange (M0 (params x) b)).map fun q =>
          (insListWord (((rd (.base s q)).bind decIns).getD [])).length).sum
      ≤ ∑ q : Fin (M0 (params x) b), if baseTask (posOf b q) s = v then I1G x C else 0 := by
        rw [← Fin.sum_univ_def]; exact Finset.sum_le_sum fun q _ => hterm q
    _ = (univ.filter fun q : Fin (M0 (params x) b) => baseTask (posOf b q) s = v).card * I1G x C := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    _ ≤ (params x).Δs * I1G x C := Nat.mul_le_mul_right _ (card_base_le hb s v)

/-- (L5): the first-segment lists at a task have at most `Δ_s I_1` bits. -/
theorem lf_len (hb : b ∈ extBranches (keyData x C) (params x)) {v : Fin (keyData x C).n}
    {rd : RL x C b m → Option (List Bool)} (H : RdRest b cr pv v rd) (hr : RestChk b m v (cr v) rd)
    (s : Side) (k : Fin (params x).hbar) :
    ((cr v).lf s k).toL.length ≤ (params x).Δs * I1G x C := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, l5a, -⟩ := hr
  rw [l5a s k]
  exact (word_filter_le _ _).trans (baseIns_len hb H s)

/-- (L5): the junction lists at a task have at most `Δ_s I_1` bits. -/
theorem ljn_len (hb : b ∈ extBranches (keyData x C) (params x)) {v : Fin (keyData x C).n}
    {rd : RL x C b m → Option (List Bool)} (H : RdRest b cr pv v rd) (hr : RestChk b m v (cr v) rd)
    (s : Side) : ((cr v).ljn s).toL.length ≤ (params x).Δs * I1G x C := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, l5b, -⟩ := hr
  rw [l5b s]
  exact (word_filter_le _ _).trans (baseIns_len hb H s)

lemma mem_ball_comm {R : ℕ} {u v : Fin (keyData x C).n} :
    v ∈ ball (params x) b R u ↔ u ∈ ball (params x) b R v := by
  simp only [ball, mem_filter, mem_univ, true_and]
  rw [SimpleGraph.edist_comm]

/-- **The second-segment instructions at a task have at most `Δ_s I_1 (1 + (2Δ_s+1)^{4^h̄})`
bits.** -/
theorem jIns_len (hb : b ∈ extBranches (keyData x C) (params x))
    {rdv : Fin (keyData x C).n → RL x C b m → Option (List Bool)} (H : ∀ v, RdRest b cr pv v (rdv v))
    (hr : ∀ v, RestChk b m v (cr v) (rdv v)) (v : Fin (keyData x C).n) (s : Side) :
    (insListWord (jInsF b (cr v) v (rdv v) s)).length ≤
      (params x).Δs * I1G x C * (1 + (2 * (params x).Δs + 1) ^ (4 ^ (params x).hbar)) := by
  set B := (params x).Δs * I1G x C
  unfold jInsF
  rw [insListWord_append, List.length_append, word_flatMap]
  have h1 : (insListWord (if jtgt (cr v) v s = some v then (decIns ((cr v).ljn s).toL).getD []
      else [])).length ≤ B := by
    split_ifs
    · exact getD_word_le ((lists_valid (hr v)).2.1 s) (ljn_len hb (H v) (hr v) s)
    · simp [insListWord]
  have hterm : ∀ w : Fin (keyData x C).n,
      (insListWord (((rdv v (.junc s w v)).bind decIns).getD [])).length ≤
        if w ∈ ball (params x) b (4 ^ (params x).hbar) v then B else 0 := by
    intro w
    rw [(H v).2.1 s w]
    split_ifs with hc hw
    · simp only [payTask]
      split_ifs
      · exact getD_word_le ((lists_valid (hr w)).2.1 s) (ljn_len hb (H w) (hr w) s)
      · simp [insListWord]
    · exact absurd (mem_ball_comm.1 hc.1.2) hw
    · simp [insListWord]
    · simp [insListWord]
  have h2 : ((List.finRange (keyData x C).n).map fun w =>
      (insListWord (((rdv v (.junc s w v)).bind decIns).getD [])).length).sum ≤
        (ball (params x) b (4 ^ (params x).hbar) v).card * B := by
    rw [← Fin.sum_univ_def]
    refine (Finset.sum_le_sum fun w _ => hterm w).trans ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    exact le_of_eq (by congr 2; ext w; simp)
  have h3 := Enc8Locality.card_ball_le hb (4 ^ (params x).hbar) v
  calc _ ≤ B + (ball (params x) b (4 ^ (params x).hbar) v).card * B := Nat.add_le_add h1 h2
    _ ≤ B + (2 * (params x).Δs + 1) ^ (4 ^ (params x).hbar) * B :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ h3) _
    _ = _ := by ring

/-- The bound of the lists is at most `W_L`. -/
lemma le_WLG : (params x).Δs * I1G x C * (1 + (2 * (params x).Δs + 1) ^ (4 ^ (params x).hbar)) ≤
    WLG x C := by
  unfold WLG
  have : 1 + (2 * (params x).Δs + 1) ^ (4 ^ (params x).hbar) ≤
      1 + 2 * (2 * (params x).Δs + 1) ^ (4 ^ (params x).hbar) := by omega
  calc _ ≤ (params x).Δs * I1G x C * (1 + 2 * (2 * (params x).Δs + 1) ^ (4 ^ (params x).hbar)) :=
        Nat.mul_le_mul_left _ this
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

lemma base_le_WLG : (params x).Δs * I1G x C ≤ WLG x C :=
  le_trans (Nat.le_mul_of_pos_right _ (by positivity)) le_WLG

/-- (L5): the second-segment lists at a task have at most `W_L` bits (as words of the received
instructions). -/
theorem ls_word_len (hb : b ∈ extBranches (keyData x C) (params x))
    {rdv : Fin (keyData x C).n → RL x C b m → Option (List Bool)} (H : ∀ v, RdRest b cr pv v (rdv v))
    (hr : ∀ v, RestChk b m v (cr v) (rdv v)) (v : Fin (keyData x C).n) (s : Side) (p : InsC → Bool) :
    (insListWord ((jInsF b (cr v) v (rdv v) s).filter p)).length ≤ WLG x C :=
  (word_filter_le _ _).trans ((jIns_len hb H hr v s).trans le_WLG)

/-- (L5): the lists of first segments and junctions determined by the base instructions have at
most `W_L` bits. -/
theorem base_word_len (hb : b ∈ extBranches (keyData x C) (params x)) {v : Fin (keyData x C).n}
    {rd : RL x C b m → Option (List Bool)} (H : RdRest b cr pv v rd) (s : Side) (p : InsC → Bool) :
    (insListWord ((baseInsF b rd s).filter p)).length ≤ WLG x C :=
  (word_filter_le _ _).trans ((baseIns_len hb H s).trans base_le_WLG)

/-- A list of at most `m` bits as a bounded word. -/
def toBW {M : ℕ} (l : List Bool) (h : l.length ≤ M) : Batch7.PF.BW M :=
  ⟨⟨l.length, Nat.lt_succ_of_le h⟩, fun i => l.get i⟩

lemma toBW_toL {M : ℕ} (l : List Bool) (h : l.length ≤ M) : (toBW l h).toL = l := by
  unfold toBW Batch7.PF.BW.toL
  exact List.ofFn_get l

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.jIns_len
#print axioms PaperII.Batch8.G.BijG.base_word_len
#print axioms PaperII.Batch8.G.BijG.ls_word_len
