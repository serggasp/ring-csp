import PaperII.Proofs.Enc8BijGHome

/-! `enc:bijection` (Part G): **the canonical task cores.** For a record `𝔯` and position values
`pv` (mark bits and transcripts with codes), the canonical core of a task holds the slots of `𝔯`,
the array fields of the paths (`Enc8Paths.A0`) and the instruction lists that (L5) determines:
the first-segment and junction lists from the instructions received on *base* links, the
second-segment lists from the junction lists of the tasks whose junction is the task. The lists
fit in `W_L` bits. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

/-- A trivial task core (fixed slots, no entries, empty lists). -/
def trivCore : TaskCore x C :=
  ⟨fun i => Slot.fixed _ i, fun _ _ => none, none, fun _ _ => Batch7.PF.BW.nil _,
    fun _ => Batch7.PF.BW.nil _, fun _ _ => Batch7.PF.BW.nil _⟩

variable (b) in
/-- The received payloads on *base*, *junction* and *array* links that the cells send (and none on
other links). -/
def rdR {m : ℕ} (cr : Fin (keyData x C).n → TaskCore x C) (pv : Fin (M0 (params x) b) → PosV x C)
    (v : Fin (keyData x C).n) : RL x C b m → Option (List Bool)
  | .base s q => if baseTask (posOf b q) s = v then payPos s (pv q) else none
  | .junc s w v' => if v' = v then
      (if (1 ≤ (params x).hbar ∧ v ∈ ball (params x) b (4 ^ (params x).hbar) w) ∧ w ≠ v
        then payTask b (m := m) (.junc s w v) (cr w) else none) else none
  | .arrF s k w v' => if v' = v then
      (if v ∈ ball (params x) b (4 ^ ((k : ℕ) + 1)) w ∧ w ≠ v then payTask b (m := m) (.arrF s k w v) (cr w)
        else none) else none
  | .arrS s k w v' => if v' = v then
      (if v ∈ ball (params x) b (4 ^ ((params x).hbar + 1 + k)) w ∧ w ≠ v then
        payTask b (m := m) (.arrS s k w v) (cr w) else none) else none
  | _ => none

lemma rdR_rest {m : ℕ} (cr : Fin (keyData x C).n → TaskCore x C) (pv : Fin (M0 (params x) b) → PosV x C)
    (v : Fin (keyData x C).n) : RdRest b cr pv v (rdR b (m := m) cr pv v) :=
  ⟨fun _ _ => rfl, fun _ _ => by simp [rdR], fun _ _ _ => by simp [rdR], fun _ _ _ => by simp [rdR]⟩

variable (b) in
/-- The canonical base instructions of side `s` at `v`: those of side `s` of the transcripts at the
positions with base `v` on side `s`. -/
def cBase (pv : Fin (M0 (params x) b) → PosV x C) (v : Fin (keyData x C).n) (s : Side) : List InsC :=
  (List.finRange (M0 (params x) b)).flatMap fun q =>
    if baseTask (posOf b q) s = v then
      ((pv q).2.map fun pc => (insOf (x := x) (C := C) pc.1).filter fun ins => ins.1.side = s).getD []
    else []

/-- Under `RdRest`, the received base instructions are the canonical ones. -/
lemma baseInsF_eq {m : ℕ} {cr : Fin (keyData x C).n → TaskCore x C} {pv : Fin (M0 (params x) b) → PosV x C}
    {v : Fin (keyData x C).n} {rd : RL x C b m → Option (List Bool)} (H : RdRest b cr pv v rd) (s : Side) :
    baseInsF b rd s = cBase b pv v s := by
  unfold baseInsF cBase
  congr 1
  funext q
  rw [H.1 s q]
  split_ifs
  · unfold payPos
    rcases (pv q).2 with _ | ⟨pc, hpc⟩
    · rfl
    · simp only [Option.map_some, Option.bind_some, Option.getD_some]
      rw [decIns_word (valid_filter (insOf_valid hpc) _)]
      rfl
  · rfl

lemma cBase_valid (pv : Fin (M0 (params x) b) → PosV x C) (v : Fin (keyData x C).n) (s : Side) :
    ∀ ins ∈ cBase b pv v s, InsValid ins := by
  intro ins hins
  simp only [cBase, List.mem_flatMap, List.mem_finRange, true_and] at hins
  obtain ⟨q, hq⟩ := hins
  split_ifs at hq
  · rcases hp : (pv q).2 with _ | ⟨pc, hpc⟩
    · rw [hp] at hq; simp at hq
    · rw [hp] at hq
      simp only [Option.map_some, Option.getD_some] at hq
      exact valid_filter (insOf_valid hpc) _ ins hq
  · simp at hq

lemma cBase_len (hb : b ∈ extBranches (keyData x C) (params x)) (pv : Fin (M0 (params x) b) → PosV x C)
    (v : Fin (keyData x C).n) (s : Side) :
    (insListWord (cBase b pv v s)).length ≤ (params x).Δs * I1G x C := by
  have H := rdR_rest (b := b) (m := 0) (fun _ => trivCore) pv v
  rw [← baseInsF_eq H]
  exact baseIns_len hb H s

lemma cBase_filter_len (hb : b ∈ extBranches (keyData x C) (params x))
    (pv : Fin (M0 (params x) b) → PosV x C) (v : Fin (keyData x C).n) (s : Side) (p : InsC → Bool) :
    (insListWord ((cBase b pv v s).filter p)).length ≤ WLG x C :=
  (word_filter_le _ _).trans ((cBase_len hb pv v s).trans base_le_WLG)

variable (b) in
/-- The canonical core before the second-segment lists. -/
def coreP (hb : b ∈ extBranches (keyData x C) (params x)) (r : ORec (keyData x C) (params x))
    (pv : Fin (M0 (params x) b) → PosV x C) (v : Fin (keyData x C).n) : TaskCore x C :=
  ⟨fun i => r i v, fun s k => (Enc8Paths.A0 r).first s k v, (Enc8Paths.A0 r).second v,
    fun s k => toBW (insListWord ((cBase b pv v s).filter fun ins => ins.1.lvl = (k : ℕ) + 1))
      (cBase_filter_len hb pv v s _),
    fun s => toBW (insListWord ((cBase b pv v s).filter fun ins => (params x).hbar < ins.1.lvl))
      (cBase_filter_len hb pv v s _),
    fun _ _ => Batch7.PF.BW.nil _⟩

variable (b) in
/-- The canonical instructions of the second segments of side `s` at `v`. -/
def cJ (hb : b ∈ extBranches (keyData x C) (params x)) (r : ORec (keyData x C) (params x))
    (pv : Fin (M0 (params x) b) → PosV x C) (v : Fin (keyData x C).n) (s : Side) : List InsC :=
  (if jtgt (coreP b hb r pv v) v s = some v then
      (cBase b pv v s).filter fun ins => (params x).hbar < ins.1.lvl else []) ++
    (List.finRange (keyData x C).n).flatMap fun w =>
      if (1 ≤ (params x).hbar ∧ v ∈ ball (params x) b (4 ^ (params x).hbar) w) ∧ w ≠ v then
        (if jtgt (coreP b hb r pv w) w s = some v then
          (cBase b pv w s).filter fun ins => (params x).hbar < ins.1.lvl else [])
      else []

lemma cJ_len (hb : b ∈ extBranches (keyData x C) (params x)) (r : ORec (keyData x C) (params x))
    (pv : Fin (M0 (params x) b) → PosV x C) (v : Fin (keyData x C).n) (s : Side) :
    (insListWord (cJ b hb r pv v s)).length ≤ WLG x C := by
  set B := (params x).Δs * I1G x C
  unfold cJ
  rw [insListWord_append, List.length_append, word_flatMap]
  have h1 : (insListWord (if jtgt (coreP b hb r pv v) v s = some v then
      (cBase b pv v s).filter (fun ins => (params x).hbar < ins.1.lvl) else [])).length ≤ B := by
    split_ifs
    · exact (word_filter_le _ _).trans (cBase_len hb pv v s)
    · simp [insListWord]
  have hterm : ∀ w : Fin (keyData x C).n,
      (insListWord (if (1 ≤ (params x).hbar ∧ v ∈ ball (params x) b (4 ^ (params x).hbar) w) ∧ w ≠ v then
        (if jtgt (coreP b hb r pv w) w s = some v then
          (cBase b pv w s).filter (fun ins => (params x).hbar < ins.1.lvl) else []) else [])).length ≤
        if w ∈ ball (params x) b (4 ^ (params x).hbar) v then B else 0 := by
    intro w
    split_ifs with hc h2 hw
    · exact (word_filter_le _ _).trans (cBase_len hb pv w s)
    · exact absurd (mem_ball_comm.1 hc.1.2) hw
    · simp [insListWord]
    · simp [insListWord]
    · simp [insListWord]
    · simp [insListWord]
  have h2 : ((List.finRange (keyData x C).n).map fun w =>
      (insListWord (if (1 ≤ (params x).hbar ∧ v ∈ ball (params x) b (4 ^ (params x).hbar) w) ∧ w ≠ v then
        (if jtgt (coreP b hb r pv w) w s = some v then
          (cBase b pv w s).filter (fun ins => (params x).hbar < ins.1.lvl) else []) else [])).length).sum ≤
        (ball (params x) b (4 ^ (params x).hbar) v).card * B := by
    rw [← Fin.sum_univ_def]
    refine (Finset.sum_le_sum fun w _ => hterm w).trans ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    exact le_of_eq (by congr 2; ext w; simp)
  have h3 := Enc8Locality.card_ball_le hb (4 ^ (params x).hbar) v
  refine le_trans ?_ le_WLG
  calc _ ≤ B + (ball (params x) b (4 ^ (params x).hbar) v).card * B := Nat.add_le_add h1 h2
    _ ≤ B + (2 * (params x).Δs + 1) ^ (4 ^ (params x).hbar) * B :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ h3) _
    _ = _ := by ring

variable (b) in
/-- **The canonical core** of a task. -/
def coreC (hb : b ∈ extBranches (keyData x C) (params x)) (r : ORec (keyData x C) (params x))
    (pv : Fin (M0 (params x) b) → PosV x C) (v : Fin (keyData x C).n) : TaskCore x C :=
  { coreP b hb r pv v with
    ls := fun s k => toBW (insListWord ((cJ b hb r pv v s).filter
      fun ins => ins.1.lvl = (params x).hbar + 1 + (k : ℕ)))
      ((word_filter_le _ _).trans (cJ_len hb r pv v s)) }

lemma jtgt_coreC (hb : b ∈ extBranches (keyData x C) (params x)) (r : ORec (keyData x C) (params x))
    (pv : Fin (M0 (params x) b) → PosV x C) (v : Fin (keyData x C).n) (s : Side) :
    jtgt (coreC b hb r pv v) v s = jtgt (coreP b hb r pv v) v s := rfl

/-- Under `RdRest` for the canonical cores, the received second-segment instructions are the
canonical ones. -/
lemma jInsF_eq {m : ℕ} (hb : b ∈ extBranches (keyData x C) (params x)) (r : ORec (keyData x C) (params x))
    (pv : Fin (M0 (params x) b) → PosV x C) {v : Fin (keyData x C).n} {rd : RL x C b m → Option (List Bool)}
    (H : RdRest b (coreC b hb r pv) pv v rd) (s : Side) :
    jInsF b (coreC b hb r pv v) v rd s = cJ b hb r pv v s := by
  unfold jInsF cJ
  have hl : ∀ w, (decIns ((coreC b hb r pv w).ljn s).toL).getD [] =
      (cBase b pv w s).filter fun ins => (params x).hbar < ins.1.lvl := by
    intro w
    have e : ((coreC b hb r pv w).ljn s).toL =
        insListWord ((cBase b pv w s).filter fun ins => (params x).hbar < ins.1.lvl) := toBW_toL _ (cBase_filter_len hb pv w s _)
    rw [e, decIns_word (valid_filter (cBase_valid pv w s) _)]
    rfl
  congr 1
  · rw [jtgt_coreC]; split_ifs
    · exact hl v
    · rfl
  · congr 1
    funext w
    rw [H.2.1 s w]
    split_ifs with hc hj
    · have e : payTask b (m := m) (.junc s w v) (coreC b hb r pv w) = some ((coreC b hb r pv w).ljn s).toL := by
        simp only [payTask]; rw [if_pos (show jtgt (coreC b hb r pv w) w s = some v from hj)]
      rw [e, Option.bind_some]; exact hl w
    · have e : payTask b (m := m) (.junc s w v) (coreC b hb r pv w) = none := by
        simp only [payTask]; rw [if_neg (show ¬ jtgt (coreC b hb r pv w) w s = some v from hj)]
      rw [e]; rfl
    · rfl

end

end PaperII.Batch8.G.BijG
