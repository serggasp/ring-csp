import PaperII.Proofs.Enc8BijGEval
import PaperII.Proofs.Enc8BijGLvl
import PaperII.Proofs.Enc8Paths

/-! `enc:bijection` (Part G): **arrays and the delivery of instructions (soundness).** For task
cores whose received payloads on *base*, *junction* and *array* links are those that the cells send
(`RdRest`), the checks `RestChk` at every task give the array checks (L1)-(L4) of `enc:paths`
(`arrayChecks_of`), and every instruction of a transcript at a position reaches its home and passes
(H) there (`homeOK_of`). -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6
open Enc8CheckProg

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

variable (b) in
/-- The received payloads at `v` on *base*, *junction* and *array* links are those that the cells
send (position values `pv`). -/
def RdRest {m : ℕ} (cr : Fin (keyData x C).n → TaskCore x C) (pv : Fin (M0 (params x) b) → PosV x C)
    (v : Fin (keyData x C).n) (rd : RL x C b m → Option (List Bool)) : Prop :=
  (∀ s q, rd (.base s q) = if baseTask (posOf b q) s = v then payPos s (pv q) else none) ∧
  (∀ s w, rd (.junc s w v) = if (1 ≤ (params x).hbar ∧ v ∈ ball (params x) b (4 ^ (params x).hbar) w) ∧ w ≠ v
    then payTask b (m := m) (.junc s w v) (cr w) else none) ∧
  (∀ s (k : Fin (params x).hbar) w, rd (.arrF s k w v) =
    if v ∈ ball (params x) b (4 ^ ((k : ℕ) + 1)) w ∧ w ≠ v then payTask b (m := m) (.arrF s k w v) (cr w) else none) ∧
  (∀ s (k : Fin ((params x).h - (params x).hbar)) w, rd (.arrS s k w v) =
    if v ∈ ball (params x) b (4 ^ ((params x).hbar + 1 + k)) w ∧ w ≠ v then
      payTask b (m := m) (.arrS s k w v) (cr w) else none)

/-- The array fields of task cores. -/
def arrOf (cr : Fin (keyData x C).n → TaskCore x C) : Arrays (keyData x C) (params x) :=
  ⟨fun s k v => (cr v).af s k, fun v => (cr v).as⟩

lemma hbar_le : (params x).hbar ≤ (params x).h := Nat.div_le_self _ _

lemma pstepL_eq (cr : Fin (keyData x C).n → TaskCore x C) (s : Side) (j : ℕ) (v : Fin (keyData x C).n) :
    pstepL (cr v).sl s j v = pstep (recOf cr) s j v := by
  unfold pstepL pstep
  by_cases h1 : j < (params x).h
  · rw [dif_pos h1, dif_pos h1]
    have e := mem_Vr_InV cr v (j := j) h1.le
    by_cases h2 : InV (cr v).sl j
    · rw [if_pos h2, if_pos (e.2 h2)]; rfl
    · rw [if_neg h2, if_neg (fun h => h2 (e.1 h))]
  · rw [dif_neg h1, dif_neg h1]

/-! ### Validity of the lists -/

lemma valid_flatMap {α : Type*} (l : List α) (f : α → Option (List Bool)) :
    ∀ ins ∈ l.flatMap (fun a => ((f a).bind decIns).getD []), InsValid ins := by
  intro ins hins
  obtain ⟨a, -, ha⟩ := List.mem_flatMap.1 hins
  cases h : (f a).bind decIns with
  | none => rw [h] at ha; simp at ha
  | some l' =>
    rw [h] at ha
    obtain ⟨w, -, hw⟩ := Option.bind_eq_some_iff.1 h
    exact (decIns_spec hw).1 ins ha

lemma valid_getD (w : List Bool) : ∀ ins ∈ (decIns w).getD [], InsValid ins := by
  intro ins hins
  cases h : decIns w with
  | none => rw [h] at hins; simp at hins
  | some l => rw [h] at hins; exact (decIns_spec h).1 ins hins

lemma valid_filter {l : List InsC} (h : ∀ ins ∈ l, InsValid ins) (p : InsC → Bool) :
    ∀ ins ∈ l.filter p, InsValid ins := fun ins hi => h ins (List.mem_of_mem_filter hi)

/-! ### Array payloads -/

variable {m : ℕ} {cr : Fin (keyData x C).n → TaskCore x C} {pv : Fin (M0 (params x) b) → PosV x C}

lemma rd_arrF {v : Fin (keyData x C).n} {rd : RL x C b m → Option (List Bool)} (H : RdRest b cr pv v rd)
    {s : Side} {k : Fin (params x).hbar} {w : Fin (keyData x C).n} (hb : v ∈ ball (params x) b (4 ^ ((k : ℕ) + 1)) w)
    (hne : w ≠ v) (ha : (cr w).af s k = some v) :
    rd (.arrF s k w v) = some ((if h : (k : ℕ) + 1 < (params x).hbar then
      tCode b (4 ^ ((k : ℕ) + 2)) w ((cr w).af s ⟨k + 1, h⟩) else []) ++ ((cr w).lf s k).toL) := by
  rw [H.2.2.1 s k w, if_pos ⟨hb, hne⟩]
  simp only [payTask, ha, if_true]

lemma rd_arrS {v : Fin (keyData x C).n} {rd : RL x C b m → Option (List Bool)} (H : RdRest b cr pv v rd)
    {s : Side} {k : Fin ((params x).h - (params x).hbar)} {w : Fin (keyData x C).n}
    (hb : v ∈ ball (params x) b (4 ^ ((params x).hbar + 1 + k)) w) (hne : w ≠ v)
    {g : Side → Fin ((params x).h - (params x).hbar) → Option (Fin (keyData x C).n)}
    (hg : (cr w).as = some g) (ha : g s k = some v) :
    rd (.arrS s k w v) = some ((if h : (k : ℕ) + 1 < (params x).h - (params x).hbar then
      tCode b (4 ^ ((params x).hbar + 2 + k)) w (g s ⟨k + 1, h⟩) else []) ++ ((cr w).ls s k).toL) := by
  rw [H.2.2.2 s k w, if_pos ⟨hb, hne⟩]
  simp only [payTask, hg, ha, if_true]

lemma rd_junc {v : Fin (keyData x C).n} {rd : RL x C b m → Option (List Bool)} (H : RdRest b cr pv v rd)
    {s : Side} {w : Fin (keyData x C).n} (h1 : 1 ≤ (params x).hbar)
    (hb : v ∈ ball (params x) b (4 ^ (params x).hbar) w) (hne : w ≠ v) (hj : jtgt (cr w) w s = some v) :
    rd (.junc s w v) = some ((cr w).ljn s).toL := by
  rw [H.2.1 s w, if_pos ⟨⟨h1, hb⟩, hne⟩]
  simp only [payTask, hj, if_true]

/-- The lists at a task are words of valid instructions (by (L5)). -/
lemma lists_valid {v : Fin (keyData x C).n} {rd : RL x C b m → Option (List Bool)}
    (hr : RestChk b m v (cr v) rd) :
    (∀ s k, ∃ l, (∀ ins ∈ l, InsValid ins) ∧ ((cr v).lf s k).toL = insListWord l) ∧
    (∀ s, ∃ l, (∀ ins ∈ l, InsValid ins) ∧ ((cr v).ljn s).toL = insListWord l) ∧
    (∀ s k, ∃ l, (∀ ins ∈ l, InsValid ins) ∧ ((cr v).ls s k).toL = insListWord l) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, l5a, l5b, l5c, -⟩ := hr
  refine ⟨fun s k => ⟨_, valid_filter (valid_flatMap _ _) _, l5a s k⟩,
    fun s => ⟨_, valid_filter (valid_flatMap _ _) _, l5b s⟩,
    fun s k => ⟨_, valid_filter ?_ _, l5c s k⟩⟩
  intro ins hins
  simp only [List.mem_append] at hins
  rcases hins with hins | hins
  · split_ifs at hins
    · exact valid_getD _ ins hins
    · simp at hins
  · exact valid_flatMap _ _ ins hins

/-! ### The array checks -/

/-- **The checks `RestChk` at every task give the array checks (L1)-(L4).** -/
theorem arrayChecks_of (rdv : Fin (keyData x C).n → RL x C b m → Option (List Bool))
    (H : ∀ v, RdRest b cr pv v (rdv v)) (hrest : ∀ v, RestChk b m v (cr v) (rdv v)) :
    ArrayChecks (recOf cr) (arrOf cr) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s v h0
    rw [← pstepL_eq]
    exact (hrest v).2.2.1 s h0
  · intro v g hg s h0
    rw [← pstepL_eq]
    exact (hrest v).2.2.2.1 g hg s h0
  · intro s v k hk h
    exact (hrest v).2.2.2.2.1 s k hk h
  · intro v g hg s k hk h
    exact (hrest v).2.2.2.2.2.1 g hg s k hk h
  · intro s v k hk y h
    change (cr v).af s ⟨k, by omega⟩ = some y at h
    change (cr v).af s ⟨k + 1, hk⟩ = pstep (recOf cr) s (k + 1) y
    by_cases hy : y = v
    · subst hy
      rw [← pstepL_eq]
      exact (hrest y).2.2.2.2.2.2.1 s k hk h
    · have hb := (hrest v).1 s ⟨k, by omega⟩ y h
      have hpl := rd_arrF (H y) (k := ⟨k, by omega⟩) hb (fun e => hy e.symm) h
      obtain ⟨ol, hol, h1, -⟩ := (hrest y).2.2.2.2.2.2.2.2.1 s ⟨k, by omega⟩ v _ hpl
      obtain ⟨l, hl, hle⟩ := (lists_valid (hrest v)).1 s ⟨k, by omega⟩
      simp only [dif_pos hk] at hol
      rw [hle] at hol
      have hin : InBall b (4 ^ (k + 2)) v ((cr v).af s ⟨k + 1, hk⟩) := fun z hz =>
        (hrest v).1 s ⟨k + 1, hk⟩ z hz
      obtain ⟨o', ho', ho'e⟩ := decArr_word b true hin hl
      simp only [if_true] at ho'
      have hdec : decide ((k : ℕ) + 1 < (params x).hbar) = true := decide_eq_true hk
      rw [hdec] at hol
      rw [hol] at ho'
      cases ho'
      rw [← pstepL_eq, ← h1 hk]
      exact (ho'e rfl).symm
  · intro v g hg s k hk y h
    by_cases hy : y = v
    · subst hy
      rw [← pstepL_eq]
      exact (hrest y).2.2.2.2.2.2.2.1 g hg s k hk h
    · have hb := (hrest v).2.1 g hg s ⟨k, by omega⟩ y h
      have hpl := rd_arrS (H y) (k := ⟨k, by omega⟩) hb (fun e => hy e.symm) hg h
      obtain ⟨ol, hol, h1, -⟩ := (hrest y).2.2.2.2.2.2.2.2.2.1 s ⟨k, by omega⟩ v _ hpl
      obtain ⟨l, hl, hle⟩ := (lists_valid (hrest v)).2.2 s ⟨k, by omega⟩
      simp only [dif_pos hk] at hol
      rw [hle] at hol
      have hin : InBall b (4 ^ ((params x).hbar + 2 + k)) v (g s ⟨k + 1, hk⟩) := fun z hz => by
        have := (hrest v).2.1 g hg s ⟨k + 1, hk⟩ z hz
        have e : (params x).hbar + 1 + ((k : ℕ) + 1) = (params x).hbar + 2 + k := by omega
        simpa only [Fin.val_mk, e] using this
      obtain ⟨o', ho', ho'e⟩ := decArr_word b true hin hl
      simp only [if_true] at ho'
      have hdec : decide ((k : ℕ) + 1 < (params x).h - (params x).hbar) = true := decide_eq_true hk
      rw [hdec] at hol
      rw [hol] at ho'
      cases ho'
      rw [← pstepL_eq, ← h1 hk]
      exact (ho'e rfl).symm
  · intro v
    rw [mem_Vr_InV cr v hbar_le]
    exact (hrest v).2.2.2.2.2.2.2.2.2.2.1

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.arrayChecks_of
#print axioms PaperII.Batch8.G.BijG.lists_valid
