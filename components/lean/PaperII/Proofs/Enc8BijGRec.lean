import PaperII.Proofs.Enc8BijGDec
import PaperII.Proofs.Enc8CheckProg

/-! `enc:bijection` (Part G): **the record checks of the task cells read locally are the direct
checks.** The checks of a task cell common to both systems (`CoreChk`) split into the record part
(pointer domains, (D1)-(D7) read on the slots of the cell and the received *record* payloads) and the
rest (arrays, lists, (H)). For task cores `cr` whose received record payloads are those that the
cores send (`RdRec`), the record parts hold at every task exactly if the record read off the cores
lies in `𝓡_𝔟` (`rec_iff`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6
open Enc8CheckProg

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

/-! ### Splitting the checks of a task cell -/

variable (b) in
/-- The record part of `CoreChk`: pointer domains, (D1)-(D7). -/
def RecChk (m : ℕ) (v : Fin (keyData x C).n) (core : TaskCore x C)
    (rd : RL x C b m → Option (List Bool)) : Prop :=
  let sl := core.sl
  (∀ i : Fin (params x).h,
    (∀ w, (sl i).own = some w → w ∈ ball (params x) b (4 ^ (i : ℕ)) v) ∧ (sl i).lst ⊆ ball (params x) b (4 ^ (i : ℕ)) v ∧
    (sl i).lst.card ≤ (params x).t i ∧ (∀ y, (sl i).thr = some y → y ∈ ball (params x) b (2 * 4 ^ (i : ℕ)) v) ∧
    (∀ y, (sl i).wit = some y → y ∈ ball (params x) b (4 ^ (i : ℕ)) v) ∧
    (∀ w y, (sl i).cpL w = some y → y ∈ ball (params x) b (2 * 4 ^ (i : ℕ)) v) ∧
    (∀ y, (sl i).cpW = some y → y ∈ ball (params x) b (2 * 4 ^ (i : ℕ)) v) ∧
    (∀ w, w ∉ (sl i).lst → (sl i).cpL w = none) ∧ ((sl i).wit = none → (sl i).cpW = none) ∧
    (v ∈ (sl i).lst → (sl i).cpL v = (sl i).own) ∧ ((sl i).wit = some v → (sl i).cpW = (sl i).own)) ∧
  (∀ i : Fin (params x).h, ((sl i).sel = true → (params x).t i < (univ.filter fun w : Fin (keyData x C).n =>
      (w ≠ v ∧ (rd (.notice i w v)).isSome) ∨ (w = v ∧ (sl i).own = some v)).card) ∧
    (∀ w, (rd (.notice i w v)).isSome → (sl i).sel = true) ∧ ((sl i).own = some v → (sl i).sel = true)) ∧
  (∀ i : Fin (params x).h, ((sl i).sel = true → (sl i).lst = ∅) ∧ (sl i).thr.isSome = (sl i).wit.isSome ∧
    ((sl i).sel = true → (sl i).thr = none) ∧ (∀ y, (sl i).wit = some y → y ∉ (sl i).lst) ∧
    ((sl i).wit.isSome → (sl i).cpW = (sl i).thr)) ∧
  (∀ (i : Fin (params x).h) u pl, rd (.copyL i u v) = some pl → dec1 b (3 * 4 ^ (i : ℕ)) u pl = some (sl i).own) ∧
  (∀ (i : Fin (params x).h) u pl, rd (.copyW i u v) = some pl → dec1 b (3 * 4 ^ (i : ℕ)) u pl = some (sl i).own) ∧
  (∀ i : Fin (params x).h, ((sl i).ctO.isSome ↔ (sl i).own.isSome) ∧ (∀ w, ((sl i).ctL w).isSome ↔ w ∈ (sl i).lst) ∧
    ((sl i).ctW.isSome ↔ (sl i).wit.isSome)) ∧
  (∀ (i : Fin (params x).h) kd ce q, claimOf sl v i kd = some (ce, q) →
    (∀ j < (i : ℕ), (certAt ce q j).1 ∈ ball (params x) b (2 * 4 ^ j) (certAt ce q (j + 1)).1 ∧
      (certAt ce q j).2 ∈ ball (params x) b (4 ^ j) (certAt ce q (j + 1)).2 ∧
      (certAt ce q j).1 ∈ ball (params x) b (3 * 4 ^ (i : ℕ)) v ∧ (certAt ce q j).2 ∈ ball (params x) b (3 * 4 ^ (i : ℕ)) v) ∧
    namedOrigin ce q ∈ G0 (params x) b ∧
    ∀ j : Fin (params x).h, (j : ℕ) < i →
      ((certAt ce q j).1 = v → xPart (sl j) v (certAt ce q j).2 (certAt ce q (j + 1)).1
        (certAt ce q (j + 1)).2) ∧
      ((certAt ce q j).2 = v → yPart (sl j) (certAt ce q (j + 1)).2)) ∧
  (∀ (i : Fin (params x).h) kd u (j : Fin (params x).h) role pl, rd (.cert i kd u j role v) = some pl →
    ∃ q4, dec4 b (3 * 4 ^ (i : ℕ)) u pl = some q4 ∧
      if role then q4.2.1 = v ∧ yPart (sl j) q4.2.2.2
      else q4.1 = v ∧ xPart (sl j) v q4.2.1 q4.2.2.1 q4.2.2.2) ∧
  (InV sl (params x).h ↔ v ∈ Vh b) ∧
  (∀ i : Fin (params x).h, ¬ InV sl i → sl i = Slot.fixed (keyData x C).n i)

variable (b) in
/-- The rest of `CoreChk`: entry domains, (L1)-(L5), (H). -/
def RestChk (m : ℕ) (v : Fin (keyData x C).n) (core : TaskCore x C)
    (rd : RL x C b m → Option (List Bool)) : Prop :=
  let sl := core.sl
  let baseIns : Side → List InsC := fun s =>
    (List.finRange (M0 (params x) b)).flatMap fun q => ((rd (.base s q)).bind decIns).getD []
  let jIns : Side → List InsC := fun s =>
    (if jtgt core v s = some v then (decIns (core.ljn s).toL).getD [] else []) ++
      (List.finRange (keyData x C).n).flatMap fun w => ((rd (.junc s w v)).bind decIns).getD []
  (∀ s k y, core.af s k = some y → y ∈ ball (params x) b (4 ^ ((k : ℕ) + 1)) v) ∧
  (∀ g, core.as = some g → ∀ s k y, g s k = some y → y ∈ ball (params x) b (4 ^ ((params x).hbar + 1 + k)) v) ∧
  (∀ s (h0 : 0 < (params x).hbar), core.af s ⟨0, h0⟩ = pstepL sl s 0 v) ∧
  (∀ g, core.as = some g → ∀ s (h0 : 0 < (params x).h - (params x).hbar), g s ⟨0, h0⟩ = pstepL sl s (params x).hbar v) ∧
  (∀ s (k : ℕ) (hk : k + 1 < (params x).hbar), core.af s ⟨k, by omega⟩ = none → core.af s ⟨k + 1, hk⟩ = none) ∧
  (∀ g, core.as = some g → ∀ s (k : ℕ) (hk : k + 1 < (params x).h - (params x).hbar),
    g s ⟨k, by omega⟩ = none → g s ⟨k + 1, hk⟩ = none) ∧
  (∀ s (k : ℕ) (hk : k + 1 < (params x).hbar), core.af s ⟨k, by omega⟩ = some v →
    core.af s ⟨k + 1, hk⟩ = pstepL sl s (k + 1) v) ∧
  (∀ g, core.as = some g → ∀ s (k : ℕ) (hk : k + 1 < (params x).h - (params x).hbar),
    g s ⟨k, by omega⟩ = some v → g s ⟨k + 1, hk⟩ = pstepL sl s ((params x).hbar + 1 + k) v) ∧
  (∀ s (k : Fin (params x).hbar) w pl, rd (.arrF s k w v) = some pl →
    ∃ ol, decArr b (4 ^ ((k : ℕ) + 2)) w (decide ((k : ℕ) + 1 < (params x).hbar)) pl = some ol ∧
      ((k : ℕ) + 1 < (params x).hbar → ol.1 = pstepL sl s ((k : ℕ) + 1) v) ∧ ∀ ins ∈ ol.2, HomeOK b sl v ins) ∧
  (∀ s (k : Fin ((params x).h - (params x).hbar)) w pl, rd (.arrS s k w v) = some pl →
    ∃ ol, decArr b (4 ^ ((params x).hbar + 2 + k)) w (decide ((k : ℕ) + 1 < (params x).h - (params x).hbar)) pl = some ol ∧
      ((k : ℕ) + 1 < (params x).h - (params x).hbar → ol.1 = pstepL sl s ((params x).hbar + 1 + k) v) ∧ ∀ ins ∈ ol.2, HomeOK b sl v ins) ∧
  (core.as.isSome ↔ InV sl (params x).hbar) ∧
  (∀ s k, (core.lf s k).toL = insListWord ((baseIns s).filter fun ins => ins.1.lvl = (k : ℕ) + 1)) ∧
  (∀ s, (core.ljn s).toL = insListWord ((baseIns s).filter fun ins => (params x).hbar < ins.1.lvl)) ∧
  (∀ s k, (core.ls s k).toL = insListWord ((jIns s).filter fun ins => ins.1.lvl = (params x).hbar + 1 + k)) ∧
  (∀ s k, (core.lf s k).toL ≠ [] → (core.af s k).isSome) ∧
  (∀ s, (core.ljn s).toL ≠ [] → (jtgt core v s).isSome) ∧
  (∀ s k, (core.ls s k).toL ≠ [] → ∃ g, core.as = some g ∧ (g s k).isSome) ∧
  (∀ s, ∀ ins ∈ baseIns s, ins.1.lvl = 0 → HomeOK b sl v ins) ∧
  (∀ s k, core.af s k = some v → ∀ ins ∈ (decIns (core.lf s k).toL).getD [], HomeOK b sl v ins) ∧
  (∀ g, core.as = some g → ∀ s k, g s k = some v →
    ∀ ins ∈ (decIns (core.ls s k).toL).getD [], HomeOK b sl v ins)

/-- **`CoreChk` is the record part and the rest.** -/
theorem coreChk_iff (m : ℕ) (v : Fin (keyData x C).n) (core : TaskCore x C)
    (rd : RL x C b m → Option (List Bool)) :
    CoreChk b m v core rd ↔ RecChk b m v core rd ∧ RestChk b m v core rd := by
  simp only [CoreChk, RecChk, RestChk, and_assoc]

/-! ### Records read off task cores -/

/-- The record of the task cores. -/
def recOf (cr : Fin (keyData x C).n → TaskCore x C) : ORec (keyData x C) (params x) :=
  fun i v => (cr v).sl i

variable (b) in
/-- The received record payloads at `v` are those that the cores send on the potential links. -/
def RdRec {m : ℕ} (cr : Fin (keyData x C).n → TaskCore x C) (v : Fin (keyData x C).n)
    (rd : RL x C b m → Option (List Bool)) : Prop :=
  (∀ (i : Fin (params x).h) w, rd (.notice i w v) =
    if v ∈ ball (params x) b (4 ^ (i : ℕ)) w ∧ w ≠ v then payTask b (m := m) (.notice i w v) (cr w) else none) ∧
  (∀ (i : Fin (params x).h) u, rd (.copyL i u v) =
    if v ∈ ball (params x) b (4 ^ (i : ℕ)) u ∧ u ≠ v then payTask b (m := m) (.copyL i u v) (cr u) else none) ∧
  (∀ (i : Fin (params x).h) u, rd (.copyW i u v) =
    if v ∈ ball (params x) b (4 ^ (i : ℕ)) u ∧ u ≠ v then payTask b (m := m) (.copyW i u v) (cr u) else none) ∧
  (∀ (i : Fin (params x).h) kd u j role, rd (.cert i kd u j role v) =
    if ((j : ℕ) < i ∧ v ∈ ball (params x) b (3 * 4 ^ (i : ℕ)) u ∧
        ∀ w, kd = some (some w) → w ∈ ball (params x) b (4 ^ (i : ℕ)) u) ∧ u ≠ v
    then payTask b (m := m) (.cert i kd u j role v) (cr u) else none)

/-! ### Levels, generation steps, claims -/

section Lemmas

variable {K : KeyData} {P : GParams}

lemma mem_Vr_iff (r : ORec K P) (u : Fin K.n) :
    ∀ j ≤ P.h, (u ∈ Vr r j ↔ ∀ j' (h : j' < P.h), j' < j → (r ⟨j', h⟩ u).sel = true)
  | 0, _ => by simp [Vr]
  | j + 1, hj => by
    have ih := mem_Vr_iff r u j (by omega)
    have hj' : j < P.h := by omega
    simp only [Vr, dif_pos hj', Finset.mem_filter, ih]
    constructor
    · rintro ⟨h1, h2⟩ j' hj'' hlt
      rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h | rfl
      · exact h1 j' hj'' h
      · exact h2
    · intro h
      exact ⟨fun j' hj'' hlt => h j' hj'' (by omega), h j hj' (by omega)⟩

end Lemmas

lemma mem_Vr_InV (cr : Fin (keyData x C).n → TaskCore x C) (u : Fin (keyData x C).n) {j : ℕ}
    (hj : j ≤ (params x).h) : u ∈ Vr (recOf cr) j ↔ InV (cr u).sl j :=
  mem_Vr_iff (recOf cr) u j hj

/-- A generation step is the part read at the home of `x_j` and the part read at the home of
`y_j`. -/
lemma genStep_parts {K : KeyData} {P : GParams} (r : ORec K P) {j : ℕ} (hj : j < P.h)
    (xj yj x' y' : Fin K.n) :
    genStep r j (xj, yj) = some (x', y') ↔
      (if (r ⟨j, hj⟩ xj).sel = true then x' = xj ∧ y' ≠ xj
        else yj ∉ (r ⟨j, hj⟩ xj).lst ∧ (r ⟨j, hj⟩ xj).thr = some x' ∧ x' ≠ y') ∧
      (r ⟨j, hj⟩ yj).own = some y' := by
  rw [Enc8ScanCommon.genStep_iff r hj]
  cases hs : (r ⟨j, hj⟩ xj).sel
  · simp only [Bool.false_eq_true, false_and, false_or, true_and, if_false, Prod.mk.injEq]
    constructor
    · rintro ⟨hl, x0, w, ht, ho, hw, rfl, rfl⟩
      exact ⟨⟨hl, ht, fun h => hw h.symm⟩, ho⟩
    · rintro ⟨⟨hl, ht, hne⟩, ho⟩
      exact ⟨hl, x', y', ht, ho, fun h => hne h.symm, rfl, rfl⟩
  · simp only [true_and, if_true, Prod.mk.injEq, Bool.true_eq_false, false_and, or_false]
    constructor
    · rintro ⟨w, ho, hw, rfl, rfl⟩
      exact ⟨⟨rfl, hw⟩, ho⟩
    · rintro ⟨⟨rfl, hne⟩, ho⟩
      exact ⟨y', ho, hne, rfl, rfl⟩

lemma genStep_xyPart (cr : Fin (keyData x C).n → TaskCore x C) (j : Fin (params x).h)
    (xj yj x' y' : Fin (keyData x C).n) :
    genStep (recOf cr) j (xj, yj) = some (x', y') ↔
      xPart ((cr xj).sl j) xj yj x' y' ∧ yPart ((cr yj).sl j) y' := by
  rw [genStep_parts (recOf cr) j.2]
  rfl

/-! ### Claims -/

section Claims

variable {K : KeyData} {P : GParams}

lemma mem_claims (r : ORec K P) (i : Fin P.h) (c : ClaimKind × Fin K.n × (Fin K.n × Fin K.n)) :
    c ∈ claims r i ↔
      (c.1 = .own ∧ (r i c.2.1).own = some c.2.2.1 ∧ c.2.2.2 = c.2.1) ∨
      (c.1 = .list ∧ c.2.2.1 = c.2.1 ∧ c.2.2.2 ∈ (r i c.2.1).lst) ∨
      (c.1 = .wit ∧ c.2.2.1 = c.2.1 ∧ (r i c.2.1).wit = some c.2.2.2) := by
  obtain ⟨k, u, q1, q2⟩ := c
  unfold claims
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ((⟨v, hv⟩ | ⟨v, w, hw, he⟩) | ⟨v, hv⟩)
    · split at hv
      · rename_i w ho
        simp only [Finset.mem_singleton, Prod.mk.injEq] at hv
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hv
        exact Or.inl ⟨rfl, ho, rfl⟩
      · simp at hv
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      exact Or.inr (Or.inl ⟨rfl, rfl, hw⟩)
    · split at hv
      · rename_i y ho
        simp only [Finset.mem_singleton, Prod.mk.injEq] at hv
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hv
        exact Or.inr (Or.inr ⟨rfl, rfl, ho⟩)
      · simp at hv
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · subst h1 h3
      refine Or.inl (Or.inl ⟨q2, ?_⟩)
      split
      · rename_i w ho
        rw [ho] at h2
        cases h2
        simp
      · rename_i ho
        rw [ho] at h2
        cases h2
    · subst h1 h2
      exact Or.inl (Or.inr ⟨q1, q2, h3, rfl⟩)
    · subst h1 h2
      refine Or.inr ⟨q1, ?_⟩
      split
      · rename_i w ho
        rw [ho] at h3
        cases h3
        simp
      · rename_i ho
        rw [ho] at h3
        cases h3

/-- The pairs of a certificate lie near the claimed pair. -/
lemma cert_near {b : ExtBranch K} {i : ℕ} {ce : Cert K.n i} {q : Fin K.n × Fin K.n}
    (hc : ∀ j < i, (certAt ce q j).1 ∈ ball P b (2 * 4 ^ j) (certAt ce q (j + 1)).1 ∧
      (certAt ce q j).2 ∈ ball P b (4 ^ j) (certAt ce q (j + 1)).2) :
    ∀ d j, j + d = i → (certAt ce q j).1 ∈ ball P b (4 ^ i - 4 ^ j) q.1 ∧
      (certAt ce q j).2 ∈ ball P b (4 ^ i - 4 ^ j) q.2
  | 0, j, h => by
    have : j = i := by omega
    subst this
    have e : certAt ce q j = q := by unfold certAt; simp
    rw [e]
    exact ⟨mem_ball_self _ _, mem_ball_self _ _⟩
  | d + 1, j, h => by
    obtain ⟨ih1, ih2⟩ := cert_near hc d (j + 1) (by omega)
    obtain ⟨h1, h2⟩ := hc j (by omega)
    have hp : 4 ^ (j + 1) ≤ 4 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e4 : 4 ^ (j + 1) = 4 * 4 ^ j := by ring
    exact ⟨mem_ball_trans (R1 := 4 ^ i - 4 ^ (j + 1)) (R2 := 2 * 4 ^ j) ih1 h1 (by omega),
      mem_ball_trans (R1 := 4 ^ i - 4 ^ (j + 1)) (R2 := 4 ^ j) ih2 h2 (by omega)⟩

/-- The pairs of a certificate of a claim lie in `Ball_{3·4^i}` of the issuer when the claimed
pair does in `Ball_{4^i}`. -/
lemma cert_in_ball {b : ExtBranch K} {i : ℕ} {ce : Cert K.n i} {q : Fin K.n × Fin K.n} {u : Fin K.n}
    (hc : ∀ j < i, (certAt ce q j).1 ∈ ball P b (2 * 4 ^ j) (certAt ce q (j + 1)).1 ∧
      (certAt ce q j).2 ∈ ball P b (4 ^ j) (certAt ce q (j + 1)).2)
    (hq1 : q.1 ∈ ball P b (4 ^ i) u) (hq2 : q.2 ∈ ball P b (4 ^ i) u) (j : ℕ) (hj : j ≤ i) :
    (certAt ce q j).1 ∈ ball P b (3 * 4 ^ i) u ∧ (certAt ce q j).2 ∈ ball P b (3 * 4 ^ i) u := by
  obtain ⟨h1, h2⟩ := cert_near hc (i - j) j (by omega)
  have hp : 4 ^ j ≤ 4 ^ i := Nat.pow_le_pow_right (by norm_num) hj
  have hR : 4 ^ i + (4 ^ i - 4 ^ j) ≤ 3 * 4 ^ i := by
    generalize 4 ^ i = A at *; generalize 4 ^ j = B at *; omega
  exact ⟨mem_ball_trans hq1 h1 hR, mem_ball_trans hq2 h2 hR⟩

end Claims

/-- The claim kind as the `kd` of a certificate link. -/
def kdOf {n : ℕ} (c : ClaimKind × Fin n × (Fin n × Fin n)) : Option (Option (Fin n)) :=
  match c.1 with
  | .own => none
  | .list => some (some c.2.2.2)
  | .wit => some none

lemma claimOf_of_mem (cr : Fin (keyData x C).n → TaskCore x C) (i : Fin (params x).h)
    {c : ClaimKind × Fin (keyData x C).n × (Fin (keyData x C).n × Fin (keyData x C).n)}
    (hc : c ∈ claims (recOf cr) i) :
    claimOf (cr c.2.1).sl c.2.1 i (kdOf c) = (certSlot (recOf cr) i c).map fun ce => (ce, c.2.2) := by
  obtain ⟨k, u, q1, q2⟩ := c
  rw [mem_claims] at hc
  dsimp only at hc
  unfold recOf at hc ⊢
  rcases hc with ⟨rfl, ho, rfl⟩ | ⟨rfl, rfl, hl⟩ | ⟨rfl, rfl, hw⟩
  · simp only [kdOf, claimOf, certSlot]
    change (match ((cr q2).sl i).own, ((cr q2).sl i).ctO with
      | some w, some ce => some (ce, (w, q2))
      | _, _ => none) = _
    rw [show ((cr q2).sl i).own = some q1 from ho]
    cases ((cr q2).sl i).ctO <;> rfl
  · simp only [kdOf, claimOf, certSlot]
    rw [if_pos hl]
  · simp only [kdOf, claimOf, certSlot]
    change (match ((cr q1).sl i).wit, ((cr q1).sl i).ctW with
      | some y, some ce => some (ce, (q1, y))
      | _, _ => none) = _
    rw [show ((cr q1).sl i).wit = some q2 from hw]
    cases ((cr q1).sl i).ctW <;> rfl

lemma claimOf_some (cr : Fin (keyData x C).n → TaskCore x C) (i : Fin (params x).h)
    (u : Fin (keyData x C).n) (kd : Option (Option (Fin (keyData x C).n))) {ce : Cert (keyData x C).n i}
    {q : Fin (keyData x C).n × Fin (keyData x C).n} (h : claimOf (cr u).sl u i kd = some (ce, q)) :
    ∃ c ∈ claims (recOf cr) i, c.2.1 = u ∧ c.2.2 = q ∧ kdOf c = kd ∧
      certSlot (recOf cr) i c = some ce := by
  rcases kd with _ | _ | w
  · change (match ((cr u).sl i).own, ((cr u).sl i).ctO with
      | some w, some ce => some (ce, (w, u))
      | _, _ => none) = _ at h
    cases ho : ((cr u).sl i).own <;> cases hc : ((cr u).sl i).ctO <;> rw [ho, hc] at h <;>
      simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨(.own, u, (_, u)), ?_, rfl, rfl, rfl, hc⟩
    rw [mem_claims]; exact Or.inl ⟨rfl, ho, rfl⟩
  · change (match ((cr u).sl i).wit, ((cr u).sl i).ctW with
      | some y, some ce => some (ce, (u, y))
      | _, _ => none) = _ at h
    cases ho : ((cr u).sl i).wit <;> cases hc : ((cr u).sl i).ctW <;> rw [ho, hc] at h <;>
      simp only [reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨(.wit, u, (u, _)), ?_, rfl, rfl, rfl, hc⟩
    rw [mem_claims]; exact Or.inr (Or.inr ⟨rfl, rfl, ho⟩)
  · change (if w ∈ ((cr u).sl i).lst then (((cr u).sl i).ctL w).map fun ce => (ce, (u, w))
      else none) = _ at h
    split_ifs at h with hl
    cases hc : ((cr u).sl i).ctL w <;> rw [hc] at h <;>
      simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq,
        Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨(.list, u, (u, w)), ?_, rfl, rfl, rfl, hc⟩
    rw [mem_claims]; exact Or.inr (Or.inl ⟨rfl, rfl, hl⟩)

/-! ### Received record payloads -/

section Received

variable {m : ℕ} {cr : Fin (keyData x C).n → TaskCore x C} {v : Fin (keyData x C).n}
  {rd : RL x C b m → Option (List Bool)}

lemma rd_notice (H : RdRec b cr v rd) (i : Fin (params x).h) (w : Fin (keyData x C).n)
    (hdom : ((cr w).sl i).own = some v → v ∈ ball (params x) b (4 ^ (i : ℕ)) w) :
    (rd (.notice i w v)).isSome ↔ w ≠ v ∧ ((cr w).sl i).own = some v := by
  rw [H.1 i w]
  simp only [payTask]
  constructor
  · intro h
    split_ifs at h with h1 h2
    · exact ⟨h1.2, h2⟩
    · simp at h
    · simp at h
  · rintro ⟨hne, ho⟩
    rw [if_pos ⟨hdom ho, hne⟩, if_pos ho]
    rfl

lemma rd_copyL (H : RdRec b cr v rd) (i : Fin (params x).h) (u : Fin (keyData x C).n)
    (pl : List Bool) :
    rd (.copyL i u v) = some pl ↔ (v ∈ ball (params x) b (4 ^ (i : ℕ)) u ∧ u ≠ v) ∧
      v ∈ ((cr u).sl i).lst ∧ pl = tCode b (3 * 4 ^ (i : ℕ)) u (((cr u).sl i).cpL v) := by
  rw [H.2.1 i u]
  simp only [payTask]
  split_ifs with h1 h2 <;> simp_all [eq_comm]

lemma rd_copyW (H : RdRec b cr v rd) (i : Fin (params x).h) (u : Fin (keyData x C).n)
    (pl : List Bool) :
    rd (.copyW i u v) = some pl ↔ (v ∈ ball (params x) b (4 ^ (i : ℕ)) u ∧ u ≠ v) ∧
      ((cr u).sl i).wit = some v ∧ pl = tCode b (3 * 4 ^ (i : ℕ)) u ((cr u).sl i).cpW := by
  rw [H.2.2.1 i u]
  simp only [payTask]
  split_ifs with h1 h2 <;> simp_all [eq_comm]

lemma rd_cert_some (H : RdRec b cr v rd) {i : Fin (params x).h} {kd} {u : Fin (keyData x C).n}
    {j : Fin (params x).h} {role : Bool} {pl : List Bool} (h : rd (.cert i kd u j role v) = some pl) :
    (((j : ℕ) < i ∧ v ∈ ball (params x) b (3 * 4 ^ (i : ℕ)) u ∧
        ∀ w, kd = some (some w) → w ∈ ball (params x) b (4 ^ (i : ℕ)) u) ∧ u ≠ v) ∧
      ∃ ce q, claimOf (cr u).sl u i kd = some (ce, q) ∧
        (if role then (certAt ce q j).2 else (certAt ce q j).1) = v ∧
        pl = t4Code b (3 * 4 ^ (i : ℕ)) u ((certAt ce q j).1, (certAt ce q j).2,
          (certAt ce q (j + 1)).1, (certAt ce q (j + 1)).2) := by
  rw [H.2.2.2 i kd u j role] at h
  by_cases h1 : ((j : ℕ) < i ∧ v ∈ ball (params x) b (3 * 4 ^ (i : ℕ)) u ∧
        ∀ w, kd = some (some w) → w ∈ ball (params x) b (4 ^ (i : ℕ)) u) ∧ u ≠ v
  · rw [if_pos h1] at h
    refine ⟨h1, ?_⟩
    simp only [payTask] at h
    cases hc : claimOf (cr u).sl u i kd with
    | none => rw [hc] at h; simp at h
    | some p =>
      obtain ⟨ce, q⟩ := p
      rw [hc] at h
      dsimp only at h
      by_cases h2 : (j : ℕ) < i ∧ (if role then (certAt ce q j).2 else (certAt ce q j).1) = v
      · rw [if_pos h2] at h
        exact ⟨ce, q, rfl, h2.2, (Option.some.inj h).symm⟩
      · rw [if_neg h2] at h; simp at h
  · rw [if_neg h1] at h; simp at h

lemma rd_cert_of (H : RdRec b cr v rd) {i : Fin (params x).h} {kd} {u : Fin (keyData x C).n}
    {j : Fin (params x).h} {role : Bool}
    (h1 : ((j : ℕ) < i ∧ v ∈ ball (params x) b (3 * 4 ^ (i : ℕ)) u ∧
        ∀ w, kd = some (some w) → w ∈ ball (params x) b (4 ^ (i : ℕ)) u) ∧ u ≠ v)
    {ce : Cert (keyData x C).n i} {q : Fin (keyData x C).n × Fin (keyData x C).n}
    (hc : claimOf (cr u).sl u i kd = some (ce, q))
    (hr : (if role then (certAt ce q j).2 else (certAt ce q j).1) = v) :
    rd (.cert i kd u j role v) = some (t4Code b (3 * 4 ^ (i : ℕ)) u ((certAt ce q j).1,
      (certAt ce q j).2, (certAt ce q (j + 1)).1, (certAt ce q (j + 1)).2)) := by
  rw [H.2.2.2 i kd u j role, if_pos h1]
  simp only [payTask]
  rw [hc]
  dsimp only
  rw [if_pos ⟨h1.1.1, hr⟩]

end Received

/-! ### From `𝓡_𝔟` to the local record checks -/

lemma claim_near {r : ORec (keyData x C) (params x)} (hD : InDom b r) {i : Fin (params x).h}
    {c : ClaimKind × Fin (keyData x C).n × (Fin (keyData x C).n × Fin (keyData x C).n)}
    (hc : c ∈ claims r i) :
    c.2.2.1 ∈ ball (params x) b (4 ^ (i : ℕ)) c.2.1 ∧ c.2.2.2 ∈ ball (params x) b (4 ^ (i : ℕ)) c.2.1 := by
  rw [mem_claims] at hc
  rcases hc with ⟨-, ho, h⟩ | ⟨-, h, hl⟩ | ⟨-, h, hw⟩
  · rw [h]; exact ⟨(hD i _).1 _ ho, mem_ball_self _ _⟩
  · rw [h]; exact ⟨mem_ball_self _ _, (hD i _).2.1 hl⟩
  · rw [h]; exact ⟨mem_ball_self _ _, (hD i _).2.2.2.2.1 _ hw⟩

lemma certAt_eta {n i : ℕ} (c : Cert n i) (q : Fin n × Fin n) (j : ℕ) :
    certAt c q j = ((certAt c q j).1, (certAt c q j).2) := rfl

/-- A generation step of a certificate, as the two parts. -/
lemma cert_parts (cr : Fin (keyData x C).n → TaskCore x C) {i : ℕ} {ce : Cert (keyData x C).n i}
    {q : Fin (keyData x C).n × Fin (keyData x C).n} (j : Fin (params x).h)
    (hg : genStep (recOf cr) j (certAt ce q j) = some (certAt ce q (j + 1))) :
    xPart ((cr (certAt ce q j).1).sl j) (certAt ce q j).1 (certAt ce q j).2 (certAt ce q (j + 1)).1
        (certAt ce q (j + 1)).2 ∧ yPart ((cr (certAt ce q j).2).sl j) (certAt ce q (j + 1)).2 := by
  rw [certAt_eta ce q j, certAt_eta ce q (j + 1)] at hg
  exact (genStep_xyPart cr j _ _ _ _).1 hg

/-- **The local record checks hold on the cores of a record of `𝓡_𝔟`.** -/
theorem recChk_of_recs {m : ℕ} (cr : Fin (keyData x C).n → TaskCore x C)
    (rdv : Fin (keyData x C).n → RL x C b m → Option (List Bool)) (H : ∀ v, RdRec b cr v (rdv v))
    (hr : recOf cr ∈ recs (P := params x) b) (v : Fin (keyData x C).n) :
    RecChk b m v (cr v) (rdv v) := by
  have hr' := hr
  unfold recs at hr'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr'
  obtain ⟨hI, hD, hV⟩ := hr'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hI i v
    obtain ⟨-, -, -, -, -, -, -, d4a, d4b, -⟩ := hD i v
    refine ⟨a1, a2, a3, a4, a5, a6, a7, fun w hw => (d4a w).trans (if_neg hw), fun hw => ?_,
      fun hv => (d4a v).trans (if_pos hv), fun hw => ?_⟩
    · exact d4b.trans (by simp only [recOf] at hw ⊢; rw [hw]; rfl)
    · exact d4b.trans (by simp only [recOf] at hw ⊢; rw [hw]; rfl)
  · intro i
    refine ⟨fun hs => ?_, fun w hw => ?_, fun ho => (hD i v).2.1 v ho⟩
    · have hc := (hD i v).1 hs
      convert hc using 2
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [rd_notice (H v) i w (fun ho => (hI i w).1 v ho)]
      by_cases hw : w = v
      · subst hw; simp [recOf]
      · simp [hw, recOf]
    · have := ((rd_notice (H v) i w (fun ho => (hI i w).1 v ho)).1 hw).2
      exact (hD i w).2.1 v this
  · intro i
    obtain ⟨-, -, d2, d3a, d3b, d3c, d3d, -⟩ := hD i v
    exact ⟨d2, d3a, d3b, d3c, d3d⟩
  · intro i u pl hpl
    obtain ⟨-, hl, rfl⟩ := (rd_copyL (H v) i u pl).1 hpl
    have e : ((cr u).sl i).cpL v = ((cr v).sl i).own := ((hD i u).2.2.2.2.2.2.2.1 v).trans (if_pos hl)
    rw [← e]
    exact dec1_tCode b (fun y hy => mem_ball_mono ((hI i u).2.2.2.2.2.1 v y hy) (by omega))
  · intro i u pl hpl
    obtain ⟨-, hw, rfl⟩ := (rd_copyW (H v) i u pl).1 hpl
    have e : ((cr u).sl i).cpW = ((cr v).sl i).own := by
      have := (hD i u).2.2.2.2.2.2.2.2.1
      simp only [recOf] at this
      rw [this, hw]; rfl
    rw [← e]
    exact dec1_tCode b (fun y hy => mem_ball_mono ((hI i u).2.2.2.2.2.2 y hy) (by omega))
  · intro i
    obtain ⟨-, -, -, -, -, -, -, -, -, d5a, d5b, d5c, d5d, -⟩ := hD i v
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun w => ⟨d5c w, fun hw => ?_⟩, ⟨d5d, fun h => ?_⟩⟩
    · obtain ⟨c, hc, hk, hu⟩ := d5b h
      rw [mem_claims] at hc
      rcases hc with ⟨-, ho, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
      · rw [hu] at ho; exact Option.isSome_iff_exists.2 ⟨_, ho⟩
      · rw [hk] at h1; cases h1
      · rw [hk] at h1; cases h1
    · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h
      obtain ⟨ce, hs, -⟩ := d5a (.own, v, (w, v)) ((mem_claims _ _ _).2 (Or.inl ⟨rfl, hw, rfl⟩)) rfl
      exact Option.isSome_iff_exists.2 ⟨ce, hs⟩
    · obtain ⟨ce, hs, -⟩ := d5a (.list, v, (v, w)) ((mem_claims _ _ _).2 (Or.inr (Or.inl ⟨rfl, rfl, hw⟩))) rfl
      exact Option.isSome_iff_exists.2 ⟨ce, hs⟩
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h
      obtain ⟨ce, hs, -⟩ := d5a (.wit, v, (v, y)) ((mem_claims _ _ _).2 (Or.inr (Or.inr ⟨rfl, rfl, hy⟩))) rfl
      exact Option.isSome_iff_exists.2 ⟨ce, hs⟩
  · intro i kd ce q hc
    obtain ⟨c, hcm, hu, hq, -, hs⟩ := claimOf_some cr i v kd hc
    obtain ⟨ce', hs', hidx, horig, hgen⟩ := (hD i v).2.2.2.2.2.2.2.2.2.1 c hcm hu
    rw [hs] at hs'
    cases hs'
    subst hq
    have near := claim_near hI hcm
    rw [hu] at near
    refine ⟨fun j hj => ⟨(hidx j hj).1, (hidx j hj).2, (cert_in_ball hidx near.1 near.2 j hj.le).1,
      (cert_in_ball hidx near.1 near.2 j hj.le).2⟩, horig, fun j hj => ?_⟩
    obtain ⟨hx, hy⟩ := cert_parts cr j (hgen j hj)
    exact ⟨fun h => by rw [h] at hx; exact hx, fun h => by rw [h] at hy; exact hy⟩
  · intro i kd u j role pl hpl
    obtain ⟨⟨⟨hj, -, -⟩, -⟩, ce, q, hc, hrole, rfl⟩ := rd_cert_some (H v) hpl
    obtain ⟨c, hcm, hu, hq, -, hs⟩ := claimOf_some cr i u kd hc
    obtain ⟨ce', hs', hidx, -, hgen⟩ := (hD i u).2.2.2.2.2.2.2.2.2.1 c hcm hu
    rw [hs] at hs'
    cases hs'
    subst hq
    have near := claim_near hI hcm
    rw [hu] at near
    have b1 := cert_in_ball hidx near.1 near.2 j hj.le
    have b2 := cert_in_ball hidx near.1 near.2 (j + 1) hj
    refine ⟨_, dec4_t4Code b b1.1 b1.2 b2.1 b2.2, ?_⟩
    obtain ⟨hx, hy⟩ := cert_parts cr j (hgen j hj)
    cases role
    · simp only [Bool.false_eq_true, if_false] at hrole ⊢
      rw [hrole] at hx
      exact ⟨hrole, hx⟩
    · simp only [if_true] at hrole ⊢
      rw [hrole] at hy
      exact ⟨hrole, hy⟩
  · rw [← mem_Vr_InV cr v le_rfl, hV]
  · intro i hn
    exact (hD i v).2.2.2.2.2.2.2.2.2.2.2.2.2 (fun hm => hn ((mem_Vr_InV cr v i.2.le).1 hm))

/-! ### From the local record checks to `𝓡_𝔟` -/

lemma certAt_self {n i : ℕ} (c : Cert n i) (q : Fin n × Fin n) : certAt c q i = q := by
  unfold certAt; simp

/-- **The cores whose local record checks hold carry a record of `𝓡_𝔟`.** -/
theorem recs_of_recChk {m : ℕ} (cr : Fin (keyData x C).n → TaskCore x C)
    (rdv : Fin (keyData x C).n → RL x C b m → Option (List Bool)) (H : ∀ v, RdRec b cr v (rdv v))
    (hc : ∀ v, RecChk b m v (cr v) (rdv v)) : recOf cr ∈ recs (P := params x) b := by
  have hI : InDom b (recOf cr) := by
    intro i u
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, -⟩ := (hc u).1 i
    exact ⟨a1, a2, a3, a4, a5, a6, a7⟩
  unfold recs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨hI, ?_, ?_⟩
  swap
  · ext v
    rw [mem_Vr_InV cr v le_rfl]
    exact (hc v).2.2.2.2.2.2.2.2.1
  intro i u
  obtain ⟨hcard, -, hself⟩ := (hc u).2.1 i
  obtain ⟨d2, d3a, d3b, d3c, d3d⟩ := (hc u).2.2.1 i
  obtain ⟨-, -, -, -, -, -, -, n8, n9, n10, n11⟩ := (hc u).1 i
  obtain ⟨sO, sL, sW⟩ := (hc u).2.2.2.2.2.1 i
  -- the certificate of a claim issued at `u`
  have hcert : ∀ c ∈ claims (recOf cr) i, c.2.1 = u →
      ∃ ce, certSlot (recOf cr) i c = some ce ∧ CertOK b (recOf cr) i ce c.2.2 := by
    intro c hcm hu
    have hsome : (certSlot (recOf cr) i c).isSome := by
      have hcm' := hcm
      rw [mem_claims] at hcm'
      obtain ⟨k, u', q1, q2⟩ := c
      dsimp only at hu hcm' ⊢
      subst hu
      rcases hcm' with ⟨rfl, ho, -⟩ | ⟨rfl, -, hl⟩ | ⟨rfl, -, hw⟩
      · exact sO.2 (Option.isSome_iff_exists.2 ⟨_, ho⟩)
      · exact (sL q2).2 hl
      · exact sW.2 (Option.isSome_iff_exists.2 ⟨_, hw⟩)
    obtain ⟨ce, hs⟩ := Option.isSome_iff_exists.1 hsome
    have hcl := claimOf_of_mem cr i hcm
    rw [hs, hu] at hcl
    obtain ⟨hidx, horig, hparts⟩ := (hc u).2.2.2.2.2.2.1 i (kdOf c) ce c.2.2 hcl
    have near := claim_near hI hcm
    rw [hu] at near
    have hb : ∀ j ≤ (i : ℕ), (certAt ce c.2.2 j).1 ∈ ball (params x) b (3 * 4 ^ (i : ℕ)) u ∧
        (certAt ce c.2.2 j).2 ∈ ball (params x) b (3 * 4 ^ (i : ℕ)) u := by
      intro j hj
      rcases Nat.lt_or_ge j i with hj' | hj'
      · exact ⟨(hidx j hj').2.2.1, (hidx j hj').2.2.2⟩
      · have : j = i := by omega
        subst this
        rw [certAt_self]
        exact ⟨mem_ball_mono near.1 (by omega), mem_ball_mono near.2 (by omega)⟩
    have hkd : ∀ w, kdOf c = some (some w) → w ∈ ball (params x) b (4 ^ (i : ℕ)) u := by
      intro w hw
      obtain ⟨k, u', q1, q2⟩ := c
      cases k <;> simp only [kdOf, reduceCtorEq, Option.some.injEq] at hw
      subst hw
      exact near.2
    refine ⟨ce, hs, fun j hj => ⟨(hidx j hj).1, (hidx j hj).2.1⟩, horig, fun j hj => ?_⟩
    have hjh : j < (params x).h := lt_trans hj i.2
    let jf : Fin (params x).h := ⟨j, hjh⟩
    rw [certAt_eta ce c.2.2 j, certAt_eta ce c.2.2 (j + 1)]
    refine (genStep_xyPart cr jf _ _ _ _).2 ⟨?_, ?_⟩
    · by_cases hx : (certAt ce c.2.2 j).1 = u
      · have := (hparts jf hj).1 hx
        rw [hx]; exact this
      · have hpl := rd_cert_of (H (certAt ce c.2.2 j).1) (role := false) (j := jf)
          ⟨⟨hj, (hidx j hj).2.2.1, hkd⟩, fun h => hx h.symm⟩ hcl (by simp [jf])
        obtain ⟨q4, hq4, h4⟩ := (hc _).2.2.2.2.2.2.2.1 i (kdOf c) u jf false _ hpl
        rw [dec4_t4Code b (hb j hj.le).1 (hb j hj.le).2 (hb (j + 1) hj).1 (hb (j + 1) hj).2] at hq4
        cases hq4
        simp only [Bool.false_eq_true, if_false] at h4
        exact h4.2
    · by_cases hy : (certAt ce c.2.2 j).2 = u
      · have := (hparts jf hj).2 hy
        rw [hy]; exact this
      · have hpl := rd_cert_of (H (certAt ce c.2.2 j).2) (role := true) (j := jf)
          ⟨⟨hj, (hidx j hj).2.2.2, hkd⟩, fun h => hy h.symm⟩ hcl (by simp [jf])
        obtain ⟨q4, hq4, h4⟩ := (hc _).2.2.2.2.2.2.2.1 i (kdOf c) u jf true _ hpl
        rw [dec4_t4Code b (hb j hj.le).1 (hb j hj.le).2 (hb (j + 1) hj).1 (hb (j + 1) hj).2] at hq4
        cases hq4
        simp only [if_true] at h4
        exact h4.2
  refine ⟨fun hs => ?_, fun w ho => ?_, d2, d3a, d3b, d3c, d3d, fun v => ?_, ?_, hcert, ?_,
    fun v h => (sL v).1 h, fun h => sW.1 h, fun hn => ?_⟩
  · have := hcard hs
    convert this using 2
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [rd_notice (H u) i w (fun ho => ((hc w).1 i).1 u ho)]
    by_cases hw : w = u
    · subst hw; simp [recOf]
    · simp [hw, recOf]
  · by_cases hw : w = u
    · subst hw; exact hself ho
    · exact ((hc w).2.1 i).2.1 u ((rd_notice (H w) i u (fun h => ((hc u).1 i).1 w h)).2
        ⟨fun h => hw h.symm, ho⟩)
  · by_cases hv : v ∈ ((cr u).sl i).lst
    · show ((cr u).sl i).cpL v = if v ∈ ((cr u).sl i).lst then ((cr v).sl i).own else none
      rw [if_pos hv]
      by_cases hvu : v = u
      · subst hvu; exact n10 hv
      · have hpl := (rd_copyL (H v) i u _).2 ⟨⟨((hc u).1 i).2.1 hv, fun h => hvu h.symm⟩, hv, rfl⟩
        have h1 := (hc v).2.2.2.1 i u _ hpl
        rw [dec1_tCode b (fun y hy => mem_ball_mono (((hc u).1 i).2.2.2.2.2.1 v y hy) (by omega))] at h1
        exact Option.some.inj h1
    · show ((cr u).sl i).cpL v = if v ∈ ((cr u).sl i).lst then ((cr v).sl i).own else none
      rw [if_neg hv]; exact n8 v hv
  · show ((cr u).sl i).cpW = ((cr u).sl i).wit.bind fun y => ((cr y).sl i).own
    cases hw : ((cr u).sl i).wit with
    | none => exact n9 hw
    | some y =>
      by_cases hyu : y = u
      · subst hyu; exact n11 hw
      · have hpl := (rd_copyW (H y) i u _).2 ⟨⟨((hc u).1 i).2.2.2.2.1 y hw, fun h => hyu h.symm⟩, hw, rfl⟩
        have h1 := (hc y).2.2.2.2.1 i u _ hpl
        rw [dec1_tCode b (fun z hz => mem_ball_mono (((hc u).1 i).2.2.2.2.2.2.1 z hz) (by omega))] at h1
        exact Option.some.inj h1
  · intro h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (sO.1 h)
    exact ⟨(.own, u, (w, u)), (mem_claims _ _ _).2 (Or.inl ⟨rfl, hw, rfl⟩), rfl, rfl⟩
  · exact (hc u).2.2.2.2.2.2.2.2.2 i (fun hin => hn ((mem_Vr_InV cr u i.2.le).2 hin))

/-- **The local record checks hold at every task exactly if the record of the cores lies in
`𝓡_𝔟`.** -/
theorem rec_iff {m : ℕ} (cr : Fin (keyData x C).n → TaskCore x C)
    (rdv : Fin (keyData x C).n → RL x C b m → Option (List Bool)) (H : ∀ v, RdRec b cr v (rdv v)) :
    (∀ v, RecChk b m v (cr v) (rdv v)) ↔ recOf cr ∈ recs (P := params x) b :=
  ⟨recs_of_recChk cr rdv H, fun hr v => recChk_of_recs cr rdv H hr v⟩

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.rec_iff
#print axioms PaperII.Batch8.G.BijG.coreChk_iff
