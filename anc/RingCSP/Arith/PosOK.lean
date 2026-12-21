module

public import RingCSP.Arith.Defs
public import RingCSP.Unif.UNodeDefs
public import RingCSP.Unif.UEmit

@[expose] public section

namespace RingCSP.Arith

open RingCSPSpec RingCSP.Rcsp RingCSP.Unif

private theorem PosOK_nil {O : Type} (b : ℕ) : PosOK b ([] : List (OInstr O)) := by
  intro k hk; simp at hk

private theorem PosOK_cons {O : Type} {b : ℕ} {x : OInstr O} {P : List (OInstr O)}
    (hx : OArgsBelow b x) (hP : PosOK (b + 1) P) : PosOK b (x :: P) := by
  intro k hk
  cases k with
  | zero => simpa using hx
  | succ k =>
    have := hP k (by simpa using hk)
    simp only [List.getElem_cons_succ]
    rwa [show b + (k + 1) = b + 1 + k by omega]

private theorem PosOK_append {O : Type} {b : ℕ} {P Q : List (OInstr O)}
    (hP : PosOK b P) (hQ : PosOK (b + P.length) Q) : PosOK b (P ++ Q) := by
  intro k hk
  by_cases h : k < P.length
  · rw [List.getElem_append_left h]; exact hP k h
  · have hk' : k - P.length < Q.length := by simp at hk; omega
    rw [List.getElem_append_right (by omega)]
    have := hQ (k - P.length) hk'
    rwa [show b + P.length + (k - P.length) = b + k by omega] at this

private theorem PosOK_singleton {O : Type} {b : ℕ} {x : OInstr O} (hx : OArgsBelow b x) :
    PosOK b [x] := PosOK_cons hx (PosOK_nil _)

private theorem PosOK_horner {O : Type} (one : ℕ) : ∀ (bs : List Bool) (cur b : ℕ), one < b →
    cur < b → PosOK b (hornerSteps (O := O) one bs cur b)
  | [], _, _, _, _ => by simpa [hornerSteps] using PosOK_nil _
  | x :: bs, cur, b, h1, h2 => by
    cases x
    · have ih := PosOK_horner (O := O) one bs b (b + 1) (by omega) (by omega)
      simp only [hornerSteps, Bool.false_eq_true, ↓reduceIte]
      exact PosOK_cons (by simp only [OArgsBelow]; omega) ih
    · have ih := PosOK_horner (O := O) one bs (b + 1) (b + 2) (by omega) (by omega)
      simp only [hornerSteps, ↓reduceIte]
      exact PosOK_cons (by simp only [OArgsBelow]; omega)
        (PosOK_cons (by simp only [OArgsBelow]; omega) ih)

private theorem PosOK_emitNat {O : Type} (k b : ℕ) : PosOK b (emitNat (O := O) k b) := by
  unfold emitNat
  split_ifs
  · exact PosOK_singleton trivial
  · exact PosOK_cons trivial (PosOK_horner b _ b (b + 1) (by omega) (by omega))

private theorem PosOK_emitConst {O : Type} (z : ℤ) (b : ℕ) :
    PosOK b (emitConst (O := O) z b) := by
  unfold emitConst
  split_ifs
  · exact PosOK_emitNat _ _
  · have hne : (emitNat (O := O) z.natAbs b).length ≥ 1 := by
      unfold emitNat; split_ifs <;> simp
    exact PosOK_append (PosOK_emitNat _ _) (PosOK_singleton (by simp only [OArgsBelow]; omega))

private theorem PosOK_fold {O : Type} (E : ℕ → ℕ → List (OInstr O)) (isMul : Bool) (b : ℕ)
    (hE : ∀ k b', PosOK b' (E k b') ∧ E k b' ≠ []) :
    ∀ (l : List ℕ) (st : List (OInstr O) × Option ℕ),
      PosOK b st.1 → (∀ a, st.2 = some a → a < b + st.1.length) →
      PosOK b (l.foldl (combStep E isMul b) st).1 ∧
      (∀ a, (l.foldl (combStep E isMul b) st).2 = some a →
        a < b + (l.foldl (combStep E isMul b) st).1.length)
  | [], st, h1, h2 => ⟨h1, h2⟩
  | k :: l, ⟨Q, o⟩, h1, h2 => by
    dsimp only at h1 h2
    rw [List.foldl_cons]
    obtain ⟨hE1, hE2⟩ := hE k (b + Q.length)
    have hpos : 0 < (E k (b + Q.length)).length := List.length_pos_of_ne_nil hE2
    apply PosOK_fold E isMul b hE l
    · cases o with
      | none => exact PosOK_append h1 hE1
      | some a =>
        have ha := h2 a rfl
        refine PosOK_append (PosOK_append h1 hE1) (PosOK_singleton ?_)
        simp only [List.length_append]
        cases isMul <;> simp only [OArgsBelow, ↓reduceIte, Bool.false_eq_true] <;> omega
    · cases o with
      | none =>
        simp only [combStep, List.length_append, Option.some.injEq]
        intro a ha; omega
      | some a =>
        simp only [combStep, List.length_append, Option.some.injEq, List.length_singleton]
        intro a ha; omega

private theorem PosOK_combine {O : Type} (E : ℕ → ℕ → List (OInstr O)) (isMul : Bool) (a b : ℕ)
    (hE : ∀ k b', PosOK b' (E k b') ∧ E k b' ≠ []) :
    PosOK b (combine E isMul a b) := by
  have h := (PosOK_fold E isMul b hE (List.range a) ([], none) (PosOK_nil _) (by simp)).1
  unfold combine
  split
  · cases isMul <;> exact PosOK_singleton trivial
  · exact h

theorem posOK_emitF {Node O : Type} (T : UTree Node O) (f : ℕ) (n : Node) (b : ℕ) :
    PosOK b (T.emitF f n b) := by
  induction f generalizing n b with
  | zero =>
    rcases h : T.kind n <;> simp only [UTree.emitF, h]
    all_goals first | exact PosOK_emitConst _ _ | exact PosOK_singleton trivial
  | succ f ih =>
    rcases h : T.kind n <;> simp only [UTree.emitF, h]
    · exact PosOK_combine _ _ _ _ (fun k b' => ⟨ih _ b', emitF_ne_nil T f _ b'⟩)
    · exact PosOK_combine _ _ _ _ (fun k b' => ⟨ih _ b', emitF_ne_nil T f _ b'⟩)
    · exact PosOK_emitConst _ _
    · exact PosOK_singleton trivial
    · exact ih _ _

theorem posOK_progU (c1 x0 : ℕ) (sd : SData) : PosOK 0 (progU c1 x0 sd) :=
  posOK_emitF _ _ _ _

end RingCSP.Arith
