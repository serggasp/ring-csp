module

public import RingCSP.TM.T02aTapeView
public import RingCSP.TM.T02bLayout
public import RingCSP.TM.T02cReaches

@[expose] public section

namespace RingCSP.TM

open Cslib.Turing (BiTape StackTape)
open Algolean.Algorithms TMQuery

variable {tm : Turing.FinTM2} [∀ k, Fintype (tm.Γ k)]

theorem BlockCode.decode_blk (code : BlockCode tm) (a : code.A) :
    code.decode (code.blk a) = code.tr a := by
  unfold BlockCode.decode
  split_ifs with h
  · rw [code.blk_injective h.choose_spec]
  · exact absurd ⟨a, rfl⟩ h

private theorem T04aBlock_writeLeft (pre rest : List (Option (Sym tm))) (zs : List (tm.Γ tm.k₀)) :
    ∀ (old : List (Option (Sym tm))), old.length = zs.length → ∀ (s : St tm),
    s.config.BiTape = tapeAt (pre ++ old ++ rest) (pre.length + old.length) →
    Reaches tm (writeLeft tm zs) s (· = s.config.state)
      (tapeAt (pre ++ zs.reverse.map (fun y => some (.cell (inCell tm y))) ++ rest) pre.length)
      (s.headPos - zs.length) zs.length := by
  induction zs generalizing rest with
  | nil =>
    intro old hlen s htape
    have : old = [] := List.eq_nil_of_length_eq_zero hlen
    subst this
    simpa [writeLeft, htape] using reaches_pure (tm := tm) s
  | cons z zs ih =>
    intro old hlen s htape
    obtain ⟨old', o, rfl⟩ : ∃ old' o, old = old' ++ [o] := by
      have hne : old ≠ [] := by intro h; simp [h] at hlen
      exact ⟨old.dropLast, old.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have hlen' : old'.length = zs.length := by omega
    have h1 := reaches_mv_left (tm := tm) s
    have h := Reaches.seq h1 (q := (do wr tm (some (.cell (inCell tm z))); writeLeft tm zs))
      (lab₂ := (· = s.config.state))
      (T₂ := tapeAt (pre ++ (z :: zs).reverse.map (fun y => some (.cell (inCell tm y))) ++ rest)
        pre.length)
      (pos₂ := s.headPos - 1 - zs.length) (t₂ := 0 + zs.length) (by
        intro s1 hs1 hT1 hp1
        refine Reaches.seq (reaches_wr s1 _) ?_
        intro s2 hs2 hT2 hp2
        have := ih (Option.some (Sym.cell (inCell tm z)) :: rest) old' hlen' s2 (by
          rw [hT2, hT1, htape]
          have e : pre.length + (old' ++ [o]).length = (pre.length + old'.length) + 1 := by
            simp; omega
          rw [e, tapeAt_moveLeft, tapeAt_write _ _ _ (by simp)]
          congr 1
          rw [List.append_assoc, List.append_assoc,
            List.set_append_right _ _ (by omega)]
          simp)
        rw [hp2, hp1, hs2, hs1] at this
        simpa [List.append_assoc] using this)
    have e : s.headPos - 1 - (zs.length : ℤ) = s.headPos - ((z :: zs).length : ℕ) := by
      simp; ring
    rw [e] at h
    rw [writeLeft]
    exact Reaches.mono h (fun _ h => h) (by simp; omega)

private theorem T04aBlock_moveRightN (w : List (Option (Sym tm))) (n : ℕ) :
    ∀ (i : ℕ) (s : St tm), s.config.BiTape = tapeAt w i →
    Reaches tm (moveRightN tm n) s (· = s.config.state) (tapeAt w (i + n))
      (s.headPos + n) n := by
  induction n with
  | zero =>
    intro i s htape
    simpa [moveRightN, htape] using reaches_pure (tm := tm) s
  | succ n ih =>
    intro i s htape
    rw [moveRightN]
    have h := Reaches.seq (reaches_mv_right (tm := tm) s) (q := moveRightN tm n)
      (lab₂ := (fun x : Option (Label tm) => x = s.config.state))
      (T₂ := tapeAt w (i + (n + 1))) (pos₂ := s.headPos + 1 + n) (t₂ := n) (by
        intro s1 hs1 hT1 hp1
        have := ih (i + 1) s1 (by rw [hT1, htape, tapeAt_moveRight])
        rw [hp1, hs1] at this
        simpa [Nat.add_assoc, Nat.add_comm 1 n] using this)
    have e : s.headPos + 1 + (n : ℤ) = s.headPos + ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e] at h
    exact Reaches.mono h (fun _ h => h) (by omega)

/-- `writeBack ys` with the head just after `old` (of the same length as `ys`): `old` is
replaced by the input cells of `ys`; the head returns; `2 * ys.length` moves. -/
theorem writeBack_reaches (pre old rest : List (Option (Sym tm))) (ys : List (tm.Γ tm.k₀))
    (hlen : old.length = ys.length) (s : St tm)
    (htape : s.config.BiTape = tapeAt (pre ++ old ++ rest) (pre.length + old.length)) :
    Reaches tm (writeBack tm ys) s (· = s.config.state)
      (tapeAt (pre ++ ys.map (fun y => some (.cell (inCell tm y))) ++ rest)
        (pre.length + ys.length))
      s.headPos (2 * ys.length) := by
  rw [writeBack]
  have h := Reaches.seq
    (T04aBlock_writeLeft pre rest ys.reverse old (by simpa using hlen) s htape)
    (q := moveRightN tm ys.length)
    (lab₂ := (fun x : Option (Label tm) => x = s.config.state))
    (T₂ := tapeAt (pre ++ ys.map (fun y => some (.cell (inCell tm y))) ++ rest)
        (pre.length + ys.length))
    (pos₂ := s.headPos) (t₂ := ys.length) (by
      intro s1 hs1 hT1 hp1
      have := T04aBlock_moveRightN _ ys.length pre.length s1 (by simpa using hT1)
      rw [hp1, hs1] at this
      simpa using this)
  exact Reaches.mono h (fun _ h => h) (by simp; omega)

private theorem T04aBlock_readBlock_gen (code : BlockCode tm) (pre : List (Option (Sym tm)))
    (a : code.A) (rest : List (Option (Sym tm))) (j : ℕ) :
    ∀ (acc rest' : List (Sym tm)), acc ++ rest' = code.blk a → rest'.length = j →
    ∀ (s : St tm),
    s.config.BiTape = tapeAt (pre ++ (code.blk a).map some ++ rest) (pre.length + acc.length) →
    Reaches tm (readBlock tm code j acc) s (· = s.config.state)
      (tapeAt (pre ++ (code.tr a).map (fun y => some (.cell (inCell tm y))) ++ rest)
        (pre.length + code.b))
      (s.headPos + j) (j + 2 * code.b) := by
  induction j with
  | zero =>
    intro acc rest' hacc hlen s htape
    have : rest' = [] := List.eq_nil_of_length_eq_zero hlen
    subst this
    simp only [List.append_nil] at hacc
    subst hacc
    rw [readBlock, code.decode_blk]
    have h := writeBack_reaches pre ((code.blk a).map some) rest (code.tr a)
      (by simp [code.blk_length, code.tr_length]) s (by simpa using htape)
    simpa [code.tr_length] using h
  | succ j ih =>
    intro acc rest' hacc hlen s htape
    obtain ⟨r, rest'', rfl⟩ : ∃ r rest'', rest' = r :: rest'' := by
      cases rest' with
      | nil => simp at hlen
      | cons r rest'' => exact ⟨r, rest'', rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    rw [readBlock]
    have hhead : s.config.BiTape.head = some r := by
      rw [htape, tapeAt_head, ← hacc]
      simp [List.getD_eq_getElem?_getD, List.append_assoc]
    refine Reaches.select _ _ _ r (by simp [allSyms]) (fun x => by
      rw [eval_symIs, hhead]; exact ⟨fun h => (Option.some_inj.mp h).symm, fun h => by rw [h]⟩) ?_
    have h := Reaches.seq (reaches_mv_right (tm := tm) s) (q := readBlock tm code j (acc ++ [r]))
      (lab₂ := (fun x : Option (Label tm) => x = s.config.state))
      (T₂ := tapeAt (pre ++ (code.tr a).map (fun y => some (.cell (inCell tm y))) ++ rest)
        (pre.length + code.b))
      (pos₂ := s.headPos + 1 + j) (t₂ := j + 2 * code.b) (by
        intro s1 hs1 hT1 hp1
        have := ih (acc ++ [r]) rest'' (by simpa using hacc) hlen s1 (by
          rw [hT1, htape, tapeAt_moveRight]; simp [Nat.add_assoc])
        rw [hp1, hs1] at this
        exact this)
    have e : s.headPos + 1 + (j : ℤ) = s.headPos + ((j + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e] at h
    exact Reaches.mono h (fun _ h => h) (by omega)

/-- Converting the block `code.blk a` (at index `pre.length`) into the input cells of
`code.tr a`: `3b` moves, ending at the index after the block. -/
theorem readBlock_reaches (code : BlockCode tm) (pre : List (Option (Sym tm))) (a : code.A)
    (rest : List (Option (Sym tm))) (s : St tm)
    (htape : s.config.BiTape = tapeAt (pre ++ (code.blk a).map some ++ rest) pre.length) :
    Reaches tm (readBlock tm code code.b []) s (· = s.config.state)
      (tapeAt (pre ++ (code.tr a).map (fun y => some (.cell (inCell tm y))) ++ rest)
        (pre.length + code.b))
      (s.headPos + code.b) (3 * code.b) := by
  have h := T04aBlock_readBlock_gen code pre a rest code.b [] (code.blk a) rfl
    (code.blk_length a) s (by simpa using htape)
  exact Reaches.mono h (fun _ h => h) (by omega)

end RingCSP.TM
