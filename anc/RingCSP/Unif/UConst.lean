module

public import RingCSP.Unif.UOrun

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp

variable {O R : Type} [CommRing R]

private def UConst_hv : List Bool → ℕ → ℕ
  | [], v => v
  | x :: bs, v => UConst_hv bs (2 * v + if x then 1 else 0)

private theorem UConst_run2 (env : O → R) (P : List (OInstr O)) (a c : OInstr O) :
    orun env (P ++ [a, c]) = orun env P ++ [ostep env (orun env P) a,
      ostep env (orun env P ++ [ostep env (orun env P) a]) c] := by
  have : P ++ [a, c] = (P ++ [a]) ++ [c] := by simp
  rw [this, orun_snoc, orun_snoc]; simp

private theorem UConst_getD_lt (L xs : List R) (i : ℕ) (h : i < L.length) :
    (L ++ xs).getD i 0 = L.getD i 0 := List.getD_append _ _ _ _ h

private theorem UConst_getD_len (L xs : List R) (i : ℕ) :
    (L ++ xs).getD (L.length + i) 0 = xs.getD i 0 := by
  rw [List.getD_append_right _ _ _ _ (by omega)]; congr 1; omega

private theorem UConst_horner (env : O → R) (one : ℕ) :
    ∀ (bs : List Bool) (P : List (OInstr O)) (cur v : ℕ),
      cur < P.length → one < P.length →
      (orun env P).getD cur 0 = (v : R) → (orun env P).getD one 0 = 1 →
      (orun env P).getLast? = some (v : R) →
      (orun env (P ++ hornerSteps one bs cur P.length)).getLast? =
        some ((UConst_hv bs v : ℕ) : R)
  | [], P, cur, v, _, _, _, _, hl => by simpa [hornerSteps, UConst_hv] using hl
  | true :: bs, P, cur, v, hc, ho, hv, h1, _ => by
    have hL := orun_length env P
    have hs1 : ostep env (orun env P) (.add cur cur) = ((2 * v : ℕ) : R) := by
      simp only [ostep, hv]; push_cast; ring
    have hs2 : ostep env (orun env P ++ [ostep env (orun env P) (.add cur cur)])
        (.add P.length one) = ((2 * v + 1 : ℕ) : R) := by
      rw [hs1]; simp only [ostep]
      rw [UConst_getD_lt (orun env P) _ one (by omega), h1, ← hL, ← add_zero (orun env P).length,
        UConst_getD_len]
      simp
    have key := UConst_horner env one bs (P ++ [.add cur cur, .add P.length one]) (P.length + 1)
      (2 * v + 1) (by simp) (by simp; omega)
      (by
        rw [UConst_run2, hs2, ← hL, UConst_getD_len]; simp)
      (by
        rw [UConst_run2, UConst_getD_lt _ _ _ (by omega), h1])
      (by
        rw [UConst_run2, hs2]; simp)
    have e : (P ++ [OInstr.add cur cur, OInstr.add P.length one]).length = P.length + 2 := by simp
    simp only [hornerSteps, ite_true, UConst_hv]
    rw [e] at key
    simpa [List.append_assoc] using key
  | false :: bs, P, cur, v, hc, ho, hv, h1, _ => by
    have hL := orun_length env P
    have hs1 : ostep env (orun env P) (.add cur cur) = ((2 * v : ℕ) : R) := by
      simp only [ostep, hv]; push_cast; ring
    have key := UConst_horner env one bs (P ++ [.add cur cur]) P.length
      (2 * v) (by simp) (by simp; omega)
      (by
        rw [orun_snoc, hs1, ← hL, ← add_zero (orun env P).length, UConst_getD_len]; simp)
      (by
        rw [orun_snoc, UConst_getD_lt _ _ _ (by omega), h1])
      (by
        rw [orun_snoc, hs1]; simp)
    have e : (P ++ [OInstr.add cur cur]).length = P.length + 1 := by simp
    simp only [hornerSteps, Bool.false_eq_true, ite_false, UConst_hv]
    rw [e] at key
    simpa [List.append_assoc] using key

private theorem UConst_hv_append (L1 L2 : List Bool) (v : ℕ) :
    UConst_hv (L1 ++ L2) v = UConst_hv L2 (UConst_hv L1 v) := by
  induction L1 generalizing v with
  | nil => rfl
  | cons x L ih => simp [UConst_hv, ih]

private theorem UConst_bits (k : ℕ) :
    UConst_hv (Nat.bits k).reverse 0 = k ∧ (k ≠ 0 → ∃ t, (Nat.bits k).reverse = true :: t) := by
  induction k using Nat.binaryRec' with
  | zero => simp [UConst_hv]
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.reverse_cons, UConst_hv_append, ih.1]
    refine ⟨?_, fun hk => ?_⟩
    · cases b <;> simp [UConst_hv, Nat.bit_val]
    · by_cases hn : n = 0
      · subst hn; simp [hb rfl]
      · obtain ⟨t, ht⟩ := ih.2 hn
        exact ⟨t ++ [b], by simp [ht]⟩

private theorem UConst_horner_length (one : ℕ) : ∀ (bs : List Bool) (cur b : ℕ),
    (hornerSteps (O := O) one bs cur b).length = bs.length + bs.count true
  | [], _, _ => by simp [hornerSteps]
  | true :: bs, cur, b => by
    simp [hornerSteps, UConst_horner_length one bs]; omega
  | false :: bs, cur, b => by
    simp [hornerSteps, UConst_horner_length one bs]; omega

private theorem UConst_emitNat_length (k b : ℕ) :
    (emitNat (O := O) k b).length =
      if k = 0 then 1 else 1 + (Nat.bits k).reverse.tail.length +
        (Nat.bits k).reverse.tail.count true := by
  unfold emitNat
  split_ifs <;> simp [UConst_horner_length]; omega

private theorem UConst_emitNat_length_le (k b : ℕ) :
    (emitNat (O := O) k b).length ≤ 2 * Nat.size k - 1 + (if k = 0 then 1 else 0) := by
  rw [UConst_emitNat_length]
  split_ifs with hk
  · simp
  · have h1 := List.count_le_length (a := true) (l := (Nat.bits k).reverse.tail)
    have h2 : (Nat.bits k).reverse.tail.length = Nat.size k - 1 := by
      simp [Nat.size_eq_bits_len]
    have h3 : 0 < Nat.size k := Nat.size_pos.mpr (Nat.pos_of_ne_zero hk)
    omega

private theorem UConst_emitNat_run (env : O → R) (P : List (OInstr O)) (k : ℕ) :
    (orun env (P ++ emitNat k P.length)).getLast? = some (k : R) := by
  unfold emitNat
  split_ifs with hk
  · subst hk; rw [orun_snoc]; simp [ostep]
  · obtain ⟨t, ht⟩ := (UConst_bits k).2 hk
    have hv := (UConst_bits k).1
    rw [ht] at hv ⊢
    have hL := orun_length env P
    have hP1 : (orun env (P ++ [OInstr.one])).getD P.length 0 = 1 := by
      rw [orun_snoc, ← hL, ← add_zero (orun env P).length, UConst_getD_len]; simp [ostep]
    have := UConst_horner env P.length t (P ++ [.one]) P.length 1 (by simp) (by simp)
      (by simpa using hP1) hP1 (by rw [orun_snoc]; simp [ostep])
    simp only [List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append] at this
    rw [List.tail_cons, this, ← hv]
    simp [UConst_hv]

/-- **E02.** The program `emitConst z P.length`, placed after `P`, ends with `z`. -/
theorem emitConst_run (env : O → R) (P : List (OInstr O)) (z : ℤ) :
    (orun env (P ++ emitConst z P.length)).getLast? = some (z : R) := by
  unfold emitConst
  split_ifs with hz
  · rw [UConst_emitNat_run]
    exact congrArg some (by exact_mod_cast congrArg (Int.cast (R := R)) (Int.toNat_of_nonneg hz))
  · have h := UConst_emitNat_run env P z.natAbs
    have hne : emitNat (O := O) z.natAbs P.length ≠ [] := by
      unfold emitNat; split_ifs <;> simp
    have hpos : 0 < (emitNat (O := O) z.natAbs P.length).length := List.length_pos_of_ne_nil hne
    have hlen := orun_length env (P ++ emitNat z.natAbs P.length)
    rw [← List.append_assoc, orun_snoc]
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, ostep]
    rw [List.getLast?_eq_getElem?, hlen] at h
    rw [List.getD_eq_getElem?_getD]
    simp only [List.length_append] at h
    rw [h]
    simp only [Option.getD_some]
    have : (z.natAbs : ℤ) = -z := by omega
    congr 1
    rw [show ((z.natAbs : ℕ) : R) = ((z.natAbs : ℤ) : R) by simp, this]
    simp

/-- **E02.** The length does not depend on the position. -/
theorem emitConst_length_indep (z : ℤ) (b b' : ℕ) :
    (emitConst (O := O) z b).length = (emitConst (O := O) z b').length := by
  unfold emitConst
  split_ifs <;> simp [UConst_emitNat_length]

/-- **E02.** At most `2 · size |z| + 1` instructions. -/
theorem emitConst_length_le (z : ℤ) (b : ℕ) :
    (emitConst (O := O) z b).length ≤ 2 * Nat.size z.natAbs + 1 := by
  have h := UConst_emitNat_length_le (O := O) z.natAbs b
  unfold emitConst
  by_cases hz : 0 ≤ z
  · rw [ite_eq_left hz, show z.toNat = z.natAbs by omega]
    split_ifs at h <;> omega
  · rw [ite_eq_right hz, List.length_append, List.length_singleton]
    have : z.natAbs ≠ 0 := by omega
    rw [ite_eq_right this] at h
    omega

/-- **E02.** Never empty. -/
theorem emitConst_ne_nil (z : ℤ) (b : ℕ) : emitConst (O := O) z b ≠ [] := by
  unfold emitConst emitNat
  split_ifs <;> simp

end RingCSP.Unif
