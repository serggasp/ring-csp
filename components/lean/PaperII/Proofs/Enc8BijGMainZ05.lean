import PaperII.Proofs.Enc8BijGMainZ04

/-! `enc:bijection` (Part G), vertex part: **the length of a record word.** A record of `z` has, at
each of its at most three slots, a presence bit and, if present, the name of the neighbour relative
to `z` and the entry of the edge (at most `⌈log₂(D+1)⌉ + 3` bits besides the code), and at an anchor
two bound records: so `|rec_z| ≤ r_0^G + Σ_s (|relName z w_s| + |code_s|)` (`asmData_recWord_len`).
This is the per-record form of the record budget of `asmData_len_lTm`. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

/-- The bits of slot `s` of a record beyond `r_0^G`: the relative name of the listed neighbour and
the code of the edge. -/
def slotExtra {z : PV x C b} (d : RecDG b z) (s : ESlot) : ℕ :=
  (match d.nb s with
    | some w => (relName z w).length
    | none => 0) +
  ((d.fieldsAt s).elim 0 fun ei => (codePartG ei).length)

lemma slotsOf_length_le (z : PV x C b) : (slotsOf b z).length ≤ 3 := by
  unfold slotsOf
  split_ifs <;> simp

lemma entryG_length_le (z : PV x C b) (s : ESlot) (ei : Option (EI x C)) :
    (entryG z s ei).length ≤ dBG x C + 3 + (ei.elim 0 fun ei => (codePartG ei).length) := by
  unfold entryG
  by_cases h0 : s.kind = 0
  · simp [h0]
  · rw [if_neg h0]
    rcases ei with _ | ei
    · simp
    · simp only [List.length_cons, List.length_append, Option.elim]
      split_ifs <;> simp [natBits] <;> omega

lemma slot_length_le {z : PV x C b} (d : RecDG b z) (s : ESlot) :
    (match d.nb s with
      | none => [false]
      | some w => true :: (relName z w ++ entryG z s (d.fieldsAt s))).length ≤
      (dBG x C + 4) + slotExtra d s := by
  unfold slotExtra
  cases d.nb s with
  | none => simp only [List.length_singleton]; omega
  | some w =>
    simp only [List.length_cons, List.length_append]
    have := entryG_length_le z s (d.fieldsAt s)
    omega

/-- **The length of a record word**: `|rec_z| ≤ r_0^G + Σ_s (|relName| + |code|)`. -/
theorem asmData_recWord_len (z : PV x C b) (d : RecDG b z) :
    (recWordG z d).length ≤ r0G x C + ((slotsOf b z).map (slotExtra d)).sum := by
  unfold recWordG
  rw [List.length_append, List.length_flatMap]
  have h4 : (if pKind z = 0 then natBits (dBG x C) (bdNumG d.bdm) ++ natBits (dBG x C) (bdNumG d.bdp)
      else []).length ≤ 2 * dBG x C := by
    split_ifs <;> simp [natBits]; omega
  refine le_trans (Nat.add_le_add (List.sum_le_sum fun s _ => slot_length_le d s) h4) ?_
  rw [List.sum_map_add]
  simp only [List.map_const', List.sum_replicate, smul_eq_mul]
  have h5 : (slotsOf b z).length * (dBG x C + 4) ≤ 3 * (dBG x C + 4) :=
    Nat.mul_le_mul_right _ (slotsOf_length_le z)
  unfold r0G
  omega

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.asmData_recWord_len
