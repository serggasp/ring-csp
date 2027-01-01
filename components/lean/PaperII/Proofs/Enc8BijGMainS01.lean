import PaperII.Proofs.Enc8BijGMainY16
import PaperII.Proofs.Enc8BijGMainZ05

/-! `enc:bijection` (Part G), vertex part: **lengths of payloads and records.** A code of width
`w_ν^G` has at most `codeMaxG` bits, an *edge* payload at most `W_c^G` bits and a record of a
potential vertex at most `r_max^G` bits (`recWordG_le_rmaxG`: at most three slots with a presence
bit, a relative name, at most `nameMaxAll` bits, and an entry; two bound records). So the bounded
words `bwOf` of the encoded vertex part hold the record words and the copied payloads exactly. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

lemma codeWordG_le {c : Codes.Code} (hc : c ∈ Batch7.PF.codeSet (wN x C)) :
    (Batch7.PF.codeWord (wN x C) c).length ≤ codeMaxG x C := by
  obtain ⟨h1, h2, h3⟩ := Batch7.Proofs.codeSet_spec hc
  unfold Batch7.PF.codeWord codeMaxG
  simp only [List.length_append, Batch7.Proofs.natBits_length, List.length_cons, h3,
    Codes.Code.sumLen, Codes.Code.rho']
  split_ifs <;> omega

lemma codePartG_le (ei : EI x C) : (codePartG ei).length ≤ codeMaxG x C := by
  unfold codePartG
  split_ifs
  · simp
  · rcases ei.code with _ | c
    · simp
    · exact codeWordG_le c.2

lemma payWordG_le (s : ESlot) (ei : EI x C) : (payWordG s ei).length ≤ WcG x C := by
  have := codePartG_le ei
  unfold payWordG WcG
  split_ifs
  · simp only [List.length_append, List.length_cons, List.length_nil]
    simp only [natBits, List.length_ofFn]; omega
  · simp only [List.length_cons]; omega

lemma relName_le_max (z w : PV x C b) : (relName z w).length ≤ nameMaxAll b := by
  have h := Finset.le_sup (f := fun zw : PV x C b × PV x C b => (relName zw.1 zw.2).length)
    (Finset.mem_univ (z, w))
  exact h

lemma slotExtra_le {z : PV x C b} (d : RecDG b z) (s : ESlot) :
    slotExtra d s ≤ nameMaxAll b + codeMaxG x C := by
  unfold slotExtra
  have h2 : ((d.fieldsAt s).elim 0 fun ei => (codePartG ei).length) ≤ codeMaxG x C := by
    rcases d.fieldsAt s with _ | ei
    · exact Nat.zero_le _
    · exact codePartG_le ei
  cases d.nb s with
  | none => simp only; omega
  | some w => simp only; have := relName_le_max z w; omega

/-- **A record has at most `r_max^G` bits.** -/
theorem recWordG_le_rmaxG (z : PV x C b) (d : RecDG b z) : (recWordG z d).length ≤ rmaxG x C b := by
  refine (asmData_recWord_len z d).trans ?_
  have hs : ((slotsOf b z).map (slotExtra d)).sum ≤ 3 * (nameMaxAll b + codeMaxG x C) := by
    refine (List.sum_le_length_nsmul _ (nameMaxAll b + codeMaxG x C) fun a ha => ?_).trans ?_
    · obtain ⟨s, -, rfl⟩ := List.mem_map.1 ha
      exact slotExtra_le d s
    · rw [List.length_map, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (slotsOf_length_le z)
  unfold r0G rmaxG
  omega

lemma bwOf_payWordG (s : ESlot) (ei : EI x C) :
    (bwOf (WcG x C) (payWordG s ei)).toL = payWordG s ei := bwOf_toL (payWordG_le s ei)

lemma bwOf_recWordG (z : PV x C b) (d : RecDG b z) :
    (bwOf (rmaxG x C b) (recWordG z d)).toL = recWordG z d := bwOf_toL (recWordG_le_rmaxG z d)

variable {r : ORec (keyData x C) (params x)}
  {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}

lemma recW_le (𝔣 : (CG b r).Fields) (T : Finset (Fin (CG b r).M1))
    (tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code) (z : PV x C b) :
    (recW hb hr 𝔣 T tc z).length ≤ rmaxG x C b := by
  unfold recW
  rcases preE hb hr z with _ | y
  · exact Nat.zero_le _
  · exact recWordG_le_rmaxG _ _

/-- The bounded record words of the encoded vertex part hold the record words. -/
lemma rwD_toL (𝔣 : (CG b r).Fields) (T : Finset (Fin (CG b r).M1))
    (tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code) (z : PV x C b) :
    (rwD hb hr 𝔣 T tc z).toL = recW hb hr 𝔣 T tc z := bwOf_toL (recW_le 𝔣 T tc z)

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.recWordG_le_rmaxG
#print axioms PaperII.Batch8.G.BijG.rwD_toL
