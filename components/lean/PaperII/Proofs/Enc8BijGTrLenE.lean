import PaperII.Proofs.Enc8BijGTrLenD
import PaperII.Proofs.Enc8BijGTrAdm

/-! `enc:bijection` (Part G): **the length bounds of the base and array kinds of the trial
encodings (`TrLen`), and the trial half of `enc:bijection`.** The array and junction links of the
encoding of a trial term carry the entries (at most `B_arr`, `enc:paths` (ii)) and the instruction
lists (every instruction at most twice, at most `2I_max`); the base links at most `I_max`. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C B : ℕ} {b : ExtBranch (keyData x C)} {S : List (Row (keyData x C))}

/-- **The array and junction kind of the encoding of a trial term: length at most
`2I_max + B_arr`.** -/
theorem encT_arr_len (hH : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x))
    (hS : RowHyp (P := params x) b S) (τ : TrialTerm (keyData x C) (params x) S)
    (hc : τ.Cond b S (numsG x C b 0).Rpf) :
    ∑ γ ∈ univ.filter (fun γ : (Ltr b S).Chan => kindT γ.1.2.2 = 7),
      ((Ltr b S).outer (encT b hb τ)).len γ ≤ 2 * ImaxG x C (numsG x C b 0) + BarrG x C := by
  refine (trial_arr_len_key _).trans ?_
  have hent := entries_le hb (coresOf (encT b hb τ)) (Vas (encT b hb τ))
    (fun v hv => by simp only [Vas, mem_filter, mem_univ, true_and]; exact hv) (card_Vas_encT hb τ hc.1)
  have hlist := lists_le hb τ.r (pvT b τ)
  have hbase := sum_baseW_le hH hS τ hc
  rw [coresOf_encT] at hent ⊢
  set cr := coreC b hb τ.r (pvT b τ)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type]
  have h2 := sum_le_sum fun s (_ : s ∈ (univ : Finset Side)) => sum_le_sum fun j
    (_ : j ∈ (univ : Finset (Fin ((params x).h - (params x).hbar)))) => sum_le_sum fun v
    (_ : v ∈ (univ : Finset (Fin (keyData x C).n))) => F7_S_le (b := b) cr s j v
  have eF : ∀ s j v, F7 b cr (some (.inl (s, j, v))) =
      (entF b (cr v) s j v).length + ((cr v).lf s j).toL.length := fun _ _ _ => rfl
  have eJ : ∀ s v, F7 b cr (some (.inr (.inr (s, v)))) = ((cr v).ljn s).toL.length := fun _ _ => rfl
  simp only [eF, eJ]
  simp only [sum_add_distrib] at h2 ⊢
  omega

/-- **`TrLen`: the length bounds of the base and array kinds of the trial encodings.** -/
theorem trLen (hH : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x))
    (hS : RowHyp (P := params x) b S) : TrLen x C b S hb :=
  fun τ hc _ => ⟨encT_base_len hH hb hS τ hc, encT_arr_len hH hb hS τ hc⟩

/-- **The trial half of `enc:bijection`.** -/
theorem trial_half_G (hH : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x))
    (hS : RowHyp (P := params x) b S) (σE : ℤ × ℤ) :
    (Ntr (P := params x) b S (numsG x C b 0).Rpf σE : ℤ) =
      ∑ o ∈ (admSetT x C b S).filter (KeptTr x C b S σE), Z0 (Qtr o) :=
  trial_half_of_len hH hb hS (trLen hH hb hS) σE

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.encT_arr_len
#print axioms PaperII.Batch8.G.BijG.trLen
#print axioms PaperII.Batch8.G.BijG.trial_half_G
