import PaperII.Proofs.Enc8BijGAdmGen

/-! `enc:bijection` (Part G): **the trial system has no links of the kinds edge, copy, outcome and
assembly.** Every link of `ℒ^tr_{𝔟,𝒮}` is a record, request, base, array or junction link, so in
every term the counts and lengths of the kinds `1`-`4` vanish (their totals `cTt`, `lTt` are `0`)
and the assembly weight is `0` (the bound `aB = 0` of `admSetT`). -/

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

lemma trial_ty {m : ℕ} (l : RL x C b m) (h : TrialKind l) :
    (kindT (tyR l) = 0 ∨ 5 ≤ (kindT (tyR l) : ℕ)) ∧ ((tyR l).1 : ℕ) ≠ 8 := by
  cases l <;> simp [TrialKind] at h <;> simp [tyR, tyMk, kindT]

variable (S : List (Row (keyData x C)))

lemma trial_paid_empty (t : (Ltr b S).Term) (γ : (Ltr b S).Chan)
    (hγ : ¬ (kindT γ.1.2.2 = 0 ∨ 5 ≤ (kindT γ.1.2.2 : ℕ)) ∨ ((γ.1.2.2.1 : ℕ) = 8)) :
    paidOn (Ltr b S) t γ = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro ψ hψ
  have hty := ((mem_paidOn (Ltr b S)).1 hψ).1
  have h := trial_ty ψ.1 ψ.2.2
  change tyR ψ.1 = γ.1.2.2 at hty
  rw [hty] at h
  rcases hγ with hγ | hγ
  · exact hγ h.1
  · exact h.2 hγ

/-- **The kinds `1`-`4` are empty in the trial system.** -/
theorem trial_kinds_zero (t : (Ltr b S).Term) (κ : Fin 8) (h1 : 1 ≤ (κ : ℕ)) (h4 : (κ : ℕ) ≤ 4) :
    ∑ γ ∈ univ.filter (fun γ : (Ltr b S).Chan => kindT γ.1.2.2 = κ), ((Ltr b S).outer t).cnt γ = 0 ∧
    ∑ γ ∈ univ.filter (fun γ : (Ltr b S).Chan => kindT γ.1.2.2 = κ), ((Ltr b S).outer t).len γ = 0 := by
  have hz : ∀ γ ∈ univ.filter (fun γ : (Ltr b S).Chan => kindT γ.1.2.2 = κ),
      paidOn (Ltr b S) t γ = ∅ := by
    intro γ hγ
    rw [mem_filter] at hγ
    refine trial_paid_empty S t γ (Or.inl ?_)
    rw [hγ.2]
    intro h
    rcases h with h | h
    · rw [h] at h1; simp at h1
    · omega
  constructor
  · exact sum_eq_zero fun γ hγ => by rw [cnt_eq, hz γ hγ, card_empty]
  · exact sum_eq_zero fun γ hγ => by rw [len_eq, hz γ hγ, sum_empty]

/-- **The assembly weight of a trial term is `0`.** -/
theorem trial_asm_zero (t : (Ltr b S).Term) :
    ∑ γ : (Ltr b S).Chan, awG x γ.1.2.2 * ((Ltr b S).outer t).cnt γ = 0 := by
  refine sum_eq_zero fun γ _ => ?_
  by_cases h8 : ((γ.1.2.2.1 : Fin 16) : ℕ) = 8
  · rw [cnt_eq, trial_paid_empty S t γ (Or.inr h8), card_empty, mul_zero]
  · have : awG x γ.1.2.2 = 0 := by unfold awG; rw [if_neg h8]
    rw [this, zero_mul]

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.trial_kinds_zero
#print axioms PaperII.Batch8.G.BijG.trial_asm_zero
