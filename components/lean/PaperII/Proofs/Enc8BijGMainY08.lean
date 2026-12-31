import PaperII.Proofs.Enc8BijGMainY07

/-! `enc:bijection` (Part G), vertex part: **the totals of a vertex part as a sum over potential
vertices.** `vTot vp i = Σ_z vAdd (vAt vp z) i` (vertices of a task cell at their task cell, ports at
their port cell). -/

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

/-- The additive quantity of an optional local value (`0` if absent). -/
def vAddO {z : PV x C b} (o : Option (VValG b z)) (i : Fin 11) : ℤ :=
  match o with
  | some val => vAdd val i
  | none => 0

lemma vAddO_some {z : PV x C b} (val : VValG b z) (i : Fin 11) : vAddO (some val) i = vAdd val i := rfl

lemma vAddO_none {z : PV x C b} (i : Fin 11) : vAddO (none : Option (VValG b z)) i = 0 := rfl

lemma vTot_eq' (vp : VP b) (i : Fin 11) :
    vTot vp i = ∑ v : Fin (keyData x C).n, ∑ a : AtTask b v, vAddO (vp.1 v a) i +
      ∑ p : Fin (2 * (keyData x C).r'), (match portV (b := b) p with
        | some zz => vAdd (vp.2.1 p zz) i
        | none => 0) := by
  unfold vTot vAddO
  congr 1
  refine sum_congr rfl fun v _ => ?_
  refine Finset.sum_congr (by ext; simp) fun a _ => ?_
  cases vp.1 v a <;> rfl

/-- The task-cell part of the totals. -/
lemma sum_task (vp : VP b) (i : Fin 11) :
    ∑ v : Fin (keyData x C).n, ∑ a : AtTask b v, vAddO (vp.1 v a) i =
      ∑ z : PV x C b, (if h : pKind z ≠ 1 then vAddO (vp.1 (pTask z) ⟨z, rfl, h⟩) i else 0) := by
  have h1 : ∀ z : PV x C b, (if h : pKind z ≠ 1 then vAddO (vp.1 (pTask z) ⟨z, rfl, h⟩) i else 0) =
      ∑ v : Fin (keyData x C).n, (if h : pTask z = v ∧ pKind z ≠ 1 then vAddO (vp.1 v ⟨z, h⟩) i else 0) := by
    intro z
    rw [Finset.sum_eq_single (pTask z)]
    · by_cases hk : pKind z ≠ 1
      · rw [dif_pos hk, dif_pos ⟨rfl, hk⟩]
      · rw [dif_neg hk, dif_neg (fun h => hk h.2)]
    · intro v _ hv; rw [dif_neg (fun h => hv h.1.symm)]
    · intro h; exact absurd (mem_univ _) h
  rw [sum_congr rfl fun z _ => h1 z, Finset.sum_comm]
  refine sum_congr rfl fun v _ => ?_
  have h2 : ∀ a : AtTask b v, vAddO (vp.1 v a) i =
      (fun z : PV x C b => if h : pTask z = v ∧ pKind z ≠ 1 then vAddO (vp.1 v ⟨z, h⟩) i else 0) a.1 := by
    intro a; simp only; rw [dif_pos a.2]
  rw [sum_congr rfl fun a _ => h2 a]
  rw [← Finset.sum_subtype (p := fun z : PV x C b => pTask z = v ∧ pKind z ≠ 1)
    (univ.filter fun z : PV x C b => pTask z = v ∧ pKind z ≠ 1) (by simp)
    (fun z : PV x C b => if h : pTask z = v ∧ pKind z ≠ 1 then vAddO (vp.1 v ⟨z, h⟩) i else 0)]
  refine Finset.sum_filter_of_ne fun z _ hz => ?_
  by_contra h; exact hz (dif_neg h)

/-- The port-cell part of the totals. -/
lemma sum_port (vp : VP b) (i : Fin 11) :
    ∑ p : Fin (2 * (keyData x C).r'), (match portV (b := b) p with
        | some zz => vAdd (vp.2.1 p zz) i
        | none => 0) =
      ∑ z : PV x C b, (if h : pKind z = 1 then
        vAdd (vp.2.1 ⟨pA z, Enc8PayloadG.pA_lt_of_kind1 h⟩ (atP z h (Enc8PayloadG.pA_lt_of_kind1 h))) i else 0) := by
  have h1 : ∀ z : PV x C b, (if h : pKind z = 1 then
        vAdd (vp.2.1 ⟨pA z, Enc8PayloadG.pA_lt_of_kind1 h⟩ (atP z h (Enc8PayloadG.pA_lt_of_kind1 h))) i else 0) =
      ∑ p : Fin (2 * (keyData x C).r'),
        (if h : pKind z = 1 ∧ pA z = p then vAdd (vp.2.1 p ⟨z, h⟩) i else 0) := by
    intro z
    by_cases hk : pKind z = 1
    · rw [dif_pos hk, Finset.sum_eq_single ⟨pA z, Enc8PayloadG.pA_lt_of_kind1 hk⟩]
      · rw [dif_pos ⟨hk, (Fin.val_mk _).symm⟩]; unfold atP; rfl
      · intro p _ hp; rw [dif_neg (fun h => hp (Fin.ext (h.2.symm.trans (Fin.val_mk _).symm)))]
      · intro h; exact absurd (mem_univ _) h
    · rw [dif_neg hk]; symm
      exact Finset.sum_eq_zero fun p _ => dif_neg (fun h => hk h.1)
  rw [sum_congr rfl fun z _ => h1 z, Finset.sum_comm]
  refine sum_congr rfl fun p _ => ?_
  cases hp : portV (b := b) (p : ℕ) with
  | none =>
    symm
    refine Finset.sum_eq_zero fun z _ => dif_neg fun h => ?_
    obtain ⟨zz, hzz, -⟩ := portV_eq h.1 h.2
    rw [hp] at hzz; cases hzz
  | some zz =>
    simp only
    rw [Finset.sum_eq_single zz.1]
    · rw [dif_pos zz.2]
    · intro z _ hz
      rw [dif_neg fun h => hz (port_unique h.1 zz.2.1 (h.2.trans zz.2.2.symm))]
    · intro h; exact absurd (mem_univ _) h

/-- **`vTot vp i = Σ_z vAdd (vAt vp z) i`.** -/
theorem vTot_eq_sum (vp : VP b) (i : Fin 11) : vTot vp i = ∑ z : PV x C b, vAddO (vAt vp z) i := by
  rw [vTot_eq', sum_task, sum_port, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  unfold vAt
  by_cases hk : pKind z = 1
  · have hk' : ¬ pKind z ≠ 1 := not_not.2 hk
    rw [dif_neg hk', dif_pos hk, dif_neg hk', dif_pos (Enc8PayloadG.pA_lt_of_kind1 hk), zero_add]
    rfl
  · rw [dif_pos hk, dif_neg hk, dif_pos hk, add_zero]

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.vTot_eq_sum
