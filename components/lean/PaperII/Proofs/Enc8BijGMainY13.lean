import PaperII.Proofs.Enc8BijGMainY12

/-! `enc:bijection` (Part G), vertex part: **the first three totals** of the encoded vertex part are
the total grade, the total exponent and the number of negative codes of the tree codes: the code of
an edge outside `T` is held exactly by the designated end of the edge. -/

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}

variable {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}

variable {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
  {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code}

lemma own_recD (y : Fin (CG b r).nV) :
    (recD hb hr 𝔣 T tc y).own = (desE hb hr y).elim (EI.dflt x C) (eiOf 𝔣 T tc) := by
  unfold recD desE eiAt
  simp only
  cases desSlot (emb hb hr y) with
  | none => rfl
  | some s =>
    simp only [Option.bind_some]
    cases CG.cedge (CG b r) y s <;> rfl

/-- The additive quantity `i < 3` of the fields of an edge. -/
def eA (ei : EI x C) (i : ℕ) : ℤ :=
  match i, ei.code, ei.mb with
  | 0, some cd, false => cd.1.ρ
  | 1, some cd, false => Batch7.PF.cexp (wN x C) cd.1
  | 2, some cd, false => if cd.1.plus then 0 else 1
  | _, _, _ => 0

lemma vA_lt3 (pc : PrimG x C × CompG b) (i : Fin 11) (hi : (i : ℕ) < 3) :
    vA pc i = eA pc.1.own i := by
  obtain ⟨i, hi'⟩ := i
  simp only at hi
  unfold vA eA
  simp only
  interval_cases i <;> (cases pc.1.own.code <;> cases pc.1.own.mb <;> rfl)

lemma eA_dflt (i : ℕ) : eA (EI.dflt x C) i = 0 := by
  unfold eA EI.dflt; split <;> simp_all

lemma eA_mem {e : Fin (CG b r).M1} (he : e ∈ T) (i : ℕ) : eA (eiOf 𝔣 T tc e) i = 0 := by
  unfold eA eiOf; simp only [he, not_true_eq_false, dite_false]

lemma eA_not_mem (hc : CodesOK T tc) {e : Fin (CG b r).M1} (he : e ∉ T) (i : ℕ) :
    eA (eiOf 𝔣 T tc e) i = (if i = 0 then ((tc e he).ρ : ℤ)
      else if i = 1 then (codeExpo (wNu (keyData x C) (params x)) (tc e he) : ℤ)
      else if i = 2 then (if (tc e he).plus then 0 else 1) else 0) := by
  have hv : tc e he ∈ Batch7.PF.codeSet (wN x C) := by
    rw [mem_codeSet_iff]; unfold wN; exact hc e he
  unfold eA eiOf
  simp only [he, not_false_eq_true, dite_true, hv, decide_false]
  rcases i with _ | _ | _ | i
  · rfl
  · show (Batch7.PF.cexp (wN x C) (tc e he) : ℤ) = _
    unfold wN; rfl
  · rfl
  · simp

/-- **The first three totals** as sums over the edges outside `T`. -/
theorem vTot_lt3 (hc : CodesOK T tc) (hT : T ∈ CopyData.STC (CG b r)) (i : Fin 11) (hi : (i : ℕ) < 3) :
    vTot (vpD hb hr 𝔣 T tc) i =
      ∑ e ∈ univ.filter (fun e => e ∉ T), (if h : e ∉ T then
        (if (i : ℕ) = 0 then ((tc e h).ρ : ℤ)
        else if (i : ℕ) = 1 then (codeExpo (wNu (keyData x C) (params x)) (tc e h) : ℤ)
        else if (i : ℕ) = 2 then (if (tc e h).plus then 0 else 1) else 0) else 0) := by
  rw [vTot_vpD hc hT]
  have h1 : ∀ y, vA (primD hb hr 𝔣 T tc y, compD hb hr 𝔣 T tc y) i =
      (desE hb hr y).elim 0 (fun e => eA (eiOf 𝔣 T tc e) i) := by
    intro y
    rw [vA_lt3 _ i hi]
    have hp : (primD hb hr 𝔣 T tc y).own = (recD hb hr 𝔣 T tc y).own := by simp only [primD]
    rw [hp, own_recD]
    cases desE hb hr y with
    | none => exact eA_dflt _
    | some e => rfl
  rw [sum_congr rfl fun y _ => h1 y, sum_desE]
  have hcopy : (CG b r).copyEdges ⊆ T := (Finset.mem_filter.1 hT).2.1
  have h2 : ∀ e, ¬ (CG b r).IsCopy e ∨ e ∉ T → True := fun _ _ => trivial
  clear h2
  rw [← sum_filter_add_sum_filter_not (univ.filter fun e => ¬ (CG b r).IsCopy e) (fun e => e ∈ T),
    sum_eq_zero (fun e he => eA_mem (mem_filter.1 he).2 _), zero_add]
  refine sum_congr ?_ fun e he => ?_
  · ext e
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨fun hc' => h (hcopy ?_), h⟩
      simp [CopyData.copyEdges, hc']
  · have he' : e ∉ T := (mem_filter.1 he).2
    rw [dif_pos he', eA_not_mem hc he']

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.vTot_lt3
