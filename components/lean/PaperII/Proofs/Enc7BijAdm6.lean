import PaperII.Proofs.Enc7BijAdm5

/-! `enc:bijection-fixed`, admissibility: node words have length at most `Σ_{y ∈ S ∪ {v}} (|r_y| + 3)`,
codes of grade `ρ` have at most `2ρ + 3λ_ν + 1` bits, and records have length at most `r_0` plus the
code parts of their designated and incoming edges. -/

namespace PaperII.Batch7.Proofs.Bij

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.Proofs

open Classical

variable {x : RedInput}

lemma dfs_lenW (S : Finset (Fin (nV x))) (r : Fin (nV x) → List Bool) :
    ∀ fuel (vis : Finset (Fin (nV x))) (z : Fin (nV x)), z ∉ vis →
      vis ⊆ (dfs x S r fuel vis z).2 ∧ (dfs x S r fuel vis z).2 ⊆ insert z (vis ∪ S) ∧
      (dfs x S r fuel vis z).1.length + ∑ y ∈ vis, ((r y).length + 3) ≤
        ∑ y ∈ (dfs x S r fuel vis z).2, ((r y).length + 3) := by
  intro fuel
  induction fuel with
  | zero =>
    intro vis z _
    simp only [dfs, le_refl, List.length_nil, zero_add, true_and, and_true]
    exact Finset.subset_union_left.trans (Finset.subset_insert _ _)
  | succ fuel ih =>
    intro vis z hz
    simp only [dfs]
    have key : ∀ (l : List (Fin (nV x))) (acc : List Bool × Finset (Fin (nV x))) (i : ℕ),
        i + l.length ≤ 3 → insert z vis ⊆ acc.2 → acc.2 ⊆ insert z (vis ∪ S) →
        acc.1.length + 3 + ∑ y ∈ vis, ((r y).length + 3) ≤
          ∑ y ∈ acc.2, ((r y).length + 3) + i →
        let res := l.foldl (fun acc y =>
          if y ∈ S ∧ y ∉ acc.2 then
            (acc.1 ++ true :: (dfs x S r fuel acc.2 y).1, (dfs x S r fuel acc.2 y).2)
          else (acc.1 ++ [false], acc.2)) acc
        insert z vis ⊆ res.2 ∧ res.2 ⊆ insert z (vis ∪ S) ∧
          res.1.length + 3 + ∑ y ∈ vis, ((r y).length + 3) ≤
            ∑ y ∈ res.2, ((r y).length + 3) + (i + l.length) := by
      intro l
      induction l with
      | nil => intro acc i _ h1 h2 h3; simpa using ⟨h1, h2, h3⟩
      | cons y l ihl =>
        intro acc i hl h1 h2 h3
        simp only [List.foldl_cons]
        split_ifs with hy
        · obtain ⟨hyS, hyv⟩ := hy
          obtain ⟨d1, d2, d3⟩ := ih acc.2 y hyv
          have := ihl (acc.1 ++ true :: (dfs x S r fuel acc.2 y).1, (dfs x S r fuel acc.2 y).2)
            (i + 1) (by simp at hl; omega) (h1.trans d1) (by
              intro w hw
              have := d2 hw
              simp only [Finset.mem_insert, Finset.mem_union] at this ⊢
              rcases this with rfl | h | h
              · exact Or.inr (Or.inr hyS)
              · have := h2 h; simpa using this
              · exact Or.inr (Or.inr h)) (by
              simp only [List.length_append, List.length_cons]
              omega)
          simp only [List.length_cons] at this ⊢
          convert this using 2
          omega
        · have := ihl (acc.1 ++ [false], acc.2) (i + 1) (by simp at hl; omega) h1 h2 (by
            simp only [List.length_append, List.length_singleton]; omega)
          simp only [List.length_cons] at this ⊢
          convert this using 2
          omega
    have := key (nbrs x z) (r z, insert z vis) 0 (by have := nbrs_length z; omega)
      le_rfl (Finset.insert_subset_insert _ Finset.subset_union_left) (by
        rw [Finset.sum_insert hz]; simp only; omega)
    obtain ⟨a1, a2, a3⟩ := this
    refine ⟨(Finset.subset_insert _ _).trans a1, a2, ?_⟩
    have := nbrs_length z
    omega

/-- The weighted length bound of node words. -/
lemma nodeWord_lenW (v : Fin (nV x)) (S : Finset (Fin (nV x))) (r : Fin (nV x) → List Bool) :
    (nodeWord x v S r).length ≤ ∑ y ∈ insert v S, ((r y).length + 3) := by
  obtain ⟨_, h2, h3⟩ := dfs_lenW S r (nV x + 1) ∅ v (Finset.notMem_empty _)
  unfold nodeWord
  simp only [Finset.sum_empty, add_zero] at h3
  refine h3.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.zero_le _)
  rw [Finset.empty_union] at h2
  exact h2

/-- A code of width `w_ν` and grade `ρ` has at most `2ρ + 3λ_ν + 1` bits. -/
lemma codeWord_len_le (c : CodeT x) :
    (codeWord (wν x) c.val).length ≤ 2 * c.val.ρ + 3 * lν x + 1 := by
  obtain ⟨h1, h2, h3⟩ := codeSet_spec c.mem
  have hl : lν x = Codes.lamW (wν x) := rfl
  have hcl : Nat.clog 2 (wν x + 1) ≤ Codes.lamW (wν x) := by
    unfold Codes.lamW
    exact Nat.clog_mono_right _ (by omega)
  unfold codeWord
  rw [hl]
  simp only [List.length_append, natBits_length, List.length_cons, h3, Codes.Code.sumLen,
    Codes.Code.rho']
  rcases c.val.plus with _ | _ <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    split_ifs <;> omega

variable {C : ℕ}

lemma entry_len (e : Fin (M1 x)) (ei : EInfo x C) (pb : Bool) :
    (entry e ei pb).length ≤ dB x C + 3 + (codePart ei).length := by
  unfold entry
  split_ifs <;> simp only [List.length_cons, List.length_append, natBits_length,
    List.length_nil] <;> omega

lemma sum_opt_le (l : List (Fin (M1 x))) (hl : l.Nodup) (o : Option (Fin (M1 x))) (a : ℕ) :
    (l.map fun e => if o = some e then a else 0).sum ≤ a := by
  rw [← List.sum_toFinset _ hl]
  rcases o with _ | e0
  · simp
  · simp only [Option.some.injEq]
    rw [Finset.sum_ite_eq]
    split_ifs <;> omega

/-- The code length of optional fields. -/
noncomputable def ocp (o : Option (EInfo x C)) : ℕ := (o.map fun ei => (codePart ei).length).getD 0

lemma recWord_lenC (y : Fin (nV x)) (d : RecD x C) :
    (recWord C y d).length ≤ r0 x C + (codePart d.own).length + ocp d.inc := by
  unfold recWord
  have hnd : (edgesAt x y).Nodup := (List.nodup_finRange _).filter _
  have hpiece : ∀ e ∈ edgesAt x y, ((if desEdge x y = some e then entry e d.own d.own.b
      else if inEdge x y = some e then (d.inc.map fun ei => entry e ei (!ei.b)).getD []
      else [])).length ≤ (dB x C + 3) + ((if desEdge x y = some e then (codePart d.own).length
        else 0) + (if inEdge x y = some e then ocp d.inc else 0)) := by
    intro e _
    by_cases h1 : desEdge x y = some e
    · rw [if_pos h1, if_pos h1]
      have := entry_len e d.own d.own.b
      split_ifs <;> omega
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : inEdge x y = some e
      · rw [if_pos h2, if_pos h2]
        rcases hi : d.inc with _ | ei
        · simp
        · have := entry_len e ei (!ei.b)
          simp only [ocp, Option.map_some, Option.getD_some]
          omega
      · rw [if_neg h2, if_neg h2]; simp
  have hfl : ((edgesAt x y).flatMap fun e => (if desEdge x y = some e then entry e d.own d.own.b
      else if inEdge x y = some e then (d.inc.map fun ei => entry e ei (!ei.b)).getD []
      else [])).length ≤ 3 * (dB x C + 3) + ((codePart d.own).length + ocp d.inc) := by
    rw [List.length_flatMap]
    refine (List.sum_le_sum (fun e he => hpiece e he)).trans ?_
    set f1 : Fin (M1 x) → ℕ := fun e => if desEdge x y = some e then (codePart d.own).length else 0
    set f2 : Fin (M1 x) → ℕ := fun e => if inEdge x y = some e then ocp d.inc else 0
    have e1 : ((edgesAt x y).map fun e => (dB x C + 3) + (f1 e + f2 e)).sum =
        ((edgesAt x y).map fun _ => dB x C + 3).sum + ((edgesAt x y).map fun e => f1 e + f2 e).sum :=
      List.sum_map_add
    have e2 : ((edgesAt x y).map fun e => f1 e + f2 e).sum =
        ((edgesAt x y).map f1).sum + ((edgesAt x y).map f2).sum := List.sum_map_add
    have e3 : ((edgesAt x y).map fun _ => dB x C + 3).sum = (edgesAt x y).length * (dB x C + 3) := by
      simp [List.map_const', List.sum_replicate]
    rw [e1, e2, e3]
    have h1 : ((edgesAt x y).map f1).sum ≤ (codePart d.own).length :=
      sum_opt_le _ hnd (desEdge x y) (codePart d.own).length
    have h2 : ((edgesAt x y).map f2).sum ≤ ocp d.inc := sum_opt_le _ hnd (inEdge x y) (ocp d.inc)
    have h3 := edgesAt_length y
    have : (edgesAt x y).length * (dB x C + 3) ≤ 3 * (dB x C + 3) := Nat.mul_le_mul_right _ h3
    omega
  rw [List.length_append]
  unfold r0
  split_ifs
  · simp only [List.length_append, natBits_length]; omega
  · simp only [List.length_nil]; omega

end PaperII.Batch7.Proofs.Bij

#print axioms PaperII.Batch7.Proofs.Bij.nodeWord_lenW
#print axioms PaperII.Batch7.Proofs.Bij.codeWord_len_le
#print axioms PaperII.Batch7.Proofs.Bij.recWord_lenC
