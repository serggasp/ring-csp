module

public import RingCSP.Sparse2.PPDefs
public import RingCSP.Sparse2.PPOmega

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree

/-- An index is good if `i < m` and `A_i ⊆ g`. -/
def PPBase_good (I : PI) (g : List ℕ) (i : ℕ) : Prop :=
  i < (piSets I).length ∧ ∀ v ∈ (piSets I).getD i [], v ∈ g

/-- The fold step of `ppBase`. -/
def PPBase_f (I : PI) (g : List ℕ) (o : Option (List ℕ)) (p : List ℕ × ℕ) : Option (List ℕ) :=
  if p.1.all g.contains then better I o [p.2] else o

/-- The invariant of the fold: the accumulator `o` is the `ω`-best good singleton among the
processed pairs `Q`. -/
def PPBase_Inv (I : PI) (g : List ℕ) (Q : List (List ℕ × ℕ)) (o : Option (List ℕ)) : Prop :=
  (o = none → ∀ q ∈ Q, ¬ q.1.all g.contains = true) ∧
    ∀ G, o = some G → ∃ j, G = [j] ∧ PPBase_good I g j ∧
      ∀ q ∈ Q, q.1.all g.contains = true → omegaL I [q.2] ≤ omegaL I [j]

theorem PPBase_all_iff (A g : List ℕ) : A.all g.contains = true ↔ ∀ v ∈ A, v ∈ g := by
  simp [List.all_eq_true]

theorem PPBase_omega_single (I : PI) (i : ℕ) (hi : i < (piSets I).length) :
    (toSP I).omega {i} = omegaL I [i] := by
  rw [PPOmega_eq I [i] (by simp) (by intro x hx; rw [List.mem_singleton] at hx; rw [hx]; exact hi)]
  simp

theorem PPBase_single (I : PI) (g : List ℕ) (i : ℕ) :
    (toSP I).IsPackIn g.toFinset {i} ↔ PPBase_good I g i := by
  constructor
  · rintro ⟨h1, -⟩
    obtain ⟨hi, hsub⟩ := h1 i (Finset.mem_singleton_self i)
    refine ⟨hi, fun v hv => ?_⟩
    have hv' : v ∈ (toSP I).setOf i := List.mem_toFinset.2 hv
    exact List.mem_toFinset.1 (hsub hv')
  · intro h
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [Finset.mem_singleton.1 hj]
      refine ⟨h.1, fun v hv => ?_⟩
      exact List.mem_toFinset.2 (h.2 v (List.mem_toFinset.1 hv))
    · rw [Finset.coe_singleton]
      exact Set.pairwiseDisjoint_singleton _ _

theorem PPBase_zip (I : PI) : ∀ p ∈ (piSets I).zipIdx,
    p.1 = (piSets I).getD p.2 [] ∧ p.2 < (piSets I).length := by
  rintro ⟨x, i⟩ hp
  obtain ⟨h1, h2⟩ := List.mem_zipIdx' hp
  refine ⟨?_, h1⟩
  simp only at h2 ⊢
  rw [h2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  simp

theorem PPBase_mem (I : PI) (i : ℕ) (hi : i < (piSets I).length) :
    ((piSets I).getD i [], i) ∈ (piSets I).zipIdx := by
  rw [List.mem_zipIdx_iff_getElem?]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem PPBase_fold_none (I : PI) (g : List ℕ) : ∀ (P : List (List ℕ × ℕ)) (o : Option (List ℕ)),
    (∀ q ∈ P, ¬ q.1.all g.contains = true) → P.foldl (PPBase_f I g) o = o := by
  intro P
  induction P with
  | nil => intro o _; rfl
  | cons p P ih =>
    intro o h
    have hp : PPBase_f I g o p = o := by
      unfold PPBase_f
      rw [if_neg (h p (by simp))]
    rw [List.foldl_cons, hp]
    exact ih o (fun q hq => h q (by simp [hq]))

theorem PPBase_step (I : PI) (g : List ℕ) (p : List ℕ × ℕ) (Q : List (List ℕ × ℕ))
    (hp : p.1 = (piSets I).getD p.2 [] ∧ p.2 < (piSets I).length)
    (o : Option (List ℕ)) (h : PPBase_Inv I g Q o) :
    PPBase_Inv I g (Q ++ [p]) (PPBase_f I g o p) := by
  unfold PPBase_Inv at h ⊢
  obtain ⟨h1, h2⟩ := h
  unfold PPBase_f
  by_cases hg : p.1.all g.contains = true
  · rw [if_pos hg]
    have hgood : PPBase_good I g p.2 := by
      refine ⟨hp.2, ?_⟩
      have := (PPBase_all_iff _ _).1 hg
      rw [← hp.1]; exact this
    refine ⟨fun hn => ?_, fun G hG => ?_⟩
    · exfalso
      cases o with
      | none => simp [better] at hn
      | some G' =>
        simp only [better] at hn
        split_ifs at hn
    · cases o with
      | none =>
        simp only [better] at hG
        cases hG
        refine ⟨p.2, rfl, hgood, fun q hq hgq => ?_⟩
        rw [List.mem_append, List.mem_singleton] at hq
        rcases hq with hq | rfl
        · exact absurd hgq (h1 rfl q hq)
        · exact le_refl _
      | some G' =>
        obtain ⟨j, rfl, hjgood, hdom⟩ := h2 G' rfl
        simp only [better] at hG
        split_ifs at hG with hlt
        · cases hG
          refine ⟨p.2, rfl, hgood, fun q hq hgq => ?_⟩
          rw [List.mem_append, List.mem_singleton] at hq
          rcases hq with hq | rfl
          · exact le_trans (hdom q hq hgq) hlt.le
          · exact le_refl _
        · cases hG
          refine ⟨j, rfl, hjgood, fun q hq hgq => ?_⟩
          rw [List.mem_append, List.mem_singleton] at hq
          rcases hq with hq | rfl
          · exact hdom q hq hgq
          · exact not_lt.1 hlt
  · rw [if_neg hg]
    refine ⟨fun hn q hq => ?_, fun G hG => ?_⟩
    · rw [List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact h1 hn q hq
      · exact hg
    · obtain ⟨j, rfl, hjgood, hdom⟩ := h2 G hG
      refine ⟨j, rfl, hjgood, fun q hq hgq => ?_⟩
      rw [List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact hdom q hq hgq
      · exact absurd hgq hg

theorem PPBase_fold (I : PI) (g : List ℕ) : ∀ (P : List (List ℕ × ℕ)),
    (∀ p ∈ P, p.1 = (piSets I).getD p.2 [] ∧ p.2 < (piSets I).length) →
    ∀ (Q : List (List ℕ × ℕ)) (o : Option (List ℕ)), PPBase_Inv I g Q o →
      PPBase_Inv I g (Q ++ P) (P.foldl (PPBase_f I g) o) := by
  intro P
  induction P with
  | nil => intro _ Q o h; simpa using h
  | cons p P ih =>
    intro hP Q o h
    rw [List.foldl_cons, show Q ++ (p :: P) = (Q ++ [p]) ++ P by simp]
    exact ih (fun p' hp' => hP p' (List.mem_cons_of_mem _ hp')) (Q ++ [p]) _
      (PPBase_step I g p Q (hP p (by simp)) o h)

theorem PPBase_spec (I : PI) (g : List ℕ) :
    (ppBase I g = none ↔ ∀ F, (toSP I).IsPackIn g.toFinset F → F.card ≠ 1) ∧
      ∀ l, ppBase I g = some l → l.Pairwise (· < ·) ∧ (toSP I).IsPreferred 1 g.toFinset l.toFinset := by
  have H := PPBase_fold I g (piSets I).zipIdx (PPBase_zip I) [] none
    ⟨fun _ q hq => by simp at hq, fun G hG => by cases hG⟩
  rw [List.nil_append] at H
  have H' : PPBase_Inv I g (piSets I).zipIdx (ppBase I g) := H
  obtain ⟨H1, H2⟩ := H'
  constructor
  · constructor
    · intro hn F hF hc
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hc
      have hgi := (PPBase_single I g i).1 hF
      have hq := H1 hn (((piSets I).getD i [], i)) (PPBase_mem I i hgi.1)
      exact hq ((PPBase_all_iff _ _).2 hgi.2)
    · intro H
      show (piSets I).zipIdx.foldl (PPBase_f I g) none = none
      refine PPBase_fold_none I g _ none ?_
      rintro ⟨x, i⟩ hq hgq
      obtain ⟨hA, hB⟩ := PPBase_zip I (x, i) hq
      simp only at hA hB hgq
      have hgd : PPBase_good I g i := by
        refine ⟨hB, ?_⟩
        rw [← hA]
        exact (PPBase_all_iff _ _).1 hgq
      have := H ({i} : Finset ℕ) ((PPBase_single I g i).2 hgd) (Finset.card_singleton i)
      exact this
  · intro l hl
    obtain ⟨j, rfl, hjgood, hdom⟩ := H2 l hl
    refine ⟨List.pairwise_singleton _ _, ?_⟩
    rw [show ([j] : List ℕ).toFinset = {j} by simp]
    unfold SPInst.IsPreferred
    refine ⟨(PPBase_single I g j).2 hjgood, by simp, ?_⟩
    intro F' hF' hc'
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hc'
    have hi := (PPBase_single I g i).1 hF'
    have key := hdom ((piSets I).getD i [], i) (PPBase_mem I i hi.1)
      ((PPBase_all_iff _ _).2 hi.2)
    rw [PPBase_omega_single I i hi.1, PPBase_omega_single I j hjgood.1]
    exact key

end RingCSP.Sparse2
