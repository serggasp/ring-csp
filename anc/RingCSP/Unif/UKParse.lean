module

public import RingCSP.Unif.UKDefs
public import RingCSP.Unif.SWidth

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup2 RingCSP.Rcsp Groundwork

private theorem UKParse_scope (S : Shape) (c : Fin S.m) :
    (sdata S).scope c.1 = (scopeList S c).map Fin.val := by
  simp [SData.scope, sdata, List.getD_eq_getElem?_getD]

private theorem UKParse_main (S : Shape) (P : List (RingCSP.Rcsp.OInstr UO))
    (hP : ∀ i ∈ P, LeafOK S i) :
    ∀ f, (P.flatMap onats).length ≤ f → parseInstrs (sdata S) f (P.flatMap onats) = P := by
  induction P with
  | nil => intro f _; cases f <;> simp [parseInstrs]
  | cons i P' ih =>
    intro f hf
    have hi : LeafOK S i := hP i (List.mem_cons_self)
    have hP' : ∀ j ∈ P', LeafOK S j := fun j hj => hP j (List.mem_cons_of_mem _ hj)
    rw [List.flatMap_cons] at hf ⊢
    cases i with
    | zero =>
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [onats] at hf; omega⟩
      simp only [onats, List.cons_append, List.nil_append] at hf ⊢
      rw [parseInstrs, ih hP' g (by simp only [List.length_cons] at hf; omega)]
    | one =>
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [onats] at hf; omega⟩
      simp only [onats, List.cons_append, List.nil_append] at hf ⊢
      rw [parseInstrs, ih hP' g (by simp only [List.length_cons] at hf; omega)]
    | neg a =>
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [onats] at hf; omega⟩
      simp only [onats, List.cons_append, List.nil_append] at hf ⊢
      rw [parseInstrs, ih hP' g (by simp only [List.length_cons] at hf; omega)]
    | add a b =>
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [onats] at hf; omega⟩
      simp only [onats, List.cons_append, List.nil_append] at hf ⊢
      rw [parseInstrs, ih hP' g (by simp only [List.length_cons] at hf; omega)]
    | mul a b =>
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [onats] at hf; omega⟩
      simp only [onats, List.cons_append, List.nil_append] at hf ⊢
      rw [parseInstrs, ih hP' g (by simp only [List.length_cons] at hf; omega)]
    | eval q =>
      obtain ⟨k, ys⟩ := q
      have hi' : ∃ h : k < S.m, List.Forall₂ (fun y x => y < S.dom x) ys (scopeList S ⟨k, h⟩) := hi
      obtain ⟨hk, hys⟩ := hi'
      have hsc : (sdata S).scope k = (scopeList S ⟨k, hk⟩).map Fin.val :=
        UKParse_scope S ⟨k, hk⟩
      have hlen : ((sdata S).scope k).length = ys.length := by
        rw [hsc, List.length_map, hys.length_eq]
      obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by simp [onats] at hf; omega⟩
      simp only [onats, List.cons_append] at hf ⊢
      rw [parseInstrs]
      have ht : (ys ++ (P'.flatMap onats)).take ((sdata S).scope k).length = ys := by
        rw [hlen]; exact List.take_left' rfl
      have hd : (ys ++ (P'.flatMap onats)).drop ((sdata S).scope k).length
          = P'.flatMap onats := by
        rw [hlen]; exact List.drop_left' rfl
      rw [ht, hd, ih hP' g (by simp only [List.length_cons, List.length_append] at hf; omega)]

/-- **K10.** -/
theorem parseInstrs_onats (S : Shape) (P : List (RingCSP.Rcsp.OInstr UO)) (hP : ∀ i ∈ P, LeafOK S i) :
    parseInstrs (sdata S) (P.flatMap onats).length (P.flatMap onats) = P :=
  UKParse_main S P hP _ le_rfl

end RingCSP.Unif
