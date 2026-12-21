module

public import RingCSP.WR.WRDefs

@[expose] public section

namespace RingCSP.WR

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate Finset
open Groundwork Groundwork.Prog PaddedDescent.F VariableBound VariableBound.Net
open ClauseBound.ParityChecks (LD Vof)
open PaddedDescent.F.Mark (qv WfL occ)

namespace Unary

variable (I : WRInst)

/-- The forced values of the `y`-variables. -/
private noncomputable def WRM1_yv (φ : Fin I.n → Bool) : Fin (ys I).length → Bool :=
  fun j => decide (∀ x : I.scope ((ys I)[j]).1, φ x = ((ys I)[j]).2 x)

private theorem WRM1_ext_left (φ : Fin I.n → Bool) (y : Fin (ys I).length → Bool)
    (x : Fin I.n) : Mark.ext (n := nU I) (Fin.append φ y) x.val = φ x := by
  unfold Mark.ext
  have h : x.val < nU I := by unfold nU; omega
  simp only [h, ↓reduceDIte]
  exact Fin.append_left φ y x

private theorem WRM1_ext_right (φ : Fin I.n → Bool) (y : Fin (ys I).length → Bool)
    (j : Fin (ys I).length) : Mark.ext (n := nU I) (Fin.append φ y) (I.n + j.val) = y j := by
  unfold Mark.ext
  have h : I.n + j.val < nU I := by unfold nU; omega
  simp only [h, ↓reduceDIte]
  exact Fin.append_right φ y j

private theorem WRM1_yCl_iff (φ : Fin I.n → Bool) (σ : Fin (nU I) → Bool) (Y : ℕ) (q : I.Query)
    (hφ : ∀ x : Fin I.n, Mark.ext σ x.val = φ x) :
    (∀ C ∈ yCl I Y q, ∃ l ∈ C, Mark.ext σ l.1 = l.2) ↔
      Mark.ext σ Y = decide (∀ x : I.scope q.1, φ x = q.2 x) := by
  have hl : ∀ l, l ∈ lits I q ↔ ∃ x : I.scope q.1, (x.1.val, q.2 x) = l := by
    intro l; simp [lits]
  unfold yCl
  constructor
  · intro H
    have H1 : ∀ x : I.scope q.1, Mark.ext σ Y = false ∨ φ x = q.2 x := by
      intro x
      obtain ⟨l, hl', he⟩ := H [(Y, false), (x.1.val, q.2 x)]
        (List.mem_append_left _ (List.mem_map.2 ⟨_, (hl _).2 ⟨x, rfl⟩, rfl⟩))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl'
      rcases hl' with rfl | rfl
      · exact Or.inl he
      · exact Or.inr ((hφ _).symm.trans he)
    obtain ⟨l, hl', he⟩ := H _ (List.mem_append_right _ (List.mem_singleton_self _))
    rcases List.mem_cons.1 hl' with rfl | hl'
    · rw [he]; symm; rw [decide_eq_true_iff]; intro x
      rcases H1 x with h | h
      · rw [he] at h; exact absurd h (by simp)
      · exact h
    · obtain ⟨l', hl'', rfl⟩ := List.mem_map.1 hl'
      obtain ⟨x, rfl⟩ := (hl _).1 hl''
      have hx : φ x ≠ q.2 x := by
        intro h; simp only at he; rw [hφ, h] at he; simp at he
      rcases H1 x with h | h
      · rw [h]; symm; rw [decide_eq_false_iff_not]; exact fun h' => hx (h' x)
      · exact absurd h hx
  · intro H C hC
    rcases List.mem_append.1 hC with hC | hC
    · obtain ⟨l, hl', rfl⟩ := List.mem_map.1 hC
      obtain ⟨x, rfl⟩ := (hl _).1 hl'
      by_cases hx : φ x = q.2 x
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), (hφ _).trans hx⟩
      · refine ⟨_, List.mem_cons_self .., ?_⟩
        simp only [H, decide_eq_false_iff_not]
        exact fun h => hx (h x)
    · rw [List.mem_singleton] at hC; subst hC
      by_cases hall : ∀ x : I.scope q.1, φ x = q.2 x
      · exact ⟨_, List.mem_cons_self .., by simp [H, hall]⟩
      · push Not at hall
        obtain ⟨x, hx⟩ := hall
        refine ⟨(x.1.val, !q.2 x), List.mem_cons_of_mem _
          (List.mem_map.2 ⟨_, (hl _).2 ⟨x, rfl⟩, rfl⟩), ?_⟩
        simp only [hφ]
        cases h1 : φ x <;> cases h2 : q.2 x <;> simp_all

private theorem WRM1_sat_iff (φ : Fin I.n → Bool) (y : Fin (ys I).length → Bool) :
    SatF (n := nU I) (ψU I) (Fin.append φ y) ↔ I.Sat φ ∧ y = WRM1_yv I φ := by
  have hφ := WRM1_ext_left I φ y
  unfold SatF ψU
  rw [List.forall_mem_append]
  apply and_congr
  · unfold WRInst.Sat
    simp [List.mem_map, hφ]
  · have hB : (∀ C ∈ (ys I).zipIdx.flatMap (fun p => yCl I (I.n + p.2) p.1),
        ∃ l ∈ C, Mark.ext (n := nU I) (Fin.append φ y) l.1 = l.2) ↔
        ∀ j : Fin (ys I).length, ∀ C ∈ yCl I (I.n + j.val) (ys I)[j],
          ∃ l ∈ C, Mark.ext (n := nU I) (Fin.append φ y) l.1 = l.2 := by
      constructor
      · intro H j C hC
        refine H C (List.mem_flatMap.2 ⟨((ys I)[j], j.val), ?_, hC⟩)
        rw [List.mem_zipIdx_iff_getElem?]; simp
      · intro H C hC
        obtain ⟨p, hp, hC⟩ := List.mem_flatMap.1 hC
        rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at hp
        obtain ⟨hlt, he⟩ := hp
        have := H ⟨p.2, hlt⟩
        simp only [Fin.getElem_fin, he] at this
        exact this C hC
    rw [hB, funext_iff]
    apply forall_congr'
    intro j
    rw [WRM1_yCl_iff I φ _ _ _ hφ, WRM1_ext_right]
    rfl

private theorem WRM1_uw (R : Type) [CommRing R] (f : I.Vals R) (φ : Fin I.n → Bool)
    (y : Fin (ys I).length → Bool) :
    uw (I.oracle f) (wU I) (n := nU I) (Fin.append φ y) =
      ∏ j : Fin (ys I).length, if y j then I.oracle f (ys I)[j] else 1 := by
  unfold uw
  show ∏ v : Fin (I.n + (ys I).length), _ = _
  rw [Fin.prod_univ_add]
  have h1 : ∀ i : Fin I.n, (wU I (Fin.castAdd _ i) (Fin.append φ y (Fin.castAdd _ i))).ev
      (I.oracle f) = 1 := by
    intro i
    simp [wU, WE.ev]
  rw [Finset.prod_congr rfl (fun i _ => h1 i), Finset.prod_const_one, one_mul]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [Fin.append_right]
  have hj : (Fin.natAdd I.n j : Fin (nU I)).val - I.n = j.val := by simp
  have hn : ¬ (Fin.natAdd I.n j : Fin (nU I)).val < I.n := by simp
  unfold wU
  simp only [hn, ↓reduceIte, hj]
  cases y j
  · simp [WE.ev]
  · simp [WE.ev]

private theorem WRM1_prod (R : Type) [CommRing R] (f : I.Vals R) (φ : Fin I.n → Bool) :
    (∏ j : Fin (ys I).length, if WRM1_yv I φ j then I.oracle f (ys I)[j] else 1) =
      ∏ c, if (I.scope c).Nonempty then f c (fun x => φ x) else 1 := by
  classical
  let g : I.Query → R := fun q => if (fun x : I.scope q.1 => φ x) = q.2 then f q.1 q.2 else 1
  have hL : (∏ j : Fin (ys I).length, if WRM1_yv I φ j then I.oracle f (ys I)[j] else 1) =
      ∏ j : Fin (ys I).length, g (ys I)[j] := by
    refine Finset.prod_congr rfl (fun j _ => ?_)
    simp only [WRM1_yv, g, decide_eq_true_eq, funext_iff, WRInst.oracle]
  rw [hL]
  simp only [Fin.getElem_fin]
  rw [Fin.prod_univ_fun_getElem, ys, Finset.prod_map_toList, Finset.prod_filter,
    Fintype.prod_sigma]
  refine Finset.prod_congr rfl (fun c _ => ?_)
  split_ifs with hc
  · simp
  · simp

end Unary

theorem unary_Z (I : WRInst) (R : Type) [CommRing R] (f : I.Vals R) :
    I.Z R f = Unary.cU I R f * ZW R (I.oracle f) (Unary.nU I) (Unary.ψU I) (Unary.wU I) := by
  classical
  have hZW : ZW R (I.oracle f) (Unary.nU I) (Unary.ψU I) (Unary.wU I) =
      ∑ φ : Fin I.n → Bool, if I.Sat φ then
        ∏ c, (if (I.scope c).Nonempty then f c (fun x => φ x) else 1) else 0 := by
    unfold ZW
    show ∑ σ : Fin (I.n + (Unary.ys I).length) → Bool, _ = _
    rw [← (Fin.appendEquiv I.n (Unary.ys I).length).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun φ _ => ?_)
    have e : ∀ y, (Fin.appendEquiv I.n (Unary.ys I).length) (φ, y) = Fin.append φ y := by
      intro y; funext a; simp [Fin.appendEquiv_apply]
    simp only [e]
    trans ∑ y, if y = Unary.WRM1_yv I φ then
      (if I.Sat φ then uw (I.oracle f) (Unary.wU I) (n := Unary.nU I) (Fin.append φ y) else 0)
      else 0
    · refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [Unary.WRM1_sat_iff]
      by_cases h1 : I.Sat φ <;> by_cases h2 : y = Unary.WRM1_yv I φ <;> simp [h1, h2]
    · rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      split_ifs
      · rw [Unary.WRM1_uw, Unary.WRM1_prod]
      · rfl
  rw [hZW, Finset.mul_sum]
  unfold WRInst.Z
  refine Finset.sum_congr rfl (fun φ _ => ?_)
  split_ifs
  · unfold Unary.cU
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun c _ => ?_)
    by_cases hc : I.scope c = ∅
    · have hne : ¬ (I.scope c).Nonempty := by rw [hc]; simp
      have e1 : (if I.scope c = ∅ then f c (fun _ => false) else 1) = f c (fun _ => false) := by
        simp only [hc, ↓reduceIte]
      have e2 : (if (I.scope c).Nonempty then f c (fun x => φ x) else 1) = 1 := by
        simp only [hne, ↓reduceIte]
      rw [e1, e2, mul_one]
      congr 1
      funext x
      have hx := x.2
      simp [hc] at hx
    · have hne : (I.scope c).Nonempty := Finset.nonempty_iff_ne_empty.2 hc
      simp only [hc, hne, ↓reduceIte, one_mul]
  · simp

end RingCSP.WR
