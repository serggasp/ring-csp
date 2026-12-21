module

public import RingCSP.Costs.LinBitDefs
public import RingCSP.Costs.LMShape
import RingCSP.Group2.MpsBonds

@[expose] public section

namespace RingCSP.Costs.Lin

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecCosts RingCSP.Group2.Mps

private def LMChain_bvN (r : ℕ) (β : Fin (r - 1) → Fin 2) (j : ℕ) : ℕ :=
  if h : 1 ≤ j ∧ j < r then (β ⟨j - 1, by omega⟩ : ℕ) else 0

private theorem LMChain_forward (r : ℕ) (β : Fin (r - 1) → Fin 2) (sat : ℕ → Prop)
    (hC : ∀ i < r, ((i + 1 = r ∨ LMChain_bvN r β (i + 1) = 1) ↔ (LMChain_bvN r β i = 1 ∨ sat i))) :
    ∀ k, k + 1 < r → (LMChain_bvN r β (k + 1) = 1 ↔ ∃ j ≤ k, sat j) := by
  intro k
  induction k with
  | zero =>
    intro hk
    have := hC 0 (by omega)
    have h0 : LMChain_bvN r β 0 = 0 := by simp [LMChain_bvN]
    rw [h0] at this
    constructor
    · intro h; exact ⟨0, le_rfl, by tauto⟩
    · rintro ⟨j, hj, hs⟩
      have : j = 0 := by omega
      subst this; have := (hC 0 (by omega)).2; rw [h0] at this
      rcases this (Or.inr hs) with h | h
      · omega
      · exact h
  | succ k ih =>
    intro hk
    have h := hC (k + 1) (by omega)
    have h' : (k + 1 + 1 = r ∨ LMChain_bvN r β (k + 1 + 1) = 1) ↔ LMChain_bvN r β (k + 1 + 1) = 1 := by
      constructor
      · rintro (h | h)
        · omega
        · exact h
      · exact Or.inr
    rw [h', ih (by omega)] at h
    rw [h]
    constructor
    · rintro (⟨j, hj, hs⟩ | hs)
      · exact ⟨j, by omega, hs⟩
      · exact ⟨k + 1, le_rfl, hs⟩
    · rintro ⟨j, hj, hs⟩
      by_cases hjk : j ≤ k
      · exact Or.inl ⟨j, hjk, hs⟩
      · have : j = k + 1 := by omega
        subst this; exact Or.inr hs

private theorem LMChain_ite {R : Type} {A B : Prop} {i1 : Decidable A} {i2 : Decidable B} (h : A ↔ B)
    (x y : R) : @ite R A i1 x y = @ite R B i2 x y := by
  by_cases hB : B
  · rw [if_pos (h.2 hB), if_pos hB]
  · rw [if_neg (fun hA => hB (h.1 hA)), if_neg hB]

open Classical in
private noncomputable def LMChain_fac (R : Type) [CommRing R] (r : ℕ) (β : Fin (r - 1) → Fin 2) (sat : ℕ → Prop) (i : Fin r) : R :=
  if ((i.1 + 1 = r ∨ LMChain_bvN r β (i.1 + 1) = 1) ↔ (LMChain_bvN r β i.1 = 1 ∨ sat i.1)) then (1 : R) else 0

open Classical in
private theorem LMChain_sum (R : Type) [CommRing R] (r : ℕ) (hr : 1 ≤ r) (sat : ℕ → Prop) :
    (∑ β : Fin (r - 1) → Fin 2, ∏ i : Fin r, LMChain_fac R r β sat i) =
      (if ∃ i < r, sat i then 1 else 0) := by
  classical
  let βs : Fin (r - 1) → Fin 2 := fun k => if ∃ j ≤ k.1, sat j then 1 else 0
  have hbs : ∀ j, (LMChain_bvN r βs j = 1 ↔ (1 ≤ j ∧ j < r ∧ ∃ i ≤ j - 1, sat i)) := by
    intro j
    unfold LMChain_bvN
    by_cases h : 1 ≤ j ∧ j < r
    · rw [dif_pos h]
      simp only [βs]
      split_ifs with h2 <;> simp_all
    · rw [dif_neg h]
      constructor
      · intro h; omega
      · intro h'; exact absurd ⟨h'.1, h'.2.1⟩ h
  have key : ∀ β : Fin (r - 1) → Fin 2,
      (∀ i ∈ (Finset.univ : Finset (Fin r)),
        ((i.1 + 1 = r ∨ LMChain_bvN r β (i.1 + 1) = 1) ↔ (LMChain_bvN r β i.1 = 1 ∨ sat i.1))) ↔
      (β = βs ∧ ∃ i < r, sat i) := by
    intro β
    constructor
    · intro hC
      have hC' : ∀ i < r, ((i + 1 = r ∨ LMChain_bvN r β (i + 1) = 1) ↔ (LMChain_bvN r β i = 1 ∨ sat i)) :=
        fun i hi => hC ⟨i, hi⟩ (Finset.mem_univ _)
      have hf := LMChain_forward r β sat hC'
      have hβ : β = βs := by
        funext k
        have hk := k.2
        have e1 := hf k.1 (by omega)
        have e2 : (β k : ℕ) = LMChain_bvN r β (k.1 + 1) := by
          unfold LMChain_bvN; rw [dif_pos ⟨by omega, by omega⟩]
          exact congrArg (fun t => (β t : ℕ)) (Fin.ext (by simp))
        apply Fin.ext
        simp only [βs]
        have hlt := (β k).2
        split_ifs with h3
        · have : (β k : ℕ) = 1 := by rw [e2, e1]; exact h3
          simp; omega
        · simp; have : ¬ ((β k : ℕ) = 1) := by rw [e2, e1]; exact h3
          omega
      refine ⟨hβ, ?_⟩
      have hl := (hC' (r - 1) (by omega)).1 (Or.inl (by omega))
      rcases hl with h | h
      · have hr2 : 1 ≤ r - 1 := by
          by_contra hcon; unfold LMChain_bvN at h; rw [dif_neg (by omega)] at h; omega
        obtain ⟨j, hj, hs⟩ := (hf (r - 1 - 1) (by omega)).1 (by rwa [show r - 1 - 1 + 1 = r - 1 by omega])
        exact ⟨j, by omega, hs⟩
      · exact ⟨r - 1, by omega, h⟩
    · rintro ⟨rfl, ⟨j, hj, hs⟩⟩ i _
      have hi := i.2
      rw [hbs, hbs]
      by_cases hir : i.1 + 1 = r
      · simp only [hir, true_or, true_iff]
        by_cases hji : j = i.1
        · subst hji; exact Or.inr hs
        · exact Or.inl ⟨by omega, by omega, j, by omega, hs⟩
      · constructor
        · rintro (h | ⟨_, _, k, hk, hs'⟩)
          · omega
          · by_cases hki : k = i.1
            · subst hki; exact Or.inr hs'
            · exact Or.inl ⟨by omega, by omega, k, by omega, hs'⟩
        · rintro (⟨_, _, k, hk, hs'⟩ | hs')
          · exact Or.inr ⟨by omega, by omega, k, by omega, hs'⟩
          · exact Or.inr ⟨by omega, by omega, i.1, by omega, hs'⟩
  simp only [LMChain_fac, Finset.prod_boole]
  simp_rw [key]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  by_cases hE : ∃ i < r, sat i
  · rw [if_pos hE]
    have : Finset.univ.filter (fun β : Fin (r - 1) → Fin 2 => β = βs ∧ ∃ i < r, sat i) = {βs} := by
      ext β; simp [hE]
    rw [this]; simp
  · rw [if_neg hE]
    have : Finset.univ.filter (fun β : Fin (r - 1) → Fin 2 => β = βs ∧ ∃ i < r, sat i) = ∅ := by
      ext β; simp [hE]
    rw [this]; simp

theorem constraintFn_lH_clause (n s : ℕ) (F : List (List (ℕ × Bool))) (a : Fin s → Fin n → ℕ)
    (hv : ∀ cl ∈ F, ∀ l ∈ cl, l.1 < n) (hnd : ∀ cl ∈ F, (cl.map Prod.fst).Nodup)
    (c : Fin (lM n (occ F)).S.m) (hc : n ≤ (c : ℕ)) (hne : F.getD (c - n) [] ≠ [])
    (φ : (lM n (occ F)).S.FullAssign) :
    (lM n (occ F)).constraintFn (lH n s (occ F) (polOf F) a) c φ =
      if ∃ l ∈ F.getD (c - n) [], ∃ h : l.1 < n, decide ((φ ⟨l.1, h⟩ : ℕ) = 1) = l.2 then 1
      else 0 := by
  rw [constraintFn_eq_sum_bonds]
  have hbv : ∀ (β : Fin ((lM n (occ F)).arity c - 1) → Fin 2) j hj,
      ((bondValB (lM n (occ F)) c β j hj : ℕ)) = LMChain_bvN ((lM n (occ F)).arity c) β j := by
    intro β j hj
    unfold bondValB LMChain_bvN
    split_ifs <;> rfl
  set r := (lM n (occ F)).arity c with hr
  set cl := F.getD (c - n) [] with hcl
  have hL : ((lM n (occ F)).ord c).map Fin.val = cl.map Prod.fst := by
    have h1 : n + ((c : ℕ) - n) < n + (occ F).length := by have := c.2; simp only [lM] at this; omega
    have := ordL_clause n F hv hnd ((c : ℕ) - n) h1
    have hc' : c = ⟨n + ((c : ℕ) - n), h1⟩ := Fin.ext (by simp; omega)
    rw [hc']; exact this
  have hrl : r = cl.length := by
    have := congrArg List.length hL; simpa using this
  have hget : ∀ j (hj : j < r), ((((lM n (occ F)).ord c).get ⟨j, hj⟩ : Fin n) : ℕ) = (cl[j]'(by omega)).1 := by
    intro j hj
    have := congrArg (fun L => L[j]?) hL
    simp only [List.getElem?_map] at this
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at this
    simpa using this
  have hpol : ∀ j (hj : j < r), polOf F (c - n) j = (cl[j]'(by omega)).2 := by
    intro j hj
    simp only [polOf, ← hcl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < cl.length by omega)]
    rfl
  obtain ⟨sat, hsat⟩ : ∃ sat : ℕ → Prop, sat = fun j => ∃ h : j < r,
      (((φ (((lM n (occ F)).ord c).get ⟨j, h⟩)) : ℕ) = 1 ↔ polOf F (c - n) j = true) := ⟨_, rfl⟩
  have hfac : ∀ (β : Fin (r - 1) → Fin 2) (i : Fin r),
      lH n s (occ F) (polOf F) a (qOfB (lM n (occ F)) φ c β i) =
        LMChain_fac (MvPolynomial (Fin s) ℤ) r β sat i := by
    intro β i
    unfold lH qOfB LMChain_fac
    simp only [dif_neg (show ¬ (c : ℕ) < n by omega), hbv]
    refine LMChain_ite ?_ _ _
    refine iff_of_eq (congrArg _ (propext (or_congr Iff.rfl ?_)))
    rw [hsat]
    exact ⟨fun h => ⟨i.2, h⟩, fun ⟨_, h⟩ => h⟩
  refine Eq.trans (Fintype.sum_congr _ _ (fun β => Fintype.prod_congr _ _ (fun i => hfac β i))) ?_
  have hr1 : 1 ≤ r := by
    rw [hrl]; exact List.length_pos_iff.mpr hne
  refine Eq.trans (LMChain_sum _ r hr1 sat) ?_
  refine LMChain_ite ?_ _ _
  rw [hsat]
  constructor
  · rintro ⟨j, hj, hj', hs⟩
    refine ⟨cl[j]'(by omega), List.getElem_mem _, ?_, ?_⟩
    · rw [← hget j hj]; exact (((lM n (occ F)).ord c).get ⟨j, hj⟩).2
    · have e : (⟨(cl[j]'(by omega)).1, by rw [← hget j hj]; exact (((lM n (occ F)).ord c).get ⟨j, hj⟩).2⟩ : Fin (lM n (occ F)).S.n)
          = ((lM n (occ F)).ord c).get ⟨j, hj⟩ := Fin.ext (hget j hj).symm
      rw [e, ← hpol j hj]
      cases hb : polOf F (c - n) j <;> simp only [hb] at hs ⊢ <;> simpa using hs
  · rintro ⟨l, hl, hln, hd⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    have hjr : j < r := by omega
    refine ⟨j, hjr, hjr, ?_⟩
    have e : (⟨(cl[j]'hj).1, hln⟩ : Fin (lM n (occ F)).S.n) = ((lM n (occ F)).ord c).get ⟨j, hjr⟩ := Fin.ext (hget j hjr).symm
    rw [e, ← hpol j hjr] at hd
    rw [← hd]; simp

end RingCSP.Costs.Lin
