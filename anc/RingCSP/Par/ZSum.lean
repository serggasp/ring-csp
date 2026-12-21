module

public import RingCSP.Par.ParDefs

@[expose] public section

namespace RingCSP.Par

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecParity

theorem wrZ_eq {n : ℕ} (I : PInst n) {R : Type} [CommRing R] (u : Fin n → R) :
    (toWR I).Z R (uVals I u) = ∑ X : Finset (Fin n), (I.extCount X : R) * ∏ v ∈ X, u v := by
  classical
  have hL : (toWR I).Z R (uVals I u) = ∑ φ : Fin I.N → Bool,
      if I.Sat φ then ∏ v ∈ Finset.univ.filter (fun v => φ (I.xv v) = true), u v else 0 := by
    unfold WRInst.Z
    refine Finset.sum_congr rfl fun φ _ => ?_
    by_cases hs : I.Sat φ
    · have hs' : (toWR I).Sat φ := hs
      rw [if_pos hs', if_pos hs, Finset.prod_filter]
      refine Finset.prod_congr rfl fun v _ => ?_
      by_cases h : φ (I.xv v) = true <;> simp [uVals, h]
    · have hs' : ¬ (toWR I).Sat φ := hs
      rw [if_neg hs', if_neg hs]
  have hR : ∀ X : Finset (Fin n), (I.extCount X : R) * ∏ v ∈ X, u v = ∑ φ : Fin I.N → Bool,
      if (∀ v, φ (I.xv v) = decide (v ∈ X)) ∧ I.Sat φ then ∏ v ∈ X, u v else 0 := by
    intro X
    unfold PInst.extCount
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun φ _ => ?_
    by_cases h : (∀ v, φ (I.xv v) = decide (v ∈ X)) ∧ I.Sat φ <;> simp [h]
  rw [hL]
  simp_rw [hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun φ _ => ?_
  by_cases hs : I.Sat φ
  · rw [Finset.sum_eq_single (Finset.univ.filter fun v => φ (I.xv v) = true)]
    · rw [if_pos hs]
      have : (∀ v, φ (I.xv v) = decide (v ∈ Finset.univ.filter fun v => φ (I.xv v) = true)) := by
        intro v; by_cases h : φ (I.xv v) = true <;> simp [h]
      rw [if_pos ⟨this, hs⟩]
    · intro X _ hX
      rw [if_neg]
      rintro ⟨h1, _⟩
      apply hX
      ext v
      rw [Finset.mem_filter]
      have := h1 v
      by_cases h : v ∈ X <;> simp_all
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [hs]

end RingCSP.Par
