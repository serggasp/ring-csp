module

public import RingCSP.TspRand.RDefs
public import RingCSP.TspRand.RCoefCard
public import RingCSP.TspRand.RParityHam
public import RingCSP.TspRand.RParityEven

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp

/-- A Hamiltonian-orbit successor function on at least two vertices is a bijection. -/
private theorem RParity_bij (P : Digraph) (hn : 2 ≤ P.n) (s : Fin P.n → Fin P.n)
    (hs : ∀ v w : Fin P.n, ∃ j : ℕ, s^[j] v = w) : Function.Bijective s := by
  have hsurj : Function.Surjective s := by
    intro u
    obtain ⟨v, hvu⟩ : ∃ v : Fin P.n, v ≠ u := by
      by_cases h : (u : ℕ) = 0
      · exact ⟨⟨1, by omega⟩, fun e => by rw [← e] at h; simp at h⟩
      · exact ⟨⟨0, by omega⟩, fun e => by rw [← e] at h; simp at h⟩
    obtain ⟨j, hj⟩ := hs v u
    cases j with
    | zero => exact absurd (by simpa using hj : v = u) hvu
    | succ k =>
      refine ⟨s^[k] v, ?_⟩
      rw [← Function.iterate_succ_apply' s k v]
      exact hj
  exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

open scoped Classical in
/-- The contribution of one successor function `s` to the count, modulo 2. -/
private theorem RParity_fiber (P : Digraph) (hn : 2 ≤ P.n) (j : ℕ) (s : Fin P.n → Fin P.n) :
    (∑ κ : Fin P.n → Bool, if ColCover P s κ ∧ P.hamWt s = j then 1 else 0) % 2
      = (if P.IsHam s ∧ P.hamWt s = j then 1 else 0) % 2 := by
  classical
  have hn' : 1 ≤ P.n := by omega
  by_cases hw : P.hamWt s = j
  · simp only [hw, and_true]
    by_cases hc : (∀ v : Fin P.n, P.IsArc (v : ℕ) (s v : ℕ)) ∧ Function.Bijective s
    · have hcol : ∀ κ, ColCover P s κ ↔ ColOK s κ := fun κ => by
        unfold ColCover
        exact ⟨fun h => h.2.2, fun h => ⟨hc.1, hc.2, h⟩⟩
      simp only [hcol]
      by_cases ho : ∀ v w : Fin P.n, ∃ j : ℕ, s^[j] v = w
      · have hH : P.IsHam s := ⟨hc.1, ho⟩
        simp only [hH, ite_true]
        rw [show (∑ κ : Fin P.n → Bool, if ColOK s κ then 1 else 0)
            = (Finset.univ.filter fun κ : Fin P.n → Bool => ColOK s κ).card from
              (Finset.card_filter _ _).symm]
        rw [colourings_ham hn' s ho]
      · have hH : ¬ P.IsHam s := fun h => ho h.2
        simp only [hH, ite_false]
        rw [show (∑ κ : Fin P.n → Bool, if ColOK s κ then 1 else 0)
            = (Finset.univ.filter fun κ : Fin P.n → Bool => ColOK s κ).card from
              (Finset.card_filter _ _).symm]
        exact Nat.even_iff.mp (colourings_even hn' s hc.2 ho)
    · have hH : ¬ P.IsHam s := fun h => hc ⟨h.1, RParity_bij P hn s h.2⟩
      have hC : ∀ κ, ¬ ColCover P s κ := fun κ h => hc ⟨h.1, h.2.1⟩
      simp only [hC, hH, ite_false, Finset.sum_const_zero]
  · simp [hw]

/-- **M12.** -/
theorem rCoef_parity (P : Digraph) (hwf : P.WellFormed) (hn : 2 ≤ P.n) (j : ℕ) :
    rCoef P j % 2 = P.hamCount j % 2 := by
  classical
  rw [rCoef_eq_colCount P hwf hn j]
  unfold colCount Digraph.hamCount
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type,
    Finset.sum_nat_mod Finset.univ 2, Finset.sum_nat_mod Finset.univ 2
      (fun s : Fin P.n → Fin P.n => if P.IsHam s ∧ P.hamWt s = j then 1 else 0)]
  congr 1
  exact Finset.sum_congr rfl fun s _ => RParity_fiber P hn j s

end RingCSP.TspRand
