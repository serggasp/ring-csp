module

public import RingCSP.Rcsp.OneBit

@[expose] public section

namespace RingCSP.Rcsp.Cross

/-- Expansion of the test `T` as a sum over all subsets `S` of the coordinates. -/
private theorem T_eq_sum_term {lam : ℕ} (x y u v : Word lam) :
    T x y u v = ∑ S : Finset (Fin lam), term S x y u v := by
  have h1 : T x y u v = ∏ i, (if x i = v i ∧ y i = u i then (1 : ℤ) else 0) := by
    simp only [T, Finset.prod_boole, Finset.mem_univ, true_implies, funext_iff, forall_and]
  have h2 : ∀ i, (if x i = v i ∧ y i = u i then (1 : ℤ) else 0)
      = D1 (x i) (y i) (u i) (v i) + D0 (x i) (y i) (u i) (v i) := fun i => by
    rw [onebit]; ring
  rw [h1, Finset.prod_congr rfl (fun i _ => h2 i), Finset.prod_add, Finset.powerset_univ]
  apply Finset.sum_congr rfl
  intro S _
  simp only [term, Finset.compl_eq_univ_sdiff]

/-- Item `it:split`: `T = T_row + T_col`. -/
theorem T_eq_add {lam : ℕ} (x y u v : Word lam) : T x y u v = Trow x y u v + Tcol x y u v := by
  have key := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin lam)))
    (fun S : Finset (Fin lam) => lam ≤ 2 * S.card) (fun S => term S x y u v)
  have hf : (Finset.univ.filter fun S : Finset (Fin lam) => ¬ (lam ≤ 2 * S.card))
      = Finset.univ.filter fun S : Finset (Fin lam) => 2 * S.card < lam :=
    Finset.filter_congr (fun S _ => not_le)
  rw [hf] at key
  rw [T_eq_sum_term]
  unfold Trow Tcol
  exact key.symm

end RingCSP.Rcsp.Cross
