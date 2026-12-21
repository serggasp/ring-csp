module

public import RingCSP.Costs.LinBitDefs

@[expose] public section

namespace RingCSP.Costs.Lin

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecCosts RingCSP.Group2.Mps

theorem constraintFn_lH_unary (n s : ℕ) (sh : List (List ℕ)) (pol : ℕ → ℕ → Bool)
    (a : Fin s → Fin n → ℕ) (c : Fin (lM n sh).S.m) (hc : (c : ℕ) < n)
    (φ : (lM n sh).S.FullAssign) :
    (lM n sh).constraintFn (lH n s sh pol a) c φ =
      if (φ ⟨c, hc⟩ : ℕ) = 1 then MvPolynomial.monomial (colE a ⟨c, hc⟩) 1 else 1 := by
  classical
  have hord : (lM n sh).ord c = [⟨c, hc⟩] := by
    show ordL n sh c = _
    unfold ordL
    rw [dif_pos hc]
    rfl
  have har : (lM n sh).arity c = 1 := by
    show ((lM n sh).ord c).length = 1
    rw [hord]; rfl
  have hbond : ∀ j : Fin ((lM n sh).arity c + 1), (lM n sh).bond c j = 1 := by
    intro j
    have := j.2
    unfold MPSShape.bond
    rw [if_pos]
    omega
  haveI : Unique (Fin ((lM n sh).arity c)) :=
    ⟨⟨⟨0, by omega⟩⟩, fun i => Fin.ext (by have := i.2; omega)⟩
  haveI : Unique ((j : Fin ((lM n sh).arity c + 1)) → Fin ((lM n sh).bond c j)) :=
    ⟨⟨fun j => ⟨0, by rw [hbond j]; omega⟩⟩,
      fun ℓ => funext fun j => Fin.ext (by have h1 := (ℓ j).2; have h3 := hbond j; show (ℓ j).1 = 0; omega)⟩
  unfold MPSShape.constraintFn
  rw [Fintype.sum_unique, Fintype.prod_unique]
  have hx : ((lM n sh).ord c).get default = ⟨c, hc⟩ := by
    have key : ∀ (l : List (Fin n)) (h : l = [⟨c, hc⟩]) (i : Fin l.length),
        l.get i = ⟨c, hc⟩ := by
      rintro l rfl i
      simp
    exact key _ hord _
  simp only [lH, dif_pos hc]
  have hφ : ((φ (((lM n sh).ord c).get default) : Fin 2) : ℕ) = (φ ⟨c, hc⟩ : ℕ) := by
    rw [hx]
  rw [hφ]

end RingCSP.Costs.Lin
