module

public import RingCSP.SpaceLogW3.W3Defs
public import RingCSP.Space4.LargeSpace

@[expose] public section

namespace RingCSP.SpaceLogW3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpace4 RingCSPSpecWRate RingCSPSpecSpaceLogW
  RingCSPSpecSpaceLogW2 RingCSPSpecSpaceLogW3

/-- The circuit CSP row of `tab:further`. -/
theorem tabFCircuitCspLogW : TabFCircuitCspLogW := by
  obtain ⟨C, hC, a', e, A, hA⟩ := RingCSP.Space4.corLargeConstraintsSpace
  refine ⟨C, hC, a', e, A, ?_⟩
  intro a ha S hS2 hSr hdom hL hSc
  refine ⟨?_, ?_⟩
  · have h9 : (1 : ℝ) - 1 / 10 = 9 / 10 := by norm_num
    have hSc' : ∀ j, ((S.scope j).card : ℝ) ≤ (S.n : ℝ) ^ (1 - (1 / 10 : ℝ)) := by
      intro j
      rw [h9]
      exact hSc j
    exact hA a (1 / 10) ha (by norm_num) (by norm_num) S.n hS2 S hSr le_rfl hdom hL hSc'
  · intro g
    have key : partitionFn S (ZMod (2 ^ (S.n + 1))) (fun c y => if g c y then 1 else 0)
        = ((Finset.univ.filter fun φ : S.FullAssign => ∀ c, g c (fun x => φ x) = true).card :
            ZMod (2 ^ (S.n + 1))) := by
      unfold partitionFn
      rw [Finset.card_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro φ _
      rw [Finset.prod_boole]
      simp
    have hle : (Finset.univ.filter fun φ : S.FullAssign => ∀ c, g c (fun x => φ x) = true).card
        < 2 ^ (S.n + 1) := by
      calc _ ≤ (Finset.univ : Finset S.FullAssign).card := Finset.card_filter_le _ _
        _ = 2 ^ S.n := by
          rw [Finset.card_univ, Fintype.card_pi]
          simp [hdom]
        _ < 2 ^ (S.n + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
    rw [key, ZMod.val_natCast, Nat.mod_eq_of_lt hle]
    rfl

end RingCSP.SpaceLogW3
