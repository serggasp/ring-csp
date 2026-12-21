module

public import RingCSP.Par.ConnDefs

@[expose] public section

namespace RingCSP.Par

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecParity

open Classical in
theorem card_domChoices {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) :
    (Finset.univ.filter fun d : Fin n → Bool => ∀ v, Dominated G X v → d v = false).card =
      2 ^ undom G X := by
  classical
  have hU : undom G X = Fintype.card {v // ¬ Dominated G X v} := by
    unfold undom
    rw [Fintype.card_subtype]
  let e : {d : Fin n → Bool // ∀ v, Dominated G X v → d v = false} ≃
      ({v // ¬ Dominated G X v} → Bool) :=
    { toFun := fun d v => d.1 v.1
      invFun := fun f => ⟨fun v => if h : ¬ Dominated G X v then f ⟨v, h⟩ else false, by
        intro v hv
        simp [hv]⟩
      left_inv := by
        rintro ⟨d, hd⟩
        apply Subtype.ext
        funext v
        by_cases hv : Dominated G X v
        · simp [hv, hd v hv]
        · simp [hv]
      right_inv := by
        intro f
        funext v
        simp [v.2] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, hU]

end RingCSP.Par
