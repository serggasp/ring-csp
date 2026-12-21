module

public import RingCSP.Par.ConnDefs

@[expose] public section

namespace RingCSP.Par

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecParity

open Classical in
theorem card_colourings {n : ℕ} (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) (r : Fin n)
    (hr : r ∈ X) :
    (Finset.univ.filter fun c : Fin n → Bool => (∀ v, v ∉ X → c v = false) ∧ c r = false ∧
      ∀ u v, u ∈ X → v ∈ X → G.Adj u v → c u = c v).card = 2 ^ (ccount G X - 1) := by
  set H := G.induce (X : Set (Fin n)) with hH
  have key : ∀ c : Fin n → Bool, (∀ u v, u ∈ X → v ∈ X → G.Adj u v → c u = c v) →
      ∀ a b : (X : Set (Fin n)), H.Reachable a b → c a = c b := by
    intro c hc a b ⟨p⟩
    induction p with
    | nil => rfl
    | cons h p ih =>
      refine (hc _ _ ?_ ?_ ?_).trans ih
      · exact Subtype.property _
      · exact Subtype.property _
      · simpa [hH] using h
  let r' : (X : Set (Fin n)) := ⟨r, hr⟩
  let c0 : H.ConnectedComponent := H.connectedComponentMk r'
  let P : (Fin n → Bool) → Prop := fun c => (∀ v, v ∉ X → c v = false) ∧ c r = false ∧
      ∀ u v, u ∈ X → v ∈ X → G.Adj u v → c u = c v
  let e : {c // P c} ≃ {f : H.ConnectedComponent → Bool // f c0 = false} :=
    { toFun := fun c => ⟨Quot.lift (fun a : (X : Set (Fin n)) => c.1 a)
          (fun a b h => key c.1 c.2.2.2 a b h), c.2.2.1⟩
      invFun := fun f => ⟨fun v => if h : v ∈ X then f.1 (H.connectedComponentMk ⟨v, h⟩)
          else false, by
          refine ⟨fun v hv => by simp [hv], by simpa [hr] using f.2, ?_⟩
          intro u v hu hv huv
          simp only [hu, hv, dite_true]
          exact congrArg f.1 (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
            (G := H) (by simpa [hH] using huv))⟩
      left_inv := fun c => by
        apply Subtype.ext
        funext v
        by_cases hv : v ∈ X
        · simp [hv]; rfl
        · simp [hv, c.2.1 v hv]
      right_inv := fun f => by
        apply Subtype.ext
        funext K
        induction K using SimpleGraph.ConnectedComponent.ind with
        | h a => simp; rfl }
  have h1 := Fintype.card_congr e
  rw [Fintype.card_subtype] at h1
  rw [h1]
  let e2 : {f : H.ConnectedComponent → Bool // f c0 = false} ≃ ({K // K ≠ c0} → Bool) :=
    ((Equiv.funSplitAt c0 Bool).subtypeEquiv (p := fun f => f c0 = false)
      (q := fun p => p.1 = false) (fun f => by simp)).trans
      { toFun := fun p => p.1.2
        invFun := fun g => ⟨(false, g), rfl⟩
        left_inv := fun p => by
          obtain ⟨⟨b, g⟩, hb⟩ := p
          simp only at hb
          subst hb; rfl
        right_inv := fun g => rfl }
  rw [Fintype.card_congr e2, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, ccount, Nat.card_eq_fintype_card]

end RingCSP.Par
