module

public import RingCSP.Sparse3.HMDefs
public import RingCSP.Sparse2.LComb

@[expose] public section

namespace RingCSP.Sparse3

open Groundwork RingCSP.Sparse2

/-- Mapping an orbit along `R ↦ (a, R)`. -/
theorem HMOrbit_map (a : R1In) (F : R1In × List ℕ → Option (R1In × List ℕ))
    (nxt : List ℕ → Option (List ℕ)) (hF : ∀ R, F (a, R) = (nxt R).map fun R' => (a, R'))
    {o : Option (List ℕ)} {L : List (List ℕ)} (h : Stepped.Orbit nxt o L) :
    Stepped.Orbit F (o.map fun R => (a, R)) (L.map fun R => (a, R)) := by
  induction h with
  | nil => exact Stepped.Orbit.nil
  | @cons x xs _ ih => exact Stepped.Orbit.cons (by rw [hF]; exact ih)

/-- The first element of an orbit is the start point. -/
theorem HMOrbit_hd {τ : Type} (nxt : τ → Option τ) {o : Option τ} {L : List τ}
    (h : Stepped.Orbit nxt o L) (y : τ) (ys : List τ) (hL : L = y :: ys) : o = some y := by
  cases h with
  | nil => cases hL
  | @cons x xs _ =>
    obtain ⟨rfl, _⟩ := List.cons.inj hL
    rfl

/-- The last element of an orbit has no successor. -/
theorem HMOrbit_nilEnd {τ : Type} (nxt : τ → Option τ) {o : Option τ}
    (h : Stepped.Orbit nxt o []) : o = none := by
  cases h
  rfl

/-- Adjacent elements of an orbit are successive, and the last one has no successor. -/
theorem HMOrbit_chain {τ : Type} (nxt : τ → Option τ) {o : Option τ} {L : List τ}
    (h : Stepped.Orbit nxt o L) :
    (∀ j (hj : j + 1 < L.length), nxt (L[j]'(by omega)) = some (L[j + 1]'hj)) ∧
    (∀ j (hj : j + 1 = L.length), nxt (L[j]'(by omega)) = none) := by
  induction h with
  | nil => exact ⟨fun j hj => by simp at hj, fun j hj => by simp at hj⟩
  | @cons x xs hx ih =>
    obtain ⟨ih1, ih2⟩ := ih
    constructor
    · intro j hj
      cases j with
      | zero =>
        cases xs with
        | nil => simp at hj
        | cons y ys =>
          have := HMOrbit_hd nxt hx y ys rfl
          simpa using this
      | succ j =>
        have := ih1 j (by simp at hj; omega)
        simpa using this
    · intro j hj
      cases j with
      | zero =>
        have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hj; omega)
        subst hxs
        have := HMOrbit_nilEnd nxt hx
        simpa using this
      | succ j =>
        have := ih2 j (by simp at hj; omega)
        simpa using this

theorem HMOrbit_rule1 (a : R1In) (h1 : 1 ≤ hcC a.1) (h2 : 1 ≤ hcK a.1) :
    Stepped.Orbit rule1Next (rule1Start a)
      ((combList (hcC a.1) (min (hcK a.1) (hcC a.1))).map fun R => (a, R)) := by
  have hm : 1 ≤ min (hcK a.1) (hcC a.1) := Nat.le_min.mpr ⟨h2, h1⟩
  have hle : min (hcK a.1) (hcC a.1) ≤ hcC a.1 := min_le_right _ _
  exact HMOrbit_map a rule1Next (combNextR (hcC a.1) (min (hcK a.1) (hcC a.1)))
    (fun R => rfl) (LComb_orbit (hcC a.1) (min (hcK a.1) (hcC a.1)) hm hle)

theorem HMOrbit_next (c a : ℕ) (ha : 1 ≤ a) (hac : a ≤ c) (j : ℕ) (hj : j + 1 < (combList c a).length) :
    combNextR c a (combList c a)[j] = some (combList c a)[j + 1] :=
  (HMOrbit_chain (combNextR c a) (LComb_orbit c a ha hac)).1 j hj

theorem HMOrbit_last (c a : ℕ) (ha : 1 ≤ a) (hac : a ≤ c) (j : ℕ) (hj : j + 1 = (combList c a).length) :
    combNextR c a ((combList c a)[j]'(by omega)) = none :=
  (HMOrbit_chain (combNextR c a) (LComb_orbit c a ha hac)).2 j hj

theorem HMOrbit_head (c a : ℕ) : (combList c a)[0]? = some [] := by
  simp [combList, orbitL]

end RingCSP.Sparse3
