module

public import RingCSP.OS.Tree

@[expose] public section

namespace RingCSP.OS

open RingCSPSpecOaiSparsify

/-- Append helper: the child of a node, one step further. -/
theorem TreeSat_app {k M : ℕ} (b : Bool) : ∀ (w : List Bool) (G H A B : CNF),
    nodeAt (br k M) G w = some H → br k M H = some (A, B) →
      nodeAt (br k M) G (w ++ [b]) = some (if b then B else A) := by
  intro w
  induction w with
  | nil =>
    intro G H A B h hH
    have hGH : G = H := by simpa [nodeAt] using h
    subst hGH
    simp [nodeAt, hH]
  | cons c w ih =>
    intro G H A B h hH
    rcases hp : br k M G with _ | p
    · simp [nodeAt, hp] at h
    · have h' : nodeAt (br k M) (if c then p.2 else p.1) w = some H := by
        simpa [nodeAt, hp] using h
      simp only [List.cons_append, nodeAt, hp]
      exact ih _ H A B h' hH

/-- Local step: the two children partition the satisfying assignments of the node. -/
theorem TreeSat_local {k M : ℕ} {X A B : CNF} (a : ℕ → Bool) (h : br k M X = some (A, B)) :
    (Sat a X ↔ Sat a A ∨ Sat a B) ∧ ¬ (Sat a A ∧ Sat a B) := by
  obtain ⟨-, -, -, c, H, -, -, -, rA, rB⟩ := br_some h
  rw [sat_rep a X, sat_rep a A, sat_rep a B, rA, rB]
  exact ⟨(satF_kids a (rep X) c H).1, (satF_kids a (rep X) c H).2⟩

/-- Upwards: a satisfied node satisfies every ancestor. -/
theorem TreeSat_up {k M : ℕ} (a : ℕ → Bool) (H : CNF) (hs : Sat a H) :
    ∀ (w : List Bool) (G : CNF), nodeAt (br k M) G w = some H → Sat a G := by
  intro w
  induction w with
  | nil =>
    intro G h
    have hGH : G = H := by simpa [nodeAt] using h
    subst hGH
    exact hs
  | cons b w ih =>
    intro G h
    rcases hp : br k M G with _ | ⟨A, B⟩
    · simp [nodeAt, hp] at h
    · have h' : nodeAt (br k M) (if b then B else A) w = some H := by
        simpa [nodeAt, hp] using h
      have hc : Sat a (if b then B else A) := ih _ h'
      have hor : Sat a A ∨ Sat a B := by
        cases b
        · exact Or.inl hc
        · exact Or.inr hc
      exact (TreeSat_local a hp).1.mpr hor

/-- Descent: a satisfied node below the depth bound has a satisfied leaf below it. -/
theorem TreeSat_descend {k M n : ℕ} {F : CNF} (hM : 2 ≤ M) (hF : OnVars n F) (hK : IsK k F)
    (a : ℕ → Bool) : ∀ (m : ℕ) (w : List Bool) (H : CNF), nodeAt (br k M) (normF F) w = some H →
      Sat a H → Cc k M * n - w.length ≤ m →
      ∃ w' H', nodeAt (br k M) (normF F) w' = some H' ∧ br k M H' = none ∧ Sat a H' := by
  intro m
  induction m with
  | zero =>
    intro w H h hs hm
    rcases hp : br k M H with _ | ⟨A, B⟩
    · exact ⟨w, H, h, hp, hs⟩
    · exfalso
      have hor : Sat a A ∨ Sat a B := (TreeSat_local a hp).1.mp hs
      obtain ⟨b, hb⟩ : ∃ b : Bool, Sat a (if b then B else A) := by
        rcases hor with h1 | h1
        · exact ⟨false, h1⟩
        · exact ⟨true, h1⟩
      have hchild := TreeSat_app (k := k) (M := M) b w (normF F) H A B h hp
      have hnode := (node_props (k := k) (M := M) (n := n) (F := F) hM hF hK hchild).2.2.2.1
      simp only [List.length_append, List.length_singleton] at hnode
      generalize Cc k M * n = N at *
      omega
  | succ m ih =>
    intro w H h hs hm
    rcases hp : br k M H with _ | ⟨A, B⟩
    · exact ⟨w, H, h, hp, hs⟩
    · have hor : Sat a A ∨ Sat a B := (TreeSat_local a hp).1.mp hs
      obtain ⟨b, hb⟩ : ∃ b : Bool, Sat a (if b then B else A) := by
        rcases hor with h1 | h1
        · exact ⟨false, h1⟩
        · exact ⟨true, h1⟩
      have hchild := TreeSat_app (k := k) (M := M) b w (normF F) H A B h hp
      have hnode := (node_props (k := k) (M := M) (n := n) (F := F) hM hF hK hchild).2.2.2.1
      simp only [List.length_append, List.length_singleton] at hnode
      refine ih (w ++ [b]) (if b then B else A) hchild hb ?_
      simp only [List.length_append, List.length_singleton]
      generalize Cc k M * n = N at *
      omega

theorem sat_iff_leaf {k M n : ℕ} {F : CNF} (hM : 2 ≤ M) (hF : OnVars n F) (hK : IsK k F)
    (a : ℕ → Bool) : Sat a F ↔ ∃ w H, nodeAt (br k M) (normF F) w = some H ∧ br k M H = none ∧
      Sat a H := by
  constructor
  · intro hs
    have hs' : Sat a (normF F) := (sat_normF a F).2 hs
    exact TreeSat_descend (k := k) (M := M) (n := n) hM hF hK a (Cc k M * n) [] (normF F) rfl
      hs' (by simp)
  · rintro ⟨w, H, h1, -, h3⟩
    exact (sat_normF a F).1 (TreeSat_up (k := k) (M := M) a H h3 w (normF F) h1)

/-- Uniqueness of the leaf along the addresses, from an arbitrary root. -/
theorem TreeSat_leaf_aux {k M : ℕ} (a : ℕ → Bool) : ∀ (w : List Bool) (G : CNF) (w' : List Bool)
    (H H' : CNF), nodeAt (br k M) G w = some H → br k M H = none → Sat a H →
      nodeAt (br k M) G w' = some H' → br k M H' = none → Sat a H' → w = w' := by
  intro w
  induction w with
  | nil =>
    intro G w' H H' h hl hs h' hl' hs'
    have hGH : G = H := by simpa [nodeAt] using h
    subst hGH
    cases w' with
    | nil => rfl
    | cons b w₁ => simp [nodeAt, hl] at h'
  | cons b w ih =>
    intro G w' H H' h hl hs h' hl' hs'
    rcases hp : br k M G with _ | ⟨A, B⟩
    · simp [nodeAt, hp] at h
    · cases w' with
      | nil =>
        have hGH : G = H' := by simpa [nodeAt] using h'
        subst hGH
        simp [hp] at hl'
      | cons b' w₁' =>
        have hb1 : nodeAt (br k M) (if b then B else A) w = some H := by
          simpa [nodeAt, hp] using h
        have hb2 : nodeAt (br k M) (if b' then B else A) w₁' = some H' := by
          simpa [nodeAt, hp] using h'
        by_cases hbb : b = b'
        · subst hbb
          rw [ih (if b then B else A) w₁' H H' hb1 hl hs hb2 hl' hs']
        · exfalso
          have s1 : Sat a (if b then B else A) := TreeSat_up (k := k) (M := M) a H hs w _ hb1
          have s2 : Sat a (if b' then B else A) := TreeSat_up (k := k) (M := M) a H' hs' w₁' _ hb2
          apply (TreeSat_local a hp).2
          cases b <;> cases b'
          · exact absurd rfl hbb
          · exact ⟨s1, s2⟩
          · exact ⟨s2, s1⟩
          · exact absurd rfl hbb

theorem leaf_unique {k M : ℕ} (G : CNF) (a : ℕ → Bool) {w w' : List Bool} {H H' : CNF}
    (h : nodeAt (br k M) G w = some H) (hl : br k M H = none) (hs : Sat a H)
    (h' : nodeAt (br k M) G w' = some H') (hl' : br k M H' = none) (hs' : Sat a H') : w = w' :=
  TreeSat_leaf_aux a w G w' H H' h hl hs h' hl' hs'

end RingCSP.OS
