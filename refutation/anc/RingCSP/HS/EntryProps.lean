module

public import RingCSP.HS.Greedy
public import RingCSP.HS.Index
public import RingCSP.HS.Contain

@[expose] public section

namespace RingCSPSpecHamSparse.ZDigraph

open Classical

variable {G : ZDigraph}

theorem entry_props (hG : G.WellFormed) (h2 : 2 ≤ G.n) {r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ G.n) :
    (∀ i mask, G.entry r i = some mask →
      mask.length = G.arcs.length ∧ ∀ v, (G.sub mask).outDeg v ≤ alsxD G.n r) ∧
    ((∃ s, G.IsHam s) → ∃ i, i < (G.n * G.n) ^ r ∧ ∃ mask, G.entry r i = some mask ∧
      G.ContainsMinHam (G.sub mask)) := by
  constructor
  · intro i mask hent
    unfold entry at hent
    split at hent
    · rename_i h
      have hmask : G.maskZ r h.choose = mask := Option.some.inj hent
      obtain ⟨-, -, hne⟩ := h.choose_spec
      subst hmask
      exact ⟨length_maskZ r _, fun v => outDeg_le hG hne v⟩
    · simp at hent
  · rintro ⟨s0, hs0⟩
    obtain ⟨s, hs⟩ := exists_canon (G := G) ⟨s0, hs0⟩
    obtain ⟨Z, hZs, hZc, hne, hall⟩ := greedy hG h2 hs hr hrn
    have hIsZ : G.IsZ r Z := ⟨hZc, fun j hj => ((mem_hamArcs hG).1 (hZs hj)).1⟩
    have hlt : G.encZ r Z < (G.n * G.n) ^ r := encZ_lt hG h2 hIsZ
    have hex : ∃ Z', G.IsZ r Z' ∧ G.encZ r Z' = G.encZ r Z ∧ (G.FamZ r Z').Nonempty :=
      ⟨Z, hIsZ, rfl, hne⟩
    have hent : G.entry r (G.encZ r Z) = some (G.maskZ r hex.choose) := by
      unfold entry
      rw [dif_pos hex]
    refine ⟨G.encZ r Z, hlt, G.maskZ r hex.choose, hent, ?_⟩
    have hZ' := hex.choose_spec
    have heq : hex.choose = Z := encZ_inj hG h2 hZ'.1 hIsZ hZ'.2.1
    rw [heq]
    exact contains hG hs hall

end RingCSPSpecHamSparse.ZDigraph
