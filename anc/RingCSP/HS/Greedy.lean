module

public import RingCSP.HS.Canon
public import RingCSP.HS.Count

@[expose] public section

namespace RingCSPSpecHamSparse.ZDigraph

open Classical

variable {G : ZDigraph}

theorem A07_one_le_alsxD {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) : 1 ≤ alsxD n r := by
  have hq : 1 ≤ (n + r - 1) / r := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  unfold alsxD
  nlinarith

theorem A07_nonempty (hG : G.WellFormed) {s : Fin G.n → Fin G.n} (hs : G.IsCanon s)
    {r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ G.n) {Z : Finset ℕ} (hZ : Z ⊆ G.hamArcs s)
    (hc : Z.card ≤ r) : (G.FamZ r Z).Nonempty := by
  have hcard : (G.hamArcs s).card = G.n := hamArcs_card hG hs.1
  obtain ⟨M, hZM, hME, hMc⟩ :=
    Finset.exists_subsuperset_card_eq hZ hc (by rw [hcard]; exact hrn)
  have hmem := mem_Fam_of_canon hG hs hME (by omega)
  rw [hMc] at hmem
  exact ⟨M, Finset.mem_filter.2 ⟨hmem, hZM⟩⟩

theorem greedy (hG : G.WellFormed) (h2 : 2 ≤ G.n) {s : Fin G.n → Fin G.n} (hs : G.IsCanon s)
    {r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ G.n) :
    ∃ Z ⊆ G.hamArcs s, Z.card < r ∧ (G.FamZ r Z).Nonempty ∧
      ∀ j ∈ G.hamArcs s, G.InH r Z j := by
  have hd1 : 1 ≤ alsxD G.n r := A07_one_le_alsxD hr hrn
  have hpos : ∀ j : ℕ, 0 < alsxD G.n r ^ j := fun j => pow_pos (by omega) j
  have hfam : (G.Fam r).card ≤ alsxD G.n r ^ r := card_Fam_le hG hr hrn
  have key : ∀ j, j ≤ r →
      (∃ Z ⊆ G.hamArcs s, Z.card < r ∧ ∀ e ∈ G.hamArcs s, G.InH r Z e) ∨
      ∃ Z ⊆ G.hamArcs s, Z.card = j ∧ (G.FamZ r Z).card * alsxD G.n r ^ j ≤ (G.Fam r).card ∧
        (0 < j → (G.FamZ r Z).card * alsxD G.n r ^ j < (G.Fam r).card) := by
    intro j
    induction j with
    | zero =>
      intro _
      right
      refine ⟨∅, Finset.empty_subset _, by simp, ?_, fun h => absurd h (lt_irrefl 0)⟩
      simp only [pow_zero, mul_one]
      exact Finset.card_filter_le _ _
    | succ j ih =>
      intro hj
      rcases ih (by omega) with hA | ⟨Z, hZE, hZc, hZb, -⟩
      · exact Or.inl hA
      by_cases hall : ∀ e ∈ G.hamArcs s, G.InH r Z e
      · exact Or.inl ⟨Z, hZE, by omega, hall⟩
      push Not at hall
      obtain ⟨e, heE, hnot⟩ := hall
      have heZ : e ∉ Z := by
        intro heZ
        apply hnot
        show (G.FamZ r Z).card ≤ alsxD G.n r * (G.FamZ r (insert e Z)).card
        rw [Finset.insert_eq_of_mem heZ]
        nlinarith
      have hlt : alsxD G.n r * (G.FamZ r (insert e Z)).card < (G.FamZ r Z).card :=
        not_le.mp hnot
      have hstrict : (G.FamZ r (insert e Z)).card * alsxD G.n r ^ (j + 1) < (G.Fam r).card := by
        have h1 : alsxD G.n r ^ j * (alsxD G.n r * (G.FamZ r (insert e Z)).card) <
            alsxD G.n r ^ j * (G.FamZ r Z).card := by
          nlinarith [hpos j]
        calc (G.FamZ r (insert e Z)).card * alsxD G.n r ^ (j + 1)
            = alsxD G.n r ^ j * (alsxD G.n r * (G.FamZ r (insert e Z)).card) := by ring
          _ < alsxD G.n r ^ j * (G.FamZ r Z).card := h1
          _ = (G.FamZ r Z).card * alsxD G.n r ^ j := by ring
          _ ≤ (G.Fam r).card := hZb
      right
      refine ⟨insert e Z, Finset.insert_subset heE hZE, ?_, hstrict.le, fun _ => hstrict⟩
      rw [Finset.card_insert_of_notMem heZ, hZc]
  rcases key r le_rfl with hA | ⟨Z, hZE, hZc, -, hZs⟩
  · obtain ⟨Z, hZE, hZlt, hall⟩ := hA
    exact ⟨Z, hZE, hZlt, A07_nonempty hG hs hr hrn hZE hZlt.le, hall⟩
  · exfalso
    have hs' := hZs (by omega)
    have hcpos : 0 < (G.FamZ r Z).card := Finset.card_pos.2 (A07_nonempty hG hs hr hrn hZE hZc.le)
    nlinarith [hpos r]

end RingCSPSpecHamSparse.ZDigraph
