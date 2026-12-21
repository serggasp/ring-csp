module

public import RingCSP.HS.Degree

@[expose] public section

namespace RingCSPSpecHamSparse.ZDigraph

open Classical

variable {G : ZDigraph}

/-- Local copies of basic facts (the names of other units are not visible here). -/
theorem A09_mask_getD (r : ℕ) (Z : Finset ℕ) {j : ℕ} (hj : j < G.m) :
    (G.maskZ r Z).getD j false = decide (G.InH r Z j) := by
  simp [maskZ, List.getD_eq_getElem?_getD, hj]

theorem A09_tl_getElem {k : ℕ} (hk : k < G.arcs.length) : G.tl k = (G.arcs[k]).1 := by
  unfold tl
  rw [List.getD_eq_getElem (hn := hk)]

theorem A09_hd_getElem {k : ℕ} (hk : k < G.arcs.length) : G.hd k = (G.arcs[k]).2.1 := by
  unfold hd
  rw [List.getD_eq_getElem (hn := hk)]

theorem A09_cst_getElem {k : ℕ} (hk : k < G.arcs.length) : G.cst k = (G.arcs[k]).2.2 := by
  unfold cst
  rw [List.getD_eq_getElem (hn := hk)]

/-- `HamPrec` is transitive. -/
theorem A09_hamPrec_trans {a b c : Fin G.n → Fin G.n} (h1 : G.HamPrec a b)
    (h2 : G.HamPrec b c) : G.HamPrec a c := by
  unfold HamPrec at *
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (lt_of_lt_of_eq h1 h2)
  · exact Or.inl (lt_of_eq_of_lt h1 h2)
  · exact Or.inr ⟨h1.trans h2, List.lex_trans (fun hx hy => Nat.lt_trans hx hy) h1' h2'⟩

/-- `HamPrec` is irreflexive. -/
theorem A09_hamPrec_irrefl (a : Fin G.n → Fin G.n) : ¬ G.HamPrec a a := by
  unfold HamPrec
  rintro (h | ⟨-, h'⟩)
  · exact lt_irrefl _ h
  · exact List.lex_irrefl (fun x => Nat.lt_irrefl x) _ h'

/-- `HamPrec` is well-founded on the (finite) type of successor functions. -/
theorem A09_wf : WellFounded (G.HamPrec) := by
  have : IsTrans _ G.HamPrec := ⟨fun _ _ _ h1 h2 => A09_hamPrec_trans h1 h2⟩
  have : Std.Irrefl G.HamPrec := ⟨fun a => A09_hamPrec_irrefl a⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

theorem exists_canon (h : ∃ s, G.IsHam s) : ∃ s, G.IsCanon s := by
  obtain ⟨s0, hs0⟩ := h
  obtain ⟨a, ha, hmin⟩ := (A09_wf (G := G)).has_min {s | G.IsHam s} ⟨s0, hs0⟩
  exact ⟨a, ha, fun s' hs' => hmin s' hs'⟩

theorem canon_min {s : Fin G.n → Fin G.n} (hs : G.IsCanon s) :
    ∀ s', G.IsHam s' → G.hamCost s ≤ G.hamCost s' := by
  intro s' hs'
  exact not_lt.mp (fun hlt => hs.2 s' hs' (Or.inl hlt))

theorem contains (hG : G.WellFormed) {s : Fin G.n → Fin G.n} (hs : G.IsCanon s) {r : ℕ}
    {Z : Finset ℕ} (hH : ∀ j ∈ G.hamArcs s, G.InH r Z j) :
    G.ContainsMinHam (G.sub (G.maskZ r Z)) := by
  have hsI : G.IsHam s := hs.1
  unfold ContainsMinHam
  refine ⟨s, hsI, canon_min hs, fun v => ?_⟩
  obtain ⟨j, hj, htl, hhd⟩ := exists_hamArc hG hsI v
  have hjm : j < G.m := ((mem_hamArcs hG).1 hj).1
  have hjL : j < G.arcs.length := hjm
  have hlen : (G.maskZ r Z).length = G.arcs.length := length_maskZ r Z
  have hjM : j < (G.maskZ r Z).length := by omega
  have hjZ : j < (G.arcs.zip (G.maskZ r Z)).length := by
    rw [List.length_zip, hlen]
    omega
  have hbit : (G.maskZ r Z).getD j false = true := by
    rw [A09_mask_getD r Z hjm]
    exact decide_eq_true (hH j hj)
  have hb : (G.maskZ r Z)[j] = true := by
    rw [← List.getD_eq_getElem _ _ hjM]
    exact hbit
  have hel : (G.arcs.zip (G.maskZ r Z))[j] = (G.arcs[j], (G.maskZ r Z)[j]) :=
    List.getElem_zip
  have hmemZ : (G.arcs[j], true) ∈ G.arcs.zip (G.maskZ r Z) := by
    have h1 := List.getElem_mem hjZ
    rw [hel, hb] at h1
    exact h1
  have hmemS : G.arcs[j] ∈ ((G.arcs.zip (G.maskZ r Z)).filter fun p => p.2).map Prod.fst :=
    List.mem_map.2 ⟨(G.arcs[j], true), List.mem_filter.2 ⟨hmemZ, rfl⟩, rfl⟩
  have e1 : G.tl j = (G.arcs[j]).1 := A09_tl_getElem hjL
  have e2 : G.hd j = (G.arcs[j]).2.1 := A09_hd_getElem hjL
  have e3 : G.cst j = (G.arcs[j]).2.2 := A09_cst_getElem hjL
  have key : ((v : ℕ), (s v : ℕ), G.cst j) = G.arcs[j] := by
    rw [← htl, ← hhd, e1, e2, e3]
  unfold IsArc
  exact ⟨G.cst j, by rw [key]; exact hmemS⟩

end RingCSPSpecHamSparse.ZDigraph
