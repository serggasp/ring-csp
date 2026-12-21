module

public import RingCSP.HS.Defs

@[expose] public section

namespace RingCSPSpecHamSparse.ZDigraph

open Classical

variable {G : ZDigraph}

theorem A01_getD_mem {j : ℕ} (hj : j < G.m) : G.arcs.getD j (0, 0, 0) ∈ G.arcs := by
  have hj' : j < G.arcs.length := hj
  rw [List.getD_eq_getElem (hn := hj')]
  exact List.getElem_mem _

theorem A01_tl_getElem {k : ℕ} (hk : k < G.arcs.length) : G.tl k = (G.arcs[k]).1 := by
  unfold tl
  rw [List.getD_eq_getElem (hn := hk)]

theorem A01_hd_getElem {k : ℕ} (hk : k < G.arcs.length) : G.hd k = (G.arcs[k]).2.1 := by
  unfold hd
  rw [List.getD_eq_getElem (hn := hk)]

theorem A01_cst_getElem {k : ℕ} (hk : k < G.arcs.length) : G.cst k = (G.arcs[k]).2.2 := by
  unfold cst
  rw [List.getD_eq_getElem (hn := hk)]

theorem A01_idx (hG : G.WellFormed) {k k' : ℕ} (hk : k < G.arcs.length)
    (hk' : k' < G.arcs.length)
    (h : (G.arcs[k]).1 = (G.arcs[k']).1 ∧ (G.arcs[k]).2.1 = (G.arcs[k']).2.1) : k = k' := by
  have hL : k < (G.arcs.map fun a => (a.1, a.2.1)).length := by simpa using hk
  have hL' : k' < (G.arcs.map fun a => (a.1, a.2.1)).length := by simpa using hk'
  refine (List.Nodup.getElem_inj_iff (i := k) (hi := hL) (j := k') (hj := hL') hG.2).1 ?_
  simp only [List.getElem_map]
  exact Prod.ext h.1 h.2

theorem A01_eq_of_ends (hG : G.WellFormed) {a b : ℕ × ℕ × ℤ} (ha : a ∈ G.arcs)
    (hb : b ∈ G.arcs) (h1 : a.1 = b.1) (h2 : a.2.1 = b.2.1) : a = b := by
  have hf : (fun x : ℕ × ℕ × ℤ => (x.1, x.2.1)) a = (fun x : ℕ × ℕ × ℤ => (x.1, x.2.1)) b := by
    simp only [h1, h2]
  exact List.inj_on_of_nodup_map (f := fun x : ℕ × ℕ × ℤ => (x.1, x.2.1)) hG.2 ha hb hf

theorem A01_ham_inj {s : Fin G.n → Fin G.n} (hs : G.IsHam s) : Function.Injective s := by
  have hsurj : Function.Surjective s := by
    intro w
    obtain ⟨j, hj⟩ := hs.2 (s w) w
    cases j with
    | zero => exact ⟨w, by simpa using hj⟩
    | succ k =>
      refine ⟨s^[k] (s w), ?_⟩
      rw [Function.iterate_succ_apply'] at hj
      exact hj
  exact Finite.injective_iff_surjective.2 hsurj

theorem tl_lt (hG : G.WellFormed) {j : ℕ} (hj : j < G.m) : G.tl j < G.n := by
  unfold tl
  exact (hG.1 _ (A01_getD_mem hj)).1

theorem hd_lt (hG : G.WellFormed) {j : ℕ} (hj : j < G.m) : G.hd j < G.n := by
  unfold hd
  exact (hG.1 _ (A01_getD_mem hj)).2.1

theorem tl_ne_hd (hG : G.WellFormed) {j : ℕ} (hj : j < G.m) : G.tl j ≠ G.hd j := by
  unfold tl hd
  exact (hG.1 _ (A01_getD_mem hj)).2.2

/-- Arc indices are determined by their ends. -/
theorem idx_inj (hG : G.WellFormed) {j j' : ℕ} (hj : j < G.m) (hj' : j' < G.m)
    (ht : G.tl j = G.tl j') (hh : G.hd j = G.hd j') : j = j' := by
  have hj1 : j < G.arcs.length := hj
  have hj2 : j' < G.arcs.length := hj'
  exact A01_idx hG hj1 hj2 ⟨(A01_tl_getElem hj1).symm.trans (ht.trans (A01_tl_getElem hj2)),
    (A01_hd_getElem hj1).symm.trans (hh.trans (A01_hd_getElem hj2))⟩

theorem isArc_iff (hG : G.WellFormed) (u v : ℕ) :
    G.IsArc u v ↔ ∃ j < G.m, G.tl j = u ∧ G.hd j = v := by
  unfold IsArc
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hc
    refine ⟨i, hi, ?_, ?_⟩
    · rw [A01_tl_getElem hi, he]
    · rw [A01_hd_getElem hi, he]
  · rintro ⟨j, hj, rfl, rfl⟩
    exact ⟨G.cst j, A01_getD_mem hj⟩

theorem arcCost_idx (hG : G.WellFormed) {j : ℕ} (hj : j < G.m) :
    G.arcCost (G.tl j) (G.hd j) = G.cst j := by
  have hj1 : j < G.arcs.length := hj
  have hmem : G.arcs[j] ∈ G.arcs := List.getElem_mem hj1
  unfold arcCost
  rcases hf : G.arcs.find? (fun a => a.1 = G.tl j ∧ a.2.1 = G.hd j) with _ | b
  · exfalso
    rw [List.find?_eq_none] at hf
    exact absurd (by simp [A01_tl_getElem hj1, A01_hd_getElem hj1]) (hf _ hmem)
  · have hb := List.find?_some hf
    have hbm := List.mem_of_find?_eq_some hf
    have hb' : b.1 = G.tl j ∧ b.2.1 = G.hd j := by simpa using hb
    have hbeq : b = G.arcs[j] :=
      A01_eq_of_ends hG hbm hmem (hb'.1.trans (A01_tl_getElem hj1))
        (hb'.2.trans (A01_hd_getElem hj1))
    rw [hf]
    simp [hbeq, A01_cst_getElem hj1]

theorem mem_hamArcs (hG : G.WellFormed) {s : Fin G.n → Fin G.n} {j : ℕ} :
    j ∈ G.hamArcs s ↔ j < G.m ∧ ∃ h : G.tl j < G.n, (s ⟨G.tl j, h⟩ : ℕ) = G.hd j := by
  unfold hamArcs
  rw [Finset.mem_filter, Finset.mem_range]

/-- The arc of a Hamiltonian cycle leaving `v`. -/
theorem exists_hamArc (hG : G.WellFormed) {s : Fin G.n → Fin G.n} (hs : G.IsHam s)
    (v : Fin G.n) : ∃ j ∈ G.hamArcs s, G.tl j = v ∧ G.hd j = s v := by
  obtain ⟨j, hj, ht, hh⟩ := (isArc_iff hG _ _).1 (hs.1 v)
  have hjm : j < G.m := hj
  have hlt : G.tl j < G.n := tl_lt hG hjm
  have hfin : (⟨G.tl j, hlt⟩ : Fin G.n) = v := Fin.ext ht
  refine ⟨j, (mem_hamArcs hG).2 ⟨hjm, hlt, ?_⟩, ht, hh⟩
  rw [hfin]
  exact hh.symm

theorem A01_tl_inj (hG : G.WellFormed) {s : Fin G.n → Fin G.n}
    {j j' : ℕ} (hj : j ∈ G.hamArcs s) (hj' : j' ∈ G.hamArcs s) (ht : G.tl j = G.tl j') :
    j = j' := by
  obtain ⟨hjm, h1, e1⟩ := (mem_hamArcs hG).1 hj
  obtain ⟨hjm', h1', e1'⟩ := (mem_hamArcs hG).1 hj'
  apply idx_inj hG hjm hjm' ht
  rw [← e1, ← e1']
  have hfin : (⟨G.tl j, h1⟩ : Fin G.n) = ⟨G.tl j', h1'⟩ := Fin.ext ht
  rw [hfin]

theorem hamArcs_card (hG : G.WellFormed) {s : Fin G.n → Fin G.n} (hs : G.IsHam s) :
    (G.hamArcs s).card = G.n := by
  have hinj : Set.InjOn G.tl (G.hamArcs s : Set ℕ) := by
    intro j hj j' hj' ht
    exact A01_tl_inj hG hj hj' ht
  have himg : (G.hamArcs s).image G.tl = Finset.range G.n := by
    ext v
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact tl_lt hG ((mem_hamArcs hG).1 hj).1
    · intro hv
      obtain ⟨j, hj, htl, -⟩ := exists_hamArc hG hs ⟨v, hv⟩
      exact ⟨j, hj, htl⟩
  rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_range]

theorem hamCost_eq (hG : G.WellFormed) {s : Fin G.n → Fin G.n} (hs : G.IsHam s) :
    G.hamCost s = G.cost (G.hamArcs s) := by
  unfold hamCost cost
  symm
  refine Finset.sum_bij (fun j hj => (⟨G.tl j, tl_lt hG ((mem_hamArcs hG).1 hj).1⟩ : Fin G.n))
    ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_univ _
  · intro a ha b hb hab
    exact A01_tl_inj hG ha hb (congrArg Fin.val hab)
  · intro b _
    obtain ⟨j, hj, ht, -⟩ := exists_hamArc hG hs b
    exact ⟨j, hj, Fin.ext ht⟩
  · intro j hj
    obtain ⟨hjm, h1, e1⟩ := (mem_hamArcs hG).1 hj
    dsimp only
    rw [e1]
    exact (arcCost_idx hG hjm).symm

/-- A set of arcs of a Hamiltonian cycle is a connector set. -/
theorem isConn_of_subset (hG : G.WellFormed) {s : Fin G.n → Fin G.n} (hs : G.IsHam s)
    {M : Finset ℕ} (hM : M ⊆ G.hamArcs s) : G.IsConn M.card M := by
  unfold IsConn
  refine ⟨rfl, fun j hj => ((mem_hamArcs hG).1 (hM hj)).1, ?_, ?_⟩
  · intro j hj j' hj' ht
    exact A01_tl_inj hG (hM hj) (hM hj') ht
  · intro j hj j' hj' hh
    obtain ⟨hjm, h1, e1⟩ := (mem_hamArcs hG).1 (hM hj)
    obtain ⟨hjm', h1', e1'⟩ := (mem_hamArcs hG).1 (hM hj')
    have h2 : s ⟨G.tl j, h1⟩ = s ⟨G.tl j', h1'⟩ := Fin.ext (by rw [e1, e1']; exact hh)
    have h3 : (⟨G.tl j, h1⟩ : Fin G.n) = ⟨G.tl j', h1'⟩ := A01_ham_inj hs h2
    exact A01_tl_inj hG (hM hj) (hM hj') (congrArg Fin.val h3)

end RingCSPSpecHamSparse.ZDigraph
