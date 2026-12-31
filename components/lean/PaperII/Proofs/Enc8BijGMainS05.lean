import PaperII.Proofs.Enc8BijGMainS04

/-! `enc:bijection` (Part G), vertex part: **the edges listed by genuine records.** For a set `S'`
of vertices of `Γ(𝔟,𝔯)` with genuine record words on its image, a half-edge read by the view at
`emb a` is a slot of `a ∈ S'` with its neighbour (`halfE_emb`), and the listed edges are the
images of the edges of `Γ(𝔟,𝔯)` with an end in `S'` (`adjF_emb`, `adjF_range`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}
  {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}
  {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
  {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code}

/-- An edge of `Γ(𝔟,𝔯)` with an end in `S'`. -/
def NearE (S' : Finset (Fin (CG b r).nV)) (e : Fin (CG b r).M1) : Prop :=
  ((CG b r).ends e).1 ∈ S' ∨ ((CG b r).ends e).2 ∈ S'

/-! ### Edges of the copy graph at slots -/

lemma eslot_kind (e : Fin (CG b r).M1) : (CG.eslot (CG b r) e).kind = 0 ↔ (CG b r).IsCopy e := by
  unfold CG.eslot CopyData.IsCopy
  split_ifs with h1 h2 <;> simp [ESlot.kind, h1]

lemma dual_kind (s : ESlot) : s.dual.kind = s.kind := by cases s <;> rfl

lemma ends_inj' (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)
    {e e' : Fin (CG b r).M1}
    (h : s(((CG b r).ends e).1, ((CG b r).ends e).2) = s(((CG b r).ends e').1, ((CG b r).ends e').2)) :
    e = e' := CG.ends_inj (items_ne' hb hr) h

/-- The neighbour at a slot as an edge. -/
lemma cnb_edge {a c : Fin (CG b r).nV} {s : ESlot} (h : CG.cnb (CG b r) a s = some c) :
    ∃ e, CG.cedge (CG b r) a s = some e ∧ s(a, c) = s(((CG b r).ends e).1, ((CG b r).ends e).2) ∧
      (s = CG.eslot (CG b r) e ∨ s = (CG.eslot (CG b r) e).dual) := by
  obtain ⟨e, he, h2⟩ := CG.cedge_of_cnb (CG b r) h
  refine ⟨e, he, ?_, ?_⟩
  · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap
  · rcases CG.cedge_eq_some (CG b r) he with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h

/-- The slot of a known edge. -/
lemma cnb_edge_eq (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)
    {a c : Fin (CG b r).nV} {s : ESlot} {e : Fin (CG b r).M1}
    (h : CG.cnb (CG b r) a s = some c) (he : s(a, c) = s(((CG b r).ends e).1, ((CG b r).ends e).2)) :
    CG.cedge (CG b r) a s = some e ∧ (s.kind = 0 ↔ (CG b r).IsCopy e) := by
  obtain ⟨e', he', h2, h3⟩ := cnb_edge h
  have : e' = e := ends_inj' hb hr (h2.symm.trans he)
  subst this
  refine ⟨he', ?_⟩
  rcases h3 with rfl | rfl
  · exact eslot_kind e'
  · rw [dual_kind]; exact eslot_kind e'

/-! ### Half-edges and listed edges -/

variable (S' : Finset (Fin (CG b r).nV)) {rw : PV x C b → List Bool}

lemma halfE_emb (hc : CodesOK T tc) (hg : GenW hb hr 𝔣 T tc S' rw) (a c : Fin (CG b r).nV) (s : ESlot) :
    halfE (ddG (Tr.sm (embO hb hr) S') rw) (emb hb hr a) (emb hb hr c) s ↔
      a ∈ S' ∧ CG.cnb (CG b r) a s = some c := by
  rw [halfE_iff S' hc hg]
  constructor
  · rintro ⟨a', ha', h1, c', h2, h3⟩
    rw [emb_eq_iff] at h1 h3
    subst h1 h3
    exact ⟨ha', h2⟩
  · rintro ⟨ha, h⟩
    exact ⟨a, ha, rfl, c, h, rfl⟩

lemma halfE_range (hc : CodesOK T tc) (hg : GenW hb hr 𝔣 T tc S' rw) {z w : PV x C b} {s : ESlot}
    (h : halfE (ddG (Tr.sm (embO hb hr) S') rw) z w s) :
    ∃ a c, emb hb hr a = z ∧ emb hb hr c = w ∧ a ∈ S' ∧ CG.cnb (CG b r) a s = some c := by
  obtain ⟨a, ha, h1, c, h2, h3⟩ := (halfE_iff S' hc hg z w s).1 h
  exact ⟨a, c, h1, h3, ha, h2⟩

lemma adjF_range (hc : CodesOK T tc) (hg : GenW hb hr 𝔣 T tc S' rw) {z w : PV x C b}
    (h : adjF (ddG (Tr.sm (embO hb hr) S') rw) z w) :
    ∃ a c, emb hb hr a = z ∧ emb hb hr c = w := by
  obtain ⟨s, h | h⟩ := h
  · obtain ⟨a, c, h1, h2, -⟩ := halfE_range S' hc hg h
    exact ⟨a, c, h1, h2⟩
  · obtain ⟨a, c, h1, h2, -⟩ := halfE_range S' hc hg h
    exact ⟨c, a, h2, h1⟩

lemma sym2_cases {α : Type*} {a c u v : α} (h : s(a, c) = s(u, v)) : (a = u ∧ c = v) ∨ (a = v ∧ c = u) := by
  rcases Sym2.eq_iff.1 h with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- **The listed edges are the edges of `Γ(𝔟,𝔯)` with an end in `S'`.** -/
lemma adjF_emb (hc : CodesOK T tc) (hg : GenW hb hr 𝔣 T tc S' rw) (a c : Fin (CG b r).nV) :
    adjF (ddG (Tr.sm (embO hb hr) S') rw) (emb hb hr a) (emb hb hr c) ↔
      ∃ e, NearE S' e ∧ s(a, c) = s(((CG b r).ends e).1, ((CG b r).ends e).2) := by
  unfold adjF
  simp only [halfE_emb S' hc hg]
  constructor
  · rintro ⟨s, ⟨ha, h⟩ | ⟨ha, h⟩⟩
    · obtain ⟨e, -, he, -⟩ := cnb_edge h
      refine ⟨e, ?_, he⟩
      rcases sym2_cases he with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Or.inl ha
      · exact Or.inr ha
    · obtain ⟨e, -, he, -⟩ := cnb_edge h
      refine ⟨e, ?_, Sym2.eq_swap.trans he⟩
      rcases sym2_cases he with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Or.inl ha
      · exact Or.inr ha
  · rintro ⟨e, hn, he⟩
    have h1 := (CG.cedge_ends (CG b r) e).1
    have h2 := (CG.cedge_ends (CG b r) e).2.1
    rcases hn with hn | hn <;> rcases sym2_cases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, Or.inl ⟨hn, h1⟩⟩
    · exact ⟨_, Or.inr ⟨hn, h1⟩⟩
    · exact ⟨_, Or.inr ⟨hn, h2⟩⟩
    · exact ⟨_, Or.inl ⟨hn, h2⟩⟩

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.adjF_emb
