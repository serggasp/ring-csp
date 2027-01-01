import PaperII.Proofs.Enc8BijGMainY11

/-! `enc:bijection` (Part G), vertex part: **the designated edge** `desE y` of a vertex `y` of
`Γ(𝔟,𝔯)` (the edge at its designated slot). It is never a copy edge, and every other edge is the
designated edge of exactly one vertex; hence sums over the vertices of their designated edges are
sums over the edges that are not copy edges. -/

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}

variable {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}

variable (hb hr) in
/-- The designated edge of `y`. -/
def desE (y : Fin (CG b r).nV) : Option (Fin (CG b r).M1) :=
  (desSlot (emb hb hr y)).bind (CG.cedge (CG b r) y)

lemma desE_spec {y : Fin (CG b r).nV} {e : Fin (CG b r).M1} (h : desE hb hr y = some e) :
    ∃ s, desSlot (emb hb hr y) = some s ∧ CG.cedge (CG b r) y s = some e ∧
      ¬ (CG b r).IsCopy e ∧
      ((y = ((CG b r).ends e).1 ∧ s = CG.eslot (CG b r) e) ∨
        (y = ((CG b r).ends e).2 ∧ s = .item ∧ CG.eslot (CG b r) e = .item)) := by
  unfold desE at h
  cases hs : desSlot (emb hb hr y) with
  | none => rw [hs] at h; cases h
  | some s =>
    rw [hs, Option.bind_some] at h
    have hsl := (cedge_isSome_of_desSlot hb hr hs).2
    refine ⟨s, rfl, h, ?_⟩
    have hcopy : ¬ (CG b r).IsCopy e := by
      intro hc
      rcases CG.cedge_eq_some (CG b r) h with ⟨-, h2⟩ | ⟨-, h2⟩ <;>
      · unfold CG.eslot at h2; rw [if_pos (show (e : ℕ) < 2 * (CG b r).nI from hc)] at h2
        rcases hsl with rfl | rfl <;> simp [ESlot.dual] at h2
    refine ⟨hcopy, ?_⟩
    rcases CG.cedge_eq_some (CG b r) h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · right
      refine ⟨h1, ?_⟩
      unfold CG.eslot at h2 ⊢
      rw [if_neg (show ¬ (e : ℕ) < 2 * (CG b r).nI from hcopy)] at h2 ⊢
      by_cases h3 : (e : ℕ) < 3 * (CG b r).nI
      · rw [if_pos h3] at h2 ⊢; exact ⟨h2, rfl⟩
      · rw [if_neg h3] at h2; rcases hsl with rfl | rfl <;> cases h2

lemma eslot_item {e : Fin (CG b r).M1} (h : CG.eslot (CG b r) e = .item) :
    2 * (CG b r).nI ≤ (e : ℕ) ∧ (e : ℕ) < 3 * (CG b r).nI := by
  unfold CG.eslot at h
  split_ifs at h with h1 h2
  · exact ⟨not_lt.1 h1, h2⟩

/-- **Injectivity**: an edge is the designated edge of at most one vertex. -/
theorem desE_inj {y y' : Fin (CG b r).nV} {e : Fin (CG b r).M1} (h : desE hb hr y = some e)
    (h' : desE hb hr y' = some e) : y = y' := by
  obtain ⟨s, hs, -, -, hy⟩ := desE_spec h
  obtain ⟨s', hs', -, -, hy'⟩ := desE_spec h'
  have key : ∀ {a c : Fin (CG b r).nV} {sa sc : ESlot}, desSlot (emb hb hr a) = some sa →
      desSlot (emb hb hr c) = some sc → (a = ((CG b r).ends e).1 ∧ sa = CG.eslot (CG b r) e) →
      (c = ((CG b r).ends e).2 ∧ sc = .item ∧ CG.eslot (CG b r) e = .item) → False := by
    intro a c sa sc ha hc ⟨ha1, ha2⟩ ⟨hc1, hc2, hc3⟩
    obtain ⟨q1, q2⟩ := eslot_item hc3
    obtain ⟨e1, e2⟩ := CG.ends_item (CG b r) e q1 q2
    have hk : (e : ℕ) - 2 * (CG b r).nI < (CG b r).nI := by omega
    have hp := des_pair hb hr ((e : ℕ) - 2 * (CG b r).nI) hk
    have hV := (CG b r).nV_eq
    rw [n_CG] at hV
    have b0 : (keyData x C).n + 2 * ((e : ℕ) - 2 * (CG b r).nI) < (CG b r).nV := by omega
    have b1 : (keyData x C).n + 2 * ((e : ℕ) - 2 * (CG b r).nI) + 1 < (CG b r).nV := by omega
    have hA : a = ⟨_, b0⟩ := Fin.ext (by rw [ha1]; exact e1)
    have hC : c = ⟨_, b1⟩ := Fin.ext (by rw [hc1]; exact e2)
    rw [← hA, ← hC, ha, ha2, hc3] at hp
    exact hp.1 rfl (by rw [hc, hc2])
  rcases hy with h1 | h1 <;> rcases hy' with h2 | h2
  · rw [h1.1, h2.1]
  · exact (key hs hs' h1 h2).elim
  · exact (key hs' hs h2 h1).elim
  · rw [h1.1, h2.1]

/-- **Surjectivity**: every edge that is not a copy edge is a designated edge. -/
theorem desE_surj {e : Fin (CG b r).M1} (he : ¬ (CG b r).IsCopy e) : ∃ y, desE hb hr y = some e := by
  have hE := CG.cedge_ends (CG b r) e
  unfold CopyData.IsCopy at he
  by_cases h3 : (e : ℕ) < 3 * (CG b r).nI
  · have hsl : CG.eslot (CG b r) e = .item := by unfold CG.eslot; rw [if_neg he, if_pos h3]
    rw [hsl] at hE
    obtain ⟨e1, e2⟩ := CG.ends_item (CG b r) e (not_lt.1 he) h3
    have hk : (e : ℕ) - 2 * (CG b r).nI < (CG b r).nI := by omega
    have hp := des_pair hb hr ((e : ℕ) - 2 * (CG b r).nI) hk
    have hV := (CG b r).nV_eq
    rw [n_CG] at hV
    have b0 : (keyData x C).n + 2 * ((e : ℕ) - 2 * (CG b r).nI) < (CG b r).nV := by omega
    have b1 : (keyData x C).n + 2 * ((e : ℕ) - 2 * (CG b r).nI) + 1 < (CG b r).nV := by omega
    have hA : ((CG b r).ends e).1 = ⟨_, b0⟩ := Fin.ext e1
    have hC : ((CG b r).ends e).2 = ⟨_, b1⟩ := Fin.ext e2
    rw [← hA, ← hC] at hp
    by_cases h0 : desSlot (emb hb hr ((CG b r).ends e).1) = some .item
    · exact ⟨_, by unfold desE; rw [h0, Option.bind_some]; exact hE.2.2.1⟩
    · have h1 : desSlot (emb hb hr ((CG b r).ends e).2) = some .item := by
        by_contra h; exact h0 (hp.2 h)
      exact ⟨_, by unfold desE; rw [h1, Option.bind_some]; exact hE.2.2.2⟩
  · have hsl : CG.eslot (CG b r) e = .dumR := by unfold CG.eslot; rw [if_neg he, if_neg h3]
    rw [hsl] at hE
    obtain ⟨e1, -⟩ := CG.ends_dummy (CG b r) e (not_lt.1 h3)
    have hM := (CG b r).M1_eq
    have hlt : (((CG b r).ends e).1 : ℕ) + 1 < (keyData x C).n := by
      have := e.2; simp only [n_CG] at *; omega
    have hlt' : (((CG b r).ends e).1 : ℕ) < (keyData x C).n := by omega
    obtain ⟨k0, p0⟩ := pKind_emb_anchor hb hr hlt'
    have hd : desSlot (emb hb hr ((CG b r).ends e).1) = some .dumR := by
      unfold desSlot
      rw [if_neg, if_pos ⟨k0, by rw [p0]; exact hlt⟩]
      rintro (⟨h, -⟩ | h)
      · omega
      · have := h.1; omega
    exact ⟨_, by unfold desE; rw [hd, Option.bind_some]; exact hE.2.2.1⟩

/-- **Sums over designated edges.** -/
theorem sum_desE (F : Fin (CG b r).M1 → ℤ) :
    ∑ y : Fin (CG b r).nV, (desE hb hr y).elim 0 F =
      ∑ e ∈ univ.filter (fun e => ¬ (CG b r).IsCopy e), F e := by
  have h1 : ∀ e ∈ univ.filter (fun e => ¬ (CG b r).IsCopy e),
      F e = ∑ y : Fin (CG b r).nV, (if desE hb hr y = some e then F e else 0) := by
    intro e he
    obtain ⟨y, hy⟩ := desE_surj (hb := hb) (hr := hr) (mem_filter.1 he).2
    rw [Finset.sum_eq_single y]
    · rw [if_pos hy]
    · intro y' _ hy'; rw [if_neg]; intro h; exact hy' (desE_inj h hy)
    · intro h; exact absurd (mem_univ _) h
  rw [sum_congr rfl h1, Finset.sum_comm]
  refine sum_congr rfl fun y _ => ?_
  cases hy : desE hb hr y with
  | none => simp
  | some e =>
    rw [Option.elim_some, Finset.sum_eq_single e]
    · rw [if_pos rfl]
    · intro e' _ he'; rw [if_neg]; intro h; exact he' (Option.some.inj h).symm
    · intro h
      obtain ⟨s, -, -, hc, -⟩ := desE_spec hy
      exact absurd (mem_filter.2 ⟨mem_univ e, hc⟩) h

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.sum_desE
