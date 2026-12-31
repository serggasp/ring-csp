import PaperII.Proofs.Enc8BijGMainY10

/-! `enc:bijection` (Part G), vertex part: **designated ends.** Every edge of `Γ(𝔟,𝔯)` that is not a
copy edge has exactly one end `y` whose designated slot lists it: the first port of a test pair,
the issuer port of a retained arc (retained arcs are not loops and are issued at an end), the left
anchor of a dummy edge. -/

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}

variable {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}

lemma desSlot_item_iff {y : Fin (CG b r).nV} (h1 : (keyData x C).n ≤ (y : ℕ)) :
    desSlot (emb hb hr y) = some .item ↔
      (pKind (emb hb hr y) = 1 ∧ pA (emb hb hr y) % 2 = 0) ∨ IsIssuerPort (emb hb hr y) := by
  have hk0 : pKind (emb hb hr y) ≠ 0 := fun h => by
    have := (pKind_emb_eq0 hb hr y).1 h; omega
  unfold desSlot
  by_cases hc : (pKind (emb hb hr y) = 1 ∧ pA (emb hb hr y) % 2 = 0) ∨ IsIssuerPort (emb hb hr y)
  · rw [if_pos hc]; simp only [hc]
  · rw [if_neg hc, if_neg (fun h => hk0 h.1)]; simp only [hc, reduceCtorEq]

variable (hb hr) in
/-- **Exactly one port of an item is designated.** -/
theorem des_pair (k : ℕ) (hk : k < (CG b r).nI) :
    desSlot (emb hb hr ⟨(keyData x C).n + 2 * k, by have := (CG b r).nV_eq; simp only [n_CG] at *; omega⟩) =
        some .item ↔
      desSlot (emb hb hr ⟨(keyData x C).n + 2 * k + 1, by
        have := (CG b r).nV_eq; simp only [n_CG] at *; omega⟩) ≠ some .item := by
  set y0 : Fin (CG b r).nV := ⟨(keyData x C).n + 2 * k, _⟩ with hy0
  set y1 : Fin (CG b r).nV := ⟨(keyData x C).n + 2 * k + 1, _⟩ with hy1
  have a0 : (keyData x C).n ≤ (y0 : ℕ) := by simp only [y0]; omega
  have a1 : (keyData x C).n ≤ (y1 : ℕ) := by simp only [y1]; omega
  have i0 : ((y0 : ℕ) - (keyData x C).n) / 2 = k := by simp only [y0]; omega
  have i1 : ((y1 : ℕ) - (keyData x C).n) / 2 = k := by simp only [y1]; omega
  have s0 : ((y0 : ℕ) - (keyData x C).n) % 2 = 0 := by simp only [y0]; omega
  have s1 : ((y1 : ℕ) - (keyData x C).n) % 2 = 1 := by simp only [y1]; omega
  rw [ne_eq, desSlot_item_iff a0, desSlot_item_iff a1]
  by_cases hp : k < (keyData x C).r'
  · obtain ⟨k0, p0⟩ := pKind_emb_perm hb hr a0 (by rw [i0]; exact hp)
    obtain ⟨k1, p1⟩ := pKind_emb_perm hb hr a1 (by rw [i1]; exact hp)
    have n0 : ¬ IsIssuerPort (emb hb hr y0) := fun h => by have := h.1; omega
    have n1 : ¬ IsIssuerPort (emb hb hr y1) := fun h => by have := h.1; omega
    rw [p0, p1]
    simp only [k0, k1, n0, n1, or_false, true_and]
    rw [s0, s1]; simp
  · simp only [not_lt] at hp
    obtain ⟨e, he, hk0⟩ := pKind_emb_host hb hr a0 (by rw [i0]; exact hp)
    obtain ⟨e', he', hk1⟩ := pKind_emb_host hb hr a1 (by rw [i1]; exact hp)
    rw [i0] at he; rw [i1] at he'
    rw [he] at he'; obtain rfl := Option.some.inj he'
    have hK0 : pKind (emb hb hr y0) = 2 := pKind_emb_two hb hr a0 (by rw [i0]; exact hp)
    have hK1 : pKind (emb hb hr y1) = 2 := pKind_emb_two hb hr a1 (by rw [i1]; exact hp)
    have ok := arcOK hb (keyData_noloop x C) (Finset.mem_filter.1 hr).2.1 (Finset.mem_filter.1 hr).2.2.1
      (mem_retList (List.mem_of_getElem? he))
    have j0 : IsIssuerPort (emb hb hr y0) ↔ (e.issuer : ℕ) = e.tail := by
      unfold IsIssuerPort; rw [hk0, s0]
      simp only [hK0, true_and, List.getD_cons_succ, List.getD_cons_zero, if_true]
    have j1 : IsIssuerPort (emb hb hr y1) ↔ (e.issuer : ℕ) = e.head := by
      unfold IsIssuerPort; rw [hk1, s1]
      simp only [hK1, true_and, List.getD_cons_succ, List.getD_cons_zero, one_ne_zero, if_false]
    rw [j0, j1]
    simp only [hK0, hK1, OfNat.ofNat_ne_one, false_and, false_or]
    have hne := ok.ne
    rcases ok.iss with h | h
    · rw [← h]; exact ⟨fun _ e2 => hne (Fin.ext (by omega)), fun _ => rfl⟩
    · rw [← h]; exact ⟨fun e1 _ => hne (Fin.ext (by omega)), fun h' => absurd rfl h'⟩

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.des_pair
