/-
Paper II, Appendix A, Part G, `enc:parameters`: the constant `c_id` of relative names is
bounded by an absolute constant. A potential vertex has at most `16 t_c |Ball_{2·4^c}|`
neighbours of mass class `c` in `Γ^pot(𝔟)`, so a relative name of a vertex of class `c` has
`O(λ 4^c)` bits, which is `O(λ m(w))`.
-/
import PaperII.Proofs.Enc8ParamsG17

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.multiGoal false

namespace PaperII.Batch8

namespace G

namespace Enc8ParamsG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 Enc8PayloadG

open Classical

noncomputable section

variable {B C : ℕ} {x : RedInput} {b : ExtBranch (keyData x C)}

/-- Vertex codes. -/
abbrev Code := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

lemma vpot0 {c : Code} (hc : c ∈ Vpot x C b) (h : c.1 = 0) : c = (0, c.2.1, 0, 0, 0, 0) := by
  rcases Enc8PayloadG.mem_Vpot_cases hc with ⟨v, -, rfl⟩ | ⟨p, -, rfl⟩ |
    ⟨i, -, ρ, -, y, z, k, -, -, -, rfl⟩ <;> simp_all

lemma vpot1 {c : Code} (hc : c ∈ Vpot x C b) (h : c.1 = 1) : c = (1, c.2.1, 0, 0, 0, 0) := by
  rcases Enc8PayloadG.mem_Vpot_cases hc with ⟨v, -, rfl⟩ | ⟨p, -, rfl⟩ |
    ⟨i, -, ρ, -, y, z, k, -, -, -, rfl⟩ <;> simp_all

lemma vpot2 {c : Code} (hc : c ∈ Vpot x C b) (h : c.1 = 2) :
    ∃ i ρ k : ℕ, ∃ y z : Fin (keyData x C).n, ρ < 4 ∧ 1 ≤ k ∧ k ≤ (params x).t i ∧
      (undir (G0 (params x) b)).edist y z ≤ 2 * 4 ^ i ∧ c = (2, i, ρ, (y : ℕ), k, (z : ℕ)) := by
  rcases Enc8PayloadG.mem_Vpot_cases hc with ⟨v, -, rfl⟩ | ⟨p, -, rfl⟩ |
    ⟨i, -, ρ, hρ, y, z, k, hk1, hk2, hd, rfl⟩
  · simp at h
  · simp at h
  · refine ⟨i, ρ, k, y, z, hρ, hk1, ?_, hd, rfl⟩
    have := Enc8RecId.params_t x i
    split_ifs at hk2 <;> omega

lemma potTask_hosted {c : Code} (h : c.1 = 2) : potTask x C c = c.2.2.2.2.2 := by
  unfold potTask; simp [h]

lemma fp_task {v : ℕ} {c : Code} (hc : c ∈ fixedPath x C v) : potTask x C c = v := by
  unfold fixedPath at hc
  simp only [List.mem_cons, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq] at hc
  rcases hc with rfl | ⟨p, ⟨-, hp⟩, rfl⟩
  · simp [potTask]
  · exact hp

lemma fp_nodup (v : ℕ) : (fixedPath x C v).Nodup := by
  unfold fixedPath
  refine List.nodup_cons.2 ⟨?_, ?_⟩
  · simp
  · refine List.Nodup.map (fun p q h => by simpa using h) ?_
    exact (List.nodup_range).filter _

lemma idx_of_get {L : List Code} (hL : L.Nodup) {k : ℕ} {a : Code} (h : L[k]? = some a) :
    L.idxOf a = k := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact hL.idxOf_getElem k hk

/-- The hosted ports of class `c` at task `t`. -/
def hostedAt (b : ExtBranch (keyData x C)) (c t : ℕ) : Finset Code :=
  if h : t < (keyData x C).n then
    (((range 4) ×ˢ (Icc 1 ((params x).t c))) ×ˢ ball (params x) b (2 * 4 ^ c) ⟨t, h⟩).image
      fun q : (ℕ × ℕ) × Fin (keyData x C).n => (2, c, q.1.1, (q.2 : ℕ), q.1.2, t)
  else ∅

/-- The hosted ports of class `c` with the identifier of `cu` and any end. -/
def revSet (b : ExtBranch (keyData x C)) (c : ℕ) (cu : Code) : Finset Code :=
  if h : cu.2.2.2.1 < (keyData x C).n then
    (ball (params x) b (2 * 4 ^ c) ⟨cu.2.2.2.1, h⟩).image
      fun v : Fin (keyData x C).n => (2, c, cu.2.2.1, cu.2.2.2.1, cu.2.2.2.2.1, (v : ℕ))
  else ∅

/-- At most eight further neighbours. -/
def smallNb (x : RedInput) (C : ℕ) (cu : Code) : Finset Code :=
  let L := fixedPath x C (potTask x C cu)
  let j := L.idxOf cu
  let d : Code := (0, 0, 0, 0, 0, 0)
  [(2, cu.2.1, cu.2.2.1, cu.2.2.2.1, cu.2.2.2.2.1, cu.2.2.2.1), (L[j + 1]?).getD d,
    (L[j - 1]?).getD d, L.getLast?.getD d, (1, 2 * (cu.2.1 / 2), 0, 0, 0, 0),
    (1, 2 * (cu.2.1 / 2) + 1, 0, 0, 0, 0), (0, cu.2.1 + 1, 0, 0, 0, 0),
    (0, cu.2.1 - 1, 0, 0, 0, 0)].toFinset

lemma card_smallNb (cu : Code) : (smallNb x C cu).card ≤ 8 :=
  (List.toFinset_card_le _).trans (by simp)

lemma card_hostedAt (hb : b ∈ extBranches (keyData x C) (params x)) (c t : ℕ) :
    (hostedAt b c t).card ≤ 4 * (params x).t c * 2 ^ ((2 * lam x.Ngen + 1) * (2 * 4 ^ c)) := by
  unfold hostedAt
  split_ifs with h
  · refine card_image_le.trans ?_
    rw [card_product, card_product, card_range, Nat.card_Icc]
    have := Enc8PayloadG.card_ball_le (N := x.Ngen) hb (2 * 4 ^ c) ⟨t, h⟩
    have e : (params x).t c + 1 - 1 = (params x).t c := by omega
    rw [e]
    exact Nat.mul_le_mul_left _ this
  · simp

lemma card_revSet (hb : b ∈ extBranches (keyData x C) (params x)) (c : ℕ) (cu : Code) :
    (revSet b c cu).card ≤ 2 ^ ((2 * lam x.Ngen + 1) * (2 * 4 ^ c)) := by
  unfold revSet
  split_ifs with h
  · exact card_image_le.trans (Enc8PayloadG.card_ball_le (N := x.Ngen) hb _ _)
  · simp

lemma mem_hostedAt {cw : Code} (hcw : cw ∈ Vpot x C b) (h2 : cw.1 = 2) {c t : ℕ}
    (hc : cw.2.1 = c) (ht : cw.2.2.2.2.2 = t) : cw ∈ hostedAt b c t := by
  obtain ⟨i, ρ, k, y, z, hρ, hk1, hk2, hd, rfl⟩ := vpot2 hcw h2
  simp only at hc ht
  subst hc ht
  unfold hostedAt
  rw [dif_pos z.2]
  refine mem_image.2 ⟨((ρ, k), y), ?_, rfl⟩
  refine mem_product.2 ⟨mem_product.2 ⟨mem_range.2 hρ, mem_Icc.2 ⟨hk1, hk2⟩⟩, ?_⟩
  simp only [ball, mem_filter, mem_univ, true_and]
  rw [SimpleGraph.edist_comm]; exact hd

lemma mem_revSet {cw cu : Code} (hcw : cw ∈ Vpot x C b) (h2 : cw.1 = 2) {c : ℕ}
    (hc : cw.2.1 = c) (h3 : cw.2.2.1 = cu.2.2.1) (h4 : cw.2.2.2.1 = cu.2.2.2.1)
    (h5 : cw.2.2.2.2.1 = cu.2.2.2.2.1) : cw ∈ revSet b c cu := by
  obtain ⟨i, ρ, k, y, z, hρ, hk1, hk2, hd, rfl⟩ := vpot2 hcw h2
  simp only at hc h3 h4 h5
  subst hc
  unfold revSet
  rw [dif_pos (by rw [← h4]; exact y.2)]
  refine mem_image.2 ⟨z, ?_, ?_⟩
  · simp only [ball, mem_filter, mem_univ, true_and]
    have : (⟨cu.2.2.2.1, by rw [← h4]; exact y.2⟩ : Fin (keyData x C).n) = y :=
      Fin.ext h4.symm
    rw [this]; exact hd
  · rw [h3, h4, h5]

/-- Every neighbour of class `c` of a code lies in the three sets. -/
lemma mem_nb {cu cw : Code} (hcu : cu ∈ Vpot x C b) (hcw : cw ∈ Vpot x C b)
    (hadj : potAdj x C b cu cw ∨ potAdj x C b cw cu) {c : ℕ} (hcls : cw.1 = 2 → cw.2.1 = c) :
    cw ∈ hostedAt b c (potTask x C cu) ∪ revSet b c cu ∪ smallNb x C cu := by
  have hS : cw ∈ [(2, cu.2.1, cu.2.2.1, cu.2.2.2.1, cu.2.2.2.2.1, cu.2.2.2.1),
      ((fixedPath x C (potTask x C cu))[(fixedPath x C (potTask x C cu)).idxOf cu + 1]?).getD
        (0, 0, 0, 0, 0, 0),
      ((fixedPath x C (potTask x C cu))[(fixedPath x C (potTask x C cu)).idxOf cu - 1]?).getD
        (0, 0, 0, 0, 0, 0),
      (fixedPath x C (potTask x C cu)).getLast?.getD (0, 0, 0, 0, 0, 0),
      (1, 2 * (cu.2.1 / 2), 0, 0, 0, 0),
      (1, 2 * (cu.2.1 / 2) + 1, 0, 0, 0, 0), (0, cu.2.1 + 1, 0, 0, 0, 0),
      (0, cu.2.1 - 1, 0, 0, 0, 0)] →
      cw ∈ hostedAt b c (potTask x C cu) ∪ revSet b c cu ∪ smallNb x C cu := by
    intro he
    refine mem_union_right _ ?_
    unfold smallNb
    simp only []
    rw [List.mem_toFinset]; exact he
  have hH : cw.1 = 2 → cw.2.2.2.2.2 = potTask x C cu →
      cw ∈ hostedAt b c (potTask x C cu) ∪ revSet b c cu ∪ smallNb x C cu := fun h2 ht =>
    mem_union_left _ (mem_union_left _ (mem_hostedAt hcw h2 (hcls h2) ht))
  rcases hadj with ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩
  · rcases h with ⟨v, k, h1, h2⟩ | ⟨v, h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
    · have hv : potTask x C cu = v := fp_task (List.mem_of_getElem? h1)
      subst hv
      have hi := idx_of_get (fp_nodup _) h1
      exact hS (by simp only [List.mem_cons, List.not_mem_nil, or_false]; right; left; rw [hi, h2]; rfl)
    · have hv : potTask x C cu = v := fp_task (List.mem_of_getLast? h1)
      subst hv
      exact hH h2 (by rw [← potTask_hosted h2, h3])
    · exact hH h2 (by rw [← potTask_hosted h2, h3])
    · have e := vpot1 hcw h2
      generalize hp : cw.2.1 = p at e h3
      rw [e] at hS ⊢
      have : p = 2 * (cu.2.1 / 2) ∨ p = 2 * (cu.2.1 / 2) + 1 := by omega
      rcases this with hq | hq
      · exact hS (by simp only [List.mem_cons, List.not_mem_nil, or_false]; right; right; right; right; left; rw [hq])
      · exact hS (by simp only [List.mem_cons, List.not_mem_nil, or_false]; right; right; right; right; right; left; rw [hq])
    · exact hS (by simp only [List.mem_cons, List.not_mem_nil, or_false]; left; exact h4)
    · have e := vpot0 hcw h2
      exact hS (by simp only [List.mem_cons, List.not_mem_nil, or_false]; right; right; right; right; right; right; left; rw [e, h3])
  · rcases h with ⟨v, k, h1, h2⟩ | ⟨v, h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
    · have hv : potTask x C cu = v := fp_task (List.mem_of_getElem? h2)
      subst hv
      have hi := idx_of_get (fp_nodup _) h2
      exact hS (by simp only [List.mem_cons, List.not_mem_nil, or_false]; right; right; left; rw [hi, Nat.add_sub_cancel, h1]; rfl)
    · subst h3
      exact hS (by simp only [List.mem_cons, List.not_mem_nil, or_false]; right; right; right; left; rw [h1]; rfl)
    · exact hH h1 (by rw [← potTask_hosted h1, h3])
    · have e := vpot1 hcw h1
      generalize hp : cw.2.1 = p at e h3
      rw [e] at hS ⊢
      have : p = 2 * (cu.2.1 / 2) ∨ p = 2 * (cu.2.1 / 2) + 1 := by omega
      rcases this with hq | hq
      · exact hS (by simp only [List.mem_cons, List.not_mem_nil, or_false]; right; right; right; right; left; rw [hq])
      · exact hS (by simp only [List.mem_cons, List.not_mem_nil, or_false]; right; right; right; right; right; left; rw [hq])
    · subst h4
      exact mem_union_left _ (mem_union_right _ (mem_revSet hcw h1 (hcls h1) rfl rfl rfl))
    · have e := vpot0 hcw h1
      exact hS (by simp only [List.mem_cons, List.not_mem_nil, or_false]; right; right; right; right; right; right; right; rw [e, h3]; simp)

lemma filter_card_le {α β : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] (f : α → β)
    (hf : Function.Injective f) (T : Finset β) (h : ∀ a, P a → f a ∈ T) :
    ((univ : Finset α).filter P).card ≤ T.card :=
  card_le_card_of_injOn f (fun a ha => h a (mem_filter.1 ha).2) (fun a _ b _ e => hf e)

lemma adj_codes {z w : PV x C b} (h : (potGr b).Adj z w) :
    potAdj x C b (pcode z) (pcode w) ∨ potAdj x C b (pcode w) (pcode z) := by
  rw [potGr, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h | h <;> rcases h with h | h <;> simp_all

/-- The neighbours of class `c`. -/
lemma nbr_len (hb : b ∈ extBranches (keyData x C) (params x)) (z : PV x C b) (c : ℕ) :
    (nbrCls z c).length ≤
      16 * (params x).t c * 2 ^ ((2 * lam x.Ngen + 1) * (2 * 4 ^ c)) := by
  unfold nbrCls
  rw [length_sort]
  have h1 := filter_card_le (fun w => (potGr b).Adj z w ∧ pCls w = c) pcode pcode_inj
    (hostedAt b c (potTask x C (pcode z)) ∪ revSet b c (pcode z) ∪ smallNb x C (pcode z))
    (fun w (hw : (potGr b).Adj z w ∧ pCls w = c) => by
      have hA := adj_codes hw.1
      have hz := (pcode_spec z).1
      have hw' := (pcode_spec w).1
      refine mem_nb hz hw' hA ?_
      intro h2
      have hcl := hw.2
      have : pKind w = 2 := by rw [pKind_eq]; exact h2
      unfold pCls at hcl; rw [if_pos this, pA_eq] at hcl; exact hcl)
  refine h1.trans ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add (card_hostedAt hb _ _) (card_revSet hb _ _))) (card_smallNb _))) |>.trans ?_
  have ht := Enc8RecId.params_t x c
  have hB : 1 ≤ 2 ^ ((2 * lam x.Ngen + 1) * (2 * 4 ^ c)) := Nat.one_le_two_pow
  set T := (params x).t c
  set Bb := 2 ^ ((2 * lam x.Ngen + 1) * (2 * 4 ^ c))
  have : 1 ≤ T * Bb := Nat.one_le_iff_ne_zero.2 (by positivity)
  have e1 : 4 * T * Bb = 4 * (T * Bb) := by ring
  have e2 : 16 * T * Bb = 16 * (T * Bb) := by ring
  have e3 : Bb ≤ T * Bb := Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- `c_id ≤ 16`. -/
theorem cidG_le16 (hb : b ∈ extBranches (keyData x C) (params x)) : cidG x C b ≤ 16 := by
  unfold cidG
  refine Finset.sup_le fun zw _ => ?_
  simp only
  set z := zw.1
  set w := zw.2
  set c := pCls w with hc
  have hL : (params x).lam = lam x.Ngen := rfl
  have hL1 : 1 ≤ lam x.Ngen := Enc8Final.lam_pos x.Ngen
  have hm : pMass w = 4 ^ c := by
    unfold pMass potMass; rw [hc]; unfold pCls
    rw [pKind_eq, pA_eq]
    split_ifs <;> simp
  -- the length of the name
  have hlen : (relName z w).length ≤
      (2 * c + 2) + (4 + (2 ^ c + c + 1) + (2 * lam x.Ngen + 1) * (2 * 4 ^ c)) := by
    unfold relName
    rw [List.length_append, Enc8CheckProg.natBits_length, ← hc]
    have h1 := Batch7.Proofs.RedBounds.gl_le c
    simp only [Batch7.Proofs.RedBounds.gl] at h1
    refine Nat.add_le_add h1 (Nat.clog_le_of_le_pow ?_)
    refine (nbr_len hb z c).trans (le_of_eq ?_)
    have ht : (params x).t c = 2 ^ (2 ^ c + c + 1) := rfl
    rw [ht, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add, ← pow_add]
  rw [hm, hL]
  set X := 4 ^ c with hX
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by norm_num)
  set P := lam x.Ngen * X with hP
  have hXP : X ≤ P := Nat.le_mul_of_pos_left _ (by omega)
  have hP1 : 1 ≤ P := le_trans hX1 hXP
  have hmax : max 1 P = P := max_eq_right hP1
  rw [hmax]
  apply Nat.div_le_of_le_mul
  have hc1 : c + 1 ≤ 2 ^ c := Nat.lt_two_pow_self
  have hc2 : 2 ^ c ≤ X := by rw [hX]; exact Nat.pow_le_pow_left (by norm_num) c
  have e : (2 * lam x.Ngen + 1) * (2 * X) = 4 * P + 2 * X := by rw [hP]; ring
  omega

end

end Enc8ParamsG

end G

end PaperII.Batch8

#print axioms PaperII.Batch8.G.Enc8ParamsG.cidG_le16
