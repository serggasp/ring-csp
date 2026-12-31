/-
Paper II, `cor:directed-multiway-cuts`, reduction form: proof of
`PaperII.Batch4.CorDirectedMultiwayCutsR`. Does not depend on `TandonHyp`.

Informal proof (main.tex, tab:enc-directed): `H'` is the disjoint union of the `2d` copies
`H^{b,c}`; `W'`, `T'` are the copies in `H^{b,c}` of the terminals `t_i` with `i_b = c`, resp.
`i_b = 1 - c`; the variables, clauses and lem:size-cost of cor:directed-counts (i). A directed path
stays in one copy, and two distinct terminals differ in some binary digit `b < d`.
-/
import PaperII.Proofs.DirectedCounts
import PaperII.Proofs.DirectedCountsIII

namespace PaperII.Batch4.Proofs.DirectedMultiwayCuts

open PaperII PaperII.Batch1 PaperII.Batch2 PaperII.Batch3 PaperII.Batch4 PaperII.Batch4.DirSC Finset
open PaperII.Batch4.Proofs.DirectedCounts
open PaperII.Batch4.Proofs.DirectedCountsIII (pr pr_xq copies_adj)

variable (X : DGraph) (q : ℕ)

/-- Arcs of `H'[U']` for `U'` = all copies of `Yᶜ`. -/
lemma adjIn_copies (U : Set (Fin X.n)) (a b : Fin (q * X.n)) :
    adjIn (copies q X.H) {a | (pr X q a).2 ∈ U} a b ↔ (pr X q a).1 = (pr X q b).1 ∧
      adjIn X.H U (pr X q a).2 (pr X q b).2 := by
  simp only [adjIn, Set.mem_setOf_eq, copies_adj]
  tauto

lemma reach_copies (U : Set (Fin X.n)) (a b : Fin (q * X.n)) :
    ReachIn (copies q X.H) {a | (pr X q a).2 ∈ U} a b ↔ (pr X q a).1 = (pr X q b).1 ∧
      ReachIn X.H U (pr X q a).2 (pr X q b).2 := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨rfl, Relation.ReflTransGen.refl⟩
    | tail _ hbc ih =>
      obtain ⟨he, hadj⟩ := (adjIn_copies X q U _ _).1 hbc
      exact ⟨ih.1.trans he, ih.2.tail hadj⟩
  · rintro ⟨he, h⟩
    obtain ⟨⟨c, u⟩, rfl⟩ := finProdFinEquiv.surjective a
    obtain ⟨⟨c', v⟩, rfl⟩ := finProdFinEquiv.surjective b
    have e1 : pr X q (finProdFinEquiv (c, u)) = (c, u) := by simp [pr]
    have e2 : pr X q (finProdFinEquiv (c', v)) = (c', v) := by simp [pr]
    rw [e1, e2] at he h
    simp only at he h
    subst he
    have := Relation.ReflTransGen.lift (fun w => (finProdFinEquiv (c, w) : Fin (q * X.n)))
      (fun x y hxy => (adjIn_copies X q U _ _).2 (by
        have e3 : ∀ w, pr X q (finProdFinEquiv (c, w)) = (c, w) := fun w => by simp [pr]
        rw [e3, e3]; exact ⟨rfl, hxy⟩)) u v h
    exact this

lemma mem_termSet (T : List (Fin X.n)) (side : Bool) (a : Fin (2 * DMW.d T.length * X.n)) :
    a ∈ DMW.termSet X T side ↔ ∃ i : Fin T.length, T.get i = (pr X _ a).2 ∧
      (Nat.testBit i (((pr X _ a).1 : ℕ) / 2) = (((pr X _ a).1 : ℕ) % 2 == 1)) = side := by
  simp [DMW.termSet, pr]

/-- Two distinct indices below `2^d` differ in a digit `b < d`. -/
lemma exists_digit {i i' d : ℕ} (hi : i < 2 ^ d) (hi' : i' < 2 ^ d) (h : i ≠ i') :
    ∃ b < d, Nat.testBit i b ≠ Nat.testBit i' b := by
  by_contra hc
  simp only [not_exists, not_and, not_not] at hc
  apply h
  refine Nat.eq_of_testBit_eq fun b => ?_
  by_cases hb : b < d
  · exact hc b hb
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hi' (Nat.pow_le_pow_right (by norm_num) (by omega)))]

lemma sep_iff (T : List (Fin X.n)) (hT : T.Nodup) (Y : Finset (Fin X.n)) (hY : ∀ v ∈ T, v ∉ Y) :
    SeparatedOn (copies (2 * DMW.d T.length) X.H)
      {a | (pr X _ a).2 ∈ (↑Yᶜ : Set (Fin X.n))} ↑(DMW.termSet X T true) ↑(DMW.termSet X T false) ↔
      ∀ u ∈ T, ∀ v ∈ T, u ≠ v → ¬ ReachIn X.H (↑Yᶜ : Set (Fin X.n)) u v := by
  constructor
  · intro h u hu v hv huv hr
    obtain ⟨i, rfl⟩ := List.get_of_mem hu
    obtain ⟨i', rfl⟩ := List.get_of_mem hv
    have hii : (i : ℕ) ≠ i' := fun e => huv (by rw [Fin.ext e])
    have hp : T.length ≤ 2 ^ DMW.d T.length := Nat.le_pow_clog (by norm_num) _
    obtain ⟨b, hb, hbit⟩ := exists_digit (lt_of_lt_of_le i.isLt hp) (lt_of_lt_of_le i'.isLt hp) hii
    set c := Nat.testBit i b
    let ci : Fin (2 * DMW.d T.length) := ⟨2 * b + bn c, by unfold bn; split <;> omega⟩
    have hci1 : (ci : ℕ) / 2 = b := by simp only [ci]; unfold bn; split <;> omega
    have hci2 : ((ci : ℕ) % 2 == 1) = c := by
      simp only [ci]; unfold bn; split <;> rename_i hc <;> simp [hc]
    have hU : ∀ w ∈ T, xq ci w ∈ {a | (pr X _ a).2 ∈ (↑Yᶜ : Set (Fin X.n))} := fun w hw => by
      simp only [Set.mem_setOf_eq, pr_xq, Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe]
      exact hY w hw
    refine h (xq ci (T.get i)) ⟨?_, hU _ hu⟩ (xq ci (T.get i')) ⟨?_, hU _ hv⟩ ?_
    · rw [Finset.mem_coe, mem_termSet, pr_xq]
      exact ⟨i, rfl, by simp only [hci1, hci2, c]⟩
    · rw [Finset.mem_coe, mem_termSet, pr_xq]
      refine ⟨i', rfl, ?_⟩
      simp only [hci1, hci2, c]
      simpa using hbit.symm
    · rw [reach_copies, pr_xq, pr_xq]
      exact ⟨rfl, hr⟩
  · intro h a ⟨haW, haU⟩ t ⟨htT, htU⟩ hr
    rw [reach_copies] at hr
    rw [Finset.mem_coe, mem_termSet] at haW htT
    obtain ⟨i, hi, hia⟩ := haW
    obtain ⟨i', hi', hit⟩ := htT
    rw [hr.1] at hia
    have hne : i ≠ i' := by
      rintro rfl
      have := hia.symm.trans hit
      simp at this
    refine h _ (hi ▸ List.get_mem _ _) _ (hi' ▸ List.get_mem _ _) ?_ hr.2
    rw [← hi, ← hi']
    exact fun e => hne (hT.get_inj_iff.1 e)

section readings

variable (T : List (Fin X.n)) (r : Fin (2 * DMW.d T.length * X.n))

lemma W_ι (Y : Finset (Fin X.n)) : Wset (DMW.base X T r) (DCounts.vx' X) true (ι X Y) = Y := by
  ext v; simp only [Wset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (Eq.congr_left (ι_vx' X Y v)).trans (by simp)

lemma sel_ι0 (Y : Finset (Fin X.n)) : (DMW.base X T r).sel (ι X Y) =
    {a : Fin (2 * DMW.d T.length * X.n) | (pr X _ a).2 ∉ Y} := by
  ext a
  show ι X Y (DCounts.vx X (finProdFinEquiv.symm a).2) = true ↔ _
  rw [ι_vx, decide_eq_true_iff]; exact Iff.rfl

lemma sel_ι (Y : Finset (Fin X.n)) : (DMW.base X T r).sel (ι X Y) =
    {a : Fin (2 * DMW.d T.length * X.n) | (pr X _ a).2 ∈ (↑Yᶜ : Set (Fin X.n))} := by
  rw [sel_ι0]; ext a; simp

lemma weight_ι (Y : Finset (Fin X.n)) :
    (DMW.base X T r).D.weight (ι X Y) = if Disjoint Y T.toFinset then 1 else 0 := by
  have e := weight_nil (DMW.base X T r).D rfl (ι X Y)
  rw [e]
  have hi : (∀ c ∈ DCounts.pairClauses X ++ DCounts.keepClauses X T.toFinset, c.holds (ι X Y)) ↔
      Disjoint Y T.toFinset := by
    rw [List.forall_mem_append, keep_iff]
    exact ⟨fun h => h.2, fun h => ⟨pair_ι X Y, h⟩⟩
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hi.1 h1) h2
  · exact absurd (hi.2 h2) h1
  · rfl

end readings

/-- **cor:directed-multiway-cuts**, reduction. -/
theorem corDirectedMultiwayCutsR : CorDirectedMultiwayCutsR := by
  intro C hC
  refine ⟨2 * C + 3 + 40, fun X T r hκ hT hp => ⟨fun s h => ?_, fun j j' hj => ?_⟩⟩
  · classical
    rw [show DMW.inst X T r = fun j j' => scDir (DMW.base X T r) (DCounts.vx' X) true X.κ j j' from rfl,
      scSum_scDir (DMW.base X T r) (DCounts.vx' X) true X.κ X.n C (Wset_card_le _ _ _ X.n le_rfl)
        (Wset_cost_le _ _ _ _ X.n C le_rfl hκ), constantCoeff_sum0]
    unfold DMW.count
    rw [ConnTools.card_filter_eq_sum]
    symm
    refine ConnTools.sum_eq_of_section (ι X) (ι_inj X) _ _ (fun φ hφ => ?_) (fun Y => ?_)
    · have hw : (DMW.base X T r).D.weight φ = 0 := by
        have e := weight_nil (DMW.base X T r).D rfl φ
        rw [e]
        split_ifs with h1
        · exact absurd (fun c hc => h1 c (List.mem_append_left _ hc)) (pair_fail X φ hφ)
        · rfl
      simp [hw]
    · rw [W_ι, sel_ι, weight_ι]
      by_cases hd : Disjoint Y T.toFinset
      · have hY : ∀ v ∈ T, v ∉ Y := fun v hv hvY =>
          Finset.disjoint_left.1 hd hvY (List.mem_toFinset.2 hv)
        rw [if_pos hd]
        have := sep_iff X T hT Y hY
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd ⟨hY, h1.2.1, h1.2.2, this.1 h1.1⟩ h2
        · exact absurd ⟨this.2 h2.2.2.2, h2.2.1, h2.2.2.1⟩ h1
        · rfl
      · rw [if_neg hd, ite_self, if_neg]
        rintro ⟨hY, -⟩
        exact hd (Finset.disjoint_left.2 fun v hvY hvT => hY v (List.mem_toFinset.1 hvT) hvY)
  · obtain ⟨hj1, hj2, hj3, hj4⟩ := hj
    have hpos : 1 ≤ 2 * DMW.d T.length * X.n := Nat.one_le_iff_ne_zero.2 fun h0 => by
      have := r.isLt; omega
    have hn : 1 ≤ X.n := Nat.one_le_iff_ne_zero.2 fun h0 => by
      have : 2 * DMW.d T.length * X.n = 0 := Nat.mul_eq_zero.2 (Or.inr h0)
      omega
    have hS : (DMW.inst X T r j j').S = (3 + 2 * DMW.d T.length) * X.n := by
      have := scDir_S (DMW.base X T r) (DCounts.vx' X) true X.κ j j'
      rw [S_base0 (DMW.base X T r) rfl] at this
      exact this.trans (by simp [DMW.base, cd0]; ring)
    refine ⟨⟨scDir_arity _ _ _ _ 1 le_rfl (arity_nil _ rfl 1) j j', ?_⟩, hS.le⟩
    rw [hS]
    set S := (3 + 2 * DMW.d T.length) * X.n with hSdef
    have h3 : 3 * X.n ≤ S := by rw [hSdef]; nlinarith
    have hcl : (DMW.base X T r).D.clauses.length ≤ S ^ 2 := by
      show (DCounts.pairClauses X ++ DCounts.keepClauses X T.toFinset).length ≤ _
      rw [List.length_append, pair_length]
      have := keep_length X T.toFinset
      nlinarith
    exact encLen_scDir0 (DMW.base X T r) rfl _ true X.κ X.n C S hn le_rfl hκ j j'
      hj2 hj4 (by omega) (by omega) (by simp [DMW.base, cd0]; omega)
      (by simp only [DMW.base]; rw [hSdef]; nlinarith) hcl

end PaperII.Batch4.Proofs.DirectedMultiwayCuts

#print axioms PaperII.Batch4.Proofs.DirectedMultiwayCuts.corDirectedMultiwayCutsR
