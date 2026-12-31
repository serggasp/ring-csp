/-
Paper II, `cor:fas`, reduction form: proof of `PaperII.Batch4.CorFasR`. Does not depend on
`TandonHyp`.

Route: the surjections `Fin n → Fin n` are the bijections; the product of the arc constraints at
`π` is `z^{backCost π}` (`prod_arcs`), and the comparisons of `P` hold exactly if every pair is in
order. The encoding bound comes from `OrderEnc.encLenBy_le_gen` with `M = (n+1)^{C+2}`.
-/
import PaperII.Proofs.OrderEnc

namespace PaperII.Batch4.FasProof

open PaperII.Batch1 PaperII.Batch2 PaperII.Batch4.OrderEnc Polynomial

lemma polyBits_X_pow (k : ℕ) : polyBits (X ^ k : ℚ[X]) = 2 * k + 3 := by
  unfold polyBits
  rw [natDegree_X_pow, Finset.sum_range_succ, coeff_X_pow_self, ratBits_one]
  have : ∀ i ∈ Finset.range k, ratBits ((X ^ k : ℚ[X]).coeff i) = 2 := fun i hi => by
    rw [coeff_X_pow, ite_eq_right (by simp at hi; omega), ratBits_zero]
  rw [Finset.sum_congr rfl this]
  simp; ring

lemma prod_ite_pow {α : Type} (L : List α) (p : α → Prop) [DecidablePred p] (κ : α → ℕ) :
    (L.map fun e => if p e then (1 : ℚ[X]) else X ^ κ e).prod =
      X ^ ((L.filter fun e => decide ¬ p e).map κ).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.filter_cons]
    by_cases h : p e
    · simp [h]
    · simp [h, pow_add]

lemma length_arcList_le {k : ℕ} (H : Digraph (Fin k)) [DecidableRel H.Adj] :
    (arcList H).length ≤ k ^ 2 := by
  unfold arcList
  refine (List.length_filter_le _ _).trans ?_
  exact (List.length_product (List.finRange k) (List.finRange k)).le.trans (by simp [sq])

variable (A : FasData)

lemma prod_C (a : Fin A.n → Fin A.n) :
    (A.data.C.map fun c => c.f fun x => ((a x.1 : ℕ) : ℤ)).prod = X ^ A.backCost a := by
  have e : (A.data.C.map fun c => c.f fun x => ((a x.1 : ℕ) : ℤ)) =
      A.arcs.map fun e => if a e.1 < a e.2 then (1 : ℚ[X]) else X ^ A.κ e.1 e.2 := by
    simp only [FasData.data, List.map_map]
    refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp_apply]
    refine (ocOfLt_f (N := A.n) _ _ (fun y => ((a y : ℕ) : ℤ))).trans ?_
    have h1 : e.1 ∈ ({e.1, e.2} : Finset (Fin A.n)) := by simp
    have h2 : e.2 ∈ ({e.1, e.2} : Finset (Fin A.n)) := by simp
    simp only [h1, h2, and_self, ite_true, decide_eq_true_eq, Nat.cast_lt, Fin.val_fin_lt]
    rfl
  rw [e, prod_ite_pow]
  unfold FasData.backCost
  congr 2
  exact congrArg _ (List.filter_congr fun e _ => decide_eq_decide.2 not_lt)

lemma surjSum_eq :
    A.data.surjSum A.n = ∑ a ∈ Finset.univ.filter (fun a : Fin A.n → Fin A.n =>
      Function.Surjective a ∧ ∀ h ∈ A.data.H, h.holds (fun x => ((a x : ℕ) : ℤ))),
      X ^ A.backCost a :=
  Finset.sum_congr rfl fun a _ => prod_C A a

lemma holds_iff (a : Fin A.n → Fin A.n) :
    (∀ h ∈ A.data.H, h.holds (fun x => ((a x : ℕ) : ℤ))) ↔ ∀ p ∈ A.P, a p.1 < a p.2 := by
  show (∀ h ∈ A.P.map fun p => ltC p.1 p.2, _) ↔ _
  rw [List.forall_mem_map]
  refine forall₂_congr fun p _ => ?_
  exact (ltC_holds (N := A.n) _ _ _).trans (by simp)

open Classical in
theorem count_eq (h : ℕ) : (A.count h : ℚ) = (A.data.surjSum A.n).coeff h := by
  rw [surjSum_eq, Polynomial.finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_boole, FasData.count, Finset.filter_filter]
  congr 2
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, holds_iff]
  constructor
  · rintro ⟨hb, hp, rfl⟩; exact ⟨⟨hb.2, hp⟩, rfl⟩
  · rintro ⟨⟨hs, hp⟩, rfl⟩; exact ⟨⟨Finite.injective_iff_surjective.2 hs, hs⟩, hp, rfl⟩

lemma val_cases (c : OrderConstraint A.n ℚ[X]) (hc : c ∈ A.data.C) (a) :
    ∃ e ∈ A.arcs, c.f a = 1 ∨ c.f a = X ^ A.κ e.1 e.2 := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
  refine ⟨e, he, ?_⟩
  show (if _ then _ else _) = _ ∨ (if _ then _ else _) = _
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma enc_arith (n C : ℕ) (hn : 1 ≤ n) (hC : 1 ≤ C) :
    2 * n ^ C + 3 ≤ (n + 1) ^ (C + 2) ∧ n ^ 2 ≤ (n + 1) ^ (C + 2) := by
  have h1 : n ^ C ≤ (n + 1) ^ C := Nat.pow_le_pow_left (by omega) _
  have h2 : 2 ≤ (n + 1) ^ C := (Nat.le_self_pow (by omega) _).trans' (by omega)
  have e : (n + 1) ^ (C + 2) = (n + 1) ^ C * (n + 1) ^ 2 := pow_add _ _ _
  have h4 : 4 ≤ (n + 1) ^ 2 := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [e]; nlinarith
  · calc n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (n + 1) ^ (C + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem corFasR : CorFasR := by
  intro C hC
  refine ⟨8 + (C + 2 + 1) * (2 + 3), fun A hcost hnd => ?_⟩
  have hm : A.m ≤ A.n ^ 2 := length_arcList_le A.H
  have hP : A.P.length ≤ A.n ^ 2 := by
    have := hnd.length_le_card
    simpa [sq] using this
  have hsc : ∀ g ∈ A.data.C, g.scope.card ≤ 2 := by
    intro g hg
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hg
    exact Finset.card_le_two
  refine ⟨count_eq A, hsc, ?_, ?_, rfl, by simp [FasData.data, FasData.m], by simp [FasData.data],
    hm⟩
  · intro c hc a _
    obtain ⟨e, he, h | h⟩ := val_cases A c hc a <;> rw [h]
    · simp
    · rw [natDegree_X_pow]; exact hcost e he
  · intro hn
    obtain ⟨hb1, hb2⟩ := enc_arith A.n C hn hC
    set M := (A.n + 1) ^ (C + 2)
    have hnM : A.n ≤ M := (Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)
    have hb := encLenBy_le_gen polyBits (A.data.boxInst A.data.n) 2 M hnM
      (fun x => by show (if A.n = 0 then 1 else 0) ≤ M; split_ifs <;> omega)
      (fun x => (Nat.sub_le _ 1).trans hnM)
      (by simp only [OrderInst.m0, OrderCspData.boxInst, FasData.data, List.length_map]; omega)
      (by simp only [OrderInst.r, OrderCspData.boxInst, FasData.data, List.length_map]
          exact hm.trans hb2)
      (fun c hc => ⟨hsc c hc, fun a _ => by
        obtain ⟨e, he, h | h⟩ := val_cases A c hc a <;> rw [h]
        · rw [polyBits_one]; omega
        · rw [polyBits_X_pow]
          have : A.n ^ C ≥ A.κ e.1 e.2 := hcost e he
          omega⟩)
    exact hb.trans (pow_bound (A.n + 1) 2 (C + 2) (by omega))

end PaperII.Batch4.FasProof

#print axioms PaperII.Batch4.FasProof.corFasR
