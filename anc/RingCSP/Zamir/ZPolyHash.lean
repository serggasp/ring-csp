module

public import RingCSP.Zamir.ZDefs

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC

theorem ZPolyHash_fold_lt (m a : ℕ) (hm : 0 < m) (b : ℕ → ℕ) (l : List ℕ) :
    l.foldr (fun i acc => (acc * a + b i) % m) 0 < m := by
  induction l with
  | nil => simpa using hm
  | cons x xs _ => exact Nat.mod_lt _ hm

theorem polyHash_lt (p a z L : ℕ) (hp : 0 < p) : polyHash p a z L < p := by
  have hm : max p 1 = p := by omega
  have h := ZPolyHash_fold_lt (max p 1) a (by omega) (fun i => (z.testBit i).toNat) (List.range L)
  unfold polyHash
  exact lt_of_lt_of_eq h hm

theorem ZPolyHash_horner (p a : ℕ) (b : ℕ → ℕ) (k n : ℕ) :
    (((List.range' k n).foldr (fun i acc => (acc * a + b i) % p) 0 : ℕ) : ZMod p)
      = ∑ j ∈ Finset.range n, (b (k + j) : ZMod p) * (a : ZMod p) ^ j := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    have h1 : ∑ j ∈ Finset.range n, (b (k + 1 + j) : ZMod p) * (a : ZMod p) ^ j * (a : ZMod p)
        = ∑ j ∈ Finset.range n, (b (k + (j + 1)) : ZMod p) * (a : ZMod p) ^ (j + 1) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ, show k + (j + 1) = k + 1 + j by omega]
      ring
    rw [List.range'_succ, List.foldr_cons, ZMod.natCast_mod, Finset.sum_range_succ']
    push_cast
    rw [ih (k + 1), Finset.sum_mul, h1]
    simp

theorem ZPolyHash_eval (p a z L : ℕ) (hp : 0 < p) :
    ((polyHash p a z L : ℕ) : ZMod p)
      = ∑ i ∈ Finset.range L, ((z.testBit i).toNat : ZMod p) * (a : ZMod p) ^ i := by
  have hm : max p 1 = p := by omega
  have h := ZPolyHash_horner p a (fun i => (z.testBit i).toNat) 0 L
  rw [← List.range_eq_range'] at h
  simp only [zero_add] at h
  unfold polyHash
  rw [hm]
  exact h

theorem ZPolyHash_poly_eval (p a z L : ℕ) (hp : 0 < p) :
    (∑ i ∈ Finset.range L, Polynomial.C ((z.testBit i).toNat : ZMod p) * Polynomial.X ^ i).eval
        (a : ZMod p) = ((polyHash p a z L : ℕ) : ZMod p) := by
  rw [← Polynomial.coe_evalRingHom, map_sum, ZPolyHash_eval p a z L hp]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem ZPolyHash_coeff (p L z i : ℕ) (hi : i < L) :
    (∑ j ∈ Finset.range L, Polynomial.C ((z.testBit j).toNat : ZMod p) * Polynomial.X ^ j).coeff i
      = ((z.testBit i).toNat : ZMod p) := by
  rw [Polynomial.finsetSum_coeff]
  simp [Polynomial.coeff_X_pow, hi]

theorem ZPolyHash_sum_deg (p L z : ℕ) :
    (∑ j ∈ Finset.range L, Polynomial.C ((z.testBit j).toNat : ZMod p) * Polynomial.X ^ j).natDegree
      ≤ L - 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j hj => ?_)
  have hj' : j < L := Finset.mem_range.mp hj
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem ZPolyHash_diff_ne (p : ℕ) (hp : p.Prime) (L z z' : ℕ) (hz : z < 2 ^ L)
    (hz' : z' < 2 ^ L) (hne : z ≠ z') :
    (∑ j ∈ Finset.range L, Polynomial.C ((z.testBit j).toNat : ZMod p) * Polynomial.X ^ j)
      - (∑ j ∈ Finset.range L, Polynomial.C ((z'.testBit j).toNat : ZMod p) * Polynomial.X ^ j)
      ≠ 0 := by
  have := Fact.mk hp.one_lt
  intro hD
  have hex : ∃ i, z.testBit i ≠ z'.testBit i := by
    by_contra h
    push_neg at h
    exact hne (Nat.eq_of_testBit_eq h)
  obtain ⟨i, hi⟩ := hex
  have hiL : i < L := by
    by_contra h
    push_neg at h
    apply hi
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by norm_num) h)),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hz' (Nat.pow_le_pow_right (by norm_num) h))]
  have hc := congrArg (fun q : Polynomial (ZMod p) => q.coeff i) hD
  simp only [Polynomial.coeff_sub, Polynomial.coeff_zero] at hc
  rw [ZPolyHash_coeff p L z i hiL, ZPolyHash_coeff p L z' i hiL] at hc
  cases h1 : z.testBit i <;> cases h2 : z'.testBit i <;> simp_all

/-- At most `L − 1` values `a < p` make two distinct `L`-bit numbers collide. -/
theorem polyHash_coll_card (p : ℕ) (hp : p.Prime) (L z z' : ℕ) (hz : z < 2 ^ L)
    (hz' : z' < 2 ^ L) (hne : z ≠ z') :
    ((Finset.range p).filter fun a => polyHash p a z L = polyHash p a z' L).card ≤ L - 1 := by
  have hp0 : 0 < p := hp.pos
  have := Fact.mk hp
  have hD0 := ZPolyHash_diff_ne p hp L z z' hz hz' hne
  have hdeg := (Polynomial.natDegree_sub_le _ _).trans
    (max_le (ZPolyHash_sum_deg p L z) (ZPolyHash_sum_deg p L z'))
  generalize hDdef : (∑ j ∈ Finset.range L, Polynomial.C ((z.testBit j).toNat : ZMod p)
      * Polynomial.X ^ j) - (∑ j ∈ Finset.range L,
      Polynomial.C ((z'.testBit j).toNat : ZMod p) * Polynomial.X ^ j) = D at hD0 hdeg
  have hcard1 : ((Finset.range p).filter fun a => polyHash p a z L = polyHash p a z' L).card
      ≤ D.roots.toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun a : ℕ => (a : ZMod p))
    · intro a ha
      obtain ⟨-, ha2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
      dsimp only
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hD0, Polynomial.IsRoot.def,
        ← hDdef, Polynomial.eval_sub, ZPolyHash_poly_eval p a z L hp0,
        ZPolyHash_poly_eval p a z' L hp0, ha2, sub_self]
    · intro a ha b hb hab
      have ha' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1
      have hb' := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1
      dsimp only at hab
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hab
      exact hab
  have hcard2 : D.roots.toFinset.card ≤ L - 1 :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' D).trans hdeg)
  exact hcard1.trans hcard2

end RingCSP.Zamir
