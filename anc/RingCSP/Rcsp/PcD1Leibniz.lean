module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcD0Perp
public import RingCSP.Rcsp.PcN2Newton
public import RingCSP.Rcsp.PcN4Deriv

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private lemma pcD1Leibniz_comb (a b : ℕ → V) (D : ℕ → Module.End ℚ V)
    (ha : ∀ i : ℕ, ((i : ℚ) + 1) • a (i + 1) = ∑ k ∈ Finset.range (i + 1), D k (a (i - k)))
    (n : ℕ) :
    ∑ i ∈ Finset.range (n + 2), ((i : ℚ) • a i) * b (n + 1 - i) =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n - k + 1), D k (a j) * b (n - k - j) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_smul, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
  have h1 : ∀ i ∈ Finset.range (n + 1), (((i : ℚ) + 1) • a (i + 1)) * b (n + 1 - (i + 1)) =
      ∑ k ∈ Finset.range (i + 1), (fun k j => D k (a j) * b (n - k - j)) k (i - k) := by
    intro i hi
    rw [ha, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_range] at hi hk
    congr 2
    omega
  rw [Finset.sum_congr rfl h1]
  refine (Finset.sum_range_diag_flip (n + 1) (fun k j => D k (a j) * b (n - k - j))).trans ?_
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_range] at hk
  rw [show n + 1 - k = n - k + 1 by omega]

private lemma pcD1Leibniz_gen (F : ℕ → V) (c : ℕ → ℚ) (h0 : F 0 = 1)
    (hs : ∀ n : ℕ, F (n + 1) =
      ((n + 1 : ℚ))⁻¹ • ∑ k : Fin (n + 1), c k • (t (k + 1) * F (n - k)))
    (m : ℕ) (f g : V) :
    perp (F m) (f * g) =
      ∑ i ∈ Finset.range (m + 1), perp (F i) f * perp (F (m - i)) g := by
  set D : ℕ → Module.End ℚ V := fun k => c k • nab (k + 1) with hDdef
  have hD : ∀ k x y, D k (x * y) = D k x * y + x * D k y := by
    intro k x y
    simp only [hDdef, nab, pd, LinearMap.smul_apply, Derivation.coeFn_coe,
      Derivation.leibniz, smul_eq_mul, Nat.add_sub_cancel, smul_add, mul_smul_comm, smul_mul_assoc, mul_comm y]
    exact add_comm _ _
  have hrec : ∀ (i : ℕ) (v : V), ((i : ℚ) + 1) • perp (F (i + 1)) v =
      ∑ k ∈ Finset.range (i + 1), D k (perp (F (i - k)) v) := by
    intro i v
    rw [hs, map_smul, LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ (by positivity), one_smul,
      map_sum, LinearMap.sum_apply,
      Fin.sum_univ_eq_sum_range (fun k => perp (c k • (t (k + 1) * F (i - k))) v)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_mul, perp_t _ (by omega)]
    rfl
  induction m using Nat.strong_induction_on generalizing f g with
  | _ m ih =>
  cases m with
  | zero => simp [h0]
  | succ n =>
    apply smul_right_injective V (show ((n : ℚ) + 1) ≠ 0 by positivity)
    simp only
    rw [hrec]
    have e1 : ∀ k ∈ Finset.range (n + 1), D k (perp (F (n - k)) (f * g)) =
        ∑ j ∈ Finset.range (n - k + 1),
          (D k (perp (F j) f) * perp (F (n - k - j)) g +
            perp (F j) f * D k (perp (F (n - k - j)) g)) := by
      intro k hk
      rw [ih (n - k) (by omega), map_sum]
      simp only [hD]
    rw [Finset.sum_congr rfl e1]
    simp only [Finset.sum_add_distrib]
    -- right side
    have hsplit : ((n : ℚ) + 1) • ∑ i ∈ Finset.range (n + 1 + 1),
        perp (F i) f * perp (F (n + 1 - i)) g =
        ∑ i ∈ Finset.range (n + 2), ((i : ℚ) • perp (F i) f) * perp (F (n + 1 - i)) g +
        ∑ i ∈ Finset.range (n + 2),
          ((((n + 1 - i : ℕ) : ℚ)) • perp (F (n + 1 - i)) g) * perp (F i) f := by
      rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_range] at hi
      rw [smul_mul_assoc, smul_mul_assoc, mul_comm (perp (F (n + 1 - i)) g), ← add_smul]
      congr 1
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hsplit]
    have hA : ∀ (u : V) (i : ℕ), ((i : ℚ) + 1) • perp (F (i + 1)) u =
        ∑ k ∈ Finset.range (i + 1), D k (perp (F (i - k)) u) := fun u i => hrec i u
    symm
    congr 1
    · exact pcD1Leibniz_comb (fun i => perp (F i) f) (fun j => perp (F j) g) D
        (fun i => hA f i) n
    · rw [← Finset.sum_range_reflect _ (n + 2)]
      have e2 : ∀ i ∈ Finset.range (n + 2),
          ((((n + 1 - (n + 2 - 1 - i) : ℕ) : ℚ)) • perp (F (n + 1 - (n + 2 - 1 - i))) g) *
            perp (F (n + 2 - 1 - i)) f =
          ((i : ℚ) • perp (F i) g) * perp (F (n + 1 - i)) f := by
        intro i hi
        simp only [Finset.mem_range] at hi
        rw [show n + 1 - (n + 2 - 1 - i) = i by omega, show n + 2 - 1 - i = n + 1 - i by omega]
      rw [Finset.sum_congr rfl e2,
        pcD1Leibniz_comb (fun i => perp (F i) g) (fun j => perp (F j) f) D
          (fun i => hA g i) n]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_range] at hj
      rw [mul_comm, show n - k - (n - k + 1 - 1 - j) = j by omega,
        show n - k + 1 - 1 - j = n - k - j by omega]

theorem perp_hN_mul (m : ℕ) (f g : V) :
    perp (hN m) (f * g) = ∑ i ∈ Finset.range (m + 1), perp (hN i) f * perp (hN (m - i)) g := by
  refine pcD1Leibniz_gen hN (fun _ => 1) hN_zero (fun n => ?_) m f g
  simp only [one_smul]
  exact hN_succ n

theorem perp_eN_mul (m : ℕ) (f g : V) :
    perp (eN m) (f * g) = ∑ i ∈ Finset.range (m + 1), perp (eN i) f * perp (eN (m - i)) g :=
  pcD1Leibniz_gen eN (fun k => (-1 : ℚ) ^ k) eN_zero eN_succ m f g

end RingCSP.Rcsp.Pc
