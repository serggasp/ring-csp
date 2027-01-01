module

public import RingCSP.Group2.GenfunL1
public import RingCSP.Group2.GenfunDeg
public import RingCSP.Group2.GenfunCard

@[expose] public section

namespace RingCSP.Group2

open RingCSPSpec RingCSPSpecGroup2

theorem l1_partitionFn_le {S : Shape} {s : ℕ} (f : Fns S (MvPolynomial (Fin s) ℤ)) {K : ℤ}
    (hf : ∀ c y, l1 (f c y) ≤ K) :
    l1 (partitionFn S _ f) ≤ (Fintype.card S.FullAssign : ℤ) * K ^ S.m := by
  unfold partitionFn
  refine (l1_sum_le Finset.univ _).trans ?_
  have hterm : ∀ φ : S.FullAssign, l1 (∏ c : Fin S.m, f c (fun x => φ x)) ≤ K ^ S.m := by
    intro φ
    refine (l1_prod_le Finset.univ _).trans ?_
    have h2 : ∏ c : Fin S.m, l1 (f c (fun x => φ x)) ≤ ∏ _c : Fin S.m, K :=
      by gcongr with c <;> first | exact hf c _ | exact fun i _ => l1_nonneg _
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
    exact h2
  refine (Finset.sum_le_sum (fun φ _ => hterm φ)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem abs_coeff_partitionFn_lt {S : Shape} (hS : S.Reduced) {s W : ℕ}
    (f : Fns S (MvPolynomial (Fin s) ℤ)) (hf : Bounded S s W f) (e : Fin s →₀ ℕ) :
    |(partitionFn S _ f).coeff e| < 2 ^ (genN S s W - 1) := by
  unfold Bounded at hf
  set K : ℤ := ((W : ℤ) + 1) ^ s * 2 ^ W with hKdef
  have hl1 : ∀ c y, l1 (f c y) ≤ K := fun c y =>
    l1_le_of_bounded _ (hf c y).1 (hf c y).2
  -- K ≤ 2^(W + s * clog)
  have hK0 : (0 : ℤ) ≤ K := by positivity
  have hpow : ((W : ℤ) + 1) ^ s ≤ 2 ^ (s * Nat.clog 2 (W + 1)) := by
    exact_mod_cast succ_pow_le_two_pow_clog W s
  have hK : K ≤ 2 ^ (W + s * Nat.clog 2 (W + 1)) := by
    rw [hKdef, Nat.add_comm W (s * Nat.clog 2 (W + 1)), pow_add]
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  have hKm : K ^ S.m ≤ 2 ^ (S.m * (W + s * Nat.clog 2 (W + 1))) := by
    calc K ^ S.m ≤ (2 ^ (W + s * Nat.clog 2 (W + 1))) ^ S.m := pow_le_pow_left₀ hK0 hK _
      _ = 2 ^ (S.m * (W + s * Nat.clog 2 (W + 1))) := by
        rw [← pow_mul, Nat.mul_comm (W + s * Nat.clog 2 (W + 1)) S.m]
  -- the number of full assignments is below 2^(⌊L⌋+1)
  have hcard : (Fintype.card S.FullAssign : ℤ) < 2 ^ (⌊S.totalWidth⌋₊ + 1) := by
    exact_mod_cast card_fullAssign_lt S hS
  have hexp : genN S s W - 1 = (⌊S.totalWidth⌋₊ + 1) + S.m * (W + s * Nat.clog 2 (W + 1)) := by
    unfold genN
    omega
  calc |(partitionFn S _ f).coeff e|
      ≤ l1 (partitionFn S _ f) := abs_coeff_le_l1 _ _
    _ ≤ (Fintype.card S.FullAssign : ℤ) * K ^ S.m := l1_partitionFn_le f hl1
    _ ≤ (Fintype.card S.FullAssign : ℤ) * 2 ^ (S.m * (W + s * Nat.clog 2 (W + 1))) :=
        mul_le_mul_of_nonneg_left hKm (by positivity)
    _ < 2 ^ (⌊S.totalWidth⌋₊ + 1) * 2 ^ (S.m * (W + s * Nat.clog 2 (W + 1))) :=
        mul_lt_mul_of_pos_right hcard (by positivity)
    _ = 2 ^ (genN S s W - 1) := by rw [hexp]; exact (pow_add (2 : ℤ) _ _).symm

theorem partitionFn_mem_box {S : Shape} (hS : S.Reduced) {s W : ℕ}
    (f : Fns S (MvPolynomial (Fin s) ℤ)) (hf : Bounded S s W f) :
    partitionFn S _ f ∈ Box s (S.m * W) (2 ^ (genN S s W - 1)) := by
  unfold Bounded at hf
  refine ⟨fun i => degreeOf_partitionFn_le f (fun c y i => (hf c y).1 i) i, ?_⟩
  intro e
  exact abs_coeff_partitionFn_lt hS f hf e

end RingCSP.Group2
