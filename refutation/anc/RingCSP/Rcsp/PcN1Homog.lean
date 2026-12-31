module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcN1Mono

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private lemma PcN1Homog_mul_mem {p q : ℕ} {a b : V} (ha : a ∈ VE p) (hb : b ∈ VE q) :
    a * b ∈ VE (p + q) := by
  rw [VE, mem_weightedHomogeneousSubmodule] at ha hb ⊢
  exact ha.mul hb

private lemma PcN1Homog_one_mem : (1 : V) ∈ VE 0 := by
  rw [VE, mem_weightedHomogeneousSubmodule]
  exact isWeightedHomogeneous_one ℚ wt

theorem hN_mem_VE (n : ℕ) : hN n ∈ VE n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [hN_zero]; exact PcN1Homog_one_mem
    | succ n =>
      rw [hN_succ]
      apply Submodule.smul_mem
      apply Submodule.sum_mem
      intro k _
      have hk := k.isLt
      have h1 : t ((k : ℕ) + 1) * hN (n - k) ∈ VE ((k : ℕ) + 1 + (n - k)) :=
        PcN1Homog_mul_mem (t_mem_VE _ (by omega)) (ih (n - k) (by omega))
      rwa [show (k : ℕ) + 1 + (n - k) = n + 1 by omega] at h1

theorem eN_mem_VE (n : ℕ) : eN n ∈ VE n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [eN_zero]; exact PcN1Homog_one_mem
    | succ n =>
      rw [eN_succ]
      apply Submodule.smul_mem
      apply Submodule.sum_mem
      intro k _
      have hk := k.isLt
      have h1 : t ((k : ℕ) + 1) * eN (n - k) ∈ VE ((k : ℕ) + 1 + (n - k)) :=
        PcN1Homog_mul_mem (t_mem_VE _ (by omega)) (ih (n - k) (by omega))
      rw [show (k : ℕ) + 1 + (n - k) = n + 1 by omega] at h1
      exact Submodule.smul_mem _ _ h1

theorem hM_mem_VE (s : Multiset ℕ) : hM s ∈ VE s.sum := by
  induction s using Multiset.induction_on with
  | empty => simpa [hM] using PcN1Homog_one_mem
  | cons a s ih =>
    rw [hM, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    exact PcN1Homog_mul_mem (hN_mem_VE a) ih

theorem eM_mem_VE (s : Multiset ℕ) : eM s ∈ VE s.sum := by
  induction s using Multiset.induction_on with
  | empty => simpa [eM] using PcN1Homog_one_mem
  | cons a s ih =>
    rw [eM, Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    exact PcN1Homog_mul_mem (eN_mem_VE a) ih

end RingCSP.Rcsp.Pc
