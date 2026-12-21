module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcN1Homog
public import RingCSP.Rcsp.PcN1Mono

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

/-- `ℓ¹` norm computed over any finite set containing the support. -/
private lemma Bt1_l1_eq_sum (f : V) (S : Finset (ℕ →₀ ℕ)) (hS : f.support ⊆ S) :
    l1 f = ∑ m ∈ S, |f.coeff m| := by
  unfold l1
  exact Finset.sum_subset hS fun m _ hm => by
    rw [MvPolynomial.notMem_support_iff.mp hm, abs_zero]

private lemma Bt1_l1_monomial (m : ℕ →₀ ℕ) (c : ℚ) : l1 (monomial m c) = |c| := by
  rw [Bt1_l1_eq_sum _ {m} support_monomial_subset, Finset.sum_singleton]
  simp [coeff_monomial]

private lemma Bt1_l1_one : l1 (1 : V) = 1 := by
  rw [show (1 : V) = monomial 0 1 from C_1.symm.trans C_apply, Bt1_l1_monomial, abs_one]

/-- Multiplication by a monomial with coefficient `1` preserves `ℓ¹`. -/
private lemma Bt1_l1_monomial_mul (s : ℕ →₀ ℕ) (f : V) :
    l1 (monomial s (1 : ℚ) * f) = l1 f := by
  have hc : ∀ x : ℕ →₀ ℕ, (monomial s (1 : ℚ) * f).coeff (x + s) = f.coeff x := by
    intro x
    simp [coeff_monomial_mul']
  have hsub : (monomial s (1 : ℚ) * f).support ⊆ f.support.image (· + s) := by
    intro m hm
    rw [mem_support_iff, coeff_monomial_mul'] at hm
    split_ifs at hm with hle
    · rw [Finset.mem_image]
      refine ⟨m - s, ?_, ?_⟩
      · rw [mem_support_iff]
        intro h0
        apply hm
        rw [h0, mul_zero]
      · exact tsub_add_cancel_of_le hle
    · exact absurd rfl hm
  rw [Bt1_l1_eq_sum (monomial s (1 : ℚ) * f) (f.support.image (· + s)) hsub]
  unfold l1
  rw [Finset.sum_image (fun x _ y _ h => add_right_cancel h)]
  exact Finset.sum_congr rfl fun x _ => by rw [hc x]

/-- `m_{i} · wt(i) ≤ weight(m)`. -/
private lemma Bt1_mul_le_mwt (m : ℕ →₀ ℕ) (i : ℕ) : m i * wt i ≤ mwt m := by
  simp only [mwt, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  by_cases hi : i ∈ m.support
  · exact Finset.single_le_sum (f := fun j => m j * wt j) (fun j _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi, zero_mul]
    exact Nat.zero_le _

theorem l1_nonneg (f : V) : 0 ≤ l1 f := by
  unfold l1
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_coeff_le_l1 (f : V) (m : ℕ →₀ ℕ) : |f.coeff m| ≤ l1 f := by
  by_cases hm : m ∈ f.support
  · unfold l1
    exact Finset.single_le_sum (f := fun x => |f.coeff x|) (fun x _ => abs_nonneg _) hm
  · rw [MvPolynomial.notMem_support_iff.mp hm, abs_zero]
    exact l1_nonneg f

theorem l1_add_le (f g : V) : l1 (f + g) ≤ l1 f + l1 g := by
  rw [Bt1_l1_eq_sum (f + g) (f.support ∪ g.support) support_add,
    Bt1_l1_eq_sum f (f.support ∪ g.support) Finset.subset_union_left,
    Bt1_l1_eq_sum g (f.support ∪ g.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by
    rw [MvPolynomial.coeff_add]
    exact abs_add_le _ _

theorem l1_smul (c : ℚ) (f : V) : l1 (c • f) = |c| * l1 f := by
  rw [Bt1_l1_eq_sum (c • f) f.support support_smul, Bt1_l1_eq_sum f f.support subset_rfl,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by
    rw [coeff_smul, smul_eq_mul, abs_mul]

theorem l1_sum_le {ι : Type*} (s : Finset ι) (F : ι → V) :
    l1 (∑ i ∈ s, F i) ≤ ∑ i ∈ s, l1 (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold l1
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [l1_add_le (F a) (∑ i ∈ s, F i)]

theorem l1_mul_le (f g : V) : l1 (f * g) ≤ l1 f * l1 g := by
  have hprod : f * g = ∑ a ∈ f.support, ∑ b ∈ g.support,
      monomial (a + b) (f.coeff a * g.coeff b) := by
    conv_lhs => rw [as_sum f, as_sum g]
    simp only [Finset.sum_mul, Finset.mul_sum, monomial_mul_monomial]
    exact Finset.sum_comm
  calc l1 (f * g)
      ≤ ∑ a ∈ f.support, ∑ b ∈ g.support,
          l1 (monomial (a + b) (f.coeff a * g.coeff b)) := by
        rw [hprod]
        exact (l1_sum_le _ _).trans (Finset.sum_le_sum fun a _ => l1_sum_le _ _)
    _ = ∑ a ∈ f.support, ∑ b ∈ g.support, |f.coeff a| * |g.coeff b| :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
          rw [Bt1_l1_monomial, abs_mul]
    _ = l1 f * l1 g := by
        unfold l1
        simp only [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm

theorem l1_monomial (m : ℕ →₀ ℕ) (c : ℚ) : l1 (monomial m c) = |c| :=
  Bt1_l1_monomial m c

theorem l1_wcomp_le (E : ℕ) (f : V) : l1 (wcomp E f) ≤ l1 f := by
  have hc : ∀ m, (wcomp E f).coeff m = if mwt m = E then f.coeff m else 0 :=
    fun m => coeff_weightedHomogeneousComponent (w := wt) E f m
  have hsub : (wcomp E f).support ⊆ f.support := by
    intro m hm
    rw [mem_support_iff] at hm ⊢
    intro h0
    apply hm
    rw [hc m]
    split_ifs <;> simp [h0]
  rw [Bt1_l1_eq_sum (wcomp E f) f.support hsub]
  unfold l1
  exact Finset.sum_le_sum fun m _ => by
    rw [hc m]
    split_ifs <;> simp

theorem l1_t_mul (k : ℕ) (hk : 1 ≤ k) (f : V) : l1 (t k * f) = l1 f := by
  have ht : t k = monomial (Finsupp.single (k - 1) 1) 1 := rfl
  rw [ht]
  exact Bt1_l1_monomial_mul _ f

theorem l1_nab_le (k : ℕ) (hk : 1 ≤ k) {E : ℕ} {f : V} (hf : f ∈ VE E) :
    l1 (nab k f) ≤ E * l1 f := by
  have hf' : f.IsWeightedHomogeneous wt E := hf
  have hE : ∀ m ∈ f.support, mwt m = E := fun m hm => hf' (mem_support_iff.mp hm)
  have hw : wt (k - 1) = k := by unfold wt; omega
  have hpd : ∀ (m : ℕ →₀ ℕ) (c : ℚ),
      pd (k - 1) (monomial m c) = monomial (m - Finsupp.single (k - 1) 1) (c * (m (k - 1) : ℚ)) :=
    fun m c => pderiv_monomial
  have key : nab k f = ∑ m ∈ f.support,
      monomial (m - Finsupp.single (k - 1) 1) ((k : ℚ) * (f.coeff m * (m (k - 1) : ℚ))) := by
    conv_lhs => rw [as_sum f]
    rw [nab, LinearMap.smul_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hpd, smul_monomial, smul_eq_mul]
  have hterm : ∀ m ∈ f.support,
      |(k : ℚ) * (f.coeff m * (m (k - 1) : ℚ))| ≤ (E : ℚ) * |f.coeff m| := by
    intro m hm
    have h1 := Bt1_mul_le_mwt m (k - 1)
    rw [hE m hm, hw] at h1
    have h2 : (k : ℚ) * (m (k - 1) : ℚ) ≤ E := by
      have h4 : ((m (k - 1) * k : ℕ) : ℚ) ≤ (E : ℚ) := by exact_mod_cast h1
      push_cast at h4
      linarith
    have hk0 : |(k : ℚ)| = (k : ℚ) := abs_of_nonneg (Nat.cast_nonneg (α := ℚ) k)
    have hm0 : |((m (k - 1) : ℕ) : ℚ)| = ((m (k - 1) : ℕ) : ℚ) :=
      abs_of_nonneg (Nat.cast_nonneg (α := ℚ) _)
    rw [abs_mul, abs_mul, hk0, hm0]
    nlinarith [abs_nonneg (f.coeff m), mul_le_mul_of_nonneg_right h2 (abs_nonneg (f.coeff m))]
  rw [key]
  calc l1 (∑ m ∈ f.support, monomial (m - Finsupp.single (k - 1) 1)
          ((k : ℚ) * (f.coeff m * (m (k - 1) : ℚ))))
      ≤ ∑ m ∈ f.support, l1 (monomial (m - Finsupp.single (k - 1) 1)
          ((k : ℚ) * (f.coeff m * (m (k - 1) : ℚ)))) := l1_sum_le _ _
    _ = ∑ m ∈ f.support, |(k : ℚ) * (f.coeff m * (m (k - 1) : ℚ))| :=
        Finset.sum_congr rfl fun m _ => Bt1_l1_monomial _ _
    _ ≤ ∑ m ∈ f.support, (E : ℚ) * |f.coeff m| :=
        Finset.sum_le_sum fun m hm => hterm m hm
    _ = (E : ℚ) * l1 f := by
        unfold l1
        rw [Finset.mul_sum]

/-- Averaging `n+1` terms of `ℓ¹`-norm `≤ 1` with the factor `(n+1)⁻¹`. -/
private lemma Bt1_avg_le (n : ℕ) (F : Fin (n + 1) → V) (hF : ∀ k, l1 (F k) ≤ 1) :
    l1 (((n + 1 : ℚ))⁻¹ • ∑ k, F k) ≤ 1 := by
  have hpos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
  rw [l1_smul, abs_of_pos (inv_pos.mpr hpos)]
  refine (mul_le_mul_of_nonneg_left (l1_sum_le _ _) (inv_nonneg.mpr hpos.le)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hF k)
    (inv_nonneg.mpr hpos.le)).trans ?_
  simp [inv_mul_cancel₀ hpos.ne']

private lemma Bt1_l1_eN_le (n : ℕ) : l1 (eN n) ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [eN_zero, Bt1_l1_one]
    · rw [eN_succ]
      refine Bt1_avg_le n (fun k => ((-1 : ℚ) ^ (k : ℕ)) • (t ((k : ℕ) + 1) * eN (n - k)))
        fun k => ?_
      show l1 (((-1 : ℚ) ^ (k : ℕ)) • (t ((k : ℕ) + 1) * eN (n - k))) ≤ 1
      rw [l1_smul, l1_t_mul ((k : ℕ) + 1) (by omega), abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact ih (n - k) (by omega)

private lemma Bt1_l1_hN_le (n : ℕ) : l1 (hN n) ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [hN_zero, Bt1_l1_one]
    · rw [hN_succ]
      refine Bt1_avg_le n (fun k => t ((k : ℕ) + 1) * hN (n - k)) fun k => ?_
      show l1 (t ((k : ℕ) + 1) * hN (n - k)) ≤ 1
      rw [l1_t_mul ((k : ℕ) + 1) (by omega)]
      exact ih (n - k) (by omega)

private lemma Bt1_l1_prod_le (g : ℕ → V) (hg : ∀ n, l1 (g n) ≤ 1) (s : Multiset ℕ) :
    l1 ((s.map g).prod) ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, Bt1_l1_one]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    refine (l1_mul_le _ _).trans ?_
    exact (mul_le_mul (hg a) ih (l1_nonneg _) zero_le_one).trans (by norm_num)

theorem l1_eM_le (s : Multiset ℕ) : l1 (eM s) ≤ 1 :=
  Bt1_l1_prod_le eN (fun n => Bt1_l1_eN_le n) s

theorem l1_hM_le (s : Multiset ℕ) : l1 (hM s) ≤ 1 :=
  Bt1_l1_prod_le hN (fun n => Bt1_l1_hN_le n) s

end RingCSP.Rcsp.Pc
