module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcO2Rec
public import RingCSP.Rcsp.PcN1Mono

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial
private lemma PcO3Comm_nab_VE {k : ℕ} (hk : 1 ≤ k) {E : ℕ} {f : V} (hf : f ∈ VE E) :
    nab k f ∈ VE (E - k) := by
  rw [← perp_t k hk]; exact perp_mem_VE (t_mem_VE k hk) hf

private lemma PcO3Comm_nab_zero {k : ℕ} (hk : 1 ≤ k) {E : ℕ} {f : V} (hf : f ∈ VE E) (h : E < k) :
    nab k f = 0 := by
  rw [← perp_t k hk]; exact perp_eq_zero_of_lt (t_mem_VE k hk) hf h

private lemma PcO3Comm_nab_comm {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) (f : V) :
    nab k (nab j f) = nab j (nab k f) := by
  rw [← perp_t k hk, ← perp_t j hj]; exact perp_comm _ _ _

private lemma PcO3Comm_nab_t_mul {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (g : V) :
    nab k (t l * g) = t l * nab k g + if k = l then (k : ℚ) • g else 0 := by
  simp only [nab, pd, t, LinearMap.smul_apply]
  by_cases h : k = l
  · subst h; simp
  · have h' : k - 1 ≠ l - 1 := by omega
    simp [h, Ne.symm h']

private lemma PcO3Comm_tpowM_cons (p : ℕ) (ν : Multiset ℕ) : tpowM (p ::ₘ ν) = t p * tpowM ν := by
  simp [tpowM]

private lemma PcO3Comm_erase_cons {p q : ℕ} {ν : Multiset ℕ} (hq : q ∈ ν) :
    (p ::ₘ ν).erase q = p ::ₘ ν.erase q := by
  by_cases h : p = q
  · subst h; rw [Multiset.erase_cons_head, Multiset.cons_erase hq]
  · exact Multiset.erase_cons_tail _ h

private lemma PcO3Comm_vop_t_mul_ext (n : ℕ) (hn : 1 ≤ n) (a' : V) (r : ℤ) (E : ℕ) (f : V)
    (hf : f ∈ VE E) (N M : ℕ) (hN : ((E : ℤ) + r).toNat ≤ N) (hM : E ≤ M) :
    vop (t n * a') r f =
      ∑ l ∈ Finset.Icc n N, ((l - 1).choose (n - 1) : ℚ) • (t l * vop a' (r - l) f) +
        ∑ k ∈ Finset.Icc 1 M,
          ((-1 : ℚ) ^ (n - 1) * ((k + n - 1).choose (n - 1) : ℚ)) • vop a' (r + k) (nab k f) := by
  rw [vop_t_mul n hn a' r E f hf]
  congr 1
  · apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hN)
    intro l hl hl'
    simp only [Finset.mem_Icc] at hl hl'
    rw [vop_eq_zero a' _ E f hf (by omega), mul_zero, smul_zero]
  · apply Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hM)
    intro j hj hj'
    simp only [Finset.mem_Icc] at hj hj'
    rw [PcO3Comm_nab_zero hj.1 hf (by omega), map_zero, smul_zero]

private lemma PcO3Comm_swap (ν : Multiset ℕ) (s1 s2 : Finset ℕ) (γ C c : ℕ → ℚ) (u : ℕ → V)
    (X Y : ℕ → ℕ → V) :
    (ν.map fun q => γ q • (∑ l ∈ s1, C l • (u l * X q l) + ∑ j ∈ s2, c j • Y q j)).sum =
      ∑ l ∈ s1, C l • (u l * (ν.map fun q => γ q • X q l).sum) +
        ∑ j ∈ s2, c j • (ν.map fun q => γ q • Y q j).sum := by
  induction ν using Multiset.induction_on with
  | empty => simp
  | cons q ν ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    simp only [Multiset.map_cons, Multiset.sum_cons, smul_add, Finset.smul_sum, mul_add,
      Finset.sum_add_distrib, smul_smul, mul_smul_comm]
    simp only [mul_comm (γ q)]
    abel

private lemma PcO3Comm_nab_hom (ν : Multiset ℕ) (hν : PosParts ν) (k : ℕ) (hk : 1 ≤ k) :
    ∀ (r : ℤ) (E : ℕ) (f : V), f ∈ VE E →
      nab k (vop (tpowM ν) r f) - vop (tpowM ν) r (nab k f) =
        (ν.map fun p => ((k : ℚ) * ((k - 1).choose (p - 1) : ℚ)) •
          vop (tpowM (ν.erase p)) (r - k) f).sum := by
  induction ν using Multiset.induction_on with
  | empty =>
    intro r E f hf
    simp only [tpowM, Multiset.map_zero, Multiset.prod_zero, Multiset.sum_zero, vop_one]
    split_ifs <;> simp
  | cons p ν ih =>
    intro r E f hf
    have hp : 1 ≤ p := hν p (Multiset.mem_cons_self _ _)
    have hν' : PosParts ν := fun q hq => hν q (Multiset.mem_cons_of_mem hq)
    specialize ih hν'
    set a := tpowM ν with ha
    set N := ((E : ℤ) + r).toNat with hNdef
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head]
    have hR : ∀ q ∈ ν, ((k : ℚ) * ((k - 1).choose (q - 1) : ℚ)) •
        vop (tpowM ((p ::ₘ ν).erase q)) (r - k) f =
        ((k : ℚ) * ((k - 1).choose (q - 1) : ℚ)) •
          (∑ l ∈ Finset.Icc p N, ((l - 1).choose (p - 1) : ℚ) •
              (t l * vop (tpowM (ν.erase q)) (r - k - l) f) +
            ∑ j ∈ Finset.Icc 1 E, ((-1 : ℚ) ^ (p - 1) * ((j + p - 1).choose (p - 1) : ℚ)) •
              vop (tpowM (ν.erase q)) (r - k + j) (nab j f)) := by
      intro q hq
      rw [PcO3Comm_erase_cons hq, PcO3Comm_tpowM_cons,
        PcO3Comm_vop_t_mul_ext p hp _ _ E f hf N E (Int.toNat_le_toNat (by omega)) le_rfl]
    rw [Multiset.map_congr rfl hR, PcO3Comm_swap]
    rw [PcO3Comm_tpowM_cons, PcO3Comm_vop_t_mul_ext p hp a r E f hf N E le_rfl le_rfl,
      PcO3Comm_vop_t_mul_ext p hp a r (E - k) (nab k f) (PcO3Comm_nab_VE hk hf) N E
        (Int.toNat_le_toNat (by omega)) (Nat.sub_le _ _)]
    rw [map_add, map_sum, map_sum]
    have e1 : ∀ l ∈ Finset.Icc p N, nab k (((l - 1).choose (p - 1) : ℚ) • (t l * vop a (r - l) f)) =
        ((l - 1).choose (p - 1) : ℚ) • (t l * vop a (r - l) (nab k f)) +
        ((l - 1).choose (p - 1) : ℚ) • (t l * (ν.map fun q => ((k : ℚ) * ((k - 1).choose (q - 1) : ℚ)) •
          vop (tpowM (ν.erase q)) (r - k - l) f).sum) +
        ((l - 1).choose (p - 1) : ℚ) • (if k = l then (k : ℚ) • vop a (r - l) f else 0) := by
      intro l hl
      have hl1 : 1 ≤ l := by simp only [Finset.mem_Icc] at hl; omega
      rw [map_smul, PcO3Comm_nab_t_mul hk hl1, sub_eq_iff_eq_add'.mp (ih (r - l) E f hf),
        show r - (l : ℤ) - k = r - k - l by ring, mul_add, smul_add, smul_add]
    have e2 : ∀ j ∈ Finset.Icc 1 E,
        nab k (((-1 : ℚ) ^ (p - 1) * ((j + p - 1).choose (p - 1) : ℚ)) • vop a (r + j) (nab j f)) =
        ((-1 : ℚ) ^ (p - 1) * ((j + p - 1).choose (p - 1) : ℚ)) • vop a (r + j) (nab j (nab k f)) +
        ((-1 : ℚ) ^ (p - 1) * ((j + p - 1).choose (p - 1) : ℚ)) •
          (ν.map fun q => ((k : ℚ) * ((k - 1).choose (q - 1) : ℚ)) •
            vop (tpowM (ν.erase q)) (r - k + j) (nab j f)).sum := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [map_smul, sub_eq_iff_eq_add'.mp (ih (r + j) (E - j) (nab j f) (PcO3Comm_nab_VE hj1 hf)),
        PcO3Comm_nab_comm hk hj1, show r + (j : ℤ) - k = r - k + j by ring, smul_add]
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    have e3 : ∑ l ∈ Finset.Icc p N,
        ((l - 1).choose (p - 1) : ℚ) • (if k = l then (k : ℚ) • vop a (r - l) f else 0) =
        ((k : ℚ) * ((k - 1).choose (p - 1) : ℚ)) • vop a (r - k) f := by
      simp only [smul_ite, smul_zero]
      rw [Finset.sum_ite_eq]
      split_ifs with h
      · rw [smul_smul, mul_comm]
      · simp only [Finset.mem_Icc, not_and_or, not_le] at h
        rcases h with h | h
        · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
        · rw [vop_eq_zero a _ E f hf (by omega), smul_zero]
    rw [e3]
    abel

private lemma PcO3Comm_t_mul_VE {l : ℕ} (hl : 1 ≤ l) {E : ℕ} {f : V} (hf : f ∈ VE E) :
    t l * f ∈ VE (E + l) := by
  have h1 := t_mem_VE l hl
  unfold VE at h1 hf ⊢
  rw [mem_weightedHomogeneousSubmodule] at h1 hf ⊢
  rw [add_comm]
  exact h1.mul hf

private lemma PcO3Comm_t_hom (ν : Multiset ℕ) (hν : PosParts ν) (l : ℕ) (hl : 1 ≤ l) :
    ∀ (r : ℤ) (E : ℕ) (f : V), f ∈ VE E →
      t l * vop (tpowM ν) r f - vop (tpowM ν) r (t l * f) =
        (ν.map fun p => (-(l : ℚ) * ((-1 : ℚ) ^ (p - 1) * ((l + p - 1).choose (p - 1) : ℚ))) •
          vop (tpowM (ν.erase p)) (r + l) f).sum := by
  induction ν using Multiset.induction_on with
  | empty =>
    intro r E f hf
    simp only [tpowM, Multiset.map_zero, Multiset.prod_zero, Multiset.sum_zero, vop_one]
    split_ifs <;> simp
  | cons p ν ih =>
    intro r E f hf
    have hp : 1 ≤ p := hν p (Multiset.mem_cons_self _ _)
    have hν' : PosParts ν := fun q hq => hν q (Multiset.mem_cons_of_mem hq)
    specialize ih hν'
    set a := tpowM ν with ha
    set N := (((E + l : ℕ) : ℤ) + r).toNat with hNdef
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head]
    have hR : ∀ q ∈ ν, (-(l : ℚ) * ((-1 : ℚ) ^ (q - 1) * ((l + q - 1).choose (q - 1) : ℚ))) •
        vop (tpowM ((p ::ₘ ν).erase q)) (r + l) f =
        (-(l : ℚ) * ((-1 : ℚ) ^ (q - 1) * ((l + q - 1).choose (q - 1) : ℚ))) •
          (∑ l' ∈ Finset.Icc p N, ((l' - 1).choose (p - 1) : ℚ) •
              (t l' * vop (tpowM (ν.erase q)) (r + l - l') f) +
            ∑ j ∈ Finset.Icc 1 (E + l), ((-1 : ℚ) ^ (p - 1) * ((j + p - 1).choose (p - 1) : ℚ)) •
              vop (tpowM (ν.erase q)) (r + l + j) (nab j f)) := by
      intro q hq
      rw [PcO3Comm_erase_cons hq, PcO3Comm_tpowM_cons,
        PcO3Comm_vop_t_mul_ext p hp _ _ E f hf N (E + l) (Int.toNat_le_toNat (by push_cast; omega))
          (Nat.le_add_right _ _)]
    rw [Multiset.map_congr rfl hR, PcO3Comm_swap]
    rw [PcO3Comm_tpowM_cons,
      PcO3Comm_vop_t_mul_ext p hp a r E f hf N (E + l) (Int.toNat_le_toNat (by push_cast; omega))
        (Nat.le_add_right _ _),
      PcO3Comm_vop_t_mul_ext p hp a r (E + l) (t l * f) (PcO3Comm_t_mul_VE hl hf) N (E + l)
        le_rfl le_rfl]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    have e1 : ∀ l' ∈ Finset.Icc p N,
        t l * (((l' - 1).choose (p - 1) : ℚ) • (t l' * vop a (r - l') f)) =
        ((l' - 1).choose (p - 1) : ℚ) • (t l' * vop a (r - l') (t l * f)) +
        ((l' - 1).choose (p - 1) : ℚ) • (t l' *
          (ν.map fun q => (-(l : ℚ) * ((-1 : ℚ) ^ (q - 1) * ((l + q - 1).choose (q - 1) : ℚ))) •
            vop (tpowM (ν.erase q)) (r + l - l') f).sum) := by
      intro l' _
      rw [mul_smul_comm, mul_left_comm, sub_eq_iff_eq_add'.mp (ih (r - l') E f hf),
        show r - (l' : ℤ) + l = r + l - l' by ring, mul_add, smul_add]
    have e2 : ∀ j ∈ Finset.Icc 1 (E + l),
        t l * (((-1 : ℚ) ^ (p - 1) * ((j + p - 1).choose (p - 1) : ℚ)) • vop a (r + j) (nab j f)) =
        ((-1 : ℚ) ^ (p - 1) * ((j + p - 1).choose (p - 1) : ℚ)) • vop a (r + j) (nab j (t l * f)) +
        ((-1 : ℚ) ^ (p - 1) * ((j + p - 1).choose (p - 1) : ℚ)) •
          (ν.map fun q => (-(l : ℚ) * ((-1 : ℚ) ^ (q - 1) * ((l + q - 1).choose (q - 1) : ℚ))) •
            vop (tpowM (ν.erase q)) (r + l + j) (nab j f)).sum -
        ((-1 : ℚ) ^ (p - 1) * ((j + p - 1).choose (p - 1) : ℚ)) •
          vop a (r + j) (if j = l then (j : ℚ) • f else 0) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [PcO3Comm_nab_t_mul hj1 hl, map_add, mul_smul_comm,
        sub_eq_iff_eq_add'.mp (ih (r + j) (E - j) (nab j f) (PcO3Comm_nab_VE hj1 hf)),
        show r + (j : ℤ) + l = r + l + j by ring]
      simp only [smul_add]
      abel
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have e3 : ∑ j ∈ Finset.Icc 1 (E + l), ((-1 : ℚ) ^ (p - 1) * ((j + p - 1).choose (p - 1) : ℚ)) •
          vop a (r + j) (if j = l then (j : ℚ) • f else 0) =
        ((l : ℚ) * ((-1 : ℚ) ^ (p - 1) * ((l + p - 1).choose (p - 1) : ℚ))) • vop a (r + l) f := by
      have : ∀ j ∈ Finset.Icc 1 (E + l),
          ((-1 : ℚ) ^ (p - 1) * ((j + p - 1).choose (p - 1) : ℚ)) •
            vop a (r + j) (if j = l then (j : ℚ) • f else 0) =
          if j = l then ((l : ℚ) * ((-1 : ℚ) ^ (p - 1) * ((l + p - 1).choose (p - 1) : ℚ))) •
            vop a (r + l) f else 0 := by
        intro j _
        split_ifs with h
        · subst h; rw [map_smul, smul_smul, mul_comm]
        · simp
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · exact absurd (Finset.mem_Icc.mpr ⟨hl, Nat.le_add_left _ _⟩) h
    rw [e3, neg_mul, neg_smul]
    abel

private lemma PcO3Comm_monomial_VE (u : ℕ →₀ ℕ) (c : ℚ) : monomial u c ∈ VE (mwt u) := by
  unfold VE
  rw [mem_weightedHomogeneousSubmodule]
  exact isWeightedHomogeneous_monomial _ _ _ rfl

private lemma PcO3Comm_one_VE : (1 : V) ∈ VE 0 := by
  unfold VE
  rw [mem_weightedHomogeneousSubmodule]
  exact isWeightedHomogeneous_one ℚ wt

private lemma PcO3Comm_one_aux (ν : Multiset ℕ) (hν : PosParts ν) :
    ∀ s : ℤ, s ≤ (ν.sum : ℤ) → vop (tpowM ν) s 1 = if s = (ν.sum : ℤ) then tpowM ν else 0 := by
  induction ν using Multiset.induction_on with
  | empty =>
    intro s _
    simp only [tpowM, Multiset.map_zero, Multiset.prod_zero, Multiset.sum_zero, vop_one,
      Nat.cast_zero]
    split_ifs <;> simp
  | cons p ν ih =>
    intro s hs
    have hp : 1 ≤ p := hν p (Multiset.mem_cons_self _ _)
    have hν' : PosParts ν := fun q hq => hν q (Multiset.mem_cons_of_mem hq)
    specialize ih hν'
    rw [Multiset.sum_cons] at hs ⊢
    rw [Nat.cast_add] at hs ⊢
    rw [PcO3Comm_tpowM_cons, vop_t_mul p hp _ s 0 1 PcO3Comm_one_VE]
    rw [Finset.Icc_eq_empty (a := 1) (b := 0) (by omega), Finset.sum_empty, add_zero]
    have key : ∀ l ∈ Finset.Icc p (((0 : ℕ) : ℤ) + s).toNat,
        ((l - 1).choose (p - 1) : ℚ) • (t l * vop (tpowM ν) (s - l) 1) =
        if p = l then (if s = p + (ν.sum : ℤ) then t p * tpowM ν else 0) else 0 := by
      intro l hl
      simp only [Finset.mem_Icc] at hl
      rw [ih (s - l) (by omega)]
      by_cases hpl : p = l
      · subst hpl
        simp only [Nat.choose_self, Nat.cast_one, one_smul]
        split_ifs <;> first | rfl | (exfalso; omega) | simp
      · split_ifs <;> first | (exfalso; omega) | simp
    rw [Finset.sum_congr rfl key, Finset.sum_ite_eq]
    by_cases h1 : s = p + (ν.sum : ℤ)
    · split_ifs with h2
      · rfl
      · exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) h2
    · simp only [h1, ite_false, ite_self]

theorem nab_vop_comm (ν : Multiset ℕ) (hν : PosParts ν) (k : ℕ) (hk : 1 ≤ k) (r : ℤ) (f : V) :
    nab k (vop (tpowM ν) r f) - vop (tpowM ν) r (nab k f) =
      (ν.map fun p => ((k : ℚ) * ((k - 1).choose (p - 1) : ℚ)) •
        vop (tpowM (ν.erase p)) (r - k) f).sum := by
  induction f using MvPolynomial.induction_on' with
  | monomial u c => exact PcO3Comm_nab_hom ν hν k hk r (mwt u) _ (PcO3Comm_monomial_VE u c)
  | add f g hf hg =>
    simp only [map_add, smul_add, Multiset.sum_map_add]
    rw [← hf, ← hg]
    abel

theorem t_vop_comm (ν : Multiset ℕ) (hν : PosParts ν) (l : ℕ) (hl : 1 ≤ l) (r : ℤ) (f : V) :
    t l * vop (tpowM ν) r f - vop (tpowM ν) r (t l * f) =
      (ν.map fun p => (-(l : ℚ) * ((-1 : ℚ) ^ (p - 1) * ((l + p - 1).choose (p - 1) : ℚ))) •
        vop (tpowM (ν.erase p)) (r + l) f).sum := by
  induction f using MvPolynomial.induction_on' with
  | monomial u c => exact PcO3Comm_t_hom ν hν l hl r (mwt u) _ (PcO3Comm_monomial_VE u c)
  | add f g hf hg =>
    simp only [map_add, mul_add, smul_add, Multiset.sum_map_add]
    rw [← hf, ← hg]
    abel

theorem vop_tpowM_one (ν : Multiset ℕ) (hν : PosParts ν) :
    vop (tpowM ν) (ν.sum : ℤ) 1 = tpowM ν := by
  rw [PcO3Comm_one_aux ν hν _ le_rfl]; simp

end RingCSP.Rcsp.Pc
