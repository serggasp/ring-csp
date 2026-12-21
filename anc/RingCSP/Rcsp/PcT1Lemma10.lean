module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcO2Rec
public import RingCSP.Rcsp.PcO1Vop
public import RingCSP.Rcsp.PcD0Hall
public import RingCSP.Rcsp.PcN1Mono

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private theorem PcT1Lemma10_ringChoose_neg (k i : ℕ) :
    Ring.choose (-((k : ℤ) + 1)) i = (-1) ^ i * ((k + i).choose i : ℤ) := by
  rw [Ring.choose_neg, Units.smul_def, Int.coe_negOnePow_natCast, smul_eq_mul]
  congr 1
  rw [show ((k : ℤ) + 1 + i - 1) = ((k + i : ℕ) : ℤ) by push_cast; ring, Ring.choose_natCast]

private theorem PcT1Lemma10_binomZ (N k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ N + 1) :
    ∑ i ∈ Finset.range (N + 1),
        ((N + 1).choose (i + 1) : ℤ) * ((-1) ^ i * ((k + i).choose i : ℤ)) =
      if k = N + 1 then (-1) ^ N else 0 := by
  have hV := Ring.add_choose_eq (R := ℤ) (r := -((k : ℤ) + 1)) (s := ((N + 1 : ℕ) : ℤ)) N
    (Commute.all _ _)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
    Ring.choose (-((k : ℤ) + 1)) a * Ring.choose (((N + 1 : ℕ) : ℤ)) b)] at hV
  have hS : ∑ i ∈ Finset.range (N + 1),
        ((N + 1).choose (i + 1) : ℤ) * ((-1) ^ i * ((k + i).choose i : ℤ)) =
      Ring.choose (-((k : ℤ) + 1) + ((N + 1 : ℕ) : ℤ)) N := by
    rw [hV]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [PcT1Lemma10_ringChoose_neg, Ring.choose_natCast, mul_comm,
      Nat.choose_symm_of_eq_add (show N + 1 = (N - i) + (i + 1) by omega)]
  rw [hS]
  split_ifs with h
  · subst h
    rw [show -(((N + 1 : ℕ) : ℤ) + 1) + ((N + 1 : ℕ) : ℤ) = -((0 : ℕ) + 1 : ℤ) by push_cast; ring,
      PcT1Lemma10_ringChoose_neg]
    simp
  · rw [show -((k : ℤ) + 1) + ((N + 1 : ℕ) : ℤ) = ((N - k : ℕ) : ℤ) by push_cast; omega,
      Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

private theorem PcT1Lemma10_coef (n k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ n) :
    (-1 : ℚ) ^ (n - 1) * ∑ j ∈ Finset.Icc 1 n,
        (n.choose j : ℚ) * ((-1 : ℚ) ^ (j - 1) * ((k + j - 1).choose (j - 1) : ℚ)) =
      if k = n then 1 else 0 := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hZ := congrArg (Int.cast : ℤ → ℚ) (PcT1Lemma10_binomZ N k hk1 hk)
  push_cast at hZ
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  have e : ∑ x ∈ Finset.range (N + 1 + 1 - 1), ((N + 1).choose (1 + x) : ℚ) *
      ((-1 : ℚ) ^ (1 + x - 1) * ((k + (1 + x) - 1).choose (1 + x - 1) : ℚ)) =
      ∑ x ∈ Finset.range (N + 1), ((N + 1).choose (x + 1) : ℚ) *
        ((-1 : ℚ) ^ x * ((k + x).choose x : ℚ)) := by
    rw [show N + 1 + 1 - 1 = N + 1 by omega]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show 1 + x - 1 = x by omega, show k + (1 + x) - 1 = k + x by omega, add_comm 1 x]
  rw [e, hZ, show N + 1 - 1 = N by omega]
  split_ifs with h
  · rw [← pow_add, ← two_mul, pow_mul]; norm_num
  · simp

private theorem PcT1Lemma10_vop_zero (r : ℤ) : vop 0 r = 0 := by
  have := vop_smul 0 0 r
  rwa [zero_smul, zero_smul] at this

private theorem PcT1Lemma10_vop_sum {ι : Type*} (s : Finset ι) (g : ι → V) (r : ℤ) :
    vop (∑ i ∈ s, g i) r = ∑ i ∈ s, vop (g i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PcT1Lemma10_vop_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, vop_add, ih]

private theorem PcT1Lemma10_Phi_t (n : ℕ) (hn : 1 ≤ n) :
    Phi (t n) = ((-1 : ℚ) ^ (n - 1)) • ∑ j ∈ Finset.Icc 1 n, (n.choose j : ℚ) • t j := by
  rw [t, Phi, aeval_X, Nat.sub_add_cancel hn]

private theorem PcT1Lemma10_nab_mem (k E : ℕ) (hk : 1 ≤ k) (f : V) (hf : f ∈ VE E) :
    nab k f ∈ VE (E - k) := by
  rw [← perp_t k hk]
  exact perp_mem_VE (t_mem_VE k hk) hf

private theorem PcT1Lemma10_vop_t_mul_neg (n : ℕ) (hn : 1 ≤ n) (a' : V) (E : ℕ) (f : V)
    (hf : f ∈ VE E) :
    vop (t n * a') (-(E : ℤ)) f =
      ∑ k ∈ Finset.Icc 1 E, ((-1 : ℚ) ^ (n - 1) * ((k + n - 1).choose (n - 1) : ℚ)) •
        vop a' (-((E - k : ℕ) : ℤ)) (nab k f) := by
  rw [vop_t_mul n hn a' (-(E : ℤ)) E f hf]
  have h0 : ((E : ℤ) + -(E : ℤ)).toNat = 0 := by simp
  rw [h0, Finset.Icc_eq_empty (by omega), Finset.sum_empty, zero_add]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  congr 3
  push_cast [hk.2]
  ring

private theorem PcT1Lemma10_vop_Phi_t_mul (n : ℕ) (hn : 1 ≤ n) (a' : V) (E : ℕ) (f : V)
    (hf : f ∈ VE E) :
    vop (Phi (t n) * a') (-(E : ℤ)) f =
      ∑ k ∈ Finset.Icc 1 E, ((-1 : ℚ) ^ (n - 1) * ∑ j ∈ Finset.Icc 1 n,
          (n.choose j : ℚ) * ((-1 : ℚ) ^ (j - 1) * ((k + j - 1).choose (j - 1) : ℚ))) •
        vop a' (-((E - k : ℕ) : ℤ)) (nab k f) := by
  rw [PcT1Lemma10_Phi_t n hn, smul_mul_assoc, Finset.sum_mul, vop_smul, PcT1Lemma10_vop_sum,
    LinearMap.smul_apply, LinearMap.sum_apply]
  have : ∀ j ∈ Finset.Icc 1 n, vop ((n.choose j : ℚ) • t j * a') (-(E : ℤ)) f =
      (n.choose j : ℚ) • ∑ k ∈ Finset.Icc 1 E,
        ((-1 : ℚ) ^ (j - 1) * ((k + j - 1).choose (j - 1) : ℚ)) •
          vop a' (-((E - k : ℕ) : ℤ)) (nab k f) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [smul_mul_assoc, vop_smul, LinearMap.smul_apply,
      PcT1Lemma10_vop_t_mul_neg j hj.1 a' E f hf]
  rw [Finset.sum_congr rfl this]
  simp only [Finset.smul_sum, smul_smul, Finset.mul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]

private theorem PcT1Lemma10_tpowM_cons (n : ℕ) (ν : Multiset ℕ) :
    tpowM (n ::ₘ ν) = t n * tpowM ν := by
  simp [tpowM]

private theorem PcT1Lemma10_main (ν : Multiset ℕ) (hν : PosParts ν) :
    ∀ E f, f ∈ VE E → E ≤ ν.sum →
      vop (Phi (tpowM ν)) (-(E : ℤ)) f = if E = ν.sum then perp (tpowM ν) f else 0 := by
  induction ν using Multiset.induction_on with
  | empty =>
    intro E f _ hE
    have hE0 : E = 0 := by simpa using hE
    subst hE0
    simp [tpowM, vop_one]
  | cons n ν ih =>
    have hn : 1 ≤ n := hν n (Multiset.mem_cons_self n ν)
    have hν' : PosParts ν := fun p hp => hν p (Multiset.mem_cons_of_mem hp)
    intro E f hf hE
    rw [Multiset.sum_cons] at hE ⊢
    rw [PcT1Lemma10_tpowM_cons, map_mul, PcT1Lemma10_vop_Phi_t_mul n hn _ E f hf]
    by_cases hnE : n ≤ E
    · rw [Finset.sum_eq_single n]
      · rw [PcT1Lemma10_coef n n hn le_rfl, ite_eq_left rfl, one_smul,
          ih hν' (E - n) (nab n f) (PcT1Lemma10_nab_mem n E hn f hf) (by omega)]
        by_cases hEq : E = n + ν.sum
        · rw [ite_eq_left (by omega), ite_eq_left hEq, mul_comm, perp_mul_apply, perp_t n hn]
        · rw [ite_eq_right (by omega), ite_eq_right hEq]
      · intro k hk hkn
        rw [Finset.mem_Icc] at hk
        rcases Nat.lt_or_gt_of_ne hkn with hlt | hgt
        · rw [PcT1Lemma10_coef n k hk.1 hlt.le, ite_eq_right hkn, zero_smul]
        · rw [ih hν' (E - k) (nab k f) (PcT1Lemma10_nab_mem k E hk.1 f hf) (by omega),
            ite_eq_right (by omega), smul_zero]
      · intro h
        exact absurd (Finset.mem_Icc.2 ⟨hn, hnE⟩) h
    · rw [ite_eq_right (by omega)]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      rw [PcT1Lemma10_coef n k hk.1 (by omega), ite_eq_right (by omega), zero_smul]

/-! ### Weights of `Φ` -/

private def PcT1Lemma10_WS (d : ℕ) : Submodule ℚ V where
  carrier := {a | WtLe a d}
  add_mem' {a b} ha hb m hm := by
    rcases Finset.mem_union.1 (support_add hm) with h | h
    exacts [ha m h, hb m h]
  zero_mem' m hm := by simp at hm
  smul_mem' c a ha m hm := ha m (support_smul hm)

private theorem PcT1Lemma10_WS_mono {a : V} {d e : ℕ} (ha : a ∈ PcT1Lemma10_WS d) (h : d ≤ e) :
    a ∈ PcT1Lemma10_WS e := fun m hm => (ha m hm).trans h

private theorem PcT1Lemma10_WS_mul {a b : V} {d e : ℕ} (ha : a ∈ PcT1Lemma10_WS d)
    (hb : b ∈ PcT1Lemma10_WS e) : a * b ∈ PcT1Lemma10_WS (d + e) := by
  intro m hm
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (support_mul a b hm)
  have : mwt (x + y) = mwt x + mwt y := by simp [mwt]
  rw [this]
  exact Nat.add_le_add (ha x hx) (hb y hy)

private theorem PcT1Lemma10_WS_t (j : ℕ) (hj : 1 ≤ j) : t j ∈ PcT1Lemma10_WS j := by
  intro m hm
  have := (mem_VE_iff j (t j)).1 (t_mem_VE j hj) m hm
  omega

private theorem PcT1Lemma10_Phi_t_WS (n : ℕ) (hn : 1 ≤ n) : Phi (t n) ∈ PcT1Lemma10_WS n := by
  rw [PcT1Lemma10_Phi_t n hn]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_)
  rw [Finset.mem_Icc] at hj
  exact PcT1Lemma10_WS_mono (PcT1Lemma10_WS_t j hj.1) hj.2

private theorem PcT1Lemma10_Phi_tpowM_WS (ν : Multiset ℕ) (hν : PosParts ν) :
    Phi (tpowM ν) ∈ PcT1Lemma10_WS ν.sum := by
  induction ν using Multiset.induction_on with
  | empty => intro m hm; simp [tpowM] at hm ⊢; subst hm; simp [mwt]
  | cons n ν ih =>
    have hn : 1 ≤ n := hν n (Multiset.mem_cons_self n ν)
    have hν' : PosParts ν := fun p hp => hν p (Multiset.mem_cons_of_mem hp)
    rw [PcT1Lemma10_tpowM_cons, map_mul, Multiset.sum_cons]
    exact PcT1Lemma10_WS_mul (PcT1Lemma10_Phi_t_WS n hn) (ih hν')

private theorem PcT1Lemma10_monomial (m : ℕ →₀ ℕ) (c : ℚ) : monomial m c = c • monomial m 1 := by
  rw [smul_monomial, smul_eq_mul, mul_one]

theorem Phi_WtLe (f : V) (h : ℕ) (hf : f ∈ VE h) : WtLe (Phi f) h := by
  have hmem : Phi f ∈ PcT1Lemma10_WS h := by
    rw [f.as_sum, map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hmw := (mem_VE_iff h f).1 hf m hm
    obtain ⟨he, hpos, hsum⟩ := monomial_one_eq_tpowM m
    rw [PcT1Lemma10_monomial, map_smul, he]
    refine Submodule.smul_mem _ _ ?_
    have := PcT1Lemma10_Phi_tpowM_WS _ hpos
    rwa [hsum, hmw] at this
  exact hmem

theorem vop_Phi (f b : V) (h : ℕ) (hf : f ∈ VE h) (hb : b ∈ VE h) :
    vop (Phi f) (-(h : ℤ)) b = C (hall f b) := by
  rw [f.as_sum]
  refine Finset.sum_induction _ (fun g => vop (Phi g) (-(h : ℤ)) b = C (hall g b)) ?_ ?_ ?_
  · intro g g' h1 h2
    rw [map_add, vop_add, LinearMap.add_apply, h1, h2, hall_add_left, C_add]
  · simp [hall, PcT1Lemma10_vop_zero]
  · intro m hm
    have hmw := (mem_VE_iff h f).1 hf m hm
    obtain ⟨he, hpos, hsum⟩ := monomial_one_eq_tpowM m
    rw [hmw] at hsum
    rw [PcT1Lemma10_monomial, map_smul, he, vop_smul, LinearMap.smul_apply,
      PcT1Lemma10_main _ hpos h b hb hsum.ge, ite_eq_left hsum.symm,
      perp_eq_C_hall (hsum ▸ tpowM_mem_VE _ hpos) hb, hall_smul_left, C_mul, smul_eq_C_mul]

end RingCSP.Rcsp.Pc
