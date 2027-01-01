module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcD0Perp

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

/-! ### Helpers -/

private lemma PcD0Hall_mwt_pos {d : ℕ →₀ ℕ} (hd : d ≠ 0) : 0 < mwt d := by
  have hex : ∃ i, d i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hd (Finsupp.ext fun i => by simpa using h i)
  obtain ⟨i, hi⟩ := hex
  unfold mwt
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_pos' (fun j _ => Nat.zero_le _) ⟨i, Finsupp.mem_support_iff.2 hi, ?_⟩
  rw [smul_eq_mul]
  unfold wt
  exact Nat.mul_pos (Nat.pos_of_ne_zero hi) (Nat.succ_pos i)

private lemma PcD0Hall_coeff_eq_zero {p : V} {k : ℕ} (hp : p ∈ VE k) {d : ℕ →₀ ℕ}
    (hd : mwt d ≠ k) : p.coeff d = 0 := by
  by_contra h
  unfold VE at hp
  rw [mem_weightedHomogeneousSubmodule] at hp
  exact hd (hp h)

private lemma PcD0Hall_eq_C {p : V} (hp : p ∈ VE 0) : p = C (constantCoeff p) := by
  ext d
  rw [coeff_C]
  split_ifs with h
  · subst h
    exact (constantCoeff_eq p).symm
  · exact PcD0Hall_coeff_eq_zero hp (fun h0 => by have := PcD0Hall_mwt_pos (Ne.symm h); omega)

private lemma PcD0Hall_tpowM_zero : tpowM 0 = 1 := by simp [tpowM]

private lemma PcD0Hall_tpowM_cons (a : ℕ) (s : Multiset ℕ) : tpowM (a ::ₘ s) = t a * tpowM s := by
  simp [tpowM]

private lemma PcD0Hall_tpowM_add (s s' : Multiset ℕ) : tpowM (s + s') = tpowM s * tpowM s' := by
  simp [tpowM, Multiset.map_add, Multiset.prod_add]

private lemma PcD0Hall_pd_one (i : ℕ) : pd i 1 = 0 := by
  show pderiv i 1 = 0
  exact Derivation.map_one_eq_zero _

private lemma PcD0Hall_pd_mul (i : ℕ) (f g : V) : pd i (f * g) = f * pd i g + g * pd i f := by
  show pderiv i (f * g) = f * pderiv i g + g * pderiv i f
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

private lemma PcD0Hall_pd_t (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    pd (a - 1) (t b) = if b = a then 1 else 0 := by
  show pderiv (a - 1) (X (b - 1)) = _
  rw [pderiv_X, Pi.single_apply]
  split_ifs with h1 h2 <;> first | rfl | omega

private lemma PcD0Hall_pd_tpowM (a : ℕ) (ha : 1 ≤ a) (u : Multiset ℕ) (hu : PosParts u) :
    pd (a - 1) (tpowM u) = (u.count a : ℚ) • tpowM (u.erase a) := by
  induction u using Multiset.induction_on with
  | empty => simp [tpowM, PcD0Hall_pd_one]
  | cons b u ih =>
    have hb : 1 ≤ b := hu b (Multiset.mem_cons_self b u)
    have hu' : PosParts u := fun p hp => hu p (Multiset.mem_cons_of_mem hp)
    rw [PcD0Hall_tpowM_cons, PcD0Hall_pd_mul, ih hu', PcD0Hall_pd_t a b ha hb]
    by_cases hba : b = a
    · rw [if_pos hba, ← hba, Multiset.erase_cons_head, Multiset.count_cons_self, mul_one]
      have key : t b * ((u.count b : ℚ) • tpowM (u.erase b)) = (u.count b : ℚ) • tpowM u := by
        by_cases h : b ∈ u
        · have e : tpowM u = t b * tpowM (u.erase b) := by
            rw [← PcD0Hall_tpowM_cons, Multiset.cons_erase h]
          rw [e, mul_smul_comm]
        · rw [Multiset.count_eq_zero.2 h]
          simp
      rw [key]
      push_cast
      rw [add_smul, one_smul]
    · rw [if_neg hba, mul_zero, add_zero, Multiset.erase_cons_tail u hba,
        Multiset.count_cons_of_ne (Ne.symm hba), PcD0Hall_tpowM_cons, mul_smul_comm]

private lemma PcD0Hall_zM_cons (a : ℕ) (s : Multiset ℕ) :
    zM (a ::ₘ s) = a * (a ::ₘ s).count a * zM s := by
  have hz : ∀ (u : Multiset ℕ) (T : Finset ℕ), u.toFinset ⊆ T →
      zM u = ∏ k ∈ T, k ^ u.count k * (u.count k).factorial := by
    intro u T hT
    unfold zM
    apply Finset.prod_subset hT
    intro k _ hk
    have hk' : k ∉ u := fun h => hk (Multiset.mem_toFinset.2 h)
    rw [Multiset.count_eq_zero.2 hk']
    simp
  have hsub : (a ::ₘ s).toFinset ⊆ insert a s.toFinset := by simp
  have ha_mem : a ∈ insert a s.toFinset := Finset.mem_insert_self a _
  have hcount : ∀ k ∈ (insert a s.toFinset).erase a,
      k ^ (a ::ₘ s).count k * ((a ::ₘ s).count k).factorial
        = k ^ s.count k * (s.count k).factorial := by
    intro k hk
    rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hk)]
  have hE := Finset.mul_prod_erase (insert a s.toFinset)
    (fun k => k ^ s.count k * (s.count k).factorial) ha_mem
  rw [hz (a ::ₘ s) _ hsub, hz s _ (Finset.subset_insert a _)]
  calc ∏ k ∈ insert a s.toFinset, k ^ (a ::ₘ s).count k * ((a ::ₘ s).count k).factorial
      = (a ^ (a ::ₘ s).count a * ((a ::ₘ s).count a).factorial) *
          ∏ k ∈ (insert a s.toFinset).erase a,
            k ^ (a ::ₘ s).count k * ((a ::ₘ s).count k).factorial :=
        (Finset.mul_prod_erase _ _ ha_mem).symm
    _ = (a ^ (a ::ₘ s).count a * ((a ::ₘ s).count a).factorial) *
          ∏ k ∈ (insert a s.toFinset).erase a, k ^ s.count k * (s.count k).factorial := by
        rw [Finset.prod_congr rfl hcount]
    _ = a * (a ::ₘ s).count a * ∏ k ∈ insert a s.toFinset,
          k ^ s.count k * (s.count k).factorial := by
        rw [← hE, Multiset.count_cons_self, Nat.factorial_succ, pow_succ]
        ring

/-! ### The statements -/

theorem hall_add_left (f f' g : V) : hall (f + f') g = hall f g + hall f' g := by
  simp only [hall, map_add, LinearMap.add_apply]

theorem hall_smul_left (c : ℚ) (f g : V) : hall (c • f) g = c * hall f g := by
  unfold hall
  rw [map_smul, LinearMap.smul_apply, smul_eq_C_mul, map_mul, constantCoeff_C]

theorem hall_add_right (f g g' : V) : hall f (g + g') = hall f g + hall f g' := by
  simp only [hall, map_add]

theorem hall_smul_right (c : ℚ) (f g : V) : hall f (c • g) = c * hall f g := by
  unfold hall
  rw [map_smul, smul_eq_C_mul, map_mul, constantCoeff_C]

private lemma PcD0Hall_mul_left (f g k : V) : hall (f * g) k = hall g (perp f k) := by
  unfold hall
  rw [perp_mul_apply, perp_comm]

private lemma PcD0Hall_tpowM_aux (s : Multiset ℕ) : ∀ s' : Multiset ℕ, PosParts s → PosParts s' →
    hall (tpowM s) (tpowM s') = if s = s' then (zM s : ℚ) else 0 := by
  induction s using Multiset.induction_on with
  | empty =>
    intro s' _ hs'
    unfold hall
    rw [PcD0Hall_tpowM_zero, map_one, Module.End.one_apply]
    by_cases h : s' = 0
    · subst h
      simp [tpowM, zM]
    · rw [if_neg (Ne.symm h)]
      obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h
      rw [← Multiset.cons_erase ha, PcD0Hall_tpowM_cons, map_mul]
      simp [t]
  | cons a s ih =>
    intro s' hs hs'
    have ha : 1 ≤ a := hs a (Multiset.mem_cons_self a s)
    have hs0 : PosParts s := fun p hp => hs p (Multiset.mem_cons_of_mem hp)
    have hE : PosParts (s'.erase a) := fun p hp =>
      hs' p (Multiset.mem_of_le (Multiset.erase_le a s') hp)
    rw [PcD0Hall_tpowM_cons, PcD0Hall_mul_left, perp_t a ha]
    unfold nab
    rw [LinearMap.smul_apply, hall_smul_right, PcD0Hall_pd_tpowM a ha s' hs', hall_smul_right, ih (s'.erase a) hs0 hE]
    by_cases h1 : a ∈ s'
    · by_cases h2 : s = s'.erase a
      · have h3 : a ::ₘ s = s' := by
          rw [h2]
          exact Multiset.cons_erase h1
        subst h3
        rw [if_pos (Multiset.erase_cons_head a s).symm, if_pos rfl, PcD0Hall_zM_cons]
        push_cast
        ring
      · have h3 : a ::ₘ s ≠ s' := fun h => h2 (by rw [← h, Multiset.erase_cons_head])
        rw [if_neg h2, if_neg h3]
        simp
    · have h2 : s'.count a = 0 := Multiset.count_eq_zero.2 h1
      have h3 : a ::ₘ s ≠ s' := fun h => h1 (by rw [← h]; exact Multiset.mem_cons_self a s)
      rw [h2, if_neg h3]
      simp

theorem hall_tpowM (s s' : Multiset ℕ) (hs : PosParts s) (hs' : PosParts s') :
    hall (tpowM s) (tpowM s') = if s = s' then (zM s : ℚ) else 0 :=
  PcD0Hall_tpowM_aux s s' hs hs'

private lemma PcD0Hall_monomial_tpowM (m : ℕ →₀ ℕ) :
    ∃ s : Multiset ℕ, PosParts s ∧ monomial m (1 : ℚ) = tpowM s := by
  refine Finsupp.induction_linear m ?_ ?_ ?_
  · refine ⟨0, fun p hp => by simp at hp, ?_⟩
    simp [PcD0Hall_tpowM_zero]
  · rintro f g ⟨s, hs, hfs⟩ ⟨s', hs', hgs⟩
    refine ⟨s + s', fun p hp => ?_, ?_⟩
    · rcases Multiset.mem_add.1 hp with h | h
      · exact hs p h
      · exact hs' p h
    · have hm : monomial (f + g) (1 : ℚ) = monomial f 1 * monomial g 1 := by
        rw [monomial_mul_monomial, mul_one]
      rw [hm, hfs, hgs, PcD0Hall_tpowM_add]
  · intro i b
    refine ⟨Multiset.replicate b (i + 1), fun p hp => ?_, ?_⟩
    · rw [Multiset.eq_of_mem_replicate hp]
      omega
    · rw [← X_pow_eq_monomial]
      simp [tpowM, Multiset.map_replicate, Multiset.prod_replicate, t]

private lemma PcD0Hall_symm_mono (u v : ℕ →₀ ℕ) :
    hall (monomial u 1) (monomial v 1) = hall (monomial v 1) (monomial u 1) := by
  obtain ⟨s, hs, hus⟩ := PcD0Hall_monomial_tpowM u
  obtain ⟨s', hs', hvs⟩ := PcD0Hall_monomial_tpowM v
  rw [hus, hvs, hall_tpowM s s' hs hs', hall_tpowM s' s hs' hs]
  by_cases h : s = s'
  · subst h
    rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem hall_mul_left (f g k : V) : hall (f * g) k = hall g (perp f k) :=
  PcD0Hall_mul_left f g k

theorem hall_symm (f g : V) : hall f g = hall g f := by
  induction f using MvPolynomial.induction_on' with
  | monomial u a =>
    induction g using MvPolynomial.induction_on' with
    | monomial v b =>
      have hsm : ∀ (w : ℕ →₀ ℕ) (c : ℚ), monomial w c = c • monomial w 1 := by
        intro w c
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [hsm u a, hsm v b, hall_smul_left, hall_smul_right, hall_smul_left, hall_smul_right,
        PcD0Hall_symm_mono u v]
      ring
    | add p q hp hq =>
      rw [hall_add_right, hall_add_left, hp, hq]
  | add p q hp hq =>
    rw [hall_add_left, hall_add_right, hp, hq]

theorem perp_eq_C_hall {f g : V} {n : ℕ} (hf : f ∈ VE n) (hg : g ∈ VE n) :
    perp f g = C (hall f g) := by
  have h0 := perp_mem_VE hf hg
  rw [Nat.sub_self] at h0
  unfold hall
  exact PcD0Hall_eq_C h0

theorem hall_eq_zero_of_ne {f g : V} {m n : ℕ} (hf : f ∈ VE m) (hg : g ∈ VE n) (h : m ≠ n) :
    hall f g = 0 := by
  rcases lt_or_gt_of_ne h with hlt | hlt
  · have h0 := perp_mem_VE hf hg
    have hz : mwt 0 = 0 := by simp [mwt]
    unfold hall
    rw [constantCoeff_eq]
    exact PcD0Hall_coeff_eq_zero h0 (by rw [hz]; omega)
  · unfold hall
    rw [perp_eq_zero_of_lt hf hg hlt]
    simp

end RingCSP.Rcsp.Pc
