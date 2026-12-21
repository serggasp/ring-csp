module

public import RingCSP.Rcsp.PiecesDefs

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private lemma PcN1Mono_monoOf_cons (a : ℕ) (s : Multiset ℕ) :
    monoOf (a ::ₘ s) = Finsupp.single (a - 1) 1 + monoOf s := by
  unfold monoOf
  rw [← Multiset.singleton_add, Multiset.map_add, Multiset.map_singleton, Multiset.toFinsupp_add,
    Multiset.toFinsupp_singleton]

private lemma PcN1Mono_t_eq_monomial (a : ℕ) : t a = monomial (Finsupp.single (a - 1) 1) 1 := by
  rw [t, MvPolynomial.X]

private lemma PcN1Mono_wt_sub (a : ℕ) (ha : 1 ≤ a) : wt (a - 1) = a := by
  unfold wt; omega

theorem t_mem_VE (k : ℕ) (hk : 1 ≤ k) : t k ∈ VE k := by
  unfold VE
  rw [mem_weightedHomogeneousSubmodule]
  have h := isWeightedHomogeneous_X ℚ wt (k - 1)
  rw [PcN1Mono_wt_sub k hk] at h
  exact h

theorem mem_VE_iff (E : ℕ) (f : V) : f ∈ VE E ↔ ∀ m ∈ f.support, mwt m = E := by
  unfold VE
  rw [mem_weightedHomogeneousSubmodule]
  constructor
  · intro h m hm
    exact h (mem_support_iff.mp hm)
  · intro h d hd
    exact h d (mem_support_iff.mpr hd)

theorem tpowM_eq_monomial (s : Multiset ℕ) (hs : PosParts s) :
    tpowM s = monomial (monoOf s) 1 := by
  revert hs
  induction s using Multiset.induction_on with
  | empty =>
    intro _
    simp [tpowM, monoOf]
  | cons a s ih =>
    intro hs
    have ha : 1 ≤ a := hs a (Multiset.mem_cons_self a s)
    have hs' : PosParts s := fun p hp => hs p (Multiset.mem_cons_of_mem hp)
    unfold tpowM at ih ⊢
    rw [Multiset.map_cons, Multiset.prod_cons, PcN1Mono_monoOf_cons, PcN1Mono_t_eq_monomial]
    rw [ih hs', monomial_mul_monomial, one_mul]

theorem mwt_monoOf (s : Multiset ℕ) (hs : PosParts s) : mwt (monoOf s) = s.sum := by
  revert hs
  induction s using Multiset.induction_on with
  | empty =>
    intro _
    simp [mwt, monoOf]
  | cons a s ih =>
    intro hs
    have ha : 1 ≤ a := hs a (Multiset.mem_cons_self a s)
    have hs' : PosParts s := fun p hp => hs p (Multiset.mem_cons_of_mem hp)
    unfold mwt at ih ⊢
    rw [PcN1Mono_monoOf_cons, map_add, Finsupp.weight_single, ih hs', Multiset.sum_cons,
      PcN1Mono_wt_sub a ha, smul_eq_mul, one_mul, add_comm]

theorem monoOf_inj (s s' : Multiset ℕ) (hs : PosParts s) (hs' : PosParts s')
    (h : monoOf s = monoOf s') : s = s' := by
  have key : ∀ u : Multiset ℕ, PosParts u → (u.map (· - 1)).map (· + 1) = u := by
    intro u hu
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id u]
    apply Multiset.map_congr rfl
    intro p hp
    have := hu p hp
    simp only [Function.comp_apply, id]
    omega
  have h2 : s.map (· - 1) = s'.map (· - 1) := Multiset.toFinsupp.injective h
  rw [← key s hs, ← key s' hs', h2]

theorem monomial_one_eq_tpowM (m : ℕ →₀ ℕ) :
    monomial m (1 : ℚ) = tpowM (Multiset.map (· + 1) (Finsupp.toMultiset m)) ∧
      PosParts (Multiset.map (· + 1) (Finsupp.toMultiset m)) ∧
      (Multiset.map (· + 1) (Finsupp.toMultiset m)).sum = mwt m := by
  have hpos : PosParts (Multiset.map (· + 1) (Finsupp.toMultiset m)) := by
    intro p hp
    rw [Multiset.mem_map] at hp
    obtain ⟨q, _, rfl⟩ := hp
    omega
  have hmo : monoOf (Multiset.map (· + 1) (Finsupp.toMultiset m)) = m := by
    unfold monoOf
    have h1 : (Multiset.map (· + 1) (Finsupp.toMultiset m)).map (· - 1) = Finsupp.toMultiset m := by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id (Finsupp.toMultiset m)]
      apply Multiset.map_congr rfl
      intro p _
      simp
    rw [h1]
    exact Multiset.toFinsupp_eq_iff.mpr rfl
  have h1 := tpowM_eq_monomial _ hpos
  rw [hmo] at h1
  have h2 := mwt_monoOf _ hpos
  rw [hmo] at h2
  exact ⟨h1.symm, hpos, h2.symm⟩

theorem tpowM_mem_VE (s : Multiset ℕ) (hs : PosParts s) : tpowM s ∈ VE s.sum := by
  rw [tpowM_eq_monomial s hs, mem_VE_iff]
  intro m hm
  have := Finset.mem_singleton.mp (support_monomial_subset hm)
  subst this
  exact mwt_monoOf s hs

end RingCSP.Rcsp.Pc
