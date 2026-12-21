module

public import RingCSP.Sparse.HashLen
public import RingCSP.Sparse.HashRes

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

theorem HashColl_sub_ne (P v v' : ℕ) [Fact P.Prime] (hvP : v < P) (hv'P : v' < P)
    (hvv' : v ≠ v') : (v : ZMod P) - (v' : ZMod P) ≠ 0 := by
  intro h
  have h2 : (v : ZMod P) = (v' : ZMod P) := sub_eq_zero.mp h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hvP, Nat.mod_eq_of_lt hv'P] at h2
  exact hvv' h2

theorem HashColl_cast_ne (P θ : ℕ) [Fact P.Prime] (hθ1 : 1 ≤ θ) (hθP : θ < P) :
    (θ : ZMod P) ≠ 0 := by
  intro h
  have h' : (θ : ZMod P) = ((0 : ℕ) : ZMod P) := by rw [h, Nat.cast_zero]
  rw [ZMod.natCast_eq_natCast_iff', Nat.zero_mod, Nat.mod_eq_of_lt hθP] at h'
  omega

theorem HashColl_diag (P v v' θ s : ℕ) [Fact P.Prime] (hθ1 : 1 ≤ θ) (hθP : θ < P)
    (hvP : v < P) (hv'P : v' < P) (hvv' : v ≠ v') :
    (θ * v + s) % P ≠ (θ * v' + s) % P := by
  intro e
  have f := (ZMod.natCast_eq_natCast_iff' _ _ _).2 e
  push_cast at f
  have hd : (θ : ZMod P) * ((v : ZMod P) - v') = 0 := by linear_combination f
  rcases mul_eq_zero.mp hd with h | h
  · exact HashColl_cast_ne P θ hθ1 hθP h
  · exact HashColl_sub_ne P v v' hvP hv'P hvv' h

theorem HashColl_inj (P v v' θ₁ θ₂ s₁ s₂ : ℕ) [Fact P.Prime] (hvP : v < P) (hv'P : v' < P)
    (hvv' : v ≠ v') (hθ₁ : θ₁ < P) (hθ₂ : θ₂ < P) (hs₁ : s₁ < P) (hs₂ : s₂ < P)
    (e1 : (θ₁ * v + s₁) % P = (θ₂ * v + s₂) % P)
    (e2 : (θ₁ * v' + s₁) % P = (θ₂ * v' + s₂) % P) : θ₁ = θ₂ ∧ s₁ = s₂ := by
  have f1 := (ZMod.natCast_eq_natCast_iff' _ _ _).2 e1
  have f2 := (ZMod.natCast_eq_natCast_iff' _ _ _).2 e2
  push_cast at f1 f2
  have hd : ((θ₁ : ZMod P) - θ₂) * ((v : ZMod P) - v') = 0 := by linear_combination f1 - f2
  have hθ : (θ₁ : ZMod P) = θ₂ := by
    rcases mul_eq_zero.mp hd with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h (HashColl_sub_ne P v v' hvP hv'P hvv')
  have hs : (s₁ : ZMod P) = s₂ := by linear_combination f1 - (v : ZMod P) * hθ
  have hθ' : θ₁ = θ₂ := by
    have h := (ZMod.natCast_eq_natCast_iff' θ₁ θ₂ P).1 hθ
    rwa [Nat.mod_eq_of_lt hθ₁, Nat.mod_eq_of_lt hθ₂] at h
  have hs' : s₁ = s₂ := by
    have h := (ZMod.natCast_eq_natCast_iff' s₁ s₂ P).1 hs
    rwa [Nat.mod_eq_of_lt hs₁, Nat.mod_eq_of_lt hs₂] at h
  exact ⟨hθ', hs'⟩

theorem hash_universal : HashUniversal := by
  intro n N hn hN
  refine ⟨HashLen_lt n hn, ?_⟩
  intro v v' hv hv' hvv'
  have hvb := Finset.mem_Icc.mp hv
  have hvb' := Finset.mem_Icc.mp hv'
  have hPp := (HashLen_prime n hn).1
  have hnP := (HashLen_prime n hn).2.1
  have hmem := HashLen_mem n
  have hlenL := HashLen_length n
  have hnd := HashLen_nodup n
  unfold hashApply
  generalize leastPrimeAbove n = P at *
  have : Fact P.Prime := ⟨hPp⟩
  have hvP : v < P := lt_of_le_of_lt hvb.2 hnP
  have hv'P : v' < P := lt_of_le_of_lt hvb'.2 hnP
  set A := (hashList n).toFinset.filter
    (fun h : ℕ × ℕ => 1 + ((h.1 * v + h.2) % P) % N = 1 + ((h.1 * v' + h.2) % P) % N) with hA
  set S := ((range P) ×ˢ (range P)).filter
    (fun p : ℕ × ℕ => p.1 ≠ p.2 ∧ p.1 % N = p.2 % N) with hS
  have hlen : ((hashList n).filter
      (fun h : ℕ × ℕ => 1 + ((h.1 * v + h.2) % P) % N = 1 + ((h.1 * v' + h.2) % P) % N)).length
      = A.card := by
    rw [hA, ← List.toFinset_card_of_nodup (hnd.filter _), List.toFinset_filter]
    simp only [decide_eq_true_eq]
  have hbd : ∀ h, h ∈ A → 1 ≤ h.1 ∧ h.1 < P ∧ h.2 < P := fun h hh =>
    (hmem h).1 (List.mem_toFinset.mp (Finset.mem_filter.mp hh).1)
  -- the map `h ↦ (r, r')` into `S` is injective on the collisions
  have hAS : A.card ≤ S.card := by
    apply Finset.card_le_card_of_injOn
      (fun h : ℕ × ℕ => ((h.1 * v + h.2) % P, (h.1 * v' + h.2) % P))
    · intro h hh
      obtain ⟨hb1, hb2, hb3⟩ := hbd h (Finset.mem_coe.mp hh)
      have hcol : 1 + ((h.1 * v + h.2) % P) % N = 1 + ((h.1 * v' + h.2) % P) % N :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hh)).2
      have hcol' : ((h.1 * v + h.2) % P) % N = ((h.1 * v' + h.2) % P) % N :=
        Nat.add_left_cancel hcol
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, ?_, hcol'⟩)
      · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by omega)),
          Finset.mem_range.mpr (Nat.mod_lt _ (by omega))⟩
      · exact HashColl_diag P v v' h.1 h.2 hb1 hb2 hvP hv'P hvv'
    · intro h hh k hk hhk
      obtain ⟨hb1, hb2, hb3⟩ := hbd h (Finset.mem_coe.mp hh)
      obtain ⟨_, hk2, hk3⟩ := hbd k (Finset.mem_coe.mp hk)
      simp only [Prod.mk.injEq] at hhk
      obtain ⟨hθ, hs⟩ := HashColl_inj P v v' h.1 k.1 h.2 k.2 hvP hv'P hvv' hb2 hk2 hb3 hk3
        hhk.1 hhk.2
      exact Prod.ext hθ hs
  -- counting the pairs `(r, r')` of `S` by their first coordinate
  have hfib : ∀ r ∈ range P, (S.filter fun p : ℕ × ℕ => p.1 = r).card * N ≤ P - 1 := by
    intro r hr
    have hrP : r < P := Finset.mem_range.mp hr
    have hle : (S.filter fun p : ℕ × ℕ => p.1 = r).card ≤
        ((range P).filter fun r' => r' ≠ r ∧ r' % N = r % N).card := by
      apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.2)
      · intro p hp
        have hpS := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1
        have hpr : p.1 = r := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
        obtain ⟨hpprod, hne, hmod⟩ := Finset.mem_filter.mp hpS
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨(Finset.mem_product.mp hpprod).2, fun h => hne (hpr.trans h.symm),
            by rw [← hpr]; exact hmod.symm⟩)
      · intro p hp q hq hpq
        have hp1 : p.1 = r := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
        have hq1 : q.1 = r := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
        exact Prod.ext (hp1.trans hq1.symm) hpq
    exact le_trans (Nat.mul_le_mul hle le_rfl) (HashRes_count P N r hN hrP)
  have hS_card : S.card = ∑ r ∈ range P, (S.filter fun p : ℕ × ℕ => p.1 = r).card := by
    refine Finset.card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => p.1) ?_
    intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  have hSN : S.card * N ≤ P * (P - 1) := by
    rw [hS_card, Finset.sum_mul]
    calc ∑ r ∈ range P, (S.filter fun p : ℕ × ℕ => p.1 = r).card * N
        ≤ ∑ r ∈ range P, (P - 1) := Finset.sum_le_sum fun r hr => hfib r hr
      _ = P * (P - 1) := by simp
  rw [hlen, hlenL]
  calc A.card * N ≤ S.card * N := Nat.mul_le_mul hAS le_rfl
    _ ≤ P * (P - 1) := hSN
    _ = (P - 1) * P := Nat.mul_comm _ _

end RingCSP.Sparse
