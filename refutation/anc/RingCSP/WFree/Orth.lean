module

public import RingCSP.WFree.Teich

@[expose] public section

namespace RingCSP.WFree

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Unif RingCSP.UnifSeg RingCSP.Cont RingCSP.ContSp
  RingCSP.Value

/-- A generator of `(ZMod q)ˣ`, as an element of `ZMod q` whose powers detect `q − 1 ∣ j`. -/
private theorem N3_gen (q : ℕ) [hq : Fact q.Prime] :
    ∃ g : ZMod q, g ≠ 0 ∧ ∀ j : ℕ, g ^ j = 1 → (q - 1) ∣ j := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hord : orderOf u = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, ZMod.card_units q]
  refine ⟨(u : ZMod q), u.ne_zero, fun j hj => ?_⟩
  rw [← hord]
  apply orderOf_dvd_of_pow_eq_one
  ext
  simpa using hj

/-- Reindex the sum over `1, …, q − 1` as a sum over the nonzero residues. -/
private theorem N3_reindex (q : ℕ) [hq : Fact q.Prime] (f : ℕ → ZMod (q ^ K)) :
    (∑ x ∈ Finset.range (q - 1), f (x + 1)) =
      ∑ a ∈ Finset.univ.filter (fun a : ZMod q => a ≠ 0), f a.val := by
  have hq2 := hq.out.two_le
  apply Finset.sum_nbij' (fun x => ((x + 1 : ℕ) : ZMod q)) (fun a => a.val - 1)
  · intro x hx
    rw [Finset.mem_range] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [Finset.mem_range]
    have h1 := ZMod.val_lt a
    have h2 : a.val ≠ 0 := by rwa [ne_eq, ZMod.val_eq_zero]
    omega
  · intro x hx
    rw [Finset.mem_range] at hx
    simp only [ZMod.val_natCast]
    rw [Nat.mod_eq_of_lt (by omega)]
    rfl
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have h2 : a.val ≠ 0 := by rwa [ne_eq, ZMod.val_eq_zero]
    rw [Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]
  · intro x hx
    rw [Finset.mem_range] at hx
    simp only [ZMod.val_natCast]
    rw [Nat.mod_eq_of_lt (by omega)]

/-- **N3.** `Σ_{x=1}^{q−1} T(x)^j = (q − 1) · [q − 1 ∣ j]` in `ℤ/q^K`. -/
theorem orth_sum (q K j : ℕ) (hq : q.Prime) (hK : 1 ≤ K) :
    (∑ x ∈ Finset.range (q - 1), ((teich q K (x + 1) : ℕ) : ZMod (q ^ K)) ^ j) =
      if (q - 1) ∣ j then ((q - 1 : ℕ) : ZMod (q ^ K)) else 0 := by
  have := Fact.mk hq
  have hq2 := hq.two_le
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have h1 : ∀ x ∈ Finset.range (q - 1),
        ((teich q K (x + 1) : ℕ) : ZMod (q ^ K)) ^ ((q - 1) * k) = 1 := by
      intro x hx
      rw [Finset.mem_range] at hx
      rw [pow_mul, teich_pow_qm1 q K (x + 1) hq hK, one_pow]
      intro h
      have := Nat.le_of_dvd (by omega) h
      omega
    rw [Finset.sum_congr rfl h1]
    simp
  · rw [N3_reindex q (fun y => ((teich q K y : ℕ) : ZMod (q ^ K)) ^ j)]
    obtain ⟨g, hg0, hg⟩ := N3_gen q
    set S := ∑ a ∈ Finset.univ.filter (fun a : ZMod q => a ≠ 0),
      ((teich q K a.val : ℕ) : ZMod (q ^ K)) ^ j with hS
    set c : ZMod (q ^ K) := ((teich q K g.val : ℕ) : ZMod (q ^ K)) ^ j with hc
    -- `S = c S`
    have hSc : S = c * S := by
      rw [hS, Finset.mul_sum]
      symm
      apply Finset.sum_nbij' (fun a => g * a) (fun a => g⁻¹ * a)
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact mul_ne_zero hg0 ha
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact mul_ne_zero (inv_ne_zero hg0) ha
      · intro a _
        rw [← mul_assoc, inv_mul_cancel₀ hg0, one_mul]
      · intro a _
        rw [← mul_assoc, mul_inv_cancel₀ hg0, one_mul]
      · intro a _
        rw [hc, ← mul_pow, ZMod.val_mul, teich_mod q K _ hq hK, teich_mul q K _ _ hq hK]
    -- `c − 1` is a unit
    have hcu : IsUnit (c - 1) := by
      have hQ : 1 ≤ q ^ K := Nat.one_le_pow _ _ (by omega)
      set n := (teich q K g.val) ^ j with hn
      have hcn : c - 1 = ((n + q ^ K - 1 : ℕ) : ZMod (q ^ K)) := by
        rw [hc, hn, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_pow, ZMod.natCast_self,
          add_zero, Nat.cast_one]
      rw [hcn, ZMod.isUnit_iff_coprime]
      apply Nat.Coprime.pow_right
      apply Nat.Coprime.symm
      rw [Nat.Prime.coprime_iff_not_dvd hq, ← ZMod.natCast_eq_zero_iff]
      intro h0
      have hK' : ((q ^ K : ℕ) : ZMod q) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact dvd_pow_self q (by omega)
      rw [Nat.cast_sub (by omega), Nat.cast_add, hK', add_zero, Nat.cast_one, sub_eq_zero] at h0
      have htg : ((teich q K g.val : ℕ) : ZMod q) = g := by
        rw [← ZMod.natCast_mod, teich_modq q K _ hq hK, ZMod.natCast_mod, ZMod.natCast_zmod_val]
      rw [hn, Nat.cast_pow, htg] at h0
      exact hdvd (hg j h0)
    have h0 : (c - 1) * S = 0 := by
      rw [sub_mul, one_mul, ← hSc, sub_self]
    exact (hcu.mul_right_eq_zero).mp h0

end RingCSP.WFree
