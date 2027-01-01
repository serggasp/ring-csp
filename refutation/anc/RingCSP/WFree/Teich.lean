module

public import RingCSP.WFree.PowMod

@[expose] public section

namespace RingCSP.WFree

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Unif RingCSP.UnifSeg RingCSP.Cont RingCSP.ContSp
  RingCSP.Value

/-- **N2.** `T(x)` is a residue modulo `q^K`. -/
theorem teich_lt (q K x : ℕ) (hq : 2 ≤ q) : teich q K x < q ^ K := by
  unfold teich
  rw [powMod_eq]
  exact Nat.mod_lt _ (pow_pos (by omega) _)

/-- **N2.** `T(x) ≡ x (mod q)`. -/
theorem teich_modq (q K x : ℕ) (hq : q.Prime) (hK : 1 ≤ K) : teich q K x % q = x % q := by
  have : Fact q.Prime := ⟨hq⟩
  have key : ∀ j : ℕ, ((x : ZMod q)) ^ (q ^ j) = (x : ZMod q) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc (x : ZMod q) ^ (q ^ (j + 1)) = ((x : ZMod q) ^ (q ^ j)) ^ q := by
            rw [← pow_mul, pow_succ]
        _ = (x : ZMod q) ^ q := by rw [ih]
        _ = (x : ZMod q) := ZMod.pow_card _
  have h1 : teich q K x ≡ x ^ (q ^ (K - 1)) [MOD q] := by
    unfold teich
    rw [powMod_eq]
    exact Nat.ModEq.of_dvd (dvd_pow_self q (by omega)) (Nat.mod_modEq _ _)
  have h2 : x ^ (q ^ (K - 1)) ≡ x [MOD q] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact key _)
  exact h1.trans h2

/-- **N2.** `T(x)^{q−1} = 1` in `ℤ/q^K` for `x` prime to `q`. -/
theorem teich_pow_qm1 (q K x : ℕ) (hq : q.Prime) (hK : 1 ≤ K) (hx : ¬ q ∣ x) :
    ((teich q K x : ℕ) : ZMod (q ^ K)) ^ (q - 1) = 1 := by
  have hcop : Nat.Coprime x (q ^ K) :=
    Nat.Coprime.pow_right K (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hq).mpr hx))
  have htot : ((x ^ (q ^ K).totient : ℕ) : ZMod (q ^ K)) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hcop)
    simpa using this
  have htot' : ((x : ZMod (q ^ K))) ^ (q ^ K).totient = 1 := by
    rw [← Nat.cast_pow]; exact htot
  unfold teich
  rw [powMod_eq, ZMod.natCast_mod, Nat.cast_pow, ← pow_mul, ← Nat.totient_prime_pow hq (by omega : 0 < K)]
  exact htot'

/-- **N2.** `T` is multiplicative in `ℤ/q^K`. -/
theorem teich_mul (q K x y : ℕ) (hq : q.Prime) (hK : 1 ≤ K) :
    ((teich q K (x * y) : ℕ) : ZMod (q ^ K)) = (teich q K x : ZMod (q ^ K)) * (teich q K y : ZMod (q ^ K)) := by
  unfold teich
  rw [powMod_eq, powMod_eq, powMod_eq, ZMod.natCast_mod, ZMod.natCast_mod, ZMod.natCast_mod,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_mul, mul_pow]

/-- **N2.** `T(x)` depends only on `x mod q`. -/
theorem teich_mod (q K x : ℕ) (hq : q.Prime) (hK : 1 ≤ K) :
    ((teich q K (x % q) : ℕ) : ZMod (q ^ K)) = (teich q K x : ZMod (q ^ K)) := by
  have hmod : x % q ≡ x [MOD q] := Nat.mod_modEq x q
  have hd : (q : ℤ) ∣ (x : ℤ) - ((x % q : ℕ) : ℤ) := Nat.modEq_iff_dvd.mp hmod
  have hpow := dvd_sub_pow_of_dvd_sub hd (K - 1)
  rw [Nat.sub_add_cancel hK] at hpow
  have h3 : ((q ^ K : ℕ) : ℤ) ∣ ((x ^ (q ^ (K - 1)) : ℕ) : ℤ) - (((x % q) ^ (q ^ (K - 1)) : ℕ) : ℤ) := by
    push_cast
    exact hpow
  have hM : (x % q) ^ (q ^ (K - 1)) ≡ x ^ (q ^ (K - 1)) [MOD q ^ K] := Nat.modEq_iff_dvd.mpr h3
  unfold teich
  rw [powMod_eq, powMod_eq, ZMod.natCast_mod, ZMod.natCast_mod]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hM

/-- **N2.** `invQm1 q K` is the inverse of `q − 1` modulo `q^K`. -/
theorem invQm1_spec (q K : ℕ) (hq : 2 ≤ q) (hK : 1 ≤ K) :
    ((invQm1 q K : ℕ) : ZMod (q ^ K)) * ((q - 1 : ℕ) : ZMod (q ^ K)) = 1 := by
  have hqK : 1 ≤ q ^ K := Nat.one_le_pow _ _ (by omega)
  obtain ⟨S, hS⟩ : ∃ S, S = (q ^ K - 1) / (q - 1) := ⟨_, rfl⟩
  have hdvd : (q - 1) ∣ q ^ K - 1 := by
    simpa using Nat.sub_dvd_pow_sub_pow q 1 K
  have hSmul : S * (q - 1) = q ^ K - 1 := by
    rw [hS]; exact Nat.div_mul_cancel hdvd
  have hle : S ≤ S * (q - 1) := Nat.le_mul_of_pos_right S (by omega)
  have hS_le : S ≤ q ^ K := by omega
  have hinv : invQm1 q K = q ^ K - S := by
    unfold invQm1; rw [hS]
  rw [hinv, Nat.cast_sub hS_le, ZMod.natCast_self, zero_sub]
  have h2 : ((S * (q - 1) : ℕ) : ZMod (q ^ K)) = -1 := by
    rw [hSmul, Nat.cast_sub hqK, ZMod.natCast_self]
    simp
  rw [Nat.cast_mul] at h2
  linear_combination (-1 : ZMod (q ^ K)) * h2

end RingCSP.WFree
