module

public import RingCSP.Sparse3.CListRuns
public import RingCSP.Sparse3.CQPolyT
public import RingCSP.Sparse3.CArith
public import RingCSP.Sparse3.CHeavy

@[expose] public section

namespace RingCSP.Sparse3

theorem CFinal_main : RingCSPSpecSparsify2.PropContainersListing := by
  obtain ⟨c, hc⟩ := CListRuns_main
  refine ⟨contListQ, 4 * c + 5, CQPolyT_main, fun u ℓ dn dd 𝒮 hℓ hdd hdn hsub hdown hcard => ?_⟩
  have hH := CHeavy_spec u ℓ dn dd 𝒮 hℓ hdd hdn hsub hdown hcard
  refine ⟨contSpecL u ℓ dn dd 𝒮, hH.1, hH.2.1, hH.2.2, fun i => ?_⟩
  obtain ⟨T, S, hrun, hT, hS⟩ := hc u ℓ dn dd i 𝒮 hℓ hdd hdn hsub hdown
  obtain ⟨own, L, hr, hle⟩ :=
    QueryMachines.stQueriesLe _ _ _ _ _ _ _ _ _ _ ((QueryMachines.stClose _ _ _ _ _ _ _ _ _ _).1 hrun)
  have hddR : (0 : ℝ) < dd := by exact_mod_cast (show 0 < dd by omega)
  have hd1 : (1 : ℝ) ≤ (dn : ℝ) / dd := (one_le_div hddR).2 (by exact_mod_cast hdn)
  have hx : (1 : ℝ) ≤ ((dn : ℝ) / dd) ^ ℓ := one_le_pow₀ hd1
  have hA := CArith_main _ (((dn : ℝ) / dd) ^ ℓ) hx hcard
  rw [← CArith_pow ((dn : ℝ) / dd) ℓ] at hA
  have hN : ((𝒮.filter fun S => S.card ≤ ℓ).card + 1) ^ 2 ≤
      4 * ⌈((dn : ℝ) / dd) ^ (2 * ℓ)⌉₊ := by
    exact_mod_cast hA
  have hG : c * ((𝒮.filter fun S => S.card ≤ ℓ).card + 1) ^ 2 * (u + 2) ^ 4 ≤
      (4 * c + 5) * ⌈((dn : ℝ) / dd) ^ (2 * ℓ)⌉₊ * (u + 2) ^ (4 * c + 5) := by
    have h1 : c * ((𝒮.filter fun S => S.card ≤ ℓ).card + 1) ^ 2 * (u + 2) ^ 4 ≤
        c * (4 * ⌈((dn : ℝ) / dd) ^ (2 * ℓ)⌉₊) * (u + 2) ^ (4 * c + 5) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left c hN)
        (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : c * (4 * ⌈((dn : ℝ) / dd) ^ (2 * ℓ)⌉₊) ≤
        (4 * c + 5) * ⌈((dn : ℝ) / dd) ^ (2 * ℓ)⌉₊ := by
      rw [show c * (4 * ⌈((dn : ℝ) / dd) ^ (2 * ℓ)⌉₊) = (4 * c) * ⌈((dn : ℝ) / dd) ^ (2 * ℓ)⌉₊ by
        ring, show (4 * c + 5) * ⌈((dn : ℝ) / dd) ^ (2 * ℓ)⌉₊ =
          (4 * c) * ⌈((dn : ℝ) / dd) ^ (2 * ℓ)⌉₊ + 5 * ⌈((dn : ℝ) / dd) ^ (2 * ℓ)⌉₊ by ring]
      exact Nat.le_add_right _ _
    exact h1.trans (Nat.mul_le_mul_right _ h2)
  have hfin : own + L.length ≤
      (4 * c + 5) * ⌈((dn : ℝ) / dd) ^ (2 * ℓ)⌉₊ * (u + 2) ^ (4 * c + 5) :=
    (hle.trans hT).trans hG
  refine ⟨own, S, L, hr, ?_, ?_⟩
  · exact_mod_cast hfin
  · have hW : (u + Groundwork.size ℓ + Groundwork.size dn + Groundwork.size dd +
        Groundwork.size i + 2) ^ 5 ≤
        (u + Groundwork.size ℓ + Groundwork.size dn + Groundwork.size dd +
        Groundwork.size i + 2) ^ (4 * c + 5) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    calc S ≤ c * (u + Groundwork.size ℓ + Groundwork.size dn + Groundwork.size dd +
        Groundwork.size i + 2) ^ 5 := hS
      _ ≤ (4 * c + 5) * (u + Groundwork.size ℓ + Groundwork.size dn + Groundwork.size dd +
        Groundwork.size i + 2) ^ (4 * c + 5) := Nat.mul_le_mul (by omega) hW

end RingCSP.Sparse3
