module

public import RingCSP.Sparse2.LDefs
public import RingCSP.Sparse2.LRem
public import RingCSP.Sparse2.LCand

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree

theorem LIrr_iff (fl : List Bool) (h1 : 1 ≤ fl.length) :
    irrTest fl = true ↔ Irreducible (polyOf fl) := by
  have hm : (polyOf fl).Monic := LGfPoly_monic fl
  have hn : (polyOf fl).natDegree = fl.length := LGfPoly_natDegree fl
  have hp1 : polyOf fl ≠ 1 := by
    intro h
    rw [h, Polynomial.natDegree_one] at hn
    omega
  rw [hm.irreducible_iff_lt_natDegree_lt hp1]
  unfold irrTest
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h q hq hd hdvd
    rw [Finset.mem_Ioc, hn] at hd
    obtain ⟨hd0, hdn⟩ := hd
    obtain ⟨t, ht, hqt⟩ := LCand_monic q hq
    set k := q.natDegree with hkdef
    have hk2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hk3 : 2 ^ k * 2 ≤ 2 ^ (fl.length / 2 + 1) := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hs : 2 ^ k + t - 2 < 2 ^ (fl.length / 2 + 1) - 2 := by omega
    have hsv : divIdx (2 ^ k + t - 2) = candOf k t := by
      unfold divIdx candOf
      rw [show 2 ^ k + t - 2 + 2 = 2 ^ k + t by omega]
    have hlen : 1 ≤ (candOf k t).length := by
      rw [LCand_length k t ht]
      omega
    have hd' := h (2 ^ k + t - 2) hs
    rw [hsv] at hd'
    have hdvd' : polyOf (candOf k t) ∣ polyOf fl := by
      rw [hqt]
      exact hdvd
    have hdiv : divides (candOf k t) fl = true := (LRem_divides (candOf k t) fl hlen).mpr hdvd'
    simp [hdiv] at hd'
  · intro h s hs
    have hsz : Nat.size (s + 2) ≤ fl.length / 2 + 1 := Nat.size_le.mpr (by omega)
    have hlt : 1 < Nat.size (s + 2) := Nat.lt_size.mpr (by rw [pow_one]; omega)
    have hlen : (divIdx s).length = Nat.size (s + 2) - 1 := by
      unfold divIdx
      rw [List.length_dropLast, Nat.size_eq_bits_len]
    have hk1 : 1 ≤ (divIdx s).length := by omega
    have hkn : (divIdx s).length ≤ fl.length / 2 := by omega
    have hmon : (polyOf (divIdx s)).Monic := LGfPoly_monic _
    have hdeg : (polyOf (divIdx s)).natDegree ∈ Finset.Ioc 0 ((polyOf fl).natDegree / 2) := by
      rw [Finset.mem_Ioc, LGfPoly_natDegree, hn]
      exact ⟨by omega, hkn⟩
    cases hb : divides (divIdx s) fl with
    | false => simp
    | true =>
      exfalso
      have hdvd : polyOf (divIdx s) ∣ polyOf fl := (LRem_divides (divIdx s) fl hk1).mp hb
      exact h _ hmon hdeg hdvd

end RingCSP.Sparse2
