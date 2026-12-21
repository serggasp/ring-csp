module

public import RingCSP.Sparse.LopCover
public import RingCSP.Sparse.LopLen

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

theorem lem_lopsided : LemLopsided := by
  classical
  intro N a c hN ha hac
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℕ, μ = Nat.clog 2 N + 2 * a := ⟨_, rfl⟩
  have hμ : μ ≠ 0 := by omega
  let _ : Fintype (GaloisField 2 μ) := Fintype.ofFinite (GaloisField 2 μ)
  have hcard : Fintype.card (GaloisField 2 μ) = 2 ^ μ := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 μ hμ
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 μ) = μ := GaloisField.finrank 2 hμ
  let b : Module.Basis (Fin μ) (ZMod 2) (GaloisField 2 μ) :=
    Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 μ) hfin
  have hpow : 2 ^ μ = 2 ^ Nat.clog 2 N * 4 ^ a := by
    rw [hμdef, pow_add, pow_mul]
    norm_num
  have hN1 : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by norm_num) N
  have hup : 2 ^ Nat.clog 2 N ≤ 2 * N := by
    rcases Nat.lt_or_ge N 2 with h | h
    · have hN1' : N = 1 := by omega
      subst hN1'
      simp
    · have h1 := Nat.pow_pred_clog_lt_self 2 (x := N) (by omega)
      rcases Nat.lt_or_ge (Nat.clog 2 N) 1 with h0 | h0
      · rw [show Nat.clog 2 N = 0 by omega]
        simp
        omega
      · obtain ⟨k, hk⟩ : ∃ k, Nat.clog 2 N = k + 1 := ⟨Nat.clog 2 N - 1, by omega⟩
        rw [hk] at h1 ⊢
        simp only [Nat.pred_succ] at h1
        rw [pow_succ]
        omega
  have hF : 4 ^ a * N ≤ Fintype.card (GaloisField 2 μ) := by
    rw [hcard, hpow]
    nlinarith [hN1, Nat.zero_le (4 ^ a)]
  have hF' : Fintype.card (GaloisField 2 μ) ≤ 2 * N * 4 ^ a := by
    rw [hcard, hpow]
    nlinarith [hup, Nat.zero_le (4 ^ a)]
  have hF2 : (Fintype.card (GaloisField 2 μ) : ℝ) ≤ 2 * (N : ℝ) * 4 ^ a := by
    exact_mod_cast hF'
  refine ⟨(lopFam b N a c).toList, ?_, ?_, ?_⟩
  · intro g hg
    rw [Finset.mem_toList, lopFam, Finset.mem_image] at hg
    obtain ⟨x, _, rfl⟩ := hg
    exact Finset.inter_subset_left.trans (Finset.filter_subset _ _)
  · rw [Finset.length_toList]
    exact LopLen_le b N a c hN ha hac hF2
  · exact LopCover_lopsided b N a c hN ha hac hF

end RingCSP.Sparse
