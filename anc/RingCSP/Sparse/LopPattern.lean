module

public import RingCSP.Sparse.LopES
public import RingCSP.Sparse.LopExpand

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {μ : ℕ}
  (b : Module.Basis (Fin μ) (ZMod 2) F)

theorem LopPattern_exists (N a : ℕ) (hF : 4 ^ a * N ≤ Fintype.card F) (T T' : Finset ℕ)
    (hT : T ⊆ Icc 1 N) (hTa : T.card ≤ 2 * a) (hT' : T' ⊆ T) :
    ∃ ξ η : F, lopG b N ξ η ∩ T = T' := by
  classical
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ZMod 2, ∀ v, τ v = if v ∈ T' then 1 else 0 :=
    ⟨fun v => if v ∈ T' then 1 else 0, fun v => rfl⟩
  have hq : (0 : ℤ) < (Fintype.card F : ℤ) := by exact_mod_cast Fintype.card_pos
  -- generic lower bound for a sum over the powerset of `T`, split at `∅`
  have key : ∀ g : Finset ℕ → ℤ, g ∅ = (Fintype.card F : ℤ) ^ 2 →
      (∀ S ∈ T.powerset.erase ∅, -((N : ℤ) * (Fintype.card F : ℤ)) ≤ g S) →
      0 < ∑ S ∈ T.powerset, g S := by
    intro g h0 hl
    rw [← Finset.add_sum_erase T.powerset g (Finset.empty_mem_powerset T), h0]
    have hlow := Finset.card_nsmul_le_sum (T.powerset.erase ∅) g
      (-((N : ℤ) * (Fintype.card F : ℤ))) hl
    rw [nsmul_eq_mul] at hlow
    have hm : ((T.powerset.erase ∅).card : ℤ) * (N : ℤ) < (Fintype.card F : ℤ) := by
      have hcard : (T.powerset.erase ∅).card + 1 = 2 ^ T.card := by
        rw [Finset.card_erase_add_one (Finset.empty_mem_powerset T), Finset.card_powerset]
      have hpow : 2 ^ T.card ≤ 4 ^ a := by
        calc 2 ^ T.card ≤ 2 ^ (2 * a) := Nat.pow_le_pow_right (by norm_num) hTa
          _ = 4 ^ a := by rw [pow_mul]; norm_num
      have hle : ((T.powerset.erase ∅).card + 1) * N ≤ Fintype.card F := by
        rw [hcard]; exact le_trans (Nat.mul_le_mul hpow (le_refl N)) hF
      have hle' : (T.powerset.erase ∅).card * N < Fintype.card F := by
        rcases Nat.eq_zero_or_pos N with hN | hN
        · rw [hN, mul_zero]; exact Fintype.card_pos
        · rw [add_mul, one_mul] at hle; linarith
      exact_mod_cast hle'
    nlinarith [mul_pos hq (sub_pos.mpr hm), hlow]
  -- the sum over `(ξ, η)` of the product is positive
  have hpos : 0 < ∑ ξ : F, ∑ η : F, ∏ v ∈ T, (1 + chi (τ v) * chi (ip b (ξ ^ v) η)) := by
    rw [LopExpand_sum b T τ]
    apply key (fun S => chi (∑ v ∈ S, τ v) *
      ∑ ξ : F, ∑ η : F, chi (∑ v ∈ S, ip b (ξ ^ v) η))
    · show chi (∑ v ∈ (∅ : Finset ℕ), τ v) *
        ∑ ξ : F, ∑ η : F, chi (∑ v ∈ (∅ : Finset ℕ), ip b (ξ ^ v) η) = (Fintype.card F : ℤ) ^ 2
      have hc0 : chi 0 = 1 := by simp [chi]
      have hE := LopES_empty b
      simp only [Finset.sum_empty] at hE ⊢
      rw [hc0] at hE ⊢
      rw [one_mul]
      exact hE
    · intro S hS
      have hne : S ≠ ∅ := Finset.ne_of_mem_erase hS
      have hST : S ⊆ T := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hS)
      have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      obtain ⟨h0, h1⟩ := LopES_bound b N S (hST.trans hT) hSne
      show -((N : ℤ) * (Fintype.card F : ℤ)) ≤
        chi (∑ v ∈ S, τ v) * ∑ ξ : F, ∑ η : F, chi (∑ v ∈ S, ip b (ξ ^ v) η)
      have hc : chi (∑ v ∈ S, τ v) = 1 ∨ chi (∑ v ∈ S, τ v) = -1 := by
        unfold chi; split_ifs <;> simp
      rcases hc with hc | hc <;> rw [hc] <;> linarith
  obtain ⟨ξ, η, hη⟩ : ∃ ξ : F, ∃ η : F, ∏ v ∈ T, (1 + chi (τ v) * chi (ip b (ξ ^ v) η)) ≠ 0 := by
    obtain ⟨ξ, _, hξ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos)
    obtain ⟨η, _, hη⟩ := Finset.exists_ne_zero_of_sum_ne_zero hξ
    exact ⟨ξ, η, hη⟩
  refine ⟨ξ, η, ?_⟩
  rw [LopExpand_prod b T τ ξ η] at hη
  have hall : ∀ v ∈ T, ip b (ξ ^ v) η = τ v := by
    by_contra hcon
    rw [if_neg hcon] at hη
    exact hη rfl
  have hτv : ∀ v ∈ T, (ip b (ξ ^ v) η = 1 ↔ v ∈ T') := by
    intro v hv
    rw [hall v hv, hτ v]
    by_cases h : v ∈ T' <;> simp [h]
  ext v
  simp only [lopG, Finset.mem_inter, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, h1⟩, hvT⟩
    exact (hτv v hvT).mp h1
  · intro hv
    have hvT : v ∈ T := hT' hv
    have h1 := (hτv v hvT).mpr hv
    have hIcc := hT hvT
    rw [Finset.mem_Icc] at hIcc
    exact ⟨⟨hIcc, h1⟩, hvT⟩

end RingCSP.Sparse
