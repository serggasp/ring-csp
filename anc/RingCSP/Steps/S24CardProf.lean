module

public import RingCSP.Steps.ProfDefs

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps

variable {n g ℓ : ℕ}

/-- Pairs `a < b` in `Fin k`: twice their number plus `k` is at most `k ^ 2`. -/
theorem S24_pair_card (k : ℕ) :
    2 * (univ.filter fun p : Fin k × Fin k => p.1 < p.2).card + k ≤ k ^ 2 := by
  classical
  have hP : (univ.filter fun p : Fin k × Fin k => p.1 < p.2) =
      (univ.offDiag).filter fun p : Fin k × Fin k => p.1 < p.2 := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_offDiag]
    exact ⟨fun h => ⟨ne_of_lt h, h⟩, fun h => h.2⟩
  have hO : (univ.offDiag : Finset (Fin k × Fin k)).card = k ^ 2 - k := by
    rw [offDiag_card, card_univ, Fintype.card_fin, sq]
  have hsplit := card_filter_add_card_filter_not (s := (univ.offDiag : Finset (Fin k × Fin k)))
    (fun p : Fin k × Fin k => p.1 < p.2)
  have hswap : (univ.filter fun p : Fin k × Fin k => p.1 < p.2).card ≤
      ((univ.offDiag : Finset (Fin k × Fin k)).filter fun p : Fin k × Fin k => ¬ p.1 < p.2).card := by
    apply card_le_card_of_injOn Prod.swap
    · intro p hp
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hp
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_offDiag, mem_univ, true_and, Prod.fst_swap,
        Prod.snd_swap, not_lt]
      exact ⟨ne_of_gt hp, le_of_lt hp⟩
    · exact Prod.swap_injective.injOn
  have hk : k ≤ k ^ 2 := by
    rw [sq]
    exact Nat.le_mul_self k
  rw [← hP] at hsplit
  rw [hO] at hsplit
  omega

open Classical in
theorem card_profSym_le (Φ : Finset (Clause n)) (D : Fin ℓ → Finset (Clause n)) :
    (univ.filter fun μ : Prof g (Mbound Φ D) => ProfSym μ).card ≤
      (Φ.card + 1 + ∑ j, (D j).card) ^ (g ^ 2 + g) := by
  have hpos : 0 < Mbound Φ D + 1 := Nat.succ_pos _
  have hinj : Set.InjOn
      (fun μ : Prof g (Mbound Φ D) =>
        ((μ.1, fun p : {p : Fin g × Fin g // p.1 < p.2} => μ.2 p.1.1 p.1.2) :
          (Fin g → Fin 2 → Fin (Mbound Φ D + 1)) ×
            ({p : Fin g × Fin g // p.1 < p.2} → Fin 2 → Fin (Mbound Φ D + 1))))
      ↑(univ.filter fun μ : Prof g (Mbound Φ D) => ProfSym μ) := by
    rintro ⟨A, B⟩ hμ ⟨A', B'⟩ hμ' h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hμ hμ'
    obtain ⟨hs1, hs2⟩ := hμ
    obtain ⟨hs1', hs2'⟩ := hμ'
    dsimp only at hs1 hs2 hs1' hs2'
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    have hB : B = B' := by
      funext a b κ
      by_cases hab : a < b
      · exact congrFun (congrFun h2 ⟨(a, b), hab⟩) κ
      · by_cases hba : b < a
        · rw [hs1 a b κ, hs1' a b κ]
          exact congrFun (congrFun h2 ⟨(b, a), hba⟩) κ
        · obtain rfl : a = b := le_antisymm (not_lt.mp hba) (not_lt.mp hab)
          exact Fin.ext (by rw [hs2 a κ, hs2' a κ])
    rw [hB]
  have hcard := Finset.card_le_card_of_injOn _
    (t := (univ : Finset ((Fin g → Fin 2 → Fin (Mbound Φ D + 1)) ×
      ({p : Fin g × Fin g // p.1 < p.2} → Fin 2 → Fin (Mbound Φ D + 1)))))
    (fun _ _ => by simp) hinj
  rw [Finset.card_univ] at hcard
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype] at hcard
  have hM : Φ.card + 1 + ∑ j, (D j).card = Mbound Φ D + 1 := by
    simp only [Mbound]
    omega
  have key : ((Mbound Φ D + 1) ^ 2) ^ g * ((Mbound Φ D + 1) ^ 2) ^
      (univ.filter fun p : Fin g × Fin g => p.1 < p.2).card =
      (Mbound Φ D + 1) ^ (2 * g + 2 * (univ.filter fun p : Fin g × Fin g => p.1 < p.2).card) := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
  have hpair := S24_pair_card g
  rw [hM]
  calc _ ≤ _ := hcard
    _ = _ := key
    _ ≤ (Mbound Φ D + 1) ^ (g ^ 2 + g) :=
        Nat.pow_le_pow_right hpos (by omega)

end RingCSP.Steps
