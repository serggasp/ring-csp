module

public import RingCSP.OS.Rep

@[expose] public section

namespace RingCSP.OS

open RingCSPSpecOaiSparsify

theorem Size_flat2 : ∀ l : List Bool,
    (l.flatMap fun b => [true, b]).length = 2 * l.length
  | [] => rfl
  | b :: l => by
    rw [List.flatMap_cons, List.length_append, Size_flat2 l]
    simp only [List.length_cons, List.length_nil]
    omega

theorem Size_encNat_length (x : ℕ) :
    (RingCSPSpecUniform.encNat x).length = 2 * Nat.size x + 1 := by
  unfold RingCSPSpecUniform.encNat
  rw [List.length_append, Size_flat2, Nat.size_eq_bits_len]
  simp

theorem Size_encNat_le (x : ℕ) : (RingCSPSpecUniform.encNat x).length ≤ 2 * x + 1 := by
  rw [Size_encNat_length]
  have : Nat.size x ≤ x := Nat.size_le.2 Nat.lt_two_pow_self
  omega

theorem Size_encNats_le (l : List ℕ) (X : ℕ) (hl : ∀ x ∈ l, x ≤ X) :
    (RingCSPSpecUniform.encNats l).length ≤ l.length * (2 * X + 1) := by
  unfold RingCSPSpecUniform.encNats
  rw [List.length_flatMap]
  have h := List.sum_le_length_nsmul
    (List.map (fun a => (RingCSPSpecUniform.encNat a).length) l) (2 * X + 1) (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      have := hl x hx
      have := Size_encNat_le x
      omega)
  simpa [List.length_map, smul_eq_mul] using h

theorem Size_flat_len (k : ℕ) : ∀ G : CNF, IsK k G →
    ((G.map fun C => C.length :: C.map litNat).flatten).length ≤ G.length * (k + 1)
  | [], _ => by simp
  | C :: G, h => by
    have hC : C.length ≤ k := h C (by simp)
    have ih := Size_flat_len k G (fun D hD => h D (by simp [hD]))
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      List.length_map]
    have e : (G.length + 1) * (k + 1) = G.length * (k + 1) + (k + 1) := by ring
    omega

theorem Size_cnfNats_length (n : ℕ) (G : CNF) (k : ℕ) (hk : IsK k G) :
    (cnfNats n G).length ≤ 2 + G.length * (k + 1) := by
  unfold cnfNats
  simp only [List.length_append, List.length_cons, List.length_nil]
  have := Size_flat_len k G hk
  omega

theorem Size_cnfNats_le (n : ℕ) (G : CNF) (k : ℕ) (hn : OnVars n G) (hk : IsK k G) :
    ∀ x ∈ cnfNats n G, x ≤ 2 * n + G.length + k := by
  intro x hx
  unfold cnfNats at hx
  rcases List.mem_append.1 hx with hx | hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  · obtain ⟨L, hL, hxL⟩ := List.mem_flatten.1 hx
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hL
    rcases List.mem_cons.1 hxL with rfl | hxL'
    · have := hk C hC
      omega
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hxL'
      have := hn C hC l hl
      unfold litNat
      split <;> omega

theorem Size_card_le (n k : ℕ) (G : CNF) (hG : NormalL G) (hn : OnVars n G) (hk : IsK k G) :
    G.length ≤ (k + 1) * (2 * n + 1) ^ k := by
  rw [← card_rep G hG]
  set S : Finset Lit := Finset.range n ×ˢ (Finset.univ : Finset Bool) with hSdef
  have hS : S.card = n * 2 := by
    simp [hSdef, Finset.card_product]
  have hsub : rep G ⊆ (Finset.range (k + 1)).biUnion fun j => S.powersetCard j := by
    intro D hD
    have hD' : ∀ l ∈ D, l.1 < n := (onVars_rep n G).1 hn D hD
    have hK : D.card ≤ k := (isK_rep k G hG.1).1 hk D hD
    rw [Finset.mem_biUnion]
    refine ⟨D.card, Finset.mem_range.2 (by omega), Finset.mem_powersetCard.2 ⟨?_, rfl⟩⟩
    intro l hl
    simp only [hSdef, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
    exact hD' l hl
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ a ∈ Finset.range (k + 1), (S.powersetCard a).card
      = ∑ a ∈ Finset.range (k + 1), S.card.choose a := by
        simp only [Finset.card_powersetCard]
    _ ≤ ∑ a ∈ Finset.range (k + 1), (2 * n + 1) ^ k := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hS1 : S.card ≤ 2 * n + 1 := by rw [hS]; omega
        have hj' : j ≤ k := by have := Finset.mem_range.1 hj; omega
        exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left hS1 j).trans
          (Nat.pow_le_pow_right (by omega) hj'))
    _ = (k + 1) * (2 * n + 1) ^ k := by simp

theorem Size_nat (k n : ℕ) (G : CNF) (hG : NormalL G) (hn : OnVars n G) (hk : IsK k G) :
    (RingCSPSpecUniform.encNats (cnfNats n G)).length ≤
      ((2 + (k + 1) * 2 ^ k * (k + 1)) * (4 + 2 * ((k + 1) * 2 ^ k) + 2 * k + 1)) *
        (n + 1) ^ (2 * k + 1) := by
  set A := (k + 1) * 2 ^ k with hA
  set g := G.length with hg
  set M := (n + 1) ^ k with hM
  set N := (n + 1) ^ (k + 1) with hN
  have hm1 : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
  have hN1 : 1 ≤ N := Nat.one_le_pow _ _ (by omega)
  have hMN : M * N = (n + 1) ^ (2 * k + 1) := by
    rw [hM, hN, ← pow_add]
    congr 1
    ring
  have h2 : (2 * n + 1) ^ k ≤ 2 ^ k * M := by
    rw [hM, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by omega) k
  have hP : g ≤ A * M := by
    have := Size_card_le n k G hG hn hk
    calc g ≤ (k + 1) * (2 * n + 1) ^ k := this
      _ ≤ (k + 1) * (2 ^ k * M) := Nat.mul_le_mul_left _ h2
      _ = A * M := by rw [hA]; ring
  have hMN' : M ≤ N := Nat.pow_le_pow_right (by omega) (by omega)
  have hnN : n + 1 ≤ N := Nat.le_self_pow (by omega) (n + 1)
  have hlen : (cnfNats n G).length ≤ 2 + g * (k + 1) := Size_cnfNats_length n G k hk
  have hel := Size_encNats_le (cnfNats n G) (2 * n + g + k) (Size_cnfNats_le n G k hn hk)
  have F1 : 2 + g * (k + 1) ≤ (2 + A * (k + 1)) * M := by
    have := Nat.mul_le_mul_right (k + 1) hP
    nlinarith
  have F2 : 2 * (2 * n + g + k) + 1 ≤ (4 + 2 * A + 2 * k + 1) * N := by
    have h3 := Nat.mul_le_mul_left A hMN'
    have h4 := Nat.mul_le_mul_left (2 * k + 1) hN1
    nlinarith
  calc (RingCSPSpecUniform.encNats (cnfNats n G)).length
      ≤ (cnfNats n G).length * (2 * (2 * n + g + k) + 1) := hel
    _ ≤ (2 + g * (k + 1)) * (2 * (2 * n + g + k) + 1) := Nat.mul_le_mul_right _ hlen
    _ ≤ ((2 + A * (k + 1)) * M) * ((4 + 2 * A + 2 * k + 1) * N) := Nat.mul_le_mul F1 F2
    _ = ((2 + A * (k + 1)) * (4 + 2 * A + 2 * k + 1)) * (M * N) := by ring
    _ = ((2 + A * (k + 1)) * (4 + 2 * A + 2 * k + 1)) * (n + 1) ^ (2 * k + 1) := by
      rw [hMN]

theorem node_size (k : ℕ) : ∃ c e : ℕ, ∀ (n : ℕ) (G : CNF), NormalL G → OnVars n G → IsK k G →
    ((RingCSPSpecUniform.encNats (cnfNats n G)).length : ℝ) ≤ polyR c e n := by
  refine ⟨(2 + (k + 1) * 2 ^ k * (k + 1)) * (4 + 2 * ((k + 1) * 2 ^ k) + 2 * k + 1),
    2 * k + 1, ?_⟩
  intro n G hG hn hk
  have h' := (Nat.cast_le (α := ℝ)).2 (Size_nat k n G hG hn hk)
  unfold polyR
  push_cast at h' ⊢
  exact h'

end RingCSP.OS
