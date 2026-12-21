module

public import RingCSP.Chrom.ChDefs

@[expose] public section

namespace RingCSP.Chrom

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSPSpecChrom RingCSP.Value RingCSP.Unif Groundwork

private theorem ColSize_encNat_len (k : ℕ) : (encNat k).length = 2 * Nat.size k + 1 := by
  simp [encNat, Nat.size_eq_bits_len, List.length_flatMap]
  ring

private theorem ColSize_size_le (k : ℕ) : Nat.size k ≤ k :=
  Nat.size_le.mpr Nat.lt_two_pow_self

private theorem ColSize_encNats_len (l : List ℕ) (B : ℕ) (hB : ∀ k ∈ l, k ≤ B) :
    (encNats l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp [encNats]
  | cons a l ih =>
    have ha : a ≤ B := hB a (by simp)
    have ih' := ih (fun k hk => hB k (by simp [hk]))
    have hea : (encNat a).length ≤ 2 * B + 1 := by
      rw [ColSize_encNat_len]
      have := ColSize_size_le a
      omega
    have hsplit : encNats (a :: l) = encNat a ++ encNats l := by
      simp [encNats]
    rw [hsplit, List.length_append, List.length_cons]
    nlinarith

/-- **H06.** -/
theorem colWord_length (g : CG) (hg : CGOK g) (hn : g.1 ≤ 2 * g.2.length) (q : ℕ)
    (hq : q ≤ g.2.length + 2) : (vInput g.2.length (colInst g q)).length + 1 ≤ (g.2.length + 2) ^ 8 := by
  set m := g.2.length with hm
  set L := m :: (colInst g q).nats with hL
  have hmem : ∀ k ∈ L, k ≤ 2 * m + 2 := by
    intro k hk
    simp [hL, VInst.nats, colInst, neqTab] at hk
    rcases hk with rfl | rfl | ⟨-, rfl⟩ | h | ⟨a, b, hab, h | h | h | ⟨i, hi, h⟩⟩
    · omega
    · omega
    · omega
    · omega
    · have h1 : a < g.1 := (hg _ hab).1
      have h2 : b < g.1 := (hg _ hab).2.1
      omega
    · have h1 : a < g.1 := (hg _ hab).1
      omega
    · have h2 : b < g.1 := (hg _ hab).2.1
      omega
    · split_ifs at h <;> omega
  have hLlen : L.length = 3 + g.1 + m * (3 + q * q) := by
    have hc : ∀ E : List (ℕ × ℕ),
        (List.map List.length (List.map (fun c : VConstr => c.scope.length :: c.scope ++ c.cost)
          (E.map fun e : ℕ × ℕ => (⟨[e.1, e.2],
            List.map (fun i => if i % q = i / q then 0 else 1) (List.range (q * q))⟩ : VConstr)))).sum
          = E.length * (q * q + 3) := by
      intro E
      induction E with
      | nil => simp
      | cons a E ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons,
          List.length_append, List.length_map, List.length_range, List.length_nil]; ring
    simp only [hL, VInst.nats, colInst, neqTab, List.length_cons, List.length_append,
      List.length_replicate, List.length_flatten, List.length_map]
    rw [hc g.2, ← hm]
    simp only [List.length_nil]
    ring
  have henc := ColSize_encNats_len L (2 * m + 2) hmem
  have hv : vInput m (colInst g q) = encNats L := rfl
  rw [hv]
  have hq2 : q * q ≤ (m + 2) * (m + 2) := Nat.mul_le_mul hq hq
  have hLb : L.length ≤ 3 + 2 * m + m * (3 + (m + 2) * (m + 2)) := by
    rw [hLlen]
    have := Nat.mul_le_mul_left m (show 3 + q * q ≤ 3 + (m + 2) * (m + 2) by omega)
    omega
  have hmul : L.length * (2 * (2 * m + 2) + 1) ≤
      (3 + 2 * m + m * (3 + (m + 2) * (m + 2))) * (2 * (2 * m + 2) + 1) :=
    Nat.mul_le_mul_right _ hLb
  have key : (3 + 2 * m + m * (3 + (m + 2) * (m + 2))) * (2 * (2 * m + 2) + 1) + 1 ≤ (m + 2) ^ 8 := by
    ring_nf
    nlinarith [Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 5),
      Nat.zero_le (m ^ 6), Nat.zero_le (m ^ 7), Nat.zero_le m]
  omega

/-- `q₀ m ≤ m + 2`. -/
theorem q0_le (m : ℕ) : q0 m ≤ m + 2 := by
  unfold q0
  have h1 : Nat.log 2 (4 + m) < (m + 2) ^ 2 := by
    apply Nat.log_lt_of_lt_pow
    · omega
    · have := Nat.lt_two_pow_self (n := (m + 2) ^ 2)
      have h2 : 4 + m ≤ (m + 2) ^ 2 := by nlinarith
      omega
  have h3 : Nat.sqrt (Nat.log 2 (4 + m)) < m + 2 := Nat.sqrt_lt'.mpr h1
  omega

end RingCSP.Chrom
