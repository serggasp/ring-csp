module

public import RingCSP.Value.VDefs

@[expose] public section

namespace RingCSP.Value

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Unif RingCSP.Rcsp Groundwork

/-- **V07.** The partition function of `2^{K f}` is the cast of `gZ`. -/
theorem partitionFn_pow (S : Shape) (K Q : ℕ) (f : Fns S ℕ) :
    partitionFn S (ZMod Q) (fun c y => (2 : ZMod Q) ^ (K * f c y)) = ((gZ S K f : ℕ) : ZMod Q) := by
  unfold partitionFn gZ
  push_cast
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]

/-- **V07.** `2^{KV}` exceeds the number of full assignments. -/
theorem card_full_lt (S : Shape) : Fintype.card S.FullAssign < 2 ^ KV (sdata S) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  have hKV : KV (sdata S) = (∑ x : Fin S.n, Nat.size (S.dom x)) + 1 := by
    simp [KV, sdata, List.map_ofFn, List.sum_ofFn]
  rw [hKV, pow_succ]
  calc ∏ x, S.dom x ≤ ∏ x : Fin S.n, 2 ^ Nat.size (S.dom x) :=
        Finset.prod_le_prod fun x _ => (Nat.lt_size_self _).le
    _ = 2 ^ (∑ x : Fin S.n, Nat.size (S.dom x)) := Finset.prod_pow_eq_pow_sum _ _ _
    _ < 2 ^ (∑ x : Fin S.n, Nat.size (S.dom x)) * 2 := by
        have := Nat.one_le_two_pow (n := ∑ x : Fin S.n, Nat.size (S.dom x)); omega

/-- **V07.** No overflow. -/
theorem gZ_lt (S : Shape) (K B : ℕ) (f : Fns S ℕ) (hK : Fintype.card S.FullAssign < 2 ^ K)
    (hB : ∀ c y, f c y ≤ B) : gZ S K f < 2 ^ (K * (S.m * B + 1)) := by
  unfold gZ
  have hle : ∀ φ ∈ (Finset.univ : Finset S.FullAssign),
      2 ^ (K * ∑ c, f c (fun x => φ x)) ≤ 2 ^ (K * (S.m * B)) := by
    intro φ _
    apply Nat.pow_le_pow_right (by norm_num)
    apply Nat.mul_le_mul_left
    calc ∑ c, f c (fun x => φ x) ≤ ∑ _c : Fin S.m, B := Finset.sum_le_sum fun c _ => hB _ _
      _ = S.m * B := by simp
  calc _ ≤ Finset.univ.card • 2 ^ (K * (S.m * B)) := Finset.sum_le_card_nsmul _ _ _ hle
    _ = Fintype.card S.FullAssign * 2 ^ (K * (S.m * B)) := by simp
    _ < 2 ^ K * 2 ^ (K * (S.m * B)) :=
        Nat.mul_lt_mul_of_pos_right hK (by positivity)
    _ = 2 ^ (K * (S.m * B + 1)) := by rw [← pow_add]; ring_nf

/-- **V07.** The decision. -/
theorem gZ_ge_iff (S : Shape) (K h' : ℕ) (f : Fns S ℕ) (hK : Fintype.card S.FullAssign < 2 ^ K) :
    2 ^ (K * h') ≤ gZ S K f ↔ ∃ φ : S.FullAssign, h' ≤ ∑ c, f c (fun x => φ x) := by
  constructor
  · intro hge
    by_contra hno
    simp only [not_exists, not_le] at hno
    unfold gZ at hge
    rcases Nat.eq_zero_or_pos h' with h0 | hpos
    · subst h0
      have hne : Nonempty S.FullAssign := ⟨fun x => ⟨0, S.dom_pos x⟩⟩
      obtain ⟨φ⟩ := hne
      exact absurd (hno φ) (by omega)
    have hle : ∀ φ ∈ (Finset.univ : Finset S.FullAssign),
        2 ^ (K * ∑ c, f c (fun x => φ x)) ≤ 2 ^ (K * (h' - 1)) := by
      intro φ _
      apply Nat.pow_le_pow_right (by norm_num)
      apply Nat.mul_le_mul_left
      have := hno φ; omega
    have : (∑ φ : S.FullAssign, 2 ^ (K * ∑ c, f c (fun x => φ x))) < 2 ^ (K * h') :=
      calc _ ≤ Finset.univ.card • 2 ^ (K * (h' - 1)) := Finset.sum_le_card_nsmul _ _ _ hle
        _ = Fintype.card S.FullAssign * 2 ^ (K * (h' - 1)) := by simp
        _ < 2 ^ K * 2 ^ (K * (h' - 1)) :=
            Nat.mul_lt_mul_of_pos_right hK (by positivity)
        _ = 2 ^ (K * h') := by
            rw [← pow_add]; congr 1
            obtain ⟨k, rfl⟩ : ∃ k, h' = k + 1 := ⟨h' - 1, by omega⟩
            simp [Nat.mul_succ]; ring
    omega
  · rintro ⟨φ, hφ⟩
    unfold gZ
    calc 2 ^ (K * h') ≤ 2 ^ (K * ∑ c, f c (fun x => φ x)) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hφ)
      _ ≤ _ := Finset.single_le_sum (f := fun φ : S.FullAssign =>
            2 ^ (K * ∑ c, f c (fun x => φ x))) (fun _ _ => Nat.zero_le _) (Finset.mem_univ φ)

end RingCSP.Value
