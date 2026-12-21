module

public import RingCSP.UnifSeg.SegDefs
public import RingCSP.Alg.MixedRadix

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg RingCSP.Unif

private theorem SegLabels_digit_eq (d : ℕ → ℕ) (s t L : ℕ) (ht : t < s) :
    L / (∏ i ∈ Finset.range t, d i) % d t = L % (∏ i ∈ Finset.range s, d i) / (∏ i ∈ Finset.range t, d i) % d t := by
  rw [← Finset.prod_range_mul_prod_Ico d ht.le, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (Finset.dvd_prod_of_mem d (by simp; omega))]

private theorem SegLabels_gen {R : Type} [CommRing R] (s : ℕ) (d : ℕ → ℕ) (F : ℕ → ℕ → R) :
    ∏ t ∈ Finset.range s, ∑ ℓ ∈ Finset.range (d t), F t ℓ =
      ∑ L ∈ Finset.range (∏ t ∈ Finset.range s, d t),
        ∏ t ∈ Finset.range s, F t (L / (∏ i ∈ Finset.range t, d i) % d t) := by
  induction s with
  | zero => simp
  | succ s ih =>
    set P := ∏ t ∈ Finset.range s, d t with hP
    rw [Finset.prod_range_succ, ih, Finset.sum_mul_sum, ← Finset.sum_product']
    rcases Nat.eq_zero_or_pos P with h0 | hpos
    · rw [Finset.prod_range_succ, ← hP, h0]; simp
    rw [Finset.prod_range_succ, ← hP]
    refine Finset.sum_nbij' (fun p => p.1 + P * p.2) (fun L => (L % P, L / P)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
      obtain ⟨h1, h2⟩ := hp
      calc p.1 + P * p.2 < P + P * p.2 := by omega
        _ = P * (p.2 + 1) := by ring
        _ ≤ P * d s := Nat.mul_le_mul_left _ h2
    · intro L hL
      simp only [Finset.mem_product, Finset.mem_range] at hL ⊢
      exact ⟨Nat.mod_lt _ hpos, by rw [Nat.div_lt_iff_lt_mul hpos]; linarith⟩
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      simp [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hp.1, Nat.mod_eq_of_lt hp.1]
    · intro L _
      simp [Nat.mod_add_div]
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      rw [Finset.prod_range_succ, ← hP]
      have h1 : (p.1 + P * p.2) / P % d s = p.2 := by
        rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hp.1, zero_add, Nat.mod_eq_of_lt hp.2]
      rw [h1]
      congr 1
      apply Finset.prod_congr rfl
      intro t ht
      rw [Finset.mem_range] at ht
      rw [SegLabels_digit_eq d s t (p.1 + P * p.2) ht, ← hP, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1]

/-- **G02.** The product of `s` sums over `2^{c t}` labels is one sum over `2^{∑ c}` labels, each
split into its segments by `bitsAt`. -/
theorem prod_sum_bitsAt {R : Type} [CommRing R] (s : ℕ) (c : ℕ → ℕ) (F : ℕ → ℕ → R) :
    ∏ t ∈ Finset.range s, ∑ ℓ ∈ Finset.range (2 ^ c t), F t ℓ =
      ∑ ℓ ∈ Finset.range (2 ^ ∑ t ∈ Finset.range s, c t),
        ∏ t ∈ Finset.range s, F t (bitsAt ℓ (∑ t' ∈ Finset.range t, c t') (c t)) := by
  rw [SegLabels_gen s (fun t => 2 ^ c t) F, Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun ℓ _ => Finset.prod_congr rfl fun t _ => ?_
  simp only [bitsAt, Finset.prod_pow_eq_pow_sum]

/-- The sum over the codes `θ < B^s` of a product over their base-`B` digits. -/
theorem sum_pow_digits {R : Type} [CommRing R] (s B : ℕ) (f : ℕ → ℕ → R) :
    ∑ θ ∈ Finset.range (B ^ s), ∏ t ∈ Finset.range s, f t (groupMap s B θ t) =
      ∏ t ∈ Finset.range s, ∑ θ ∈ Finset.range B, f t θ := by
  have hg : ∀ θ t, t < s → groupMap s B θ t = θ / (∏ i ∈ Finset.range t, B) % B := by
    intro θ t ht
    simp [groupMap, mrDigit, List.take_replicate, List.getD_eq_getElem?_getD, ht,
      Finset.prod_const, Nat.min_eq_left ht.le]
  rw [SegLabels_gen s (fun _ => B) f, Finset.prod_const, Finset.card_range]
  refine Finset.sum_congr rfl fun θ _ => Finset.prod_congr rfl fun t ht => ?_
  rw [hg θ t (Finset.mem_range.mp ht)]

theorem groupMap_lt (s B θ t : ℕ) (hB : 1 ≤ B) (ht : t < s) : groupMap s B θ t < B := by
  have h := mrDigit_lt (List.replicate s B) θ t (by
    simp [List.getD_eq_getElem?_getD, ht]; omega)
  simpa [groupMap, List.getD_eq_getElem?_getD, ht] using h

end RingCSP.UnifSeg
