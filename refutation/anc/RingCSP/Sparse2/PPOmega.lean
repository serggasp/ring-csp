module

public import RingCSP.Sparse2.PPDefs

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree

theorem PPOmega_pow2L_aux {α : Type} (c : ℕ) (l : List α) :
    l.foldl (fun a _ => 2 * a) c = c * 2 ^ l.length := by
  induction l generalizing c with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, ih, List.length_cons]
    ring

theorem PPOmega_pow2L {α : Type} (l : List α) : pow2L l = 2 ^ l.length := by
  unfold pow2L
  rw [PPOmega_pow2L_aux, one_mul]

theorem PPOmega_eq (I : PI) (F : List ℕ) (hF : F.Nodup) (hlt : ∀ i ∈ F, i < (piSets I).length) :
    omegaL I F = (toSP I).omega F.toFinset := by
  have key : ∀ i : ℕ, pow2L (piSets I) * (piWt I).getD i 0 + pow2L ((piSets I).drop (i + 1))
      = 2 ^ (toSP I).m * (toSP I).wtOf i + 2 ^ ((toSP I).m - 1 - i) := by
    intro i
    rw [PPOmega_pow2L, PPOmega_pow2L, List.length_drop]
    show 2 ^ (piSets I).length * (piWt I).getD i 0 + 2 ^ ((piSets I).length - (i + 1))
      = 2 ^ (piSets I).length * (piWt I).getD i 0 + 2 ^ ((piSets I).length - 1 - i)
    rw [show (piSets I).length - (i + 1) = (piSets I).length - 1 - i by omega]
  unfold omegaL SPInst.omega
  rw [List.sum_toFinset _ hF]
  congr 1
  exact List.map_congr_left fun i _ => key i

/-- `ω(F) = 2^m · weight F + Σ_{i ∈ F} 2^{m−1−i}`. -/
theorem PPOmega_split (I : SPInst) (F : Finset ℕ) :
    I.omega F = 2 ^ I.m * I.weight F + ∑ i ∈ F, 2 ^ (I.m - 1 - i) := by
  unfold SPInst.omega SPInst.weight
  rw [Finset.mul_sum, Finset.sum_add_distrib]

theorem PPOmega_rev_sum (m : ℕ) (F : Finset ℕ) (hF : ∀ i ∈ F, i < m) :
    ∑ i ∈ F, 2 ^ (m - 1 - i) = ∑ k ∈ F.image (fun i => m - 1 - i), 2 ^ k := by
  rw [Finset.sum_image]
  intro i hi j hj h
  have h1 := hF i (Finset.mem_coe.1 hi)
  have h2 := hF j (Finset.mem_coe.1 hj)
  have h' : m - 1 - i = m - 1 - j := h
  omega

theorem PPOmega_S_lt (m : ℕ) (F : Finset ℕ) (hF : ∀ i ∈ F, i < m) :
    ∑ i ∈ F, 2 ^ (m - 1 - i) < 2 ^ m := by
  rw [PPOmega_rev_sum m F hF]
  refine Nat.geomSum_lt (by norm_num) ?_
  intro k hk
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
  have := hF i hi
  omega

theorem PPOmega_S_inj (m : ℕ) (F G : Finset ℕ) (hF : ∀ i ∈ F, i < m) (hG : ∀ i ∈ G, i < m)
    (h : ∑ i ∈ F, 2 ^ (m - 1 - i) = ∑ i ∈ G, 2 ^ (m - 1 - i)) : F = G := by
  rw [PPOmega_rev_sum m F hF, PPOmega_rev_sum m G hG] at h
  have hT : F.image (fun i => m - 1 - i) = G.image (fun i => m - 1 - i) :=
    Finset.geomSum_injective (le_refl 2) h
  have key : ∀ H : Finset ℕ, (∀ i ∈ H, i < m) → ∀ i, i < m →
      (i ∈ H ↔ m - 1 - i ∈ H.image (fun i => m - 1 - i)) := by
    intro H hH i hi
    constructor
    · intro hm
      exact Finset.mem_image_of_mem _ hm
    · intro hm
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 hm
      have := hH j hj
      have hij : j = i := by
        have hji' : m - 1 - j = m - 1 - i := hji
        omega
      exact hij ▸ hj
  ext i
  by_cases hi : i < m
  · have hF' := key F hF i hi
    have hG' := key G hG i hi
    rw [hT] at hF'
    exact hF'.trans hG'.symm
  · exact iff_of_false (fun hh => by have := hF i hh; omega) (fun hh => by have := hG i hh; omega)

theorem PPOmega_inj (I : SPInst) (F G : Finset ℕ) (hF : ∀ i ∈ F, i < I.m) (hG : ∀ i ∈ G, i < I.m)
    (h : I.omega F = I.omega G) : F = G := by
  rw [PPOmega_split, PPOmega_split] at h
  have hX : 0 < 2 ^ I.m := by positivity
  have hSF := PPOmega_S_lt I.m F hF
  have hSG := PPOmega_S_lt I.m G hG
  have hw : I.weight F = I.weight G := by
    calc I.weight F = (2 ^ I.m * I.weight F + ∑ i ∈ F, 2 ^ (I.m - 1 - i)) / 2 ^ I.m := by
          rw [Nat.mul_add_div hX, Nat.div_eq_of_lt hSF, add_zero]
      _ = (2 ^ I.m * I.weight G + ∑ i ∈ G, 2 ^ (I.m - 1 - i)) / 2 ^ I.m := by rw [h]
      _ = I.weight G := by rw [Nat.mul_add_div hX, Nat.div_eq_of_lt hSG, add_zero]
  have hS : ∑ i ∈ F, 2 ^ (I.m - 1 - i) = ∑ i ∈ G, 2 ^ (I.m - 1 - i) := by
    calc ∑ i ∈ F, 2 ^ (I.m - 1 - i)
        = (2 ^ I.m * I.weight F + ∑ i ∈ F, 2 ^ (I.m - 1 - i)) % 2 ^ I.m := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hSF]
      _ = (2 ^ I.m * I.weight G + ∑ i ∈ G, 2 ^ (I.m - 1 - i)) % 2 ^ I.m := by rw [h]
      _ = ∑ i ∈ G, 2 ^ (I.m - 1 - i) := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hSG]
  exact PPOmega_S_inj I.m F G hF hG hS

theorem PPOmega_weight (I : SPInst) (F G : Finset ℕ) (hF : ∀ i ∈ F, i < I.m)
    (hG : ∀ i ∈ G, i < I.m) (h : I.omega F ≤ I.omega G) : I.weight F ≤ I.weight G := by
  rw [PPOmega_split, PPOmega_split] at h
  have hSG := PPOmega_S_lt I.m G hG
  by_contra hc
  have hc' : I.weight G < I.weight F := Nat.lt_of_not_le hc
  have h2 : 2 ^ I.m * (I.weight G + 1) ≤ 2 ^ I.m * I.weight F :=
    Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hc')
  rw [Nat.mul_add, mul_one] at h2
  generalize 2 ^ I.m * I.weight G = A at h h2
  generalize 2 ^ I.m * I.weight F = B at h h2
  generalize ∑ i ∈ F, 2 ^ (I.m - 1 - i) = SF at h
  generalize ∑ i ∈ G, 2 ^ (I.m - 1 - i) = SG at h hSG
  generalize 2 ^ I.m = X at h2 hSG
  omega

end RingCSP.Sparse2
