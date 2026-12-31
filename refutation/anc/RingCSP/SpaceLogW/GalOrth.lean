module

public import RingCSP.SpaceLogW.GalTeich

@[expose] public section

namespace RingCSP.SpaceLogW

open RingCSPSpecSpaceLogW

/-- **M3.** `|Γ| = q^β − 1`. -/
theorem card_teichSet (q ν β : ℕ) (f : Polynomial ℤ) (hq : q.Prime) (hν : 1 ≤ ν) (hβ : 1 ≤ β) (hf : IsGaloisModulus q β f) :
    (teichSet q ν β f).card = q ^ β - 1 := by
  unfold teichSet
  rw [Finset.card_image_of_injOn (teichPt_injOn q ν β f hq hν hβ hf), Finset.card_range]

/-- **M3.** A sum over `Γ` is the sum over the point numbers `0, …, q^β − 2`. -/
theorem sum_teichSet_eq_range (q ν β : ℕ) (f : Polynomial ℤ) (hq : q.Prime) (hν : 1 ≤ ν) (hβ : 1 ≤ β) (hf : IsGaloisModulus q β f)
    (g : GalRing q ν f → GalRing q ν f) :
    ∑ y ∈ teichSet q ν β f, g y = ∑ p ∈ Finset.range (q ^ β - 1), g (teichPt q ν β f p) := by
  unfold teichSet
  exact Finset.sum_image fun x hx y hy hxy => teichPt_injOn q ν β f hq hν hβ hf hx hy hxy

/-- **M3.** Orthogonality: `Σ_{y ∈ Γ} y^a` is `r` if `r ∣ a` and `0` otherwise. -/
theorem teich_orth (q ν β : ℕ) (f : Polynomial ℤ) (hq : q.Prime) (hν : 1 ≤ ν) (hβ : 1 ≤ β) (hf : IsGaloisModulus q β f) (a : ℕ) :
    ∑ y ∈ teichSet q ν β f, y ^ a =
      if (q ^ β - 1) ∣ a then ((q ^ β - 1 : ℕ) : GalRing q ν f) else 0 := by
  obtain ⟨γ, hγr, hunit, hmem⟩ := teich_cyclic q ν β f hq hν hβ hf
  have hq2 : 2 ≤ q ^ β := by
    calc 2 ≤ q := hq.two_le
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ β := Nat.pow_le_pow_right hq.pos hβ
  have hr : 0 < q ^ β - 1 := by omega
  -- the Teichmüller set is the set of powers of `γ` of exponent `< r`
  have hsub : teichSet q ν β f ⊆ (Finset.range (q ^ β - 1)).image (fun i => γ ^ i) := by
    intro y hy
    unfold teichSet at hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨i, hi, hi'⟩ := hmem j (Finset.mem_range.1 hj)
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, hi'.symm⟩
  have hcardS : ((Finset.range (q ^ β - 1)).image (fun i => γ ^ i)).card ≤ q ^ β - 1 :=
    le_of_le_of_eq Finset.card_image_le (Finset.card_range _)
  have heq : teichSet q ν β f = (Finset.range (q ^ β - 1)).image (fun i => γ ^ i) :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [card_teichSet q ν β f hq hν hβ hf]
      exact hcardS)
  have hinj : Set.InjOn (fun i => γ ^ i) (Finset.range (q ^ β - 1) : Set ℕ) := by
    have h1 := card_teichSet q ν β f hq hν hβ hf
    rw [heq] at h1
    exact Finset.card_image_iff.1 (by rw [h1, Finset.card_range])
  rw [heq, Finset.sum_image fun x hx y hy hxy => hinj hx hy hxy]
  have hpow : ∀ i : ℕ, (γ ^ i) ^ a = (γ ^ a) ^ i := fun i => by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [Finset.sum_congr rfl fun i _ => hpow i]
  by_cases hdiv : (q ^ β - 1) ∣ a
  · rw [if_pos hdiv]
    obtain ⟨k, rfl⟩ := hdiv
    have hz : γ ^ ((q ^ β - 1) * k) = 1 := by rw [pow_mul, hγr, one_pow]
    simp only [hz, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · rw [if_neg hdiv]
    have hmod : γ ^ a = γ ^ (a % (q ^ β - 1)) := by
      have h := Nat.mod_add_div a (q ^ β - 1)
      calc γ ^ a = γ ^ (a % (q ^ β - 1) + (q ^ β - 1) * (a / (q ^ β - 1))) := by rw [h]
        _ = γ ^ (a % (q ^ β - 1)) := by rw [pow_add, pow_mul, hγr, one_pow, mul_one]
    have hmodpos : 0 < a % (q ^ β - 1) :=
      Nat.pos_of_ne_zero (fun h0 => hdiv (Nat.dvd_of_mod_eq_zero h0))
    have hmodlt : a % (q ^ β - 1) < q ^ β - 1 := Nat.mod_lt _ hr
    have hz1 : IsUnit (γ ^ a - 1) := by
      rw [hmod]
      exact hunit _ hmodpos hmodlt
    have hzr : (γ ^ a) ^ (q ^ β - 1) = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hγr, one_pow]
    have hgeom := geom_sum_mul (γ ^ a) (q ^ β - 1)
    rw [hzr, sub_self] at hgeom
    exact (IsUnit.mul_left_eq_zero hz1).1 hgeom

end RingCSP.SpaceLogW
