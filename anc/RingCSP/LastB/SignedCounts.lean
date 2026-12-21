module

public import RingCSP.SpecLastB
public import RingCSP.LastB.SignedComb
public import RingCSP.LastB.NegArith
public import RingCSP.SpaceLogW

@[expose] public section

namespace RingCSP.LastB

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecA3 RingCSPSpecSpace RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2 RingCSPSpecLastB

theorem SignedCounts_sum (k : ℕ) (g : ℕ → ℝ) :
    ∑ a ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), g (a + k).toNat = ∑ n ∈ Finset.range (2 * k + 1), g n := by
  refine Finset.sum_nbij' (fun a : ℤ => (a + k).toNat) (fun n : ℕ => (n : ℤ) - k) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_Icc, Finset.mem_range] at ha ⊢
    omega
  · intro n hn
    simp only [Finset.mem_Icc, Finset.mem_range] at hn ⊢
    omega
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    omega
  · intro n hn
    simp only [Finset.mem_range] at hn
    omega
  · intro a _
    rfl

theorem SignedCounts_totalWidth_nonneg (S : Shape) : 0 ≤ S.totalWidth := by
  simp only [Shape.totalWidth, Shape.cwidth, Shape.width]
  refine Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun x _ => ?_
  exact Real.logb_nonneg (by norm_num) (Nat.one_le_cast.mpr (S.dom_pos x))

theorem corSignedCountsLogW : CorSignedCountsLogW := by
  obtain ⟨c, hc, A₀, hA⟩ := RingCSP.SpaceLogW.corGenfunCostsLogW
  refine ⟨2 * c * 2 ^ c, by positivity,
    fun S W a => A₀ S (2 * W) (a + ((S.m * W : ℕ) : ℤ)).toNat, ?_⟩
  intro S hS W hW
  have h2W : 1 ≤ 2 * W := by omega
  have hdouble : S.m * (2 * W) = 2 * (S.m * W) := by ring
  have hcast : ((2 * W : ℕ) : ℝ) = 2 * (W : ℝ) := by push_cast; ring
  refine ⟨fun cost hcost f hf a ha1 ha2 => ?_, ?_, fun a ha1 ha2 => ?_⟩
  · have hidx : (a + ((S.m * W : ℕ) : ℤ)).toNat ≤ S.m * (2 * W) := by
      rw [hdouble]
      omega
    obtain ⟨u, hu1, hu2⟩ :=
      (hA S hS (2 * W) h2W).1 (shiftCosts S W cost) (shiftCosts_le hcost) f hf _ hidx
    refine ⟨u, hu1, ?_⟩
    rw [sCostCount_eq hcost a ha1]
    exact hu2
  · have hsum := (hA S hS (2 * W) h2W).2.1
    rw [hcast] at hsum
    have key : (∑ a ∈ Finset.Icc (-((S.m * W : ℕ) : ℤ)) ((S.m * W : ℕ) : ℤ),
        ((gCost (costNu S) (costBeta S (2 * W)) (A₀ S (2 * W) (a + ((S.m * W : ℕ) : ℤ)).toNat) : ℕ) : ℝ))
        = ∑ n ∈ Finset.range (S.m * (2 * W) + 1),
          ((gCost (costNu S) (costBeta S (2 * W)) (A₀ S (2 * W) n) : ℕ) : ℝ) := by
      rw [hdouble]
      exact SignedCounts_sum (S.m * W) (fun n => ((gCost (costNu S) (costBeta S (2 * W))
        (A₀ S (2 * W) n) : ℕ) : ℝ))
    refine (le_of_eq key).trans (hsum.trans ?_)
    exact negArith_time c (S.totalWidth : ℝ) (W : ℝ) (S.maxWidth : ℝ) hc (SignedCounts_totalWidth_nonneg S)
      (by exact_mod_cast hW)
  · have hidx : (a + ((S.m * W : ℕ) : ℤ)).toNat ≤ S.m * (2 * W) := by
      rw [hdouble]
      omega
    have hs := (hA S hS (2 * W) h2W).2.2 _ hidx
    rw [hcast] at hs
    exact hs.trans (negArith_space c (S.totalWidth : ℝ) (W : ℝ) hc (SignedCounts_totalWidth_nonneg S)
      (by exact_mod_cast hW))

end RingCSP.LastB
