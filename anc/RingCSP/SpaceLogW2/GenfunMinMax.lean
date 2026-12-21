module

public import RingCSP.SpaceLogW2.QAlgLemmas
public import RingCSP.SpaceLogW.GenfunCostsLogW
public import RingCSP.SpaceLogW.LemSpaceW
public import RingCSP.SpaceLogW.BetaFor

@[expose] public section

namespace RingCSP.SpaceLogW2

open RingCSPSpec RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2

/-- Helper (M2): a finite sum over `List.range` is the `Finset` sum. -/
theorem GenfunMinMax_list_sum_range (g : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map g).sum = ∑ a ∈ Finset.range n, g a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- Helper (M2): the `foldr max` of a list of naturals bounded by a nonnegative real. -/
theorem GenfunMinMax_foldr_max_le (l : List ℕ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ x ∈ l, (x : ℝ) ≤ B) :
    ((l.foldr max 0 : ℕ) : ℝ) ≤ B := by
  induction l with
  | nil => simpa using hB
  | cons x l ih =>
    rw [List.foldr_cons, Nat.cast_max]
    exact max_le (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

/-- Helper (M2): `ℤ/2^ν → 𝔾_{2,ν,β}` is injective for every `ν` (for `ν = 0` the source is
a subsingleton). -/
theorem GenfunMinMax_inj (ν β : ℕ) (hβ : 1 ≤ β) (f : Polynomial ℤ)
    (hf : IsGaloisModulus 2 β f) :
    Function.Injective (algebraMap (ZMod (2 ^ ν)) (GalRing 2 ν f)) := by
  rcases Nat.eq_zero_or_pos ν with h0 | hpos
  · subst h0
    have : Subsingleton (ZMod (2 ^ 0)) := ZMod.subsingleton_iff.mpr (by norm_num)
    intro x y _
    exact Subsingleton.elim x y
  · exact (RingCSP.SpaceLogW.lemSpaceW 2 ν β Nat.prime_two hpos hβ f hf).2.1

/-- Helper (M2): the register `0` of a run is nonzero iff the count `N_a` is nonzero, given the
image of `u ∈ ℤ/2^ν` with `u.val = N_a`. -/
theorem GenfunMinMax_run_iff {S : Shape} (cost : Costs S) (f : Polynomial ℤ) (W a : ℕ)
    (hβ : 1 ≤ costBeta S W) (hf : IsGaloisModulus 2 (costBeta S W) f)
    (P : List (RInstr (CQG S))) (u : ZMod (2 ^ costNu S))
    (hu : algebraMap (ZMod (2 ^ costNu S)) (GalRing 2 (costNu S) f) u =
      rrun (costOracleG S cost (costNu S) (costBeta S W) f) P 0)
    (hval : u.val = costCount S cost a) :
    rrun (costOracleG S cost (costNu S) (costBeta S W) f) P 0 ≠ 0 ↔ costCount S cost a ≠ 0 := by
  have hinj := GenfunMinMax_inj (costNu S) (costBeta S W) hβ f hf
  have h0 : (0 : GalRing 2 (costNu S) f) = algebraMap (ZMod (2 ^ costNu S)) (GalRing 2 (costNu S) f) 0 :=
    (map_zero _).symm
  have hu0 : u ≠ 0 ↔ costCount S cost a ≠ 0 := by
    rw [← hval, ne_eq, ne_eq, ZMod.val_eq_zero]
  rw [← hu, h0, hinj.ne_iff, hu0]

/-- Helper (M2): the total width of a reduced shape is nonnegative (each width is `logb 2 (dom x)`
with `dom x ≥ 2`). -/
theorem GenfunMinMax_totalWidth_nonneg (S : Shape) (hS : S.Reduced) : 0 ≤ S.totalWidth := by
  unfold RingCSPSpec.Shape.totalWidth RingCSPSpec.Shape.cwidth RingCSPSpec.Shape.width
  apply Finset.sum_nonneg
  intro c _
  apply Finset.sum_nonneg
  intro x _
  apply Real.logb_nonneg (by norm_num)
  have h2 : 2 ≤ S.dom x := hS.2.2.1 x
  exact_mod_cast (by omega : (1 : ℕ) ≤ S.dom x)

/-- **M2.** `cor:genfun`(`it:genfun-costs`): the least and the largest cost in space
polynomial in `L` and `log W`. -/
theorem corGenfunMinMaxLogW : CorGenfunMinMaxLogW := by
  obtain ⟨c, hc, A₀, hA₀⟩ := RingCSP.SpaceLogW.corGenfunCostsLogW
  refine ⟨c, hc, fun S W =>
    (List.range (S.m * W + 1)).map fun a => (⟨a, A₀ S W a⟩ : QRun (CQG S)), ?_⟩
  intro S hS W hW
  obtain ⟨hcount, hsum, hspace⟩ := hA₀ S hS W hW
  have hβ : 1 ≤ costBeta S W := RingCSP.SpaceLogW.betaFor_pos 1 (S.m * W)
  have hset : (List.range (S.m * W + 1)).toFinset = Finset.range (S.m * W + 1) := by
    ext a
    simp
  refine ⟨fun cost hcost f hf => ?_, ?_, ?_⟩
  · have hrun : ∀ a ∈ Finset.range (S.m * W + 1),
        (rrun (costOracleG S cost (costNu S) (costBeta S W) f) (A₀ S W a) 0 ≠ 0 ↔
          costCount S cost a ≠ 0) := by
      intro a ha
      obtain ⟨u, hu, hval⟩ := hcount cost hcost f hf a (Nat.le_of_lt_succ (Finset.mem_range.1 ha))
      exact GenfunMinMax_run_iff cost f W a hβ hf (A₀ S W a) u hu hval
    have hfil : (Finset.range (S.m * W + 1)).filter
        (fun a => rrun (costOracleG S cost (costNu S) (costBeta S W) f) (A₀ S W a) 0 ≠ 0) =
        (Finset.range (S.m * W + 1)).filter (fun a => costCount S cost a ≠ 0) :=
      Finset.filter_congr hrun
    obtain ⟨hmin, hmax⟩ := minCost_maxCost_eq S cost W hcost
    constructor
    · refine (qAlg_outMin_map (costOracleG S cost (costNu S) (costBeta S W) f)
        (List.range (S.m * W + 1)) (A₀ S W)).trans ?_
      rw [hset, hfil, hmin]
    · refine (qAlg_outMax_map (costOracleG S cost (costNu S) (costBeta S W) f)
        (List.range (S.m * W + 1)) (A₀ S W)).trans ?_
      rw [hset, hfil, hmax]
  · obtain ⟨hc1, -⟩ := qAlg_cost_space_map (costNu S) (costBeta S W) (List.range (S.m * W + 1))
      (A₀ S W)
    rw [hc1, GenfunMinMax_list_sum_range, Nat.cast_sum]
    exact hsum
  · obtain ⟨-, hs1⟩ := qAlg_cost_space_map (costNu S) (costBeta S W) (List.range (S.m * W + 1))
      (A₀ S W)
    rw [hs1]
    have h0 : 0 ≤ c * ((S.totalWidth : ℝ) + 1) ^ c * (Real.logb 2 ((W : ℝ) + 2)) ^ c := by
      have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg W
      have hT0 : (0 : ℝ) ≤ S.totalWidth + 1 := by
        linarith [GenfunMinMax_totalWidth_nonneg S hS]
      have hL0 : (0 : ℝ) ≤ Real.logb 2 ((W : ℝ) + 2) :=
        Real.logb_nonneg (by norm_num) (by linarith)
      apply mul_nonneg
      · exact mul_nonneg hc.le (Real.rpow_nonneg hT0 _)
      · exact Real.rpow_nonneg hL0 _
    apply GenfunMinMax_foldr_max_le _ _ h0
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact hspace a (Nat.le_of_lt_succ (List.mem_range.1 ha))

end RingCSP.SpaceLogW2
