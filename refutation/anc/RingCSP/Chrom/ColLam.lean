module

public import RingCSP.Chrom.ChDefs
public import RingCSP.Value.WidthFacts
public import RingCSP.Value.SdV
public import RingCSP.Chrom.ColInst
public import RingCSP.Chrom.TsqM

@[expose] public section

namespace RingCSP.Chrom

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSPSpecChrom RingCSP.Value RingCSP.Unif Groundwork

/-- `remV` keeps at most the constraints it is given. -/
private theorem ColLam_remV_length (h' : ℕ) (dom : List ℕ) (C : List VCon) :
    (remV h' dom C).length ≤ C.length := by
  unfold remV
  rw [List.length_map]
  exact List.length_filter_le _ _

private theorem ColLam_kvars_length (dom : List ℕ) (R : List VCon) :
    (kvars dom R).length ≤ dom.length := by
  unfold kvars
  exact (List.length_filter_le _ _).trans (by simp)

private theorem ColLam_KV_le (dom : List ℕ) (R : List VCon) (q : ℕ) (hq : 1 ≤ q)
    (hdom : ∀ k ∈ dom, k ≤ q) : KV (sdV dom R) ≤ dom.length * q + 1 := by
  simp only [KV, sdV, List.map_map]
  have hle : ∀ x, domL dom x ≤ q := by
    intro x
    unfold domL
    rw [List.getD_eq_getElem?_getD]
    cases hx : dom[x]? with
    | none => simpa using hq
    | some v => exact hdom v (List.mem_of_getElem? hx)
  have := List.sum_le_length_nsmul ((kvars dom R).map (Nat.size ∘ domL dom)) q
    (by
      intro x hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact (Nat.size_le.2 (Nat.lt_two_pow_self)).trans (hle y))
  simp only [smul_eq_mul, List.length_map] at this
  have h2 := ColLam_kvars_length dom R
  have h3 : (kvars dom R).length * q ≤ dom.length * q := Nat.mul_le_mul_right _ h2
  omega

/-- **H08.** -/
theorem colLam_le (c : ℝ) (hc : 0 < c) (g : CG) (hg : CGOK g) (hn : g.1 ≤ 2 * g.2.length)
    (hm : 1 ≤ g.2.length) (q : ℕ) (hq2 : 2 ≤ q) (hq : q ≤ g.2.length + 2) :
    vLam c g.2.length (colInst g q) ≤
      ⌈(2 : ℝ) ^ (c * g.2.length * (2 * Real.logb 2 q) /
        Real.sqrt (Real.logb 2 (2 + (g.2.length : ℝ))))⌉₊ * (g.2.length + 2) ^ 6 := by
  set m := g.2.length with hmdef
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (c * m * (2 * Real.logb 2 q) /
      Real.sqrt (Real.logb 2 (2 + (m : ℝ)))) := by positivity
  have hceil : 1 ≤ ⌈(2 : ℝ) ^ (c * m * (2 * Real.logb 2 q) /
      Real.sqrt (Real.logb 2 (2 + (m : ℝ))))⌉₊ := Nat.one_le_iff_ne_zero.2
    (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 hpos))
  have hpow : 1 ≤ (m + 2) ^ 6 := Nat.one_le_pow _ _ (by omega)
  cases hp : vPrepT (m, toVT (colInst g q)) with
  | inl b =>
    rw [vLam_inl hp]
    exact one_le_mul hceil hpow
  | inr p =>
    rw [vLam_inr hp]
    have hI := colInst_wf g hg q (by omega)
    have hdomI : ∀ k ∈ (colInst g q).dom, k ≤ q := by
      intro k hk
      simp only [colInst, List.mem_replicate] at hk
      omega
    have harI : ∀ c ∈ (colInst g q).C, c.scope.length ≤ 2 := by
      intro c hc
      simp only [colInst, List.mem_map] at hc
      obtain ⟨e, -, rfl⟩ := hc
      simp
    obtain ⟨hcard, hdomS, -⟩ := vS_bounds 2 q m hq2 _ hI hdomI harI p hp
    obtain ⟨-, hR, -, hpeq⟩ := vPrepT_inr hp
    have hwf := toVT_wf _ hI
    have hval := sdV_valid _ _ _ hwf hR
    have hred : (shapeOfSD p.sd).Reduced := by
      rw [hpeq]; exact shapeOfSD_reduced _ hval
    have hClen : (toVT (colInst g q)).2.2.length = m := by
      simp [toVT, colInst, hmdef]
    have hRlen := ColLam_remV_length (m - kapV m (toVT (colInst g q)).2.1 (toVT (colInst g q)).2.2)
      (toVT (colInst g q)).2.1 (toVT (colInst g q)).2.2
    rw [hClen] at hRlen
    have hSm : (shapeOfSD p.sd).m ≤ m := by
      rw [hpeq]
      exact hRlen
    have hT := tsq_le_m c hc 2 q (by omega) _ hred hcard hdomS m hSm
    have hT' : ⌈TsqU c (shapeOfSD p.sd)⌉₊ ≤ ⌈(2 : ℝ) ^ (c * m * (2 * Real.logb 2 q) /
        Real.sqrt (Real.logb 2 (2 + (m : ℝ))))⌉₊ := by
      apply Nat.ceil_mono
      simpa using hT
    refine Nat.mul_le_mul hT' ?_
    -- the register width
    have hdomL : (toVT (colInst g q)).2.1 = List.replicate g.1 q := rfl
    have hK := ColLam_KV_le (toVT (colInst g q)).2.1
      (remV (m - kapV m (toVT (colInst g q)).2.1 (toVT (colInst g q)).2.2)
        (toVT (colInst g q)).2.1 (toVT (colInst g q)).2.2) q (by omega)
      (by rw [hdomL]; intro k hk; rw [List.mem_replicate] at hk; omega)
    have hh' : m - kapV m (toVT (colInst g q)).2.1 (toVT (colInst g q)).2.2 ≤ m := Nat.sub_le _ _
    have hdl : (toVT (colInst g q)).2.1.length = g.1 := by rw [hdomL, List.length_replicate]
    rw [hdl] at hK
    rw [hpeq]
    simp only [VPrep.N]
    unfold NV
    generalize KV (sdV (toVT (colInst g q)).2.1 (remV (m - kapV m (toVT (colInst g q)).2.1
      (toVT (colInst g q)).2.2) (toVT (colInst g q)).2.1 (toVT (colInst g q)).2.2)) = K at hK ⊢
    generalize (remV (m - kapV m (toVT (colInst g q)).2.1 (toVT (colInst g q)).2.2)
      (toVT (colInst g q)).2.1 (toVT (colInst g q)).2.2).length = x at hRlen ⊢
    generalize m - kapV m (toVT (colInst g q)).2.1 (toVT (colInst g q)).2.2 = h' at hh' ⊢
    have hK2 : K ≤ (m + 2) ^ 2 * 2 := by
      calc K ≤ g.1 * q + 1 := hK
        _ ≤ (2 * m) * (m + 2) + 1 := by gcongr
        _ ≤ (m + 2) ^ 2 * 2 := by nlinarith
    have hxh : x * h' + 1 ≤ (m + 2) ^ 2 := by
      have : x * h' ≤ m * m := Nat.mul_le_mul hRlen hh'
      nlinarith
    calc K * (x * h' + 1) + 1 ≤ (m + 2) ^ 2 * 2 * (m + 2) ^ 2 + 1 := by gcongr
      _ ≤ (m + 2) ^ 6 := by
        have h4 : 2 ≤ m + 2 := by omega
        have : (m + 2) ^ 6 = (m + 2) ^ 4 * (m + 2) ^ 2 := by ring
        nlinarith [Nat.one_le_pow 4 (m + 2) (by omega), Nat.pow_le_pow_left h4 2]

end RingCSP.Chrom
