module

public import RingCSP.Space4.Defs
public import RingCSP.Space.SpaceSqrt
public import RingCSP.Group2.G2Structured

@[expose] public section

namespace RingCSP.Space4

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecSpace RingCSPSpecSpace4

theorem regs_mapQ {Q Q' : Type} (g : Q → Q') (ins : RInstr Q) :
    (RInstr.mapQ g ins).regs = ins.regs := by
  cases ins <;> rfl

private theorem StructSpace_rstep_mapQ {Q Q' R : Type} [CommRing R] (g : Q → Q') (env : Q' → R)
    (ins : RInstr Q) (regs : ℕ → R) :
    rstep env regs (RInstr.mapQ g ins) = rstep (fun q => env (g q)) regs ins := by
  cases ins <;> rfl

private theorem StructSpace_foldl_mapQ {Q Q' R : Type} [CommRing R] (g : Q → Q') (env : Q' → R)
    (P : List (RInstr Q)) : ∀ regs : ℕ → R,
    (P.map (RInstr.mapQ g)).foldl (rstep env) regs = P.foldl (rstep (fun q => env (g q))) regs := by
  induction P with
  | nil => intro regs; rfl
  | cons ins P ih =>
    intro regs
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, StructSpace_rstep_mapQ]
    exact ih _

theorem rrun_mapQ {Q Q' R : Type} [CommRing R] (g : Q → Q') (env : Q' → R)
    (P : List (RInstr Q)) :
    rrun env (P.map (RInstr.mapQ g)) = rrun (fun q => env (g q)) P := by
  unfold rrun
  exact StructSpace_foldl_mapQ g env P _

private theorem StructSpace_logb_one_le {p : ℕ} (hp2 : 2 ≤ p) : 1 ≤ Real.logb 2 p := by
  have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have := (Real.logb_le_logb (b := 2) (by norm_num) (by norm_num) (by linarith)).2 h2
  rwa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at this

/-- **`cor:small-width`(`it:sw-structured`)** in polynomial space. -/
theorem corStructuredSpace : CorStructuredSpace := by
  obtain ⟨c, hc, a, e, A, hA⟩ := RingCSP.Space.spaceRcspSqrt
  refine ⟨3 * c, by positivity, a * 3 ^ e, e,
    fun M => if hp : 0 < M.p then
      (A (RingCSP.Group2.Mps.plusShape M hp)).map
        (RInstr.mapQ fun q => RingCSP.Group2.Mps.toQuery M hp q.1 q.2)
      else [], ?_⟩
  intro M d hp2 hd2 hS hd
  have hp : 0 < M.p := by omega
  dsimp only
  rw [dif_pos hp]
  have hR := RingCSP.Group2.Mps.plusShape_reduced M hp hp2 hS
  have hA' := hA _ hR
  unfold RComputesWithin RProgWithin at hA'
  obtain ⟨hT, hregs, hcorr⟩ := hA'
  unfold RProgWithin
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_map]
    refine hT.trans (RingCSP.Group2.structured_arith hc (RingCSP.Group2.totalWidth_nonneg _)
      (RingCSP.Group2.one_le_maxWidth _ hR) (RingCSP.Group2.Mps.totalWidth_plusShape_le M hp hp2 hS)
      (RingCSP.Group2.Mps.maxWidth_plusShape_le M hp hS hd2 hd) (RingCSP.Group2.totalWidth_nonneg _)
      (StructSpace_logb_one_le hp2))
  · intro ins hins i hi
    rw [List.mem_map] at hins
    obtain ⟨ins', hins', rfl⟩ := hins
    rw [regs_mapQ] at hi
    have h1 := hregs ins' hins' i hi
    have hL0 : (0 : ℝ) ≤ (RingCSP.Group2.Mps.plusShape M hp).totalWidth :=
      RingCSP.Group2.totalWidth_nonneg _
    have hLp := RingCSP.Group2.Mps.totalWidth_plusShape_le M hp hp2 hS
    have hlp := StructSpace_logb_one_le hp2
    have hL : (0 : ℝ) ≤ M.S.totalWidth := RingCSP.Group2.totalWidth_nonneg _
    have hpow : ((RingCSP.Group2.Mps.plusShape M hp).totalWidth + 1) ^ e ≤
        (3 * (M.S.totalWidth * Real.logb 2 M.p + 1)) ^ e :=
      pow_le_pow_left₀ (by linarith) (by nlinarith) e
    have key : (a : ℝ) * ((RingCSP.Group2.Mps.plusShape M hp).totalWidth + 1) ^ e ≤
        ((a * 3 ^ e : ℕ) : ℝ) * (M.S.totalWidth * Real.logb 2 M.p + 1) ^ e := by
      have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
      calc (a : ℝ) * ((RingCSP.Group2.Mps.plusShape M hp).totalWidth + 1) ^ e
          ≤ (a : ℝ) * (3 * (M.S.totalWidth * Real.logb 2 M.p + 1)) ^ e :=
            mul_le_mul_of_nonneg_left hpow ha
        _ = ((a * 3 ^ e : ℕ) : ℝ) * (M.S.totalWidth * Real.logb 2 M.p + 1) ^ e := by
            rw [mul_pow]; push_cast; ring
    exact lt_of_lt_of_le h1 key
  · intro R _ env
    rw [rrun_mapQ]
    refine (hcorr R (fun q => env (RingCSP.Group2.Mps.toQuery M hp q.1 q.2))).trans ?_
    exact (RingCSP.Group2.Mps.partitionFn_plusShape_eq_sum M hp R env).trans
      (RingCSP.Group2.Mps.sum_qOf_eq M R env)

end RingCSP.Space4
