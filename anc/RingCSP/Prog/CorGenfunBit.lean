module

public import RingCSP.Prog.CompileRun
public import RingCSP.Prog.CompileCost
public import RingCSP.Prog.Decode
public import RingCSP.Prog.BitArith

/-!
# `cor:genfun` with bit costs (`RingCSPSpecProg.CorGenfunBit`), assembly

The program of `thm:rcsp-sqrt` over the truncated ring is compiled to a program over `ℤ/2^N`
(`compile`); its last source register gives the coefficient table of the partition function,
which `decode` turns back into the partition function over `ℤ[t]`.
-/

@[expose] public section

namespace RingCSP.Prog.Bit

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSP.Prog

theorem cor_genfun_bit : CorGenfunBit := by
  obtain ⟨c₀, hc₀, A, hA⟩ := RingCSP.Rcsp.thm_rcsp_sqrt
  refine ⟨max c₀ 14, lt_of_lt_of_le hc₀ (le_max_left _ _),
    fun S s W => compile s (S.m * W) (A S),
    fun S s W e => loc s (S.m * W) (A S).length ((A S).length - 1) e, ?_⟩
  intro S hS s W hs hW f hf
  obtain ⟨hlen, hrun⟩ := hA S hS
  set N := genN S s W with hNdef
  set D := S.m * W with hDdef
  have hN : 1 ≤ N := by rw [hNdef]; unfold genN; omega
  have hne : A S ≠ [] := by
    intro h0
    have := hrun ℤ (fun _ _ => 0)
    rw [h0] at this
    simp [runSLP] at this
  have hpos : 0 < (A S).length := List.length_pos_of_ne_nil hne
  refine ⟨?_, ?_⟩
  · -- correctness
    rw [toProg_eval]
    let g : Fns S (TruncRing s N D) := fun c y => truncMap s N D (f c y)
    have hh : ∀ c y e, coefOracle S s N D f ⟨c, y, e⟩ = tcoef (g c y) e := by
      intro c y e
      simp only [coefOracle, g, tcoef_truncMap]
    have hlast : (runSLP S (TruncRing s N D) g (A S)).getD ((A S).length - 1) 0 =
        truncMap s N D (partitionFn S _ f) := by
      have h1 := hrun (TruncRing s N D) g
      have hl : (runSLP S (TruncRing s N D) g (A S)).length = (A S).length :=
        RingCSP.SLP.length_runSLP g (A S)
      rw [RingCSP.SLP.getLast?_eq_some_iff_getD (by
        intro h0; rw [h0] at hl; simp at hl; omega) _ 0, hl] at h1
      rw [h1, RingCSP.Group2.map_partitionFn]
    have htab : (fun e : Exps s D =>
        (runO (ZMod (2 ^ N)) (coefOracle S s N D f) (compile s D (A S))).getD
          (loc s D (A S).length ((A S).length - 1) e) 0) =
        fun e => tcoef (truncMap s N D (partitionFn S _ f)) e := by
      funext e
      rw [compile_run g (A S) _ hh _ (by omega) e, hlast]
    rw [htab]
    exact decode_tcoef_truncMap hN _ (RingCSP.Group2.partitionFn_mem_box hS f hf)
  · -- cost
    refine le_trans (compile_time _ _) ?_
    exact bit_arith hS hs hW hc₀ _ hlen

end RingCSP.Prog.Bit
