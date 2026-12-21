module

public import RingCSP.SpecSpace4
public import RingCSP.Space.SpaceSqrt
public import RingCSP.Space2.RLinCompile
public import RingCSP.Prog.CorGenfunBit

@[expose] public section

namespace RingCSP.Space4

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpace4

private theorem GenfunBitSpace_KK (s D : ℕ) : RingCSP.Prog.Bit.KK s D = (D + 1) ^ s := by
  simp [RingCSP.Prog.Bit.KK, Exps, Fintype.card_fin]

private theorem GenfunBitSpace_foldr_le (l : List ℕ) (N : ℕ) (hl : ∀ x ∈ l, x ≤ N) :
    l.foldr max 0 ≤ N := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    simp only [List.foldr_cons]
    exact max_le (hl x List.mem_cons_self) (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))

private theorem GenfunBitSpace_rNumRegs_le {Q : Type} (P : List (RInstr Q)) (N : ℕ)
    (h : ∀ ins ∈ P, ∀ i ∈ ins.regs, i < N) : rNumRegs P ≤ N := by
  unfold rNumRegs
  apply GenfunBitSpace_foldr_le
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨ins, hins, hi⟩ := List.mem_flatMap.mp hy
  have := h ins hins y hi
  omega

private theorem GenfunBitSpace_le_foldr_max (l : List ℕ) (x : ℕ) (hx : x ∈ l) :
    x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    simp only [List.mem_cons] at hx
    simp only [List.foldr_cons]
    rcases hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih hx) (le_max_right _ _)

/-- `rNumRegs P` is below `Sp + 1` when every register is below `Sp`. -/
private theorem GenfunBitSpace_rNumRegs_lt {Q : Type} (P : List (RInstr Q)) (Sp : ℝ) (h0 : 0 ≤ Sp)
    (h : ∀ ins ∈ P, ∀ i ∈ ins.regs, (i : ℝ) < Sp) : (rNumRegs P : ℝ) ≤ Sp + 1 := by
  unfold rNumRegs
  generalize hl : (P.flatMap RInstr.regs).map (· + 1) = l
  have hmem : ∀ x ∈ l, (x : ℝ) ≤ Sp + 1 := by
    intro x hx
    rw [← hl] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨ins, hins, hi⟩ := List.mem_flatMap.mp hy
    have := h ins hins y hi
    push_cast; linarith
  clear hl
  induction l with
  | nil => simp; linarith
  | cons x l ih =>
    simp only [List.foldr_cons]
    have h1 := hmem x List.mem_cons_self
    have h2 := ih fun y hy => hmem y (List.mem_cons_of_mem _ hy)
    rcases le_total x (l.foldr max 0) with hle | hle
    · rw [max_eq_right hle]; exact h2
    · rw [max_eq_left hle]; exact h1

private theorem GenfunBitSpace_clog_le (W : ℕ) : Nat.clog 2 (W + 1) ≤ W + 1 :=
  Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le

/-- Copy of the private `p6_genN_le` of `Prog/BitArith.lean`. -/
private theorem GenfunBitSpace_genN_le {L : ℝ} {m s W : ℕ} (hL0 : 0 ≤ L) (hmL : (m : ℝ) ≤ L)
    (hL1 : 1 ≤ L) (hW : 1 ≤ W) (hs : 1 ≤ s) :
    ((⌊L⌋₊ + m * (W + s * Nat.clog 2 (W + 1)) + 2 : ℕ) : ℝ) + 1 ≤ ((L + W + 2) ^ s) ^ 4 := by
  have hfl : ((⌊L⌋₊ : ℕ) : ℝ) ≤ L := Nat.floor_le hL0
  have hc : ((Nat.clog 2 (W + 1) : ℕ) : ℝ) ≤ (W : ℝ) + 1 := by
    have := GenfunBitSpace_clog_le W
    exact_mod_cast this
  have hW1 : (1 : ℝ) ≤ W := Nat.one_le_cast.mpr hW
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hY4 : (4 : ℝ) ≤ L + W + 2 := by linarith
  have h2s : (s : ℝ) ≤ 2 ^ s := by exact_mod_cast (Nat.lt_two_pow_self).le
  have hst : (s : ℝ) ≤ (L + W + 2) ^ s :=
    le_trans h2s (pow_le_pow_left₀ (by norm_num) (by linarith) s)
  have hYt : (L + W + 2) ≤ (L + W + 2) ^ s := by
    have := pow_le_pow_right₀ (show (1 : ℝ) ≤ L + W + 2 by linarith) hs
    simpa using this
  generalize ht : (L + W + 2) ^ s = t at hst hYt ⊢
  have ht4 : 4 ≤ t := le_trans hY4 hYt
  have hWY : (W : ℝ) + 1 ≤ L + W + 2 := by linarith
  have hmY : (m : ℝ) ≤ L + W + 2 := by linarith
  have hsc : (s : ℝ) * (Nat.clog 2 (W + 1) : ℝ) ≤ s * ((W : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hc hs0
  have hsWY : (s : ℝ) * ((W : ℝ) + 1) ≤ t * (L + W + 2) :=
    mul_le_mul hst hWY (by linarith) (by linarith)
  have hinner : (W : ℝ) + s * (Nat.clog 2 (W + 1) : ℝ) ≤ (L + W + 2) + t * (L + W + 2) := by
    linarith
  have hprod : (m : ℝ) * ((W : ℝ) + s * (Nat.clog 2 (W + 1) : ℝ)) ≤
      (L + W + 2) * ((L + W + 2) + t * (L + W + 2)) :=
    mul_le_mul hmY hinner (by positivity) (by linarith)
  have e1 : (L + W + 2) * (L + W + 2) ≤ t * t := mul_le_mul hYt hYt (by linarith) (by linarith)
  have e2 : t * ((L + W + 2) * (L + W + 2)) ≤ t * (t * t) :=
    mul_le_mul_of_nonneg_left e1 (by linarith)
  have f1 : 4 * (t * t) ≤ t * (t * t) := mul_le_mul_of_nonneg_right ht4 (by positivity)
  have f2 : 4 * (t * t * t) ≤ t * (t * t * t) := mul_le_mul_of_nonneg_right ht4 (by positivity)
  push_cast
  nlinarith [hprod, hfl, e1, e2, f1, f2, hYt, ht4]

/-- The cost factor of one source instruction against `6 · bl`. -/
private theorem GenfunBitSpace_cost_nat (len K x : ℕ) :
    len * (K * (K + 5) * ((x + 1) ^ 2 + (x + 1))) ≤
      6 * ((1 + len * (K * (2 * K + 1))) * (x + 1) ^ 2) := by
  have h1 : (x + 1) ≤ (x + 1) ^ 2 := by nlinarith
  have h2 : K * (K + 5) * ((x + 1) ^ 2 + (x + 1)) ≤ K * (K + 5) * (2 * (x + 1) ^ 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have h3 : K * (K + 5) * 2 ≤ 6 * (K * (2 * K + 1)) := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp
    · nlinarith
  have h4 : K * (K + 5) * ((x + 1) ^ 2 + (x + 1)) ≤ 6 * (K * (2 * K + 1)) * (x + 1) ^ 2 := by
    calc K * (K + 5) * ((x + 1) ^ 2 + (x + 1)) ≤ K * (K + 5) * (2 * (x + 1) ^ 2) := h2
      _ = (K * (K + 5) * 2) * (x + 1) ^ 2 := by ring
      _ ≤ 6 * (K * (2 * K + 1)) * (x + 1) ^ 2 := Nat.mul_le_mul_right _ h3
  calc len * (K * (K + 5) * ((x + 1) ^ 2 + (x + 1)))
      ≤ len * (6 * (K * (2 * K + 1)) * (x + 1) ^ 2) := Nat.mul_le_mul_left _ h4
    _ = 6 * ((len * (K * (2 * K + 1))) * (x + 1) ^ 2) := by ring
    _ ≤ 6 * ((1 + len * (K * (2 * K + 1))) * (x + 1) ^ 2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

/-- `Y^k ≤ Y^{c s}` for a natural exponent `k ≤ c s`. -/
private theorem GenfunBitSpace_pow_le_rpow {Y c : ℝ} (hY : 1 ≤ Y) (k s : ℕ)
    (hk : (k : ℝ) ≤ c * s) : Y ^ k ≤ Y ^ (c * s) := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hY hk

/-- The register arithmetic of the bit bound. -/
private theorem GenfunBitSpace_bits_arith (t k r x n : ℝ) (a e : ℕ) (ht : 4 ≤ t) (hk : 1 ≤ k)
    (hk2 : k ≤ t * t) (hr : r ≤ a * t ^ e + 1)
    (hx : x ≤ k * r + k * (r + 1) + k + 2) (hn0 : 0 ≤ n) (hn : n ≤ t ^ 4) :
    n * x ≤ t ^ (12 + 2 * a + e) := by
  have hu : (1 : ℝ) ≤ t ^ e := one_le_pow₀ (by linarith)
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hk0 : (0 : ℝ) ≤ k := by linarith
  have hkr : k * r ≤ k * (a * t ^ e + 1) := mul_le_mul_of_nonneg_left hr hk0
  have hku : k ≤ k * t ^ e := by nlinarith
  have hxB : x ≤ k * (((2 * a + 6 : ℕ) : ℝ) * t ^ e) := by
    push_cast
    nlinarith
  have hA : ((2 * a + 6 : ℕ) : ℝ) ≤ t ^ (2 * a + 6) := by
    have h1 : ((2 * a + 6 : ℕ) : ℝ) ≤ 2 ^ (2 * a + 6) := by
      exact_mod_cast (Nat.lt_two_pow_self).le
    exact le_trans h1 (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  have hB0 : (0 : ℝ) ≤ k * (((2 * a + 6 : ℕ) : ℝ) * t ^ e) := by positivity
  have ht0 : (0 : ℝ) ≤ t := by linarith
  calc n * x ≤ n * (k * (((2 * a + 6 : ℕ) : ℝ) * t ^ e)) := mul_le_mul_of_nonneg_left hxB hn0
    _ ≤ t ^ 4 * (k * (((2 * a + 6 : ℕ) : ℝ) * t ^ e)) := mul_le_mul_of_nonneg_right hn hB0
    _ ≤ t ^ 4 * ((t * t) * (t ^ (2 * a + 6) * t ^ e)) := by gcongr
    _ = t ^ (12 + 2 * a + e) := by ring

/-- **`cor:genfun`** with bit costs, in polynomial space. -/
theorem corGenfunBitSpace : CorGenfunBitSpace := by
  obtain ⟨c₀, hc₀, a, e, A, hA⟩ := RingCSP.Space.spaceRcspSqrt
  set c' : ℝ := max c₀ 14 with hc'def
  have hc'0 : 0 < c' := lt_of_lt_of_le hc₀ (le_max_left _ _)
  refine ⟨c' + 2 + (12 + 2 * a + e : ℕ), by positivity,
    fun S s W => RingCSP.Space2.rcompile s (S.m * W)
      (RingCSP.Prog.Bit.KK s (S.m * W) * (rNumRegs (A S) + 1)) (A S),
    fun S s W ex => RingCSP.Space2.rb s (S.m * W) 0 ex, ?_⟩
  intro S hS s W hs hW f hf
  obtain ⟨hlen, hregs, hrun⟩ := hA S hS
  set N := genN S s W with hNdef
  set D := S.m * W with hDdef
  set K := RingCSP.Prog.Bit.KK s D with hKdef
  set P := A S with hPdef
  set R := rNumRegs P with hRdef
  have hN : 1 ≤ N := by rw [hNdef]; unfold genN; omega
  -- common real facts
  have hL0 : (0 : ℝ) ≤ S.totalWidth :=
    le_trans (Nat.cast_nonneg _) (RingCSP.m_le_totalWidth hS)
  have hmL : (S.m : ℝ) ≤ S.totalWidth := RingCSP.m_le_totalWidth hS
  have hm1 : (1 : ℝ) ≤ S.m := Nat.one_le_cast.mpr hS.1
  have hL1 : (1 : ℝ) ≤ S.totalWidth := le_trans hm1 hmL
  have hW1 : (1 : ℝ) ≤ W := Nat.one_le_cast.mpr hW
  have hW0 : (0 : ℝ) ≤ W := by linarith
  have hm0 : (0 : ℝ) ≤ S.m := by linarith
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  set Y : ℝ := S.totalWidth + W + 2 with hYdef
  have hY4 : (4 : ℝ) ≤ Y := by rw [hYdef]; linarith
  have hY1 : (1 : ℝ) ≤ Y := by linarith
  refine ⟨?_, ?_, ?_⟩
  · -- correctness
    let g : Fns S (TruncRing s N D) := fun c y => truncMap s N D (f c y)
    have hh : ∀ c y ex, coefOracle S s N D f ⟨c, y, ex⟩ = RingCSP.Prog.Bit.tcoef (g c y) ex := by
      intro c y ex
      simp only [coefOracle, g, RingCSP.Prog.Bit.tcoef_truncMap]
    have hval : rrun (fun q : SQuery S => g q.1 q.2) P 0 = truncMap s N D (partitionFn S _ f) := by
      rw [hrun (TruncRing s N D) (fun q : SQuery S => g q.1 q.2), RingCSP.Group2.map_partitionFn]
    have htab : (fun ex : Exps s D =>
        rrun (coefOracle S s N D f) (RingCSP.Space2.rcompile s D (K * (R + 1)) P)
          (RingCSP.Space2.rb s D 0 ex)) =
        fun ex => RingCSP.Prog.Bit.tcoef (truncMap s N D (partitionFn S _ f)) ex := by
      funext ex
      rw [RingCSP.Space2.rcompile_run g P _ hh (K * (R + 1)) (by nlinarith) 0 (by nlinarith) ex,
        hval]
    rw [htab]
    exact RingCSP.Prog.Bit.decode_tcoef_truncMap hN _ (RingCSP.Group2.partitionFn_mem_box hS f hf)
  · -- cost
    have hc := RingCSP.Space2.rcompile_cost ((N + 1) ^ 2) (N + 1) P (K * (R + 1)) (s := s) (D := D)
    have hnat := le_trans hc (GenfunBitSpace_cost_nat P.length K N)
    have hreal : ((rBitCost ((N + 1) ^ 2) (N + 1)
        (RingCSP.Space2.rcompile s D (K * (R + 1)) P) : ℕ) : ℝ) ≤
        6 * ((1 + P.length * RingCSP.Prog.Bit.bl s D) * (N + 1 : ℝ) ^ 2) := by
      have := (Nat.cast_le (α := ℝ)).mpr hnat
      simp only [RingCSP.Prog.Bit.bl, RingCSP.Prog.Bit.sb] at this ⊢
      push_cast at this ⊢
      linarith
    have hba := RingCSP.Prog.Bit.bit_arith hS hs hW hc₀ P.length hlen
    set X : ℝ := S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth)) with hX
    have hX0 : 0 ≤ X := div_nonneg hL0 (Real.sqrt_nonneg _)
    have hcX : ∀ c : ℝ, c * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth))
        = c * X := fun c => by rw [hX, mul_div_assoc]
    rw [hcX] at hba ⊢
    have h2 : (2 : ℝ) ^ (c' * X) ≤ 2 ^ ((c' + 2 + (12 + 2 * a + e : ℕ)) * X) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (by
          have : (0 : ℝ) ≤ ((12 + 2 * a + e : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith) hX0)
    have h6 : (6 : ℝ) ≤ Y ^ (2 * (s : ℝ)) := by
      have : (6 : ℝ) ≤ Y ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith
      refine le_trans this (Real.rpow_le_rpow_of_exponent_le hY1 ?_)
      have : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
      linarith
    have hY : Y ^ (c' * s) * Y ^ (2 * (s : ℝ)) ≤ Y ^ ((c' + 2 + (12 + 2 * a + e : ℕ)) * s) := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hY1 (by
        have : (0 : ℝ) ≤ ((12 + 2 * a + e : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith)
    have hp0 : (0 : ℝ) ≤ 2 ^ (c' * X) := Real.rpow_nonneg (by norm_num) _
    have hY0 : (0 : ℝ) ≤ Y ^ (c' * s) := Real.rpow_nonneg (by linarith) _
    calc ((rBitCost ((N + 1) ^ 2) (N + 1)
          (RingCSP.Space2.rcompile s D (K * (R + 1)) P) : ℕ) : ℝ)
        ≤ 6 * ((1 + P.length * RingCSP.Prog.Bit.bl s D) * (N + 1 : ℝ) ^ 2) := hreal
      _ ≤ 6 * (2 ^ (c' * X) * Y ^ (c' * s)) := by
          have := hba; push_cast at this ⊢; linarith
      _ ≤ 2 ^ (c' * X) * (Y ^ (c' * s) * Y ^ (2 * (s : ℝ))) := by
          have := mul_le_mul_of_nonneg_left h6 (mul_nonneg hp0 hY0)
          nlinarith
      _ ≤ 2 ^ ((c' + 2 + (12 + 2 * a + e : ℕ)) * X) *
            Y ^ ((c' + 2 + (12 + 2 * a + e : ℕ)) * s) :=
          mul_le_mul h2 hY (mul_nonneg hY0 (Real.rpow_nonneg (by linarith) _))
            (Real.rpow_nonneg (by norm_num) _)
  · -- bits
    have hregN := GenfunBitSpace_rNumRegs_le _ _
      (RingCSP.Space2.rcompile_regs (s := s) (D := D) P (K * (R + 1)))
    have hRr : (R : ℝ) ≤ a * (S.totalWidth + 1) ^ e + 1 :=
      GenfunBitSpace_rNumRegs_lt P _ (by positivity) hregs
    have hKR : ((K : ℕ) : ℝ) = ((S.m : ℝ) * W + 1) ^ s := by
      rw [hKdef, GenfunBitSpace_KK]; simp [hDdef]
    have hmW : (S.m : ℝ) * W + 1 ≤ Y * Y := by
      rw [hYdef]; nlinarith [mul_le_mul_of_nonneg_right hmL hW0]
    have hYt : Y ≤ Y ^ s := by
      have := pow_le_pow_right₀ hY1 hs
      simpa using this
    set t : ℝ := Y ^ s with htdef
    have ht4 : (4 : ℝ) ≤ t := le_trans hY4 hYt
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := by
      rw [hKR]; exact one_le_pow₀ (by nlinarith [mul_nonneg hm0 hW0])
    have hK2 : (K : ℝ) ≤ t * t := by
      rw [hKR, htdef, ← mul_pow]
      exact pow_le_pow_left₀ (by nlinarith [mul_nonneg hm0 hW0]) hmW s
    have hG : (N : ℝ) + 1 ≤ t ^ 4 := by
      have := GenfunBitSpace_genN_le hL0 hmL hL1 hW hs
      rw [hNdef]; unfold genN; exact this
    have hLe : (S.totalWidth + 1) ^ e ≤ t ^ e :=
      pow_le_pow_left₀ (by linarith) (by rw [hYdef] at hYt; linarith) e
    have ha : ((2 * a + 6 : ℕ) : ℝ) ≤ t ^ (2 * a + 6) := by
      have h1 : ((2 * a + 6 : ℕ) : ℝ) ≤ 2 ^ (2 * a + 6) := by
        exact_mod_cast (Nat.lt_two_pow_self).le
      exact le_trans h1 (pow_le_pow_left₀ (by norm_num) (by linarith) _)
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    have hte : (1 : ℝ) ≤ t ^ e := one_le_pow₀ (by linarith)
    have hregs' := (Nat.cast_le (α := ℝ)).mpr hregN
    push_cast at hregs'
    have hR' : (R : ℝ) ≤ a * t ^ e + 1 := by
      have : (a : ℝ) * (S.totalWidth + 1) ^ e ≤ a * t ^ e :=
        mul_le_mul_of_nonneg_left hLe (Nat.cast_nonneg _)
      linarith
    have hG' : ((N + 1 : ℕ) : ℝ) ≤ t ^ 4 := by push_cast; exact hG
    rw [Nat.cast_mul]
    refine le_trans (GenfunBitSpace_bits_arith _ _ _ _ _ a e ht4 hK1 hK2 hR'
      hregs' (Nat.cast_nonneg _) hG') ?_
    rw [htdef, ← pow_mul]
    apply GenfunBitSpace_pow_le_rpow hY1
    rw [Nat.cast_mul, mul_comm]
    have : (0 : ℝ) ≤ c' + 2 := by linarith
    exact mul_le_mul_of_nonneg_right (by linarith) hs0

end RingCSP.Space4
