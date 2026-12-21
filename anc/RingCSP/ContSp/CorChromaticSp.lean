module

public import RingCSP.ContSp.ChSegRuns
public import RingCSP.ContSp.ChSegPolyT
public import RingCSP.Chrom.CorChromatic
public import RingCSP.Space2.BridgeSp

@[expose] public section

namespace RingCSP.ContSp

open RingCSPSpec RingCSPSpecUniform RingCSPSpecChrom RingCSPSpecSpace2 RingCSP.Chrom RingCSP.Unif RingCSP.Space2 Groundwork

/-- F4 space arithmetic: `len ≤ P` and `S ≤ K (P+1)^a` (`a ≥ 1`) give the space
`C (q (len + S + 1)^q + len + 1)` of `stepped_singleTape_space` as `cs (P+1)^es`. -/
private theorem F4_space_arith (C q K a : ℕ) (ha : 1 ≤ a) :
    ∃ cs es : ℕ, ∀ P len S : ℕ, len ≤ P → S ≤ K * (P + 1) ^ a →
      C * (q * (len + S + 1) ^ q + len + 1) ≤ cs * (P + 1) ^ es := by
  refine ⟨C * (q * (K + 1) ^ q + 1), a * (q + 1), ?_⟩
  intro P len S hlen hS
  have hY1 : 1 ≤ P + 1 := by omega
  have hYa : P + 1 ≤ (P + 1) ^ a := Nat.le_self_pow (by omega) (P + 1)
  have hlenA : len + 1 ≤ (P + 1) ^ a := by omega
  have hX : len + S + 1 ≤ (K + 1) * (P + 1) ^ a := by
    have e1 : (K + 1) * (P + 1) ^ a = (P + 1) ^ a + K * (P + 1) ^ a := by ring
    rw [e1]
    linarith
  have hXq : (len + S + 1) ^ q ≤ (K + 1) ^ q * ((P + 1) ^ a) ^ q := by
    calc (len + S + 1) ^ q ≤ ((K + 1) * (P + 1) ^ a) ^ q := Nat.pow_le_pow_left hX q
      _ = (K + 1) ^ q * ((P + 1) ^ a) ^ q := by rw [mul_pow]
  have hYq : ((P + 1) ^ a) ^ q ≤ (P + 1) ^ (a * (q + 1)) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hY1 (by nlinarith)
  have hYa2 : (P + 1) ^ a ≤ (P + 1) ^ (a * (q + 1)) :=
    Nat.pow_le_pow_right hY1 (by nlinarith)
  have hlen2 : len + 1 ≤ (P + 1) ^ (a * (q + 1)) := hlenA.trans hYa2
  have hmain : q * (len + S + 1) ^ q + len + 1 ≤ (q * (K + 1) ^ q + 1) * (P + 1) ^ (a * (q + 1)) := by
    calc q * (len + S + 1) ^ q + len + 1
        ≤ q * ((K + 1) ^ q * (P + 1) ^ (a * (q + 1))) + (P + 1) ^ (a * (q + 1)) := by
          rw [add_assoc]
          exact add_le_add (Nat.mul_le_mul_left q (hXq.trans (Nat.mul_le_mul_left _ hYq))) hlen2
      _ = (q * (K + 1) ^ q + 1) * (P + 1) ^ (a * (q + 1)) := by ring
  calc C * (q * (len + S + 1) ^ q + len + 1)
      ≤ C * ((q * (K + 1) ^ q + 1) * (P + 1) ^ (a * (q + 1))) := Nat.mul_le_mul_left C hmain
    _ = C * (q * (K + 1) ^ q + 1) * (P + 1) ^ (a * (q + 1)) := by ring

/-- **F4.** `cor:chromatic` in polynomial space. -/
theorem cor_chromatic_space : CorChromaticSpace := by
  obtain ⟨c1, hc1⟩ := exists_C1OK
  obtain ⟨cp, htab⟩ := polyT_tab c1
  obtain ⟨x0, hx0, c, hc, e, k, hruns⟩ := chSegM_runs c1 hc1 cp
  obtain ⟨hP⟩ := chSegM_isPolyT c1 cp x0 hx0 htab
  have hPi : IsPolyT (RingCSP.ContSp.chSegM c1 cp x0) := hP
  obtain ⟨Γ, i1, i2, i3, i4, TM, enc, C, q, hinj, hTM⟩ :=
    stepped_singleTape_space (RingCSP.ContSp.chSegM c1 cp x0)
  obtain ⟨cs, es, hsp⟩ := F4_space_arith C q k (k + 1) (by omega)
  obtain ⟨A, hA, hmax⟩ := bodyMax_le
  obtain ⟨c₀, hc₀, c', e', har⟩ := final_arith C q k e A c hA hc
  refine ⟨c₀, hc₀, Γ, i1, i2, i3, i4, TM, enc, c' + cs, max e' es, hinj, fun G hG => ?_⟩
  obtain ⟨t, Sz, ht, hSz, hrun⟩ := hruns G hG
  have hM := hTM _ _ _ _ hrun
  have hSz' : Sz ≤ k * ((chInput G).length + 1) ^ (k + 1) :=
    hSz.trans (Nat.mul_le_mul_left k (Nat.pow_le_pow_right (by omega) (by omega)))
  refine OutputsWithinTimeSpace.mono hM ?_ ?_
  · unfold chBound
    have h1 := har (chInput G).length G.E.length t Sz (bodyMax c G.E.length) (chRate G.E.length)
      (chRate_nonneg _) (length_le_input G) (hmax c hc _) ht (hSz.trans (Nat.le_add_left _ _))
    calc _ ≤ c' * ⌈(2 : ℝ) ^ (c₀ * chRate G.E.length)⌉₊ * ((chInput G).length + 1) ^ e' := h1
      _ ≤ (c' + cs) * ⌈(2 : ℝ) ^ (c₀ * chRate G.E.length)⌉₊ * ((chInput G).length + 1) ^ max e' es :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
            (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  · have hsp' := hsp (chInput G).length (chInput G).length Sz le_rfl hSz'
    calc _ ≤ cs * ((chInput G).length + 1) ^ es := hsp'
      _ ≤ (c' + cs) * ((chInput G).length + 1) ^ max e' es :=
          Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

end RingCSP.ContSp
