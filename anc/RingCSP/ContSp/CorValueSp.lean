module

public import RingCSP.ContSp.VSegRuns
public import RingCSP.ContSp.VSegPolyT
public import RingCSP.Value.CorValue
public import RingCSP.Space2.BridgeSp

@[expose] public section

namespace RingCSP.ContSp

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSPSpecSpace2 RingCSP.Value RingCSP.Unif RingCSP.Space2 Groundwork

/-- F5 space arithmetic: a polynomial space `S ≤ (P+1)^{e'}` with `len ≤ P` gives the space
`C (q (len + S + 1)^q + len + 1)` of `stepped_singleTape_space` as `cs (P+1)^{es}`. -/
private theorem F5_space_arith (C q e' : ℕ) :
    ∃ cs es : ℕ, ∀ P len S : ℕ, len ≤ P → S ≤ (P + 1) ^ e' →
      C * (q * (len + S + 1) ^ q + len + 1) ≤ cs * (P + 1) ^ es := by
  refine ⟨C * (q * 2 ^ q + 1), (e' + 1) * (q + 1), ?_⟩
  intro P len S hlen hS
  have hY1 : 1 ≤ P + 1 := by omega
  have hYe : P + 1 ≤ (P + 1) ^ (e' + 1) := Nat.le_self_pow (Nat.succ_ne_zero e') (P + 1)
  have hSe : S ≤ (P + 1) ^ (e' + 1) := hS.trans (Nat.pow_le_pow_right hY1 (by omega))
  have hX : len + S + 1 ≤ 2 * (P + 1) ^ (e' + 1) := by omega
  have hXq : (len + S + 1) ^ q ≤ 2 ^ q * (P + 1) ^ ((e' + 1) * q) := by
    calc (len + S + 1) ^ q ≤ (2 * (P + 1) ^ (e' + 1)) ^ q := Nat.pow_le_pow_left hX q
      _ = 2 ^ q * (P + 1) ^ ((e' + 1) * q) := by rw [mul_pow, ← pow_mul]
  have hW : (P + 1) ^ ((e' + 1) * q) ≤ (P + 1) ^ ((e' + 1) * (q + 1)) :=
    Nat.pow_le_pow_right hY1 (Nat.mul_le_mul_left _ (by omega))
  have hlen : len + 1 ≤ (P + 1) ^ ((e' + 1) * (q + 1)) := by
    have h1 : len + 1 ≤ P + 1 := by omega
    have h2 : P + 1 ≤ (P + 1) ^ ((e' + 1) * (q + 1)) :=
      Nat.le_self_pow (Nat.mul_pos (by omega) (by omega)).ne' (P + 1)
    omega
  have hmain : q * (len + S + 1) ^ q + len + 1 ≤ (q * 2 ^ q + 1) * (P + 1) ^ ((e' + 1) * (q + 1)) := by
    calc q * (len + S + 1) ^ q + len + 1
        ≤ q * (2 ^ q * (P + 1) ^ ((e' + 1) * (q + 1))) + (P + 1) ^ ((e' + 1) * (q + 1)) :=
          by
            rw [add_assoc]
            exact add_le_add (Nat.mul_le_mul_left q (hXq.trans (Nat.mul_le_mul_left _ hW))) hlen
      _ = (q * 2 ^ q + 1) * (P + 1) ^ ((e' + 1) * (q + 1)) := by ring
  calc C * (q * (len + S + 1) ^ q + len + 1)
      ≤ C * ((q * 2 ^ q + 1) * (P + 1) ^ ((e' + 1) * (q + 1))) := Nat.mul_le_mul_left C hmain
    _ = C * (q * 2 ^ q + 1) * (P + 1) ^ ((e' + 1) * (q + 1)) := by ring

/-- The real bound `(h+1)^3 ≤ 8 C 2^{vRate}` from `h^3 ≤ C 2^{vRate}`. -/
private theorem F5_cube (Cp : ℕ) (r d h : ℕ) (hh : 1 ≤ h)
    (hCp : ((1 * h ^ 3 : ℕ) : ℝ) ≤ Cp * (2 : ℝ) ^ vRate r d h) :
    ((h : ℝ) + 1) ^ 3 ≤ 8 * (Cp * (2 : ℝ) ^ vRate r d h) := by
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have h8 : ((h : ℝ) + 1) ^ 3 ≤ 8 * (h : ℝ) ^ 3 := by
    nlinarith [mul_le_mul hh1 hh1 zero_le_one (by linarith : (0 : ℝ) ≤ h),
      mul_nonneg (by linarith : (0 : ℝ) ≤ h) (by linarith : (0 : ℝ) ≤ (h : ℝ) - 1),
      mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ h) (by linarith : (0 : ℝ) ≤ h))
        (by linarith : (0 : ℝ) ≤ (h : ℝ) - 1)]
  have hc : ((1 * h ^ 3 : ℕ) : ℝ) = (h : ℝ) ^ 3 := by push_cast; ring
  calc ((h : ℝ) + 1) ^ 3 ≤ 8 * (h : ℝ) ^ 3 := h8
    _ = 8 * ((1 * h ^ 3 : ℕ) : ℝ) := by rw [hc]
    _ ≤ 8 * (Cp * (2 : ℝ) ^ vRate r d h) := mul_le_mul_of_nonneg_left hCp (by norm_num)

/-- **F5.** `cor:value` in polynomial space. -/
theorem cor_value_space : CorValueSpace := by
  obtain ⟨c1, hc1⟩ := exists_C1OK
  obtain ⟨cp, htab⟩ := polyT_tab c1
  obtain ⟨x0, hx0, c, hc, e', hruns⟩ := vSegM_runs c1 hc1 cp
  obtain ⟨hP⟩ := vSegM_isPolyT c1 cp x0 hx0 htab
  have hPi : IsPolyT (vSegM c1 cp x0) := hP
  obtain ⟨Γ, i1, i2, i3, i4, TM, enc, C, q, hinj, hTM⟩ :=
    stepped_singleTape_space (vSegM c1 cp x0)
  obtain ⟨cs, es, hsp⟩ := F5_space_arith C q e'
  obtain ⟨c₀, hc₀, har⟩ := final_arith C q e' (c + 1) (by linarith)
  refine ⟨c₀, hc₀, fun r hr d hd => ?_⟩
  obtain ⟨Cl, hCl⟩ := vLam_le c hc r d hr hd
  obtain ⟨Cp, -, hCp⟩ := poly_le_rate r d hr hd 1
  obtain ⟨c', e, har'⟩ := har (Cl * (8 * Cp))
  refine ⟨Γ, i1, i2, i3, i4, TM, enc, c' + cs, max e es, hinj, fun h I hh hI hdom harity => ?_⟩
  obtain ⟨t, Sz, ht, hSz, hrun⟩ := hruns h I hh hI
  obtain ⟨hL1, hL⟩ := hCl h I hh hI hdom harity
  refine ⟨vAns h I, vAns_eq_true h I, ?_⟩
  have hρ0 : 0 ≤ vRate r d h := vRate_nonneg r d h (by omega)
  have hM1 : vLam c h I ≤ vLam c h I * (h + 1) ^ 3 := Nat.le_mul_of_pos_right _ (by positivity)
  have hM2 : h + 1 ≤ vLam c h I * (h + 1) ^ 3 :=
    le_trans (Nat.le_self_pow (by norm_num) (h + 1)) (Nat.le_mul_of_pos_left _ (by omega))
  have hMpos : 1 ≤ vLam c h I * (h + 1) ^ 3 := by omega
  have hsplit : (2 : ℝ) ^ (((c + 1) + 1) * vRate r d h)
      = (2 : ℝ) ^ ((c + 1) * vRate r d h) * (2 : ℝ) ^ (vRate r d h) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hMr : ((vLam c h I * (h + 1) ^ 3 : ℕ) : ℝ)
      ≤ ((Cl * (8 * Cp) : ℕ) : ℝ) * (2 : ℝ) ^ (((c + 1) + 1) * vRate r d h) := by
    rw [hsplit]
    push_cast
    calc (vLam c h I : ℝ) * ((h : ℝ) + 1) ^ 3
        ≤ (Cl * (2 : ℝ) ^ ((c + 1) * vRate r d h)) * (8 * (Cp * (2 : ℝ) ^ vRate r d h)) :=
          mul_le_mul hL (F5_cube Cp r d h hh (hCp h hh)) (by positivity) (by positivity)
      _ = (Cl * (8 * Cp) : ℝ) * ((2 : ℝ) ^ ((c + 1) * vRate r d h) * (2 : ℝ) ^ (vRate r d h)) := by
          ring
  have hlen : ((vInput h I).length : ℕ) + h + 1 ≤ vLam c h I * (h + 1) ^ 3 * ((vInput h I).length + 1) := by
    have : (h + 1) * ((vInput h I).length + 1) ≤ vLam c h I * (h + 1) ^ 3 * ((vInput h I).length + 1) :=
      Nat.mul_le_mul_right _ hM2
    nlinarith
  have key := har' (vLam c h I * (h + 1) ^ 3) (vInput h I).length t Sz (vRate r d h) hρ0 hMpos hMr
    (ht.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hM1) _))
    (hSz.trans (Nat.pow_le_pow_left hlen _))
  have hM := hTM _ _ _ _ hrun
  simp only [List.map_cons, List.map_nil] at hM
  refine OutputsWithinTimeSpace.mono hM ?_ ?_
  · unfold RingCSPSpecValue.vBound
    calc _ ≤ c' * ⌈(2 : ℝ) ^ (c₀ * vRate r d h)⌉₊ + c' * ((vInput h I).length + 1) ^ e := key
      _ ≤ (c' + cs) * ⌈(2 : ℝ) ^ (c₀ * vRate r d h)⌉₊
          + (c' + cs) * ((vInput h I).length + 1) ^ max e es :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
            (Nat.mul_le_mul (Nat.le_add_right _ _)
              (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
  · have hsp' := hsp ((vInput h I).length + h) (vInput h I).length Sz (by omega)
      hSz
    calc _ ≤ cs * ((vInput h I).length + h + 1) ^ es := hsp'
      _ ≤ (c' + cs) * ((vInput h I).length + h + 1) ^ max e es :=
          Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

end RingCSP.ContSp
