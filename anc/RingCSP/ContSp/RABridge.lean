module

public import RingCSP.Space2.MainToTMSp

@[expose] public section

namespace RingCSP.ContSp

open RingCSPSpecSpace2 RingCSPSpec RingCSP.Main Groundwork Algolean.Problems.SAT RingCSP.Space2 RingCSP.Front

/-- Arithmetic for RA-S5 (time): `t + |enc| + 1 ≤ K (T+1) (|enc|+S+1)^(q+1)`. -/
private theorem RAS5_time (q T S e : ℕ) :
    q * (T + 1) * (8 * e + S + 1) ^ q + 8 * e + 1 ≤
      (q * 8 ^ q + 8) * ((T + 1) * (e + S + 1) ^ (q + 1)) := by
  have ha1 : 1 ≤ e + S + 1 := by omega
  have h1 : (8 * e + S + 1) ^ q ≤ 8 ^ q * (e + S + 1) ^ (q + 1) := by
    calc (8 * e + S + 1) ^ q ≤ (8 * (e + S + 1)) ^ q := Nat.pow_le_pow_left (by omega) q
      _ = 8 ^ q * (e + S + 1) ^ q := mul_pow 8 (e + S + 1) q
      _ ≤ 8 ^ q * (e + S + 1) ^ (q + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ha1 (by omega))
  have hX : 8 * e + 1 ≤ 8 * ((T + 1) * (e + S + 1) ^ (q + 1)) := by
    have h3 : e + S + 1 ≤ (e + S + 1) ^ (q + 1) := Nat.le_self_pow (by omega) _
    have h4 : (e + S + 1) ^ (q + 1) ≤ (T + 1) * (e + S + 1) ^ (q + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h5 : q * (T + 1) * (8 * e + S + 1) ^ q ≤
      q * 8 ^ q * ((T + 1) * (e + S + 1) ^ (q + 1)) := by
    calc q * (T + 1) * (8 * e + S + 1) ^ q ≤ q * (T + 1) * (8 ^ q * (e + S + 1) ^ (q + 1)) :=
          Nat.mul_le_mul_left _ h1
      _ = q * 8 ^ q * ((T + 1) * (e + S + 1) ^ (q + 1)) := by ring
  have h6 : (q * 8 ^ q + 8) * ((T + 1) * (e + S + 1) ^ (q + 1)) =
      q * 8 ^ q * ((T + 1) * (e + S + 1) ^ (q + 1)) + 8 * ((T + 1) * (e + S + 1) ^ (q + 1)) := by
    ring
  omega

/-- Arithmetic for RA-S5 (space): `s + |enc| + 1 ≤ K (|enc|+S+1)^(q+1)`. -/
private theorem RAS5_space (q e S : ℕ) :
    q * (8 * e + S + 1) ^ q + 8 * e + 1 ≤ (q * 8 ^ q + 8) * (e + S + 1) ^ (q + 1) := by
  have ha1 : 1 ≤ e + S + 1 := by omega
  have h1 : (8 * e + S + 1) ^ q ≤ 8 ^ q * (e + S + 1) ^ (q + 1) := by
    calc (8 * e + S + 1) ^ q ≤ (8 * (e + S + 1)) ^ q := Nat.pow_le_pow_left (by omega) q
      _ = 8 ^ q * (e + S + 1) ^ q := mul_pow 8 (e + S + 1) q
      _ ≤ 8 ^ q * (e + S + 1) ^ (q + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ha1 (by omega))
  have h3 : e + S + 1 ≤ (e + S + 1) ^ (q + 1) := Nat.le_self_pow (by omega) _
  have h5 : q * (8 * e + S + 1) ^ q ≤ q * 8 ^ q * (e + S + 1) ^ (q + 1) := by
    calc q * (8 * e + S + 1) ^ q ≤ q * (8 ^ q * (e + S + 1) ^ (q + 1)) :=
          Nat.mul_le_mul_left _ h1
      _ = q * 8 ^ q * (e + S + 1) ^ (q + 1) := by ring
  have h6 : (q * 8 ^ q + 8) * (e + S + 1) ^ (q + 1) =
      q * 8 ^ q * (e + S + 1) ^ (q + 1) + 8 * (e + S + 1) ^ (q + 1) := by ring
  omega

/-- Arithmetic for RA-S5: squares of the time bound. -/
private theorem RAS5_sq (T a q : ℕ) :
    ((T + 1) * a ^ (q + 1)) ^ 2 ≤ ((T + 1) * a) ^ (2 * q + 2) := by
  calc ((T + 1) * a ^ (q + 1)) ^ 2 = (T + 1) ^ 2 * a ^ (2 * q + 2) := by ring
    _ ≤ (T + 1) ^ (2 * q + 2) * a ^ (2 * q + 2) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
    _ = ((T + 1) * a) ^ (2 * q + 2) := (mul_pow _ _ _).symm

/-- **RA-S5.** A step machine counting on `encWord F` gives a single-tape machine counting on
`encodingOver`, in time `C ((T + 1)(encLen F + S + 1))^D` and space `C (encLen F + S + 1)^D`. -/
theorem stepped_countsTS (M : Stepped (List Bool) (List Bool)) [IsPolyT M] :
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (TM : Cslib.Turing.SingleTapeTM Γ) (out : Bool → Γ) (C D : ℕ), Function.Injective out ∧
      ∀ (F : RingCSPSpec.Formula) (T S : ℕ), M.Runs (encWord F) T S (natWord (countSat F)) →
        OutputsWithinTimeSpace TM ((encodingOver (Γ := Γ)).encode F)
          ((natWord (countSat F)).map out)
          (C * ((T + 1) * (encLen F + S + 1)) ^ D) (C * (encLen F + S + 1) ^ D) := by
  obtain ⟨N, q, hfin, hN⟩ := exists_tmW_space M
  obtain ⟨Γ, i1, i2, i3, i4, TM, outΓ, C₀, hinj, hTM⟩ :=
    tm2_single_tape_encodingOver_space N.tm hfin
      (fun s => (code8 s).map N.inputAlphabet.invFun) (by intro s; simp [length_code8])
  refine ⟨Γ, i1, i2, i3, i4, TM, outΓ ∘ N.outputAlphabet.invFun,
    C₀ * (q * 8 ^ q + 8) ^ 2, 2 * q + 2, hinj.comp N.outputAlphabet.symm.injective,
    fun F T S hrun => ?_⟩
  have h := hN (encWord F) T S _ hrun
  have hw : (encWord F).map N.inputAlphabet.invFun =
      (encoding.encode F).flatMap (fun s => (code8 s).map N.inputAlphabet.invFun) := by
    rw [encWord, List.map_flatMap]
  rw [hw] at h
  obtain ⟨hT, hS⟩ := h
  have h' := hTM F _ _ _ hT hS
  rw [List.map_map] at h'
  refine OutputsWithinTimeSpace.mono h' ?_ ?_
  · rw [RingCSP.Main.length_encodingOver, length_encWord]
    calc C₀ * (q * (T + 1) * (8 * encLen F + S + 1) ^ q + 8 * encLen F + 1) ^ 2
        ≤ C₀ * ((q * 8 ^ q + 8) * ((T + 1) * (encLen F + S + 1) ^ (q + 1))) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (RAS5_time q T S (encLen F)) 2)
      _ = C₀ * (q * 8 ^ q + 8) ^ 2 * ((T + 1) * (encLen F + S + 1) ^ (q + 1)) ^ 2 := by ring
      _ ≤ C₀ * (q * 8 ^ q + 8) ^ 2 * ((T + 1) * (encLen F + S + 1)) ^ (2 * q + 2) :=
          Nat.mul_le_mul_left _ (RAS5_sq _ _ _)
  · rw [RingCSP.Main.length_encodingOver, length_encWord]
    have hK : q * 8 ^ q + 8 ≤ (q * 8 ^ q + 8) ^ 2 := Nat.le_self_pow (by norm_num) _
    calc C₀ * (q * (8 * encLen F + S + 1) ^ q + 8 * encLen F + 1)
        ≤ C₀ * ((q * 8 ^ q + 8) * (encLen F + S + 1) ^ (q + 1)) :=
          Nat.mul_le_mul_left _ (RAS5_space q (encLen F) S)
      _ ≤ C₀ * ((q * 8 ^ q + 8) ^ 2 * (encLen F + S + 1) ^ (2 * q + 2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hK (Nat.pow_le_pow_right (by omega) (by omega)))
      _ = _ := by ring

end RingCSP.ContSp
