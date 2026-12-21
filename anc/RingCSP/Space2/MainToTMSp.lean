module

public import RingCSP.Space2.HostSp
public import RingCSP.Space2.Tm2Sp
public import RingCSP.Main.ToTM

@[expose] public section

namespace RingCSP.Space2

open RingCSPSpecSpace2 Groundwork RingCSP.Front Algolean.Problems.SAT UniformInK RingCSP.Main

/-- Arithmetic for S12 (time): as `toTM_arith` in `Main/ToTM.lean`. -/
private theorem S12_time_arith (q c d e X T : ℕ) (he : e + 2 ≤ X) :
    q * (T + 1) * (8 * e + c * X ^ d + 1) ^ q + 8 * e + 1 ≤
      (q * (c + 9) ^ q + 9) * ((T + 1) * X ^ ((q + 1) * max d 1)) := by
  set m := max d 1 with hm
  have hm1 : 1 ≤ m := le_max_right _ _
  have hX1 : 1 ≤ X := by omega
  have hXm : X ≤ X ^ m := Nat.le_self_pow (by omega) X
  have hdm : X ^ d ≤ X ^ m := Nat.pow_le_pow_right hX1 (le_max_left _ _)
  have hcd : c * X ^ d ≤ c * X ^ m := Nat.mul_le_mul_left c hdm
  have h1 : 8 * e + c * X ^ d + 1 ≤ (c + 9) * X ^ m := by
    have : (c + 9) * X ^ m = c * X ^ m + 9 * X ^ m := by ring
    omega
  have h2 : (8 * e + c * X ^ d + 1) ^ q ≤ (c + 9) ^ q * X ^ ((q + 1) * m) := by
    calc (8 * e + c * X ^ d + 1) ^ q ≤ ((c + 9) * X ^ m) ^ q := Nat.pow_le_pow_left h1 q
      _ = (c + 9) ^ q * X ^ (m * q) := by rw [mul_pow, pow_mul]
      _ ≤ (c + 9) ^ q * X ^ ((q + 1) * m) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (by nlinarith))
  set P := X ^ ((q + 1) * m) with hP
  have hXP : X ≤ P := le_trans hXm (Nat.pow_le_pow_right hX1 (by nlinarith))
  have h3 : q * (T + 1) * (8 * e + c * X ^ d + 1) ^ q ≤ q * (T + 1) * ((c + 9) ^ q * P) :=
    Nat.mul_le_mul_left _ h2
  have h4 : P ≤ (T + 1) * P := Nat.le_mul_of_pos_left P (by omega)
  have h5 : q * (T + 1) * ((c + 9) ^ q * P) + 9 * ((T + 1) * P) =
      (q * (c + 9) ^ q + 9) * ((T + 1) * P) := by ring
  omega

/-- Arithmetic for S12 (space). -/
private theorem S12_space_arith (q c d e X : ℕ) (he : e + 2 ≤ X) :
    q * (8 * e + c * X ^ d + 1) ^ q + 8 * e + 1 ≤
      (q * (c + 9) ^ q + 9) * X ^ ((q + 1) * max d 1) := by
  set m := max d 1 with hm
  have hm1 : 1 ≤ m := le_max_right _ _
  have hX1 : 1 ≤ X := by omega
  have hXm : X ≤ X ^ m := Nat.le_self_pow (by omega) X
  have hdm : X ^ d ≤ X ^ m := Nat.pow_le_pow_right hX1 (le_max_left _ _)
  have hcd : c * X ^ d ≤ c * X ^ m := Nat.mul_le_mul_left c hdm
  have h1 : 8 * e + c * X ^ d + 1 ≤ (c + 9) * X ^ m := by
    have : (c + 9) * X ^ m = c * X ^ m + 9 * X ^ m := by ring
    omega
  have h2 : (8 * e + c * X ^ d + 1) ^ q ≤ (c + 9) ^ q * X ^ ((q + 1) * m) := by
    calc (8 * e + c * X ^ d + 1) ^ q ≤ ((c + 9) * X ^ m) ^ q := Nat.pow_le_pow_left h1 q
      _ = (c + 9) ^ q * X ^ (m * q) := by rw [mul_pow, pow_mul]
      _ ≤ (c + 9) ^ q * X ^ ((q + 1) * m) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (by nlinarith))
  set P := X ^ ((q + 1) * m) with hP
  have hXP : X ≤ P := le_trans hXm (Nat.pow_le_pow_right hX1 (by nlinarith))
  have h3 : q * (8 * e + c * X ^ d + 1) ^ q ≤ q * ((c + 9) ^ q * P) :=
    Nat.mul_le_mul_left _ h2
  have h5 : q * ((c + 9) ^ q * P) + 9 * P = (q * (c + 9) ^ q + 9) * P := by ring
  omega

/-- **S12.** `mainM_singleTape` with space. -/
theorem mainM_singleTape_space (k : ℕ) (hk : 1 ≤ k) (sch : ℕ → ℕ) (hsch : Unary sch)
    (hs : ∀ n, s0U k ≤ sch n) (outF : ℕ → List Bool) (hout : PolyT outF) :
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (outΓ : Bool → Γ) (C D : ℕ), Function.Injective outΓ ∧
      ∀ F : RingCSPSpec.Formula, RingCSPSpec.IsKCNF k F →
        OutputsWithinTimeSpace M ((encodingOver (Γ := Γ)).encode F)
          ((outF (RingCSPSpec.countSat F)).map outΓ)
          (C * ((mainT k sch F + 1) *
            (encLen F + 2 ^ betaU k (sch (RingCSP.Front.nVars F)) + sch (RingCSP.Front.nVars F) + 2) ^ D) ^ 2)
          (C * (encLen F + 2 ^ betaU k (sch (RingCSP.Front.nVars F)) + sch (RingCSP.Front.nVars F) + 2) ^ D) := by
  have := Classical.choice (mainM_isPolyT k sch hsch outF hout)
  obtain ⟨N, q, hfin, hN⟩ := exists_tmW_space (mainM k sch outF)
  obtain ⟨c, d, hrun⟩ := mainM_runs k hk
  obtain ⟨Γ, i1, i2, i3, i4, M, outΓ, C₀, hinj, hM⟩ := tm2_single_tape_encodingOver_space N.tm hfin
    (fun s => (code8 s).map N.inputAlphabet.invFun) (by intro s; simp [length_code8])
  refine ⟨Γ, i1, i2, i3, i4, M, outΓ ∘ N.outputAlphabet.invFun, C₀ * (q * (c + 9) ^ q + 9) ^ 2,
    (q + 1) * max d 1, hinj.comp N.outputAlphabet.symm.injective, fun F hF => ?_⟩
  have h := hN (encWord F) _ _ _ (hrun sch outF hs F hF)
  have hw : (encWord F).map N.inputAlphabet.invFun =
      (encoding.encode F).flatMap (fun s => (code8 s).map N.inputAlphabet.invFun) := by
    rw [encWord, List.map_flatMap]
  rw [hw] at h
  obtain ⟨hT, hS⟩ := h
  have h' := hM F _ _ _ hT hS
  rw [List.map_map] at h'
  have ha := S12_time_arith q c d (encLen F) (encLen F + 2 ^ betaU k (sch (nVars F)) + sch (nVars F) + 2)
    (mainT k sch F) (by generalize 2 ^ betaU k (sch (nVars F)) = a; omega)
  have hb := S12_space_arith q c d (encLen F) (encLen F + 2 ^ betaU k (sch (nVars F)) + sch (nVars F) + 2)
    (by generalize 2 ^ betaU k (sch (nVars F)) = a; omega)
  refine OutputsWithinTimeSpace.mono h' ?_ ?_
  · rw [length_encodingOver, length_encWord]
    calc C₀ * (q * (mainT k sch F + 1) * (8 * encLen F + c * (encLen F + 2 ^ betaU k (sch (nVars F)) +
          sch (nVars F) + 2) ^ d + 1) ^ q + 8 * encLen F + 1) ^ 2
        ≤ C₀ * ((q * (c + 9) ^ q + 9) * ((mainT k sch F + 1) * (encLen F + 2 ^ betaU k (sch (nVars F)) +
          sch (nVars F) + 2) ^ ((q + 1) * max d 1))) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha 2)
      _ = _ := by ring
  · rw [length_encodingOver, length_encWord]
    calc C₀ * (q * (8 * encLen F + c * (encLen F + 2 ^ betaU k (sch (nVars F)) + sch (nVars F) + 2) ^ d + 1) ^ q
          + 8 * encLen F + 1)
        ≤ C₀ * ((q * (c + 9) ^ q + 9) * (encLen F + 2 ^ betaU k (sch (nVars F)) + sch (nVars F) + 2) ^ ((q + 1) * max d 1)) :=
          Nat.mul_le_mul_left _ hb
      _ ≤ C₀ * ((q * (c + 9) ^ q + 9) ^ 2 * (encLen F + 2 ^ betaU k (sch (nVars F)) + sch (nVars F) + 2) ^ ((q + 1) * max d 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _))
      _ = _ := by ring

end RingCSP.Space2
