module

public import RingCSP.SpecLastA
public import RingCSP.Steps.S18Pieces
public import RingCSP.Rcsp.SqrtPhi

@[expose] public section

namespace RingCSP.LastA

open RingCSPSpec RingCSP.Rcsp RingCSPSpecLastA

theorem lem_piecesP : LemPiecesP := by
  have h0 : RingCSPSpecSteps.LemPieces := RingCSP.Steps.lemPieces
  obtain ⟨c₀, hc₀, F, -, hF⟩ := h0
  refine ⟨c₀, hc₀, ?_⟩
  intro lam hlam
  have hT := hF lam hlam (List.replicate (2 ^ (c₀ * lam)) ()) (by simp)
  generalize F (List.replicate (2 ^ (c₀ * lam)) (), lam) = t at hT
  unfold RingCSPSpecSteps.PiecesTable at hT
  obtain ⟨hL, hN1, hNle, hsum, hrow, hcol, hrank, hA, hfr, hhr, hfc, hhc⟩ := hT
  have h2l : ∀ m : ℕ, 1 ≤ m → 2 * m ≤ 2 ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · norm_num
      · have := ih (by omega)
        rw [pow_succ]
        omega
  have hexp : (2 * lam) ^ c₀ ≤ 2 ^ (c₀ * lam) := by
    calc (2 * lam) ^ c₀ ≤ (2 ^ lam) ^ c₀ := Nat.pow_le_pow_left (h2l lam hlam) c₀
      _ = 2 ^ (c₀ * lam) := by rw [← pow_mul, mul_comm]
  have hZ : (2 : ℤ) ^ ((2 * lam) ^ c₀) ≤ 2 ^ (2 ^ (c₀ * lam)) :=
    pow_le_pow_right₀ (by norm_num) hexp
  have hlam1 : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have hsum' : ∀ x y u v, x < 2 ^ lam → y < 2 ^ lam → u < 2 ^ lam → v < 2 ^ lam →
      ∑ θ : Fin t.N, t.Af θ.1 x y u v = if x = v ∧ y = u then 1 else 0 := fun x y u v hx hy hu hv =>
    (Fin.sum_univ_eq_sum_range (fun θ => t.Af θ x y u v) t.N).trans (hsum x y u v hx hy hu hv)
  have hrk : ∀ θ : Fin t.N, ((t.crf θ.1 + t.ccf θ.1 : ℕ) : ℝ) ≤
      2 * Real.sqrt 2 * (lam : ℝ) + (c₀ : ℝ) * Real.logb 2 (2 * (lam : ℝ)) := fun θ =>
    hrank θ.1 θ.2
  have hcle : ∀ θ : Fin t.N, ((t.crf θ.1 + t.ccf θ.1 : ℕ) : ℝ) ≤
      2 * Real.sqrt 2 * (lam : ℝ) + ((c₀ : ℕ) : ℝ) * phi (lam : ℝ) := fun θ => by
    have h2 := hrk θ
    have h3 : (c₀ : ℝ) * Real.logb 2 (2 * (lam : ℝ)) ≤ (c₀ : ℝ) * phi (lam : ℝ) :=
      mul_le_mul_of_nonneg_left (logb_two_mul_le_phi hlam1) (Nat.cast_nonneg _)
    linarith
  refine ⟨⟨t.N, hN1, hNle, fun θ => t.Af θ.1, fun θ => t.crf θ.1, fun θ => t.ccf θ.1,
    fun θ => t.frf θ.1, fun θ => t.hrf θ.1, fun θ => t.fcf θ.1, fun θ => t.hcf θ.1,
    hsum', hcle, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hrk⟩
  · intro θ x y u v hx hy hu hv
    exact hrow θ.1 θ.2 x y u v hx hy hu hv
  · intro θ x y u v hx hy hu hv
    exact hcol θ.1 θ.2 x y u v hx hy hu hv
  · intro θ x y u v
    exact le_of_lt (lt_of_lt_of_le (hA θ.1 θ.2 x y u v) hZ)
  · intro θ a b l
    exact le_of_lt (lt_of_lt_of_le (hfr θ.1 θ.2 a b l) hZ)
  · intro θ a b l
    exact le_of_lt (lt_of_lt_of_le (hhr θ.1 θ.2 a b l) hZ)
  · intro θ a b l
    exact le_of_lt (lt_of_lt_of_le (hfc θ.1 θ.2 a b l) hZ)
  · intro θ a b l
    exact le_of_lt (lt_of_lt_of_le (hhc θ.1 θ.2 a b l) hZ)

end RingCSP.LastA
