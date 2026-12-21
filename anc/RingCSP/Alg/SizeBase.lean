module

public import RingCSP.Alg.SizeComb

@[expose] public section

namespace RingCSP.Alg

open RingCSP.Rcsp RingCSP.Front

private lemma sizeBase_prod_le_aux (l : List ℕ) (M : ℕ) (h : ∀ x ∈ l, x ≤ M) :
    l.prod ≤ M ^ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.prod_cons, List.length_cons, pow_succ]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    calc x * xs.prod ≤ M * M ^ xs.length := Nat.mul_le_mul hx hxs
      _ = M ^ xs.length * M := by ring

private lemma sizeBase_mem_pairs {N : ℕ} {e : ℕ × ℕ} (h : e ∈ pairs N) : e.1 < N ∧ e.2 < N := by
  obtain ⟨a, b⟩ := e
  simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq, Prod.mk.injEq] at h
  obtain ⟨a', ha', b', ⟨hb', hab⟩, h1, h2⟩ := h
  subst h1; subst h2
  exact ⟨ha', hb'⟩

private lemma sizeBase_pairs_length : (pairs 256).length = 32640 := by
  decide +kernel

/-- The number of brute-force assignments at level `0`. -/
theorem bf_card_le (fr : Frame) (lam : ℕ) (hK : fr.K = 256)
    (hle : ∀ a b, a < fr.K → b < fr.K → fr.d a b ≤ 2 ^ lam) :
    fr.shape.cdProd (fun _ => 0) 0 0 ≤ 2 ^ (32640 * lam) := by
  rw [shape_cdProd_eq]
  have hmem : ∀ x ∈ (pairs fr.K).map (fun e => fr.d e.1 e.2), x ≤ 2 ^ lam := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨h1, h2⟩ := sizeBase_mem_pairs he
    exact hle _ _ h1 h2
  refine (sizeBase_prod_le_aux _ _ hmem).trans ?_
  rw [List.length_map, hK, sizeBase_pairs_length, ← pow_mul, mul_comm]

/-- **`TAch 0`.** -/
theorem tach_zero : TAch 0 := by
  intro lam hlam fr ctx hK _ hle t ht
  have hK' : fr.K = 256 := by simpa [Kseq] using hK
  rw [ksOf_zero, List.tail_cons]
  have h1 := tsz_znf_brute_le [] fr ctx rfl t ht
  refine h1.trans ?_
  have hfl : ⌊kseq 0 * (2 : ℝ) ^ (eseq 0 * ((Kseq 0 : ℕ) : ℝ) ^ 2 * (lam : ℝ))⌋₊
      = 8 * 2 ^ (32768 * lam) := by
    have e1 : kseq 0 * (2 : ℝ) ^ (eseq 0 * ((Kseq 0 : ℕ) : ℝ) ^ 2 * (lam : ℝ))
        = ((8 * 2 ^ (32768 * lam) : ℕ) : ℝ) := by
      have e2 : eseq 0 * ((Kseq 0 : ℕ) : ℝ) ^ 2 * (lam : ℝ) = ((32768 * lam : ℕ) : ℝ) := by
        simp only [eseq, Kseq]
        push_cast
        ring
      rw [e2, Real.rpow_natCast]
      simp only [kseq]
      push_cast
      ring
    rw [e1, Nat.floor_natCast]
  rw [hfl, hK']
  have hB := bf_card_le fr lam hK' hle
  have hsplit : 2 ^ (32768 * lam) = 2 ^ (32640 * lam) * 2 ^ (128 * lam) := by
    rw [← pow_add]
    congr 1
    omega
  have hC : 2 ^ 7 ≤ 2 ^ (128 * lam) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [hsplit]
  have hB1 : 1 ≤ 2 ^ (32640 * lam) := Nat.one_le_two_pow
  generalize fr.shape.cdProd (fun _ => 0) 0 0 = P at hB ⊢
  generalize 2 ^ (32640 * lam) = B at hB hB1 ⊢
  generalize 2 ^ (128 * lam) = C at hC ⊢
  have hC' : 32 ≤ C := by norm_num at hC; omega
  have hPB : P * (1 + 256 * t) ≤ B * (1 + 256 * t) := Nat.mul_le_mul_right _ hB
  have h2 : 32 * (B * t) ≤ C * (B * t) := Nat.mul_le_mul_right _ hC'
  have h3 : B ≤ B * C := Nat.le_mul_of_pos_right _ (by omega)
  nlinarith [h2, h3, hB1, hPB]

end RingCSP.Alg
