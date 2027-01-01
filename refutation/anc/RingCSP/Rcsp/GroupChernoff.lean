module

public import RingCSP.Rcsp.Chernoff

@[expose] public section

namespace RingCSP.Rcsp

private lemma grouping_chernoff_card_biUnion {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ}
    {I : Type} [Fintype I] (F : I → Finset (ι → Fin K)) (M : ℝ)
    (hM : ∀ i, ((F i).card : ℝ) ≤ M) :
    (((Finset.univ : Finset I).biUnion F).card : ℝ) ≤ (Fintype.card I : ℝ) * M := by
  have h1 : ((Finset.univ : Finset I).biUnion F).card ≤ ∑ i : I, (F i).card :=
    Finset.card_biUnion_le
  have h2 : (((Finset.univ : Finset I).biUnion F).card : ℝ) ≤ ∑ i : I, ((F i).card : ℝ) := by
    exact_mod_cast h1
  calc (((Finset.univ : Finset I).biUnion F).card : ℝ) ≤ ∑ i : I, ((F i).card : ℝ) := h2
    _ ≤ ∑ _i : I, M := Finset.sum_le_sum fun i _ => hM i
    _ = (Fintype.card I : ℝ) * M := by simp

private lemma grouping_chernoff_sum_div {ι : Type} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i) / c = ∑ i ∈ s, f i / c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem grouping_chernoff {ι : Type} [Fintype ι] [DecidableEq ι] (K : ℕ) (hK : 1 ≤ K)
    (hg : 2 ≤ Fintype.card ι) (w : ι → ι → ℝ) (hsymm : ∀ a b, w a b = w b a)
    (hnn : ∀ a b, 0 ≤ w a b) (hdiag : ∀ a, w a a = 0) (P : ℝ) (hP0 : 0 < P)
    (hP : ∀ a, ∑ b, w a b ≤ P) (hR : ∀ a b, w a b ≤ P / Fintype.card ι) (ζ : ℝ) (hζ0 : 0 < ζ)
    (hζ1 : ζ ≤ 1)
    (hG2 : 2 * (Fintype.card ι : ℝ) * K * Real.exp (-(ζ ^ 2 * Fintype.card ι / (4 * K))) < 1) :
    ∃ π : ι → Fin K,
      (∀ A, ((Finset.univ.filter fun a => π a = A).card : ℝ) < (1 + ζ) * Fintype.card ι / K) ∧
      ∀ A A', ∑ a, ∑ b, (if π a = A ∧ π b = A' then w a b else 0) <
        ((∑ a, ∑ b, w a b) + 3 * ζ * Fintype.card ι * P) / (K : ℝ) ^ 2 := by
  have hgpos : (0:ℝ) < Fintype.card ι := by
    have : 0 < Fintype.card ι := by omega
    exact_mod_cast this
  have hKpos : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hg2 : (2:ℝ) ≤ Fintype.card ι := by exact_mod_cast hg
  have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
  have hPne : P ≠ 0 := hP0.ne'
  have hgne : (Fintype.card ι : ℝ) ≠ 0 := hgpos.ne'
  set E : ℝ := Real.exp (-(ζ ^ 2 * Fintype.card ι / (4 * K))) with hE
  have hU : ∑ a, ∑ b, w a b ≤ (Fintype.card ι : ℝ) * P := by
    calc ∑ a, ∑ b, w a b ≤ ∑ _a : ι, P := Finset.sum_le_sum fun a _ => hP a
      _ = (Fintype.card ι : ℝ) * P := by simp
  have q1 : (ζ * (Fintype.card ι : ℝ) / K) ^ 2 / (4 * 1 * ((Fintype.card ι : ℝ) / K))
      = ζ ^ 2 * (Fintype.card ι : ℝ) / (4 * K) := by
    field_simp
  have q2 : (ζ * (Fintype.card ι : ℝ) * P / K) ^ 2 / (4 * P * ((Fintype.card ι : ℝ) * P / K))
      = ζ ^ 2 * (Fintype.card ι : ℝ) / (4 * K) := by
    field_simp
  have q3 : (ζ * P / K) ^ 2 / (4 * (P / (Fintype.card ι : ℝ)) * (P / K))
      = ζ ^ 2 * (Fintype.card ι : ℝ) / (4 * K) := by
    field_simp
  -- the three families of bad maps
  obtain ⟨F1, hF1⟩ : ∃ F : Fin K → Finset (ι → Fin K), ∀ A, F A =
      (Finset.univ : Finset (ι → Fin K)).filter fun χ =>
        (∑ _b : ι, (1:ℝ)) / K + ζ * Fintype.card ι / K ≤ ∑ b, if χ b = A then (1:ℝ) else 0 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ F : Fin K → Finset (ι → Fin K), ∀ A, F A =
      (Finset.univ : Finset (ι → Fin K)).filter fun χ =>
        (∑ b, ∑ b', w b b') / K + ζ * Fintype.card ι * P / K ≤
          ∑ b, if χ b = A then ∑ b', w b b' else 0 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨F3, hF3⟩ : ∃ F : ι × Fin K → Finset (ι → Fin K), ∀ p, F p =
      (Finset.univ : Finset (ι → Fin K)).filter fun χ =>
        (∑ b, w p.1 b) / K + ζ * P / K ≤ ∑ b, if χ b = p.2 then w p.1 b else 0 :=
    ⟨_, fun _ => rfl⟩
  have hE1 : ∀ A : Fin K, ((F1 A).card : ℝ) ≤ (K : ℝ) ^ Fintype.card ι * E := by
    intro A
    rw [hF1]
    have h := chernoff_count K hK A (fun _ : ι => (1:ℝ)) (fun _ => zero_le_one) 1 one_pos
      (fun _ => le_rfl) ((Fintype.card ι : ℝ) / K) (ζ * Fintype.card ι / K)
      (div_pos (mul_pos hζ0 hgpos) hKpos)
      (div_le_div_of_nonneg_right (mul_le_of_le_one_left hgpos.le hζ1) hKpos.le) (by simp)
    rw [q1] at h
    rw [hE]
    exact h
  have hE2 : ∀ A : Fin K, ((F2 A).card : ℝ) ≤ (K : ℝ) ^ Fintype.card ι * E := by
    intro A
    rw [hF2]
    have h := chernoff_count K hK A (fun b => ∑ b', w b b') (fun b => Finset.sum_nonneg fun b' _ => hnn b b')
      P hP0 (fun b => hP b) ((Fintype.card ι : ℝ) * P / K) (ζ * Fintype.card ι * P / K)
      (div_pos (mul_pos (mul_pos hζ0 hgpos) hP0) hKpos)
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hgpos.le hζ1) hP0.le) hKpos.le)
      (div_le_div_of_nonneg_right hU hKpos.le)
    rw [q2] at h
    rw [hE]
    exact h
  have hE3 : ∀ p : ι × Fin K, ((F3 p).card : ℝ) ≤ (K : ℝ) ^ Fintype.card ι * E := by
    rintro ⟨a, A⟩
    rw [hF3]
    have h := chernoff_count K hK A (fun b => w a b) (fun b => hnn a b)
      (P / (Fintype.card ι : ℝ)) (div_pos hP0 hgpos) (fun b => hR a b) (P / K) (ζ * P / K)
      (div_pos (mul_pos hζ0 hP0) hKpos)
      (div_le_div_of_nonneg_right (mul_le_of_le_one_left hP0.le hζ1) hKpos.le)
      (div_le_div_of_nonneg_right (hP a) hKpos.le)
    rw [q3] at h
    rw [hE]
    exact h
  -- counting the union of bad sets
  have hB1 := grouping_chernoff_card_biUnion F1 _ hE1
  have hB2 := grouping_chernoff_card_biUnion F2 _ hE2
  have hB3 := grouping_chernoff_card_biUnion F3 _ hE3
  rw [Fintype.card_fin] at hB1 hB2
  rw [Fintype.card_prod, Fintype.card_fin] at hB3
  push_cast at hB3
  set B1 := (Finset.univ : Finset (Fin K)).biUnion F1 with hB1def
  set B2 := (Finset.univ : Finset (Fin K)).biUnion F2 with hB2def
  set B3 := (Finset.univ : Finset (ι × Fin K)).biUnion F3 with hB3def
  set Bad := B1 ∪ B2 ∪ B3 with hBaddef
  have hBad : (Bad.card : ℝ) ≤ (B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) := by
    have : Bad.card ≤ B1.card + B2.card + B3.card :=
      le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    exact_mod_cast this
  have hNpos : (0:ℝ) < (K : ℝ) ^ Fintype.card ι := pow_pos hKpos _
  have hMnn : (0:ℝ) ≤ (K : ℝ) ^ Fintype.card ι * E := mul_nonneg hNpos.le (Real.exp_pos _).le
  have hkey : (Bad.card : ℝ) < (K : ℝ) ^ Fintype.card ι := by
    have h2 : ((K:ℝ) + K + (Fintype.card ι : ℝ) * K) * ((K : ℝ) ^ Fintype.card ι * E)
        ≤ 2 * (Fintype.card ι : ℝ) * K * ((K : ℝ) ^ Fintype.card ι * E) := by
      refine mul_le_mul_of_nonneg_right ?_ hMnn
      nlinarith [mul_nonneg (sub_nonneg.2 hg2) hKpos.le]
    have h3 : 2 * (Fintype.card ι : ℝ) * K * ((K : ℝ) ^ Fintype.card ι * E)
        = (K : ℝ) ^ Fintype.card ι * (2 * (Fintype.card ι : ℝ) * K * E) := by ring
    have h4 : (K : ℝ) ^ Fintype.card ι * (2 * (Fintype.card ι : ℝ) * K * E)
        < (K : ℝ) ^ Fintype.card ι * 1 := mul_lt_mul_of_pos_left hG2 hNpos
    nlinarith
  have hcardK : (((Finset.univ : Finset (ι → Fin K))).card : ℝ) = (K : ℝ) ^ Fintype.card ι := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    norm_num
  have hlt : Bad.card < (Finset.univ : Finset (ι → Fin K)).card := by
    have : (Bad.card : ℝ) < ((Finset.univ : Finset (ι → Fin K)).card : ℝ) := by
      rw [hcardK]; exact hkey
    exact_mod_cast this
  obtain ⟨χ, -, hχ⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have m1 : ∀ A : Fin K, ¬ ((∑ _b : ι, (1:ℝ)) / K + ζ * Fintype.card ι / K
      ≤ ∑ b, if χ b = A then (1:ℝ) else 0) := by
    intro A h
    apply hχ
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨A, Finset.mem_univ _, ?_⟩))
    rw [hF1]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
  have m2 : ∀ A : Fin K, ¬ ((∑ b, ∑ b', w b b') / K + ζ * Fintype.card ι * P / K
      ≤ ∑ b, if χ b = A then ∑ b', w b b' else 0) := by
    intro A h
    apply hχ
    refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨A, Finset.mem_univ _, ?_⟩))
    rw [hF2]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
  have m3 : ∀ (a : ι) (A : Fin K), ¬ ((∑ b, w a b) / K + ζ * P / K
      ≤ ∑ b, if χ b = A then w a b else 0) := by
    intro a A h
    apply hχ
    refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(a, A), Finset.mem_univ _, ?_⟩)
    rw [hF3]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
  have hN : ∀ A : Fin K, ∑ a, (if χ a = A then (1:ℝ) else 0) < (1 + ζ) * Fintype.card ι / K := by
    intro A
    have h := not_le.mp (m1 A)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    have e : (1 + ζ) * (Fintype.card ι : ℝ) / K
        = (Fintype.card ι : ℝ) / K + ζ * Fintype.card ι / K := by ring
    rw [e]
    exact h
  refine ⟨χ, fun A => ?_, fun A A' => ?_⟩
  · have e : ((Finset.univ.filter fun a => χ a = A).card : ℝ)
        = ∑ a, (if χ a = A then (1:ℝ) else 0) := by
      rw [Finset.sum_boole]
    rw [e]
    exact hN A
  · have hL : ∀ a, (∑ b, if χ a = A ∧ χ b = A' then w a b else 0)
        = if χ a = A then ∑ b, (if χ b = A' then w a b else 0) else 0 := by
      intro a
      by_cases h : χ a = A <;> simp [h]
    rw [Finset.sum_congr rfl fun a _ => hL a]
    have hs1 : ∑ b, (if χ b = A then ∑ b', w b b' else 0)
        < ((∑ a, ∑ b, w a b) + ζ * Fintype.card ι * P) / K := by
      rw [add_div]
      exact not_le.mp (m2 A)
    have hA1 : (∑ b, (if χ b = A then ∑ b', w b b' else 0)) / K
        < ((∑ a, ∑ b, w a b) + ζ * Fintype.card ι * P) / (K : ℝ) ^ 2 := by
      calc (∑ b, (if χ b = A then ∑ b', w b b' else 0)) / K
          < (((∑ a, ∑ b, w a b) + ζ * Fintype.card ι * P) / K) / K :=
            div_lt_div_of_pos_right hs1 hKpos
        _ = ((∑ a, ∑ b, w a b) + ζ * Fintype.card ι * P) / (K : ℝ) ^ 2 := by ring
    have hA2 : ζ * P / K * (∑ a, (if χ a = A then (1:ℝ) else 0))
        ≤ ζ * P / K * ((1 + ζ) * Fintype.card ι / K) :=
      mul_le_mul_of_nonneg_left (hN A).le (div_nonneg (mul_nonneg hζ0.le hP0.le) hKpos.le)
    have hA3 : ζ * P / K * ((1 + ζ) * Fintype.card ι / K)
        ≤ 2 * ζ * Fintype.card ι * P / (K : ℝ) ^ 2 := by
      have e : ζ * P / K * ((1 + ζ) * Fintype.card ι / K)
          = (1 + ζ) * ζ * Fintype.card ι * P / (K : ℝ) ^ 2 := by ring
      rw [e]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith [mul_nonneg (mul_nonneg hζ0.le (sub_nonneg.2 hζ1)) (mul_nonneg hgpos.le hP0.le)]
    have hterm : ∀ a, (if χ a = A then ∑ b, (if χ b = A' then w a b else 0) else 0)
        ≤ (if χ a = A then ((∑ b, w a b) / K + ζ * P / K) else 0) := by
      intro a
      by_cases h : χ a = A
      · simp only [if_pos h]
        exact (not_le.mp (m3 a A')).le
      · simp [h]
    have hsum1 : ∑ a, (if χ a = A then ∑ b, (if χ b = A' then w a b else 0) else 0)
        ≤ ∑ a, (if χ a = A then ((∑ b, w a b) / K + ζ * P / K) else 0) :=
      Finset.sum_le_sum fun a _ => hterm a
    have hsplit : ∑ a, (if χ a = A then ((∑ b, w a b) / K + ζ * P / K) else 0)
        = (∑ a, (if χ a = A then ∑ b, w a b else 0)) / K
          + ζ * P / K * (∑ a, (if χ a = A then (1:ℝ) else 0)) := by
      rw [Finset.mul_sum, grouping_chernoff_sum_div, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      split_ifs <;> ring
    have hid : ((∑ a, ∑ b, w a b) + 3 * ζ * Fintype.card ι * P) / (K : ℝ) ^ 2
        = ((∑ a, ∑ b, w a b) + ζ * Fintype.card ι * P) / (K : ℝ) ^ 2
          + 2 * ζ * Fintype.card ι * P / (K : ℝ) ^ 2 := by ring
    linarith [hsum1, hsplit, hA1, hA2, hA3, hid]

end RingCSP.Rcsp
