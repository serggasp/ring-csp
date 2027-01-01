import PaperII.Proofs.Enc7Basic

namespace PaperII.Batch7.Proofs

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF

lemma part_count (J s : ℕ) (hJ : 0 < J) (g : Fin J) :
    (Finset.univ.filter fun i : Fin s => part J s i hJ i.2 = g).card ≤ s / J + 1 := by
  set S := Finset.univ.filter fun i : Fin s => part J s i hJ i.2 = g
  by_cases hne : S.Nonempty
  · obtain ⟨m, hm, hmin⟩ := S.exists_min_image (fun i => (i : ℕ)) hne
    have key : ∀ b ∈ S, (m : ℕ) ≤ b ∧ (b : ℕ) ≤ m + s / J := by
      intro b hb
      have hmb := hmin b hb
      refine ⟨hmb, ?_⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, part, Fin.ext_iff] at hb hm
      have hs : 0 < s := by have := b.2; omega
      have h1 : (g : ℕ) * s ≤ m * J := by rw [← hm]; exact Nat.div_mul_le_self _ _
      have h2 : b * J < ((g : ℕ) + 1) * s := by
        rw [← Nat.div_lt_iff_lt_mul hs, hb]; omega
      have h3 : ((b : ℕ) - m) * J ≤ s := by
        rw [Nat.sub_mul, Nat.sub_le_iff_le_add]; nlinarith
      have := (Nat.le_div_iff_mul_le hJ).2 h3
      omega
    have : S.card ≤ (Finset.Icc (m : ℕ) (m + s / J)).card := by
      rw [← Finset.card_image_of_injective S Fin.val_injective]
      apply Finset.card_le_card
      intro b hb
      simp only [Finset.mem_image] at hb
      obtain ⟨b, hb, rfl⟩ := hb
      simpa using key b hb
    simp only [Nat.card_Icc] at this
    generalize s / J = q at this ⊢
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp


lemma blkSize_le (x : RedInput) (g : Fin (J x)) :
    blkSize x g ≤ nV x / J x + nc x / J x + k x / J x + 3 := by
  unfold blkSize
  rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 := part_count (J x) (nV x) J_pos g
  have h2 := part_count (J x) (nc x) J_pos g
  have h3 := part_count (J x) (k x) J_pos g
  rw [Finset.card_filter] at h1 h2 h3
  simp only [blk]
  refine le_trans (Nat.add_le_add h1 (Nat.add_le_add h2 h3)) ?_
  omega

lemma J_real (x : RedInput) :
    ((x.Nfix : ℝ) + 1) / J x ≤ 2 * ((x.Nfix : ℝ) + 1) ^ ((3 : ℝ) / 4) := by
  set N : ℝ := (x.Nfix : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hJ1 : (1 : ℝ) ≤ J x := by exact_mod_cast J_pos
  have hJN : N ^ ((1 : ℝ) / 4) ≤ J x := by
    unfold J
    push_cast
    exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  set t : ℝ := (N + 1) ^ ((1 : ℝ) / 4)
  have ht0 : 0 ≤ t := Real.rpow_nonneg (by linarith) _
  have ht4 : t ^ 4 = N + 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hJ4 : N ≤ (J x : ℝ) ^ 4 := by
    have : (N ^ ((1 : ℝ) / 4)) ^ 4 = N := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN]; norm_num
    rw [← this]; exact pow_le_pow_left₀ (Real.rpow_nonneg hN _) hJN 4
  have hJ4' : (1 : ℝ) ≤ (J x : ℝ) ^ 4 := one_le_pow₀ hJ1
  have htJ : t ≤ 2 * J x := by
    have : t ^ 4 ≤ (2 * (J x : ℝ)) ^ 4 := by rw [ht4, mul_pow]; norm_num; linarith
    exact (pow_le_pow_iff_left₀ ht0 (by positivity) (by norm_num)).1 this
  have hsplit : N + 1 = (N + 1) ^ ((3 : ℝ) / 4) * t := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  rw [div_le_iff₀ (by linarith)]
  have : 0 ≤ (N + 1) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg (by linarith) _
  calc N + 1 = (N + 1) ^ ((3 : ℝ) / 4) * t := hsplit
    _ ≤ (N + 1) ^ ((3 : ℝ) / 4) * (2 * J x) := mul_le_mul_of_nonneg_left htJ this
    _ = _ := by ring

theorem encBlocksFixedM : PF.EncBlocksFixedM := by
  intro B C _ _
  set M : ℕ := (max B 2) ^ 2 with hMd
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
  refine ⟨26 * M + 3, by positivity, fun x hx => ⟨?_, fun g => ?_⟩⟩
  · have := card_cell x hx.1
    rw [← hMd] at this
    have : (Fintype.card (Cell x) : ℝ) ≤ M * (x.Nfix + 1) * 13 := by exact_mod_cast this
    nlinarith
  · have hb := blkSize_le x g
    have hc := card_cell x hx.1
    rw [← hMd] at hc
    simp only [Cell, Fintype.card_sum, Fintype.card_fin] at hc
    have hJpos : (0 : ℝ) < J x := by exact_mod_cast J_pos
    have e : ∀ s, ((s / J x : ℕ) : ℝ) ≤ (s : ℝ) / J x := fun s => Nat.cast_div_le
    have hb' : (blkSize x g : ℝ) ≤ ((nV x : ℝ) + nc x + k x) / J x + 3 := by
      have : (blkSize x g : ℝ) ≤ ((nV x / J x : ℕ) : ℝ) + ((nc x / J x : ℕ) : ℝ) +
          ((k x / J x : ℕ) : ℝ) + 3 := by exact_mod_cast hb
      have := e (nV x); have := e (nc x); have := e (k x)
      rw [add_div, add_div]; linarith
    have hc' : (nV x : ℝ) + (nc x + k x) ≤ M * ((x.Nfix : ℝ) + 1) * 13 := by exact_mod_cast hc
    have h2 : ((nV x : ℝ) + nc x + k x) / J x ≤ M * 13 * (((x.Nfix : ℝ) + 1) / J x) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hJpos]; linarith
    have h3 := J_real x
    have h4 : (1 : ℝ) ≤ ((x.Nfix : ℝ) + 1) ^ ((3 : ℝ) / 4) :=
      Real.one_le_rpow (by linarith [(Nat.cast_nonneg x.Nfix : (0:ℝ) ≤ _)]) (by norm_num)
    nlinarith

end PaperII.Batch7.Proofs

#print axioms PaperII.Batch7.Proofs.encBlocksFixedM

