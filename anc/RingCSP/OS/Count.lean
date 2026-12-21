module

public import RingCSP.OS.Abs

@[expose] public section

namespace RingCSP.OS

open RingCSPSpecOaiSparsify

/-- The functions `Fin d → Bool` with at most `A` letters `true` (proof helper). -/
def Count_S (d A : ℕ) : Finset (Fin d → Bool) :=
  (Finset.univ : Finset (Fin d → Bool)).filter fun f => (List.ofFn f).count true ≤ A

theorem Count_cons (d : ℕ) (b : Bool) (g : Fin d → Bool) :
    (List.ofFn (Fin.cons b g : Fin (d + 1) → Bool)).count true
      = (List.ofFn g).count true + (if b then 1 else 0) := by
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  cases b <;> simp only [List.count_cons] <;> simp

theorem Count_mem (d A : ℕ) (b : Bool) (g : Fin d → Bool) :
    (Fin.cons b g : Fin (d + 1) → Bool) ∈ Count_S (d + 1) A ↔
      (List.ofFn g).count true + (if b then 1 else 0) ≤ A := by
  simp only [Count_S, Finset.mem_filter, Finset.mem_univ, true_and, Count_cons]

theorem Count_card_le (t : ℝ) (ht : 1 ≤ t) (d A : ℕ) :
    ((Count_S d A).card : ℝ) ≤ t ^ A * (1 + 1 / t) ^ d := by
  have tpos : 0 < t := by linarith
  have tne : t ≠ 0 := tpos.ne'
  have hx : (1 : ℝ) ≤ 1 + 1 / t := by
    have : (0 : ℝ) ≤ 1 / t := by positivity
    linarith
  induction d generalizing A with
  | zero =>
    have hc : (Count_S 0 A).card ≤ 1 :=
      Finset.card_le_one.mpr fun a _ b _ => Subsingleton.elim a b
    have hc' : ((Count_S 0 A).card : ℝ) ≤ 1 := by exact_mod_cast hc
    have h1 : (1 : ℝ) ≤ t ^ A := one_le_pow₀ ht
    simpa using hc'.trans h1
  | succ d ih =>
    rcases A with _ | A
    · have hsub : Count_S (d + 1) 0 ⊆
          (Count_S d 0).image (fun g : Fin d → Bool => (Fin.cons false g : Fin (d + 1) → Bool)) := by
        intro f hf
        obtain ⟨b, g, rfl⟩ : ∃ b g, f = (Fin.cons b g : Fin (d + 1) → Bool) :=
          ⟨f 0, Fin.tail f, (Fin.cons_self_tail f).symm⟩
        rw [Count_mem] at hf
        cases b
        · refine Finset.mem_image.mpr ⟨g, ?_, rfl⟩
          rw [if_neg Bool.false_ne_true, Nat.add_zero] at hf
          simp only [Count_S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hf
        · rw [if_pos rfl] at hf
          omega
      have hc : (Count_S (d + 1) 0).card ≤ (Count_S d 0).card :=
        (Finset.card_le_card hsub).trans Finset.card_image_le
      have hcR : ((Count_S (d + 1) 0).card : ℝ) ≤ (Count_S d 0).card := by exact_mod_cast hc
      have h0 := ih 0
      simp only [pow_zero, one_mul] at h0 ⊢
      calc ((Count_S (d + 1) 0).card : ℝ) ≤ (Count_S d 0).card := hcR
        _ ≤ (1 + 1 / t) ^ d := h0
        _ ≤ (1 + 1 / t) ^ (d + 1) := pow_le_pow_right₀ hx (Nat.le_succ d)
    · have hsub : Count_S (d + 1) (A + 1) ⊆
          (Count_S d (A + 1)).image (fun g : Fin d → Bool => (Fin.cons false g : Fin (d + 1) → Bool)) ∪
          (Count_S d A).image (fun g : Fin d → Bool => (Fin.cons true g : Fin (d + 1) → Bool)) := by
        intro f hf
        obtain ⟨b, g, rfl⟩ : ∃ b g, f = (Fin.cons b g : Fin (d + 1) → Bool) :=
          ⟨f 0, Fin.tail f, (Fin.cons_self_tail f).symm⟩
        rw [Count_mem] at hf
        cases b
        · apply Finset.mem_union_left
          refine Finset.mem_image.mpr ⟨g, ?_, rfl⟩
          rw [if_neg Bool.false_ne_true, Nat.add_zero] at hf
          simp only [Count_S, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · apply Finset.mem_union_right
          refine Finset.mem_image.mpr ⟨g, ?_, rfl⟩
          rw [if_pos rfl] at hf
          simp only [Count_S, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
      have hc : (Count_S (d + 1) (A + 1)).card ≤ (Count_S d (A + 1)).card + (Count_S d A).card :=
        (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
          (add_le_add Finset.card_image_le Finset.card_image_le))
      have hcR : ((Count_S (d + 1) (A + 1)).card : ℝ) ≤
          (Count_S d (A + 1)).card + (Count_S d A).card := by exact_mod_cast hc
      have h1 := ih (A + 1)
      have h2 := ih A
      have he : t ^ (A + 1) * (1 + 1 / t) = t ^ (A + 1) + t ^ A := by
        field_simp
        ring
      calc ((Count_S (d + 1) (A + 1)).card : ℝ)
          ≤ t ^ (A + 1) * (1 + 1 / t) ^ d + t ^ A * (1 + 1 / t) ^ d := by linarith
        _ = t ^ (A + 1) * (1 + 1 / t) * (1 + 1 / t) ^ d := by rw [he]; ring
        _ = t ^ (A + 1) * (1 + 1 / t) ^ (d + 1) := by rw [pow_succ]; ring

/-- One width (length `j`) of the address set of `nodeCount`. -/
theorem Count_level (br : CNF → Option (CNF × CNF)) (G : CNF) (L A : ℕ) (t : ℝ) (ht : 1 ≤ t)
    (h : ∀ w H, nodeAt br G w = some H → w.length ≤ L ∧ w.count true ≤ A) (j : ℕ) :
    ((((Finset.univ : Finset (Fin j → Bool)).image List.ofFn).filter
        fun w => (nodeAt br G w).isSome).card : ℝ)
      ≤ if j ≤ L then t ^ A * (1 + 1 / t) ^ L else 0 := by
  have tpos : 0 < t := by linarith
  have hx : (1 : ℝ) ≤ 1 + 1 / t := by
    have : (0 : ℝ) ≤ 1 / t := by positivity
    linarith
  split_ifs with hjL
  · have hsub : ((Finset.univ : Finset (Fin j → Bool)).image List.ofFn).filter
        (fun w => (nodeAt br G w).isSome) ⊆ (Count_S j A).image List.ofFn := by
      intro w hw
      rw [Finset.mem_filter, Finset.mem_image] at hw
      obtain ⟨⟨f, _, rfl⟩, hs⟩ := hw
      obtain ⟨H, hH⟩ := Option.isSome_iff_exists.mp hs
      have hcount := (h _ H hH).2
      refine Finset.mem_image.mpr ⟨f, ?_, rfl⟩
      simp only [Count_S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hcount
    have hc := (Finset.card_le_card hsub).trans (Finset.card_image_le (s := Count_S j A) (f := List.ofFn))
    have hcR : ((((Finset.univ : Finset (Fin j → Bool)).image List.ofFn).filter
        fun w => (nodeAt br G w).isSome).card : ℝ) ≤ ((Count_S j A).card : ℝ) := by
      exact_mod_cast hc
    have hN := Count_card_le t ht j A
    have hpow : (1 + 1 / t) ^ j ≤ (1 + 1 / t) ^ L := pow_le_pow_right₀ hx hjL
    have hT : (0 : ℝ) ≤ t ^ A := by positivity
    calc _ ≤ ((Count_S j A).card : ℝ) := hcR
      _ ≤ t ^ A * (1 + 1 / t) ^ j := hN
      _ ≤ t ^ A * (1 + 1 / t) ^ L := mul_le_mul_of_nonneg_left hpow hT
  · have hempty : ((Finset.univ : Finset (Fin j → Bool)).image List.ofFn).filter
        (fun w => (nodeAt br G w).isSome) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w hw
      rw [Finset.mem_image] at hw
      obtain ⟨f, _, rfl⟩ := hw
      intro hs
      obtain ⟨H, hH⟩ := Option.isSome_iff_exists.mp hs
      have hlen := (h _ H hH).1
      simp only [List.length_ofFn] at hlen
      exact hjL hlen
    rw [hempty]
    simp

theorem nodeCount_le (br : CNF → Option (CNF × CNF)) (G : CNF) (D L A t : ℕ) (ht : 1 ≤ t)
    (h : ∀ w H, nodeAt br G w = some H → w.length ≤ L ∧ w.count true ≤ A) :
    (nodeCount br G D : ℝ) ≤ (L + 1) * (t : ℝ) ^ A * (1 + 1 / (t : ℝ)) ^ L := by
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hc : (nodeCount br G D) ≤ ∑ j ∈ Finset.range (D + 1),
      ((((Finset.univ : Finset (Fin j → Bool)).image List.ofFn).filter
        fun w => (nodeAt br G w).isSome).card) := by
    unfold nodeCount
    rw [Finset.filter_biUnion]
    exact Finset.card_biUnion_le
  have hR : (nodeCount br G D : ℝ) ≤ ∑ j ∈ Finset.range (D + 1),
      ((((Finset.univ : Finset (Fin j → Bool)).image List.ofFn).filter
        fun w => (nodeAt br G w).isSome).card : ℝ) := by
    exact_mod_cast hc
  have hsum : ∑ j ∈ Finset.range (D + 1),
      ((((Finset.univ : Finset (Fin j → Bool)).image List.ofFn).filter
        fun w => (nodeAt br G w).isSome).card : ℝ)
      ≤ ∑ j ∈ Finset.range (D + 1),
        (if j ≤ L then (t : ℝ) ^ A * (1 + 1 / (t : ℝ)) ^ L else 0) :=
    Finset.sum_le_sum fun j _ => Count_level br G L A t htR h j
  have hfilt : ∑ j ∈ Finset.range (D + 1),
      (if j ≤ L then (t : ℝ) ^ A * (1 + 1 / (t : ℝ)) ^ L else 0)
      = (((Finset.range (D + 1)).filter fun j => j ≤ L).card : ℝ) *
          ((t : ℝ) ^ A * (1 + 1 / (t : ℝ)) ^ L) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.range (D + 1)).filter fun j => j ≤ L).card ≤ L + 1 := by
    have hsub : (Finset.range (D + 1)).filter (fun j => j ≤ L) ⊆ Finset.range (L + 1) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      omega
    have := Finset.card_le_card hsub
    simpa using this
  have hcardR : (((Finset.range (D + 1)).filter fun j => j ≤ L).card : ℝ) ≤ (L : ℝ) + 1 := by
    exact_mod_cast hcard
  have hnn : (0 : ℝ) ≤ (t : ℝ) ^ A * (1 + 1 / (t : ℝ)) ^ L := by
    have : (0 : ℝ) < t := by linarith
    positivity
  calc (nodeCount br G D : ℝ)
      ≤ ∑ j ∈ Finset.range (D + 1),
        ((((Finset.univ : Finset (Fin j → Bool)).image List.ofFn).filter
          fun w => (nodeAt br G w).isSome).card : ℝ) := hR
    _ ≤ _ := hsum
    _ = (((Finset.range (D + 1)).filter fun j => j ≤ L).card : ℝ) *
          ((t : ℝ) ^ A * (1 + 1 / (t : ℝ)) ^ L) := hfilt
    _ ≤ ((L : ℝ) + 1) * ((t : ℝ) ^ A * (1 + 1 / (t : ℝ)) ^ L) :=
          mul_le_mul_of_nonneg_right hcardR hnn
    _ = (L + 1) * (t : ℝ) ^ A * (1 + 1 / (t : ℝ)) ^ L := by ring

end RingCSP.OS
