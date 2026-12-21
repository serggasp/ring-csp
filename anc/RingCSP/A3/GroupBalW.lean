module

public import RingCSP.A3.A3Defs
public import RingCSP.A3.HoeffTail
public import RingCSP.A3.BalMaps

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms

private lemma gbw_bad_card {ι : Type} [Fintype ι] [DecidableEq ι] (K : ℕ) (hK : 1 ≤ K)
    (hdiv : K ∣ Fintype.card ι) (hm : 1 ≤ Fintype.card ι / K) (x : ι → ℝ) (R : ℝ) (hR : 0 < R)
    (hx0 : ∀ b, 0 ≤ x b) (hxR : ∀ b, x b ≤ R) (t : ℝ) (ht : 0 < t) (A : Fin K) :
    (((balMaps ι K).filter fun π => ((Fintype.card ι / K : ℕ) : ℝ) *
        ((∑ b, x b) / (Fintype.card ι : ℕ)) + t ≤
        ∑ b ∈ Finset.univ.filter (fun a => π a = A), x b).card : ℝ) ≤
      ((balMaps ι K).card : ℝ) *
        Real.exp (-(2 * t ^ 2 / (((Fintype.card ι / K : ℕ) : ℝ) * R ^ 2))) := by
  have hf := balMaps_fiber K hK hdiv A
    (fun U => ((Fintype.card ι / K : ℕ) : ℝ) * ((∑ b, x b) / (Fintype.card ι : ℕ)) + t ≤
      ∑ b ∈ U, x b)
  have ht' := tail_wor x R hR hx0 hxR Finset.univ (Fintype.card ι / K) hm
    (by rw [Finset.card_univ]; exact Nat.div_le_self _ _) t ht
  rw [Finset.card_univ] at ht'
  have hpos : (0:ℝ) < ((Fintype.card ι).choose (Fintype.card ι / K) : ℕ) := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self _ _)
  refine le_of_mul_le_mul_right ?_ hpos
  rw [hf]
  calc ((balMaps ι K).card : ℝ) * _ ≤ ((balMaps ι K).card : ℝ) *
        (((Fintype.card ι).choose (Fintype.card ι / K) : ℝ) *
          Real.exp (-(2 * t ^ 2 / (((Fintype.card ι / K : ℕ) : ℝ) * R ^ 2)))) :=
        mul_le_mul_of_nonneg_left ht' (by positivity)
    _ = _ := by ring

theorem lem_grouping_balanced_w : LemGroupingBalancedW := by
  intro ι _ _ K w ζ P hg hK hdiv hζ hζ1 hP hlog hsym hw0 hdiag hrow hent
  set g := Fintype.card ι with hgdef
  set m := g / K with hmdef
  have hKpos : (0:ℝ) < K := by exact_mod_cast hK
  have hgpos : (0:ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hmK : (m : ℝ) * K = g := by
    rw [hmdef]; exact_mod_cast Nat.div_mul_cancel hdiv
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso; rw [h] at hmK; simp at hmK; linarith
    · exact h
  have hmpos : (0:ℝ) < m := by exact_mod_cast hm1
  set c : ι → ℝ := fun a => ∑ b, w a b with hc
  set B := balMaps ι K with hBdef
  have hBne : B.Nonempty := balMaps_nonempty K hK hdiv
  have hexp : Real.exp (-(2 * ζ ^ 2 * g / K)) ≤ 1 / (2 * g * K) := by
    have h2 : Real.log (2 * g * K) ≤ 2 * ζ ^ 2 * g / K := by
      rw [le_div_iff₀ hKpos]; linarith [hlog]
    calc Real.exp (-(2 * ζ ^ 2 * g / K)) ≤ Real.exp (-Real.log (2 * g * K)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = 1 / (2 * g * K) := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]; simp
  let bad1 : Fin K → Finset (ι → Fin K) := fun A => B.filter fun π =>
    (m : ℝ) * ((∑ b, c b) / (g : ℕ)) + ζ * g * P / K ≤
      ∑ b ∈ Finset.univ.filter (fun a => π a = A), c b
  let bad2 : ι × Fin K → Finset (ι → Fin K) := fun p => B.filter fun π =>
    (m : ℝ) * ((∑ b, w p.1 b) / (g : ℕ)) + ζ * P / K ≤
      ∑ b ∈ Finset.univ.filter (fun a => π a = p.2), w p.1 b
  have hb1 : ∀ A, ((bad1 A).card : ℝ) ≤ B.card / (2 * g * K) := by
    intro A
    have := gbw_bad_card K hK hdiv hm1 c P hP (fun a => Finset.sum_nonneg fun b _ => hw0 a b)
      hrow (ζ * g * P / K) (by positivity) A
    have he : 2 * (ζ * g * P / K) ^ 2 / ((m : ℝ) * P ^ 2) = 2 * ζ ^ 2 * g / K := by
      rw [← hmK]; field_simp
    rw [he] at this
    calc _ ≤ _ := this
      _ ≤ (B.card : ℝ) * (1 / (2 * g * K)) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by ring
  have hb2 : ∀ p, ((bad2 p).card : ℝ) ≤ B.card / (2 * g * K) := by
    intro p
    have := gbw_bad_card K hK hdiv hm1 (w p.1) (P / g) (by positivity) (hw0 p.1) (hent p.1)
      (ζ * P / K) (by positivity) p.2
    have he : 2 * (ζ * P / K) ^ 2 / ((m : ℝ) * (P / g) ^ 2) = 2 * ζ ^ 2 * g / K := by
      rw [← hmK]; field_simp
    rw [he] at this
    calc _ ≤ _ := this
      _ ≤ (B.card : ℝ) * (1 / (2 * g * K)) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by ring
  have hcard : (Finset.univ.biUnion bad1 ∪ Finset.univ.biUnion bad2).card < B.card := by
    have h1 : ((Finset.univ.biUnion bad1).card : ℝ) ≤ K * (B.card / (2 * g * K)) := by
      calc ((Finset.univ.biUnion bad1).card : ℝ) ≤ ((∑ A, (bad1 A).card : ℕ) : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _A : Fin K, (B.card : ℝ) / (2 * g * K) := by
            push_cast; exact Finset.sum_le_sum fun A _ => hb1 A
        _ = _ := by simp
    have h2 : ((Finset.univ.biUnion bad2).card : ℝ) ≤ (g * K) * (B.card / (2 * g * K)) := by
      calc ((Finset.univ.biUnion bad2).card : ℝ) ≤ ((∑ p, (bad2 p).card : ℕ) : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _p : ι × Fin K, (B.card : ℝ) / (2 * g * K) := by
            push_cast; exact Finset.sum_le_sum fun p _ => hb2 p
        _ = _ := by simp [hgdef]
    have hBpos : (0:ℝ) < B.card := by exact_mod_cast hBne.card_pos
    have hg2 : (2:ℝ) ≤ g := by exact_mod_cast hg
    have : ((Finset.univ.biUnion bad1 ∪ Finset.univ.biUnion bad2).card : ℝ) < B.card := by
      calc ((Finset.univ.biUnion bad1 ∪ Finset.univ.biUnion bad2).card : ℝ)
          ≤ ((Finset.univ.biUnion bad1).card : ℝ) + (Finset.univ.biUnion bad2).card := by
            exact_mod_cast Finset.card_union_le _ _
        _ ≤ K * (B.card / (2 * g * K)) + (g * K) * (B.card / (2 * g * K)) := add_le_add h1 h2
        _ = B.card * (1 + g) / (2 * g) := by field_simp
        _ < B.card := by rw [div_lt_iff₀ (by positivity)]; nlinarith
    exact_mod_cast this
  obtain ⟨π, hπB, hπbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨π, (Finset.mem_filter.mp hπB).2, ?_⟩
  have hg1 : ∀ A, ∑ b ∈ Finset.univ.filter (fun a => π a = A), c b <
      (m : ℝ) * ((∑ b, c b) / (g : ℕ)) + ζ * g * P / K := by
    intro A; by_contra h; rw [not_lt] at h; apply hπbad; apply Finset.mem_union_left
    exact Finset.mem_biUnion.mpr ⟨A, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hπB, h⟩⟩
  have hg2 : ∀ a A', ∑ b ∈ Finset.univ.filter (fun b => π b = A'), w a b <
      (m : ℝ) * ((∑ b, w a b) / (g : ℕ)) + ζ * P / K := by
    intro a A'; by_contra h; rw [not_lt] at h; apply hπbad; apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨(a, A'), Finset.mem_univ _, Finset.mem_filter.mpr ⟨hπB, h⟩⟩
  intro A A'
  have hcardA : ((Finset.univ.filter fun a => π a = A).card : ℝ) = m := by
    exact_mod_cast (Finset.mem_filter.mp hπB).2 A
  rw [show (∑ a, ∑ b, (if π a = A ∧ π b = A' then w a b else 0)) =
      ∑ a ∈ Finset.univ.filter (fun a => π a = A),
        ∑ b ∈ Finset.univ.filter (fun b => π b = A'), w a b by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_filter]; split_ifs with h <;> simp [h]]
  calc _ ≤ ∑ a ∈ Finset.univ.filter (fun a => π a = A),
        ((m : ℝ) * (c a / (g : ℕ)) + ζ * P / K) :=
        Finset.sum_le_sum fun a _ => (hg2 a A').le
    _ = (m : ℝ) * ((∑ a ∈ Finset.univ.filter (fun a => π a = A), c a) / (g : ℕ)) +
          m * (ζ * P / K) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcardA, ← Finset.mul_sum,
          ← Finset.sum_div]
    _ ≤ (m : ℝ) * (((m : ℝ) * ((∑ b, c b) / (g : ℕ)) + ζ * g * P / K) / (g : ℕ)) +
          m * (ζ * P / K) := by
        gcongr; exact (hg1 A).le
    _ = _ := by rw [← hmK]; field_simp; ring

end RingCSP.A3
