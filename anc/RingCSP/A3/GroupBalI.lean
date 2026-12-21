module

public import RingCSP.A3.A3Defs
public import RingCSP.A3.GroupBalW

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms

private noncomputable def gbiW (S : Shape) (a b : Fin S.m) : ℝ :=
  if a = b then 0 else pairWidth S a b

private lemma gbi_width_nonneg (S : Shape) (x : Fin S.n) : 0 ≤ S.width x := by
  unfold Shape.width
  exact Real.logb_nonneg (by norm_num) (Nat.one_le_cast.mpr (S.dom_pos x))

private lemma gbi_two (S : Shape) (hS : ReadTwice S) (x : Fin S.n) :
    ∃ u v, u ≠ v ∧ ∀ a, x ∈ S.scope a ↔ a = u ∨ a = v := by
  obtain ⟨u, v, huv, h⟩ := Finset.card_eq_two.mp (hS x)
  refine ⟨u, v, huv, fun a => ?_⟩
  have := congrArg (a ∈ ·) h
  simpa using this

private lemma gbi_pairW (S : Shape) (a b : Fin S.m) :
    gbiW S a b = ∑ x, if a ≠ b ∧ x ∈ S.scope a ∧ x ∈ S.scope b then S.width x else 0 := by
  unfold gbiW pairWidth
  split_ifs with h
  · simp [h]
  · rw [← Finset.sum_filter]; congr 1; ext x; simp [h]

private lemma gbi_count (S : Shape) (x : Fin S.n) (u v : Fin S.m) (huv : u ≠ v)
    (hmem : ∀ a, x ∈ S.scope a ↔ a = u ∨ a = v) (F : Fin S.m → Fin S.m → ℝ) :
    ∑ a, ∑ b, (if a ≠ b ∧ x ∈ S.scope a ∧ x ∈ S.scope b then F a b else 0) = F u v + F v u := by
  simp only [hmem]
  rw [Fintype.sum_eq_add u v huv (by
    rintro a ⟨ha, hb⟩; apply Finset.sum_eq_zero; intro b _; exact (ite_eq_right_iff).2 fun h => absurd h (by tauto))]
  rw [Fintype.sum_eq_add u v huv (by rintro b ⟨ha, hb⟩; exact (ite_eq_right_iff).2 fun h => absurd h (by tauto)),
    Fintype.sum_eq_add u v huv (by rintro b ⟨ha, hb⟩; exact (ite_eq_right_iff).2 fun h => absurd h (by tauto))]
  simp [huv, Ne.symm huv]

private lemma gbi_main (S : Shape) (hS : ReadTwice S) (F : Fin S.m → Fin S.m → ℝ)
    (G : Fin S.n → ℝ) (hG : ∀ x u v, u ≠ v → (∀ a, x ∈ S.scope a ↔ a = u ∨ a = v) →
      F u v + F v u = G x) :
    ∑ a, ∑ b, F a b * gbiW S a b = ∑ x, S.width x * G x := by
  have hstep : ∑ a, ∑ b, F a b * gbiW S a b =
      ∑ x, S.width x *
        ∑ a, ∑ b, (if a ≠ b ∧ x ∈ S.scope a ∧ x ∈ S.scope b then F a b else 0) := by
    simp_rw [gbi_pairW, Finset.mul_sum]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  rw [hstep]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨u, v, huv, hmem⟩ := gbi_two S hS x
  rw [gbi_count S x u v huv hmem, hG x u v huv hmem]

theorem lem_grouping_balanced : LemGroupingBalanced := by
  intro S K ζ P hS hm hK hdiv hζ hζ1 hP hlog hcw hpw
  have hw0 : ∀ x, 0 ≤ S.width x := gbi_width_nonneg S
  have hrow : ∀ a0, ∑ b, gbiW S a0 b = S.cwidth a0 := by
    intro a0
    have := gbi_main S hS (fun a _ => if a = a0 then 1 else 0)
      (fun x => if x ∈ S.scope a0 then 1 else 0) (by
        intro x u v huv hmem
        simp only [hmem a0]
        by_cases h1 : u = a0 <;> by_cases h2 : v = a0 <;> simp_all [eq_comm])
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero] at this
    rw [Fintype.sum_eq_single a0 (fun a ha => Finset.sum_eq_zero fun b _ => by simp [ha])]
      at this
    simp only [ite_true] at this
    rw [this, Shape.cwidth, ← Finset.sum_filter]
    congr 1; ext x; simp
  have htot : ∑ a, ∑ b, gbiW S a b = 2 * varWidth S := by
    have := gbi_main S hS (fun _ _ => 1) (fun _ => 2) (by intros; norm_num)
    simp only [one_mul] at this
    rw [this, varWidth, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hmpos : (0 : ℝ) < S.m := by exact_mod_cast (by omega : 0 < S.m)
  obtain ⟨π, hcard, hbound⟩ := lem_grouping_balanced_w (Fin S.m) K (gbiW S) ζ P
    (by simpa using hm) hK (by simpa using hdiv) hζ hζ1 hP (by simpa using hlog)
    (by
      intro a b; unfold gbiW pairWidth
      by_cases h : a = b
      · simp [h]
      · simp only [h, Ne.symm h, ite_false, Finset.inter_comm])
    (by
      intro a b; unfold gbiW pairWidth
      split_ifs
      · exact le_rfl
      · exact Finset.sum_nonneg fun x _ => hw0 x)
    (by intro a; simp [gbiW])
    (fun a => (hrow a).le.trans (hcw a))
    (by
      intro a b; unfold gbiW
      split_ifs with h
      · simp only [Fintype.card_fin]; positivity
      · simpa using hpw a b h)
  simp only [Fintype.card_fin] at hcard hbound
  refine ⟨π, hcard, ?_, ?_⟩
  · intro A A' hAA'
    have hF := gbi_main S hS (fun a b => if π a = A ∧ π b = A' then 1 else 0)
      (fun x => if (∃ a, π a = A ∧ x ∈ S.scope a) ∧ ∃ b, π b = A' ∧ x ∈ S.scope b then 1 else 0)
      (by
        intro x u v huv hmem
        have e : ∀ B, (∃ a, π a = B ∧ x ∈ S.scope a) ↔ π u = B ∨ π v = B := by
          intro B
          constructor
          · rintro ⟨a, ha, hx⟩
            rcases (hmem a).1 hx with rfl | rfl
            · exact Or.inl ha
            · exact Or.inr ha
          · rintro (h | h)
            exacts [⟨u, h, (hmem u).2 (Or.inl rfl)⟩, ⟨v, h, (hmem v).2 (Or.inr rfl)⟩]
        simp only [e A, e A']
        by_cases h1 : π u = A <;> by_cases h2 : π v = A <;> by_cases h3 : π u = A' <;>
          by_cases h4 : π v = A' <;> simp_all)
    have hcs : classShared S π A A' = ∑ x, S.width x *
        (if (∃ a, π a = A ∧ x ∈ S.scope a) ∧ ∃ b, π b = A' ∧ x ∈ S.scope b then 1 else 0) := by
      unfold classShared; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> simp
    rw [hcs, ← hF, ← htot]
    simp only [ite_mul, one_mul, zero_mul]
    exact hbound A A'
  · intro A
    have hF := gbi_main S hS (fun a b => if π a = A ∧ π b = A then 1 else 0)
      (fun x => 2 * if (∃ a, x ∈ S.scope a) ∧ ∀ a, x ∈ S.scope a → π a = A then 1 else 0)
      (by
        intro x u v huv hmem
        have e1 : (∃ a, x ∈ S.scope a) := ⟨u, (hmem u).2 (Or.inl rfl)⟩
        have e2 : (∀ a, x ∈ S.scope a → π a = A) ↔ π u = A ∧ π v = A := by
          constructor
          · intro h; exact ⟨h u ((hmem u).2 (Or.inl rfl)), h v ((hmem v).2 (Or.inr rfl))⟩
          · rintro ⟨h1, h2⟩ a ha
            rcases (hmem a).1 ha with rfl | rfl
            · exact h1
            · exact h2
        simp only [e1, e2, true_and]
        by_cases h1 : π u = A <;> by_cases h2 : π v = A <;> simp [h1, h2, one_add_one_eq_two])
    have hci : 2 * classInternal S π A = ∑ x, S.width x *
        (2 * if (∃ a, x ∈ S.scope a) ∧ ∀ a, x ∈ S.scope a → π a = A then 1 else 0) := by
      unfold classInternal; rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> simp [mul_comm]
    have h2 : ∑ a, ∑ b, (if π a = A ∧ π b = A then (1 : ℝ) else 0) * gbiW S a b ≤
        ((∑ a, ∑ b, gbiW S a b) + 2 * ζ * S.m * P) / (K : ℝ) ^ 2 := by
      simp only [ite_mul, one_mul, zero_mul]; exact hbound A A
    rw [hF, ← hci, htot] at h2
    have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
    rw [div_eq_mul_inv] at h2 ⊢
    nlinarith [inv_pos.mpr hK2]

end RingCSP.A3
