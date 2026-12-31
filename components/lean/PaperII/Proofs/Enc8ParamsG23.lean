/-
Paper II, Appendix A, Part G, `enc:parameters`: the weighted counts `Σ_θ tc_θ m₁(θ)` and the
anchor counts `Σ_θ a_θ` are `O((N+1)λ² + λμ' + 1)`.
-/
import PaperII.Proofs.Enc8ParamsG22

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.multiGoal false

namespace PaperII.Batch8

namespace G

namespace Enc8ParamsG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 Enc8PayloadG

noncomputable section

variable {B C : ℕ} {x : RedInput} {b : ExtBranch (keyData x C)} {nm : Nums}

/-- The bound per index `c` of `tc_θ m₁(θ)`, for every tag. -/
def wfun (x : RedInput) (C : ℕ) (nm : Nums) (c : ℕ) : ℕ :=
  (if c < (params x).h then 40 * (lam x.Ngen * ((c + 1) * ((params x).t c + 2) *
      nP (keyData x C) (params x) c * 4 ^ c)) else 0) +
  (if c / 2 ≤ (params x).hbar then 3 * lam x.Ngen * (keyData x C).n * 4 ^ (c / 2) else 0) +
  (if (params x).hbar < c / 2 ∧ c / 2 ≤ (params x).h then
      3 * lam x.Ngen * nP (keyData x C) (params x) (params x).hbar * 4 ^ (c / 2) else 0) +
  (if c ≤ 1 then nm.Ymax * (3 * lam x.Ngen + 4) + 4 * lam x.Ngen * nm.qmax +
      3 * lam x.Ngen * (keyData x C).n * 4 ^ (params x).hbar else 0)

lemma rec_term {L X Y k : ℕ} (hL : 1 ≤ L) (hY : 1 ≤ Y) (hk : k ≤ 20 * (L * Y)) :
    2 * X * k ≤ 40 * (L * (X * Y)) := by
  calc 2 * X * k ≤ 2 * X * (20 * (L * Y)) := Nat.mul_le_mul_left _ hk
    _ = 40 * (L * (X * Y)) := by ring

lemma tcG_eq (nm : Nums) {a c : ℕ} (ha : a < 16) (hc : c < tyB x) :
    tcG x C nm (⟨a, ha⟩, ⟨c, hc⟩) =
      if a < 4 ∧ c < (params x).h then
        2 * (c + 1) * ((params x).t c + 2) * nP (keyData x C) (params x) c
      else if a = 4 ∧ c < (params x).h then
        (2 * (params x).t c + 2) * nP (keyData x C) (params x) c
      else if a = 5 then (keyData x C).r' + (keyData x C).n - 1
      else if a = 11 then
        (if c / 2 ≤ (params x).hbar then (keyData x C).n
          else nP (keyData x C) (params x) (params x).hbar)
      else if a = 12 then (keyData x C).n
      else cTm x C nm (kindT (x := x) (⟨a, ha⟩, ⟨c, hc⟩)) := rfl

lemma m1G_eq (ca : ℕ) {a c : ℕ} (ha : a < 16) (hc : c < tyB x) :
    m1G x ca (⟨a, ha⟩, ⟨c, hc⟩) =
      if a = 8 then 0 else
      if a ≤ 2 then (if c < (params x).h then (2 * lam x.Ngen + 1) * 4 ^ c else 0)
      else if a = 3 then (if c < (params x).h then
        4 * ((2 * lam x.Ngen + 1) * 4 ^ c) + (params x).h + 2 else 0)
      else if a = 4 then (if c < (params x).h then
        (2 * lam x.Ngen + 1) * (2 * 4 ^ c) + (2 ^ c + c + 3) else 0)
      else if a = 8 then ca * 2 ^ c * (params x).lam
      else if a = 9 then (if c = 0 then 3 * lam x.Ngen + 4 else 0)
      else if a = 10 then (if c ≤ 1 then 2 * lam x.Ngen else 0)
      else if a = 11 then
        (if c / 2 ≤ (params x).h then (2 * lam x.Ngen + 1) * 4 ^ (c / 2) else 0)
      else if a = 12 then
        (if c ≤ 1 then (2 * lam x.Ngen + 1) * 4 ^ (params x).hbar else 0)
      else 0 := rfl

lemma wfun_ge (nm : Nums) (c : ℕ) :
    (if c < (params x).h then 40 * (lam x.Ngen * ((c + 1) * ((params x).t c + 2) *
      nP (keyData x C) (params x) c * 4 ^ c)) else 0) ≤ wfun x C nm c ∧
    (if c / 2 ≤ (params x).hbar then 3 * lam x.Ngen * (keyData x C).n * 4 ^ (c / 2) else 0) +
      (if (params x).hbar < c / 2 ∧ c / 2 ≤ (params x).h then
      3 * lam x.Ngen * nP (keyData x C) (params x) (params x).hbar * 4 ^ (c / 2) else 0) ≤
      wfun x C nm c ∧
    (if c ≤ 1 then nm.Ymax * (3 * lam x.Ngen + 4) + 4 * lam x.Ngen * nm.qmax +
      3 * lam x.Ngen * (keyData x C).n * 4 ^ (params x).hbar else 0) ≤ wfun x C nm c := by
  unfold wfun; omega

set_option maxHeartbeats 1000000 in
lemma tcm_le (nm : Nums) (ca : ℕ) (θ : TyG x) :
    tcG x C nm θ * m1G x ca θ ≤ wfun x C nm θ.2 := by
  obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := θ
  obtain ⟨hw0, hw11, hw1⟩ := wfun_ge (x := x) (C := C) nm c
  rw [tcG_eq, m1G_eq]
  show _ ≤ wfun x C nm c
  have hL : 1 ≤ lam x.Ngen := Enc8Final.lam_pos x.Ngen
  have h4 : 1 ≤ 4 ^ c := Nat.one_le_pow _ _ (by norm_num)
  have h2c : 2 ^ c ≤ 4 ^ c := Nat.pow_le_pow_left (by norm_num) c
  have hc1 : c + 1 ≤ 2 ^ c := Nat.lt_two_pow_self
  have hhl := Enc8Final.h_le' x
  have hLY : 4 ^ c ≤ lam x.Ngen * 4 ^ c := Nat.le_mul_of_pos_left _ hL
  set L := lam x.Ngen
  set X := (c + 1) * ((params x).t c + 2) * nP (keyData x C) (params x) c
  rcases Nat.lt_or_ge a 5 with h5 | h5
  · -- tags 0-4
    rw [if_neg (show ¬ a = 8 by omega)]
    by_cases hch : c < (params x).h
    · refine le_trans ?_ hw0
      rw [if_pos hch]
      rcases Nat.lt_or_ge a 4 with h4' | h4'
      · rw [if_pos (show a < 4 ∧ c < (params x).h from ⟨h4', hch⟩)]
        have eX : 2 * (c + 1) * ((params x).t c + 2) * nP (keyData x C) (params x) c = 2 * X := by
          ring
        rw [eX]
        by_cases h2 : a ≤ 2
        · simp only [h2, hch, if_true]
          refine rec_term hL h4 ?_
          have e : (2 * L + 1) * 4 ^ c = 2 * (L * 4 ^ c) + 4 ^ c := by ring
          omega
        · simp only [h2, hch, if_true, if_false, show a = 3 by omega,
            show ¬ (3 : ℕ) ≤ 2 by norm_num]
          refine rec_term hL h4 ?_
          have e : 4 * ((2 * L + 1) * 4 ^ c) = 8 * (L * 4 ^ c) + 4 * 4 ^ c := by ring
          have hLL : L ≤ L * 4 ^ c := Nat.le_mul_of_pos_right _ h4
          have : 2 * L + 2 ≤ 4 * (L * 4 ^ c) := by omega
          omega
      · have ha4 : a = 4 := by omega
        rw [if_neg (show ¬ (a < 4 ∧ c < (params x).h) by omega),
          if_pos (show a = 4 ∧ c < (params x).h from ⟨ha4, hch⟩)]
        simp only [show ¬ a ≤ 2 by omega, show ¬ a = 3 by omega, ha4, hch, if_true, if_false]
        have e1 : (2 * L + 1) * (2 * 4 ^ c) = 4 * (L * 4 ^ c) + 2 * 4 ^ c := by ring
        have hk : (2 * L + 1) * (2 * 4 ^ c) + (2 ^ c + c + 3) ≤ 20 * (L * 4 ^ c) := by omega
        have hX : (2 * (params x).t c + 2) * nP (keyData x C) (params x) c ≤ 2 * X := by
          have : (2 * (params x).t c + 2) ≤ 2 * ((c + 1) * ((params x).t c + 2)) := by
            have : (params x).t c + 2 ≤ (c + 1) * ((params x).t c + 2) :=
              Nat.le_mul_of_pos_left _ (by omega)
            omega
          calc (2 * (params x).t c + 2) * nP (keyData x C) (params x) c
              ≤ 2 * ((c + 1) * ((params x).t c + 2)) * nP (keyData x C) (params x) c :=
                Nat.mul_le_mul_right _ this
            _ = 2 * X := by ring
        calc (2 * (params x).t c + 2) * nP (keyData x C) (params x) c *
            ((2 * L + 1) * (2 * 4 ^ c) + (2 ^ c + c + 3)) ≤ 2 * X * (20 * (L * 4 ^ c)) :=
              Nat.mul_le_mul hX hk
          _ = 40 * (L * (X * 4 ^ c)) := by ring
    · have hz : (if a ≤ 2 then (if c < (params x).h then (2 * L + 1) * 4 ^ c else 0)
          else if a = 3 then (if c < (params x).h then
            4 * ((2 * L + 1) * 4 ^ c) + (params x).h + 2 else 0)
          else if a = 4 then (if c < (params x).h then
            (2 * L + 1) * (2 * 4 ^ c) + (2 ^ c + c + 3) else 0)
          else if a = 8 then ca * 2 ^ c * (params x).lam
          else if a = 9 then (if c = 0 then 3 * L + 4 else 0)
          else if a = 10 then (if c ≤ 1 then 2 * L else 0)
          else if a = 11 then
            (if c / 2 ≤ (params x).h then (2 * L + 1) * 4 ^ (c / 2) else 0)
          else if a = 12 then
            (if c ≤ 1 then (2 * L + 1) * 4 ^ (params x).hbar else 0)
          else 0) = 0 := by
        split_ifs <;> first | rfl | omega
      rw [hz, Nat.mul_zero]; exact Nat.zero_le _
  · rcases Nat.lt_or_ge a 9 with h9 | h9
    · -- tags 5-8: no width
      have hz : (if a = 8 then 0 else
          if a ≤ 2 then (if c < (params x).h then (2 * L + 1) * 4 ^ c else 0)
          else if a = 3 then (if c < (params x).h then
            4 * ((2 * L + 1) * 4 ^ c) + (params x).h + 2 else 0)
          else if a = 4 then (if c < (params x).h then
            (2 * L + 1) * (2 * 4 ^ c) + (2 ^ c + c + 3) else 0)
          else if a = 8 then ca * 2 ^ c * (params x).lam
          else if a = 9 then (if c = 0 then 3 * L + 4 else 0)
          else if a = 10 then (if c ≤ 1 then 2 * L else 0)
          else if a = 11 then
            (if c / 2 ≤ (params x).h then (2 * L + 1) * 4 ^ (c / 2) else 0)
          else if a = 12 then
            (if c ≤ 1 then (2 * L + 1) * 4 ^ (params x).hbar else 0)
          else 0) = 0 := by
        split_ifs <;> first | rfl | omega
      rw [hz, Nat.mul_zero]; exact Nat.zero_le _
    · rcases Nat.lt_or_ge a 13 with h13 | h13
      · rw [if_neg (show ¬ a = 8 by omega), if_neg (show ¬ a ≤ 2 by omega),
          if_neg (show ¬ a = 3 by omega), if_neg (show ¬ a = 4 by omega),
          if_neg (show ¬ a = 8 by omega),
          if_neg (show ¬ (a < 4 ∧ c < (params x).h) by omega),
          if_neg (show ¬ (a = 4 ∧ c < (params x).h) by omega), if_neg (show ¬ a = 5 by omega)]
        interval_cases a
        · -- request
          simp only [if_pos rfl, if_neg (show ¬ ((9 : ℕ) = 10) by omega),
            if_neg (show ¬ ((9 : ℕ) = 11) by omega), if_neg (show ¬ ((9 : ℕ) = 12) by omega)]
          refine le_trans ?_ hw1
          by_cases h0 : c = 0
          · rw [if_pos h0, if_pos (show c ≤ 1 by omega)]
            have : kindT (x := x) (⟨9, ha⟩, ⟨c, hc⟩) = 5 := rfl
            rw [this]
            show nm.Ymax * (3 * L + 4) ≤ _
            omega
          · simp [h0]
        · -- base
          simp only [if_pos rfl, if_neg (show ¬ ((10 : ℕ) = 11) by omega),
            if_neg (show ¬ ((10 : ℕ) = 12) by omega), if_neg (show ¬ ((10 : ℕ) = 9) by omega)]
          refine le_trans ?_ hw1
          by_cases h0 : c ≤ 1
          · rw [if_pos h0, if_pos h0]
            have : kindT (x := x) (⟨10, ha⟩, ⟨c, hc⟩) = 6 := rfl
            rw [this]
            show 2 * nm.qmax * (2 * L) ≤ _
            have e : 2 * nm.qmax * (2 * L) = 4 * L * nm.qmax := by ring
            omega
          · simp [h0]
        · -- array
          simp only [if_pos rfl, if_neg (show ¬ ((11 : ℕ) = 9) by omega),
            if_neg (show ¬ ((11 : ℕ) = 10) by omega)]
          refine le_trans ?_ hw11
          by_cases h0 : c / 2 ≤ (params x).h
          · rw [if_pos h0]
            have e : ∀ m : ℕ, m * ((2 * L + 1) * 4 ^ (c / 2)) ≤ 3 * L * m * 4 ^ (c / 2) := by
              intro m
              have e1 : m * ((2 * L + 1) * 4 ^ (c / 2)) = 2 * (L * m * 4 ^ (c / 2)) +
                  m * 4 ^ (c / 2) := by ring
              have e2 : m * 4 ^ (c / 2) ≤ L * m * 4 ^ (c / 2) := by
                rw [mul_assoc L]; exact Nat.le_mul_of_pos_left _ hL
              have e3 : 3 * L * m * 4 ^ (c / 2) = 3 * (L * m * 4 ^ (c / 2)) := by ring
              omega
            by_cases h1 : c / 2 ≤ (params x).hbar
            · rw [if_pos h1, if_pos h1, if_neg (show ¬ ((params x).hbar < c / 2 ∧
                c / 2 ≤ (params x).h) by omega)]
              simp only [↓reduceIte]
              have := e (keyData x C).n; omega
            · rw [if_neg h1, if_neg h1, if_pos (show (params x).hbar < c / 2 ∧
                c / 2 ≤ (params x).h from ⟨by omega, h0⟩)]
              simp only [↓reduceIte]
              have := e (nP (keyData x C) (params x) (params x).hbar); omega
          · simp [h0]
        · -- junction
          simp only [if_pos rfl, if_neg (show ¬ ((12 : ℕ) = 9) by omega),
            if_neg (show ¬ ((12 : ℕ) = 10) by omega), if_neg (show ¬ ((12 : ℕ) = 11) by omega)]
          refine le_trans ?_ hw1
          by_cases h0 : c ≤ 1
          · rw [if_pos h0, if_pos h0]
            simp only [↓reduceIte]
            have e1 : (keyData x C).n * ((2 * L + 1) * 4 ^ (params x).hbar) =
                2 * (L * (keyData x C).n * 4 ^ (params x).hbar) +
                  (keyData x C).n * 4 ^ (params x).hbar := by ring
            have e2 : (keyData x C).n * 4 ^ (params x).hbar ≤
                L * (keyData x C).n * 4 ^ (params x).hbar := by
              rw [mul_assoc L]; exact Nat.le_mul_of_pos_left _ hL
            have e3 : 3 * L * (keyData x C).n * 4 ^ (params x).hbar =
                3 * (L * (keyData x C).n * 4 ^ (params x).hbar) := by ring
            omega
          · simp [h0]
      · -- tags 13-15
        have hz : (if a = 8 then 0 else
          if a ≤ 2 then (if c < (params x).h then (2 * L + 1) * 4 ^ c else 0)
          else if a = 3 then (if c < (params x).h then
            4 * ((2 * L + 1) * 4 ^ c) + (params x).h + 2 else 0)
          else if a = 4 then (if c < (params x).h then
            (2 * L + 1) * (2 * 4 ^ c) + (2 ^ c + c + 3) else 0)
          else if a = 8 then ca * 2 ^ c * (params x).lam
          else if a = 9 then (if c = 0 then 3 * L + 4 else 0)
          else if a = 10 then (if c ≤ 1 then 2 * L else 0)
          else if a = 11 then
            (if c / 2 ≤ (params x).h then (2 * L + 1) * 4 ^ (c / 2) else 0)
          else if a = 12 then
            (if c ≤ 1 then (2 * L + 1) * 4 ^ (params x).hbar else 0)
          else 0) = 0 := by
          split_ifs <;> first | rfl | omega
        rw [hz, Nat.mul_zero]; exact Nat.zero_le _

lemma half_sum : ∀ m : ℕ, ∑ c ∈ range (2 * m), 4 ^ (c / 2) = 2 * ∑ j ∈ range m, 4 ^ j
  | 0 => by simp
  | m + 1 => by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, half_sum m,
      sum_range_succ]
    have e1 : (2 * m) / 2 = m := by omega
    have e2 : (2 * m + 1) / 2 = m := by omega
    rw [e1, e2]; ring

lemma sum_lt_le (M h : ℕ) (g : ℕ → ℕ) :
    ∑ c ∈ range M, (if c < h then g c else 0) ≤ ∑ c ∈ range h, g c := by
  rw [← sum_filter]
  refine sum_le_sum_of_subset fun c hc => ?_
  simp only [mem_filter, mem_range] at hc ⊢; exact hc.2

lemma sum_half_le (M k K : ℕ) :
    ∑ c ∈ range M, (if c / 2 ≤ k then K * 4 ^ (c / 2) else 0) ≤ 4 * K * 4 ^ k := by
  rw [← sum_filter]
  calc ∑ c ∈ (range M).filter (fun c => c / 2 ≤ k), K * 4 ^ (c / 2)
      ≤ ∑ c ∈ range (2 * (k + 1)), K * 4 ^ (c / 2) := by
        refine sum_le_sum_of_subset fun c hc => ?_
        simp only [mem_filter, mem_range] at hc ⊢; omega
    _ = K * (2 * ∑ j ∈ range (k + 1), 4 ^ j) := by rw [← mul_sum, half_sum]
    _ ≤ K * (2 * (2 * 4 ^ k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (geom_four k))
    _ = 4 * K * 4 ^ k := by ring

lemma sum_le1_le (M Z : ℕ) : ∑ c ∈ range M, (if c ≤ 1 then Z else 0) ≤ 2 * Z := by
  rw [← sum_filter, sum_const, smul_eq_mul]
  refine Nat.mul_le_mul_right _ ?_
  calc ((range M).filter fun c => c ≤ 1).card ≤ (range 2).card := by
        refine card_le_card fun c hc => ?_
        simp only [mem_filter, mem_range] at hc ⊢; omega
    _ = 2 := card_range 2

/-- **`Σ_θ tc_θ m₁(θ)`**. -/
theorem tcm_sum (hYq : nm.Ymax ≤ nm.qmax) (ca : ℕ) :
    ∑ θ : TyG x, tcG x C nm θ * m1G x ca θ ≤
      16 * (2622976 * ((keyData x C).n * lam x.Ngen) +
        72 * ((keyData x C).n * (lam x.Ngen * lam x.Ngen)) + 22 * (lam x.Ngen * nm.qmax)) := by
  have h1 : ∑ θ : TyG x, tcG x C nm θ * m1G x ca θ ≤ ∑ θ : TyG x, wfun x C nm θ.2 :=
    sum_le_sum fun θ _ => tcm_le nm ca θ
  have h2 : ∑ θ : TyG x, wfun x C nm θ.2 = 16 * ∑ c ∈ range (tyB x), wfun x C nm c := by
    rw [Fintype.sum_prod_type]
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Fin.sum_univ_eq_sum_range (fun c => wfun x C nm c)]
  rw [h2] at h1
  refine h1.trans (Nat.mul_le_mul_left _ ?_)
  unfold wfun
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
  set L := lam x.Ngen
  set n := (keyData x C).n
  set Q := nP (keyData x C) (params x) (params x).hbar
  have hL : 1 ≤ L := Enc8Final.lam_pos x.Ngen
  -- the records
  have hr := rec_nat (x := x) (C := C)
  have p1' : 40 * (L * ∑ i ∈ range (params x).h, (i + 1) * ((params x).t i + 2) *
      nP (keyData x C) (params x) i * 4 ^ i) ≤ 2621440 * (n * L) := by
    calc _ ≤ 40 * (L * (65536 * n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr)
      _ = 2621440 * (n * L) := by ring
  have p1 : ∑ c ∈ range (tyB x), (if c < (params x).h then 40 * (L * ((c + 1) *
      ((params x).t c + 2) * nP (keyData x C) (params x) c * 4 ^ c)) else 0) ≤
      2621440 * (n * L) :=
    (sum_lt_le (tyB x) (params x).h (fun c => 40 * (L * ((c + 1) * ((params x).t c + 2) *
      nP (keyData x C) (params x) c * 4 ^ c)))).trans (by rw [← mul_sum, ← mul_sum]; exact p1')
  -- arrays of the first segment
  have p2 := sum_half_le (tyB x) (params x).hbar (3 * L * n)
  have hhb := four_pow_hbar_le (x := x)
  have p2' : 4 * (3 * L * n) * 4 ^ (params x).hbar ≤ 48 * (n * (L * L)) := by
    calc 4 * (3 * L * n) * 4 ^ (params x).hbar ≤ 4 * (3 * L * n) * (4 * L) :=
          Nat.mul_le_mul_left _ hhb
      _ = 48 * (n * (L * L)) := by ring
  -- arrays of the second segment
  have p3 : ∑ c ∈ range (tyB x), (if (params x).hbar < c / 2 ∧ c / 2 ≤ (params x).h then
      3 * L * Q * 4 ^ (c / 2) else 0) ≤ 1536 * (n * L) := by
    refine le_trans (sum_le_sum fun c _ => ?_) ((sum_half_le (tyB x) (params x).h (3 * L * Q)).trans ?_)
    · split_ifs <;> first | exact le_refl _ | omega | exact Nat.zero_le _
    · have hh := four_pow_h_le (x := x)
      have hQP : Q * (params x).Pp (params x).hbar ≤ n := nP_mul_le (x := x) (C := C) _
      calc 4 * (3 * L * Q) * 4 ^ (params x).h ≤ 4 * (3 * L * Q) * (128 * (params x).Pp (params x).hbar) :=
            Nat.mul_le_mul_left _ hh
        _ = 1536 * L * (Q * (params x).Pp (params x).hbar) := by ring
        _ ≤ 1536 * L * n := Nat.mul_le_mul_left _ hQP
        _ = 1536 * (n * L) := by ring
  -- the small types
  have p4 := sum_le1_le (tyB x) (nm.Ymax * (3 * L + 4) + 4 * L * nm.qmax + 3 * L * n * 4 ^ (params x).hbar)
  have p4' : nm.Ymax * (3 * L + 4) + 4 * L * nm.qmax + 3 * L * n * 4 ^ (params x).hbar ≤
      11 * (L * nm.qmax) + 12 * (n * (L * L)) := by
    have a1 : nm.Ymax * (3 * L + 4) ≤ nm.qmax * (7 * L) := Nat.mul_le_mul hYq (by omega)
    have a2 : 3 * L * n * 4 ^ (params x).hbar ≤ 3 * L * n * (4 * L) := Nat.mul_le_mul_left _ hhb
    have e1 : nm.qmax * (7 * L) = 7 * (L * nm.qmax) := by ring
    have e2 : 4 * L * nm.qmax = 4 * (L * nm.qmax) := by ring
    have e3 : 3 * L * n * (4 * L) = 12 * (n * (L * L)) := by ring
    omega
  omega

/-- **`Σ_θ a_θ`**. -/
lemma aG_sum : ∑ θ : TyG x, aG x C b θ ≤
    16 * tyB x * (2 * (keyData x C).n + 4 * (keyData x C).r' + nrw (P := params x) b) := by
  have h : ∀ θ ∈ (univ : Finset (TyG x)), aG x C b θ ≤
      2 * (keyData x C).n + 4 * (keyData x C).r' + nrw (P := params x) b := by
    intro θ _
    unfold aG
    split_ifs <;> omega
  refine (sum_le_card_nsmul _ _ _ h).trans ?_
  rw [card_univ, card_TyG, smul_eq_mul]

end

end Enc8ParamsG

end G

end PaperII.Batch8

#print axioms PaperII.Batch8.G.Enc8ParamsG.tcm_sum
#print axioms PaperII.Batch8.G.Enc8ParamsG.aG_sum
