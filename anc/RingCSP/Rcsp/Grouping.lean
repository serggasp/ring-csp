module

public import Mathlib

@[expose] public section

namespace RingCSP.Rcsp

open Finset

/-- Indicator of `π x.1 = A ∧ π x.2 = A'`. -/
private def grpInd {ι : Type} {K : ℕ} (A A' : Fin K) (x : ι × ι) (π : ι → Fin K) : ℝ :=
  if π x.1 = A ∧ π x.2 = A' then 1 else 0

/-- Weights with the diagonal removed. -/
private def grpW {ι : Type} [DecidableEq ι] (w : ι → ι → ℝ) (x : ι × ι) : ℝ :=
  if x.1 = x.2 then 0 else w x.1 x.2

/-- Coincidence multiplicity of the index `h` in the ordered pair `x`. -/
private def grpMM {ι : Type} [DecidableEq ι] (x : ι × ι) (h : ι) : ℝ :=
  (if h = x.1 then 1 else 0) + (if h = x.2 then 1 else 0)

private lemma grpInd_nonneg {ι : Type} {K : ℕ} (A A' : Fin K) (x : ι × ι) (π : ι → Fin K) :
    0 ≤ grpInd A A' x π := by
  unfold grpInd; split_ifs <;> norm_num

private lemma grpInd_mul_le {ι : Type} {K : ℕ} (A A' B B' : Fin K) (x y : ι × ι)
    (π : ι → Fin K) :
    grpInd A A' x π * grpInd B B' y π ≤ grpInd A A' x π := by
  unfold grpInd; split_ifs <;> norm_num

private lemma grpW_nonneg {ι : Type} [DecidableEq ι] (w : ι → ι → ℝ)
    (hnn : ∀ a b, 0 ≤ w a b) (x : ι × ι) : 0 ≤ grpW w x := by
  unfold grpW; split_ifs
  · exact le_refl _
  · exact hnn _ _

/-- Factor of the product formula: `grpF S f i y = [y = f i]` if `i ∈ S`, else `1`. -/
private def grpF {ι : Type} [DecidableEq ι] {K : ℕ} (S : Finset ι) (f : ι → Fin K) (i : ι)
    (y : Fin K) : ℝ :=
  if i ∈ S then (if y = f i then (1:ℝ) else 0) else 1

private lemma grp_prod_sum_aux {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ}
    (F : ι → Fin K → ℝ) :
    ∑ π : ι → Fin K, ∏ i, F i (π i) = ∏ i, ∑ y : Fin K, F i y :=
  (Fintype.prod_sum F).symm

/-- Counting: the sum over all maps of a product of indicators on a finite set. -/
private lemma grp_sum_prod_indicator {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ}
    (hK : 0 < K) (S : Finset ι) (f : ι → Fin K) :
    ∑ π : ι → Fin K, ∏ i ∈ S, (if π i = f i then (1:ℝ) else 0)
      = (K:ℝ) ^ (Fintype.card ι) * ((1:ℝ) / K) ^ S.card := by
  have hK' : (K:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have h2 : ∀ π : ι → Fin K, ∏ i ∈ S, (if π i = f i then (1:ℝ) else 0)
      = ∏ i, grpF S f i (π i) := by
    intro π
    unfold grpF
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  have h3 : ∀ i : ι, ∑ y : Fin K, grpF S f i y = (K:ℝ) * (if i ∈ S then (1:ℝ) / K else 1) := by
    intro i
    by_cases hi : i ∈ S
    · simp [grpF, hi, hK']
    · simp [grpF, hi]
  calc ∑ π : ι → Fin K, ∏ i ∈ S, (if π i = f i then (1:ℝ) else 0)
      = ∑ π : ι → Fin K, ∏ i, grpF S f i (π i) := Finset.sum_congr rfl (fun π _ => h2 π)
    _ = ∏ i, ∑ y : Fin K, grpF S f i y := grp_prod_sum_aux (grpF S f)
    _ = ∏ i : ι, ((K:ℝ) * (if i ∈ S then (1:ℝ) / K else 1)) :=
        Finset.prod_congr rfl (fun i _ => h3 i)
    _ = (K:ℝ) ^ (Fintype.card ι) * ((1:ℝ) / K) ^ S.card := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

private lemma grp_ind_eq_prod_pair {ι : Type} [DecidableEq ι] {K : ℕ} (A A' : Fin K)
    {a b : ι} (hab : a ≠ b) (π : ι → Fin K) :
    grpInd A A' (a, b) π
      = ∏ i ∈ ({a, b} : Finset ι), (if π i = (if i = a then A else A') then (1:ℝ) else 0) := by
  rw [Finset.prod_pair hab]
  unfold grpInd
  by_cases h1 : π a = A <;> by_cases h2 : π b = A' <;>
    simp [h1, h2, hab, hab.symm]

private lemma grp_sum_ind_pair {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ} (hK : 0 < K)
    (A A' : Fin K) {a b : ι} (hab : a ≠ b) :
    ∑ π : ι → Fin K, grpInd A A' (a, b) π = (K:ℝ) ^ (Fintype.card ι) * ((1:ℝ) / K) ^ 2 := by
  rw [Finset.sum_congr rfl (fun π _ => grp_ind_eq_prod_pair A A' hab π),
    grp_sum_prod_indicator hK, Finset.card_pair hab]

private lemma grp_sum_ind_four {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ} (hK : 0 < K)
    (A A' B B' : Fin K) {a b c d : ι} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∑ π : ι → Fin K, grpInd A A' (a, b) π * grpInd B B' (c, d) π
      = (K:ℝ) ^ (Fintype.card ι) * ((1:ℝ) / K) ^ 4 := by
  have key : ∀ π : ι → Fin K, grpInd A A' (a, b) π * grpInd B B' (c, d) π
      = ∏ i ∈ ({a, b, c, d} : Finset ι),
          (if π i = (if i = a then A else if i = b then A' else if i = c then B else B')
            then (1:ℝ) else 0) := by
    intro π
    rw [Finset.prod_insert (show a ∉ ({b, c, d} : Finset ι) by simp [hab, hac, had]),
      Finset.prod_insert (show b ∉ ({c, d} : Finset ι) by simp [hbc, hbd]),
      Finset.prod_pair hcd]
    unfold grpInd
    by_cases h1 : π a = A <;> by_cases h2 : π b = A' <;> by_cases h3 : π c = B <;>
      by_cases h4 : π d = B' <;>
      simp [h1, h2, h3, h4, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm,
        hbc.symm, hbd.symm, hcd.symm]
  have hcard : ({a, b, c, d} : Finset ι).card = 4 := by
    rw [Finset.card_insert_of_notMem (show a ∉ ({b, c, d} : Finset ι) by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (show b ∉ ({c, d} : Finset ι) by simp [hbc, hbd]),
      Finset.card_pair hcd]
  rw [Finset.sum_congr rfl (fun π _ => key π), grp_sum_prod_indicator hK, hcard]

private lemma grp_sum_coincide {ι : Type} [Fintype ι] [DecidableEq ι] (x y : ι × ι) :
    ∑ h : ι, grpMM x h * grpMM y h
      = (if x.1 = y.1 then (1:ℝ) else 0) + (if x.1 = y.2 then 1 else 0)
        + (if x.2 = y.1 then 1 else 0) + (if x.2 = y.2 then 1 else 0) := by
  unfold grpMM
  simp only [add_mul, mul_add, Finset.sum_add_distrib]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq]
  simp only [eq_comm]
  ring

private lemma grp_alg1 (S N q c : ℝ) (hN : 0 ≤ N) (hq : 0 ≤ q) (hS : S ≤ N * q)
    (hc : 1 ≤ c) : S - q * (N * q) - q * (N * q) + q ^ 2 * N ≤ N * q * c := by
  nlinarith [mul_nonneg hN hq, mul_nonneg (mul_nonneg hN hq) (sub_nonneg.mpr hc),
    mul_nonneg (sq_nonneg q) hN]

/-- Second moment of one off-diagonal indicator pair, with the `-q` centring. -/
private lemma grp_core {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ} (hK : 0 < K)
    (A A' : Fin K) {a b c d : ι} (hab : a ≠ b) (hcd : c ≠ d) :
    ∑ π : ι → Fin K, (grpInd A A' (a, b) π - ((1:ℝ) / K) ^ 2)
        * (grpInd A A' (c, d) π - ((1:ℝ) / K) ^ 2)
      ≤ (K:ℝ) ^ (Fintype.card ι) * ((1:ℝ) / K) ^ 2
        * ((if a = c then (1:ℝ) else 0) + (if a = d then 1 else 0)
          + (if b = c then 1 else 0) + (if b = d then 1 else 0)) := by
  have hN0 : (0:ℝ) ≤ (K:ℝ) ^ (Fintype.card ι) := by positivity
  have hq0 : (0:ℝ) ≤ ((1:ℝ) / K) ^ 2 := by positivity
  have hI := grp_sum_ind_pair hK A A' hab
  have hJ := grp_sum_ind_pair hK A A' hcd
  have hone : ∑ π : ι → Fin K, (1:ℝ) = (K:ℝ) ^ (Fintype.card ι) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hexp : ∑ π : ι → Fin K, (grpInd A A' (a, b) π - ((1:ℝ) / K) ^ 2)
        * (grpInd A A' (c, d) π - ((1:ℝ) / K) ^ 2)
      = ∑ π : ι → Fin K, grpInd A A' (a, b) π * grpInd A A' (c, d) π
        - ((1:ℝ) / K) ^ 2 * ∑ π : ι → Fin K, grpInd A A' (a, b) π
        - ((1:ℝ) / K) ^ 2 * ∑ π : ι → Fin K, grpInd A A' (c, d) π
        + ((1:ℝ) / K) ^ 4 * ∑ π : ι → Fin K, (1:ℝ) := by
    have e : ∀ π : ι → Fin K, (grpInd A A' (a, b) π - ((1:ℝ) / K) ^ 2)
          * (grpInd A A' (c, d) π - ((1:ℝ) / K) ^ 2)
        = grpInd A A' (a, b) π * grpInd A A' (c, d) π
          - ((1:ℝ) / K) ^ 2 * grpInd A A' (a, b) π
          - ((1:ℝ) / K) ^ 2 * grpInd A A' (c, d) π
          + ((1:ℝ) / K) ^ 4 * 1 := fun π => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  by_cases hdis : a = c ∨ a = d ∨ b = c ∨ b = d
  · have hcnt : (1:ℝ) ≤ (if a = c then (1:ℝ) else 0) + (if a = d then 1 else 0)
          + (if b = c then 1 else 0) + (if b = d then 1 else 0) := by
      split_ifs <;> (try norm_num) <;> (exfalso; tauto)
    have hS : ∑ π : ι → Fin K, grpInd A A' (a, b) π * grpInd A A' (c, d) π
        ≤ ∑ π : ι → Fin K, grpInd A A' (a, b) π :=
      Finset.sum_le_sum (fun π _ => grpInd_mul_le A A' A A' (a, b) (c, d) π)
    rw [hI] at hS
    rw [hexp, hI, hJ, hone]
    have := grp_alg1 _ _ _ _ hN0 hq0 hS hcnt
    rw [show ((1:ℝ) / K) ^ 4 = (((1:ℝ) / K) ^ 2) ^ 2 by ring]
    exact this
  · push_neg at hdis
    obtain ⟨hac, had, hbc, hbd⟩ := hdis
    have hS := grp_sum_ind_four hK A A' A A' hab hac had hbc hbd hcd
    have hcnt0 : (if a = c then (1:ℝ) else 0) + (if a = d then 1 else 0)
          + (if b = c then 1 else 0) + (if b = d then 1 else 0) = 0 := by
      simp [hac, had, hbc, hbd]
    rw [hexp, hS, hI, hJ, hone, hcnt0]
    apply le_of_eq
    ring

private lemma grpMM_nonneg {ι : Type} [DecidableEq ι] (x : ι × ι) (h : ι) : 0 ≤ grpMM x h := by
  unfold grpMM; split_ifs <;> norm_num

private lemma grp_le_of_sq (x c : ℝ) (hc : 0 ≤ c) (h : x ^ 2 ≤ c ^ 2) : x ≤ c := by
  nlinarith [sq_nonneg (x - c)]

private lemma grp_le_double {K : ℕ} (Y : Fin K → Fin K → ℝ) (hY : ∀ A A', 0 ≤ Y A A')
    (A A' : Fin K) : Y A A' ≤ ∑ B, ∑ B', Y B B' := by
  calc Y A A' ≤ ∑ B', Y A B' :=
        Finset.single_le_sum (fun B' _ => hY A B') (Finset.mem_univ A')
    _ ≤ ∑ B, ∑ B', Y B B' :=
        Finset.single_le_sum (f := fun B => ∑ B', Y B B')
          (fun B _ => Finset.sum_nonneg (fun B' _ => hY B B')) (Finset.mem_univ A)

/-- Erasing the diagonal: a double sum over `b ∈ univ.erase a` as a sum over ordered pairs. -/
private lemma grp_erase_sum {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → ι → ℝ) :
    ∑ a, ∑ b ∈ univ.erase a, g a b = ∑ x : ι × ι, (if x.1 = x.2 then 0 else g x.1 x.2) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← Finset.sum_erase univ (f := fun b => if a = b then (0:ℝ) else g a b) (a := a) (by simp)]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
  simp [hab]

private lemma grp_row {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → ι → ℝ) (h : ι) :
    ∑ b, grpW w (h, b) = ∑ b ∈ univ.erase h, w h b := by
  rw [← Finset.sum_erase univ (f := fun b => grpW w (h, b)) (a := h) (by simp [grpW])]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  have hb' : h ≠ b := (Finset.ne_of_mem_erase hb).symm
  simp [grpW, hb']

private lemma grp_col {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → ι → ℝ)
    (hsymm : ∀ a b, w a b = w b a) (h : ι) :
    ∑ a, grpW w (a, h) = ∑ a ∈ univ.erase h, w h a := by
  rw [← Finset.sum_erase univ (f := fun a => grpW w (a, h)) (a := h) (by simp [grpW])]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  have ha' : a ≠ h := Finset.ne_of_mem_erase ha
  simp [grpW, ha', hsymm a h]

private lemma grp_s_eq {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → ι → ℝ) (h : ι) :
    ∑ x : ι × ι, grpW w x * grpMM x h = ∑ b, grpW w (h, b) + ∑ a, grpW w (a, h) := by
  have e1 : ∑ a, ∑ b, grpW w (a, b) * (if h = a then (1:ℝ) else 0) = ∑ b, grpW w (h, b) := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    simp
  have e2 : ∑ a, ∑ b, grpW w (a, b) * (if h = b then (1:ℝ) else 0) = ∑ a, grpW w (a, h) := by
    simp only [mul_ite, mul_one, mul_zero]
    simp
  rw [Fintype.sum_prod_type]
  simp only [grpMM, mul_add, Finset.sum_add_distrib]
  rw [e1, e2]

/-- Per-pair bound (diagonal pairs have weight zero). -/
private lemma grp_term {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ} (hK : 0 < K)
    (w : ι → ι → ℝ) (hnn : ∀ a b, 0 ≤ w a b) (A A' : Fin K) (x y : ι × ι) :
    (grpW w x * grpW w y) * (∑ π : ι → Fin K,
        (grpInd A A' x π - ((1:ℝ) / K) ^ 2) * (grpInd A A' y π - ((1:ℝ) / K) ^ 2))
      ≤ (grpW w x * grpW w y) * ((K:ℝ) ^ (Fintype.card ι) * ((1:ℝ) / K) ^ 2
          * ∑ h, grpMM x h * grpMM y h) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  rcases eq_or_ne a b with hab | hab
  · simp [grpW, hab]
  rcases eq_or_ne c d with hcd | hcd
  · simp [grpW, hcd]
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (grpW_nonneg w hnn _) (grpW_nonneg w hnn _))
  rw [grp_sum_coincide]
  exact grp_core hK A A' hab hcd

/-- Second moment for one pair `(A, A')`. -/
private lemma grp_second_moment {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ} (hK : 0 < K)
    (w : ι → ι → ℝ) (hsymm : ∀ a b, w a b = w b a) (hnn : ∀ a b, 0 ≤ w a b) (P : ℝ)
    (hP : ∀ a, ∑ b ∈ univ.erase a, w a b ≤ P) (A A' : Fin K) :
    ∑ π : ι → Fin K, (∑ x : ι × ι, grpW w x * (grpInd A A' x π - ((1:ℝ) / K) ^ 2)) ^ 2
      ≤ (K:ℝ) ^ (Fintype.card ι) * ((1:ℝ) / K) ^ 2 * (4 * (Fintype.card ι : ℝ) * P ^ 2) := by
  have hexp : ∀ π : ι → Fin K,
      (∑ x : ι × ι, grpW w x * (grpInd A A' x π - ((1:ℝ) / K) ^ 2)) ^ 2
        = ∑ x : ι × ι, ∑ y : ι × ι, (grpW w x * grpW w y)
            * ((grpInd A A' x π - ((1:ℝ) / K) ^ 2) * (grpInd A A' y π - ((1:ℝ) / K) ^ 2)) := by
    intro π
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    ring
  have hswap : ∑ π : ι → Fin K, ∑ x : ι × ι, ∑ y : ι × ι, (grpW w x * grpW w y)
            * ((grpInd A A' x π - ((1:ℝ) / K) ^ 2) * (grpInd A A' y π - ((1:ℝ) / K) ^ 2))
      = ∑ x : ι × ι, ∑ y : ι × ι, (grpW w x * grpW w y) * ∑ π : ι → Fin K,
          ((grpInd A A' x π - ((1:ℝ) / K) ^ 2) * (grpInd A A' y π - ((1:ℝ) / K) ^ 2)) := by
    calc _ = ∑ x : ι × ι, ∑ π : ι → Fin K, ∑ y : ι × ι, (grpW w x * grpW w y)
            * ((grpInd A A' x π - ((1:ℝ) / K) ^ 2) * (grpInd A A' y π - ((1:ℝ) / K) ^ 2)) :=
          Finset.sum_comm
      _ = ∑ x : ι × ι, ∑ y : ι × ι, ∑ π : ι → Fin K, (grpW w x * grpW w y)
            * ((grpInd A A' x π - ((1:ℝ) / K) ^ 2) * (grpInd A A' y π - ((1:ℝ) / K) ^ 2)) :=
          Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
      _ = _ := Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl
          (fun y _ => by rw [Finset.mul_sum]))
  have hbound1 : ∑ x : ι × ι, ∑ y : ι × ι, (grpW w x * grpW w y) * ∑ π : ι → Fin K,
          ((grpInd A A' x π - ((1:ℝ) / K) ^ 2) * (grpInd A A' y π - ((1:ℝ) / K) ^ 2))
      ≤ ∑ x : ι × ι, ∑ y : ι × ι, (grpW w x * grpW w y) * ((K:ℝ) ^ (Fintype.card ι)
          * ((1:ℝ) / K) ^ 2 * ∑ h, grpMM x h * grpMM y h) :=
    Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => grp_term hK w hnn A A' x y))
  have hcomp : ∑ x : ι × ι, ∑ y : ι × ι, (grpW w x * grpW w y) * ((K:ℝ) ^ (Fintype.card ι)
          * ((1:ℝ) / K) ^ 2 * ∑ h, grpMM x h * grpMM y h)
      = ((K:ℝ) ^ (Fintype.card ι) * ((1:ℝ) / K) ^ 2) * ∑ h : ι, (∑ x : ι × ι, grpW w x * grpMM x h) ^ 2 := by
    have c3 : ∀ f : ι × ι → ι × ι → ι → ℝ,
        ∑ x : ι × ι, ∑ y : ι × ι, ∑ h : ι, f x y h = ∑ h : ι, ∑ x : ι × ι, ∑ y : ι × ι, f x y h := by
      intro f
      rw [Finset.sum_congr rfl (fun x _ => Finset.sum_comm)]
      exact Finset.sum_comm
    have e : ∀ h : ι, (∑ x : ι × ι, grpW w x * grpMM x h) ^ 2
        = ∑ x : ι × ι, ∑ y : ι × ι, (grpW w x * grpMM x h) * (grpW w y * grpMM y h) := by
      intro h; rw [sq, Finset.sum_mul_sum]
    simp only [e, Finset.mul_sum]
    rw [c3]
    refine Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun x _ =>
      Finset.sum_congr rfl (fun y _ => by ring)))
  have hs_le : ∀ h : ι, ∑ x : ι × ι, grpW w x * grpMM x h ≤ 2 * P := by
    intro h
    rw [grp_s_eq, grp_row, grp_col w hsymm]
    linarith [hP h]
  have hs_nn : ∀ h : ι, 0 ≤ ∑ x : ι × ι, grpW w x * grpMM x h := fun h =>
    Finset.sum_nonneg (fun x _ => mul_nonneg (grpW_nonneg w hnn x) (grpMM_nonneg x h))
  have hsq : ∑ h : ι, (∑ x : ι × ι, grpW w x * grpMM x h) ^ 2
      ≤ ∑ h : ι, (2 * P) ^ 2 :=
    Finset.sum_le_sum (fun h _ => by nlinarith [hs_nn h, hs_le h])
  have hNq : (0:ℝ) ≤ (K:ℝ) ^ (Fintype.card ι) * ((1:ℝ) / K) ^ 2 := by positivity
  rw [Finset.sum_congr rfl (fun π _ => hexp π), hswap]
  refine hbound1.trans (le_of_eq hcomp |>.trans ?_)
  refine mul_le_mul_of_nonneg_left hsq hNq |>.trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The grouping lemma. -/
theorem grouping {ι : Type} [Fintype ι] [DecidableEq ι] (K : ℕ) (hK : 1 ≤ K) (w : ι → ι → ℝ)
    (hsymm : ∀ a b, w a b = w b a) (hnn : ∀ a b, 0 ≤ w a b) (P : ℝ)
    (hP : ∀ a, ∑ b ∈ univ.erase a, w a b ≤ P) :
    ∃ π : ι → Fin K, ∀ A A' : Fin K,
      ∑ a, ∑ b ∈ univ.erase a, (if π a = A ∧ π b = A' then w a b else 0) ≤
        (∑ a, ∑ b ∈ univ.erase a, w a b) / (K : ℝ) ^ 2 +
          2 * P * Real.sqrt (Fintype.card ι) := by
  have hK0 : 0 < K := by omega
  have hKr : (K:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htot : ∑ π : ι → Fin K, ∑ A : Fin K, ∑ A' : Fin K,
      (∑ x : ι × ι, grpW w x * (grpInd A A' x π - ((1:ℝ) / K) ^ 2)) ^ 2
      ≤ (K:ℝ) ^ (Fintype.card ι) * (4 * (Fintype.card ι : ℝ) * P ^ 2) := by
    calc _ = ∑ A : Fin K, ∑ π : ι → Fin K, ∑ A' : Fin K,
            (∑ x : ι × ι, grpW w x * (grpInd A A' x π - ((1:ℝ) / K) ^ 2)) ^ 2 := Finset.sum_comm
      _ = ∑ A : Fin K, ∑ A' : Fin K, ∑ π : ι → Fin K,
            (∑ x : ι × ι, grpW w x * (grpInd A A' x π - ((1:ℝ) / K) ^ 2)) ^ 2 :=
          Finset.sum_congr rfl (fun A _ => Finset.sum_comm)
      _ ≤ ∑ A : Fin K, ∑ A' : Fin K, (K:ℝ) ^ (Fintype.card ι) * ((1:ℝ) / K) ^ 2
            * (4 * (Fintype.card ι : ℝ) * P ^ 2) :=
          Finset.sum_le_sum (fun A _ => Finset.sum_le_sum
            (fun A' _ => grp_second_moment hK0 w hsymm hnn P hP A A'))
      _ = (K:ℝ) ^ (Fintype.card ι) * (4 * (Fintype.card ι : ℝ) * P ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have hcard : ∑ _π : ι → Fin K, (4 * (Fintype.card ι : ℝ) * P ^ 2)
      = (K:ℝ) ^ (Fintype.card ι) * (4 * (Fintype.card ι : ℝ) * P ^ 2) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hne : (univ : Finset (ι → Fin K)).Nonempty := ⟨fun _ => ⟨0, hK0⟩, mem_univ _⟩
  obtain ⟨π, -, hπ⟩ := Finset.exists_le_of_sum_le hne (htot.trans_eq hcard.symm)
  have hn0 : (0:ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  have hc0 : 0 ≤ 2 * P * Real.sqrt (Fintype.card ι : ℝ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
    · simp [h0]
    · obtain ⟨a⟩ : Nonempty ι := Fintype.card_pos_iff.mp hpos
      have hP0 : 0 ≤ P := le_trans (Finset.sum_nonneg (fun b _ => hnn a b)) (hP a)
      exact mul_nonneg (mul_nonneg (by norm_num) hP0) (Real.sqrt_nonneg _)
  have hc2 : (2 * P * Real.sqrt (Fintype.card ι : ℝ)) ^ 2 = 4 * (Fintype.card ι : ℝ) * P ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hn0]; ring
  refine ⟨π, fun A A' => ?_⟩
  have e1 : ∑ a, ∑ b ∈ univ.erase a, (if π a = A ∧ π b = A' then w a b else 0)
      = ∑ x : ι × ι, grpW w x * grpInd A A' x π := by
    rw [grp_erase_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases h1 : x.1 = x.2 <;> by_cases h2 : π x.1 = A ∧ π x.2 = A' <;>
      simp [grpW, grpInd, h1, h2]
  have e2 : ∑ a, ∑ b ∈ univ.erase a, w a b = ∑ x : ι × ι, grpW w x := grp_erase_sum w
  have hdiff : ∑ a, ∑ b ∈ univ.erase a, (if π a = A ∧ π b = A' then w a b else 0)
      - (∑ a, ∑ b ∈ univ.erase a, w a b) / (K:ℝ) ^ 2
      = ∑ x : ι × ι, grpW w x * (grpInd A A' x π - ((1:ℝ) / K) ^ 2) := by
    rw [e1, e2]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  have hX2 : (∑ x : ι × ι, grpW w x * (grpInd A A' x π - ((1:ℝ) / K) ^ 2)) ^ 2
      ≤ 4 * (Fintype.card ι : ℝ) * P ^ 2 :=
    (grp_le_double (fun A A' => (∑ x : ι × ι, grpW w x * (grpInd A A' x π - ((1:ℝ) / K) ^ 2)) ^ 2)
      (fun _ _ => sq_nonneg _) A A').trans hπ
  have h' : (∑ x : ι × ι, grpW w x * (grpInd A A' x π - ((1:ℝ) / K) ^ 2)) ^ 2
      ≤ (2 * P * Real.sqrt (Fintype.card ι : ℝ)) ^ 2 := by
    rw [hc2]; exact hX2
  have hle := grp_le_of_sq _ _ hc0 h'
  linarith [hdiff, hle]

end RingCSP.Rcsp
