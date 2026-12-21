module

public import RingCSP.WR.ValCopy

@[expose] public section

namespace RingCSP.WR

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate Finset
open Groundwork Groundwork.Prog PaddedDescent.F VariableBound VariableBound.Net
open ClauseBound.ParityChecks (LD Vof)
open PaddedDescent.F.Mark (qv WfL occ)

variable {Q R : Type} [CommRing R]

/-- One term of `VW`. -/
private theorem WRV2_term (h : Q → R) {g n : ℕ} {D : Dat} (y : ℕ) (w : Wts Q n)
    (z : Fin g → List Bool) :
    (∏ a : Fin g, ((WD g n D y true a (z a) : ℤ) : R) * uA h g w a (z a)) *
      ∏ p ∈ pairs (Fin g),
        (if labD g n D y p.1 p.2 (z p.1) = labD g n D y p.2 p.1 (z p.2) then (1 : R) else 0) =
    by classical exact if ValC.Gd g n D z then
      (if ∀ a : Fin g, ValC.prof g n D y a (z a) = true then
        ((∏ a : Fin g, ValC.wz g n D true a (z a) : ℤ) : R) * ∏ a : Fin g, uA h g w a (z a)
      else 0) else 0 := by
  classical
  simp only [ValC.WD_eq]
  by_cases hp : ∀ a : Fin g, (ValC.base g n D a (z a) && ValC.prof g n D y a (z a)) = true
  · have hb1 : ∀ a : Fin g, ValC.base g n D a (z a) = true :=
      fun a => (Bool.and_eq_true _ _ ▸ hp a).1
    have hp1 : ∀ a : Fin g, ValC.prof g n D y a (z a) = true :=
      fun a => (Bool.and_eq_true _ _ ▸ hp a).2
    have hΨ : ∀ p ∈ pairs (Fin g),
        (if labD g n D y p.1 p.2 (z p.1) = labD g n D y p.2 p.1 (z p.2) then (1 : R) else 0) =
        if ∀ i < (2 : ℕ), str g n D p.1 p.2 i (z p.1) = str g n D p.2 p.1 i (z p.2)
        then 1 else 0 := by
      intro p hpp
      have hne : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.1 hpp).2
      exact if_congr (ValC.lab_agree_iff hne (hp1 p.1) (hp1 p.2)) rfl rfl
    have hPs : ∏ p ∈ pairs (Fin g),
        (if labD g n D y p.1 p.2 (z p.1) = labD g n D y p.2 p.1 (z p.2) then (1 : R) else 0) =
        if ∀ p ∈ pairs (Fin g), ∀ i < 2, str g n D p.1 p.2 i (z p.1) = str g n D p.2 p.1 i (z p.2)
        then 1 else 0 := by
      rw [Finset.prod_congr rfl hΨ, Finset.prod_ite_zero, Finset.prod_const_one]
      congr 1
    rw [hPs, Finset.prod_congr rfl fun a _ => by rw [if_pos (hp a)], if_pos hp1,
      Finset.prod_mul_distrib, Int.cast_prod]
    by_cases hG : ValC.Gd g n D z
    · have hall : ∀ p ∈ pairs (Fin g), ∀ i < 2,
          str g n D p.1 p.2 i (z p.1) = str g n D p.2 p.1 i (z p.2) :=
        fun p hpp => hG.2 p.1 p.2 (Finset.mem_filter.1 hpp).2
      rw [if_pos hG, if_pos hall, mul_one]
    · rw [if_neg hG, if_neg, mul_zero]
      intro h'
      exact hG ⟨hb1, fun a a' haa => h' (a, a') (Finset.mem_filter.2 ⟨Finset.mem_univ _, haa⟩)⟩
  · obtain ⟨a, ha⟩ := not_forall.1 hp
    rw [Finset.prod_eq_zero (Finset.mem_univ a) (by rw [if_neg ha]; simp), zero_mul]
    by_cases hG : ValC.Gd g n D z
    · rw [if_pos hG, if_neg]
      intro h'
      exact ha (by rw [hG.1 a, h' a]; rfl)
    · rw [if_neg hG]

/-- `n ≤ g · ⌈n/g⌉`. -/
private theorem WRV2_le_mul_qv {g n : ℕ} (hg : 0 < g) : n ≤ g * qv g n := by
  unfold qv
  have h1 := Nat.div_add_mod (n + g - 1) g
  have h2 := Nat.mod_lt (n + g - 1) hg
  generalize (n + g - 1) / g = q at h1 ⊢
  generalize (n + g - 1) % g = r at h1 h2
  omega

/-- The weights of the value bits of the settings of `(σ, P)` multiply to `uw`. -/
private theorem WRV2_prod_uA (h : Q → R) {g n : ℕ} {D : Dat} (hg : 0 < g) (w : Wts Q n)
    (σ : Fin n → Bool) (P : Finset ℕ) :
    ∏ a : Fin g, uA h g w a (ValC.st g n D (Mark.ext σ) P a) = uw h w σ := by
  set f : ℕ → R := fun x => if hx : x < n then (w ⟨x, hx⟩ (σ ⟨x, hx⟩)).ev h else 1 with hf
  have hA : ∀ a : Fin g, uA h g w a (ValC.st g n D (Mark.ext σ) P a) =
      ∏ r ∈ range (qv g n), f (a * qv g n + r) := by
    intro a
    unfold uA
    refine Finset.prod_congr rfl fun r hr => ?_
    rw [ValC.getD_st_lt _ _ _ (Finset.mem_range.1 hr)]
    by_cases hx : (a : ℕ) * qv g n + r < n
    · simp [hf, hx, Mark.ext]
    · simp [hf, hx]
  simp only [hA]
  rw [Fin.prod_univ_eq_prod_range (fun a => ∏ r ∈ range (qv g n), f (a * qv g n + r)) g]
  have hB : ∀ m : ℕ, ∏ a ∈ range m, ∏ r ∈ range (qv g n), f (a * qv g n + r) =
      ∏ x ∈ range (m * qv g n), f x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.prod_range_succ, ih, Nat.succ_mul, Finset.prod_range_add]
  rw [hB, ← Nat.add_sub_cancel' (WRV2_le_mul_qv (n := n) hg), Finset.prod_range_add,
    Finset.prod_eq_one (s := range (g * qv g n - n)) (fun x _ => by simp [hf]), mul_one]
  unfold uw
  rw [← Fin.prod_univ_eq_prod_range f n]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp [hf, v.2]

theorem vw_eq (h : Q → R) {k g n : ℕ} {D : Dat} (y : ℕ) (hg : 0 < g) (hw : WfD k n D) (w : Wts Q n) :
    VW R h g n D y w = ∑ σ : Fin n → Bool, uw h w σ *
      ((∑ P ∈ (vset (Mark.ext σ) D).powerset,
        by classical exact if Match g n D y P then wt D true P else 0 : ℤ) : R) := by
  classical
  unfold VW
  simp only [WRV2_term]
  rw [ValC.sum_goodR hg hw (fun z => if ∀ a : Fin g, ValC.prof g n D y a (z a) = true then
        ((∏ a : Fin g, ValC.wz g n D true a (z a) : ℤ) : R) * ∏ a : Fin g, uA h g w a (z a)
      else 0)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P hP => ?_
  have hP' : P ⊆ Finset.range (objs D).length :=
    (Finset.mem_powerset.1 hP).trans (Finset.filter_subset _ _)
  simp only [ValC.prod_wz_st hg hw _ hP', WRV2_prod_uA h hg w σ P]
  by_cases hM : Match g n D y P
  · rw [if_pos ((ValC.prof_st_iff _ hP').2 hM), if_pos hM, mul_comm]
  · rw [if_neg (fun h' => hM ((ValC.prof_st_iff _ hP').1 h')), if_neg hM]
    simp

end RingCSP.WR
