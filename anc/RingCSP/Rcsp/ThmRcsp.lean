module

public import RingCSP.Rcsp.General
public import RingCSP.Rcsp.GeneralArith
public import RingCSP.Rcsp.OracleBridge
public import RingCSP.Rcsp.IterArith
public import RingCSP.BruteForce

@[expose] public section

namespace RingCSP.Rcsp

open RingCSPSpec

private lemma u35_cwidth_ge_one (S : Shape) (hS : S.Reduced) (c : Fin S.m) : 1 ≤ S.cwidth c := by
  obtain ⟨x, hx⟩ := hS.2.1 c
  exact (RingCSP.one_le_width (hS.2.2.1 x)).trans
    (Finset.single_le_sum (fun y _ => RingCSP.width_nonneg y) hx)

private lemma u35_one_le_maxWidth (S : Shape) (hS : S.Reduced) : 1 ≤ S.maxWidth := by
  have hc0 : 1 ≤ S.cwidth ⟨0, hS.1⟩ := u35_cwidth_ge_one S hS _
  have hbdd : BddAbove (Set.range S.cwidth) := (Set.finite_range _).bddAbove
  unfold Shape.maxWidth
  exact hc0.trans (le_ciSup hbdd _)

private lemma u35_one_le_totalWidth (S : Shape) (hS : S.Reduced) : 1 ≤ S.totalWidth := by
  have h1 : (1:ℝ) ≤ S.m := by exact_mod_cast (show 1 ≤ S.m from hS.1)
  exact le_trans h1 (RingCSP.m_le_totalWidth hS)

/-- `(L+1)^2 ≤ c · 2^{δL}` for all `L ≥ 0`. -/
private lemma u35_poly (δ : ℝ) (hδ : 0 < δ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ L : ℝ, 0 ≤ L → (L + 1) ^ 2 ≤ c * (2 : ℝ) ^ (δ * L) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < δ * Real.log 2 := mul_pos hδ hlog
  have hpos : 0 < 2 / (δ * Real.log 2) := div_pos (by norm_num) ha
  have hK : 1 ≤ 2 / (δ * Real.log 2) + 1 := by linarith
  refine ⟨(2 / (δ * Real.log 2) + 1) ^ 2, one_le_pow₀ hK, ?_⟩
  intro L hL
  have hx : 0 ≤ δ * Real.log 2 * L / 2 := div_nonneg (mul_nonneg ha.le hL) (by norm_num)
  have h1 : δ * Real.log 2 * L / 2 + 1 ≤ Real.exp (δ * Real.log 2 * L / 2) :=
    Real.add_one_le_exp _
  set E := Real.exp (δ * Real.log 2 * L / 2) with hEdef
  have hE1 : 1 ≤ E := by linarith
  have hLE : L ≤ 2 / (δ * Real.log 2) * E := by
    have h2 : 2 / (δ * Real.log 2) * (δ * Real.log 2 * L / 2) = L := by
      field_simp
    have h3 := mul_le_mul_of_nonneg_left (show δ * Real.log 2 * L / 2 ≤ E by linarith) hpos.le
    linarith
  have h2 : (2:ℝ) ^ (δ * L) = Real.exp (δ * Real.log 2 * L) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  have hexp : Real.exp (δ * Real.log 2 * L) = E ^ 2 := by
    rw [hEdef, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hL1 : L + 1 ≤ (2 / (δ * Real.log 2) + 1) * E := by
    have : (2 / (δ * Real.log 2) + 1) * E = 2 / (δ * Real.log 2) * E + E := by ring
    linarith
  have hL0 : 0 ≤ L + 1 := by linarith
  calc (L + 1) ^ 2 ≤ ((2 / (δ * Real.log 2) + 1) * E) ^ 2 := pow_le_pow_left₀ hL0 hL1 2
    _ = (2 / (δ * Real.log 2) + 1) ^ 2 * E ^ 2 := by ring
    _ = (2 / (δ * Real.log 2) + 1) ^ 2 * (2:ℝ) ^ (δ * L) := by rw [h2, hexp]

/-- Choice of the level `j` with `3 e_j + 2/K_j² ≤ ε/2`. -/
private lemma u35_choose_j (ε : ℝ) (hε : 0 < ε) :
    ∃ j : ℕ, 3 * eseq j + 2 / ((Kseq j : ℕ) : ℝ) ^ 2 ≤ ε / 2 := by
  obtain ⟨j1, h1⟩ := exists_pow_lt_of_lt_one (div_pos hε (by norm_num : (0:ℝ) < 8))
    (by norm_num : (0.96:ℝ) < 1)
  obtain ⟨j2, h2⟩ := exists_pow_lt_of_lt_one (div_pos hε (by norm_num : (0:ℝ) < 8))
    (by norm_num : (1/2:ℝ) < 1)
  refine ⟨j1 + j2, ?_⟩
  have hA : (0.96:ℝ) ^ (j1 + j2) ≤ (0.96:ℝ) ^ j1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hB : (1/2:ℝ) ^ (j1 + j2) ≤ (1/2:ℝ) ^ j2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hKnat : 2 ^ (j1 + j2) ≤ Kseq (j1 + j2) := by
    calc 2 ^ (j1 + j2) ≤ 256 ^ (j1 + j2) := Nat.pow_le_pow_left (by norm_num) _
      _ ≤ 256 ^ (j1 + j2 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ Kseq (j1 + j2) := Kseq_ge _
  have hKreal : (2:ℝ) ^ (j1 + j2) ≤ ((Kseq (j1 + j2) : ℕ) : ℝ) := by exact_mod_cast hKnat
  have hpos : (0:ℝ) < 2 ^ (j1 + j2) := by positivity
  have hK1 : (1:ℝ) ≤ ((Kseq (j1 + j2) : ℕ) : ℝ) := le_trans (one_le_pow₀ (by norm_num)) hKreal
  have hK2 : 2 / ((Kseq (j1 + j2) : ℕ) : ℝ) ^ 2 ≤ 2 * (1/2:ℝ) ^ (j1 + j2) := by
    have hKK : (2:ℝ) ^ (j1 + j2) ≤ ((Kseq (j1 + j2) : ℕ) : ℝ) ^ 2 := by nlinarith
    calc 2 / ((Kseq (j1 + j2) : ℕ) : ℝ) ^ 2 ≤ 2 / (2:ℝ) ^ (j1 + j2) :=
          div_le_div_of_nonneg_left (by norm_num) hpos hKK
      _ = 2 * (1/2:ℝ) ^ (j1 + j2) := by rw [one_div_pow]; ring
  have hj1 : (0.96:ℝ) ^ (j1 + j2) < ε / 8 := lt_of_le_of_lt hA h1
  have hj2 : (1/2:ℝ) ^ (j1 + j2) < ε / 8 := lt_of_le_of_lt hB h2
  have he : eseq (j1 + j2) ≤ 0.51 * (0.96:ℝ) ^ (j1 + j2) := eseq_le _
  linarith

theorem thm_rcsp : RingCSPSpec.ThmRcsp := by
  unfold RingCSPSpec.ThmRcsp
  intro ε hε
  obtain ⟨j, hj⟩ := u35_choose_j ε hε
  obtain ⟨C, hC1, hgen⟩ := general_arith j
  obtain ⟨c, hc1, hpoly⟩ := u35_poly (ε / 2) (half_pos hε)
  have hall : ∀ S : Shape, ∃ P : List (Instr S), S.Reduced →
      (P.length ≤ generalCost j S.totalWidth S.maxWidth S.m ∧
        ∀ (R : Type) [CommRing R] (f : Fns S R),
          (runSLP S R f P).getLast? = some (partitionFn S R f)) := by
    intro S
    by_cases hS : S.Reduced
    · obtain ⟨P, hP, hcomp⟩ := OCost.toSpec (general j S hS)
      exact ⟨P, fun _ => ⟨hP, fun R _ f => hcomp R f⟩⟩
    · exact ⟨[], fun h => absurd h hS⟩
  choose A hA using hall
  refine ⟨C * c, one_le_mul_of_one_le_of_one_le hC1 hc1, A, ?_⟩
  intro S hS
  obtain ⟨hlen, hcomp⟩ := hA S hS
  unfold RingCSPSpec.ComputesWithin
  refine ⟨?_, hcomp⟩
  have hL1 := u35_one_le_totalWidth S hS
  have hB1 := u35_one_le_maxWidth S hS
  have hmL := RingCSP.m_le_totalWidth hS
  have hg := hgen S.totalWidth S.maxWidth S.m hL1 hB1 hmL
  have hlenR : ((A S).length : ℝ) ≤ (generalCost j S.totalWidth S.maxWidth S.m : ℝ) := by
    exact_mod_cast hlen
  set L := S.totalWidth with hLdef
  set B := S.maxWidth with hBdef
  have hL0 : 0 ≤ L := by linarith
  have hexp1 : (2:ℝ) ^ ((3 * eseq j + 2 / ((Kseq j : ℕ) : ℝ) ^ 2) * L) ≤ (2:ℝ) ^ (ε / 2 * L) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hj hL0)
  have hpoly' := hpoly L hL0
  have hCB : 0 ≤ C ^ B := Real.rpow_nonneg (by linarith) _
  have hY : 0 ≤ (2:ℝ) ^ (ε / 2 * L) := Real.rpow_nonneg (by norm_num) _
  have hYY : (2:ℝ) ^ (ε / 2 * L) * (2:ℝ) ^ (ε / 2 * L) = (2:ℝ) ^ (ε * L) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    ring
  have hmid : C ^ B * (2:ℝ) ^ ((3 * eseq j + 2 / ((Kseq j : ℕ) : ℝ) ^ 2) * L) * (L + 1) ^ 2
      ≤ C ^ B * (2:ℝ) ^ (ε / 2 * L) * (c * (2:ℝ) ^ (ε / 2 * L)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hexp1 hCB) hpoly' (sq_nonneg _) (mul_nonneg hCB hY)
  have hcB : c ≤ c ^ B := by
    have := Real.rpow_le_rpow_of_exponent_le hc1 hB1
    simpa using this
  have hCc : C ^ B * c ≤ (C * c) ^ B := by
    rw [Real.mul_rpow (by linarith) (by linarith)]
    exact mul_le_mul_of_nonneg_left hcB hCB
  calc ((A S).length : ℝ) ≤ (generalCost j L B S.m : ℝ) := hlenR
    _ ≤ C ^ B * (2:ℝ) ^ ((3 * eseq j + 2 / ((Kseq j : ℕ) : ℝ) ^ 2) * L) * (L + 1) ^ 2 := hg
    _ ≤ C ^ B * (2:ℝ) ^ (ε / 2 * L) * (c * (2:ℝ) ^ (ε / 2 * L)) := hmid
    _ = C ^ B * c * (2:ℝ) ^ (ε * L) := by rw [← hYY]; ring
    _ ≤ (C * c) ^ B * (2:ℝ) ^ (ε * L) :=
        mul_le_mul_of_nonneg_right hCc (Real.rpow_nonneg (by norm_num) _)

end RingCSP.Rcsp
