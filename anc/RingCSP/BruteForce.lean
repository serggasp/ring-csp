module

public import RingCSP.SLP

/-!
# The brute-force straight-line program for the partition function

The program sums, over all full assignments `φ`, the product over constraints `c` of
`f c (φ|_{S_c})`. It has exactly `|FullAssign| · (2m + 2) + 1` instructions
(`length_bruteForce`), and computes `partitionFn` over every commutative ring
(`computes_bruteForce`).

For reduced shapes the number of full assignments is at most `2^L`, because every variable lies
in some scope (`sum_width_le_totalWidth`), and `m ≤ L`, because each constraint has width at
least 1 (`m_le_totalWidth`). This gives `ComputesWithin bruteForce S (2^{4L})`
(`bruteForce_computesWithin`), the `2^{O(L)}` base case of the paper.
-/

@[expose] public section

namespace RingCSP

open RingCSPSpec SLP

variable (S : Shape)

/-- The program for one term `Π_c f_c(φ|_{S_c})` of the partition function. -/
def termProg (φ : S.FullAssign) : List (Instr S) :=
  prodProg (fun c => [Instr.eval c (fun x => φ x)]) (List.finRange S.m)

/-- The brute-force algorithm: the sum of all terms, over a list of all full assignments. -/
noncomputable def bruteForce : Alg := fun S =>
  sumProg (termProg S) (Finset.univ : Finset S.FullAssign).toList

@[simp] theorem length_termProg (φ : S.FullAssign) : (termProg S φ).length = 2 * S.m + 1 := by
  simp [termProg]; omega

theorem card_fullAssign : Fintype.card S.FullAssign = ∏ x, S.dom x := by
  simp [Shape.FullAssign, Fintype.card_pi]

/-- Exact length of the brute-force program. -/
theorem length_bruteForce :
    (bruteForce S).length = (∏ x, S.dom x) * (2 * S.m + 2) + 1 := by
  simp only [bruteForce, length_sumProg, length_termProg, List.map_const', List.sum_replicate,
    Finset.length_toList, Finset.card_univ, card_fullAssign, smul_eq_mul]
  ring

theorem computes_termProg (φ : S.FullAssign) :
    Computes (termProg S φ) (fun _ _ f => ∏ c : Fin S.m, f c (fun x => φ x)) := by
  have h := computes_prodProg (P := fun c => [Instr.eval c (fun x => φ x)])
    (v := fun c _ _ f => f c (fun x => φ x)) (List.finRange S.m)
    (fun c _ => computes_eval c _)
  intro R _ f
  unfold termProg
  rw [h R f]
  simp only [Fin.prod_univ_def]

/-- The brute-force program computes the partition function. -/
theorem computes_bruteForce : Computes (bruteForce S) (fun R _ f => partitionFn S R f) := by
  have h := computes_sumProg (P := termProg S)
    (v := fun φ _ _ f => ∏ c : Fin S.m, f c (fun x => φ x))
    (Finset.univ : Finset S.FullAssign).toList (fun φ _ => computes_termProg S φ)
  intro R _ f
  rw [bruteForce, h R f]
  simp only [Finset.sum_map_toList, partitionFn]

/-- `ComputesWithin` for the exact length of the brute-force program. -/
theorem bruteForce_computesWithin_exact :
    ComputesWithin bruteForce S (((∏ x, S.dom x) * (2 * S.m + 2) + 1 : ℕ) : ℝ) :=
  ⟨by rw [length_bruteForce], fun R _ f => computes_bruteForce S R f⟩

/-! ### Bounds in terms of the total width -/

variable {S}

theorem width_nonneg (x : Fin S.n) : 0 ≤ S.width x :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast S.dom_pos x)

theorem one_le_width (h : 2 ≤ S.dom x) : 1 ≤ S.width x := by
  rw [Shape.width, ← Real.logb_self_eq_one (b := 2) (by norm_num)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast h)

theorem two_rpow_width (x : Fin S.n) : (2 : ℝ) ^ S.width x = S.dom x :=
  Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast S.dom_pos x)

/-- The number of full assignments is `2^{Σ_x width x}`. -/
theorem prod_dom_eq : ((∏ x, S.dom x : ℕ) : ℝ) = (2 : ℝ) ^ (∑ x, S.width x) := by
  rw [Real.rpow_sum_of_pos (by norm_num)]
  push_cast
  simp [two_rpow_width]

/-- If every variable lies in some scope, the sum of the widths of the variables is at most `L`. -/
theorem sum_width_le_totalWidth (hcov : ∀ x, ∃ c, x ∈ S.scope c) :
    ∑ x, S.width x ≤ S.totalWidth := by
  classical
  have hL : S.totalWidth = ∑ x, ∑ c, if x ∈ S.scope c then S.width x else 0 := by
    rw [Finset.sum_comm]
    unfold Shape.totalWidth Shape.cwidth
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hL]
  refine Finset.sum_le_sum fun x _ => ?_
  obtain ⟨c, hc⟩ := hcov x
  have := Finset.single_le_sum (f := fun c => if x ∈ S.scope c then S.width x else 0)
    (fun c _ => by split_ifs <;> simp [width_nonneg]) (Finset.mem_univ c)
  simpa [hc] using this

/-- In a reduced shape every constraint has width at least 1, so `m ≤ L`. -/
theorem m_le_totalWidth (hS : S.Reduced) : (S.m : ℝ) ≤ S.totalWidth := by
  have hc : ∀ c, 1 ≤ S.cwidth c := by
    intro c
    obtain ⟨x, hx⟩ := hS.2.1 c
    exact (one_le_width (hS.2.2.1 x)).trans
      (Finset.single_le_sum (fun y _ => width_nonneg y) hx)
  have := Finset.sum_le_sum (s := Finset.univ) fun c _ => hc c
  simpa [Shape.totalWidth] using this

/-- For `L ≥ 1`: `2L + 3 ≤ 2^{3L}`. -/
theorem two_mul_add_three_le (L : ℝ) (hL : 1 ≤ L) : 2 * L + 3 ≤ (2 : ℝ) ^ (3 * L) := by
  have h8 : (2 : ℝ) ^ (3 * L) = (1 + 7) ^ L := by
    rw [Real.rpow_mul (by norm_num)]
    norm_num
  have := one_add_mul_self_le_rpow_one_add (s := 7) (by norm_num) hL
  rw [h8]
  linarith

/-- The brute-force bound for reduced shapes: at most `2^{4L}` instructions. -/
theorem length_bruteForce_le (hS : S.Reduced) :
    ((bruteForce S).length : ℝ) ≤ (2 : ℝ) ^ (4 * S.totalWidth) := by
  set L := S.totalWidth
  have hm := m_le_totalWidth hS
  have hm1 : (1 : ℝ) ≤ S.m := by exact_mod_cast hS.1
  have hL1 : 1 ≤ L := hm1.trans hm
  have hN : ((∏ x, S.dom x : ℕ) : ℝ) ≤ (2 : ℝ) ^ L := by
    rw [prod_dom_eq]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (sum_width_le_totalWidth hS.2.2.2)
  have h2L : (1 : ℝ) ≤ (2 : ℝ) ^ L := Real.one_le_rpow (by norm_num) (by linarith)
  have hsplit : (2 : ℝ) ^ (4 * L) = (2 : ℝ) ^ L * (2 : ℝ) ^ (3 * L) := by
    rw [← Real.rpow_add (by norm_num)]
    ring_nf
  rw [length_bruteForce, hsplit]
  push_cast at hN ⊢
  have h3 := two_mul_add_three_le L hL1
  calc (∏ x, (S.dom x : ℝ)) * (2 * S.m + 2) + 1
      ≤ (2 : ℝ) ^ L * (2 * L + 2) + (2 : ℝ) ^ L := by
        gcongr
    _ = (2 : ℝ) ^ L * (2 * L + 3) := by ring
    _ ≤ (2 : ℝ) ^ L * (2 : ℝ) ^ (3 * L) := by gcongr

/-- **Base case.** For every reduced shape, the brute-force program computes the partition
function with at most `2^{4L}` instructions. -/
theorem bruteForce_computesWithin (hS : S.Reduced) :
    ComputesWithin bruteForce S ((2 : ℝ) ^ (4 * S.totalWidth)) :=
  ⟨length_bruteForce_le hS, fun R _ f => computes_bruteForce S R f⟩

end RingCSP
