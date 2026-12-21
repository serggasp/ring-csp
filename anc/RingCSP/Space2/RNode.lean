module

public import RingCSP.Space2.RSubst
public import RingCSP.WR.SparseProg

@[expose] public section

namespace RingCSP.Space2

section

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecSpace RingCSPSpecSpace2 RingCSP.Space Finset
open RingCSP.WR Groundwork Groundwork.Prog PaddedDescent.F VariableBound VariableBound.Net
open ClauseBound.ParityChecks (LD Vof)
open PaddedDescent.F.Mark (qv WfL occ)

variable {Q : Type}

/-- Private: transport a correctness statement along a pointwise equality of values. -/
private theorem W1_congr {P : RP Q} {C : (R : Type) → [CommRing R] → Prop} {v v' : OVal Q}
    (hP : RCorrectAt P C v) (he : ∀ (R : Type) [CommRing R] (h : Q → R), v R h = v' R h) :
    RCorrectAt P C v' := by
  intro r R _ hC h regs
  rw [← he R h]
  exact hP r R hC h regs

/-- Private: the program `[.one r]` computes the value `1`. -/
private theorem W1_one_correct (C : (R : Type) → [CommRing R] → Prop) :
    RCorrectAt (Q := Q) (fun r : ℕ => [RInstr.one r]) C (fun _ _ _ => 1) := by
  intro r R _ _ h regs
  simp [rrunFrom, rstep]

/-- Private: `[.one r]` names only register `r`. -/
private theorem W1_one_regs : RRegsIn (Q := Q) (fun r : ℕ => [RInstr.one r]) 1 := by
  intro r ins hins i hi
  simp only [List.mem_singleton] at hins
  subst hins
  simp [RInstr.regs] at hi
  omega

/-- Private: a list product over `range N` is the `Finset` product. -/
private theorem W1_list_prod_range {R : Type} [CommRing R] (f : ℕ → R) (N : ℕ) :
    ((List.range N).map f).prod = ∏ r ∈ Finset.range N, f r := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]
    simp

/-- Private: the factor program of a node value: the product of the weights of the value bits. -/
private theorem W1_prod_regs (g n : ℕ) (D : Dat) (y : ℕ) (w : Wts Q n)
    (q : EvalIdx (netShape g n D y)) (z : List Bool) :
    RRegsIn (rprodL (fun i : ℕ => if hi : q.1.val * qv g n + i < n then
        rWE (w ⟨_, hi⟩ (z.getD i false)) else fun r => [RInstr.one r]) (List.range (qv g n))) 2 := by
  have hP' : ∀ i ∈ List.range (qv g n), RRegsIn
      (if hi : q.1.val * qv g n + i < n then
        rWE (w ⟨_, hi⟩ (z.getD i false)) else fun r => [RInstr.one r]) 1 := by
    intro i _
    by_cases hr : q.1.val * qv g n + i < n
    · simp only [dif_pos hr]
      exact rWE_regs _
    · simp only [dif_neg hr]
      exact W1_one_regs
  exact rprodL_regs _ (List.range (qv g n)) 1 hP' (by norm_num)

/-- Private: the factor program computes the product of the weights of the value bits. -/
private theorem W1_prod_correct (g n : ℕ) (D : Dat) (y : ℕ) (w : Wts Q n)
    (q : EvalIdx (netShape g n D y)) (z : List Bool) (C : (R : Type) → [CommRing R] → Prop) :
    RCorrectAt (rprodL (fun i : ℕ => if hi : q.1.val * qv g n + i < n then
        rWE (w ⟨_, hi⟩ (z.getD i false)) else fun r => [RInstr.one r]) (List.range (qv g n)))
      C (fun R _ h => uA h g w q.1 z) := by
  have hP' : ∀ i ∈ List.range (qv g n), RCorrectAt
      (if hi : q.1.val * qv g n + i < n then
        rWE (w ⟨_, hi⟩ (z.getD i false)) else fun r => [RInstr.one r]) C
      (fun R _ h => if hr : q.1.val * qv g n + i < n then
        (w ⟨_, hr⟩ (z.getD i false)).ev h else 1) := by
    intro i _
    by_cases hr : q.1.val * qv g n + i < n
    · simp only [dif_pos hr]
      exact rWE_correct _ C
    · simp only [dif_neg hr]
      exact W1_one_correct C
  have hR' : ∀ i ∈ List.range (qv g n), RRegsIn
      (if hi : q.1.val * qv g n + i < n then
        rWE (w ⟨_, hi⟩ (z.getD i false)) else fun r => [RInstr.one r]) 1 := by
    intro i _
    by_cases hr : q.1.val * qv g n + i < n
    · simp only [dif_pos hr]
      exact rWE_regs _
    · simp only [dif_neg hr]
      exact W1_one_regs
  refine W1_congr (rprodL_correct _ (List.range (qv g n)) C _ 1 hP' hR') ?_
  intro R _ h
  simp only [uA]
  exact W1_list_prod_range _ _

/-- Private: the number of the instructions of one factor program is `1 + 2 qv`. -/
private theorem W1_prod_len (g n : ℕ) (D : Dat) (y : ℕ) (w : Wts Q n)
    (q : EvalIdx (netShape g n D y)) (z : List Bool) (r : ℕ) :
    (rprodL (fun i : ℕ => if hi : q.1.val * qv g n + i < n then
        rWE (w ⟨_, hi⟩ (z.getD i false)) else fun r => [RInstr.one r]) (List.range (qv g n)) r).length
      = 1 + 2 * qv g n := by
  rw [length_rprodL]
  have hc : ∀ i ∈ List.range (qv g n),
      ((if hi : q.1.val * qv g n + i < n then
        rWE (w ⟨_, hi⟩ (z.getD i false)) else fun r => [RInstr.one r]) (r + 1)).length + 1 = 2 := by
    intro i _
    by_cases hr : q.1.val * qv g n + i < n
    · simp only [dif_pos hr]
      rw [length_rWE]
    · simp only [dif_neg hr]
      rfl
  rw [List.map_congr_left (g := fun _ => 2) hc, List.map_const', List.sum_replicate,
    List.length_range, smul_eq_mul]
  ring

/-- Private: one summand of the node sum (a constant times the product) has `≤ 6B+2qv+15`
instructions after its base shift. -/
private theorem W1_child_regs (g n : ℕ) (D : Dat) (y : ℕ) (w : Wts Q n)
    (q : EvalIdx (netShape g n D y)) (z : List Bool) :
    RRegsIn (rmulP (rconstP (Q := Q) (WD g n D y true q.1 z))
      (rprodL (fun i : ℕ => if hi : q.1.val * qv g n + i < n then
        rWE (w ⟨_, hi⟩ (z.getD i false)) else fun r => [RInstr.one r]) (List.range (qv g n)))) 3 := by
  have h2 := rmulP_regs (rconstP (Q := Q) (WD g n D y true q.1 z))
    (rprodL (fun i : ℕ => if hi : q.1.val * qv g n + i < n then
        rWE (w ⟨_, hi⟩ (z.getD i false)) else fun r => [RInstr.one r]) (List.range (qv g n)))
    2 2 (rconstP_regs _) (W1_prod_regs g n D y w q z) (by norm_num)
  exact h2.mono (by norm_num)

theorem rnodeProg_correct (g n : ℕ) (D : Dat) (y : ℕ) (w : Wts Q n)
    (q : EvalIdx (netShape g n D y)) (C : (R : Type) → [CommRing R] → Prop) :
    RCorrectAt (rnodeProg g n D y w q) C (fun R _ h => nodeVal R h g n D y w q.1 q.2) := by
  unfold rnodeProg
  refine W1_congr (rsumL_correct (fun z : List Bool => rmulP
      (rconstP (Q := Q) (WD g n D y true q.1 z))
      (rprodL (fun i : ℕ => if hi : q.1.val * qv g n + i < n then
        rWE (w ⟨_, hi⟩ (z.getD i false)) else fun r => [RInstr.one r]) (List.range (qv g n))))
    (agreeZ g n D y q.1 q.2).toList C
    (fun z R _ h => ((WD g n D y true q.1 z : ℤ) : R) * uA h g w q.1 z) 3 ?_ ?_) ?_
  · intro z _
    exact rmulP_correct _ _ C _ _ 2 (rconstP_correct _ C) (W1_prod_correct g n D y w q z C)
      (W1_prod_regs g n D y w q z)
  · intro z _
    exact W1_child_regs g n D y w q z
  · intro R _ h
    simp only [nodeVal, Finset.sum_map_toList]

theorem rnodeProg_regs (g n : ℕ) (D : Dat) (y : ℕ) (w : Wts Q n)
    (q : EvalIdx (netShape g n D y)) : RRegsIn (rnodeProg g n D y w q) 4 := by
  unfold rnodeProg
  exact rsumL_regs _ _ 3 (fun z _ => W1_child_regs g n D y w q z) (by norm_num)

theorem length_rnodeProg_le (g n : ℕ) (D : Dat) (y : ℕ) (w : Wts Q n)
    (q : EvalIdx (netShape g n D y)) (B P : ℕ)
    (hW : ∀ z, |WD g n D y true q.1 z| ≤ 2 ^ B) (hP : qv g n + (tch g n D q.1).length ≤ P)
    (r : ℕ) :
    (rnodeProg g n D y w q r).length ≤ 2 ^ P * (6 * B + 2 * qv g n + 30) + 1 := by
  unfold rnodeProg
  rw [length_rsumL]
  have hterm : ∀ z : List Bool,
      ((rmulP (rconstP (Q := Q) (WD g n D y true q.1 z))
        (rprodL (fun i : ℕ => if hi : q.1.val * qv g n + i < n then
          rWE (w ⟨_, hi⟩ (z.getD i false)) else fun r => [RInstr.one r])
          (List.range (qv g n)))) (r + 1)).length + 1 ≤ 6 * B + 2 * qv g n + 15 := by
    intro z
    have h1 := length_rconstP_le (Q := Q) (WD g n D y true q.1 z) B (r + 1) (hW z)
    have h2 := W1_prod_len g n D y w q z (r + 1 + 1)
    rw [length_rmulP]
    omega
  have hcard : (agreeZ g n D y q.1 q.2).card ≤ 2 ^ P := by
    calc (agreeZ g n D y q.1 q.2).card
        ≤ (words (qv g n + (tch g n D q.1).length)).card :=
          Finset.card_filter_le _ _
      _ = 2 ^ (qv g n + (tch g n D q.1).length) := card_words _
      _ ≤ 2 ^ P := Nat.pow_le_pow_right (by norm_num) hP
  have hsum := Finset.sum_le_card_nsmul (agreeZ g n D y q.1 q.2) _ _ (fun z _ => hterm z)
  rw [Finset.sum_map_toList]
  rw [smul_eq_mul] at hsum
  have hcard' := Nat.mul_le_mul_right (6 * B + 2 * qv g n + 15) hcard
  have hX : 2 ^ P * (6 * B + 2 * qv g n + 15) ≤ 2 ^ P * (6 * B + 2 * qv g n + 30) :=
    Nat.mul_le_mul_left _ (by omega)
  linarith

theorem rprofProg_correct (A₀ : RAlg) (g n : ℕ) (D : Dat) (y : ℕ) (w : Wts Q n)
    (C : (R : Type) → [CommRing R] → Prop)
    (hA : ∀ (R : Type) [CommRing R] (env : SQuery (netShape g n D y) → R),
      rrun env (A₀ (netShape g n D y)) 0 =
        partitionFn (netShape g n D y) R (fun c θ => env ⟨c, θ⟩)) :
    RCorrectAt (rprofProg A₀ g n D y w) C (fun R _ h => VW R h g n D y w) := by
  have key := rSubstAt_correct (rnodeProg g n D y w) (A₀ (netShape g n D y)) C
    (fun q R _ h => nodeVal R h g n D y w q.1 q.2) 4 (fun q => rnodeProg_correct g n D y w q C)
    (fun q => rnodeProg_regs g n D y w q)
    (fun R _ env => partitionFn (netShape g n D y) R (fun c θ => env ⟨c, θ⟩))
    (fun R _ _ env => hA R env)
  unfold rprofProg
  intro r R _ hC h regs
  refine (key r R hC h regs).trans ?_
  exact partitionFn_netShape h g n D y w

theorem rprofProg_regs (A₀ : RAlg) (g n : ℕ) (D : Dat) (y : ℕ) (w : Wts Q n) :
    RRegsIn (rprofProg A₀ g n D y w) (rNumRegs (A₀ (netShape g n D y)) + 5) := by
  unfold rprofProg
  exact (rSubstAt_regs _ _ 4 (fun q => rnodeProg_regs g n D y w q) (by norm_num)).mono
    (by omega)

theorem length_rprofProg_le (A₀ : RAlg) (g n : ℕ) (D : Dat) (y : ℕ) (w : Wts Q n) (L : ℕ)
    (hL : ∀ q r, (rnodeProg g n D y w q r).length ≤ L) (r : ℕ) :
    (rprofProg A₀ g n D y w r).length ≤
      rNumRegs (A₀ (netShape g n D y)) + 1 + (A₀ (netShape g n D y)).length * (L + 2) := by
  unfold rprofProg
  exact length_rSubstAt_le _ _ L hL r

end

end RingCSP.Space2
