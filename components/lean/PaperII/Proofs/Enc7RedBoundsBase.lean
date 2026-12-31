import PaperII.Proofs.Enc7Rounding
import PaperII.Proofs.Enc7BijTreeAll
import PaperII.Proofs.Enc7ParamsFixed

/-! Bounds half of `RedF.EncReductionFixedExplicit`, basic facts: the canonical version of the
input, `N_{σ,E}(A) < 2^K` (without the naming property), `0 ≤ Z(𝒬_o^A) < 2^K` for kept outer
indices, and the instances `𝒬_∅` and *Small `N`*. -/

namespace PaperII.Batch7.Proofs.RedBounds

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.RedF PaperII.Batch7.Proofs

open Classical

noncomputable section

variable (x : RedInput)

/-! ### The canonical version of the input -/

lemma canonX_r : (canonX x).I0.r = x.I0.r := by
  exact List.length_map _

lemma canonX_Nfix : (canonX x).Nfix = x.Nfix := by
  unfold RedInput.Nfix; rw [canonX_r]; rfl

lemma canonX_lamR : (canonX x).lamR = x.lamR := by
  unfold RedInput.lamR; rw [canonX_r]; rfl

lemma hyp_canonX {B C : ℕ} (h : x.Hyp B C) : (canonX x).Hyp B C := by
  refine ⟨OrderInst.InClass_canon _ h.1, ?_, ?_, h.2.2.2⟩
  · show x.I0.canon.encLen ≤ x.I0.n0 ^ C
    rw [OrderInst.encLen_canon]; exact h.2.1
  · intro c hc a ha
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    rw [OrderInst.canon_f_of_mem x.I0 c' ha]
    exact h.2.2.1 c' hc' a ha

/-! ### `N_{σ,E}(A) < 2^K` and the kept summands -/

lemma Ncount_lt {C : ℕ} (ν : NamingFn x C (wν x)) (F : ℕ) (A : (Fin (k x) → Bool) → ℕ)
    (hA : ∀ b, A b < 2 ^ x.μ') (s : Bool) (E : ℕ) :
    Ncount (C := C) x F s E ν A < 2 ^ Kf x C := by
  have hT : PaperII.Batch6.EncTruncCodesM := PaperII.Batch6.TruncCodesProof.encTruncCodesM
  have h := Ncount_le ν F A hT hA s E
  have h1 := card_FS x C
  have h2 := (card_STC x).trans (Nat.pow_le_pow_right (by norm_num) (M1_le_ceil x))
  have hK : Kf x C = (Nat.clog 2 (Φ x C) + ⌈(nV x : ℝ) * Real.logb 2 3⌉₊) +
      (3 * R1 x C + M1 x * (2 * lν x + 1)) + x.μ' := by
    unfold Kf H' H0; ring
  rw [hK]
  generalize Nat.clog 2 (Φ x C) = a at h1 ⊢
  generalize ⌈(nV x : ℝ) * Real.logb 2 3⌉₊ = b at h2 ⊢
  generalize 3 * R1 x C + M1 x * (2 * lν x + 1) = c at h ⊢
  generalize Ncount (C := C) x F s E ν A = N at h ⊢
  generalize (FS x C).card = p at h h1
  generalize (STC x).card = q at h h2
  have hY : p * q * 2 ^ c ≤ 2 ^ (a + b + c) := by
    rw [pow_add, pow_add]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2)
  have hμ : 1 ≤ 2 ^ x.μ' := Nat.one_le_two_pow
  have hpos : 0 < 2 ^ (a + b + c) := by positivity
  rw [pow_add]
  calc N ≤ 2 ^ (a + b + c) * (2 ^ x.μ' - 1) := h.trans (Nat.mul_le_mul_right _ hY)
    _ < 2 ^ (a + b + c) * 2 ^ x.μ' := Nat.mul_lt_mul_of_pos_left (by omega) hpos

/-- `0 ≤ Z(𝒬_o^A) < 2^K` for every kept outer index (`enc:bijection-fixed` and
`N_{σ,E}(A) < 2^K`). -/
lemma Qo_ZA_bounds {B C : ℕ} (hx : PFHyp B C x) (A : (Fin (k x) → Bool) → ℕ)
    (hA : ∀ b, A b < 2 ^ x.μ') {F : ℕ} {s : Bool} {E : ℕ} {o : OuterIdx x C}
    (ho : o ∈ outerSet x C B) (hk : Kept x C F s E o) :
    0 ≤ (Qo x C o).ZA A ∧ (Qo x C o).ZA A < 2 ^ Kf x C := by
  obtain ⟨hsum, hnn⟩ := Bij.encBijectionFixedM B C x hx F s E A
  refine ⟨hnn o ho, ?_⟩
  have hmem : o ∈ (outerSet x C B).filter (Kept x C F s E) := Finset.mem_filter.2 ⟨ho, hk⟩
  have hle : (Qo x C o).ZA A ≤ ∑ o' ∈ (outerSet x C B).filter (Kept x C F s E), (Qo x C o').ZA A :=
    Finset.single_le_sum (fun o' ho' => hnn o' (Finset.mem_filter.1 ho').1) hmem
  rw [← hsum] at hle
  have hlt := Ncount_lt x (νF x C) F A hA s E
  have : ((Ncount (C := C) x F s E (νF x C) A : ℕ) : ℤ) < ((2 ^ Kf x C : ℕ) : ℤ) := by
    exact_mod_cast hlt
  push_cast at this
  omega

/-! ### `𝒬_∅` -/

lemma qEmpty_ZA (k' : ℕ) {m : ℕ} (A : (Fin m → Bool) → ℕ) : (NF.qEmpty k').ZA A = 0 := by
  unfold YInst.ZA
  refine Finset.sum_eq_zero fun φ _ => ?_
  by_cases hk : k' = 0
  · simp [NF.qEmpty, hk]
  · have : ((NF.qEmpty k').cons.map fun c => c.f fun z => φ z).prod = 0 := by
      simp only [NF.qEmpty, hk, if_false]
      rw [List.prod_eq_zero_iff, List.mem_map]
      exact ⟨_, List.mem_ofFn.2 ⟨⟨0, by omega⟩, rfl⟩, rfl⟩
    rw [this, mul_zero]

lemma count_singletons (k' : ℕ) (z : Fin k') :
    ((List.ofFn fun i : Fin k' => (⟨{i}, fun _ => 0⟩ : BoolConstraint k' ℤ)).filter
      fun c => decide (z ∈ c.scope)).length = 1 := by
  rw [List.ofFn_eq_map, List.filter_map, List.length_map, ← List.countP_eq_length_filter]
  have : ((fun c : BoolConstraint k' ℤ => decide (z ∈ c.scope)) ∘
      fun i : Fin k' => (⟨{i}, fun _ => 0⟩ : BoolConstraint k' ℤ)) = fun i => i == z := by
    funext i; by_cases h : i = z
    · subst h; simp
    · have h' : ¬ z = i := fun e => h e.symm
      simp [h, h']
  rw [this, ← List.count, List.count_eq_one_of_mem (List.nodup_finRange k') (List.mem_finRange z)]

lemma qEmpty_twoScopes (k' : ℕ) : (NF.qEmpty k').TwoScopes := by
  refine ⟨fun a b h => h, fun z => ?_⟩
  have hz : ∃ i, (NF.qEmpty k').y i = z := ⟨z, rfl⟩
  rw [if_pos hz]
  have hk : k' ≠ 0 := by have := z.2; change (z : ℕ) < k' at this; omega
  unfold YInst.occ
  simp only [NF.qEmpty, hk, if_false]
  exact count_singletons k' z

/-! ### The instance of *Small `N`* -/

lemma smallInst_twoScopes : (smallInst x).TwoScopes := by
  refine ⟨fun a b h => h, fun z => ?_⟩
  have hz : ∃ i, (smallInst x).y i = z := ⟨z, rfl⟩
  rw [if_pos hz]
  unfold YInst.occ
  simp only [smallInst, List.filter]
  split
  · rfl
  · next h => exact absurd h (by simp only [decide_eq_false_iff_not, not_not]; exact Finset.mem_univ _)

lemma smallInst_ZA (A : (Fin x.U.card → Bool) → ℕ) :
    (smallInst x).ZA A = ∑ φ : Fin x.U.card → Bool, (A φ : ℤ) *
      ((x.I0.assignments.filter fun a => x.restrictU a = φ ∧ x.I0.weight a = 1).card : ℤ) := by
  unfold YInst.ZA
  refine Finset.sum_congr rfl fun φ _ => ?_
  have hr : (smallInst x).readY (k := x.U.card) φ = φ := by
    funext i; unfold YInst.readY; rw [dif_pos (show (i : ℕ) < (smallInst x).nY from i.2)]; rfl
  rw [hr]
  simp [smallInst]

lemma smallInst_ZA_nonneg (A : (Fin x.U.card → Bool) → ℕ) : 0 ≤ (smallInst x).ZA A := by
  rw [smallInst_ZA]; positivity

lemma smallInst_ZA_le (A : (Fin x.U.card → Bool) → ℕ) (hA : ∀ b, A b < 2 ^ x.μ') :
    (smallInst x).ZA A ≤ ((2 ^ x.μ' - 1 : ℕ) : ℤ) * x.I0.assignments.card := by
  rw [smallInst_ZA]
  have hfib := Finset.card_eq_sum_card_fiberwise (f := x.restrictU) (s := x.I0.assignments)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  calc ∑ φ : Fin x.U.card → Bool, (A φ : ℤ) *
        ((x.I0.assignments.filter fun a => x.restrictU a = φ ∧ x.I0.weight a = 1).card : ℤ)
      ≤ ∑ φ : Fin x.U.card → Bool, ((2 ^ x.μ' - 1 : ℕ) : ℤ) *
        ((x.I0.assignments.filter fun a => x.restrictU a = φ).card : ℤ) := by
        refine Finset.sum_le_sum fun φ _ => ?_
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · have := hA φ; exact_mod_cast (by omega : A φ ≤ 2 ^ x.μ' - 1)
        · exact_mod_cast Finset.card_le_card (fun a ha => by
            simp only [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.1⟩)
    _ = _ := by
        rw [← Finset.mul_sum]; congr 1; rw [hfib]; push_cast; rfl

lemma assignments_card_le {B C : ℕ} (h : x.Hyp B C) :
    x.I0.assignments.card ≤ (x.I0.n0 ^ C + 1) ^ x.I0.n0 := by
  unfold OrderInst.assignments
  rw [Fintype.card_piFinset]
  calc ∏ v, (Finset.Icc (x.I0.lo v : ℤ) (x.I0.hi v)).card ≤ ∏ _v : Fin x.I0.n0, (x.I0.n0 ^ C + 1) :=
        Finset.prod_le_prod' fun v _ => by
          rw [Int.card_Icc]; have := h.1.1 v; omega
    _ = _ := by simp

lemma pow_le_two_pow_ceil (C Nstar m : ℕ) (hm : m ≤ Nstar) :
    (m ^ C + 1) ^ m ≤ 2 ^ ⌈(Nstar : ℝ) * Real.logb 2 ((Nstar : ℝ) ^ C + 2)⌉₊ := by
  have h1 : (m ^ C + 1) ^ m ≤ (Nstar ^ C + 2) ^ Nstar :=
    calc (m ^ C + 1) ^ m ≤ (Nstar ^ C + 2) ^ m :=
          Nat.pow_le_pow_left (by have := Nat.pow_le_pow_left hm C; omega) _
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hm
  have h2 : (((Nstar ^ C + 2) ^ Nstar : ℕ) : ℝ) ≤
      ((2 ^ ⌈(Nstar : ℝ) * Real.logb 2 ((Nstar : ℝ) ^ C + 2)⌉₊ : ℕ) : ℝ) := by
    have hb : (0 : ℝ) < (Nstar : ℝ) ^ C + 2 := by positivity
    push_cast
    rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_natCast ((Nstar : ℝ) ^ C + 2)]
    calc ((Nstar : ℝ) ^ C + 2) ^ (Nstar : ℝ)
        = (2 : ℝ) ^ ((Nstar : ℝ) * Real.logb 2 ((Nstar : ℝ) ^ C + 2)) := by
          rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hb]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  exact h1.trans (by exact_mod_cast h2)

/-- `0 ≤ Z(𝒬^A) < 2^K` for the instance of *Small `N`*, `K = μ' + ⌈N_* log₂(N_*^C + 2)⌉`. -/
lemma smallInst_ZA_bounds {B C Nstar : ℕ} (h : x.Hyp B C) (hN : x.Nfix < Nstar)
    (A : (Fin x.U.card → Bool) → ℕ) (hA : ∀ b, A b < 2 ^ x.μ') :
    0 ≤ (smallInst x).ZA A ∧ (smallInst x).ZA A < 2 ^ Ksmall C Nstar x := by
  refine ⟨smallInst_ZA_nonneg x A, ?_⟩
  have h1 := smallInst_ZA_le x A hA
  have h2 := assignments_card_le x h
  have h3 := pow_le_two_pow_ceil C Nstar x.I0.n0 (by unfold RedInput.Nfix at hN; omega)
  have hμ : 1 ≤ 2 ^ x.μ' := Nat.one_le_two_pow
  have h4 : (2 ^ x.μ' - 1) * x.I0.assignments.card < 2 ^ Ksmall C Nstar x := by
    unfold Ksmall
    rw [pow_add]
    have hp : 0 < 2 ^ ⌈(Nstar : ℝ) * Real.logb 2 ((Nstar : ℝ) ^ C + 2)⌉₊ := by positivity
    calc (2 ^ x.μ' - 1) * x.I0.assignments.card
        ≤ (2 ^ x.μ' - 1) * 2 ^ ⌈(Nstar : ℝ) * Real.logb 2 ((Nstar : ℝ) ^ C + 2)⌉₊ :=
          Nat.mul_le_mul_left _ (h2.trans h3)
      _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) hp
  have : (((2 ^ x.μ' - 1) * x.I0.assignments.card : ℕ) : ℤ) < ((2 ^ Ksmall C Nstar x : ℕ) : ℤ) := by
    exact_mod_cast h4
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  exact lt_of_le_of_lt h1 this

/-! ### The branches of `redF` -/

section Branches

variable {B C Nstar : ℕ}

lemma redF_zero (h : x.I0.n0 = 0 ∧ x.μ' = 0) : redF B C Nstar x = ⟨1, []⟩ := by
  unfold redF; simp only; rw [if_pos h]

lemma redF_small (h : ¬ (x.I0.n0 = 0 ∧ x.μ' = 0)) (hN : x.Nfix < Nstar) :
    redF B C Nstar x = ⟨Ksmall C Nstar x, [(0, [(codeD (C := C) (Desc.small (canonX x)), 1)])]⟩ := by
  unfold redF; simp only; rw [if_neg h, if_pos hN]

lemma redF_degen (h : ¬ (x.I0.n0 = 0 ∧ x.μ' = 0)) (hN : ¬ x.Nfix < Nstar)
    (hd : ¬ NF.Defined (canonX x) ∨ ∃ v, (canonX x).I0.hi v < (canonX x).I0.lo v) :
    redF B C Nstar x = ⟨Kf (canonX x) C, []⟩ := by
  unfold redF; simp only; rw [if_neg h, if_neg hN, if_pos hd]

lemma redF_main (h : ¬ (x.I0.n0 = 0 ∧ x.μ' = 0)) (hN : ¬ x.Nfix < Nstar)
    (hd : ¬ (¬ NF.Defined (canonX x) ∨ ∃ v, (canonX x).I0.hi v < (canonX x).I0.lo v)) :
    redF B C Nstar x = ⟨Kf (canonX x) C, (List.range (D (canonX x) C * nV (canonX x) + 1)).map
      fun F => (F, pairsF B C (canonX x) F)⟩ := by
  unfold redF; simp only; rw [if_neg h, if_neg hN, if_neg hd]

end Branches

lemma mem_pairsF {B C F : ℕ} {w : Word × ℚ} (hw : w ∈ pairsF B C x F) :
    ∃ o ∈ outerSet x C B, (∃ s E, Kept x C F s E o ∧
      w = (codeD (C := C) (Desc.inst x o), sgn s / 2 ^ E)) ∨
      w = (codeD (C := C) (Desc.empty (k x)), 0) := by
  unfold pairsF at hw
  simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList] at hw
  obtain ⟨s, -, E, -, o, ho, rfl⟩ := hw
  refine ⟨o, ho, ?_⟩
  split_ifs with hk
  · exact Or.inl ⟨s, E, hk, rfl⟩
  · exact Or.inr rfl

lemma length_pairsF (B C F : ℕ) :
    (pairsF B C x F).length = 2 * ((E1 x C + 1) * (outerSet x C B).card) := by
  unfold pairsF
  simp [List.length_flatMap, List.sum_replicate]
  ring

lemma length_pairs_main (B C : ℕ) :
    (FixedOut.pairs ⟨Kf x C, (List.range (D x C * nV x + 1)).map
      fun F => (F, pairsF B C x F)⟩).length =
      (D x C * nV x + 1) * (2 * ((E1 x C + 1) * (outerSet x C B).card)) := by
  unfold FixedOut.pairs
  rw [List.length_flatMap, List.map_map]
  simp only [Function.comp_def, length_pairsF, List.map_const', List.sum_replicate,
    List.length_range, smul_eq_mul]

end

end PaperII.Batch7.Proofs.RedBounds

#print axioms PaperII.Batch7.Proofs.RedBounds.Qo_ZA_bounds
#print axioms PaperII.Batch7.Proofs.RedBounds.smallInst_ZA_bounds
