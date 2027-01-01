/-
Paper II, Appendix A, proof of `enc:reduction-fixed`: the identity half of
`RedF.EncReductionFixedExplicit`. For every input meeting the hypotheses and every `N_*`: `K ≥ 1`,
the identity `enc:eq-fixed` for `redF B C N_*` with the decoder `decF B C`, and
`0 ≤ Z(𝒬^A) < 2^K` for every pair (`redF_identity`). Also: every pair of the reduction is the word
of a description output by the reduction (`redF_pairs_desc`).

Uses `enc:record-fixed`, `enc:rounding-fixed`, `enc:bijection-fixed` (proved), the classes bound
(`ProofClassesM`), the naming of F.3 (`naming_νF`) and the decoding (`redF_decode`).
-/
import PaperII.Proofs.Enc7RedIdCode
import PaperII.Proofs.Enc7RedIdNaming
import PaperII.Proofs.Enc7RedIdCanon
import PaperII.Proofs.Enc7Record
import PaperII.Proofs.Enc7Rounding
import PaperII.Proofs.Enc7BijTreeAll
import PaperII.Proofs.Enc7Classes
import PaperII.Proofs.Enc6Keys

namespace PaperII.Batch7.Proofs.RedId

open PaperII PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
  PaperII.Batch7.RedF PaperII.Batch7.Proofs.RedIdCode PaperII.Batch7.Proofs.RedIdCanon

open Classical

/-! ### Small facts -/

lemma rnd_int (z : ℤ) : rnd (z : ℚ) = z := by
  unfold rnd
  rw [Int.floor_intCast_add]
  norm_num

lemma ZA_qEmpty (k : ℕ) {k' : ℕ} (A : (Fin k' → Bool) → ℕ) : (NF.qEmpty k).ZA A = 0 := by
  unfold YInst.ZA
  apply Finset.sum_eq_zero
  intro φ _
  unfold NF.qEmpty
  by_cases hk : k = 0
  · simp [hk]
  · obtain ⟨k0, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by omega⟩
    simp [List.map_ofFn, List.prod_ofFn]

lemma sum_flatMap' {α M : Type*} [AddMonoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

lemma sum_range_list {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

lemma ZA_empty_dom (x : RedInput) (v : Fin x.I0.n0) (hv : x.I0.hi v < x.I0.lo v)
    (A : (Fin x.U.card → Bool) → ℕ) : x.ZA A = 0 := by
  unfold RedInput.ZA
  have : x.I0.assignments = ∅ := by
    unfold OrderInst.assignments
    rw [Fintype.piFinset_eq_empty]
    exact ⟨v, Finset.Icc_eq_empty_of_lt (by exact_mod_cast hv)⟩
  rw [this, Finset.sum_empty]

/-! ### The classes of the main case -/

variable {B C : ℕ} {x : RedInput}

/-- The class sum of class `F` is `Σ_{(σ,E)} σ 2^{-E} N_{σ,E}(A)`. -/
lemma classSum_pairsF (hc : x.I0.Canonical) (hP : PFHyp B C x) (F : ℕ)
    (A : (Fin (k x) → Bool) → ℕ) :
    ((pairsF B C x F).map fun w => w.2 * ((decF B C w.1).ZA A : ℚ)).sum =
      caseSum (C := C) x F (νF x C) A := by
  unfold pairsF caseSum
  rw [List.map_flatMap, sum_flatMap', Fintype.sum_bool]
  have inner : ∀ (s : Bool) (E : ℕ),
      (((outerSet x C B).toList.map fun o =>
        if Kept x C F s E o then (codeD (Desc.inst x o), sgn s / 2 ^ E)
        else (codeD (C := C) (Desc.empty (k x)), 0)).map
          fun w => w.2 * ((decF B C w.1).ZA A : ℚ)).sum =
        sgn s / 2 ^ E * (Ncount (C := C) x F s E (νF x C) A : ℚ) := by
    intro s E
    rw [List.map_map, Finset.sum_map_toList]
    have hterm : ∀ o ∈ outerSet x C B,
        ((fun w : Word × ℚ => w.2 * ((decF B C w.1).ZA A : ℚ)) ∘ fun o =>
          if Kept x C F s E o then (codeD (Desc.inst x o), sgn s / 2 ^ E)
          else (codeD (C := C) (Desc.empty (k x)), 0)) o =
        if Kept x C F s E o then sgn s / 2 ^ E * ((Qo x C o).ZA A : ℚ) else 0 := by
      intro o ho
      simp only [Function.comp]
      split_ifs with hK
      · rw [redF_decode B C (Desc.inst x o) ⟨hc, ho⟩]; rfl
      · simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    have := congrArg (Int.cast : ℤ → ℚ) (Bij.encBijectionFixedM B C x hP F s E A).1
    push_cast at this
    exact this.symm
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [add_comm]
  refine congrArg₂ (· + ·) ?_ ?_ <;>
  · (try rw [List.map_flatMap, sum_flatMap'])
    rw [sum_range_list]
    exact Finset.sum_congr rfl fun E _ => inner _ E

/-- The pairs of class `F` have `0 ≤ Z(𝒬^A) < 2^K`. -/
lemma pairsF_range (hc : x.I0.Canonical) (hP : PFHyp B C x) (F : ℕ)
    (A : (Fin (k x) → Bool) → ℕ) (hA : ∀ a, A a < 2 ^ x.μ') :
    ∀ w ∈ pairsF B C x F, 0 ≤ (decF B C w.1).ZA A ∧ (decF B C w.1).ZA A < 2 ^ Kf x C := by
  intro w hw
  unfold pairsF at hw
  simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList, List.mem_range] at hw
  obtain ⟨s, -, E, -, o, ho, rfl⟩ := hw
  split_ifs with hK
  · simp only
    rw [redF_decode B C (Desc.inst x o) ⟨hc, ho⟩]
    have hbij := Bij.encBijectionFixedM B C x hP F s E A
    refine ⟨hbij.2 o ho, ?_⟩
    have hR := (Proofs.encRoundingFixedM B C x hP (νF x C)
      (fun 𝔣 => RedIdNaming.naming_νF x C 𝔣) F A hA).2.2.2 s E
    have hle : (Qo x C o).ZA A ≤ ∑ o' ∈ (outerSet x C B).filter (Kept x C F s E), (Qo x C o').ZA A :=
      Finset.single_le_sum (f := fun o' => (Qo x C o').ZA A)
        (fun o' ho' => hbij.2 o' (Finset.mem_filter.1 ho').1) (Finset.mem_filter.2 ⟨ho, hK⟩)
    rw [← hbij.1] at hle
    show (Qo x C o).ZA A < 2 ^ Kf x C
    have : ((Ncount (C := C) x F s E (νF x C) A : ℕ) : ℤ) < 2 ^ Kf x C := by exact_mod_cast hR
    omega
  · simp only
    rw [redF_decode B C (Desc.empty (k x)) trivial]
    simp only [build, ZA_qEmpty]
    exact ⟨le_rfl, by positivity⟩

/-- `Σ_F 2^F S_F(A)` over the classes `F ≤ D |V(Γ)|` is the record sum. -/
lemma sum_SF (A : (Fin (k x) → Bool) → ℕ) :
    ∑ F ∈ Finset.range (D x C * nV x + 1), (2 : ℚ) ^ F * SF (C := C) x F A =
      recSum (C := C) x (fun b => (A b : ℤ)) := by
  unfold SF recSum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun 𝔣 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  have key : ∀ F, (2 : ℚ) ^ F * ((if T = Tstar 𝔣 then 1 else 0) * (if PinCons 𝔣 T then 1 else 0) *
      (if Fcount 𝔣 T = F then 1 else 0) * varpi 𝔣 * (A (aU 𝔣) : ℚ)) =
      if Fcount 𝔣 T = F then (if T = Tstar 𝔣 then 1 else 0) * (if PinCons 𝔣 T then 1 else 0) *
        2 ^ Fcount 𝔣 T * varpi 𝔣 * (((A (aU 𝔣) : ℤ)) : ℚ) else 0 := by
    intro F
    by_cases h : Fcount 𝔣 T = F
    · rw [if_pos h, if_pos h, ← h]; push_cast; ring
    · rw [if_neg h, if_neg h]; ring
  rw [Finset.sum_congr rfl fun F _ => key F, Finset.sum_ite_eq, if_pos]
  exact Finset.mem_range.2 (Nat.lt_succ_of_le (proofClassesM x C 𝔣 T))

/-! ### The identity -/

lemma Ksmall_pos {C Nstar : ℕ} (h0 : ¬ (x.I0.n0 = 0 ∧ x.μ' = 0)) (hN : x.Nfix < Nstar) :
    1 ≤ Ksmall C Nstar x := by
  unfold Ksmall
  by_cases hμ : 1 ≤ x.μ'
  · omega
  · have hn : 1 ≤ x.I0.n0 := by omega
    have hN2 : 2 ≤ Nstar := by unfold RedInput.Nfix at hN; omega
    have h1 : (0 : ℝ) < (Nstar : ℝ) * Real.logb 2 ((Nstar : ℝ) ^ C + 2) := by
      apply mul_pos (by exact_mod_cast (by omega : 0 < Nstar))
      apply Real.logb_pos (by norm_num)
      have : (0 : ℝ) ≤ (Nstar : ℝ) ^ C := by positivity
      linarith
    have := Nat.ceil_pos.2 h1
    omega

lemma Kf_pos (x : RedInput) (C : ℕ) : 1 ≤ Kf x C := by
  unfold Kf R1; omega

/-- **The identity half of `enc:reduction-fixed` for `redF`**: for every input meeting the
hypotheses and every `N_*`, `K ≥ 1`, and for every `A : {0,1}^U → {0, …, 2^{μ'} - 1}` the identity
`enc:eq-fixed` holds with the decoder `decF B C`, and `0 ≤ Z(𝒬^A) < 2^K` for every pair. -/
theorem redF_identity (B C Nstar : ℕ) (x : RedInput) (hx : x.Hyp B C) :
    1 ≤ (redF B C Nstar x).K ∧
    ∀ A : (Fin x.U.card → Bool) → ℕ, (∀ a, A a < 2 ^ x.μ') →
      x.ZA A = (fixedRHS (redF B C Nstar x) fun w => (decF B C w).ZA A : ℚ) ∧
      ∀ w ∈ (redF B C Nstar x).pairs,
        0 ≤ (decF B C w.1).ZA A ∧ (decF B C w.1).ZA A < 2 ^ (redF B C Nstar x).K := by
  set x' := canonX x with hx'
  have hc : x'.I0.Canonical := canonX_canonical x
  have hH : x'.Hyp B C := canonX_hyp x hx
  by_cases h0 : x.I0.n0 = 0 ∧ x.μ' = 0
  · have hr : redF B C Nstar x = ⟨1, []⟩ := by unfold redF; rw [if_pos h0]
    rw [hr]
    refine ⟨le_rfl, fun A hA => ⟨?_, by simp [FixedOut.pairs]⟩⟩
    have hA0 : ∀ a, A a = 0 := fun a => by have := hA a; rw [h0.2] at this; omega
    simp [fixedRHS, RedInput.ZA, hA0]
  by_cases hN : x.Nfix < Nstar
  · have hr : redF B C Nstar x =
        ⟨Ksmall C Nstar x, [(0, [(codeD (C := C) (Desc.small x'), 1)])]⟩ := by
      unfold redF; rw [if_neg h0, if_pos hN]
    rw [hr]
    have hdec : decF B C (codeD (C := C) (Desc.small x')) = smallInst x' :=
      redF_decode B C (Desc.small x') hc
    refine ⟨Ksmall_pos h0 hN, fun A hA => ⟨?_, ?_⟩⟩
    · simp only [fixedRHS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        pow_zero, one_mul, hdec]
      rw [rnd_int]
      have h1 := small_ZA x' hH A
      rw [canonX_ZA] at h1
      exact h1.symm
    · intro w hw
      simp only [FixedOut.pairs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_singleton] at hw
      subst hw
      simp only [hdec]
      have h1 := small_ZA x' hH A
      have h2 := ZA_nonneg_le x' hH A hA
      have h3 := small_lt x' hH (by rw [canonX_Nfix]; exact hN) A hA
      refine ⟨?_, ?_⟩
      · have : (0 : ℚ) ≤ ((smallInst x').ZA A : ℚ) := le_of_le_of_eq h2.1 h1.symm
        exact_mod_cast this
      · have : (((smallInst x').ZA A : ℤ) : ℚ) < (((2 : ℤ) ^ Ksmall C Nstar x : ℤ) : ℚ) := by
          push_cast
          exact lt_of_eq_of_lt h1 h3
        exact Int.cast_lt.1 this
  by_cases hE : ¬ NF.Defined x' ∨ ∃ v, x'.I0.hi v < x'.I0.lo v
  · have hr : redF B C Nstar x = ⟨Kf x' C, []⟩ := by
      unfold redF; rw [if_neg h0, if_neg hN, if_pos hE]
    rw [hr]
    refine ⟨Kf_pos x' C, fun A _ => ⟨?_, by simp [FixedOut.pairs]⟩⟩
    rw [← canonX_ZA]
    simp only [fixedRHS, List.map_nil, List.sum_nil, Int.cast_zero]
    rcases hE with hD | ⟨v, hv⟩
    · exact PaperII.Batch6.KeysProof.undefined_zero x' hD A
    · exact ZA_empty_dom x' v hv A
  -- the main case
  have hr : redF B C Nstar x = ⟨Kf x' C, (List.range (D x' C * nV x' + 1)).map fun F =>
      (F, pairsF B C x' F)⟩ := by
    unfold redF; rw [if_neg h0, if_neg hN, if_neg hE]
  have hD : NF.Defined x' := by
    by_contra h; exact hE (Or.inl h)
  have hP : PFHyp B C x' := ⟨hH, hD⟩
  rw [hr]
  refine ⟨Kf_pos x' C, fun A hA => ⟨?_, ?_⟩⟩
  · suffices H : ∀ A' : (Fin (k x') → Bool) → ℕ, (∀ a, A' a < 2 ^ x'.μ') →
        x'.ZA A' = (fixedRHS ⟨Kf x' C, (List.range (D x' C * nV x' + 1)).map fun F =>
          (F, pairsF B C x' F)⟩ fun w => (decF B C w).ZA A' : ℚ) from
      (canonX_ZA x A).symm.trans (H A hA)
    intro A' hA'
    have hround := fun F => (Proofs.encRoundingFixedM B C x' hP (νF x' C)
      (fun 𝔣 => RedIdNaming.naming_νF x' C 𝔣) F A' hA').2.1
    unfold fixedRHS
    simp only [List.map_map]
    rw [Int.cast_list_sum, List.map_map, sum_range_list]
    have : ∀ F ∈ Finset.range (D x' C * nV x' + 1),
        (Int.cast ∘ (fun cl : ℕ × List (Word × ℚ) => (2 : ℤ) ^ cl.1 *
          rnd ((cl.2.map fun w => w.2 * ((decF B C w.1).ZA A' : ℚ)).sum)) ∘
          fun F => (F, pairsF B C x' F)) F = (2 : ℚ) ^ F * SF (C := C) x' F A' := by
      intro F _
      simp only [Function.comp, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
      rw [classSum_pairsF hc hP F A', hround F]
    rw [Finset.sum_congr rfl this, sum_SF, (Count.encRecordFixedM B C x' hP).2 A']
  · intro w hw
    simp only [FixedOut.pairs, List.flatMap_map, List.mem_flatMap, List.mem_range] at hw
    obtain ⟨F, -, hw⟩ := hw
    exact pairsF_range hc hP F A hA w hw

/-- Every pair output by `redF` is the word of a description that the reduction outputs
(`DescOK`): the instance of *Small `N`* of `canonX x`, `𝒬_∅`, or `𝒬_o` for an outer index
`o ∈ outerSet (canonX x)`; so `decF` returns `build d` on it (`redF_decode`). -/
theorem redF_pairs_desc (B C Nstar : ℕ) (x : RedInput) :
    ∀ w ∈ (redF B C Nstar x).pairs, ∃ d : Desc C, DescOK B C d ∧ w.1 = codeD d ∧
      decF B C w.1 = build d ∧
      (d = Desc.small (canonX x) ∨ d = Desc.empty (k (canonX x)) ∨
        ∃ o ∈ outerSet (canonX x) C B, d = Desc.inst (canonX x) o) := by
  intro w hw
  have hc : (canonX x).I0.Canonical := canonX_canonical x
  have fin : ∀ d : Desc C, DescOK B C d → w.1 = codeD d →
      (d = Desc.small (canonX x) ∨ d = Desc.empty (k (canonX x)) ∨
        ∃ o ∈ outerSet (canonX x) C B, d = Desc.inst (canonX x) o) →
      ∃ d : Desc C, DescOK B C d ∧ w.1 = codeD d ∧ decF B C w.1 = build d ∧
        (d = Desc.small (canonX x) ∨ d = Desc.empty (k (canonX x)) ∨
          ∃ o ∈ outerSet (canonX x) C B, d = Desc.inst (canonX x) o) :=
    fun d hd he h => ⟨d, hd, he, by rw [he]; exact redF_decode B C d hd, h⟩
  by_cases h0 : x.I0.n0 = 0 ∧ x.μ' = 0
  · have hr : redF B C Nstar x = ⟨1, []⟩ := by unfold redF; rw [if_pos h0]
    rw [hr] at hw; simp [FixedOut.pairs] at hw
  by_cases hN : x.Nfix < Nstar
  · have hr : redF B C Nstar x =
        ⟨Ksmall C Nstar x, [(0, [(codeD (C := C) (Desc.small (canonX x)), 1)])]⟩ := by
      unfold redF; rw [if_neg h0, if_pos hN]
    rw [hr] at hw
    simp only [FixedOut.pairs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_singleton] at hw
    subst hw
    exact fin (Desc.small (canonX x)) hc rfl (Or.inl rfl)
  by_cases hE : ¬ NF.Defined (canonX x) ∨ ∃ v, (canonX x).I0.hi v < (canonX x).I0.lo v
  · have hr : redF B C Nstar x = ⟨Kf (canonX x) C, []⟩ := by
      unfold redF; rw [if_neg h0, if_neg hN, if_pos hE]
    rw [hr] at hw; simp [FixedOut.pairs] at hw
  have hr : redF B C Nstar x = ⟨Kf (canonX x) C,
      (List.range (D (canonX x) C * nV (canonX x) + 1)).map fun F =>
        (F, pairsF B C (canonX x) F)⟩ := by
    unfold redF; rw [if_neg h0, if_neg hN, if_neg hE]
  rw [hr] at hw
  simp only [FixedOut.pairs, List.flatMap_map, List.mem_flatMap, List.mem_range] at hw
  obtain ⟨F, -, hw⟩ := hw
  unfold pairsF at hw
  simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList, List.mem_range] at hw
  obtain ⟨s, -, E, -, o, ho, rfl⟩ := hw
  split_ifs with hK
  · exact ⟨Desc.inst (canonX x) o, ⟨hc, ho⟩, rfl, redF_decode B C (Desc.inst (canonX x) o) ⟨hc, ho⟩,
      Or.inr (Or.inr ⟨o, ho, rfl⟩)⟩
  · exact ⟨Desc.empty (k (canonX x)), trivial, rfl, redF_decode B C (Desc.empty _) trivial,
      Or.inr (Or.inl rfl)⟩

end PaperII.Batch7.Proofs.RedId

#print axioms PaperII.Batch7.Proofs.RedId.redF_identity
#print axioms PaperII.Batch7.Proofs.RedId.redF_pairs_desc
