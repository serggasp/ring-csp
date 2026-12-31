/-
Paper II, Appendix A, proof of `enc:reduction` (Part G): the identity half of
`G.RedG.EncReductionExplicit`, assuming `enc:bijection` (`G.EncBijectionGM`). For every input
meeting the hypotheses, `C ≥ 1` and `N_* ≥ 1`: `K ≥ 1`, the identity `enc:eq-reduction` for
`redG B C N_*` with the decoder `decG B C`, and `0 ≤ Z(𝒬^A) < 2^K` for every pair
(`redG_identity_of`).

Uses `enc:record-identity`, `enc:final-sum` for the naming `nuPot` (`finalSumNuM`, `namingPotM`),
the classes bound (`proofClassesGM`), `c_tr` (`ctrG_le`) and the decoding (`redG_decode`).
-/
import PaperII.Proofs.Enc8RedGDec
import PaperII.Proofs.Enc7RedId
import PaperII.Proofs.Enc8FinalSum
import PaperII.Proofs.Enc8Naming
import PaperII.Proofs.Enc8RecIdMain
import PaperII.Proofs.Enc8Retained
import PaperII.Proofs.Enc8ParamsG4

namespace PaperII.Batch8.G.Enc8RedG

open Finset PaperII PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7.RedF
  PaperII.Batch8.G.RedG

open Classical

/-! ### Small facts -/

lemma rnd_eq_round (q : ℚ) : rnd q = round q := by
  unfold rnd; rw [round_eq]

lemma ZA_qEmpty' (k : ℕ) {k' : ℕ} (A : (Fin k' → Bool) → ℕ) : (NF.qEmpty k).ZA A = 0 :=
  Batch7.Proofs.RedId.ZA_qEmpty k A

/-- `Σ_{e < M+1} g(e - Y) = Σ_{-Y ≤ E ≤ M - Y} g(E)`. -/
lemma sum_range_shift {M' : Type*} [AddCommMonoid M'] (Y Eg : ℕ) (g : ℤ → M') :
    ∑ e ∈ range (Eg + Y + 1), g ((e : ℤ) - Y) = ∑ E ∈ Icc (-(Y : ℤ)) Eg, g E := by
  refine Finset.sum_nbij' (fun e => (e : ℤ) - Y) (fun E => (E + Y).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [mem_coe, mem_range] at he
    simp only [mem_coe, mem_Icc]; omega
  · intro E hE
    simp only [mem_coe, mem_Icc] at hE
    simp only [mem_coe, mem_range]; omega
  · intro e _; simp
  · intro E hE
    simp only [mem_coe, mem_Icc] at hE
    omega
  · intro e _; rfl

lemma sum_coe_range (n : ℕ) (f : ℤ → ℚ) :
    (((List.range n : List ℕ) : List ℤ).map f).sum = ∑ e ∈ Finset.range n, f e := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp [List.range_succ]

lemma sum_map_flatMap {α β : Type*} (l : List α) (g : α → List β) (f : β → ℚ) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

variable {B C : ℕ} {x : RedInput}

/-- `c_tr` meets the transcript bound. -/
lemma trBound_ctrG (hC : 1 ≤ C) (hH : x.Hyp B C) : TrBound (keyData x C) (params x) (ctrG x C) :=
  ((Enc8ParamsG.ctrG_le B C hC).choose_spec x hH).2

/-! ### The classes of a branch -/

section Main

variable (hbij : EncBijectionGM) (hc : x.I0.Canonical) (hH : x.Hyp B C) (hD : NF.Defined x)
  {b : ExtBranch (keyData x C)} (hb : b ∈ extBranches (keyData x C) (params x))

include hbij hc hH hD hb in
/-- The class sum of `(𝔟, F)` is `Σ_{(σ,E)} σ 2^{-E} N_{σ,E}(A)`. -/
lemma classSum_pairsG (F : ℕ) (A : (Fin x.U.card → Bool) → ℕ) :
    ((pairsG x C b F).map fun w => w.2 * ((decG B C w.1).ZA A : ℚ)).sum =
      ∑ σE ∈ ({1, -1} : Finset ℤ) ×ˢ Icc (-((numsG x C b x.μ').Ymax : ℤ)) (numsG x C b x.μ').EG,
        (σE.1 : ℚ) * (2 : ℚ) ^ (-σE.2) *
          (NfinNu b (nuPot x C b) (numsG x C b x.μ') F A σE : ℚ) := by
  set nm := numsG x C b x.μ' with hnm
  have inner : ∀ (σ E : ℤ),
      (((outerSetG x C b).toList.map fun o =>
        if KeptG x C b F (σ, E) o then (codeDG (DescG.inst x b o), (σ : ℚ) * (2 : ℚ) ^ (-E))
        else (codeDG (C := C) (DescG.empty x.U.card), 0)).map
          fun w => w.2 * ((decG B C w.1).ZA A : ℚ)).sum =
        (σ : ℚ) * (2 : ℚ) ^ (-E) * (NfinNu b (nuPot x C b) nm F A (σ, E) : ℚ) := by
    intro σ E
    rw [List.map_map, Finset.sum_map_toList]
    have hterm : ∀ o ∈ outerSetG x C b,
        ((fun w : Word × ℚ => w.2 * ((decG B C w.1).ZA A : ℚ)) ∘ fun o =>
          if KeptG x C b F (σ, E) o then (codeDG (DescG.inst x b o), (σ : ℚ) * (2 : ℚ) ^ (-E))
          else (codeDG (C := C) (DescG.empty x.U.card), 0)) o =
        if KeptG x C b F (σ, E) o then (σ : ℚ) * (2 : ℚ) ^ (-E) * ((Qo o).ZA A : ℚ) else 0 := by
      intro o ho
      simp only [Function.comp]
      split_ifs with hK
      · rw [redG_decode B C (DescG.inst x b o) ⟨hc, hD, hb, ho⟩]; rfl
      · simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    have := congrArg (Int.cast : ℤ → ℚ) ((hbij B C x hH hD b hb).1 F (σ, E) A).1
    push_cast at this
    exact this.symm
  unfold pairsG
  rw [sum_map_flatMap, Finset.sum_product, Finset.sum_pair (by norm_num : (1 : ℤ) ≠ -1)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  refine congrArg₂ (· + ·) ?_ ?_ <;>
  · rw [sum_map_flatMap, sum_coe_range]
    rw [← sum_range_shift nm.Ymax nm.EG]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Bool.false_eq_true, if_false, if_true]
    exact inner _ _

include hbij hc hH hD hb in
/-- One pair of the class `(𝔟, F)` has `0 ≤ Z(𝒬^A) < 2^K`. -/
lemma pair_range (hC : 1 ≤ C) (hN : 1 ≤ x.Ngen) (F : ℕ) (A : (Fin x.U.card → Bool) → ℕ)
    (hA : ∀ a, A a < 2 ^ x.μ') (σ E : ℤ) (q : ℚ) (o : OuterIdxG x C b) (ho : o ∈ outerSetG x C b) :
    0 ≤ (decG B C (if KeptG x C b F (σ, E) o then (codeDG (DescG.inst x b o), q)
        else (codeDG (C := C) (DescG.empty x.U.card), 0)).1).ZA A ∧
      (decG B C (if KeptG x C b F (σ, E) o then (codeDG (DescG.inst x b o), q)
        else (codeDG (C := C) (DescG.empty x.U.card), 0)).1).ZA A < 2 ^ KGmax x C := by
  by_cases hK : KeptG x C b F (σ, E) o
  · rw [if_pos hK]
    simp only
    rw [redG_decode B C (DescG.inst x b o) ⟨hc, hD, hb, ho⟩]
    have hbj := (hbij B C x hH hD b hb).1 F (σ, E) A
    refine ⟨hbj.2 o ho, ?_⟩
    have hR := (finalSumNuM x B C hH hD hN (ctrG x C) (trBound_ctrG hC hH) b hb (nuPot x C b)
      (fun r hr => Enc8Naming.namingPotM x B C hH hD b hb r hr) F A hA).2 (σ, E)
    have hle : (Qo o).ZA A ≤ ∑ o' ∈ (outerSetG x C b).filter (KeptG x C b F (σ, E)),
        (Qo o').ZA A :=
      Finset.single_le_sum (f := fun o' => (Qo o').ZA A)
        (fun o' ho' => hbj.2 o' (Finset.mem_filter.1 ho').1) (Finset.mem_filter.2 ⟨ho, hK⟩)
    rw [← hbj.1] at hle
    show (Qo o).ZA A < 2 ^ KGmax x C
    have hKG : (numsG x C b x.μ').KG ≤ KGmax x C :=
      le_max_of_le_right (Finset.le_sup (f := fun b => (numsG x C b x.μ').KG) hb)
    have h1 : ((NfinNu b (nuPot x C b) (numsG x C b x.μ') F A (σ, E) : ℕ) : ℤ) <
        2 ^ (numsG x C b x.μ').KG := by exact_mod_cast hR
    have h2 : (2 : ℤ) ^ (numsG x C b x.μ').KG ≤ 2 ^ KGmax x C :=
      pow_le_pow_right₀ (by norm_num) hKG
    omega
  · rw [if_neg hK]
    simp only
    rw [redG_decode B C (DescG.empty x.U.card) trivial]
    simp only [buildG, ZA_qEmpty']
    exact ⟨le_rfl, by positivity⟩

include hbij hc hH hD hb in
/-- The pairs of the class `(𝔟, F)` have `0 ≤ Z(𝒬^A) < 2^K`. -/
lemma pairsG_range (hC : 1 ≤ C) (hN : 1 ≤ x.Ngen) (F : ℕ) (A : (Fin x.U.card → Bool) → ℕ)
    (hA : ∀ a, A a < 2 ^ x.μ') :
    ∀ w ∈ pairsG x C b F, 0 ≤ (decG B C w.1).ZA A ∧ (decG B C w.1).ZA A < 2 ^ KGmax x C := by
  intro w hw
  unfold pairsG at hw
  simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList] at hw
  obtain ⟨s, -, e, -, o, ho, rfl⟩ := hw
  exact pair_range hbij hc hH hD hb hC hN F A hA _ _ _ o ho

include hH hD hb in
/-- `Σ_F 2^F S_{𝔟,F}(A)` over the classes `F ≤ D V_max` is the record sum of `𝔟`. -/
lemma sum_Ssum (A : (Fin x.U.card → Bool) → ℕ) :
    ∑ F ∈ range ((keyData x C).D * Vmax (keyData x C) (params x) + 1),
        (2 : ℚ) ^ F * Ssum x C b F A =
      ∑ r ∈ (recs (P := params x) b).filter (fun r => zcount b r = 0),
        ∑ 𝔣 ∈ (univ : Finset (copyData x C b r).Fields).filter (fun 𝔣 => 𝔣.Allowed ∧ 𝔣.Dir),
          ∑ T ∈ CopyData.STC (copyData x C b r),
            (if T = CopyData.Tstar 𝔣 then 1 else 0) * (if CopyData.PinCons 𝔣 T then 1 else 0) *
              (2 : ℚ) ^ CopyData.Fcount 𝔣 T * varpiG x C b r 𝔣 * (A (aUG x C b r 𝔣) : ℚ) := by
  unfold Ssum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun 𝔣 _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  have key : ∀ F, (2 : ℚ) ^ F * ((if T = CopyData.Tstar 𝔣 then 1 else 0) *
      (if CopyData.PinCons 𝔣 T then 1 else 0) * (if CopyData.Fcount 𝔣 T = F then 1 else 0) *
        varpiG x C b r 𝔣 * (A (aUG x C b r 𝔣) : ℚ)) =
      if CopyData.Fcount 𝔣 T = F then (if T = CopyData.Tstar 𝔣 then 1 else 0) *
        (if CopyData.PinCons 𝔣 T then 1 else 0) * 2 ^ CopyData.Fcount 𝔣 T * varpiG x C b r 𝔣 *
          (A (aUG x C b r 𝔣) : ℚ) else 0 := by
    intro F
    by_cases h : CopyData.Fcount 𝔣 T = F
    · rw [if_pos h, if_pos h, ← h]; ring
    · rw [if_neg h, if_neg h]; ring
  rw [Finset.sum_congr rfl fun F _ => key F, Finset.sum_ite_eq, if_pos]
  exact Finset.mem_range.2 (Nat.lt_succ_of_le
    (proofClassesGM B C x hH hD b hb r (Finset.mem_filter.1 hr).1 𝔣 T))

include hbij hc hH hD in
/-- **The identity of the main case**: `Z_A(𝓘_0)` is the right side of `enc:eq-reduction`. -/
lemma main_identity (hC : 1 ≤ C) (hN : 1 ≤ x.Ngen) (A : (Fin x.U.card → Bool) → ℕ)
    (hA : ∀ a, A a < 2 ^ x.μ') :
    x.ZA A = (genRHS ⟨KGmax x C, (extBranches (keyData x C) (params x)).toList.map fun b =>
      ((numsG x C b x.μ').H', (List.range ((keyData x C).D * Vmax (keyData x C) (params x) + 1)).map
        fun F => (F, pairsG x C b F))⟩ fun w => (decG B C w).ZA A : ℚ) := by
  rw [Enc8RecId.recordIdentityM x B C hH hD A]
  unfold genRHS
  simp only [List.map_map]
  rw [Int.cast_list_sum, List.map_map, Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun b hb => ?_
  simp only [Function.comp]
  rw [Int.cast_list_sum, List.map_map, List.map_map, Batch7.Proofs.RedId.sum_range_list,
    ← sum_Ssum hH hD hb A]
  refine Finset.sum_congr rfl fun F _ => ?_
  simp only [Function.comp]
  have hround := (finalSumNuM x B C hH hD hN (ctrG x C) (trBound_ctrG hC hH) b hb (nuPot x C b)
    (fun r hr => Enc8Naming.namingPotM x B C hH hD b hb r hr) F A hA).1.2
  rw [classSum_pairsG hbij hc hH hD hb F A]
  push_cast
  rw [rnd_eq_round]
  congr 1
  exact hround.symm

end Main

/-! ### The identity half -/

lemma small_lt_gen {Nstar : ℕ} (h : x.Hyp B C) (hN : x.Ngen < Nstar)
    (A : (Fin x.U.card → Bool) → ℕ) (hA : ∀ a, A a < 2 ^ x.μ') :
    x.ZA A < 2 ^ Ksmall C Nstar x := by
  open Batch7.Proofs.RedIdCanon in
  obtain ⟨h0, h1⟩ := ZA_nonneg_le x h A hA
  have hn0 : x.I0.n0 ≤ Nstar := by unfold RedInput.Ngen at hN; omega
  have hcard : x.I0.assignments.card ≤
      2 ^ ⌈(Nstar : ℝ) * Real.logb 2 ((Nstar : ℝ) ^ C + 2)⌉₊ := by
    refine (Batch7.Proofs.RedIdCanon.card_assignments_le x h).trans ?_
    have e : ((Nstar : ℝ) ^ C + 2) = ((Nstar ^ C + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [e]
    refine le_trans ?_ (Batch7.Proofs.RedIdCanon.pow_le_two_pow_ceil Nstar (Nstar ^ C + 2) (by omega))
    calc (x.I0.n0 ^ C + 1) ^ x.I0.n0 ≤ (Nstar ^ C + 2) ^ x.I0.n0 :=
          Nat.pow_le_pow_left (by have := Nat.pow_le_pow_left hn0 C; omega) _
      _ ≤ (Nstar ^ C + 2) ^ Nstar := Nat.pow_le_pow_right (by omega) hn0
  set M := 2 ^ ⌈(Nstar : ℝ) * Real.logb 2 ((Nstar : ℝ) ^ C + 2)⌉₊
  have hK : (2 : ℚ) ^ Ksmall C Nstar x = 2 ^ x.μ' * M := by
    unfold Ksmall; rw [pow_add]; simp [M]
  rw [hK]
  have hc : (x.I0.assignments.card : ℚ) ≤ M := by exact_mod_cast hcard
  have hM : (1 : ℚ) ≤ M := by exact_mod_cast Nat.one_le_two_pow
  have hp : (1 : ℚ) ≤ 2 ^ x.μ' := one_le_pow₀ (by norm_num)
  nlinarith

lemma Ksmall_pos' {Nstar : ℕ} (hN : x.Ngen < Nstar) : 1 ≤ Ksmall C Nstar x := by
  unfold Ksmall
  have h1 : (1 : ℝ) ≤ Nstar := by exact_mod_cast (show 1 ≤ Nstar by omega)
  have h2 : (0 : ℝ) < Real.logb 2 ((Nstar : ℝ) ^ C + 2) :=
    Real.logb_pos (by norm_num) (by have : (0 : ℝ) ≤ (Nstar : ℝ) ^ C := by positivity
                                    linarith)
  have : 0 < (Nstar : ℝ) * Real.logb 2 ((Nstar : ℝ) ^ C + 2) := by positivity
  have := Nat.ceil_pos.2 this
  omega

lemma KGmax_pos (x : RedInput) (C : ℕ) : 1 ≤ KGmax x C := le_max_left _ _

/-- **The identity half of `enc:reduction` for `redG`, given `enc:bijection`**: for `C ≥ 1`,
`N_* ≥ 1` and every input meeting the hypotheses, `K ≥ 1`, and for every
`A : {0,1}^U → {0, …, 2^{μ'} - 1}` the identity `enc:eq-reduction` holds with the decoder
`decG B C`, and `0 ≤ Z(𝒬^A) < 2^K` for every pair. -/
theorem redG_identity_of (hbij : EncBijectionGM) (B C Nstar : ℕ) (hC : 1 ≤ C) (hNs : 1 ≤ Nstar)
    (x : RedInput) (hx : x.Hyp B C) :
    1 ≤ (redG B C Nstar x).K ∧
    ∀ A : (Fin x.U.card → Bool) → ℕ, (∀ a, A a < 2 ^ x.μ') →
      x.ZA A = (genRHS (redG B C Nstar x) fun w => (decG B C w).ZA A : ℚ) ∧
      ∀ w ∈ (redG B C Nstar x).pairs,
        0 ≤ (decG B C w.1).ZA A ∧ (decG B C w.1).ZA A < 2 ^ (redG B C Nstar x).K := by
  set x' := Batch7.RedF.canonX x with hx'
  have hc : x'.I0.Canonical := Batch7.Proofs.RedIdCanon.canonX_canonical x
  have hH : x'.Hyp B C := Batch7.Proofs.RedIdCanon.canonX_hyp x hx
  by_cases h0 : x.I0.n0 = 0 ∧ x.μ' = 0
  · have hr : redG B C Nstar x = ⟨1, []⟩ := by unfold redG; rw [if_pos h0]
    rw [hr]
    refine ⟨le_rfl, fun A hA => ⟨?_, by simp [GenOut.pairs]⟩⟩
    have hA0 : ∀ a, A a = 0 := fun a => by have := hA a; rw [h0.2] at this; omega
    simp [genRHS, RedInput.ZA, hA0]
  by_cases hN : x.Ngen < Nstar
  · have hr : redG B C Nstar x =
        ⟨Ksmall C Nstar x, [(Ksmall C Nstar x, [(0, [(codeDG (C := C) (DescG.small x'), 1)])])]⟩ := by
      unfold redG; rw [if_neg h0, if_pos hN]
    rw [hr]
    have hdec : decG B C (codeDG (C := C) (DescG.small x')) = smallInst x' :=
      redG_decode B C (DescG.small x') hc
    have hsm := Batch7.Proofs.RedIdCanon.small_ZA x' hH
    have hnn := Batch7.Proofs.RedIdCanon.ZA_nonneg_le x' hH
    have hcz := Batch7.Proofs.RedIdCanon.canonX_ZA x
    have hlt : ∀ A : (Fin x.U.card → Bool) → ℕ, (∀ a, A a < 2 ^ x.μ') →
        ((smallInst x').ZA A : ℚ) < 2 ^ Ksmall C Nstar x := by
      intro A hA
      exact (hsm A).trans_lt ((hcz A).trans_lt (small_lt_gen hx hN A hA))
    refine ⟨Ksmall_pos' hN, fun A hA => ⟨?_, ?_⟩⟩
    · simp only [genRHS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        pow_zero, one_mul, hdec, one_mul]
      rw [Batch7.Proofs.RedId.rnd_int]
      have h1 : ((smallInst x').ZA A : ℚ) = x.ZA A := (hsm A).trans (hcz A)
      have h2 : 0 ≤ (smallInst x').ZA A := by
        have : (0 : ℚ) ≤ ((smallInst x').ZA A : ℚ) := le_of_le_of_eq (hnn A hA).1 (hsm A).symm
        exact_mod_cast this
      have h3 : (smallInst x').ZA A < 2 ^ (Ksmall C Nstar x + 1) := by
        have := hlt A hA
        have : ((smallInst x').ZA A : ℚ) < ((2 ^ (Ksmall C Nstar x + 1) : ℤ) : ℚ) := by
          push_cast; rw [pow_succ]; nlinarith [one_le_pow₀ (M₀ := ℚ) (a := 2) (by norm_num) (n := Ksmall C Nstar x)]
        exact_mod_cast this
      rw [Int.emod_eq_of_lt h2 h3]
      exact h1.symm
    · intro w hw
      simp only [GenOut.pairs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_singleton] at hw
      subst hw
      simp only [hdec]
      refine ⟨?_, ?_⟩
      · have : (0 : ℚ) ≤ ((smallInst x').ZA A : ℚ) := le_of_le_of_eq (hnn A hA).1 (hsm A).symm
        exact_mod_cast this
      · have : (((smallInst x').ZA A : ℤ) : ℚ) < (((2 : ℤ) ^ Ksmall C Nstar x : ℤ) : ℚ) := by
          push_cast; exact hlt A hA
        exact Int.cast_lt.1 this
  by_cases hE : ¬ NF.Defined x' ∨ ∃ v, x'.I0.hi v < x'.I0.lo v
  · have hr : redG B C Nstar x = ⟨KGmax x' C, []⟩ := by
      unfold redG; rw [if_neg h0, if_neg hN, if_pos hE]
    rw [hr]
    refine ⟨KGmax_pos x' C, fun A _ => ⟨?_, by simp [GenOut.pairs]⟩⟩
    rw [← Batch7.Proofs.RedIdCanon.canonX_ZA]
    simp only [genRHS, List.map_nil, List.sum_nil, Int.cast_zero]
    rcases hE with hD | ⟨v, hv⟩
    · exact PaperII.Batch6.KeysProof.undefined_zero x' hD A
    · exact Batch7.Proofs.RedId.ZA_empty_dom x' v hv A
  have hr : redG B C Nstar x = ⟨KGmax x' C, (extBranches (keyData x' C) (params x')).toList.map
      fun b => ((numsG x' C b x'.μ').H', (List.range ((keyData x' C).D *
        Vmax (keyData x' C) (params x') + 1)).map fun F => (F, pairsG x' C b F))⟩ := by
    unfold redG; rw [if_neg h0, if_neg hN, if_neg hE]
  have hD : NF.Defined x' := by
    by_contra h; exact hE (Or.inl h)
  have hN1 : 1 ≤ x'.Ngen := by
    have : x'.Ngen = x.Ngen := by
      unfold RedInput.Ngen; rw [show x'.I0.r = x.I0.r from Batch7.Proofs.RedIdCanon.canonX_r x]; rfl
    omega
  rw [hr]
  refine ⟨KGmax_pos x' C, fun A hA => ⟨?_, ?_⟩⟩
  · rw [← Batch7.Proofs.RedIdCanon.canonX_ZA]
    exact main_identity hbij hc hH hD hC hN1 A hA
  · intro w hw
    simp only [GenOut.pairs, List.flatMap_map, List.mem_flatMap, Finset.mem_toList,
      List.mem_map, List.mem_range] at hw
    obtain ⟨b, hb, F, -, hw⟩ := hw
    exact pairsG_range hbij hc hH hD hb hC hN1 F A hA w hw

end PaperII.Batch8.G.Enc8RedG

#print axioms PaperII.Batch8.G.Enc8RedG.redG_identity_of
