/-
Proof of the step *the count* of thm:tandon-width (`TWCountFixedR`, `TWCountGenR`). Does not
depend on `TandonHyp`.
-/
import PaperII.Proofs.TWBlocks
import PaperII.Proofs.TWIntegerBound

namespace PaperII.Batch5
namespace TWCountProof

open TW TWBlocksProof

variable (I : WideInst)

lemma nBlocks_le_J' (hNF : NF I) : nBlocks I ≤ J I := by
  by_cases hL : 0 < I.totalWidth
  · exact nBlocks_le_J I hL
  · have hlen := TWIntegerBoundProof.length_le I hNF.2.2.1 hNF.2.2.2.2.1
    have h0 : I.wide.length = 0 := by
      have : (I.wide.length : ℝ) ≤ 0 := by linarith
      exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
    refine le_trans (foldr_max_le_nat fun x hx => ?_) (Nat.zero_le _)
    obtain ⟨k, _⟩ := List.mem_ofFn.mp hx
    exact absurd k.isLt (by omega)

lemma sigma_nonneg (π : ℕ) : 0 ≤ sigma I π := by
  rw [sigma_eq]; exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma afun_le_sigma (π : ℕ) (a : Fin (Uset I).card → Bool) : (Afun I π a : ℤ) ≤ sigma I π := by
  rw [sigma_eq]
  exact Finset.single_le_sum (f := fun a => (Afun I π a : ℤ)) (fun _ _ => Nat.cast_nonneg _)
    (Finset.mem_univ a)

lemma sigma_lt (hNF : NF I) (π : ℕ) (hπ : 2 ≤ π) :
    sigma I π < 2 ^ (⌈2 * I.totalWidth⌉₊ + J I * Nat.clog 2 π + 1) := by
  rw [sigma_eq]
  have hA : ∀ a, (Afun I π a : ℤ) ≤ 2 ^ (J I * Nat.clog 2 π) := by
    intro a
    have h1 := afun_le hNF π (by omega) (a := a)
    have h2 : (π - 1) ^ nBlocks I ≤ (π - 1) ^ J I :=
      Nat.pow_le_pow_right (by omega) (nBlocks_le_J' I hNF)
    have h3 : (π - 1) ^ J I ≤ (2 ^ Nat.clog 2 π) ^ J I :=
      Nat.pow_le_pow_left (by have := Nat.le_pow_clog (by norm_num : 1 < 2) π; omega) _
    rw [← pow_mul, mul_comm] at h3
    exact_mod_cast h1.trans (h2.trans h3)
  have hU : (Uset I).card ≤ ⌈2 * I.totalWidth⌉₊ := by
    have h := card_CVar_U I hNF
    have : ((Uset I).card : ℝ) ≤ 2 * I.totalWidth := by push_cast at h; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (CVar I))]
    exact_mod_cast this.trans (Nat.le_ceil _)
  calc ∑ a, (Afun I π a : ℤ) ≤ ∑ _a : Fin (Uset I).card → Bool, (2 : ℤ) ^ (J I * Nat.clog 2 π) :=
        Finset.sum_le_sum fun a _ => hA a
    _ = 2 ^ (Uset I).card * 2 ^ (J I * Nat.clog 2 π) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          nsmul_eq_mul]; push_cast; ring
    _ ≤ 2 ^ ⌈2 * I.totalWidth⌉₊ * 2 ^ (J I * Nat.clog 2 π) := by gcongr; norm_num
    _ < 2 ^ (⌈2 * I.totalWidth⌉₊ + J I * Nat.clog 2 π + 1) := by
        rw [pow_succ, pow_add]; have : (0 : ℤ) < 2 ^ ⌈2 * I.totalWidth⌉₊ * 2 ^ (J I * Nat.clog 2 π) :=
          by positivity
        linarith

lemma afun_lt_muP (π : ℕ) (a : Fin (Uset I).card → Bool) : Afun I π a < 2 ^ muP I π := by
  have h1 := afun_le_sigma I π a
  have h2 := sigma_nonneg I π
  have h3 : Afun I π a ≤ (sigma I π).toNat := by omega
  unfold muP
  exact lt_of_lt_of_le (by omega) (Nat.le_pow_clog (by norm_num) _)

lemma encLen_zero {J0 : OrderInst ℚ} (h0 : J0.n0 = 0) (h : J0.encLen ≤ 1) : J0.encLen = 0 := by
  haveI : IsEmpty (Fin J0.n0) := by rw [h0]; infer_instance
  have hs : ∑ x : Fin J0.n0, (Nat.size (J0.lo x) + Nat.size (J0.hi x)) = 0 := by
    simp [Finset.univ_eq_empty]
  have hf : ∀ c ∈ J0.further, 2 ≤ c.scope.card * (Nat.size J0.n0 + 1) +
      ∑ a ∈ Fintype.piFinset (fun x : ↥c.scope => Finset.Icc (J0.lo x : ℤ) (J0.hi x)),
        ratBits (c.f a) := by
    intro c _
    have hne : (Fintype.piFinset fun x : ↥c.scope =>
        Finset.Icc (J0.lo x : ℤ) (J0.hi x)).Nonempty :=
      Fintype.piFinset_nonempty.mpr (fun x => isEmptyElim x.1)
    obtain ⟨a0, ha0⟩ := hne
    have h2 : 2 ≤ ratBits (c.f a0) := by
      unfold ratBits intBits
      have := Nat.size_pos.mpr (c.f a0).den_pos
      omega
    have := Finset.single_le_sum (f := fun a => ratBits (c.f a)) (fun _ _ => Nat.zero_le _) ha0
    omega
  have hle : ∀ (l : List (OrderConstraint J0.n0 ℚ)), (∀ c ∈ l, 2 ≤ c.scope.card *
      (Nat.size J0.n0 + 1) + ∑ a ∈ Fintype.piFinset (fun x : ↥c.scope =>
        Finset.Icc (J0.lo x : ℤ) (J0.hi x)), ratBits (c.f a)) →
      l ≠ [] → 2 ≤ (l.map fun (c : OrderConstraint J0.n0 ℚ) => c.scope.card *
        (Nat.size J0.n0 + 1) + ∑ a ∈ Fintype.piFinset (fun x : ↥c.scope =>
          Finset.Icc (J0.lo x : ℤ) (J0.hi x)), ratBits (c.f a)).sum := by
    intro l hl hne
    obtain ⟨c, l', rfl⟩ := List.exists_cons_of_ne_nil hne
    rw [List.map_cons, List.sum_cons]
    have := hl c (List.mem_cons_self ..)
    omega
  unfold OrderInst.encLen at h ⊢
  rw [hs] at h ⊢
  by_cases hfn : J0.further = []
  · have e : (J0.further.map fun (c : OrderConstraint J0.n0 ℚ) => c.scope.card *
        (Nat.size J0.n0 + 1) + ∑ a ∈ Fintype.piFinset (fun x : ↥c.scope =>
          Finset.Icc (J0.lo x : ℤ) (J0.hi x)), ratBits (c.f a)).sum = 0 := by
      rw [hfn]; rfl
    rw [e] at h ⊢
    have hm : J0.m0 * (Nat.size J0.n0 + 2) = 0 := by
      rcases Nat.eq_zero_or_pos J0.m0 with hm | hm
      · rw [hm, zero_mul]
      · exfalso; have : 1 * 2 ≤ J0.m0 * (Nat.size J0.n0 + 2) := Nat.mul_le_mul hm (by omega)
        omega
    rw [hm]; omega
  · have := hle J0.further hf hfn
    omega

lemma redInput_hyp {B C c : ℕ} (hNF : NF I) (hC : I.ord.InClass (B + 2) C)
    (hc : I.ord.encLen ≤ I.ord.n0 ^ c) (π : ℕ) (hCC : 1 ≤ max c C) :
    (redInput I π).Hyp (B + 2) (max c C) := by
  refine ⟨⟨fun u => ?_, hC.2⟩, ?_, fun cc hcc a _ => hNF.2.2.2.2.2.2.1 cc hcc a, fun u hu => ?_⟩
  · have hn : 1 ≤ I.ord.n0 := by
      have h := u.isLt; change (u : ℕ) < I.ord.n0 at h; omega
    exact (hC.1 u).trans (Nat.pow_le_pow_right hn (le_max_right _ _))
  · show I.ord.encLen ≤ I.ord.n0 ^ max c C
    rcases Nat.eq_zero_or_pos I.ord.n0 with h0 | hn
    · have h1 : I.ord.encLen ≤ 1 := by
        rw [h0] at hc; rcases c with _ | c <;> simp at hc ⊢ <;> omega
      rw [encLen_zero h0 h1]; exact Nat.zero_le _
    · exact hc.trans (Nat.pow_le_pow_right hn (le_max_left _ _))
  · have hu' : u ∈ Uset I := hu
    obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ ((mem_Uset_iff I u).1 hu')
    obtain ⟨_, k, _, hk⟩ := (mem_blocksOf I).1 hj
    exact hNF.1 _ (List.get_mem _ _) u hk

lemma fixedRHS_congr (o : Enc.FixedOut) (val val' : Word → ℤ)
    (h : ∀ w ∈ o.pairs, val w.1 = val' w.1) : Enc.fixedRHS o val = Enc.fixedRHS o val' := by
  unfold Enc.fixedRHS
  congr 1
  apply List.map_congr_left
  intro cl hcl
  congr 3
  apply List.map_congr_left
  intro w hw
  rw [h w (List.mem_flatMap.mpr ⟨cl, hcl, hw⟩)]

lemma genRHS_congr (o : Enc.GenOut) (val val' : Word → ℤ)
    (h : ∀ w ∈ o.pairs, val w.1 = val' w.1) : Enc.genRHS o val = Enc.genRHS o val' := by
  unfold Enc.genRHS
  congr 1
  apply List.map_congr_left
  intro b hb
  congr 1
  apply List.map_congr_left
  intro cl hcl
  congr 4
  apply List.map_congr_left
  intro w hw
  rw [h w (List.mem_flatMap.mpr ⟨b, hb, List.mem_flatMap.mpr ⟨cl, hcl, hw⟩⟩)]

/-- `φ|_U` as bits. -/
noncomputable def ru (a : Fin I.ord.n0 → ℤ) : Fin (Uset I).card → Bool :=
  fun i => decide (a ((uIso I) i).1 = 1)

lemma redInput_ZA (π : ℕ) (A : (Fin (Uset I).card → Bool) → ℕ) :
    (redInput I π).ZA A = ∑ a ∈ I.ord.assignments, (A (ru I a) : ℚ) * I.ord.weight a := rfl

lemma wideWeight_restrict (hNF : NF I) {a : Fin I.ord.n0 → ℤ} (ha : a ∈ I.ord.assignments)
    (b : (y : Fin I.na) → Fin (I.adom y)) :
    I.wideWeight a b = I.wideWeight (aInt I (ru I a)) b := by
  unfold WideInst.wideWeight
  congr 1
  apply List.map_congr_left
  intro c hc
  congr 1
  funext z
  have hzU : z.1 ∈ Uset I := by
    unfold Uset; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨c, hc, z.2⟩
  have hbox : I.ord.lo z ≤ a z ∧ a z ≤ I.ord.hi z := by
    unfold OrderInst.assignments at ha
    rw [Fintype.mem_piFinset] at ha
    exact Finset.mem_Icc.mp (ha z)
  obtain ⟨hl, hh'⟩ := hNF.1 c hc z z.2
  rw [hl, hh'] at hbox
  unfold aInt yval ru
  rw [dif_pos hzU, OrderIso.apply_symm_apply]
  push_cast at hbox
  by_cases h1 : a z = 1
  · simp [h1]
  · have : a z = 0 := by omega
    simp [this]

lemma ZA_congr (hNF : NF I) (π : ℕ) (hπ : 0 < π) :
    ∃ z : ℤ, (redInput I π).ZA (Afun I π) - I.Z = π * z := by
  classical
  choose zf hzf using fun a => afun_congr (a := a) hNF π hπ
  have hw : ∀ a, ∃ w : ℤ, I.ord.weight a = w := by
    intro a
    rcases TWIntegerBoundProof.weight_01 I hNF.2.2.2.2.2.2.1 a with h | h
    · exact ⟨0, by rw [h]; simp⟩
    · exact ⟨1, by rw [h]; simp⟩
  choose wf hwf using hw
  refine ⟨∑ a ∈ I.ord.assignments, wf a * zf (ru I a), ?_⟩
  rw [redInput_ZA]
  unfold WideInst.Z
  rw [← Finset.sum_sub_distrib]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hs : ∑ b : (y : Fin I.na) → Fin (I.adom y), I.ord.weight a * I.wideWeight a b =
      I.ord.weight a * wideSum I (ru I a) := by
    rw [← Finset.mul_sum]
    congr 1
    unfold wideSum
    apply Finset.sum_congr rfl
    intro b _
    exact wideWeight_restrict I hNF ha b
  rw [hs, hwf a]
  have := hzf (ru I a)
  linear_combination (wf a : ℚ) * this

theorem out_congr_fixed (hNF : NF I) (π : ℕ) (hπ : 0 < π) (dec : Word → Enc.YInst)
    (o : Enc.FixedOut)
    (hZ : (redInput I π).ZA (Afun I π) = (Enc.fixedRHS o fun w => (dec w).ZA (Afun I π) : ℚ))
    (hb : ∀ w ∈ o.pairs, 0 ≤ (dec w.1).ZA (Afun I π) ∧ (dec w.1).ZA (Afun I π) < 2 ^ o.K)
    (hy : ∀ w ∈ o.pairs, (dec w.1).nY = (Uset I).card) :
    ∃ z : ℤ, (outFixed I π dec o : ℚ) - I.Z = π * z := by
  have e : outFixed I π dec o = Enc.fixedRHS o fun w => (dec w).ZA (Afun I π) := by
    unfold outFixed
    apply fixedRHS_congr
    intro w hw
    rw [union_Z π (hy w hw)]
    exact Int.emod_eq_of_lt (hb w hw).1 (hb w hw).2
  rw [e, ← hZ]
  exact ZA_congr I hNF π hπ

theorem out_congr_gen (hNF : NF I) (π : ℕ) (hπ : 0 < π) (dec : Word → Enc.YInst)
    (o : Enc.GenOut)
    (hZ : (redInput I π).ZA (Afun I π) = (Enc.genRHS o fun w => (dec w).ZA (Afun I π) : ℚ))
    (hb : ∀ w ∈ o.pairs, 0 ≤ (dec w.1).ZA (Afun I π) ∧ (dec w.1).ZA (Afun I π) < 2 ^ o.K)
    (hy : ∀ w ∈ o.pairs, (dec w.1).nY = (Uset I).card) :
    ∃ z : ℤ, (outGen I π dec o : ℚ) - I.Z = π * z := by
  have e : outGen I π dec o = Enc.genRHS o fun w => (dec w).ZA (Afun I π) := by
    unfold outGen
    apply genRHS_congr
    intro w hw
    rw [union_Z π (hy w hw)]
    exact Int.emod_eq_of_lt (hb w hw).1 (hb w hw).2
  rw [e, ← hZ]
  exact ZA_congr I hNF π hπ

theorem twCountFixed : TWCountFixedR := by
  intro B C c _ hC1
  refine ⟨max c C, fun decF redF hspec I hNF hC hc π hπ => ?_⟩
  have hπ2 := hπ.two_le
  have hH := redInput_hyp I hNF hC hc π (le_max_of_le_right hC1)
  refine ⟨sigma_nonneg I π, sigma_lt I hNF π hπ2, afun_lt_muP I π, hH, ?_⟩
  obtain ⟨_, _, _, _, hall⟩ := hspec
  obtain ⟨_, hA, _, _, _, hP⟩ := hall _ hH
  obtain ⟨hZ, hb⟩ := hA (Afun I π) (afun_lt_muP I π)
  exact out_congr_fixed I hNF π (by omega) decF _ hZ hb fun w hw => (hP w hw).2.1

theorem twCountGen : TWCountGenR := by
  intro B C c _ hC1
  refine ⟨max c C, fun decG redG hspec I hNF hC hc π hπ => ?_⟩
  have hπ2 := hπ.two_le
  have hH := redInput_hyp I hNF hC hc π (le_max_of_le_right hC1)
  refine ⟨sigma_nonneg I π, sigma_lt I hNF π hπ2, afun_lt_muP I π, hH, ?_⟩
  obtain ⟨_, _, _, _, hall⟩ := hspec
  obtain ⟨_, hA, _, _, _, hP⟩ := hall _ hH
  obtain ⟨hZ, hb⟩ := hA (Afun I π) (afun_lt_muP I π)
  exact out_congr_gen I hNF π (by omega) decG _ hZ hb fun w hw => (hP w hw).2.1

end TWCountProof

theorem twCountFixedR : TWCountFixedR := TWCountProof.twCountFixed
theorem twCountGenR : TWCountGenR := TWCountProof.twCountGen

end PaperII.Batch5

#print axioms PaperII.Batch5.twCountFixedR
#print axioms PaperII.Batch5.twCountGenR
