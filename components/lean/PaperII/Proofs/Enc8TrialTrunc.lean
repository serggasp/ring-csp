/-
Paper II, Appendix A, Part G, `enc:trial-sum` (support): steps (5) and (6). The expanded sum as a
sum of equality tests (`lem:truncation`), and its truncation at grade `R`, expanded into codes
(`enc:trunc-codes`), is the sum over the valid trial terms of their coefficients.
-/
import PaperII.Proofs.Enc8TrialAlg

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false

namespace PaperII.Batch8.G.Enc8Trial

open PaperII.Batch8.G Finset PaperII.Batch6 PaperII.Batch1

open Classical

variable {K : KeyData} {P : GParams} {ctr : ℕ} {b : ExtBranch K} {S : List (Row K)}

/-! ### Tests of two words -/

/-- A prefix test is *realizable* at `(𝔯, 𝔭)`: both operands exist and have at least `L ≥ 1`
bits. -/
def RealT (b : ExtBranch K) (r : ORec K P) (p : Ps K) (e : Opnd × Opnd × ℕ) : Prop :=
  ∃ w1 w2, evalOp b r p e.1 = some w1 ∧ evalOp b r p e.2.1 = some w2 ∧ 1 ≤ e.2.2 ∧
    e.2.2 ≤ w1.length ∧ e.2.2 ≤ w2.length

/-- A prefix test holds at `(𝔯, 𝔭)`. -/
def PT (b : ExtBranch K) (r : ORec K P) (p : Ps K) (e : Opnd × Opnd × ℕ) : Prop :=
  ∃ w1 w2, evalOp b r p e.1 = some w1 ∧ evalOp b r p e.2.1 = some w2 ∧
    e.2.2 ≤ w1.length ∧ e.2.2 ≤ w2.length ∧ w1.take e.2.2 = w2.take e.2.2

/-- A false test of two one-bit words. -/
def dummyT : Truncation.EqTest := ⟨1, le_refl 1, fun _ => false, fun _ => true⟩

/-- The equality test of a realizable prefix test (a false dummy otherwise). -/
noncomputable def mkTest (b : ExtBranch K) (r : ORec K P) (p : Ps K) (e : Opnd × Opnd × ℕ) :
    Truncation.EqTest :=
  match evalOp b r p e.1, evalOp b r p e.2.1 with
  | some w1, some w2 => if hL : 1 ≤ e.2.2 then ⟨e.2.2, hL, wordFin e.2.2 w1, wordFin e.2.2 w2⟩
      else dummyT
  | _, _ => dummyT

lemma mkTest_eq {r : ORec K P} {p : Ps K} {e : Opnd × Opnd × ℕ} {w1 w2 : List Bool}
    (hw1 : evalOp b r p e.1 = some w1) (hw2 : evalOp b r p e.2.1 = some w2) (hL : 1 ≤ e.2.2) :
    mkTest b r p e = ⟨e.2.2, hL, wordFin e.2.2 w1, wordFin e.2.2 w2⟩ := by
  simp only [mkTest, hw1, hw2, dif_pos hL]

lemma wordFin_eq_iff {L : ℕ} {w1 w2 : List Bool} (h1 : L ≤ w1.length) (h2 : L ≤ w2.length) :
    wordFin L w1 = wordFin L w2 ↔ w1.take L = w2.take L := by
  constructor
  · intro h
    apply List.ext_getElem
    · simp; omega
    · intro n hn1 hn2
      have hn : n < L := by simp at hn1; omega
      have := congrFun h ⟨n, hn⟩
      simp only [wordFin] at this
      simp only [List.getElem_take]
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
      exact this
  · intro h
    funext j
    simp only [wordFin]
    have e1 : w1.getD j false = (w1.take L).getD j false := by
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by simp; omega)]
      simp
    have e2 : w2.getD j false = (w2.take L).getD j false := by
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by simp; omega)]
      simp
    rw [e1, e2, h]

lemma ind_mkTest {r : ORec K P} {p : Ps K} {e : Opnd × Opnd × ℕ} (h : RealT b r p e) :
    (mkTest b r p e).ind = if PT b r p e then 1 else 0 := by
  obtain ⟨w1, w2, hw1, hw2, hL, h1, h2⟩ := h
  rw [mkTest_eq hw1 hw2 hL]
  unfold Truncation.EqTest.ind
  dsimp only
  have : PT b r p e ↔ w1.take e.2.2 = w2.take e.2.2 := by
    constructor
    · rintro ⟨w1', w2', h1', h2', -, -, h⟩
      rw [hw1] at h1'; rw [hw2] at h2'; cases h1'; cases h2'; exact h
    · intro h; exact ⟨w1, w2, hw1, hw2, h1, h2, h⟩
  by_cases hq : w1.take e.2.2 = w2.take e.2.2
  · rw [if_pos ((wordFin_eq_iff h1 h2).2 hq), if_pos (this.2 hq)]
  · rw [if_neg (mt (wordFin_eq_iff h1 h2).1 hq), if_neg (mt this.1 hq)]

lemma term_mkTest {r : ORec K P} {p : Ps K} {e : Opnd × Opnd × ℕ} (h : RealT b r p e)
    (κ : Codes.Code) :
    κ.term (mkTest b r p e).b (mkTest b r p e).x (mkTest b r p e).x' =
      κ.coef e.2.2 * (if codeChecks b r p e κ then 1 else 0) := by
  obtain ⟨w1, w2, hw1, hw2, hL, h1, h2⟩ := h
  rw [mkTest_eq hw1 hw2 hL]
  unfold Codes.Code.term
  dsimp only
  have : codeChecks b r p e κ ↔ κ.check e.2.2 (wordFin e.2.2 w1) ∧
      κ.check e.2.2 (wordFin e.2.2 w2) := by
    constructor
    · rintro ⟨w1', w2', h1', h2', -, -, c1, c2⟩
      rw [hw1] at h1'; rw [hw2] at h2'; cases h1'; cases h2'; exact ⟨c1, c2⟩
    · rintro ⟨c1, c2⟩; exact ⟨w1, w2, hw1, hw2, h1, h2, c1, c2⟩
  by_cases c1 : κ.check e.2.2 (wordFin e.2.2 w1) <;> by_cases c2 : κ.check e.2.2 (wordFin e.2.2 w2)
  · rw [if_pos c1, if_pos c2, if_pos (this.2 ⟨c1, c2⟩)]; ring
  · rw [if_pos c1, if_neg c2, if_neg (fun h => c2 (this.1 h).2)]; ring
  · rw [if_neg c1, if_neg (fun h => c1 (this.1 h).1)]; ring
  · rw [if_neg c1, if_neg (fun h => c1 (this.1 h).1)]; ring

lemma realT_of_PT {r : ORec K P} {p : Ps K} {e : Opnd × Opnd × ℕ} (h : PT b r p e) (hL : 1 ≤ e.2.2) :
    RealT b r p e := by
  obtain ⟨w1, w2, h1, h2, h3, h4, -⟩ := h
  exact ⟨w1, w2, h1, h2, hL, h3, h4⟩

lemma realT_of_checks {r : ORec K P} {p : Ps K} {e : Opnd × Opnd × ℕ} {κ : Codes.Code}
    (h : codeChecks b r p e κ) (hκ : κ ∈ codesAll e.2.2) : RealT b r p e := by
  obtain ⟨w1, w2, h1, h2, h3, h4, -⟩ := h
  have := PaperII.Batch7.Proofs.mem_codeSet hκ
  exact ⟨w1, w2, h1, h2, by omega, h3, h4⟩

/-- `PrefixOK` is the conjunction of the prefix tests. -/
lemma prefixOK_iff {r : ORec K P} {p : Ps K} :
    ∀ obs : List Oblig, PrefixOK b r p obs ↔ ∀ e ∈ prefTests obs, PT b r p e
  | [] => by simp [PrefixOK, prefTests]
  | ob :: obs => by
    have ih := prefixOK_iff (r := r) (p := p) obs
    rw [Enc8Transcript.prefixOK_cons, ih]
    cases ob with
    | sread hm d v => simp [prefTests]
    | half o j bit => simp [prefTests]
    | pref o1 o2 L =>
      simp only [Enc8Transcript.prefixOK_pref, prefTests, List.filterMap_cons, List.forall_mem_cons]
      rfl

/-! ### Positive widths -/

lemma D_pos (hK : K.Good) (hb : b ∈ extBranches K P) {p : Ps K} (hp : p ∈ G0 P b) : 1 ≤ K.D := by
  have h1 := Enc8PotEmbed.G0_sub hb hp
  have hne := hK.2.2.2 p h1
  by_contra h
  have h0 : K.Dι = 0 := by unfold KeyData.D at h; omega
  have a := hK.2.1 p.1
  have c := hK.2.1 p.2
  rw [h0, pow_zero] at a c
  exact hne (hK.1 (by omega))

lemma width_pos (hD : 1 ≤ K.D) (o : Opnd) : 1 ≤ o.desc.width P K := by
  cases o.desc <;> simp [Desc.width, wcol] <;> omega

lemma test_pos (hK : K.Good) (hP : P.Pos) (hTr : TrBound K P ctr) (hb : b ∈ extBranches K P)
    {i : Idx K P S.length} (hi : i ∈ idxs P ctr b S) (y : i.ι) : 1 ≤ (i.test y).2.2 := by
  obtain ⟨-, hMG, hM, -, -, hT, -⟩ := (mem_idxs hTr).1 hi
  obtain ⟨q, hq⟩ : i.1.2.1.Nonempty := by
    rw [← card_pos, hM]; exact hP.2.2.1
  have hD := D_pos hK hb (hMG hq)
  obtain ⟨obs, bits, hrep, -⟩ := hT y.1.1 y.1.2
  have hO : obsOf P K (i.2 y.1.1) = obs := obsOf_eq hrep
  refine prefTests_pos (fun o => width_pos hD o) _ _ _ _ hrep _ ?_
  have : i.test y ∈ prefTests (obsOf P K (i.2 y.1.1)) := List.get_mem _ _
  rwa [hO] at this

/-! ### The sum of equality tests -/

/-- Every prefix test of an index is realizable. -/
def Real (b : ExtBranch K) {n : ℕ} (i : Idx K P n) : Prop :=
  ∀ y : i.ι, RealT b i.1.1 y.1.1 (i.test y)

/-- A numbering of the prefix tests of an index. -/
noncomputable def gφ {n : ℕ} (i : Idx K P n) : Fin (Fintype.card i.ι) ≃ i.ι := (Fintype.equivFin _).symm

/-- The tests of the term of an index. -/
noncomputable def tl (b : ExtBranch K) {n : ℕ} (i : Idx K P n) : List Truncation.EqTest :=
  List.ofFn fun x => mkTest b i.1.1 (gφ i x).1.1 (i.test (gφ i x))

/-- The term of an index. -/
noncomputable def trm (b : ExtBranch K) {n : ℕ} (i : Idx K P n) : Truncation.EqTerm :=
  ⟨(cY i.1.2.2 : ℚ), tl b i⟩

/-- The sum of equality tests: the realizable indices. -/
noncomputable def EqS (P : GParams) (ctr : ℕ) (b : ExtBranch K) (S : List (Row K)) : Truncation.EqSum :=
  ((idxs P ctr b S).filter (Real b)).toList.map (trm b)

/-- The numbering of the tests of a term. -/
noncomputable def gg (b : ExtBranch K) {n : ℕ} (i : Idx K P n) : Fin (tl b i).length ≃ i.ι :=
  (finCongr List.length_ofFn).trans (gφ i)

lemma get_tl {n : ℕ} (i : Idx K P n) (x : Fin (tl b i).length) :
    (tl b i).get x = mkTest b i.1.1 (gg b i x).1.1 (i.test (gg b i x)) :=
  List.get_ofFn (fun x => mkTest b i.1.1 (gφ i x).1.1 (i.test (gφ i x))) x

lemma len_tl {n : ℕ} (i : Idx K P n) : (tl b i).length = Fintype.card i.ι := List.length_ofFn

lemma prod_boole' {ι : Type} [Fintype ι] (Q : ι → Prop) :
    ∏ y, (if Q y then (1 : ℚ) else 0) = if ∀ y, Q y then 1 else 0 := by
  by_cases h : ∀ y, Q y
  · rw [if_pos h]; exact prod_eq_one fun y _ => if_pos (h y)
  · rw [if_neg h]; push Not at h
    obtain ⟨y, hy⟩ := h
    exact prod_eq_zero (mem_univ y) (if_neg hy)

lemma prod_prefixOK (hTr : TrBound K P ctr) {i : Idx K P S.length} (hi : i ∈ idxs P ctr b S) :
    (∏ p ∈ i.req, (if PrefixOK b i.1.1 p (obsOf P K (i.2 p)) then (1 : ℚ) else 0)) =
      if ∀ y : i.ι, PT b i.1.1 y.1.1 (i.test y) then 1 else 0 := by
  have h1 : ∀ p ∈ i.req, PrefixOK b i.1.1 p (obsOf P K (i.2 p)) ↔
      ∀ j : Fin (i.ell p), PT b i.1.1 p ((prefTests (obsOf P K (i.2 p))).get j) := by
    intro p _
    rw [prefixOK_iff]
    constructor
    · intro h j; exact h _ (List.get_mem _ _)
    · intro h e he
      obtain ⟨j, rfl⟩ := List.get_of_mem he
      exact h j
  by_cases h : ∀ y : i.ι, PT b i.1.1 y.1.1 (i.test y)
  · rw [if_pos h]
    exact prod_eq_one fun p hp => if_pos ((h1 p hp).2 fun j => h ⟨⟨p, hp⟩, j⟩)
  · rw [if_neg h]; push Not at h
    obtain ⟨⟨⟨p, hp⟩, j⟩, hn⟩ := h
    exact prod_eq_zero hp (if_neg fun h' => hn ((h1 p hp).1 h' j))

/-- `T_1` is the value of the sum of equality tests. -/
theorem value_EqS (hK : K.Good) (hP : P.Pos) (hTr : TrBound K P ctr) (hb : b ∈ extBranches K P) :
    (T1 (P := P) ctr b S : ℚ) = Truncation.value (EqS P ctr b S) := by
  unfold Truncation.value EqS T1
  rw [List.map_map, Finset.sum_map_toList]
  push_cast
  rw [← Finset.sum_filter_add_sum_filter_not _ (Real b)]
  have h0 : ∑ i ∈ (idxs P ctr b S).filter (fun i => ¬ Real b i), (cY i.1.2.2 : ℚ) *
      ∏ p ∈ i.req, (if PrefixOK b i.1.1 p (obsOf P K (i.2 p)) then (1 : ℚ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [mem_filter] at hi
    rw [prod_prefixOK hTr hi.1, if_neg, mul_zero]
    intro h
    exact hi.2 fun y => realT_of_PT (h y) (test_pos hK hP hTr hb hi.1 y)
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mem_filter] at hi
  simp only [Function.comp, trm, tl, List.map_ofFn, List.prod_ofFn]
  rw [prod_prefixOK hTr hi.1]
  congr 1
  rw [Equiv.prod_comp (gφ i) (fun y => Truncation.EqTest.ind (mkTest b i.1.1 y.1.1 (i.test y)))]
  rw [Finset.prod_congr rfl fun y _ => ind_mkTest (hi.2 y), prod_boole']

/-! ### Codes -/

/-- Sums over grades and codes of each grade are sums over code tuples. -/
lemma code_sum_gen {N : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (φ : Fin N ≃ ι) (L : ι → ℕ)
    (R : ℕ) {M : Type} [AddCommMonoid M] (G : (Fin N → Codes.Code) → M) :
    ∑ ρ ∈ (Fintype.piFinset fun x : Fin N => Finset.Icc 1 (L (φ x))).filter (fun ρ => ∑ x, ρ x ≤ R),
      ∑ κ ∈ Fintype.piFinset (fun x => Codes.codesOf (L (φ x)) (ρ x)), G κ =
    ∑ κ' ∈ (Fintype.piFinset fun y => codesAll (L y)).filter (fun κ' => ∑ y, (κ' y).ρ ≤ R),
      G (fun x => κ' (φ x)) := by
  set Pr := (Fintype.piFinset fun x : Fin N => Finset.Icc 1 (L (φ x))).filter (fun ρ => ∑ x, ρ x ≤ R)
  set Q := (Fintype.piFinset fun x : Fin N => codesAll (L (φ x))).filter
    (fun κ => ∑ x, (κ x).ρ ≤ R)
  have step1 : ∀ ρ ∈ Pr, Fintype.piFinset (fun x => Codes.codesOf (L (φ x)) (ρ x)) =
      Q.filter (fun κ => (fun x => (κ x).ρ) = ρ) := by
    intro ρ hρ
    simp only [Pr, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hρ
    ext κ
    simp only [Q, Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · intro h
      have hr : (fun x => (κ x).ρ) = ρ := funext fun x => PaperII.Batch7.Proofs.mem_codesOf (h x)
      refine ⟨⟨fun x => PaperII.Batch7.Proofs.codesOf_sub (hρ.1 x).1 (hρ.1 x).2 (h x), ?_⟩, hr⟩
      rw [show ∑ x, (κ x).ρ = ∑ x, ρ x from congrArg (fun f => ∑ x, f x) hr]; exact hρ.2
    · rintro ⟨⟨h1, _⟩, h2⟩ x
      have := (PaperII.Batch7.Proofs.mem_codeSet (h1 x)).2.2
      rwa [show (κ x).ρ = ρ x from congrFun h2 x] at this
  have step2 : ∑ ρ ∈ Pr, ∑ κ ∈ Fintype.piFinset (fun x => Codes.codesOf (L (φ x)) (ρ x)), G κ =
      ∑ κ ∈ Q, G κ := by
    rw [Finset.sum_congr rfl fun ρ hρ => by rw [step1 ρ hρ]]
    apply Finset.sum_fiberwise_of_maps_to
    intro κ hκ
    simp only [Q, Pr, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hκ ⊢
    exact ⟨fun x => ⟨(PaperII.Batch7.Proofs.mem_codeSet (hκ.1 x)).1,
      (PaperII.Batch7.Proofs.mem_codeSet (hκ.1 x)).2.1⟩, hκ.2⟩
  rw [step2]
  symm
  refine Finset.sum_bij' (fun κ' _ => fun x => κ' (φ x)) (fun κ _ => fun y => κ (φ.symm y)) ?_ ?_ ?_ ?_ ?_
  · intro κ' hκ'
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hκ'
    simp only [Q, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun x => hκ'.1 (φ x), ?_⟩
    rw [Equiv.sum_comp φ (fun y => (κ' y).ρ)]; exact hκ'.2
  · intro κ hκ
    simp only [Q, Finset.mem_filter, Fintype.mem_piFinset] at hκ
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun y => by have := hκ.1 (φ.symm y); simpa using this, ?_⟩
    rw [← Equiv.sum_comp φ]
    simpa using hκ.2
  · intro κ' _; funext y; simp
  · intro κ _; funext x; simp
  · intro _ _; rfl

/-- The truncation of the term of a realizable index, expanded into codes. -/
theorem trunc_trm (R : ℕ) {n : ℕ} {i : Idx K P n} (hr : Real b i) :
    (trm b i).trunc R = (cY i.1.2.2 : ℚ) * ∑ κ ∈ KS R i,
      (∏ y, (κ y).coef (i.test y).2.2) *
        (if ∀ y, codeChecks b i.1.1 y.1.1 (i.test y) (κ y) then 1 else 0) := by
  unfold Truncation.EqTerm.trunc trm
  dsimp only
  congr 1
  set E := (tl b i).get
  have hE : ∀ x, E x = mkTest b i.1.1 (gg b i x).1.1 (i.test (gg b i x)) := fun x => get_tl i x
  have hb' : ∀ x, (E x).b = (i.test (gg b i x)).2.2 := fun x => by
    rw [hE x]
    obtain ⟨w1, w2, h1, h2, hL, -, -⟩ := hr (gg b i x)
    rw [mkTest_eq h1 h2 hL]
  have hexp := (PaperII.Batch6.TruncCodesProof.encTruncCodesM.2 _ E R).1
  refine (Finset.sum_congr rfl fun ρ hρ => hexp ρ (by
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hρ
    exact hρ.1)).trans ?_
  simp only [hb']
  rw [code_sum_gen (gg b i) (fun y => (i.test y).2.2) R]
  refine Finset.sum_congr rfl fun κ _ => ?_
  have hF : ∀ x, (κ (gg b i x)).term (E x).b (E x).x (E x).x' =
      (κ (gg b i x)).coef (i.test (gg b i x)).2.2 *
        (if codeChecks b i.1.1 (gg b i x).1.1 (i.test (gg b i x)) (κ (gg b i x)) then 1 else 0) :=
    fun x => by rw [hE x]; exact term_mkTest (hr _) _
  rw [Finset.prod_congr rfl fun x _ => hF x]
  rw [Equiv.prod_comp (gg b i) (fun y => (κ y).coef (i.test y).2.2 *
    (if codeChecks b i.1.1 y.1.1 (i.test y) (κ y) then (1 : ℚ) else 0))]
  rw [Finset.prod_mul_distrib, prod_boole']

/-- **Step (6)**: the truncation of the sum of equality tests is the sum, over the indices and
their code tuples with the trial cap (K3), of the coefficient of the valid trial terms. -/
theorem trunc_EqS (hTr : TrBound K P ctr) (R : ℕ) :
    Truncation.trunc (EqS P ctr b S) R = ∑ i ∈ idxs P ctr b S, ∑ κ ∈ KS R i,
      (if (mk i κ).Valid b then (cY i.1.2.2 : ℚ) * ∏ y, (κ y).coef (i.test y).2.2 else 0) := by
  unfold Truncation.trunc EqS
  rw [List.map_map, Finset.sum_map_toList]
  rw [← Finset.sum_filter_add_sum_filter_not (idxs P ctr b S) (Real b)]
  have h0 : ∑ i ∈ (idxs P ctr b S).filter (fun i => ¬ Real b i), ∑ κ ∈ KS R i,
      (if (mk i κ).Valid b then (cY i.1.2.2 : ℚ) * ∏ y, (κ y).coef (i.test y).2.2 else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun κ hκ => ?_
    rw [mem_filter] at hi
    rw [if_neg]
    intro hv
    rw [valid_mk hTr hi.1] at hv
    simp only [KS, mem_filter, Fintype.mem_piFinset] at hκ
    exact hi.2 fun y => realT_of_checks (hv y) (hκ.1 y)
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mem_filter] at hi
  simp only [Function.comp]
  rw [trunc_trm R hi.2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [if_congr (valid_mk hTr hi.1 κ) rfl rfl]
  split_ifs <;> ring

end PaperII.Batch8.G.Enc8Trial
