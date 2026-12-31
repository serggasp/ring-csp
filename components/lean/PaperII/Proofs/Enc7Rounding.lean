import PaperII.Proofs.Enc7Kruskal
import PaperII.Proofs.Enc7ParamsF2
import PaperII.Proofs.Enc7CopyGraph
import PaperII.Proofs.Enc6TruncCodes

/-! `enc:rounding-fixed`, from `enc:trunc-codes` (batch 6, `EncTruncCodesM`). -/

namespace PaperII.Batch7.Proofs

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF

open Classical

/-! ### Codes -/

lemma mem_codesOf {w ρ : ℕ} {κ : Codes.Code} (h : κ ∈ Codes.codesOf w ρ) : κ.ρ = ρ := by
  unfold Codes.codesOf at h
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  rfl

lemma mem_codeSet {w : ℕ} {κ : Codes.Code} (h : κ ∈ codeSet w) :
    1 ≤ κ.ρ ∧ κ.ρ ≤ w ∧ κ ∈ Codes.codesOf w κ.ρ := by
  unfold codeSet at h
  simp only [Finset.mem_biUnion, Finset.mem_Icc] at h
  obtain ⟨ρ, hρ, hκ⟩ := h
  have := mem_codesOf hκ
  subst this
  exact ⟨hρ.1, hρ.2, hκ⟩

lemma codesOf_sub {w ρ : ℕ} (h1 : 1 ≤ ρ) (h2 : ρ ≤ w) : Codes.codesOf w ρ ⊆ codeSet w := by
  intro κ hκ
  unfold codeSet
  simp only [Finset.mem_biUnion, Finset.mem_Icc]
  exact ⟨ρ, ⟨h1, h2⟩, hκ⟩

/-- Sums over grades and codes of each grade are sums over code tuples. -/
lemma code_sum (x : RedInput) (R : ℕ) {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (φ : Fin k ≃ ι)
    {M : Type} [AddCommMonoid M] (G : (Fin k → Codes.Code) → M) :
    ∑ ρ ∈ (Fintype.piFinset fun _ : Fin k => Finset.Icc 1 (wν x)).filter (fun ρ => ∑ i, ρ i ≤ R),
      ∑ κ ∈ Fintype.piFinset (fun i => Codes.codesOf (wν x) (ρ i)), G κ =
    ∑ cs ∈ (Finset.univ : Finset (ι → CodeT x)).filter (fun cs => ∑ e, (cs e).1.ρ ≤ R),
      G (fun i => (cs (φ i)).1) := by
  set P := (Fintype.piFinset fun _ : Fin k => Finset.Icc 1 (wν x)).filter (fun ρ => ∑ i, ρ i ≤ R)
  set Q := (Fintype.piFinset fun _ : Fin k => codeSet (wν x)).filter
    (fun κ => ∑ i, (κ i).ρ ≤ R)
  have step1 : ∀ ρ ∈ P, Fintype.piFinset (fun i => Codes.codesOf (wν x) (ρ i)) =
      Q.filter (fun κ => (fun i => (κ i).ρ) = ρ) := by
    intro ρ hρ
    simp only [P, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hρ
    ext κ
    simp only [Q, Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · intro h
      have hr : (fun i => (κ i).ρ) = ρ := funext fun i => mem_codesOf (h i)
      refine ⟨⟨fun i => codesOf_sub (hρ.1 i).1 (hρ.1 i).2 (h i), ?_⟩, hr⟩
      rw [show ∑ i, (κ i).ρ = ∑ i, ρ i from congrArg (fun f => ∑ i, f i) hr]; exact hρ.2
    · rintro ⟨⟨h1, _⟩, h2⟩ i
      have := (mem_codeSet (h1 i)).2.2
      rwa [show (κ i).ρ = ρ i from congrFun h2 i] at this
  have step2 : ∑ ρ ∈ P, ∑ κ ∈ Fintype.piFinset (fun i => Codes.codesOf (wν x) (ρ i)), G κ =
      ∑ κ ∈ Q, G κ := by
    rw [Finset.sum_congr rfl fun ρ hρ => by rw [step1 ρ hρ]]
    apply Finset.sum_fiberwise_of_maps_to
    intro κ hκ
    simp only [Q, P, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hκ ⊢
    exact ⟨fun i => ⟨(mem_codeSet (hκ.1 i)).1, (mem_codeSet (hκ.1 i)).2.1⟩, hκ.2⟩
  rw [step2]
  symm
  refine Finset.sum_bij' (fun cs _ => fun i => (cs (φ i)).1)
    (fun κ hκ => fun e => ⟨κ (φ.symm e), by
      simp only [Q, Finset.mem_filter, Fintype.mem_piFinset] at hκ; exact hκ.1 _⟩) ?_ ?_ ?_ ?_ ?_
  · intro cs hcs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcs
    simp only [Q, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => (cs (φ i)).2, ?_⟩
    rwa [Equiv.sum_comp φ (fun e => (cs e).1.ρ)]
  · intro κ hκ
    simp only [Q, Finset.mem_filter] at hκ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Equiv.sum_comp φ]
    simpa using hκ.2
  · intro cs _
    funext e
    cases h : cs e
    simp [h]
  · intro κ _
    funext i
    simp
  · intro _ _; rfl

/-! ### `ϖ ∈ {0, 1}` -/

lemma cons01 {B C : ℕ} (x : RedInput) (h : x.Hyp B C) : ∀ c ∈ cons1 x,
    ∀ b ∈ scopeBox c.scope (NF.lo1 x) (NF.hi1 x), c.f b = 0 ∨ c.f b = 1 := by
  intro c hc b hb
  unfold cons1 NF.I1 at hc
  simp only [List.mem_append, List.mem_map] at hc
  rcases hc with (⟨c0, hc0, rfl⟩ | hc) | hc
  · apply h.2.2.1 c0 hc0
    simp only [scopeBox, Fintype.mem_piFinset, Finset.mem_Icc] at hb ⊢
    intro y
    have := hb ⟨NF.old x y, Finset.mem_map_of_mem _ y.2⟩
    have hlo : NF.lo1 x (NF.old x y) = x.I0.lo y := by simp [NF.lo1, NF.old]
    have hhi : NF.hi1 x (NF.old x y) = x.I0.hi y := by simp [NF.hi1, NF.old]
    rw [hlo, hhi] at this
    exact this
  · unfold NF.eqList at hc
    simp only [List.mem_filterMap, Option.map_eq_some_iff] at hc
    obtain ⟨_, _, _, _, rfl⟩ := hc
    simp only [NF.eqCon]; split_ifs <;> simp
  · unfold NF.twinList at hc
    simp only [List.mem_map] at hc
    obtain ⟨_, _, rfl⟩ := hc
    simp only [NF.eqCon]; split_ifs <;> simp

lemma varpiC01 {B C : ℕ} {x : RedInput} (h : x.Hyp B C) (𝔣 : Fields x C) (c : Fin (nc x)) :
    varpiC 𝔣 c = 0 ∨ varpiC 𝔣 c = 1 := by
  unfold varpiC varpiRel
  simp only
  split_ifs with hh
  · exact cons01 x h _ (List.get_mem _ _) _ hh.choose_spec.1
  · exact Or.inl rfl

lemma varpi01 {B C : ℕ} {x : RedInput} (h : x.Hyp B C) (𝔣 : Fields x C) :
    varpi 𝔣 = 0 ∨ varpi 𝔣 = 1 := by
  unfold varpi
  by_cases hz : ∃ c, varpiC 𝔣 c = 0
  · obtain ⟨c, hc⟩ := hz
    exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ c) hc)
  · simp only [not_exists] at hz
    exact Or.inr (Finset.prod_eq_one fun c _ => (varpiC01 h 𝔣 c).resolve_left (hz c))

/-! ### The sum of equality tests -/

lemma wν_pos (x : RedInput) : 1 ≤ wν x := by
  unfold wν
  have : 1 ≤ nV x := by have := n_pos x; have := nV_eq x; omega
  exact Nat.clog_pos (by norm_num) (by omega)

section Sum

variable {x : RedInput} {C : ℕ} (ν : NamingFn x C (wν x)) (F : ℕ) (A : (Fin (k x) → Bool) → ℕ)

/-- The test of an edge outside `T`. -/
noncomputable def tst (𝔣 : Fields x C) (T : Finset (Fin (M1 x))) (e : {e // e ∉ T}) :
    Truncation.EqTest :=
  ⟨wν x, wν_pos x, ν 𝔣 T e.1 (ends x e.1).1, ν 𝔣 T e.1 (ends x e.1).2⟩

/-- A numbering of the edges outside `T`. -/
noncomputable def gT (T : Finset (Fin (M1 x))) : Fin (Fintype.card {e // e ∉ T}) ≃ {e // e ∉ T} :=
  (Fintype.equivFin _).symm

/-- The coefficient of the term `(𝔣, T)`. -/
noncomputable def cT (𝔣 : Fields x C) (T : Finset (Fin (M1 x))) : ℚ :=
  (if PinCons 𝔣 T then 1 else 0) * (if Fcount 𝔣 T = F then 1 else 0) * varpi 𝔣 * (A (aU 𝔣) : ℚ)

/-- The tests of the term `(𝔣, T)`. -/
noncomputable def tl (𝔣 : Fields x C) (T : Finset (Fin (M1 x))) : List Truncation.EqTest :=
  List.ofFn fun i => tst ν 𝔣 T (gT T i)

/-- The term `(𝔣, T)`. -/
noncomputable def trm (𝔣 : Fields x C) (T : Finset (Fin (M1 x))) : Truncation.EqTerm :=
  ⟨cT F A 𝔣 T, tl ν 𝔣 T⟩

variable (x C) in
/-- The fields of the sum. -/
noncomputable def FS : Finset (Fields x C) := Finset.univ.filter fun 𝔣 => 𝔣.Allowed ∧ 𝔣.Dir

/-- The sum `S`. -/
noncomputable def Ssum : Truncation.EqSum :=
  ((FS x C) ×ˢ STC x).toList.map fun p => trm ν F A p.1 p.2

/-- The numbering of the tests of a term. -/
noncomputable def gg (𝔣 : Fields x C) (T : Finset (Fin (M1 x))) :
    Fin (tl ν 𝔣 T).length ≃ {e // e ∉ T} :=
  (finCongr List.length_ofFn).trans (gT T)

lemma get_tl (𝔣 : Fields x C) (T : Finset (Fin (M1 x))) (i : Fin (tl ν 𝔣 T).length) :
    (tl ν 𝔣 T).get i = tst ν 𝔣 T (gg ν 𝔣 T i) := by
  exact List.get_ofFn (fun i => tst ν 𝔣 T (gT T i)) i

lemma len_tl (𝔣 : Fields x C) (T : Finset (Fin (M1 x))) : (tl ν 𝔣 T).length ≤ M1 x := by
  unfold tl; rw [List.length_ofFn]
  exact (Fintype.card_subtype_le _).trans (by simp)

lemma value_Ssum : Truncation.value (Ssum ν F A) = ∑ 𝔣 ∈ FS x C, ∑ T ∈ STC x,
    cT F A 𝔣 T * (if ∀ e ∉ T, TreeTest 𝔣 ν T e then 1 else 0) := by
  unfold Truncation.value Ssum
  rw [List.map_map, Finset.sum_map_toList, Finset.sum_product]
  refine Finset.sum_congr rfl fun 𝔣 _ => Finset.sum_congr rfl fun T _ => ?_
  simp only [Function.comp, trm, tl, List.map_ofFn, List.prod_ofFn]
  congr 1
  rw [Equiv.prod_comp (gT T) (fun e => Truncation.EqTest.ind (tst ν 𝔣 T e))]
  simp only [Truncation.EqTest.ind, tst]
  split_ifs with h
  · exact Finset.prod_eq_one fun e _ => if_pos (h e.1 e.2)
  · simp only [not_forall] at h
    obtain ⟨e, he, hne⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨e, he⟩) (if_neg hne)

lemma norm_Ssum_le (B : ℕ) (hx : x.Hyp B C) (hA : ∀ b, A b < 2 ^ x.μ') :
    Truncation.norm1 (Ssum ν F A) ≤ ((FS x C).card * (STC x).card : ℕ) * 2 ^ x.μ' := by
  unfold Truncation.norm1 Ssum
  rw [List.map_map, Finset.sum_map_toList]
  have : ∀ p ∈ (FS x C) ×ˢ STC x, (fun T => |T.c|) (trm ν F A p.1 p.2) ≤ 2 ^ x.μ' := by
    intro p _
    simp only [trm, cT]
    have hA' : (A (aU p.1) : ℚ) ≤ 2 ^ x.μ' := by exact_mod_cast (hA _).le
    rcases varpi01 hx p.1 with h | h <;> rw [h] <;> split_ifs <;>
      simp [abs_of_nonneg, hA']
  refine (Finset.sum_le_sum this).trans ?_
  simp [Finset.card_product]

/-- Both evaluation checks of every code of a fixed term. -/
def AllChecks (𝔣 : Fields x C) (T : Finset (Fin (M1 x))) (cs : CodesFor x T) : Prop :=
  ∀ e (h : e ∉ T), (cs ⟨e, h⟩).1.check (wν x) (ν 𝔣 T e (ends x e).1) ∧
    (cs ⟨e, h⟩).1.check (wν x) (ν 𝔣 T e (ends x e).2)

lemma trunc_trm (hT : PaperII.Batch6.EncTruncCodesM) (R : ℕ) (𝔣 : Fields x C)
    (T : Finset (Fin (M1 x))) :
    (trm ν F A 𝔣 T).trunc R = cT F A 𝔣 T *
      ∑ cs ∈ (Finset.univ : Finset (CodesFor x T)).filter (fun cs => ∑ e, (cs e).1.ρ ≤ R),
        coefOf cs * (if AllChecks ν 𝔣 T cs then 1 else 0) := by
  unfold Truncation.EqTerm.trunc trm
  dsimp only
  congr 1
  set E := (tl ν 𝔣 T).get
  have hb : ∀ i, (E i).b = wν x := fun i => by simp only [E]; rw [get_tl]; rfl
  have hexp := (hT.2 _ E R).1
  refine (Finset.sum_congr rfl fun ρ hρ => hexp ρ (by
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hρ
    exact hρ.1)).trans ?_
  simp only [hb]
  rw [code_sum x R (gg ν 𝔣 T)]
  refine Finset.sum_congr rfl fun cs _ => ?_
  have hE : ∀ i, E i = tst ν 𝔣 T (gg ν 𝔣 T i) := fun i => get_tl ν 𝔣 T i
  have hF : ∀ i, Codes.Code.term (E i).b (cs (gg ν 𝔣 T i)).1 (E i).x (E i).x' =
      Codes.Code.term (wν x) (cs (gg ν 𝔣 T i)).1 (tst ν 𝔣 T (gg ν 𝔣 T i)).x
        (tst ν 𝔣 T (gg ν 𝔣 T i)).x' := fun i => by rw [hE i]; rfl
  rw [Finset.prod_congr rfl fun i _ => hF i]
  rw [Equiv.prod_comp (gg ν 𝔣 T) (fun e => (cs e).1.term (wν x) (tst ν 𝔣 T e).x
    (tst ν 𝔣 T e).x')]
  simp only [Codes.Code.term, Finset.prod_mul_distrib, coefOf, tst, mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib]
  split_ifs with h
  · refine Finset.prod_eq_one fun e _ => ?_
    have he := h e.1 e.2
    simp only [Subtype.coe_eta] at he
    simp [he.1, he.2]
  · simp only [AllChecks, not_forall] at h
    obtain ⟨e, he, hne⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨e, he⟩) ?_
    by_cases h1 : (cs ⟨e, he⟩).1.check (wν x) (ν 𝔣 T e (ends x e).1)
    · have h2 : ¬ (cs ⟨e, he⟩).1.check (wν x) (ν 𝔣 T e (ends x e).2) := fun h2 => hne ⟨h1, h2⟩
      simp [h2]
    · simp [h1]

end Sum

/-! ### Coefficients, exponents and bits of codes -/

lemma coef_eq (w : ℕ) (κ : Codes.Code) :
    κ.coef w = (if κ.plus then 1 else -1) * (1 / 2) ^ cexp w κ := by
  unfold Codes.Code.coef cexp
  split_ifs <;> simp [one_div, inv_pow]

lemma coefOf_eq {x : RedInput} {T : Finset (Fin (M1 x))} (cs : CodesFor x T) :
    coefOf cs = sgn (caseOf cs).1 / 2 ^ (caseOf cs).2 := by
  unfold coefOf caseOf
  simp only [coef_eq, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  have hf : (Finset.univ.filter fun e => ¬ (cs e).1.plus = true) =
      Finset.univ.filter fun e => (cs e).1.plus = false := by
    ext e; simp
  rw [hf]
  unfold sgn
  rcases Nat.even_or_odd ((Finset.univ.filter fun e => (cs e).1.plus = false).card) with h | h
  · have : ¬ Odd ((Finset.univ.filter fun e => (cs e).1.plus = false).card) :=
      Nat.not_odd_iff_even.2 h
    simp [this, h.neg_one_pow, div_eq_mul_inv]
  · simp [h, h.neg_one_pow, div_eq_mul_inv]

lemma rho'_le (κ : Codes.Code) : κ.rho' ≤ κ.ρ := by
  unfold Codes.Code.rho'; split_ifs <;> omega

lemma cexp_le (w : ℕ) (κ : Codes.Code) : cexp w κ ≤ κ.ρ + Codes.lamW w := by
  unfold cexp; split_ifs
  · have := rho'_le κ; omega
  · omega

lemma clog_succ_le (w : ℕ) (hw : 1 ≤ w) : Nat.clog 2 (w + 1) ≤ Codes.lamW w :=
  Nat.clog_mono_right _ (by omega)

lemma clog_le_self (w : ℕ) : Nat.clog 2 w ≤ w := by
  apply Nat.clog_le_of_le_pow
  exact (Nat.lt_two_pow_self).le

/-- The bits of a code of grade `ρ` (direct from the format). -/
lemma bits_le (w : ℕ) (hw : 1 ≤ w) (κ : Codes.Code) (h : κ ∈ codeSet w) :
    κ.bits w ≤ 2 * κ.ρ + 3 * Codes.lamW w + 1 ∧ κ.bits w ≤ 6 * w := by
  obtain ⟨h1, h2, h3⟩ := mem_codeSet h
  have hlen : κ.summand.length = κ.sumLen w := by
    unfold Codes.codesOf at h3
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image] at h3
    obtain ⟨b, _, s, hs, hκ⟩ := h3
    rw [← hκ]
    unfold Codes.words at hs
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hs
    obtain ⟨f, rfl⟩ := hs
    simp only [List.length_ofFn]
    unfold Codes.Code.sumLen Codes.Code.rho'
    rfl
  have hc := clog_succ_le w hw
  have hlam : Codes.lamW w ≤ w := by
    unfold Codes.lamW
    apply Nat.clog_le_of_le_pow
    obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
    have := Nat.lt_two_pow_self (n := v)
    rw [pow_succ]; omega
  unfold Codes.Code.bits
  rw [hlen]
  unfold Codes.Code.sumLen
  have := rho'_le κ
  split_ifs with hr
  · constructor <;> omega
  · constructor <;> omega

/-! ### The case sum -/

lemma swap_out {α β γ M : Type*} [AddCommMonoid M] (A : Finset α) (B : Finset β) (G : Finset γ)
    (f : α → β → γ → M) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ G, f a b c = ∑ c ∈ G, ∑ a ∈ A, ∑ b ∈ B, f a b c := by
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]; exact Finset.sum_comm

section Case

variable {x : RedInput} {C : ℕ} (ν : NamingFn x C (wν x)) (F : ℕ) (A : (Fin (k x) → Bool) → ℕ)

lemma caseSum_eq (hE : ∀ (𝔣 : Fields x C) T (cs : CodesFor x T), IsFixedTerm 𝔣 F T cs →
      (caseOf cs).2 ≤ E1 x C) :
    caseSum (C := C) x F ν A = ∑ 𝔣 : Fields x C, ∑ T ∈ STC x, ∑ cs : CodesFor x T,
      if IsFixedTerm 𝔣 F T cs ∧ ValidTerm 𝔣 ν T cs then coefOf cs * (A (aU 𝔣) : ℚ) else 0 := by
  unfold caseSum Ncount
  push_cast
  simp only [Finset.mul_sum]
  rw [swap_out]
  refine Finset.sum_congr rfl fun 𝔣 _ => ?_
  rw [swap_out]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [swap_out]
  refine Finset.sum_congr rfl fun cs _ => ?_
  by_cases hP : IsFixedTerm 𝔣 F T cs ∧ ValidTerm 𝔣 ν T cs
  · rw [if_pos hP]
    set c := caseOf cs with hc
    have hcE := hE 𝔣 T cs hP.1
    rw [Finset.sum_eq_single_of_mem c.1 (Finset.mem_univ _)]
    · rw [Finset.sum_eq_single_of_mem c.2 (by simp; omega)]
      · rw [if_pos ⟨hP.1, hP.2, rfl⟩, coefOf_eq, ← hc]
      · intro E _ hE'
        rw [if_neg (fun h => hE' (by rw [h.2.2])), mul_zero]
    · intro s _ hs
      refine Finset.sum_eq_zero fun E _ => ?_
      rw [if_neg (fun h => hs (by rw [h.2.2])), mul_zero]
  · rw [if_neg hP]
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun E _ => ?_
    rw [if_neg (fun h => hP ⟨h.1, h.2.1⟩), mul_zero]

lemma trunc_eq (hT : PaperII.Batch6.EncTruncCodesM) {B : ℕ} (hx : x.Hyp B C) :
    Truncation.trunc (Ssum ν F A) (R1 x C) = ∑ 𝔣 : Fields x C, ∑ T ∈ STC x, ∑ cs : CodesFor x T,
      if IsFixedTerm 𝔣 F T cs ∧ ValidTerm 𝔣 ν T cs
      then coefOf cs * (A (aU 𝔣) : ℚ) else 0 := by
  unfold Truncation.trunc Ssum
  rw [List.map_map, Finset.sum_map_toList, Finset.sum_product]
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (FS x C))]
  · refine Finset.sum_congr rfl fun 𝔣 h𝔣 => Finset.sum_congr rfl fun T hTm => ?_
    simp only [FS, Finset.mem_filter, Finset.mem_univ, true_and] at h𝔣
    simp only [Function.comp]
    rw [trunc_trm ν F A hT (R1 x C) 𝔣 T, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun cs _ => ?_
    have hiff : (IsFixedTerm 𝔣 F T cs ∧ ValidTerm 𝔣 ν T cs) ↔
        ((PinCons 𝔣 T ∧ Fcount 𝔣 T = F ∧ ∑ e, (cs e).1.ρ ≤ R1 x C) ∧
          (varpi 𝔣 = 1 ∧ AllChecks ν 𝔣 T cs)) := by
      unfold IsFixedTerm ValidTerm AllChecks; simp [h𝔣.1, h𝔣.2, hTm]
    rw [if_congr hiff rfl rfl]
    unfold cT
    rcases varpi01 hx 𝔣 with h | h <;> rw [h] <;> by_cases h1 : PinCons 𝔣 T <;>
      by_cases h2 : Fcount 𝔣 T = F <;> by_cases h3 : ∑ e, (cs e).1.ρ ≤ R1 x C <;>
      by_cases h4 : AllChecks ν 𝔣 T cs <;> simp [h1, h2, h3, h4] <;> ring
  · intro 𝔣 _ h𝔣
    simp only [FS, Finset.mem_filter, Finset.mem_univ, true_and] at h𝔣
    refine Finset.sum_eq_zero fun T _ => Finset.sum_eq_zero fun cs _ => ?_
    rw [if_neg]
    rintro ⟨⟨h1, h2, _⟩, _⟩
    exact h𝔣 ⟨h1, h2⟩

lemma card_cs_le (hT : PaperII.Batch6.EncTruncCodesM) (T : Finset (Fin (M1 x))) :
    ((Finset.univ : Finset (CodesFor x T)).filter (fun cs => ∑ e, (cs e).1.ρ ≤ R1 x C)).card ≤
      2 ^ (3 * R1 x C + M1 x * (2 * lν x + 1)) := by
  set m := Fintype.card {e // e ∉ T}
  let E : Fin m → Truncation.EqTest := fun _ => ⟨wν x, wν_pos x, fun _ => false, fun _ => false⟩
  have h := (hT.2 m E (R1 x C)).2.1
  have hcs := code_sum (M := ℕ) x (R1 x C) (gT T) (fun _ => 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hcs
  rw [Finset.card_eq_sum_ones, Finset.sum_const, smul_eq_mul, mul_one, ← hcs]
  refine h.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  simp only [E, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have : m ≤ M1 x := (Fintype.card_subtype_le _).trans (by simp)
  unfold lν
  nlinarith

lemma Ncount_le (hT : PaperII.Batch6.EncTruncCodesM) (hA : ∀ b, A b < 2 ^ x.μ') (s : Bool) (E : ℕ) :
    Ncount (C := C) x F s E ν A ≤ ((FS x C).card * (STC x).card) *
      2 ^ (3 * R1 x C + M1 x * (2 * lν x + 1)) * (2 ^ x.μ' - 1) := by
  unfold Ncount
  rw [← Finset.sum_subset (Finset.subset_univ (FS x C))]
  · have : ∀ 𝔣 ∈ FS x C, ∀ T ∈ STC x, (∑ cs : CodesFor x T,
        if IsFixedTerm 𝔣 F T cs ∧ ValidTerm 𝔣 ν T cs ∧ caseOf cs = (s, E) then A (aU 𝔣) else 0) ≤
        2 ^ (3 * R1 x C + M1 x * (2 * lν x + 1)) * (2 ^ x.μ' - 1) := by
      intro 𝔣 _ T _
      calc (∑ cs : CodesFor x T,
          if IsFixedTerm 𝔣 F T cs ∧ ValidTerm 𝔣 ν T cs ∧ caseOf cs = (s, E) then A (aU 𝔣) else 0)
          ≤ ∑ cs ∈ (Finset.univ : Finset (CodesFor x T)).filter
              (fun cs => ∑ e, (cs e).1.ρ ≤ R1 x C), (2 ^ x.μ' - 1) := by
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum fun cs _ => ?_
            split_ifs with h1 h2
            · have := hA (aU 𝔣); omega
            · exact absurd h1.1.2.2.2.2.2 h2
            · exact Nat.zero_le _
            · exact le_rfl
        _ ≤ _ := by
            rw [Finset.sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right _ (card_cs_le hT T)
    calc _ ≤ ∑ 𝔣 ∈ FS x C, ∑ T ∈ STC x, 2 ^ (3 * R1 x C + M1 x * (2 * lν x + 1)) *
          (2 ^ x.μ' - 1) := Finset.sum_le_sum fun 𝔣 h𝔣 => Finset.sum_le_sum fun T hT =>
            this 𝔣 h𝔣 T hT
      _ = _ := by simp only [Finset.sum_const, smul_eq_mul]; ring
  · intro 𝔣 _ h𝔣
    simp only [FS, Finset.mem_filter, Finset.mem_univ, true_and] at h𝔣
    refine Finset.sum_eq_zero fun T _ => Finset.sum_eq_zero fun cs _ => ?_
    rw [if_neg]
    rintro ⟨⟨h1, h2, _⟩, _⟩
    exact h𝔣 ⟨h1, h2⟩

end Case

lemma logb3_ge : (3 : ℝ) / 2 ≤ Real.logb 2 3 := by
  have h9 : Real.logb 2 9 = 2 * Real.logb 2 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.logb_pow]; push_cast; ring
  have : (3 : ℝ) ≤ Real.logb 2 9 := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]; norm_num
  linarith

lemma M1_le_ceil (x : RedInput) : M1 x ≤ ⌈(nV x : ℝ) * Real.logb 2 3⌉₊ := by
  have h := logb3_ge
  have e1 : 2 * M1 x ≤ 3 * nV x := by rw [M1_eq, nV_eq]; omega
  have e2 : (2 * M1 x : ℝ) ≤ 3 * nV x := by exact_mod_cast e1
  have h0 : (0 : ℝ) ≤ nV x := Nat.cast_nonneg _
  have h' : (M1 x : ℝ) ≤ (nV x : ℝ) * Real.logb 2 3 := by nlinarith
  exact_mod_cast h'.trans (Nat.le_ceil _)

lemma card_STC (x : RedInput) : (STC x).card ≤ 2 ^ M1 x := by
  refine (Finset.card_le_univ _).trans ?_
  simp

lemma card_FS (x : RedInput) (C : ℕ) : (FS x C).card ≤ 2 ^ Nat.clog 2 (Φ x C) := by
  refine ((Finset.card_le_univ _).trans ?_).trans (Nat.le_pow_clog (by norm_num) _)
  rw [card_fields]

end PaperII.Batch7.Proofs

namespace PaperII.Batch7.Proofs

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF

open Classical

/-- **enc:rounding-fixed**, assuming `enc:trunc-codes` (`Batch6.EncTruncCodesM`, batch 6, not yet
proved here). -/
theorem encRoundingFixedM : PF.EncRoundingFixedM := by
  have hT : PaperII.Batch6.EncTruncCodesM := PaperII.Batch6.TruncCodesProof.encTruncCodesM
  intro B C x hx ν hν F A hA
  -- exponent bound of fixed terms
  have hcard : ∀ T : Finset (Fin (M1 x)), Fintype.card {e // e ∉ T} ≤ M1 x :=
    fun T => (Fintype.card_subtype_le _).trans (by simp)
  have hE1 : ∀ (𝔣 : Fields x C) T (cs : CodesFor x T), IsFixedTerm 𝔣 F T cs →
      (caseOf cs).2 ≤ E1 x C := by
    intro 𝔣 T cs h
    have h1 : (caseOf cs).2 ≤ ∑ e, ((cs e).1.ρ + lν x) := by
      show ∑ e, cexp (wν x) (cs e).1 ≤ _
      exact Finset.sum_le_sum fun e _ => cexp_le _ _
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
    have h2 := h.2.2.2.2.2
    have h3 := Nat.mul_le_mul_right (lν x) (hcard T)
    unfold E1; omega
  -- the sum of equality tests
  set S := Ssum ν F A
  have hval : Truncation.value S = SF (C := C) x F A := by
    rw [value_Ssum]
    unfold SF
    refine Finset.sum_congr rfl fun 𝔣 _ => Finset.sum_congr rfl fun T hTm => ?_
    have hk := (encKruskalM x C 𝔣 _ ν (hν 𝔣)).2.1 T hTm
    have : (∀ e ∉ T, TreeTest 𝔣 ν T e) ↔ T = Tstar 𝔣 := hk
    rw [if_congr this rfl rfl]
    unfold cT; ring
  have hnorm : Truncation.norm1 S ≤ 2 ^ H' x C := by
    refine (norm_Ssum_le ν F A B hx.1 hA).trans ?_
    have h1 := card_FS x C
    have h2 := (card_STC x).trans (Nat.pow_le_pow_right (by norm_num) (M1_le_ceil x))
    have : ((FS x C).card * (STC x).card : ℕ) ≤ 2 ^ (H0 x C) := by
      unfold H0; rw [pow_add]; exact Nat.mul_le_mul h1 h2
    have : (((FS x C).card * (STC x).card : ℕ) : ℚ) ≤ 2 ^ (H0 x C) := by exact_mod_cast this
    unfold H'; rw [pow_add]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hlen : ∀ t ∈ S, t.tests.length ≤ M1 x := by
    intro t ht
    simp only [S, Ssum, List.mem_map, Finset.mem_toList] at ht
    obtain ⟨p, _, rfl⟩ := ht
    exact len_tl ν p.1 p.2
  have htr := (hT.1 (H' x C) (M1 x) S hnorm hlen).1
  have hR : 2 * (H' x C + 4 * M1 x + 4) = R1 x C := rfl
  rw [hR, hval, trunc_eq ν F A hT hx.1, ← caseSum_eq ν F A hE1] at htr
  -- S_F is an integer
  have hint : ∃ z : ℤ, SF (C := C) x F A = z := by
    refine ⟨∑ 𝔣 ∈ FS x C, ∑ T ∈ STC x, if T = Tstar 𝔣 ∧ PinCons 𝔣 T ∧ Fcount 𝔣 T = F ∧
      varpi 𝔣 = 1 then (A (aU 𝔣) : ℤ) else 0, ?_⟩
    unfold SF
    push_cast
    refine Finset.sum_congr rfl fun 𝔣 _ => Finset.sum_congr rfl fun T _ => ?_
    rcases varpi01 hx.1 𝔣 with h | h
    · rw [h]; simp
    · rw [h]
      by_cases h0 : T = Tstar 𝔣
      · subst h0
        by_cases h1 : PinCons 𝔣 (Tstar 𝔣) <;> by_cases h2 : Fcount 𝔣 (Tstar 𝔣) = F <;>
          simp [h1, h2]
      · simp [h0]
  refine ⟨htr, ?_, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hint
    rw [hz] at htr ⊢
    unfold rnd
    congr 1
    symm
    rw [Int.floor_eq_iff]
    rw [abs_le] at htr
    push_cast
    constructor <;> linarith [htr.1, htr.2]
  · intro 𝔣 T cs h
    refine ⟨coefOf_eq cs, hE1 𝔣 T cs h, ?_, fun e => (bits_le _ (wν_pos x) _ (cs e).2).2⟩
    have h1 : ∑ e, (cs e).1.bits (wν x) ≤ ∑ e, (2 * (cs e).1.ρ + (3 * lν x + 1)) :=
      Finset.sum_le_sum fun e _ => by
        have := (bits_le _ (wν_pos x) _ (cs e).2).1; unfold lν; omega
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      smul_eq_mul] at h1
    have h2 := h.2.2.2.2.2
    have h3 := Nat.mul_le_mul_right (3 * lν x + 1) (hcard T)
    omega
  · intro s E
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

end PaperII.Batch7.Proofs

#print axioms PaperII.Batch7.Proofs.encRoundingFixedM
