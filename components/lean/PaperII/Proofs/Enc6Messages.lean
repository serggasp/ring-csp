/-
Proof of `enc:messages` (Paper II, Appendix A): `EncMessagesM`. Does not depend on `TandonHyp`.
-/
import PaperII.Spec.Batch6

namespace PaperII.Batch6.MessagesProof

open PaperII.Batch6 Loc Loc.LocalSystem

open Classical

/-! ### Words -/

lemma mem_words (k : ℕ) (l : List Bool) : l ∈ Codes.words k ↔ l.length = k := by
  unfold Codes.words
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩; simp
  · rintro rfl; exact ⟨fun i => l.get i, List.ofFn_get l⟩

lemma card_words (k : ℕ) : (Codes.words k).card = 2 ^ k := by
  unfold Codes.words
  rw [Finset.card_image_of_injective _ List.ofFn_injective]
  simp

lemma mem_wordsUpTo (m : ℕ) (l : List Bool) : l ∈ wordsUpTo m ↔ l.length ≤ m := by
  unfold wordsUpTo
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_words]
  constructor
  · rintro ⟨a, ha, rfl⟩; omega
  · intro h; exact ⟨l.length, by omega, rfl⟩

/-! ### Tuples of words of a given total length -/

/-- The tuples of words indexed by `ι` of total length `len`. -/
noncomputable def tuples (ι : Type) [Fintype ι] (len : ℕ) : Finset (ι → List Bool) :=
  (Fintype.piFinset fun _ : ι => wordsUpTo len).filter fun f => ∑ i, (f i).length = len

lemma card_tuples (ι : Type) [Fintype ι] (len : ℕ) :
    (tuples ι len).card = 2 ^ len * (Fintype.card ι + len - 1).choose len := by
  have hset : tuples ι len = ((Finset.univ : Finset ι).piAntidiag len).biUnion
      fun l => Fintype.piFinset fun i => Codes.words (l i) := by
    ext f
    simp only [tuples, Finset.mem_filter, Fintype.mem_piFinset, mem_wordsUpTo,
      Finset.mem_biUnion, Finset.mem_piAntidiag, mem_words, Finset.mem_univ, implies_true,
      and_true]
    constructor
    · rintro ⟨_, h⟩; exact ⟨fun i => (f i).length, h, fun _ => rfl⟩
    · rintro ⟨l, hl, hf⟩
      have hl' : ∑ i, (f i).length = len := by simp only [hf]; exact hl
      refine ⟨fun i => ?_, hl'⟩
      rw [← hl']
      exact Finset.single_le_sum (f := fun i => (f i).length) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
  rw [hset, Finset.card_biUnion]
  · have : ∀ l ∈ (Finset.univ : Finset ι).piAntidiag len,
        (Fintype.piFinset fun i => Codes.words (l i)).card = 2 ^ len := by
      intro l hl
      rw [Finset.mem_piAntidiag] at hl
      rw [Fintype.card_piFinset]
      simp only [card_words]
      rw [Finset.prod_pow_eq_pow_sum, hl.1]
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 1
    have h1 := Finset.card_finsuppAntidiag_nat_eq_choose (s := (Finset.univ : Finset ι)) len
    rw [Finset.card_univ] at h1
    rw [← h1]
    unfold Finset.finsuppAntidiag
    rw [Finset.card_map, Finset.card_attach]
  · intro l _ l' _ hll'
    rw [Function.onFun, Finset.disjoint_left]
    intro f hf hf'
    rw [Fintype.mem_piFinset] at hf hf'
    apply hll'
    funext i
    rw [← (mem_words _ _).mp (hf i), ← (mem_words _ _).mp (hf' i)]

/-! ### The message domain -/

/-- The graph of a tuple of words indexed by a set of links. -/
def graph {α : Type} [DecidableEq α] (S : Finset α) (f : S → List Bool) : Finset (α × List Bool) :=
  S.attach.image fun ψ => (ψ.1, f ψ)

lemma mem_graph {α : Type} [DecidableEq α] (S : Finset α) (f : S → List Bool) (e : α × List Bool) :
    e ∈ graph S f ↔ ∃ ψ : S, e = (ψ.1, f ψ) := by
  unfold graph
  simp only [Finset.mem_image, Finset.mem_attach, true_and]
  exact ⟨fun ⟨ψ, h⟩ => ⟨ψ, h.symm⟩, fun ⟨ψ, h⟩ => ⟨ψ, h.symm⟩⟩

lemma graph_inj {α : Type} [DecidableEq α] (S : Finset α) (f : S → List Bool) :
    Set.InjOn (fun ψ : S => (ψ.1, f ψ)) ↑S.attach := by
  intro a _ b _ h
  exact Subtype.ext (congrArg Prod.fst h)

lemma card_graph {α : Type} [DecidableEq α] (S : Finset α) (f : S → List Bool) :
    (graph S f).card = S.card := by
  unfold graph
  rw [Finset.card_image_of_injOn (graph_inj S f), Finset.card_attach]

lemma fst_graph {α : Type} [DecidableEq α] (S : Finset α) (f : S → List Bool) :
    (graph S f).image Prod.fst = S := by
  ext a
  simp only [Finset.mem_image, mem_graph]
  constructor
  · rintro ⟨e, ⟨ψ, rfl⟩, rfl⟩; exact ψ.2
  · intro ha; exact ⟨_, ⟨⟨a, ha⟩, rfl⟩, rfl⟩

lemma sum_graph {α : Type} [DecidableEq α] (S : Finset α) (f : S → List Bool) :
    ∑ e ∈ graph S f, e.2.length = ∑ i, (f i).length := by
  unfold graph
  rw [Finset.sum_image (fun a ha b hb h => graph_inj S f ha hb h)]
  rfl

theorem card_msgDomain {α : Type} [DecidableEq α] (P : Finset α) (cnt len : ℕ) :
    (msgDomain P cnt len).card = P.card.choose cnt * (2 ^ len * (cnt + len - 1).choose len) := by
  have : (msgDomain P cnt len).card =
      ((P.powersetCard cnt).sigma fun S => tuples (↥S) len).card := by
    symm
    apply Finset.card_bij (fun p _ => graph p.1 p.2)
    · rintro ⟨S, f⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, tuples, Finset.mem_filter,
        Fintype.mem_piFinset] at hp
      obtain ⟨⟨hSP, hSc⟩, hf, hsum⟩ := hp
      unfold msgDomain
      simp only [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, by rw [card_graph, hSc], by rw [fst_graph, hSc], by rw [sum_graph, hsum]⟩
      intro e he
      obtain ⟨ψ, rfl⟩ := (mem_graph _ _ _).mp he
      exact Finset.mem_product.mpr ⟨hSP ψ.2, hf ψ⟩
    · rintro ⟨S, f⟩ _ ⟨S', f'⟩ _ h
      simp only at h
      have hS : S = S' := by rw [← fst_graph S f, ← fst_graph S' f', h]
      subst hS
      congr 1
      funext ψ
      have : (ψ.1, f ψ) ∈ graph S f' := by rw [← h]; exact (mem_graph _ _ _).mpr ⟨ψ, rfl⟩
      obtain ⟨ψ', hψ'⟩ := (mem_graph _ _ _).mp this
      simp only [Prod.mk.injEq] at hψ'
      have : ψ' = ψ := Subtype.ext hψ'.1.symm
      subst this
      exact hψ'.2
    · intro s hs
      unfold msgDomain at hs
      simp only [Finset.mem_filter, Finset.mem_powerset] at hs
      obtain ⟨hsub, hcard, hfst, hsum⟩ := hs
      have hinj : Set.InjOn Prod.fst (s : Set (α × List Bool)) :=
        Finset.card_image_iff.mp (hfst.trans hcard.symm)
      set S := s.image Prod.fst
      have hex : ∀ ψ : S, ∃ p, (ψ.1, p) ∈ s := by
        intro ψ
        obtain ⟨e, he, h⟩ := Finset.mem_image.mp ψ.2
        exact ⟨e.2, by rw [← h]; exact he⟩
      let f : S → List Bool := fun ψ => (hex ψ).choose
      have hfs : ∀ ψ : S, (ψ.1, f ψ) ∈ s := fun ψ => (hex ψ).choose_spec
      have hg : graph S f = s := by
        ext e
        rw [mem_graph]
        constructor
        · rintro ⟨ψ, rfl⟩; exact hfs ψ
        · intro he
          have hψ : e.1 ∈ S := Finset.mem_image_of_mem _ he
          refine ⟨⟨e.1, hψ⟩, ?_⟩
          have := hinj he (hfs ⟨e.1, hψ⟩) rfl
          exact this
      refine ⟨⟨S, f⟩, ?_, hg⟩
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, tuples, Finset.mem_filter,
        Fintype.mem_piFinset]
      refine ⟨⟨fun a ha => ?_, hfst⟩, fun ψ => ?_, ?_⟩
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
        exact (Finset.mem_product.mp (hsub he)).1
      · exact (Finset.mem_product.mp (hsub (hfs ψ))).2
      · rw [← sum_graph, hg, hsum]
  rw [this, Finset.card_sigma]
  have : ∀ S ∈ P.powersetCard cnt, (tuples (↥S) len).card = 2 ^ len * (cnt + len - 1).choose len := by
    intro S hS
    rw [card_tuples, Fintype.card_coe, (Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]

/-! ### Analytic bounds -/

lemma choose_le_exp (n c : ℕ) (hc : 1 ≤ c) :
    (n.choose c : ℝ) ≤ (Real.exp 1 * n / c) ^ c := by
  have h1 : (n.choose c : ℝ) ≤ (n : ℝ) ^ c / c.factorial := Nat.choose_le_pow_div c n
  have h2 : (c : ℝ) ^ c / c.factorial ≤ Real.exp c :=
    Real.pow_div_factorial_le_exp c (by positivity) c
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hf : (0 : ℝ) < c.factorial := by exact_mod_cast Nat.factorial_pos c
  have e1 : (n : ℝ) ^ c / c.factorial = ((n : ℝ) / c) ^ c * ((c : ℝ) ^ c / c.factorial) := by
    rw [div_pow]; field_simp
  have e2 : (Real.exp 1 * n / c) ^ c = ((n : ℝ) / c) ^ c * Real.exp c := by
    rw [← Real.exp_one_pow, mul_div_assoc, mul_pow, mul_comm]
  rw [e2]
  calc (n.choose c : ℝ) ≤ _ := h1
    _ = _ := e1
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

lemma clog_le (N : ℕ) (hN : 1 ≤ N) : (Nat.clog 2 N : ℝ) ≤ Real.logb 2 N + 1 := by
  rcases Nat.eq_or_lt_of_le hN with rfl | h2
  · simp
  · have hpos : 0 < Nat.clog 2 N := Nat.clog_pos (by norm_num) h2
    have hlt := Nat.pow_pred_clog_lt_self 2 h2
    have : ((Nat.clog 2 N).pred : ℝ) ≤ Real.logb 2 N := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
      rw [Real.rpow_natCast]
      exact_mod_cast hlt.le
    have e : (Nat.clog 2 N : ℝ) = ((Nat.clog 2 N).pred : ℝ) + 1 := by
      rw [← Nat.cast_succ, Nat.succ_pred_eq_of_pos hpos]
    linarith

/-- The bound on the number of message variables of one channel. -/
lemma nvar_bound {α : Type} [DecidableEq α] (P : Finset α) (cnt len : ℕ) (h1 : 1 ≤ cnt)
    (h2 : cnt ≤ P.card) :
    (Nat.clog 2 (max 1 (msgDomain P cnt len).card) : ℝ) ≤
      cnt * Real.logb 2 (Real.exp 1 * P.card / cnt) + len +
        cnt * Real.logb 2 (Real.exp 1 * (len + cnt) / cnt) + 1 := by
  have hcard := card_msgDomain P cnt len
  have hC1 : 1 ≤ P.card.choose cnt := Nat.choose_pos h2
  have hC2 : 1 ≤ (cnt + len - 1).choose len := Nat.choose_pos (by omega)
  have hC3 : (cnt + len - 1).choose len ≤ (len + cnt).choose cnt := by
    rw [Nat.choose_symm_of_eq_add (show len + cnt = cnt + len by omega)]
    exact Nat.choose_le_choose len (by omega)
  have hNle : (msgDomain P cnt len).card ≤ P.card.choose cnt * 2 ^ len * (len + cnt).choose cnt := by
    rw [hcard, ← mul_assoc]; exact Nat.mul_le_mul_left _ hC3
  have hNpos : 1 ≤ (msgDomain P cnt len).card := by
    rw [hcard]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [max_eq_right hNpos]
  have hc : (1 : ℝ) ≤ cnt := by exact_mod_cast h1
  have hb1 := choose_le_exp P.card cnt h1
  have hb2 := choose_le_exp (len + cnt) cnt h1
  have hpos1 : (0 : ℝ) < P.card.choose cnt := by exact_mod_cast hC1
  have hpos2 : (0 : ℝ) < (len + cnt).choose cnt := by exact_mod_cast Nat.choose_pos (by omega)
  calc (Nat.clog 2 (msgDomain P cnt len).card : ℝ)
      ≤ Real.logb 2 (msgDomain P cnt len).card + 1 := clog_le _ hNpos
    _ ≤ Real.logb 2 ((P.card.choose cnt : ℝ) * 2 ^ len * ((len + cnt).choose cnt : ℝ)) + 1 := by
        gcongr
        · norm_num
        · exact_mod_cast hNle
    _ = Real.logb 2 (P.card.choose cnt : ℝ) + len + Real.logb 2 ((len + cnt).choose cnt : ℝ) + 1 := by
        rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
          Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    _ ≤ Real.logb 2 ((Real.exp 1 * P.card / cnt) ^ cnt) + len +
          Real.logb 2 ((Real.exp 1 * ((len + cnt : ℕ) : ℝ) / cnt) ^ cnt) + 1 := by
        gcongr <;> norm_num
    _ = _ := by
        rw [Real.logb_pow, Real.logb_pow]
        push_cast
        ring

/-- The log-sum inequality in the form used: `Σ c_i log(e a_i/c_i) ≤ C log(e A/C)` for
`C = Σ c_i` and `Σ a_i ≤ A`. -/
lemma logsum {ι : Type} (s : Finset ι) (hs : s.Nonempty) (c a : ι → ℝ) (hc : ∀ i ∈ s, 0 < c i)
    (ha : ∀ i ∈ s, 0 < a i) (A : ℝ) (hA : ∑ i ∈ s, a i ≤ A) :
    ∑ i ∈ s, c i * Real.logb 2 (Real.exp 1 * a i / c i) ≤
      (∑ i ∈ s, c i) * Real.logb 2 (Real.exp 1 * A / ∑ i ∈ s, c i) := by
  set C := ∑ i ∈ s, c i
  have hC : 0 < C := Finset.sum_pos hc hs
  have hSa : 0 < ∑ i ∈ s, a i := Finset.sum_pos ha hs
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hApos : 0 < A := lt_of_lt_of_le hSa hA
  have e1 : ∀ i ∈ s, c i * Real.logb 2 (Real.exp 1 * a i / c i) =
      (c i + c i * Real.log (a i / c i)) / Real.log 2 := by
    intro i hi
    have := hc i hi; have := ha i hi
    rw [Real.logb, mul_div_assoc, Real.log_mul (by positivity) (by positivity), Real.log_exp]
    ring
  have e2 : C * Real.logb 2 (Real.exp 1 * A / C) = (C + C * Real.log (A / C)) / Real.log 2 := by
    rw [Real.logb, mul_div_assoc, Real.log_mul (by positivity) (by positivity), Real.log_exp]
    ring
  rw [Finset.sum_congr rfl e1, ← Finset.sum_div, e2]
  apply div_le_div_of_nonneg_right _ hl2.le
  rw [Finset.sum_add_distrib]
  refine add_le_add le_rfl ?_
  -- Jensen
  have hJ := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := s) (w := fun i => c i / C)
    (p := fun i => a i / c i) (fun i hi => (div_pos (hc i hi) hC).le)
    (by rw [← Finset.sum_div]; exact div_self hC.ne')
    (fun i hi => div_pos (ha i hi) (hc i hi))
  simp only [smul_eq_mul] at hJ
  have e3 : ∑ i ∈ s, c i / C * (a i / c i) = (∑ i ∈ s, a i) / C := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    have := hc i hi
    field_simp
  rw [e3] at hJ
  have e4 : ∑ i ∈ s, c i / C * Real.log (a i / c i) = (∑ i ∈ s, c i * Real.log (a i / c i)) / C := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [e4, div_le_iff₀ hC] at hJ
  calc ∑ i ∈ s, c i * Real.log (a i / c i) ≤ Real.log ((∑ i ∈ s, a i) / C) * C := hJ
    _ ≤ Real.log (A / C) * C := by
        gcongr
    _ = C * Real.log (A / C) := by ring

/-! ### The statement -/

lemma partA {α : Type} [DecidableEq α] (P : Finset α) (cnt len : ℕ) :
    let Dm := msgDomain P cnt len
    (cnt = 0 → Dm.card = if len = 0 then 1 else 0) ∧
    (P.card < cnt → Dm.card = 0) ∧
    (cnt = 0 ∨ P.card < cnt → Nat.clog 2 (max 1 Dm.card) = 0) ∧
    (1 ≤ cnt → cnt ≤ P.card →
      Dm.card = P.card.choose cnt * 2 ^ len * (len + cnt - 1).choose (cnt - 1) ∧
      Dm.card ≤ P.card.choose cnt * 2 ^ len * (len + cnt).choose cnt ∧
      (Nat.clog 2 (max 1 Dm.card) : ℝ) ≤
        cnt * Real.logb 2 (Real.exp 1 * P.card / cnt) + len +
          cnt * Real.logb 2 (Real.exp 1 * (len + cnt) / cnt) + 1) := by
  intro Dm
  have hcard : Dm.card = P.card.choose cnt * (2 ^ len * (cnt + len - 1).choose len) :=
    card_msgDomain P cnt len
  have ha : cnt = 0 → Dm.card = if len = 0 then 1 else 0 := by
    rintro rfl
    rw [hcard]
    split_ifs with h
    · subst h; simp
    · rw [Nat.choose_eq_zero_of_lt (show 0 + len - 1 < len by omega)]; simp
  have hb : P.card < cnt → Dm.card = 0 := by
    intro h; rw [hcard, Nat.choose_eq_zero_of_lt h, zero_mul]
  refine ⟨ha, hb, ?_, ?_⟩
  · intro h
    have : Dm.card ≤ 1 := by
      rcases h with h | h
      · rw [ha h]; split_ifs <;> omega
      · rw [hb h]; omega
    rw [max_eq_left this, Nat.clog_one_right]
  · intro h1 h2
    have hsym : (cnt + len - 1).choose len = (len + cnt - 1).choose (cnt - 1) := by
      rw [show cnt + len - 1 = len + cnt - 1 by omega]
      exact (Nat.choose_symm_of_eq_add (show len + cnt - 1 = (cnt - 1) + len by omega)).symm
    refine ⟨by rw [hcard, hsym, mul_assoc], ?_, nvar_bound P cnt len h1 h2⟩
    have hC3 : (cnt + len - 1).choose len ≤ (len + cnt).choose cnt := by
      rw [Nat.choose_symm_of_eq_add (show len + cnt = cnt + len by omega)]
      exact Nat.choose_le_choose len (by omega)
    rw [hcard, ← mul_assoc]; exact Nat.mul_le_mul_left _ hC3

theorem encMessagesM : EncMessagesM := by
  refine ⟨fun α _ P cnt len => partA P cnt len, ?_⟩
  intro nU L o θ potθ hpot hne
  simp only
  set chans := Finset.univ.filter fun γ : L.Chan => γ.1.2.2 = θ
  -- facts per channel
  have hz : ∀ γ ∈ chans, o.cnt γ = 0 → o.len γ = 0 ∧ L.nVar o γ = 0 := by
    intro γ hγ h0
    have hγ' : γ.1.2.2 = θ := (Finset.mem_filter.mp hγ).2
    have hA := partA (L.potLinks γ) (o.cnt γ) (o.len γ)
    have hc := hA.1 h0
    have hpos := (hne γ hγ').card_pos
    unfold domain at hpos
    refine ⟨?_, ?_⟩
    · by_contra hl; rw [hc, if_neg hl] at hpos; omega
    · exact hA.2.2.1 (Or.inl h0)
  have hle : ∀ γ ∈ chans, o.cnt γ ≤ (L.potLinks γ).card := by
    intro γ hγ
    have hγ' : γ.1.2.2 = θ := (Finset.mem_filter.mp hγ).2
    by_contra h
    have := (partA (L.potLinks γ) (o.cnt γ) (o.len γ)).2.1 (by omega)
    have hpos := (hne γ hγ').card_pos
    unfold domain at hpos
    omega
  have hJ : chans.card ≤ L.J * (L.J - 1) := by
    have : chans.card ≤ (Finset.univ : Finset (Fin L.J)).offDiag.card := by
      apply Finset.card_le_card_of_injOn (fun γ => (γ.1.1, γ.1.2.1))
      · intro γ _
        simp only [Finset.coe_offDiag, Finset.coe_univ, Set.mem_offDiag, Set.mem_univ, true_and]
        exact γ.2
      · intro γ hγ γ' hγ' h
        have h1 : γ.1.2.2 = θ := (Finset.mem_filter.mp (Finset.mem_coe.mp hγ)).2
        have h2 : γ'.1.2.2 = θ := (Finset.mem_filter.mp (Finset.mem_coe.mp hγ')).2
        simp only [Prod.mk.injEq] at h
        exact Subtype.ext (Prod.ext h.1 (Prod.ext h.2 (h1.trans h2.symm)))
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at this
    rw [Nat.mul_sub_one]; exact this
  have hpotsum : ∑ γ ∈ chans, (L.potLinks γ).card ≤ potθ := by
    rw [← Finset.card_biUnion]
    · refine le_trans (Finset.card_le_card ?_) hpot
      intro ψ hψ
      simp only [Finset.mem_biUnion, potLinks, Finset.mem_filter, Finset.mem_univ, true_and] at hψ
      obtain ⟨γ, hγ, h1, h2, h3⟩ := hψ
      simp only [chans, Finset.mem_filter, Finset.mem_univ, true_and] at hγ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨h1.trans hγ, ?_⟩
      rw [h2, h3]; exact γ.2
    · intro γ _ γ' _ hne'
      rw [Function.onFun, Finset.disjoint_left]
      intro ψ h h'
      simp only [potLinks, Finset.mem_filter, Finset.mem_univ, true_and] at h h'
      apply hne'
      apply Subtype.ext
      ext
      · rw [← h.2.1, ← h'.2.1]
      · rw [← h.2.2, ← h'.2.2]
      · rw [← h.1, ← h'.1]
  set C1 := chans.filter fun γ => 1 ≤ o.cnt γ
  have hsumC1 : ∀ f : L.Chan → ℕ, (∀ γ ∈ chans, o.cnt γ = 0 → f γ = 0) →
      ∑ γ ∈ C1, f γ = ∑ γ ∈ chans, f γ := by
    intro f hf
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro γ hγ
    split_ifs with h
    · rfl
    · exact (hf γ hγ (by omega)).symm
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    apply Finset.sum_eq_zero
    intro γ hγ
    exact (hz γ hγ (Finset.sum_eq_zero_iff.mp h0 γ hγ)).2
  · intro h1
    have hC1ne : C1.Nonempty := by
      by_contra hc
      rw [Finset.not_nonempty_iff_eq_empty] at hc
      have := hsumC1 o.cnt (fun _ _ h => h)
      rw [hc, Finset.sum_empty] at this
      omega
    have hnv := hsumC1 (L.nVar o) (fun γ hγ h => (hz γ hγ h).2)
    have hlen := hsumC1 o.len (fun γ hγ h => (hz γ hγ h).1)
    have hcnt := hsumC1 o.cnt (fun _ _ h => h)
    have hpotC1 : ∑ γ ∈ C1, (L.potLinks γ).card ≤ potθ :=
      le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) hpotsum
    have hC1J : C1.card ≤ L.J * (L.J - 1) :=
      le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hJ
    rw [← hnv]
    have hper : ∀ γ ∈ C1, (L.nVar o γ : ℝ) ≤
        o.cnt γ * Real.logb 2 (Real.exp 1 * (L.potLinks γ).card / o.cnt γ) + o.len γ +
          o.cnt γ * Real.logb 2 (Real.exp 1 * (o.len γ + o.cnt γ) / o.cnt γ) + 1 := by
      intro γ hγ
      obtain ⟨hγc, h1γ⟩ := Finset.mem_filter.mp hγ
      exact nvar_bound _ _ _ h1γ (hle γ hγc)
    have hcpos : ∀ γ ∈ C1, (0 : ℝ) < o.cnt γ := by
      intro γ hγ; have := (Finset.mem_filter.mp hγ).2; exact_mod_cast this
    have hppos : ∀ γ ∈ C1, (0 : ℝ) < (L.potLinks γ).card := by
      intro γ hγ
      have := (Finset.mem_filter.mp hγ).2
      have := hle γ (Finset.mem_filter.mp hγ).1
      have : 0 < (L.potLinks γ).card := by omega
      exact_mod_cast this
    have hL1 := logsum C1 hC1ne (fun γ => (o.cnt γ : ℝ)) (fun γ => ((L.potLinks γ).card : ℝ))
      hcpos hppos potθ (by exact_mod_cast hpotC1)
    have hL2 := logsum C1 hC1ne (fun γ => (o.cnt γ : ℝ)) (fun γ => (o.len γ + o.cnt γ : ℝ))
      hcpos (fun γ hγ => by have := hcpos γ hγ; positivity)
      (∑ γ ∈ chans, o.len γ + ∑ γ ∈ chans, o.cnt γ : ℕ) (by
        rw [← hlen, ← hcnt]; push_cast; rw [Finset.sum_add_distrib])
    have hcC : ∑ γ ∈ C1, (o.cnt γ : ℝ) = ((∑ γ ∈ chans, o.cnt γ : ℕ) : ℝ) := by
      rw [← hcnt]; push_cast; rfl
    rw [hcC] at hL1 hL2
    push_cast
    calc (∑ γ ∈ C1, (L.nVar o γ : ℝ))
        ≤ ∑ γ ∈ C1, ((o.cnt γ : ℝ) * Real.logb 2 (Real.exp 1 * (L.potLinks γ).card / o.cnt γ) +
            o.len γ + o.cnt γ * Real.logb 2 (Real.exp 1 * (o.len γ + o.cnt γ) / o.cnt γ) + 1) :=
          Finset.sum_le_sum hper
      _ = ∑ γ ∈ C1, (o.cnt γ : ℝ) * Real.logb 2 (Real.exp 1 * (L.potLinks γ).card / o.cnt γ) +
            ∑ γ ∈ C1, (o.len γ : ℝ) +
            ∑ γ ∈ C1, (o.cnt γ : ℝ) * Real.logb 2 (Real.exp 1 * (o.len γ + o.cnt γ) / o.cnt γ) +
            C1.card := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp
      _ ≤ _ := by
          have hl : ∑ γ ∈ C1, (o.len γ : ℝ) = ∑ γ ∈ chans, (o.len γ : ℝ) := by
            rw [← Nat.cast_sum, hlen, Nat.cast_sum]
          have hJ' : (C1.card : ℝ) ≤ (L.J : ℝ) * ((L.J : ℝ) - 1) := by
            rcases Nat.eq_zero_or_pos L.J with hJ0 | hJ0
            · have : C1.card ≤ 0 := by rw [hJ0] at hC1J; simpa using hC1J
              have : (C1.card : ℝ) ≤ 0 := by exact_mod_cast this
              rw [hJ0]; simpa using this
            · have : ((L.J * (L.J - 1) : ℕ) : ℝ) = (L.J : ℝ) * ((L.J : ℝ) - 1) := by
                rw [Nat.cast_mul, Nat.cast_sub hJ0, Nat.cast_one]
              rw [← this]; exact_mod_cast hC1J
          rw [hl]
          push_cast at hL1 hL2
          linarith
  · calc L.J * (L.J - 1) ≤ L.J * L.J := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = L.J ^ 2 := (sq _).symm

end PaperII.Batch6.MessagesProof

#print axioms PaperII.Batch6.MessagesProof.encMessagesM
