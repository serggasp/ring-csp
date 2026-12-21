module

public import RingCSP.UnifSeg.SegBits
public import RingCSP.UnifSeg.SegLabels
public import RingCSP.Unif.PcUDefs

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg RingCSP.Unif

variable (st : STab) {c₀ DP : ℕ}

/-! ### Helpers -/

private lemma SegProps_lprod {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).prod = ∏ t ∈ Finset.range n, f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]; simp

private lemma SegProps_lsum (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ t ∈ Finset.range n, f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

private lemma SegProps_phi_nonneg {lam : ℝ} (h : 0 ≤ lam) : 0 ≤ phi lam := by
  unfold phi
  exact mul_nonneg (Real.sqrt_nonneg _) (Real.logb_nonneg (by norm_num) (by linarith))

private lemma SegProps_phi_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : phi a ≤ phi b := by
  unfold phi
  have hsq : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  have hlog : Real.logb 2 (a + 2) ≤ Real.logb 2 (b + 2) :=
    (Real.logb_le_logb (by norm_num) (by linarith) (by linarith)).mpr (by linarith)
  exact mul_le_mul hsq hlog (Real.logb_nonneg (by norm_num) (by linarith))
    (Real.sqrt_nonneg b)

/-- The pieces properties of a table `T` at width `w`. -/
private abbrev SegProps_PP (c₀ DP w : ℕ) (T : PTab) : Prop :=
  PiecesProps c₀ DP w T.N T.Af T.crf T.ccf T.frf T.hrf T.fcf T.hcf

private lemma SegProps_tab
    (hM : SegProps_PP c₀ DP st.mu st.tM) (hL : SegProps_PP c₀ DP (st.w (st.ns - 1)) st.tL)
    {t : ℕ} (ht : t < st.ns) : SegProps_PP c₀ DP (st.w t) (st.tabAt t) := by
  unfold STab.tabAt
  split_ifs with h
  · rw [STab.w, segW_of_lt h]; exact hM
  · have : t = st.ns - 1 := by omega
    subst this; exact hL

private lemma SegProps_gsum {w : ℕ} {T : PTab} (h : SegProps_PP c₀ DP w T) {B : ℕ} (hB : T.N ≤ B)
    {x y u v : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w) (hu : u < 2 ^ w) (hv : v < 2 ^ w) :
    ∑ θ ∈ Finset.range B, gA T θ x y u v = if x = v ∧ y = u then 1 else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hB
  rw [Finset.sum_range_add, ← h.sum_eq x y u v hx hy hu hv]
  have h2 : ∑ i ∈ Finset.range k, gA T (T.N + i) x y u v = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [gA]
  rw [h2, add_zero]
  exact Finset.sum_congr rfl fun θ hθ => by simp [gA, Finset.mem_range.mp hθ]

private lemma SegProps_grow {w : ℕ} {T : PTab} (h : SegProps_PP c₀ DP w T) (θ : ℕ)
    {x y u v : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w) (hu : u < 2 ^ w) (hv : v < 2 ^ w) :
    gA T θ x y u v = ∑ ℓ ∈ Finset.range (2 ^ gCr T θ), gFr T θ x y ℓ * gHr T θ u v ℓ := by
  by_cases hθ : θ < T.N
  · simp only [gA, gCr, gFr, gHr, hθ, ↓reduceIte]
    exact h.row_eq θ hθ x y u v hx hy hu hv
  · simp [gA, gCr, gFr, gHr, hθ]

private lemma SegProps_gcol {w : ℕ} {T : PTab} (h : SegProps_PP c₀ DP w T) (θ : ℕ)
    {x y u v : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w) (hu : u < 2 ^ w) (hv : v < 2 ^ w) :
    gA T θ x y u v = ∑ ℓ ∈ Finset.range (2 ^ gCc T θ), gFc T θ x u ℓ * gHc T θ y v ℓ := by
  by_cases hθ : θ < T.N
  · simp only [gA, gCc, gFc, gHc, hθ, ↓reduceIte]
    exact h.col_eq θ hθ x y u v hx hy hu hv
  · simp [gA, gCc, gFc, gHc, hθ]

private lemma SegProps_gc {w : ℕ} {T : PTab} (h : SegProps_PP c₀ DP w T) (θ : ℕ) :
    ((gCr T θ + gCc T θ : ℕ) : ℝ) ≤ 2 * Real.sqrt 2 * w + DP * phi w := by
  by_cases hθ : θ < T.N
  · simp only [gCr, gCc, hθ, ↓reduceIte]
    exact h.c_le θ hθ
  · simp only [gCr, gCc, hθ, ↓reduceIte]
    have := SegProps_phi_nonneg (Nat.cast_nonneg (α := ℝ) w)
    push_cast
    positivity

/-- Bounds of the guarded readers by `2^{2^{c₀ m}}` for `w ≤ m`. -/
private lemma SegProps_gbd {w m : ℕ} {T : PTab} (h : SegProps_PP c₀ DP w T) (hwm : w ≤ m) (θ : ℕ) :
    (∀ x y u v, |gA T θ x y u v| ≤ 2 ^ (2 ^ (c₀ * m))) ∧
    (∀ a b ℓ, |gFr T θ a b ℓ| ≤ 2 ^ (2 ^ (c₀ * m))) ∧
    (∀ a b ℓ, |gHr T θ a b ℓ| ≤ 2 ^ (2 ^ (c₀ * m))) ∧
    (∀ a b ℓ, |gFc T θ a b ℓ| ≤ 2 ^ (2 ^ (c₀ * m))) ∧
    (∀ a b ℓ, |gHc T θ a b ℓ| ≤ 2 ^ (2 ^ (c₀ * m))) := by
  have hmono : (2 : ℤ) ^ (2 ^ (c₀ * w)) ≤ 2 ^ (2 ^ (c₀ * m)) :=
    pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hwm))
  have hpos : (0 : ℤ) ≤ 2 ^ (2 ^ (c₀ * m)) := by positivity
  by_cases hθ : θ < T.N
  · simp only [gA, gFr, gHr, gFc, gHc, hθ, ↓reduceIte]
    exact ⟨fun x y u v => (h.A_bd θ hθ x y u v).trans hmono,
      fun a b ℓ => (h.fr_bd θ hθ a b ℓ).trans hmono, fun a b ℓ => (h.hr_bd θ hθ a b ℓ).trans hmono,
      fun a b ℓ => (h.fc_bd θ hθ a b ℓ).trans hmono, fun a b ℓ => (h.hc_bd θ hθ a b ℓ).trans hmono⟩
  · simp only [gA, gFr, gHr, gFc, gHc, hθ, ↓reduceIte, abs_zero]
    exact ⟨fun _ _ _ _ => hpos, fun _ _ _ => hpos, fun _ _ _ => hpos, fun _ _ _ => hpos,
      fun _ _ _ => hpos⟩

/-- A product of `n` factors bounded by `B` is bounded by `B^n`. -/
private lemma SegProps_prod_bd (n : ℕ) (f : ℕ → ℤ) (B : ℤ) (hf : ∀ t < n, |f t| ≤ B) :
    |((List.range n).map f).prod| ≤ B ^ n := by
  rw [SegProps_lprod, Finset.abs_prod]
  calc ∏ t ∈ Finset.range n, |f t| ≤ ∏ _t ∈ Finset.range n, B :=
        Finset.prod_le_prod₀ (fun t _ => abs_nonneg _) fun t ht => hf t (Finset.mem_range.mp ht)
    _ = B ^ n := by simp

private lemma SegProps_NBle (hmu : 1 ≤ st.mu) (hml : st.mu ≤ st.lam)
    (hM : SegProps_PP c₀ DP st.mu st.tM) (hL : SegProps_PP c₀ DP (st.w (st.ns - 1)) st.tL) :
    st.NB ≤ (2 * st.mu) ^ c₀ := by
  have h1 := hM.n_le
  have h2 : st.tL.N ≤ (2 * st.mu) ^ c₀ :=
    hL.n_le.trans (Nat.pow_le_pow_left (by have := segW_le hmu hml (st.ns - 1); unfold STab.w; omega) _)
  unfold STab.NB; omega

private lemma SegProps_pow (hlam : 1 ≤ st.lam) (hmu : 1 ≤ st.mu) (hml : st.mu ≤ st.lam) :
    ((2 : ℤ) ^ (2 ^ (c₀ * st.mu))) ^ st.ns ≤ 2 ^ (2 ^ ((c₀ + 1) * st.lam)) := by
  rw [← pow_mul]
  refine pow_le_pow_right₀ (by norm_num) ?_
  have hs : st.ns ≤ st.lam := by
    have := nSeg_le (lam := st.lam) hmu; unfold STab.ns; omega
  have hl : st.lam < 2 ^ st.lam := Nat.lt_two_pow_self
  have hc : 2 ^ (c₀ * st.mu) ≤ 2 ^ (c₀ * st.lam) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hml)
  calc 2 ^ (c₀ * st.mu) * st.ns ≤ 2 ^ (c₀ * st.lam) * 2 ^ st.lam :=
        Nat.mul_le_mul hc (hs.trans hl.le)
    _ = 2 ^ ((c₀ + 1) * st.lam) := by rw [← pow_add]; ring_nf

private lemma SegProps_val (hlam : 1 ≤ st.lam) (hmu : 1 ≤ st.mu) (hml : st.mu ≤ st.lam)
    (hM : SegProps_PP c₀ DP st.mu st.tM) (hL : SegProps_PP c₀ DP (st.w (st.ns - 1)) st.tL) :
    (∀ θ x y u v, |st.AC θ x y u v| ≤ 2 ^ (2 ^ ((c₀ + 1) * st.lam))) ∧
    (∀ θ a b ℓ, |st.FrC θ a b ℓ| ≤ 2 ^ (2 ^ ((c₀ + 1) * st.lam))) ∧
    (∀ θ a b ℓ, |st.HrC θ a b ℓ| ≤ 2 ^ (2 ^ ((c₀ + 1) * st.lam))) ∧
    (∀ θ a b ℓ, |st.FcC θ a b ℓ| ≤ 2 ^ (2 ^ ((c₀ + 1) * st.lam))) ∧
    (∀ θ a b ℓ, |st.HcC θ a b ℓ| ≤ 2 ^ (2 ^ ((c₀ + 1) * st.lam))) := by
  have hP := fun {t} (ht : t < st.ns) => SegProps_tab st hM hL ht
  have hw : ∀ t, st.w t ≤ st.mu := fun t => segW_le hmu hml t
  have hp := SegProps_pow st (c₀ := c₀) hlam hmu hml
  refine ⟨fun θ x y u v => ?_, fun θ a b ℓ => ?_, fun θ a b ℓ => ?_, fun θ a b ℓ => ?_,
    fun θ a b ℓ => ?_⟩
  · exact (SegProps_prod_bd _ _ _ fun t ht => (SegProps_gbd (hP ht) (hw t) _).1 _ _ _ _).trans hp
  · exact (SegProps_prod_bd _ _ _ fun t ht => (SegProps_gbd (hP ht) (hw t) _).2.1 _ _ _).trans hp
  · exact (SegProps_prod_bd _ _ _ fun t ht => (SegProps_gbd (hP ht) (hw t) _).2.2.1 _ _ _).trans hp
  · exact (SegProps_prod_bd _ _ _ fun t ht =>
      (SegProps_gbd (hP ht) (hw t) _).2.2.2.1 _ _ _).trans hp
  · exact (SegProps_prod_bd _ _ _ fun t ht =>
      (SegProps_gbd (hP ht) (hw t) _).2.2.2.2 _ _ _).trans hp

/-- **G03.** The composite pieces of segment tables satisfy `lem:pieces` at the frame width `λ`
(weak rank form; the paper form is `segC_le`). -/
theorem segProps (hlam : 1 ≤ st.lam) (hmu : 1 ≤ st.mu) (hml : st.mu ≤ st.lam)
    (hM : PiecesProps c₀ DP st.mu st.tM.N st.tM.Af st.tM.crf st.tM.ccf st.tM.frf st.tM.hrf
      st.tM.fcf st.tM.hcf)
    (hL : PiecesProps c₀ DP (st.w (st.ns - 1)) st.tL.N st.tL.Af st.tL.crf st.tL.ccf st.tL.frf
      st.tL.hrf st.tL.fcf st.tL.hcf) :
    PiecesProps ((c₀ + 1) * st.ns) (DP * st.ns) st.lam st.NC st.AC st.crC st.ccC st.FrC st.HrC
      st.FcC st.HcC := by
  have hP := fun {t} (ht : t < st.ns) => SegProps_tab st hM hL ht
  have hNB : 1 ≤ st.NB := le_max_of_le_left hM.one_le_n
  have hNt : ∀ t, (st.tabAt t).N ≤ st.NB := fun t => by
    unfold STab.tabAt STab.NB; split_ifs <;> omega
  have hsb : ∀ a t, st.sb a t < 2 ^ st.w t := fun a t => segBits_lt a t
  have hs1 : 1 ≤ st.ns := nSeg_pos _ _
  obtain ⟨hvA, hvFr, hvHr, hvFc, hvHc⟩ := SegProps_val st hlam hmu hml hM hL
  have hmono : (2 : ℤ) ^ (2 ^ ((c₀ + 1) * st.lam)) ≤ 2 ^ (2 ^ ((c₀ + 1) * st.ns * st.lam)) :=
    pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num)
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hs1)))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun θ _ x y u v => (hvA θ x y u v).trans hmono,
    fun θ _ a b ℓ => (hvFr θ a b ℓ).trans hmono, fun θ _ a b ℓ => (hvHr θ a b ℓ).trans hmono,
    fun θ _ a b ℓ => (hvFc θ a b ℓ).trans hmono, fun θ _ a b ℓ => (hvHc θ a b ℓ).trans hmono⟩
  · exact Nat.one_le_pow _ _ hNB
  · have h1 := SegProps_NBle st hmu hml hM hL
    have h2 : (2 * st.mu) ^ c₀ ≤ (2 * st.lam) ^ (c₀ + 1) :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    unfold STab.NC
    rw [mul_comm (c₀ + 1), pow_mul']
    exact Nat.pow_le_pow_left (h1.trans h2) _
  · intro x y u v hx hy hu hv
    simp only [STab.NC, STab.AC, SegProps_lprod, STab.dig]
    rw [sum_pow_digits st.ns st.NB (fun t θ' =>
      gA (st.tabAt t) θ' (st.sb x t) (st.sb y t) (st.sb u t) (st.sb v t))]
    rw [Finset.prod_congr rfl fun t ht => SegProps_gsum (hP (Finset.mem_range.mp ht)) (hNt t)
      (hsb x t) (hsb y t) (hsb u t) (hsb v t)]
    rw [Finset.prod_boole]
    have : (∀ t ∈ Finset.range st.ns, st.sb x t = st.sb v t ∧ st.sb y t = st.sb u t) ↔
        (x = v ∧ y = u) := by
      rw [segBits_inj hmu hml hx hv, segBits_inj hmu hml hy hu]
      simp only [Finset.mem_range, STab.sb, STab.ns]
      constructor
      · intro h; exact ⟨fun t ht => (h t ht).1, fun t ht => (h t ht).2⟩
      · intro h t ht; exact ⟨h.1 t ht, h.2 t ht⟩
    simp only [this]
  · intro θ _
    have hs : ∀ t ∈ Finset.range st.ns,
        ((gCr (st.tabAt t) (st.dig θ t) + gCc (st.tabAt t) (st.dig θ t) : ℕ) : ℝ) ≤
          2 * Real.sqrt 2 * (st.w t : ℝ) + DP * phi st.lam := by
      intro t ht
      have ht' := Finset.mem_range.mp ht
      refine (SegProps_gc (hP ht') _).trans ?_
      have h1 : (1 : ℝ) ≤ st.w t := by exact_mod_cast segW_pos hlam hmu hml ht'
      have h2 : (st.w t : ℝ) ≤ st.lam := by exact_mod_cast (segW_le hmu hml t).trans hml
      have := SegProps_phi_mono h1 h2
      nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) DP)]
    have hsum := Finset.sum_le_sum hs
    have hw' : ∑ t ∈ Finset.range st.ns, ((st.w t : ℕ) : ℝ) = st.lam := by
      have := sum_segW hmu hml; exact_mod_cast this
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw', Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hsum
    have e : ((st.crC θ + st.ccC θ : ℕ) : ℝ) = ∑ t ∈ Finset.range st.ns,
        ((gCr (st.tabAt t) (st.dig θ t) + gCc (st.tabAt t) (st.dig θ t) : ℕ) : ℝ) := by
      simp only [STab.crC, STab.ccC, STab.offC, SegProps_lsum]
      rw [← Nat.cast_sum, Finset.sum_add_distrib]
    rw [e, Nat.cast_mul]; linarith
  · intro θ _ x y u v hx hy hu hv
    simp only [STab.AC, STab.FrC, STab.HrC, STab.facC, STab.labAt, STab.crC, STab.offC,
      SegProps_lprod, SegProps_lsum]
    rw [Finset.prod_congr rfl fun t ht => SegProps_grow (hP (Finset.mem_range.mp ht)) (st.dig θ t)
      (hsb x t) (hsb y t) (hsb u t) (hsb v t)]
    rw [prod_sum_bitsAt st.ns (fun t => gCr (st.tabAt t) (st.dig θ t)) (fun t ℓ =>
      gFr (st.tabAt t) (st.dig θ t) (st.sb x t) (st.sb y t) ℓ *
        gHr (st.tabAt t) (st.dig θ t) (st.sb u t) (st.sb v t) ℓ)]
    exact Finset.sum_congr rfl fun ℓ _ => Finset.prod_mul_distrib
  · intro θ _ x y u v hx hy hu hv
    simp only [STab.AC, STab.FcC, STab.HcC, STab.facC, STab.labAt, STab.ccC, STab.offC,
      SegProps_lprod, SegProps_lsum]
    rw [Finset.prod_congr rfl fun t ht => SegProps_gcol (hP (Finset.mem_range.mp ht)) (st.dig θ t)
      (hsb x t) (hsb y t) (hsb u t) (hsb v t)]
    rw [prod_sum_bitsAt st.ns (fun t => gCc (st.tabAt t) (st.dig θ t)) (fun t ℓ =>
      gFc (st.tabAt t) (st.dig θ t) (st.sb x t) (st.sb u t) ℓ *
        gHc (st.tabAt t) (st.dig θ t) (st.sb y t) (st.sb v t) ℓ)]
    exact Finset.sum_congr rfl fun ℓ _ => Finset.prod_mul_distrib

/-- Value bounds with `(c₀+1)λ` (not `(c₀+1)sλ`): a product of `s` values of `2^{c₀ w_t}` bits has
`≤ s 2^{c₀ μ} ≤ 2^{(c₀+1)λ}` bits. For every `θ` (digits beyond a table's `N` read `0`). -/
theorem segVal_bd (hlam : 1 ≤ st.lam) (hmu : 1 ≤ st.mu) (hml : st.mu ≤ st.lam)
    (hM : PiecesProps c₀ DP st.mu st.tM.N st.tM.Af st.tM.crf st.tM.ccf st.tM.frf st.tM.hrf
      st.tM.fcf st.tM.hcf)
    (hL : PiecesProps c₀ DP (st.w (st.ns - 1)) st.tL.N st.tL.Af st.tL.crf st.tL.ccf st.tL.frf
      st.tL.hrf st.tL.fcf st.tL.hcf) :
    (∀ θ x y u v, |st.AC θ x y u v| ≤ 2 ^ (2 ^ ((c₀ + 1) * st.lam))) ∧
    (∀ θ a b ℓ, |st.FrC θ a b ℓ| ≤ 2 ^ (2 ^ ((c₀ + 1) * st.lam))) ∧
    (∀ θ a b ℓ, |st.HrC θ a b ℓ| ≤ 2 ^ (2 ^ ((c₀ + 1) * st.lam))) ∧
    (∀ θ a b ℓ, |st.FcC θ a b ℓ| ≤ 2 ^ (2 ^ ((c₀ + 1) * st.lam))) ∧
    (∀ θ a b ℓ, |st.HcC θ a b ℓ| ≤ 2 ^ (2 ^ ((c₀ + 1) * st.lam))) := by
  exact SegProps_val st hlam hmu hml hM hL

theorem NB_pos (hM : 1 ≤ st.tM.N) : 1 ≤ st.NB := by
  exact le_max_of_le_left hM

theorem NB_le (hmu : 1 ≤ st.mu) (hml : st.mu ≤ st.lam)
    (hM : PiecesProps c₀ DP st.mu st.tM.N st.tM.Af st.tM.crf st.tM.ccf st.tM.frf st.tM.hrf
      st.tM.fcf st.tM.hcf)
    (hL : PiecesProps c₀ DP (st.w (st.ns - 1)) st.tL.N st.tL.Af st.tL.crf st.tL.ccf st.tL.frf
      st.tL.hrf st.tL.fcf st.tL.hcf) :
    st.NB ≤ (2 * st.mu) ^ c₀ := by
  exact SegProps_NBle st hmu hml hM hL

end RingCSP.UnifSeg
