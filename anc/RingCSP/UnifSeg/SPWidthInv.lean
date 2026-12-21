module

public import RingCSP.UnifSeg.SPDefs
public import RingCSP.UnifSeg.SPPadBound
public import RingCSP.UnifSeg.SNReach
public import RingCSP.Unif.UPNodeSize

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg RingCSP.Unif RingCSPSpecUniform Groundwork Groundwork.PolyT

/-! ### Generic helpers (copies from `Unif/UPNodeSize`) -/

private theorem SPWidthInv_pow_mono {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by norm_num) h

private theorem SPWidthInv_getL_le (z : List ℕ) (M : ℕ) (hz : ∀ x ∈ z, x ≤ M) (i : ℕ) :
    getL z i ≤ M := by
  unfold getL
  rw [List.getD_eq_getElem?_getD]
  cases h : z[i]? with
  | none => simp
  | some x => simpa using hz x (List.mem_of_getElem? h)

private theorem SPWidthInv_listOf_length (N : ℕ) (f : ℕ → ℕ) : (listOf N f).length = N := by
  simp [listOf]

private theorem SPWidthInv_cdProd_le (N : ℕ) (d : ℕ → ℕ → ℕ) (μ : ℕ → ℕ) (A B β : ℕ)
    (hd : ∀ u v, d u v ≤ 2 ^ β) : (shapeCG N d).cdProd μ A B ≤ 2 ^ (N ^ 2 * β) := by
  unfold CG.cdProd
  have h1 := List.prod_le_pow_length ((edgesOver (shapeCG N d).N μ A B).map
    fun e => (shapeCG N d).d e.1 e.2) (2 ^ β) (by
      intro x hx
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
      exact hd _ _)
  refine h1.trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by norm_num)
  have hlen : (edgesOver (shapeCG N d).N μ A B).length ≤ N ^ 2 := by
    unfold edgesOver
    refine (List.length_filter_le _ _).trans ?_
    rw [show (shapeCG N d).N = N from rfl, length_pairs]
    exact (Nat.choose_le_pow N 2).trans (by simp)
  simp only [List.length_map]
  rw [mul_comm β]
  exact Nat.mul_le_mul_right _ hlen

private theorem SPWidthInv_tbl_le (K : ℕ) (d : ℕ → ℕ → ℕ) (M : ℕ) (hd : ∀ a b, d a b ≤ M)
    (a b : ℕ) : tbl (tableOf K d) a b ≤ M := by
  have hrow : ∀ r ∈ tableOf K d, ∀ x ∈ r, x ≤ M := by
    intro r hr x hx
    unfold tableOf at hr
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hr
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
    exact hd a b
  unfold tbl
  have h1 : ∀ x ∈ (tableOf K d).getD a [], x ≤ M := by
    rw [List.getD_eq_getElem?_getD]
    cases h : (tableOf K d)[a]? with
    | none => simp
    | some r => exact hrow r (List.mem_of_getElem? h)
  exact SPWidthInv_getL_le _ M h1 b

private theorem SPWidthInv_foldr_max_le (l : List ℕ) (M : ℕ) (h : ∀ x ∈ l, x ≤ M) :
    l.foldr max 0 ≤ M := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldr_cons]
    exact max_le (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

private theorem SPWidthInv_lamFr_le (fr : SFrame) (b : ℕ) (hd : ∀ x y, fr.d x y ≤ 2 ^ b) :
    lamFrS fr ≤ b + 1 := by
  unfold lamFrS lamOf
  have hm : maxTable (offTable fr.K fr.d) ≤ 2 ^ b := by
    unfold maxTable
    apply SPWidthInv_foldr_max_le
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    apply SPWidthInv_foldr_max_le
    intro y hy
    unfold offTable at hr
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hr
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hy
    split_ifs
    · exact Nat.one_le_two_pow
    · exact hd a c
  have := Nat.clog_le_of_le_pow hm
  omega

private theorem SPWidthInv_xszN_le (g : ℕ) (dN : ℕ → ℕ → ℕ) (o : Bool) (r : ℕ → ℕ) (M : ℕ)
    (hM : 1 ≤ M) (hd : ∀ a b, dN a b ≤ M) (hr : ∀ q, r q ≤ M) (u v : ℕ) :
    xszN g dN o r u v ≤ M := by
  unfold xszN cellLN cellRN d1N d2N dcN
  split_ifs <;> first | exact hM | exact hd _ _ | exact hr _

/-! ### The shape data -/

private def SPWidthInv_ell (k : ℕ) : ℕ := (encNat k).length

private theorem SPWidthInv_ell_eq (k : ℕ) : SPWidthInv_ell k = 2 * k.size + 1 := by
  unfold SPWidthInv_ell encNat
  simp [List.length_flatMap, Nat.size_eq_bits_len]
  omega

private theorem SPWidthInv_descLen_eq (S : Shape) :
    descLen S = SPWidthInv_ell S.n + SPWidthInv_ell S.m + ∑ x : Fin S.n, SPWidthInv_ell (S.dom x) +
      ∑ c : Fin S.m, (SPWidthInv_ell (scopeList S c).length +
        ((scopeList S c).map fun x => SPWidthInv_ell x.val).sum) := by
  unfold descLen encNats shapeNats SPWidthInv_ell
  rw [List.length_flatMap]
  simp [List.map_append, List.sum_append, List.map_flatten, List.sum_flatten, List.map_map,
    List.map_ofFn, List.sum_ofFn, Function.comp_def]
  ring

private theorem SPWidthInv_dom_lt (S : Shape) (x : Fin S.n) : S.dom x < 2 ^ descLen S := by
  have h1 : SPWidthInv_ell (S.dom x) ≤ ∑ y : Fin S.n, SPWidthInv_ell (S.dom y) :=
    Finset.single_le_sum (f := fun y => SPWidthInv_ell (S.dom y)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ x)
  have h2 := SPWidthInv_descLen_eq S
  rw [SPWidthInv_ell_eq] at h1
  have h3 : (S.dom x).size ≤ descLen S := by omega
  exact lt_of_lt_of_le (Nat.lt_size_self _) (SPWidthInv_pow_mono h3)

private theorem SPWidthInv_sd (S : Shape) :
    (sdata S).n ≤ descLen S ∧ (sdata S).m ≤ descLen S ∧ (sdata S).dom.length ≤ descLen S ∧
      (sdata S).sc.length ≤ descLen S ∧ (∀ x ∈ (sdata S).dom, x < 2 ^ descLen S) ∧
      (∀ l ∈ (sdata S).sc, l.length ≤ descLen S ∧ ∀ v ∈ l, v < descLen S) := by
  obtain ⟨hn, hm, -⟩ := descLen_bounds S
  refine ⟨hn, hm, by simpa [sdata] using hn, by simpa [sdata] using hm, ?_, ?_⟩
  · intro v hv
    simp only [sdata, List.mem_ofFn] at hv
    obtain ⟨x, rfl⟩ := hv
    exact SPWidthInv_dom_lt S x
  · intro l hl
    simp only [sdata, List.mem_ofFn] at hl
    obtain ⟨c, rfl⟩ := hl
    refine ⟨?_, ?_⟩
    · simp only [List.length_map, scopeList, Finset.length_sort]
      exact (Finset.card_le_univ _).trans (by simpa using hn)
    · intro v hv
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hv
      exact lt_of_lt_of_le y.isLt hn

private theorem SPWidthInv_d_le (S : Shape) (x : ℕ) : (sdata S).d x ≤ 2 ^ descLen S := by
  obtain ⟨-, -, -, -, hdom, -⟩ := SPWidthInv_sd S
  unfold SData.d
  rw [List.getD_eq_getElem?_getD]
  cases h : (sdata S).dom[x]? with
  | none => simpa using Nat.one_le_two_pow
  | some v => exact (hdom v (List.mem_of_getElem? h)).le

private theorem SPWidthInv_scope (S : Shape) (c : ℕ) :
    ((sdata S).scope c).length ≤ descLen S ∧ ∀ v ∈ (sdata S).scope c, v < descLen S := by
  obtain ⟨-, -, -, -, -, hsc⟩ := SPWidthInv_sd S
  unfold SData.scope
  rw [List.getD_eq_getElem?_getD]
  cases h : (sdata S).sc[c]? with
  | none => simp
  | some l => exact hsc l (List.mem_of_getElem? h)

private theorem SPWidthInv_prod_le (l : List ℕ) (D : ℕ) (h1 : l.length ≤ D)
    (h2 : ∀ x ∈ l, x ≤ 2 ^ D) : l.prod ≤ 2 ^ (D * D) := by
  refine (List.prod_le_pow_length l (2 ^ D) h2).trans ?_
  rw [← pow_mul]
  exact SPWidthInv_pow_mono (Nat.mul_le_mul_left _ h1)

private theorem SPWidthInv_edgeS_le (S : Shape) (a b : ℕ) :
    edgeS (sdata S) a b ≤ 2 ^ (descLen S * descLen S) := by
  unfold edgeS
  apply SPWidthInv_prod_le
  · simp only [List.length_map]
    unfold linkedN linked
    refine (List.length_filter_le _ _).trans ?_
    exact (SPWidthInv_scope S (min a b)).1
  · intro x hx
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
    exact SPWidthInv_d_le S v

/-! ### Levels -/

private theorem SPWidthInv_Khat_pos (x0 i : ℕ) : 1 ≤ Khat x0 i := by
  rw [Khat_eq]; exact Nat.one_le_two_pow

private theorem SPWidthInv_ghat_pos (x0 i : ℕ) : 1 ≤ ghat x0 i :=
  (SPWidthInv_Khat_pos x0 i).trans (Khat_le_ghat x0 i)

private theorem SPWidthInv_ghat_le_succ (x0 i : ℕ) : ghat x0 i ≤ Khat x0 (i + 1) := by
  rw [Khat_succ]
  exact Nat.le_mul_of_pos_right _ (SPWidthInv_ghat_pos x0 i)

private theorem SPWidthInv_Khat_mono (x0 : ℕ) {i i' : ℕ} (h : i ≤ i') :
    Khat x0 i ≤ Khat x0 i' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans ((Khat_le_ghat x0 _).trans (SPWidthInv_ghat_le_succ x0 _))

private theorem SPWidthInv_kk_ge (x0 : ℕ) : ∀ j, j ≤ kk x0 j + 1
  | 0 => by simp
  | j + 1 => by
    have := SPWidthInv_kk_ge x0 j
    simp only [kk]
    omega

private theorem SPWidthInv_two_pow_le (x0 j : ℕ) : 2 ^ j ≤ 2 * Khat x0 j := by
  rw [Khat_eq, ← pow_succ']
  exact SPWidthInv_pow_mono (by have := SPWidthInv_kk_ge x0 j; omega)

private theorem SPWidthInv_20 (x0 j : ℕ) : 20 ^ (j + 1) ≤ 640 * Khat x0 j ^ 5 := by
  have h1 := SPWidthInv_two_pow_le x0 j
  calc 20 ^ (j + 1) = 20 * 20 ^ j := by ring
    _ ≤ 20 * 32 ^ j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
    _ = 20 * (2 ^ j) ^ 5 := by
        rw [← pow_mul, show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul]; ring_nf
    _ ≤ 20 * (2 * Khat x0 j) ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 5)
    _ = 640 * Khat x0 j ^ 5 := by ring

private theorem SPWidthInv_maxWidth_ge_one (S : Shape) (hS : S.Reduced) : 1 ≤ S.maxWidth := by
  obtain ⟨hm, hsc, hd, -⟩ := hS
  let c : Fin S.m := ⟨0, hm⟩
  obtain ⟨x, hx⟩ := hsc c
  have hw : ∀ y, 0 ≤ S.width y := fun y => by
    unfold Shape.width
    apply Real.logb_nonneg (by norm_num)
    exact_mod_cast (show 1 ≤ S.dom y by have := hd y; omega)
  have h1 : 1 ≤ S.width x := by
    unfold Shape.width
    rw [Real.le_logb_iff_rpow_le (by norm_num)
      (by exact_mod_cast (show 0 < S.dom x by have := hd x; omega))]
    simpa using (show (2:ℝ) ≤ S.dom x by exact_mod_cast hd x)
  have h2 : S.width x ≤ S.cwidth c :=
    Finset.single_le_sum (f := S.width) (fun y _ => hw y) hx
  have h3 : S.cwidth c ≤ S.maxWidth :=
    le_ciSup (Finite.bddAbove_range _) c
  linarith

private theorem SPWidthInv_totalWidth_nonneg (S : Shape) (hS : S.Reduced) :
    0 ≤ S.totalWidth := by
  obtain ⟨-, -, hd, -⟩ := hS
  unfold Shape.totalWidth Shape.cwidth
  apply Finset.sum_nonneg; intro c _
  apply Finset.sum_nonneg; intro y _
  unfold Shape.width
  apply Real.logb_nonneg (by norm_num)
  exact_mod_cast (show 1 ≤ S.dom y by have := hd y; omega)

private theorem SPWidthInv_firstTrue (p : ℕ → Bool) (N : ℕ) :
    ∀ i < firstTrue p N, p i = false := by
  induction N with
  | zero => intro i hi; simp [firstTrue] at hi
  | succ N ih =>
    intro i hi
    unfold firstTrue at hi ih
    rw [List.range_succ, List.find?_append] at hi
    cases h : (List.range N).find? p with
    | some j =>
      rw [h] at hi ih
      simp only [Option.some_or, Option.getD_some] at hi ih
      exact ih i hi
    | none =>
      rw [h] at ih
      have hall : ∀ k < N, p k = false := by
        intro k hk
        rw [List.find?_eq_none] at h
        simpa using h k (List.mem_range.2 hk)
      rw [h] at hi
      simp only [Option.none_or] at hi
      by_cases hp : p N = true
      · simp [List.find?, hp] at hi; exact hall i hi
      · simp [List.find?, hp] at hi
        rcases Nat.lt_or_eq_of_le hi with h1 | h1
        · exact hall i h1
        · subst h1; simpa using hp

private theorem SPWidthInv_jSel_false (x0 j : ℕ) (sd : SData) (h : jSel x0 sd = some j) :
    levLt sd (Khat x0 j) = false := by
  unfold jSel at h
  split at h
  · simp at h
  rename_i h0
  simp only [Option.some.injEq] at h
  cases j with
  | zero => simpa using h0
  | succ i =>
    have := SPWidthInv_firstTrue (fun i => levLt sd (Khat x0 (i + 1)))
      (Nat.size (Nat.size (Dtot sd)) + 1) i (by omega)
    simpa using this

private theorem SPWidthInv_Ktop (x0 j : ℕ) (S : Shape) (hS : S.Reduced)
    (h : jSel x0 (sdata S) = some j) : Khat x0 j ≤ descLen S := by
  have h1 := SPWidthInv_jSel_false x0 j _ h
  have h2 : ¬ (S.totalWidth / S.maxWidth < (Khat x0 j : ℝ) ^ 30) := by
    rw [← levLt_iff S hS]; simp [h1]
  have hB := SPWidthInv_maxWidth_ge_one S hS
  have hL := SPWidthInv_totalWidth_nonneg S hS
  have h3 : S.totalWidth / S.maxWidth ≤ S.totalWidth := div_le_self hL hB
  have h4 := (descLen_bounds S).2.2
  have h5 : ((Khat x0 j ^ 30 : ℕ) : ℝ) ≤ ((descLen S ^ 2 : ℕ) : ℝ) := by
    push_cast; linarith
  have h6 : Khat x0 j ^ 30 ≤ descLen S ^ 2 := by exact_mod_cast h5
  have h7 := SPWidthInv_Khat_pos x0 j
  have h8 : Khat x0 j ^ 2 ≤ Khat x0 j ^ 30 := Nat.pow_le_pow_right h7 (by norm_num)
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 (h8.trans h6)

/-! ### Parameters and the frame invariant -/

/-- The level of the root (`0` for the brute-force root). -/
private def SPWidthInv_j (x0 : ℕ) (S : Shape) : ℕ := (jSel x0 (sdata S)).getD 0

/-- `K̂_j`. -/
private def SPWidthInv_Kt (x0 : ℕ) (S : Shape) : ℕ := Khat x0 (SPWidthInv_j x0 S)

private def SPWidthInv_V (x0 l : ℕ) : ℕ := 20 ^ (l + 1) * Khat x0 l ^ 10

private def SPWidthInv_Q (x0 : ℕ) (S : Shape) : ℕ :=
  (SPWidthInv_Kt x0 S ^ 12 * descLen S ^ 4 + 1) * SPWidthInv_V x0 (SPWidthInv_j x0 S)

/-- The level lists below the root. -/
private def SPWidthInv_ksL (x0 : ℕ) : ℕ → List SLevel
  | 0 => []
  | l + 1 => ksS x0 l

private theorem SPWidthInv_ksL_succ (x0 l : ℕ) :
    SPWidthInv_ksL x0 (l + 1) = (Khat x0 l, ghat x0 l, lam0 x0 l) :: SPWidthInv_ksL x0 l := by
  cases l with
  | zero => simp [SPWidthInv_ksL, ksS]
  | succ l => simp [SPWidthInv_ksL, ksS, List.range_succ]

private theorem SPWidthInv_V_pos (x0 l : ℕ) : 1 ≤ SPWidthInv_V x0 l := by
  unfold SPWidthInv_V
  have := SPWidthInv_Khat_pos x0 l
  have : 1 ≤ 20 ^ (l + 1) := Nat.one_le_pow _ _ (by norm_num)
  have : 1 ≤ Khat x0 l ^ 10 := Nat.one_le_pow _ _ (by omega)
  nlinarith

private theorem SPWidthInv_Kt_pos (x0 : ℕ) (S : Shape) : 1 ≤ SPWidthInv_Kt x0 S :=
  SPWidthInv_Khat_pos x0 _

/-- The invariant of a frame at level `l`. -/
private def SPWidthInv_FrOK (x0 : ℕ) (S : Shape) (l : ℕ) (fr : SFrame) : Prop :=
  (∃ β, (∀ u v, fr.bD u v ≤ 2 ^ β) ∧
    (fr.g ^ 2 * fr.bN ^ 2 * β + 1) * SPWidthInv_V x0 l ≤ SPWidthInv_Q x0 S ∧
    β ≤ SPWidthInv_Q x0 S) ∧
  1 ≤ fr.g ∧ fr.g ≤ SPWidthInv_Kt x0 S ^ 6 ∧ fr.K ≤ SPWidthInv_Kt x0 S ∧
  fr.bN ≤ descLen S + 2 * SPWidthInv_Kt x0 S ^ 4 ∧ l ≤ SPWidthInv_j x0 S ∧
  jSel x0 (sdata S) = some (SPWidthInv_j x0 S)

/-- The invariant of a context whose head is at level `l`. -/
private def SPWidthInv_CtxOK (x0 : ℕ) (S : Shape) : ℕ → SCtx → Prop
  | _, [] => False
  | l, fr :: ctx => SPWidthInv_FrOK x0 S l fr ∧ (ctx = [] ∨ SPWidthInv_CtxOK x0 S (l + 1) ctx)

private theorem SPWidthInv_ctx_all (x0 : ℕ) (S : Shape) :
    ∀ (ctx : SCtx) (l : ℕ), SPWidthInv_CtxOK x0 S l ctx →
      ∀ fr ∈ ctx, ∃ l', SPWidthInv_FrOK x0 S l' fr
  | [], _, h => absurd h (by simp [SPWidthInv_CtxOK])
  | f :: ctx, l, h => by
    intro fr hfr
    rcases List.mem_cons.1 hfr with rfl | hm
    · exact ⟨l, h.1⟩
    · rcases h.2 with h2 | h2
      · subst h2; simp at hm
      · exact SPWidthInv_ctx_all x0 S ctx (l + 1) h2 fr hm

private theorem SPWidthInv_frame_d (x0 : ℕ) (S : Shape) (l : ℕ) (fr : SFrame)
    (h : SPWidthInv_FrOK x0 S l fr) :
    ∃ b, (∀ A B, fr.d A B ≤ 2 ^ b) ∧ (b + 1) * SPWidthInv_V x0 l ≤ SPWidthInv_Q x0 S := by
  obtain ⟨⟨β, hβ, hQ, -⟩, -⟩ := h
  refine ⟨fr.g ^ 2 * fr.bN ^ 2 * β, ?_, hQ⟩
  intro A B
  have := SPWidthInv_cdProd_le fr.g fr.lineD fr.piF A B (fr.bN ^ 2 * β) (fun a c =>
    SPWidthInv_cdProd_le fr.bN fr.bD fr.mu a c β hβ)
  rw [← mul_assoc] at this
  exact this

private theorem SPWidthInv_gen_ok (x0 : ℕ) (S : Shape) (k : ℕ)
    (hj : jSel x0 (sdata S) = some (SPWidthInv_j x0 S)) :
    SPWidthInv_FrOK x0 S (SPWidthInv_j x0 S) (genFrameS (sdata S) (SPWidthInv_Kt x0 S) k) := by
  set K := SPWidthInv_Kt x0 S with hK
  set D := descLen S
  have hK1 : 1 ≤ K := SPWidthInv_Kt_pos x0 S
  have hg : (genFrameS (sdata S) K k).g = K ^ 6 := by
    simp [genFrameS, SFrame.g, SFrame.pi, listOf]
  have hbN : (genFrameS (sdata S) K k).bN ≤ D := by
    simp only [genFrameS, SFrame.bN]
    exact (SPWidthInv_sd S).2.2.2.1
  refine ⟨⟨D * D, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, le_rfl, hj⟩
  · intro u v
    exact SPWidthInv_edgeS_le S u v
  · rw [hg]
    unfold SPWidthInv_Q
    rw [← hK]
    apply Nat.mul_le_mul_right
    have h1 : (genFrameS (sdata S) K k).bN ^ 2 ≤ D ^ 2 := Nat.pow_le_pow_left hbN 2
    calc (K ^ 6) ^ 2 * (genFrameS (sdata S) K k).bN ^ 2 * (D * D) + 1
        ≤ (K ^ 6) ^ 2 * D ^ 2 * (D * D) + 1 := by gcongr
      _ = K ^ 12 * D ^ 4 + 1 := by ring
  · unfold SPWidthInv_Q
    rw [← hK]
    have hV := SPWidthInv_V_pos x0 (SPWidthInv_j x0 S)
    have h12 : 1 ≤ K ^ 12 := Nat.one_le_pow _ _ hK1
    have hDD : D * D ≤ D ^ 4 := by
      rcases Nat.eq_zero_or_pos D with h0 | h0
      · simp [h0]
      · rw [← pow_two]; exact Nat.pow_le_pow_right h0 (by norm_num)
    have : D ^ 4 ≤ K ^ 12 * D ^ 4 := Nat.le_mul_of_pos_left _ h12
    calc D * D ≤ (K ^ 12 * D ^ 4 + 1) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ hV
  · rw [hg]; exact Nat.one_le_pow _ _ hK1
  · rw [hg]
  · exact le_rfl
  · have : 2 * K ^ 4 ≥ 0 := Nat.zero_le _
    omega

private theorem SPWidthInv_amp_arith (g K b I : ℕ) (hg : 1 ≤ g) (hK : K ≤ g) (n : ℕ)
    (hn : 4 * n ≤ g ^ 4) :
    (g ^ 2 * (g * g + 2 * n) ^ 2 * (2 * b + 2) + 1) * (20 ^ (I + 1) * K ^ 10) ≤
      (b + 1) * (20 ^ (I + 1 + 1) * (g * g) ^ 10) := by
  have h1 : g * g ≤ g ^ 4 := by
    rw [← pow_two]; exact Nat.pow_le_pow_right hg (by norm_num)
  have h2 : g * g + 2 * n ≤ 2 * g ^ 4 := by omega
  have h3 : 1 ≤ g ^ 10 := Nat.one_le_pow _ _ hg
  have h4 : K ^ 10 ≤ g ^ 10 := Nat.pow_le_pow_left hK 10
  calc (g ^ 2 * (g * g + 2 * n) ^ 2 * (2 * b + 2) + 1) * (20 ^ (I + 1) * K ^ 10)
      ≤ (g ^ 2 * (2 * g ^ 4) ^ 2 * (2 * b + 2) + g ^ 10 * (b + 1)) *
          (20 ^ (I + 1) * g ^ 10) := by
        gcongr
        nlinarith
    _ = 9 * g ^ 10 * (b + 1) * (20 ^ (I + 1) * g ^ 10) := by ring
    _ ≤ 20 * g ^ 10 * (b + 1) * (20 ^ (I + 1) * g ^ 10) := by gcongr; norm_num
    _ = (b + 1) * (20 ^ (I + 1 + 1) * (g * g) ^ 10) := by ring

private theorem SPWidthInv_amp_ok (x0 : ℕ) (S : Shape) (i : ℕ) (st : STab) (s k : ℕ)
    (fr : SFrame) (hfr : SPWidthInv_FrOK x0 S (i + 1) fr) (hst : st.lam = lamFrS fr) :
    SPWidthInv_FrOK x0 S i (ampFrameS (SPWidthInv_ksL x0 (i + 1)) st s fr k) := by
  rw [SPWidthInv_ksL_succ]
  simp only [ampFrameS, hK, hG, List.headD_cons]
  set g := ghat x0 i with hgdef
  set K := Khat x0 i with hKdef
  obtain ⟨b, hd, hbQ⟩ := SPWidthInv_frame_d x0 S (i + 1) fr hfr
  have hij : i + 1 ≤ SPWidthInv_j x0 S := hfr.2.2.2.2.2.1
  have hjs := hfr.2.2.2.2.2.2
  have hg1 : 1 ≤ g := SPWidthInv_ghat_pos x0 i
  have hgK : g ≤ SPWidthInv_Kt x0 S :=
    (SPWidthInv_ghat_le_succ x0 i).trans (SPWidthInv_Khat_mono x0 hij)
  have hKK : K ≤ SPWidthInv_Kt x0 S := SPWidthInv_Khat_mono x0 (by omega)
  have hKg : K ≤ g := Khat_le_ghat x0 i
  have hT : ∀ x y, tbl (tableOf fr.K fr.d) x y ≤ 2 ^ b := SPWidthInv_tbl_le _ _ _ hd
  have hlam : lamFrS fr ≤ b + 1 := SPWidthInv_lamFr_le fr b hd
  have hn := nRect_le g
  have hpiL : (listOf g (groupMap g K k)).length = g := SPWidthInv_listOf_length _ _
  have hQamp : (g ^ 2 * (g * g + 2 * nRect g) ^ 2 * (2 * b + 2) + 1) * SPWidthInv_V x0 i ≤
      SPWidthInv_Q x0 S := by
    refine le_trans ?_ hbQ
    unfold SPWidthInv_V
    rw [Khat_succ, ← hgdef, ← hKdef]
    exact SPWidthInv_amp_arith g K b i hg1 hKg (nRect g) hn
  refine ⟨⟨2 * b + 2, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, by omega, hjs⟩
  · intro u v
    simp only [SFrame.bD, hpiL]
    apply SPWidthInv_xszN_le
    · exact Nat.one_le_two_pow
    · intro x y; exact (hT x y).trans (SPWidthInv_pow_mono (by omega))
    · intro q
      unfold rS'
      split_ifs with hc
      · refine SPWidthInv_pow_mono (hc.trans ?_)
        rw [hst]; omega
      · unfold d1N d2N dcN
        calc tbl _ _ _ * tbl _ _ _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul (hT _ _) (hT _ _)
          _ = 2 ^ (2 * b) := by rw [← pow_add]; ring_nf
          _ ≤ _ := SPWidthInv_pow_mono (by omega)
  · simp only [SFrame.g, SFrame.bN, SFrame.pi, hpiL]
    exact hQamp
  · have hV := SPWidthInv_V_pos x0 i
    have hgg : 1 ≤ g * g + 2 * nRect g := by nlinarith
    have e1 : 1 ≤ g ^ 2 * (g * g + 2 * nRect g) ^ 2 :=
      Nat.one_le_iff_ne_zero.2 (by positivity)
    have e2 : 2 * b + 2 ≤ g ^ 2 * (g * g + 2 * nRect g) ^ 2 * (2 * b + 2) :=
      Nat.le_mul_of_pos_left _ e1
    have e3 : g ^ 2 * (g * g + 2 * nRect g) ^ 2 * (2 * b + 2) + 1 ≤
        (g ^ 2 * (g * g + 2 * nRect g) ^ 2 * (2 * b + 2) + 1) * SPWidthInv_V x0 i :=
      Nat.le_mul_of_pos_right _ hV
    omega
  · simp only [SFrame.g, SFrame.pi, hpiL]; exact hg1
  · simp only [SFrame.g, SFrame.pi, hpiL]
    exact hgK.trans (Nat.le_self_pow (by norm_num) _)
  · exact hKK
  · simp only [SFrame.bN, hpiL]
    have h1 : g * g ≤ g ^ 4 := by
      rw [← pow_two]; exact Nat.pow_le_pow_right hg1 (by norm_num)
    have h2 : g ^ 4 ≤ SPWidthInv_Kt x0 S ^ 4 := Nat.pow_le_pow_left hgK 4
    omega

/-! ### The node invariant -/

private def SPWidthInv_Inv (x0 : ℕ) (S : Shape) : SNode → Prop
  | .root ks _ sd => ks = SPWidthInv_ksL x0 (SPWidthInv_j x0 S + 1) ∧ sd = sdata S ∧
      jSel x0 (sdata S) = some (SPWidthInv_j x0 S)
  | .znf ks _ ctx => ∃ l, ks = SPWidthInv_ksL x0 l ∧ SPWidthInv_CtxOK x0 S l ctx
  | .ampSum ks _ st ctx => ∃ l fr ctx', ks = SPWidthInv_ksL x0 l ∧ ctx = fr :: ctx' ∧
      SPWidthInv_CtxOK x0 S l ctx ∧ st.lam = lamFrS fr
  | .sigma ks _ st _ ctx => ∃ l fr ctx', ks = SPWidthInv_ksL x0 l ∧ ctx = fr :: ctx' ∧
      SPWidthInv_CtxOK x0 S l ctx ∧ st.lam = lamFrS fr
  | .bfProd _ ctx => ∃ l, SPWidthInv_CtxOK x0 S l ctx
  | .classSum fr ctx _ _ => ∃ l, SPWidthInv_CtxOK x0 S l (fr :: ctx)
  | .classProd fr ctx _ _ _ => ∃ l, SPWidthInv_CtxOK x0 S l (fr :: ctx)
  | .lineSum fr ctx _ _ => ∃ l, SPWidthInv_CtxOK x0 S l (fr :: ctx)
  | .lineProd fr ctx _ _ _ => ∃ l, SPWidthInv_CtxOK x0 S l (fr :: ctx)
  | _ => True

private theorem SPWidthInv_vertex (x0 : ℕ) (S : Shape) (l : ℕ) (fr : SFrame) (ctx : SCtx)
    (v : ℕ) (w : List ℕ) (hctx : SPWidthInv_CtxOK x0 S l (fr :: ctx)) :
    SPWidthInv_Inv x0 S (SNode.vertexNode fr ctx v w) := by
  cases fr with
  | gen sd K pi => simp [SNode.vertexNode, SPWidthInv_Inv]
  | amp T s st K pi =>
    simp only [SNode.vertexNode]
    split_ifs
    · cases ctx with
      | nil => simp [SNode.oracleNode, SPWidthInv_Inv]
      | cons fr' ctx' =>
        simp only [SNode.oracleNode, SPWidthInv_Inv]
        rcases hctx.2 with h | h
        · simp at h
        · exact ⟨l + 1, h⟩
    · simp [SPWidthInv_Inv]
    · simp [SPWidthInv_Inv]

private theorem SPWidthInv_step (c1 cp x0 : ℕ) (S : Shape) (n : SNode)
    (h : SPWidthInv_Inv x0 S n) (hleaf : ¬ (uTreeS c1 cp).IsLeaf n) (k : ℕ) :
    SPWidthInv_Inv x0 S ((uTreeS c1 cp).child n k) := by
  cases n with
  | cst v => simp [uTreeS, SNode.child, SPWidthInv_Inv]
  | ev q => simp [uTreeS, SNode.child, SPWidthInv_Inv]
  | bfAll sd => simp [uTreeS, SNode.child, SPWidthInv_Inv]
  | bfAsg sd φ => simp [uTreeS, SNode.child, SPWidthInv_Inv]
  | root ks pad sd =>
    obtain ⟨rfl, rfl, hj⟩ := h
    simp only [uTreeS, SNode.child, SPWidthInv_ksL_succ, List.tail_cons, SPWidthInv_Inv]
    have : hK ((Khat x0 (SPWidthInv_j x0 S), ghat x0 (SPWidthInv_j x0 S),
        lam0 x0 (SPWidthInv_j x0 S)) :: SPWidthInv_ksL x0 (SPWidthInv_j x0 S)) =
        SPWidthInv_Kt x0 S := rfl
    rw [this]
    exact ⟨SPWidthInv_j x0 S, rfl, SPWidthInv_gen_ok x0 S k hj, Or.inl rfl⟩
  | znf ks pad ctx =>
    obtain ⟨l, rfl, hc⟩ := h
    cases ctx with
    | nil => simp [uTreeS, SNode.child, SPWidthInv_Inv]
    | cons fr ctx =>
      simp only [uTreeS, SNode.child]
      split_ifs with hA
      · exact ⟨l, fr, ctx, rfl, rfl, hc, rfl⟩
      · exact ⟨l, hc⟩
  | ampSum ks pad st ctx =>
    obtain ⟨l, fr, ctx', rfl, rfl, hc, hl⟩ := h
    simp only [uTreeS, SNode.child]
    exact ⟨l, fr, ctx', rfl, rfl, hc, hl⟩
  | sigma ks pad st s ctx =>
    obtain ⟨l, fr, ctx', rfl, rfl, hc, hl⟩ := h
    cases l with
    | zero =>
      exact absurd (Or.inl (by simp [uTreeS, SNode.kind, sigOKS, SPWidthInv_ksL])) hleaf
    | succ i =>
      simp only [uTreeS, SNode.child]
      refine ⟨i, ?_, ?_, Or.inr hc⟩
      · rw [SPWidthInv_ksL_succ]; rfl
      · exact SPWidthInv_amp_ok x0 S i st s k fr hc.1 hl
  | bfProd y ctx =>
    obtain ⟨l, hc⟩ := h
    cases ctx with
    | nil => simp [uTreeS, SNode.child, SPWidthInv_Inv]
    | cons fr ctx =>
      simp only [uTreeS, SNode.child, SNode.oracleNode, SPWidthInv_Inv]
      exact ⟨l, hc⟩
  | classSum fr ctx A z => exact h
  | classProd fr ctx A z y => exact h
  | lineSum fr ctx a w => exact h
  | lineProd fr ctx a w y =>
    obtain ⟨l, hc⟩ := h
    simp only [uTreeS, SNode.child]
    exact SPWidthInv_vertex x0 S l fr ctx _ _ hc
  | rtSumS sd c w =>
    simp only [uTreeS, SNode.child]
    split_ifs <;> simp [SPWidthInv_Inv]

private theorem SPWidthInv_reach (c1 cp x0 : ℕ) (S : Shape) (n : SNode)
    (h : (uTreeS c1 cp).Reach (topS x0 cp (sdata S)) n) : SPWidthInv_Inv x0 S n := by
  induction h with
  | refl =>
    unfold topS
    split
    · simp [SPWidthInv_Inv]
    · rename_i j hj
      have : SPWidthInv_j x0 S = j := by simp [SPWidthInv_j, hj]
      refine ⟨?_, rfl, ?_⟩
      · rw [this]; rfl
      · rw [this]; exact hj
  | step k _ hleaf _ ih => exact SPWidthInv_step c1 cp x0 S _ ih hleaf k

private theorem SPWidthInv_ctxOf (x0 : ℕ) (S : Shape) (n : SNode) (h : SPWidthInv_Inv x0 S n) :
    ∀ fr ∈ n.ctxOf, ∃ l, SPWidthInv_FrOK x0 S l fr := by
  intro fr hfr
  cases n <;> simp only [SNode.ctxOf, List.not_mem_nil] at hfr
  case znf ks pad ctx =>
    obtain ⟨l, -, hc⟩ := h; exact SPWidthInv_ctx_all x0 S _ l hc fr hfr
  case ampSum ks pad st ctx =>
    obtain ⟨l, -, -, -, -, hc, -⟩ := h; exact SPWidthInv_ctx_all x0 S _ l hc fr hfr
  case sigma ks pad st s ctx =>
    obtain ⟨l, -, -, -, -, hc, -⟩ := h; exact SPWidthInv_ctx_all x0 S _ l hc fr hfr
  case bfProd y ctx =>
    obtain ⟨l, hc⟩ := h; exact SPWidthInv_ctx_all x0 S _ l hc fr hfr
  case classSum f ctx A z =>
    obtain ⟨l, hc⟩ := h; exact SPWidthInv_ctx_all x0 S _ l hc fr hfr
  case classProd f ctx A z y =>
    obtain ⟨l, hc⟩ := h; exact SPWidthInv_ctx_all x0 S _ l hc fr hfr
  case lineSum f ctx a w =>
    obtain ⟨l, hc⟩ := h; exact SPWidthInv_ctx_all x0 S _ l hc fr hfr
  case lineProd f ctx a w y =>
    obtain ⟨l, hc⟩ := h; exact SPWidthInv_ctx_all x0 S _ l hc fr hfr

/-- The final arithmetic: everything is polynomial in `descLen`. -/
private theorem SPWidthInv_final (x0 : ℕ) (S : Shape) (hS : S.Reduced) (l : ℕ) (fr : SFrame)
    (h : SPWidthInv_FrOK x0 S l fr) :
    fr.K ≤ 1280 * (descLen S + 1) ^ 31 ∧ fr.g ≤ 1280 * (descLen S + 1) ^ 31 ∧
      fr.bN ≤ 1280 * (descLen S + 1) ^ 31 ∧
      ∀ u v, fr.bD u v ≤ 2 ^ (1280 * (descLen S + 1) ^ 31) := by
  obtain ⟨⟨β, hβ, -, hβQ⟩, hg1, hg, hK, hbN, -, hj⟩ := h
  set D := descLen S with hD
  set K := SPWidthInv_Kt x0 S with hKt
  have hKD : K ≤ D := SPWidthInv_Ktop x0 _ S hS hj
  have hK1 : 1 ≤ K := SPWidthInv_Kt_pos x0 S
  set P := D + 1 with hP
  have hKP : K ≤ P := by omega
  have hP1 : 1 ≤ P := by omega
  have hP31 : ∀ e, e ≤ 31 → P ^ e ≤ P ^ 31 := fun e he => Nat.pow_le_pow_right hP1 he
  have hK6 : K ^ 6 ≤ P ^ 6 := Nat.pow_le_pow_left hKP 6
  have hK4 : K ^ 4 ≤ P ^ 4 := Nat.pow_le_pow_left hKP 4
  have h1 : P ≤ P ^ 31 := by simpa using hP31 1 (by norm_num)
  have h4 := hP31 4 (by norm_num)
  have h6 := hP31 6 (by norm_num)
  have hQb : SPWidthInv_Q x0 S ≤ 1280 * P ^ 31 := by
    unfold SPWidthInv_Q SPWidthInv_V
    rw [← hKt]
    have h20 := SPWidthInv_20 x0 (SPWidthInv_j x0 S)
    rw [← SPWidthInv_Kt] at h20
    rw [← hKt] at h20
    have e1 : K ^ 12 * D ^ 4 + 1 ≤ 2 * P ^ 16 := by
      have a1 : K ^ 12 ≤ P ^ 12 := Nat.pow_le_pow_left hKP 12
      have a2 : D ^ 4 ≤ P ^ 4 := Nat.pow_le_pow_left (by omega) 4
      have a3 : 1 ≤ P ^ 16 := Nat.one_le_pow _ _ hP1
      calc K ^ 12 * D ^ 4 + 1 ≤ P ^ 12 * P ^ 4 + P ^ 16 := by gcongr
        _ = 2 * P ^ 16 := by ring
    have e2 : 20 ^ (SPWidthInv_j x0 S + 1) * K ^ 10 ≤ 640 * P ^ 15 := by
      calc 20 ^ (SPWidthInv_j x0 S + 1) * K ^ 10 ≤ 640 * K ^ 5 * K ^ 10 := by gcongr
        _ = 640 * K ^ 15 := by ring
        _ ≤ 640 * P ^ 15 := by gcongr
    calc (K ^ 12 * D ^ 4 + 1) * (20 ^ (SPWidthInv_j x0 S + 1) * K ^ 10)
        ≤ (2 * P ^ 16) * (640 * P ^ 15) := Nat.mul_le_mul e1 e2
      _ = 1280 * P ^ 31 := by ring
  refine ⟨by omega, by omega, by omega, fun u v => (hβ u v).trans
    (SPWidthInv_pow_mono (hβQ.trans hQb))⟩

/-- **P09.** -/
theorem frame_widths (c1 cp x0 : ℕ) (hx : 1 ≤ x0) : ∃ a d : ℕ, ∀ S : Shape, S.Reduced →
    ∀ n, (uTreeS c1 cp).Reach (topS x0 cp (sdata S)) n → ∀ fr ∈ n.ctxOf,
      fr.K ≤ a * (descLen S + 1) ^ d ∧ fr.g ≤ a * (descLen S + 1) ^ d ∧
      fr.bN ≤ a * (descLen S + 1) ^ d ∧
      ∀ u v, fr.bD u v ≤ 2 ^ (a * (descLen S + 1) ^ d) := by
  refine ⟨1280, 31, fun S hS n hn fr hfr => ?_⟩
  obtain ⟨l, hl⟩ := SPWidthInv_ctxOf x0 S n (SPWidthInv_reach c1 cp x0 S n hn) fr hfr
  exact SPWidthInv_final x0 S hS l fr hl

end RingCSP.UnifSeg
