module

public import RingCSP.UnifSeg.SPWidthInv
public import RingCSP.UnifSeg.SPTopPolyT
public import RingCSP.UnifSeg.SPAuxPolyT

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg RingCSP.Unif RingCSPSpecUniform Groundwork Groundwork.PolyT

/-! ### Generic size helpers -/

private theorem SPNodeSize_size_list {α : Type} [HasSize α] (l : List α) :
    size l = (l.map fun x => size x + 1).sum + 1 := rfl
private theorem SPNodeSize_size_inl {α β : Type} [HasSize α] [HasSize β] (a : α) :
    size (Sum.inl a : α ⊕ β) = size a + 1 := rfl
private theorem SPNodeSize_size_inr {α β : Type} [HasSize α] [HasSize β] (b : β) :
    size (Sum.inr b : α ⊕ β) = size b + 1 := rfl
private theorem SPNodeSize_size_prod {α β : Type} [HasSize α] [HasSize β] (p : α × β) :
    size p = size p.1 + size p.2 := rfl

private theorem SPNodeSize_size_pair {α β : Type} [HasSize α] [HasSize β] (a : α) (b : β) :
    size (a, b) = size a + size b := rfl

private theorem SPNodeSize_size_nat (x W : ℕ) (h : x ≤ 2 ^ W) : size x ≤ W + 2 := by
  show x.size + 1 ≤ W + 2
  have : x.size ≤ W + 1 :=
    Nat.size_le.2 (lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  omega

private theorem SPNodeSize_size_int (x : ℤ) (W : ℕ) (h : x.natAbs ≤ 2 ^ W) : size x ≤ W + 2 := by
  show x.natAbs.size + 1 ≤ W + 2
  have : x.natAbs.size ≤ W + 1 :=
    Nat.size_le.2 (lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  omega

private theorem SPNodeSize_size_list_le {α : Type} [HasSize α] (l : List α) (B L : ℕ)
    (hB : ∀ x ∈ l, size x ≤ B) (hL : l.length ≤ L) : size l ≤ L * (B + 1) + 1 := by
  rw [SPNodeSize_size_list]
  have := List.sum_le_length_nsmul (l.map fun x => size x + 1) (B + 1) (by
    intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; have := hB x hx; omega)
  simp only [List.length_map, smul_eq_mul] at this
  have : l.length * (B + 1) ≤ L * (B + 1) := Nat.mul_le_mul_right _ hL
  omega

private theorem SPNodeSize_size_unary (n : ℕ) : size (unaryU n) = 2 * n + 1 := by
  rw [SPNodeSize_size_list]
  simp [unaryU, show ∀ u : Unit, size u = 1 from fun _ => rfl]
  ring

private theorem SPNodeSize_le_two_pow (n : ℕ) : n ≤ 2 ^ n := Nat.lt_two_pow_self.le

private theorem SPNodeSize_pow_mono {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by norm_num) h

private theorem SPNodeSize_mrDigit_le (ds : List ℕ) (code i : ℕ) : mrDigit ds code i ≤ code :=
  (Nat.mod_le _ _).trans (Nat.div_le_self _ _)

private theorem SPNodeSize_mview_le {R : Type} (G : CG R) (μ : ℕ → ℕ) (A : ℕ) (z : ℕ → ℕ)
    (y a b M : ℕ) (hz : ∀ x, z x ≤ M) (hy : y ≤ M) : G.mview μ A z y a b ≤ M := by
  unfold CG.mview CG.edgeDigit
  split_ifs
  · exact (SPNodeSize_mrDigit_le _ _ _).trans hy
  · exact (SPNodeSize_mrDigit_le _ _ _).trans (hz _)
  · exact Nat.zero_le _

private theorem SPNodeSize_getL_le (z : List ℕ) (M : ℕ) (hz : ∀ x ∈ z, x ≤ M) (i : ℕ) :
    getL z i ≤ M := by
  unfold getL
  rw [List.getD_eq_getElem?_getD]
  cases h : z[i]? with
  | none => simp
  | some x => simpa using hz x (List.mem_of_getElem? h)

private theorem SPNodeSize_listOf_le (N : ℕ) (f : ℕ → ℕ) (M : ℕ) (hf : ∀ i, f i ≤ M) :
    ∀ x ∈ listOf N f, x ≤ M := by
  intro x hx
  unfold listOf at hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact hf i

private theorem SPNodeSize_listOf_length (N : ℕ) (f : ℕ → ℕ) : (listOf N f).length = N := by
  simp [listOf]

private theorem SPNodeSize_members_getD_le (N : ℕ) (μ : ℕ → ℕ) (A i : ℕ) :
    (members N μ A).getD i 0 ≤ N := by
  rw [List.getD_eq_getElem?_getD]
  cases h : (members N μ A)[i]? with
  | none => simp
  | some x =>
    have := List.mem_of_getElem? h
    unfold members at this
    simp only [List.mem_filter, List.mem_range] at this
    simp; omega

private theorem SPNodeSize_members_length_le (N : ℕ) (μ : ℕ → ℕ) (A : ℕ) :
    (members N μ A).length ≤ N := by
  unfold members
  exact (List.length_filter_le _ _).trans (by simp)

private theorem SPNodeSize_cdProd_le (N : ℕ) (d : ℕ → ℕ → ℕ) (μ : ℕ → ℕ) (A B β : ℕ)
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

private theorem SPNodeSize_tbl_le (K : ℕ) (d : ℕ → ℕ → ℕ) (M : ℕ) (hd : ∀ a b, d a b ≤ M)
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
  exact SPNodeSize_getL_le _ M h1 b

private theorem SPNodeSize_foldr_max_le (l : List ℕ) (M : ℕ) (h : ∀ x ∈ l, x ≤ M) :
    l.foldr max 0 ≤ M := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldr_cons]
    exact max_le (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

private theorem SPNodeSize_lamFr_le (fr : SFrame) (b : ℕ) (hd : ∀ x y, fr.d x y ≤ 2 ^ b) :
    lamFrS fr ≤ b + 1 := by
  unfold lamFrS lamOf
  have hm : maxTable (offTable fr.K fr.d) ≤ 2 ^ b := by
    unfold maxTable
    apply SPNodeSize_foldr_max_le
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    apply SPNodeSize_foldr_max_le
    intro y hy
    unfold offTable at hr
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hr
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hy
    split_ifs
    · exact Nat.one_le_two_pow
    · exact hd a c
  have := Nat.clog_le_of_le_pow hm
  omega

private theorem SPNodeSize_xszN_le (g : ℕ) (dN : ℕ → ℕ → ℕ) (o : Bool) (r : ℕ → ℕ) (M : ℕ)
    (hM : 1 ≤ M) (hd : ∀ a b, dN a b ≤ M) (hr : ∀ q, r q ≤ M) (u v : ℕ) :
    xszN g dN o r u v ≤ M := by
  unfold xszN cellLN cellRN d1N d2N dcN
  split_ifs <;> first | exact hM | exact hd _ _ | exact hr _

private theorem SPNodeSize_getD_getD_abs (l : List (List ℤ)) (M : ℕ)
    (h : ∀ r ∈ l, ∀ x ∈ r, x.natAbs ≤ M) (i k : ℕ) : ((l.getD i []).getD k 0).natAbs ≤ M := by
  have h1 : ∀ x ∈ l.getD i [], x.natAbs ≤ M := by
    intro x hx
    rw [List.getD_eq_getElem?_getD] at hx
    cases hl : l[i]? with
    | none => simp [hl] at hx
    | some r => rw [hl] at hx; exact h r (List.mem_of_getElem? hl) x hx
  generalize l.getD i [] = r at h1
  rw [List.getD_eq_getElem?_getD]
  cases h2 : r[k]? with
  | none => simp
  | some x => exact h1 x (List.mem_of_getElem? h2)

/-! ### The shape data -/

private def SPNodeSize_ell (k : ℕ) : ℕ := (encNat k).length

private theorem SPNodeSize_ell_eq (k : ℕ) : SPNodeSize_ell k = 2 * k.size + 1 := by
  unfold SPNodeSize_ell encNat
  simp [List.length_flatMap, Nat.size_eq_bits_len]
  omega

private theorem SPNodeSize_descLen_eq (S : Shape) :
    descLen S = SPNodeSize_ell S.n + SPNodeSize_ell S.m + ∑ x : Fin S.n, SPNodeSize_ell (S.dom x) +
      ∑ c : Fin S.m, (SPNodeSize_ell (scopeList S c).length +
        ((scopeList S c).map fun x => SPNodeSize_ell x.val).sum) := by
  unfold descLen encNats shapeNats SPNodeSize_ell
  rw [List.length_flatMap]
  simp [List.map_append, List.sum_append, List.map_flatten, List.sum_flatten, List.map_map,
    List.map_ofFn, List.sum_ofFn, Function.comp_def]
  ring

private theorem SPNodeSize_dom_lt (S : Shape) (x : Fin S.n) : S.dom x < 2 ^ descLen S := by
  have h1 : SPNodeSize_ell (S.dom x) ≤ ∑ y : Fin S.n, SPNodeSize_ell (S.dom y) :=
    Finset.single_le_sum (f := fun y => SPNodeSize_ell (S.dom y)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ x)
  have h2 := SPNodeSize_descLen_eq S
  rw [SPNodeSize_ell_eq] at h1
  have h3 : (S.dom x).size ≤ descLen S := by omega
  exact lt_of_lt_of_le (Nat.lt_size_self _) (SPNodeSize_pow_mono h3)

/-- The facts about `sdata S` used below. -/
private theorem SPNodeSize_sd (S : Shape) :
    (sdata S).n ≤ descLen S ∧ (sdata S).m ≤ descLen S ∧ (sdata S).dom.length ≤ descLen S ∧
      (sdata S).sc.length ≤ descLen S ∧ (∀ x ∈ (sdata S).dom, x < 2 ^ descLen S) ∧
      (∀ l ∈ (sdata S).sc, l.length ≤ descLen S ∧ ∀ v ∈ l, v < descLen S) := by
  obtain ⟨hn, hm, -⟩ := descLen_bounds S
  refine ⟨hn, hm, by simpa [sdata] using hn, by simpa [sdata] using hm, ?_, ?_⟩
  · intro v hv
    simp only [sdata, List.mem_ofFn] at hv
    obtain ⟨x, rfl⟩ := hv
    exact SPNodeSize_dom_lt S x
  · intro l hl
    simp only [sdata, List.mem_ofFn] at hl
    obtain ⟨c, rfl⟩ := hl
    refine ⟨?_, ?_⟩
    · simp only [List.length_map, scopeList, Finset.length_sort]
      exact (Finset.card_le_univ _).trans (by simpa using hn)
    · intro v hv
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hv
      exact lt_of_lt_of_le y.isLt hn

private theorem SPNodeSize_d_le (S : Shape) (x : ℕ) : (sdata S).d x ≤ 2 ^ descLen S := by
  obtain ⟨-, -, -, -, hdom, -⟩ := SPNodeSize_sd S
  unfold SData.d
  rw [List.getD_eq_getElem?_getD]
  cases h : (sdata S).dom[x]? with
  | none => simpa using Nat.one_le_two_pow
  | some v => exact (hdom v (List.mem_of_getElem? h)).le

private theorem SPNodeSize_scope (S : Shape) (c : ℕ) :
    ((sdata S).scope c).length ≤ descLen S ∧ ∀ v ∈ (sdata S).scope c, v < descLen S := by
  obtain ⟨-, -, -, -, -, hsc⟩ := SPNodeSize_sd S
  unfold SData.scope
  rw [List.getD_eq_getElem?_getD]
  cases h : (sdata S).sc[c]? with
  | none => simp
  | some l => exact hsc l (List.mem_of_getElem? h)

private theorem SPNodeSize_prod_le (l : List ℕ) (D : ℕ) (h1 : l.length ≤ D)
    (h2 : ∀ x ∈ l, x ≤ 2 ^ D) : l.prod ≤ 2 ^ (D * D) := by
  refine (List.prod_le_pow_length l (2 ^ D) h2).trans ?_
  rw [← pow_mul]
  exact SPNodeSize_pow_mono (Nat.mul_le_mul_left _ h1)

private theorem SPNodeSize_cProd_le (S : Shape) (c : ℕ) :
    cProd (sdata S) c ≤ 2 ^ (descLen S * descLen S) := by
  unfold cProd
  apply SPNodeSize_prod_le
  · simpa using (SPNodeSize_scope S c).1
  · intro x hx
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
    exact SPNodeSize_d_le S v

private theorem SPNodeSize_edgeS_le (S : Shape) (a b : ℕ) :
    edgeS (sdata S) a b ≤ 2 ^ (descLen S * descLen S) := by
  unfold edgeS
  apply SPNodeSize_prod_le
  · simp only [List.length_map]
    unfold linkedN linked
    refine (List.length_filter_le _ _).trans ?_
    exact (SPNodeSize_scope S (min a b)).1
  · intro x hx
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
    exact SPNodeSize_d_le S v

private theorem SPNodeSize_domProd_le (S : Shape) :
    (sdata S).dom.prod ≤ 2 ^ (descLen S * descLen S) := by
  obtain ⟨-, -, hl, -, hdom, -⟩ := SPNodeSize_sd S
  exact SPNodeSize_prod_le _ _ hl fun x hx => (hdom x hx).le

private theorem SPNodeSize_size_sd (S : Shape) :
    size (sdata S) ≤ 4 * (descLen S + 3) ^ 3 := by
  obtain ⟨hn, hm, hdl, hsl, hdom, hsc⟩ := SPNodeSize_sd S
  set D := descLen S
  show size (sdata S).rep ≤ _
  simp only [SData.rep, SPNodeSize_size_prod]
  have hDD : D ≤ 2 ^ D := SPNodeSize_le_two_pow D
  have h1 := SPNodeSize_size_nat (sdata S).n D (hn.trans hDD)
  have h2 := SPNodeSize_size_nat (sdata S).m D (hm.trans hDD)
  have h3 := SPNodeSize_size_list_le (sdata S).dom (D + 2) D
    (fun x hx => SPNodeSize_size_nat x D (hdom x hx).le) hdl
  have h4 := SPNodeSize_size_list_le (sdata S).sc (D * (D + 3) + 1) D
    (fun l hl => SPNodeSize_size_list_le l (D + 2) D
      (fun v hv => SPNodeSize_size_nat v D (((hsc l hl).2 v hv).le.trans hDD)) (hsc l hl).1) hsl
  nlinarith

/-! ### Levels -/

private theorem SPNodeSize_Khat_pos (x0 i : ℕ) : 1 ≤ Khat x0 i := by
  rw [Khat_eq]; exact Nat.one_le_two_pow

private theorem SPNodeSize_ghat_pos (x0 i : ℕ) : 1 ≤ ghat x0 i :=
  (SPNodeSize_Khat_pos x0 i).trans (Khat_le_ghat x0 i)

private theorem SPNodeSize_ghat_le_succ (x0 i : ℕ) : ghat x0 i ≤ Khat x0 (i + 1) := by
  rw [Khat_succ]
  exact Nat.le_mul_of_pos_right _ (SPNodeSize_ghat_pos x0 i)

private theorem SPNodeSize_Khat_mono (x0 : ℕ) {i i' : ℕ} (h : i ≤ i') : Khat x0 i ≤ Khat x0 i' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans ((Khat_le_ghat x0 _).trans (SPNodeSize_ghat_le_succ x0 _))

private theorem SPNodeSize_kk_ge (x0 : ℕ) : ∀ j, j ≤ kk x0 j + 1
  | 0 => by simp
  | j + 1 => by
    have := SPNodeSize_kk_ge x0 j
    simp only [kk]
    omega

private theorem SPNodeSize_two_pow_le (x0 j : ℕ) : 2 ^ j ≤ 2 * Khat x0 j := by
  rw [Khat_eq, ← pow_succ']
  exact SPNodeSize_pow_mono (by have := SPNodeSize_kk_ge x0 j; omega)

private theorem SPNodeSize_j_le (x0 j : ℕ) : j + 1 ≤ 2 * Khat x0 j := by
  have := SPNodeSize_two_pow_le x0 j
  have : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
  omega

private theorem SPNodeSize_ghat_le (x0 j : ℕ) : ghat x0 j ≤ 8 * 2 ^ x0 * Khat x0 j ^ 4 := by
  unfold ghat
  have h1 := SPNodeSize_two_pow_le x0 j
  have h2 : 2 ^ (3 * j + x0) = (2 ^ j) ^ 3 * 2 ^ x0 := by rw [← pow_mul, ← pow_add]; ring_nf
  rw [h2]
  have h3 : (2 ^ j) ^ 3 ≤ (2 * Khat x0 j) ^ 3 := Nat.pow_le_pow_left h1 3
  calc (2 ^ j) ^ 3 * 2 ^ x0 * Khat x0 j ≤ (2 * Khat x0 j) ^ 3 * 2 ^ x0 * Khat x0 j := by gcongr
    _ = 8 * 2 ^ x0 * Khat x0 j ^ 4 := by ring

private theorem SPNodeSize_maxWidth_ge_one (S : Shape) (hS : S.Reduced) : 1 ≤ S.maxWidth := by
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

private theorem SPNodeSize_totalWidth_nonneg (S : Shape) (hS : S.Reduced) : 0 ≤ S.totalWidth := by
  obtain ⟨-, -, hd, -⟩ := hS
  unfold Shape.totalWidth Shape.cwidth
  apply Finset.sum_nonneg; intro c _
  apply Finset.sum_nonneg; intro y _
  unfold Shape.width
  apply Real.logb_nonneg (by norm_num)
  exact_mod_cast (show 1 ≤ S.dom y by have := hd y; omega)

private theorem SPNodeSize_firstTrue (p : ℕ → Bool) (N : ℕ) :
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

private theorem SPNodeSize_jSel_false (x0 j : ℕ) (sd : SData) (h : jSel x0 sd = some j) :
    levLt sd (Khat x0 j) = false := by
  unfold jSel at h
  split at h
  · simp at h
  rename_i h0
  simp only [Option.some.injEq] at h
  cases j with
  | zero => simpa using h0
  | succ i =>
    have := SPNodeSize_firstTrue (fun i => levLt sd (Khat x0 (i + 1)))
      (Nat.size (Nat.size (Dtot sd)) + 1) i (by omega)
    simpa using this

private theorem SPNodeSize_Ktop (x0 j : ℕ) (S : Shape) (hS : S.Reduced)
    (h : jSel x0 (sdata S) = some j) : Khat x0 j ≤ descLen S := by
  have h1 := SPNodeSize_jSel_false x0 j _ h
  have h2 : ¬ (S.totalWidth / S.maxWidth < (Khat x0 j : ℝ) ^ 30) := by
    rw [← levLt_iff S hS]; simp [h1]
  have hB := SPNodeSize_maxWidth_ge_one S hS
  have hL := SPNodeSize_totalWidth_nonneg S hS
  have h3 : S.totalWidth / S.maxWidth ≤ S.totalWidth := div_le_self hL hB
  have h4 := (descLen_bounds S).2.2
  have h5 : ((Khat x0 j ^ 30 : ℕ) : ℝ) ≤ ((descLen S ^ 2 : ℕ) : ℝ) := by
    push_cast; linarith
  have h6 : Khat x0 j ^ 30 ≤ descLen S ^ 2 := by exact_mod_cast h5
  have h7 := SPNodeSize_Khat_pos x0 j
  have h8 : Khat x0 j ^ 2 ≤ Khat x0 j ^ 30 := Nat.pow_le_pow_right h7 (by norm_num)
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 (h8.trans h6)

/-! ### The pieces table -/

private theorem SPNodeSize_hom (M : ℕ) (inv : ℕ → ℕ) (hinv : ∀ k, inv k % M = inv k) (K : ℕ) :
    (modOps M inv).Hom (modOps M inv) (· % M) K where
  zero := by simp [modOps]
  one := by simp [modOps]
  add a b := by simp [modOps, Nat.add_mod]
  mul a b := by simp [modOps, Nat.mul_mod]
  neg a := by simp [modOps]
  nat k := by simp [modOps]
  inv k _ _ := by simp [modOps, hinv]

private theorem SPNodeSize_MC_pos (c1 lam : ℕ) : 0 < MC c1 lam := by unfold MC; omega

/-- Every computed value is a residue. -/
private theorem SPNodeSize_vals (c1 lam : ℕ) :
    let A := modOps (MC c1 lam) (invMod c1 lam)
    let h := hchC lam
    let ht := hTab A (4 * h)
    let et := eTab A (4 * h)
    (∀ θ x y u v, AC A h ht et θ x y u v < MC c1 lam) ∧
    (∀ θ a b ℓ, frC A h ht et θ a b ℓ < MC c1 lam) ∧
    (∀ θ a b ℓ, hrC A h ht et θ a b ℓ < MC c1 lam) ∧
    (∀ θ a b ℓ, fcC A h ht et θ a b ℓ < MC c1 lam) ∧
    (∀ θ a b ℓ, hcC A h ht et θ a b ℓ < MC c1 lam) := by
  intro A h ht et
  have hf := SPNodeSize_hom (MC c1 lam) (invMod c1 lam) (fun k => by unfold invMod; simp)
    (4 * h)
  have e1 : ht.map (List.map (· % MC c1 lam)) = ht := hf.map_hTab (4 * h) le_rfl
  have e2 : et.map (List.map (· % MC c1 lam)) = et := hf.map_eTab (4 * h) le_rfl
  have hM := SPNodeSize_MC_pos c1 lam
  have key : ∀ v : ℕ, v % MC c1 lam = v → v < MC c1 lam := fun v hv => hv ▸ Nat.mod_lt _ hM
  refine ⟨fun θ x y u v => key _ ?_, fun θ a b ℓ => key _ ?_, fun θ a b ℓ => key _ ?_,
    fun θ a b ℓ => key _ ?_, fun θ a b ℓ => key _ ?_⟩
  · have := hf.map_AC h ht et θ x y u v; rw [e1, e2] at this; exact this
  · have := hf.map_frC h ht et θ a b ℓ; rw [e1, e2] at this; exact this
  · have := hf.map_hrC h ht et θ a b ℓ; rw [e1, e2] at this; exact this
  · have := hf.map_fcC h ht et θ a b ℓ; rw [e1, e2] at this; exact this
  · have := hf.map_hcC h ht et θ a b ℓ; rw [e1, e2] at this; exact this

private theorem SPNodeSize_signed (M v : ℕ) (hv : v < M) : (signedOf M v).natAbs ≤ M := by
  unfold signedOf
  split_ifs <;> omega

private theorem SPNodeSize_facTab_mem (N B : ℕ) (c : ℕ → ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℤ) (M : ℕ)
    (hF : ∀ θ a b ℓ, (F θ a b ℓ).natAbs ≤ M) : ∀ r ∈ facTab N B c F, ∀ x ∈ r, x.natAbs ≤ M := by
  intro r hr x hx
  unfold facTab at hr
  simp only [List.mem_map, List.mem_range] at hr
  obtain ⟨θ, -, rfl⟩ := hr
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx
  obtain ⟨a, -, b, -, ℓ, -, rfl⟩ := hx
  exact hF θ a b ℓ

private theorem SPNodeSize_facTab_len (N B : ℕ) (c : ℕ → ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℤ) (L : ℕ)
    (hc : ∀ θ < N, B * (B * 2 ^ c θ) ≤ L) : ∀ r ∈ facTab N B c F, r.length ≤ L := by
  intro r hr
  unfold facTab at hr
  simp only [List.mem_map, List.mem_range] at hr
  obtain ⟨θ, hθ, rfl⟩ := hr
  simpa [List.length_flatMap] using hc θ hθ

private theorem SPNodeSize_flatMap_len {β : Type} (n B : ℕ) (f : ℕ → List β)
    (hf : ∀ i < n, (f i).length ≤ B) : ((List.range n).flatMap f).length ≤ n * B := by
  rw [List.length_flatMap]
  have := List.sum_le_length_nsmul (((List.range n).map fun i => (f i).length)) B (by
    intro y hy; obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy; exact hf i (List.mem_range.1 hi))
  simpa using this

private theorem SPNodeSize_clog (n : ℕ) : 2 ^ Nat.clog 2 n ≤ 2 * n + 1 := by
  rcases Nat.lt_or_ge 1 n with h | h
  · have h1 := Nat.pow_pred_clog_lt_self 2 h
    have h2 : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) h
    have h3 : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n).pred := by
      rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos h2).symm
    omega
  · have : Nat.clog 2 n = 0 := Nat.clog_of_right_le_one h 2
    rw [this]; omega

private def SPNodeSize_NB (cH Λ : ℕ) : ℕ := 4 * cH * Λ ^ 2 + 1
private def SPNodeSize_RB (cH cP Λ : ℕ) : ℕ := (2 * cH * Λ ^ 2 + 1) * Λ ^ cP
private def SPNodeSize_BM (cH c1 Λ : ℕ) : ℕ := SPNodeSize_NB cH Λ ^ 2 * (Λ ^ c1 + 2) + 1
private def SPNodeSize_IL (cH cP Λ : ℕ) : ℕ := Λ ^ 4 * (2 * SPNodeSize_RB cH cP Λ + 1)
private def SPNodeSize_ST (cH cP c1 Λ : ℕ) : ℕ :=
  2 * Λ + 1 + (SPNodeSize_NB cH Λ + 2) +
    2 * (SPNodeSize_NB cH Λ * (2 * SPNodeSize_RB cH cP Λ + 4) + 1) +
    5 * (SPNodeSize_NB cH Λ * (SPNodeSize_IL cH cP Λ * (SPNodeSize_BM cH c1 Λ + 3) + 2) + 1)

/-- The bounds on a pieces table. -/
private theorem SPNodeSize_tab (cH cP c1 : ℕ) (hcH : ∀ lam : ℕ, 1 ≤ lam → hchC lam ≤ cH * lam ^ 2)
    (hcP : ∀ lam : ℕ, 1 ≤ lam → ∀ E ≤ 4 * RingCSP.Rcsp.Pc.hch lam + 1, (partsL E).length ≤ 2 ^ (cP * lam))
    (lam Λ : ℕ) (h1 : 1 ≤ lam) (h2 : 2 ^ lam ≤ Λ) :
    (piecesTab c1 lam).lam = lam ∧ (piecesTab c1 lam).N ≤ SPNodeSize_NB cH Λ ∧
      MC c1 lam ≤ 2 ^ SPNodeSize_BM cH c1 Λ ∧
      (∀ r ∈ (piecesTab c1 lam).A, ∀ x ∈ r, x.natAbs ≤ MC c1 lam) ∧
      (∀ r ∈ (piecesTab c1 lam).fr, ∀ x ∈ r, x.natAbs ≤ MC c1 lam) ∧
      (∀ r ∈ (piecesTab c1 lam).hr, ∀ x ∈ r, x.natAbs ≤ MC c1 lam) ∧
      (∀ r ∈ (piecesTab c1 lam).fc, ∀ x ∈ r, x.natAbs ≤ MC c1 lam) ∧
      (∀ r ∈ (piecesTab c1 lam).hc, ∀ x ∈ r, x.natAbs ≤ MC c1 lam) ∧
      size (piecesTab c1 lam) ≤ SPNodeSize_ST cH cP c1 Λ := by
  have hlΛ : lam ≤ Λ := (Nat.lt_two_pow_self).le.trans h2
  have hhe : hchC lam = RingCSP.Rcsp.Pc.hch lam := hchC_eq lam
  set h := hchC lam with hdef
  have hh : h ≤ cH * Λ ^ 2 :=
    (hcH lam h1).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlΛ 2))
  have hP : 2 ^ (cP * lam) ≤ Λ ^ cP := by
    rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left h2 _
  have hparts : ∀ E ≤ 4 * h + 1, (partsL E).length ≤ Λ ^ cP := fun E hE =>
    (hcP lam h1 E (by rw [← hhe]; exact hE)).trans hP
  have hNB : 4 * h + 1 ≤ SPNodeSize_NB cH Λ := by
    unfold SPNodeSize_NB; have : 4 * cH * Λ ^ 2 = 4 * (cH * Λ ^ 2) := by ring
    omega
  have hRB : (2 * h + 1) * Λ ^ cP ≤ SPNodeSize_RB cH cP Λ := by
    unfold SPNodeSize_RB; have : 2 * cH * Λ ^ 2 = 2 * (cH * Λ ^ 2) := by ring
    exact Nat.mul_le_mul_right _ (by omega)
  have hrow : ∀ θ < 4 * h + 1, (rowL h ((θ : ℤ) - 2 * h)).length ≤ SPNodeSize_RB cH cP Λ := by
    intro θ hθ
    refine le_trans ?_ hRB
    unfold rowL
    apply SPNodeSize_flatMap_len
    intro i hi
    split_ifs with hs
    · rw [List.length_map]; exact hparts _ (by omega)
    · simp
  have hcol : ∀ θ < 4 * h + 1, (colL h ((θ : ℤ) - 2 * h)).length ≤ SPNodeSize_RB cH cP Λ := by
    intro θ hθ
    refine le_trans ?_ hRB
    unfold colL
    apply SPNodeSize_flatMap_len
    intro i hi
    split_ifs with hs
    · rw [List.length_map]; exact hparts _ (by omega)
    · simp
  -- the modulus
  have hMC : MC c1 lam ≤ 2 ^ SPNodeSize_BM cH c1 Λ := by
    unfold MC DC NC SPNodeSize_BM
    rw [← hdef]
    have e1 : (4 * h + 1).factorial ≤ 2 ^ ((4 * h + 1) * (4 * h + 1)) := by
      refine (Nat.factorial_le_pow _).trans ?_
      rw [pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    have e2 : 2 ^ (c1 * lam) ≤ Λ ^ c1 := by
      rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left h2 _
    have e3 : (4 * h + 1) * (4 * h + 1) ≤ SPNodeSize_NB cH Λ ^ 2 := by
      rw [← pow_two]; exact Nat.pow_le_pow_left hNB 2
    have e4 : (4 * h + 1).factorial ^ (2 ^ (c1 * lam) + 2) ≤
        2 ^ (SPNodeSize_NB cH Λ ^ 2 * (Λ ^ c1 + 2)) := by
      refine (Nat.pow_le_pow_left e1 _).trans ?_
      rw [← pow_mul]
      exact SPNodeSize_pow_mono (Nat.mul_le_mul e3 (by omega))
    have : 1 ≤ 2 ^ (SPNodeSize_NB cH Λ ^ 2 * (Λ ^ c1 + 2)) := Nat.one_le_two_pow
    have e5 := pow_succ 2 (SPNodeSize_NB cH Λ ^ 2 * (Λ ^ c1 + 2))
    omega
  obtain ⟨vA, vfr, vhr, vfc, vhc⟩ := SPNodeSize_vals c1 lam
  have hS := fun v hv => SPNodeSize_signed (MC c1 lam) v hv
  have hA : ∀ r ∈ (piecesTab c1 lam).A, ∀ x ∈ r, x.natAbs ≤ MC c1 lam := by
    intro r hr x hx
    simp only [piecesTab, tabOfOps, List.mem_map, List.mem_range] at hr
    obtain ⟨θ, -, rfl⟩ := hr
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx
    obtain ⟨a, -, b, -, u, -, v, -, rfl⟩ := hx
    exact hS _ (vA _ _ _ _ _)
  have hF : ∀ (P : Prop) [Decidable P] (v : ℕ), v < MC c1 lam →
      (if P then signedOf (MC c1 lam) v else 0).natAbs ≤ MC c1 lam := by
    intro P _ v hv; split_ifs
    · exact hS v hv
    · simp
  have hfr : ∀ r ∈ (piecesTab c1 lam).fr, ∀ x ∈ r, x.natAbs ≤ MC c1 lam :=
    SPNodeSize_facTab_mem _ _ _ _ _ fun θ a b ℓ => hF _ _ (vfr _ _ _ _)
  have hhr : ∀ r ∈ (piecesTab c1 lam).hr, ∀ x ∈ r, x.natAbs ≤ MC c1 lam :=
    SPNodeSize_facTab_mem _ _ _ _ _ fun θ a b ℓ => hF _ _ (vhr _ _ _ _)
  have hfc : ∀ r ∈ (piecesTab c1 lam).fc, ∀ x ∈ r, x.natAbs ≤ MC c1 lam :=
    SPNodeSize_facTab_mem _ _ _ _ _ fun θ a b ℓ => hF _ _ (vfc _ _ _ _)
  have hhc : ∀ r ∈ (piecesTab c1 lam).hc, ∀ x ∈ r, x.natAbs ≤ MC c1 lam :=
    SPNodeSize_facTab_mem _ _ _ _ _ fun θ a b ℓ => hF _ _ (vhc _ _ _ _)
  refine ⟨rfl, hNB, hMC, hA, hfr, hhr, hfc, hhc, ?_⟩
  -- the size
  have hB4 : (2 ^ lam) * ((2 ^ lam) * ((2 ^ lam) * (2 ^ lam))) ≤ SPNodeSize_IL cH cP Λ := by
    unfold SPNodeSize_IL
    have : (2 ^ lam) * ((2 ^ lam) * ((2 ^ lam) * (2 ^ lam))) ≤ Λ * (Λ * (Λ * Λ)) := by
      gcongr
    have e : Λ * (Λ * (Λ * Λ)) = Λ ^ 4 := by ring
    rw [e] at this
    exact this.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hIL : ∀ c : ℕ, 2 ^ c ≤ 2 * SPNodeSize_RB cH cP Λ + 1 →
      2 ^ lam * (2 ^ lam * 2 ^ c) ≤ SPNodeSize_IL cH cP Λ := by
    intro c hc
    unfold SPNodeSize_IL
    have : 2 ^ lam * (2 ^ lam * 2 ^ c) ≤ Λ * (Λ * (2 * SPNodeSize_RB cH cP Λ + 1)) := by gcongr
    have : Λ * Λ ≤ Λ ^ 4 := by
      rcases Nat.eq_zero_or_pos Λ with h0 | h0
      · simp [h0]
      · rw [← pow_two]; exact Nat.pow_le_pow_right h0 (by norm_num)
    nlinarith
  have hent : ∀ l : List (List ℤ), (∀ r ∈ l, ∀ x ∈ r, x.natAbs ≤ MC c1 lam) →
      l.length ≤ SPNodeSize_NB cH Λ → (∀ r ∈ l, r.length ≤ SPNodeSize_IL cH cP Λ) →
      size l ≤ SPNodeSize_NB cH Λ * (SPNodeSize_IL cH cP Λ * (SPNodeSize_BM cH c1 Λ + 3) + 2)
        + 1 := by
    intro l hl hlen hr
    have := SPNodeSize_size_list_le l (SPNodeSize_IL cH cP Λ * (SPNodeSize_BM cH c1 Λ + 3) + 1)
      _ (fun r hr' => SPNodeSize_size_list_le r (SPNodeSize_BM cH c1 Λ + 2) _
        (fun x hx => SPNodeSize_size_int x _ ((hl r hr' x hx).trans hMC)) (hr r hr')) hlen
    exact this
  have hlenN : ∀ {β : Type} (f : ℕ → β), ((List.range (4 * h + 1)).map f).length ≤
      SPNodeSize_NB cH Λ := fun f => by simpa using hNB
  have s1 := hent _ hA (hlenN _) (by
    intro r hr
    simp only [piecesTab, tabOfOps, List.mem_map, List.mem_range] at hr
    obtain ⟨θ, -, rfl⟩ := hr
    simpa [List.length_flatMap] using hB4)
  have hcr : ∀ θ < 4 * h + 1, 2 ^ Nat.clog 2 (rowL h ((θ : ℤ) - 2 * h)).length ≤
      2 * SPNodeSize_RB cH cP Λ + 1 := fun θ hθ =>
    (SPNodeSize_clog _).trans (by have := hrow θ hθ; omega)
  have hcc : ∀ θ < 4 * h + 1, 2 ^ Nat.clog 2 (colL h ((θ : ℤ) - 2 * h)).length ≤
      2 * SPNodeSize_RB cH cP Λ + 1 := fun θ hθ =>
    (SPNodeSize_clog _).trans (by have := hcol θ hθ; omega)
  have s2 := hent _ hfr (hlenN _) (SPNodeSize_facTab_len _ _ _ _ _ fun θ hθ => hIL _ (hcr θ hθ))
  have s3 := hent _ hhr (hlenN _) (SPNodeSize_facTab_len _ _ _ _ _ fun θ hθ => hIL _ (hcr θ hθ))
  have s4 := hent _ hfc (hlenN _) (SPNodeSize_facTab_len _ _ _ _ _ fun θ hθ => hIL _ (hcc θ hθ))
  have s5 := hent _ hhc (hlenN _) (SPNodeSize_facTab_len _ _ _ _ _ fun θ hθ => hIL _ (hcc θ hθ))
  have hclist : ∀ F : ℕ → ℕ, (∀ θ < 4 * h + 1, 2 ^ F θ ≤ 2 * SPNodeSize_RB cH cP Λ + 1) →
      size ((List.range (4 * h + 1)).map F) ≤
        SPNodeSize_NB cH Λ * (2 * SPNodeSize_RB cH cP Λ + 4) + 1 := by
    intro F hF'
    refine SPNodeSize_size_list_le _ (2 * SPNodeSize_RB cH cP Λ + 3) _ ?_ (hlenN _)
    intro x hx
    obtain ⟨θ, hθ, rfl⟩ := List.mem_map.1 hx
    refine SPNodeSize_size_nat _ (2 * SPNodeSize_RB cH cP Λ + 1) ?_
    exact (SPNodeSize_le_two_pow _).trans (SPNodeSize_pow_mono
      ((Nat.lt_two_pow_self (n := F θ)).le.trans (hF' θ (List.mem_range.1 hθ))))
  have s6 := hclist _ hcr
  have s7 := hclist _ hcc
  have s8 := SPNodeSize_size_nat (4 * h + 1) (SPNodeSize_NB cH Λ)
    (hNB.trans (SPNodeSize_le_two_pow _))
  have s9 := SPNodeSize_size_unary lam
  show size (piecesTab c1 lam).rep ≤ _
  simp only [PTab.rep, SPNodeSize_size_prod]
  unfold SPNodeSize_ST
  simp only [piecesTab, tabOfOps] at s1 s2 s3 s4 s5 s6 s7 s8 ⊢
  simp only [← hdef] at s1 s2 s3 s4 s5 ⊢
  have := hlΛ
  omega

/-! ### Parameters and the frame invariant -/

/-- The level of the root (`0` for the brute-force root). -/
private def SPNodeSize_j (x0 : ℕ) (S : Shape) : ℕ := (jSel x0 (sdata S)).getD 0

/-- `K̂_j`. -/
private def SPNodeSize_Kt (x0 : ℕ) (S : Shape) : ℕ := Khat x0 (SPNodeSize_j x0 S)

private def SPNodeSize_V (x0 l : ℕ) : ℕ := 20 ^ (l + 1) * Khat x0 l ^ 10

private def SPNodeSize_Q (x0 : ℕ) (S : Shape) : ℕ :=
  (SPNodeSize_Kt x0 S ^ 12 * descLen S ^ 4 + 1) * SPNodeSize_V x0 (SPNodeSize_j x0 S)

/-- The pad of the root. -/
private def SPNodeSize_pad (x0 cp : ℕ) (S : Shape) : List Unit := padTop x0 cp (SPNodeSize_j x0 S)

/-- The level lists below the root. -/
private def SPNodeSize_ksL (x0 : ℕ) : ℕ → List SLevel
  | 0 => []
  | l + 1 => ksS x0 l

private theorem SPNodeSize_ksL_succ (x0 l : ℕ) :
    SPNodeSize_ksL x0 (l + 1) = (Khat x0 l, ghat x0 l, lam0 x0 l) :: SPNodeSize_ksL x0 l := by
  cases l with
  | zero => simp [SPNodeSize_ksL, ksS]
  | succ l => simp [SPNodeSize_ksL, ksS, List.range_succ]

private theorem SPNodeSize_V_pos (x0 l : ℕ) : 1 ≤ SPNodeSize_V x0 l := by
  unfold SPNodeSize_V
  have := SPNodeSize_Khat_pos x0 l
  have : 1 ≤ 20 ^ (l + 1) := Nat.one_le_pow _ _ (by norm_num)
  have : 1 ≤ Khat x0 l ^ 10 := Nat.one_le_pow _ _ (by omega)
  nlinarith

private theorem SPNodeSize_Kt_pos (x0 : ℕ) (S : Shape) : 1 ≤ SPNodeSize_Kt x0 S :=
  SPNodeSize_Khat_pos x0 _

private theorem SPNodeSize_lam0_pos (x0 i : ℕ) : 1 ≤ lam0 x0 i := by
  unfold lam0; exact Nat.one_le_two_pow

private theorem SPNodeSize_lam0_mono (x0 : ℕ) {i i' : ℕ} (h : i ≤ i') : lam0 x0 i ≤ lam0 x0 i' := by
  unfold lam0; exact SPNodeSize_pow_mono (by omega)

/-- Bounds on a pieces table. -/
private def SPNodeSize_TabOK (E : ℕ) (t : PTab) : Prop :=
  t.N ≤ E ∧ size t ≤ E ∧ (∀ r ∈ t.A, ∀ x ∈ r, x.natAbs ≤ 2 ^ E) ∧
    (∀ r ∈ t.fr, ∀ x ∈ r, x.natAbs ≤ 2 ^ E) ∧ (∀ r ∈ t.hr, ∀ x ∈ r, x.natAbs ≤ 2 ^ E) ∧
    (∀ r ∈ t.fc, ∀ x ∈ r, x.natAbs ≤ 2 ^ E) ∧ (∀ r ∈ t.hc, ∀ x ∈ r, x.natAbs ≤ 2 ^ E)

private theorem SPNodeSize_TabOK_default (E : ℕ) (hE : 9 ≤ E) :
    SPNodeSize_TabOK E (default : PTab) := by
  have h : size (default : PTab) = 9 := by rfl
  refine ⟨Nat.zero_le _, by omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact fun r hr => by simp [show (default : PTab).A = [] from rfl,
      show (default : PTab).fr = [] from rfl, show (default : PTab).hr = [] from rfl,
      show (default : PTab).fc = [] from rfl, show (default : PTab).hc = [] from rfl] at hr

/-- What the bound `W` has to dominate (`E` bounds the pieces tables). -/
private def SPNodeSize_WOK (c1 cp x0 : ℕ) (S : Shape) (E W : ℕ) : Prop :=
  SPNodeSize_Kt x0 S ^ 2 * SPNodeSize_Q x0 S ≤ W ∧ SPNodeSize_Kt x0 S ^ 7 ≤ W ∧
  descLen S * descLen S + descLen S + 2 * SPNodeSize_Kt x0 S ^ 4 ≤ W ∧
  size (sdata S) ≤ W ∧ ghat x0 (SPNodeSize_j x0 S) ≤ W ∧ lam0 x0 (SPNodeSize_j x0 S) ≤ W ∧
  size (SPNodeSize_pad x0 cp S) ≤ W ∧
  E * (SPNodeSize_Kt x0 S ^ 4 * (SPNodeSize_Q x0 S + 1)) ≤ W ∧ 9 ≤ E ∧
  ∀ lam, 1 ≤ lam → lam ≤ lam0 x0 (SPNodeSize_j x0 S - 1) → SPNodeSize_TabOK E (piecesTab c1 lam)

/-- The invariant of a frame at level `l` (context `ctx` below it). -/
private def SPNodeSize_FrOK (c1 cp x0 : ℕ) (S : Shape) (l : ℕ) (fr : SFrame) (ctx : SCtx) :
    Prop :=
  (∃ β, (∀ u v, fr.bD u v ≤ 2 ^ β) ∧
    (fr.g ^ 2 * fr.bN ^ 2 * β + 1) * SPNodeSize_V x0 l ≤ SPNodeSize_Q x0 S) ∧
  1 ≤ fr.g ∧ fr.g ≤ SPNodeSize_Kt x0 S ^ 6 ∧ fr.K ≤ SPNodeSize_Kt x0 S ∧
  fr.bN ≤ descLen S + 2 * SPNodeSize_Kt x0 S ^ 4 ∧ l ≤ SPNodeSize_j x0 S ∧
  (∀ x ∈ fr.pi, x ≤ 2 ^ (SPNodeSize_Kt x0 S ^ 7)) ∧
  match fr with
  | .gen sd _ _ => sd = sdata S ∧ ctx = []
  | .amp T s st _ pi => pi.length = ghat x0 l ∧ l + 1 ≤ SPNodeSize_j x0 S ∧
      ∃ fr' ctx', ctx = fr' :: ctx' ∧ T = tableOf fr'.K fr'.d ∧
        st = stabOf c1 cp (SPNodeSize_pad x0 cp S) (lamFrS fr') (lam0 x0 l) ∧
        s < st.NC ^ nRect (ghat x0 l)

/-- The invariant of a context whose head is at level `l`. -/
private def SPNodeSize_CtxOK (c1 cp x0 : ℕ) (S : Shape) : ℕ → SCtx → Prop
  | _, [] => False
  | l, fr :: ctx => SPNodeSize_FrOK c1 cp x0 S l fr ctx ∧
      (ctx = [] ∨ SPNodeSize_CtxOK c1 cp x0 S (l + 1) ctx)

private theorem SPNodeSize_frame_d (c1 cp x0 : ℕ) (S : Shape) (l : ℕ) (fr : SFrame) (ctx : SCtx)
    (h : SPNodeSize_FrOK c1 cp x0 S l fr ctx) :
    ∃ b, (∀ A B, fr.d A B ≤ 2 ^ b) ∧ (∀ a c, fr.lineD a c ≤ 2 ^ b) ∧
      (b + 1) * SPNodeSize_V x0 l ≤ SPNodeSize_Q x0 S := by
  obtain ⟨⟨β, hβ, hQ⟩, hg, -⟩ := h
  refine ⟨fr.g ^ 2 * fr.bN ^ 2 * β, ?_, ?_, hQ⟩
  · intro A B
    have := SPNodeSize_cdProd_le fr.g fr.lineD fr.piF A B (fr.bN ^ 2 * β) (fun a c =>
      SPNodeSize_cdProd_le fr.bN fr.bD fr.mu a c β hβ)
    rw [← mul_assoc] at this
    exact this
  · intro a c
    refine (SPNodeSize_cdProd_le fr.bN fr.bD fr.mu a c β hβ).trans (SPNodeSize_pow_mono ?_)
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by positivity)

private theorem SPNodeSize_frame_dQ (c1 cp x0 : ℕ) (S : Shape) (l : ℕ) (fr : SFrame)
    (ctx : SCtx) (h : SPNodeSize_FrOK c1 cp x0 S l fr ctx) :
    ∃ b, (∀ A B, fr.d A B ≤ 2 ^ b) ∧ (∀ a c, fr.lineD a c ≤ 2 ^ b) ∧
      b + 1 ≤ SPNodeSize_Q x0 S := by
  obtain ⟨b, h1, h2, h3⟩ := SPNodeSize_frame_d c1 cp x0 S l fr ctx h
  refine ⟨b, h1, h2, ?_⟩
  have := SPNodeSize_V_pos x0 l
  nlinarith

private theorem SPNodeSize_gen_ok (c1 cp x0 : ℕ) (S : Shape) (k : ℕ)
    (hk : k < SPNodeSize_Kt x0 S ^ (SPNodeSize_Kt x0 S ^ 6)) :
    SPNodeSize_FrOK c1 cp x0 S (SPNodeSize_j x0 S)
      (genFrameS (sdata S) (SPNodeSize_Kt x0 S) k) [] := by
  set K := SPNodeSize_Kt x0 S with hK
  set D := descLen S
  have hK1 : 1 ≤ K := SPNodeSize_Kt_pos x0 S
  have hg : (genFrameS (sdata S) K k).g = K ^ 6 := by
    simp [genFrameS, SFrame.g, SFrame.pi, listOf]
  have hbN : (genFrameS (sdata S) K k).bN ≤ D := by
    simp only [genFrameS, SFrame.bN]
    exact (SPNodeSize_sd S).2.2.2.1
  refine ⟨⟨D * D, ?_, ?_⟩, ?_, ?_, ?_, ?_, le_rfl, ?_, rfl, rfl⟩
  · intro u v
    exact SPNodeSize_edgeS_le S u v
  · rw [hg]
    unfold SPNodeSize_Q
    rw [← hK]
    apply Nat.mul_le_mul_right
    have h1 : (genFrameS (sdata S) K k).bN ^ 2 ≤ D ^ 2 := Nat.pow_le_pow_left hbN 2
    calc (K ^ 6) ^ 2 * (genFrameS (sdata S) K k).bN ^ 2 * (D * D) + 1
        ≤ (K ^ 6) ^ 2 * D ^ 2 * (D * D) + 1 := by gcongr
      _ = K ^ 12 * D ^ 4 + 1 := by ring
  · rw [hg]; exact Nat.one_le_pow _ _ hK1
  · rw [hg]
  · exact le_rfl
  · have : 2 * K ^ 4 ≥ 0 := Nat.zero_le _
    omega
  · intro x hx
    simp only [genFrameS, SFrame.pi] at hx
    refine (SPNodeSize_listOf_le _ _ k (fun i => SPNodeSize_mrDigit_le _ _ _) x hx).trans ?_
    refine hk.le.trans ?_
    calc K ^ (K ^ 6) ≤ (2 ^ K) ^ (K ^ 6) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (K ^ 7) := by rw [← pow_mul]; ring_nf

private theorem SPNodeSize_amp_arith (g K b I : ℕ) (hg : 1 ≤ g) (hK : K ≤ g) (n : ℕ)
    (hn : 4 * n ≤ g ^ 4) :
    (g ^ 2 * (g * g + 2 * n) ^ 2 * (2 * b + 2) + 1) * (20 ^ (I + 1) * K ^ 10) ≤
      (b + 1) * (20 ^ (I + 1 + 1) * (g * g) ^ 10) := by
  have h1 : g * g ≤ g ^ 4 := by
    rw [← pow_two]; exact Nat.pow_le_pow_right hg (by norm_num)
  have h2 : g * g + 2 * n ≤ 2 * g ^ 4 := by omega
  have h3 : 1 ≤ g ^ 10 := Nat.one_le_pow _ _ hg
  have h4 : K ^ 10 ≤ g ^ 10 := Nat.pow_le_pow_left hK 10
  calc (g ^ 2 * (g * g + 2 * n) ^ 2 * (2 * b + 2) + 1) * (20 ^ (I + 1) * K ^ 10)
      ≤ (g ^ 2 * (2 * g ^ 4) ^ 2 * (2 * b + 2) + g ^ 10 * (b + 1)) * (20 ^ (I + 1) * g ^ 10) := by
        gcongr
        nlinarith
    _ = 9 * g ^ 10 * (b + 1) * (20 ^ (I + 1) * g ^ 10) := by ring
    _ ≤ 20 * g ^ 10 * (b + 1) * (20 ^ (I + 1) * g ^ 10) := by gcongr; norm_num
    _ = (b + 1) * (20 ^ (I + 1 + 1) * (g * g) ^ 10) := by ring

private theorem SPNodeSize_amp_ok (c1 cp x0 : ℕ) (S : Shape) (i : ℕ) (st : STab) (s k : ℕ)
    (fr : SFrame) (ctx : SCtx) (hctx : SPNodeSize_CtxOK c1 cp x0 S (i + 1) (fr :: ctx))
    (hst : st = stabOf c1 cp (SPNodeSize_pad x0 cp S) (lamFrS fr) (lam0 x0 i))
    (hs : s < st.NC ^ nRect (ghat x0 i)) (hk : k < Khat x0 i ^ ghat x0 i) :
    SPNodeSize_FrOK c1 cp x0 S i (ampFrameS (SPNodeSize_ksL x0 (i + 1)) st s fr k)
      (fr :: ctx) := by
  rw [SPNodeSize_ksL_succ]
  simp only [ampFrameS, hK, hG, List.headD_cons]
  set g := ghat x0 i with hgdef
  set K := Khat x0 i with hKdef
  have hfr := hctx.1
  obtain ⟨b, hd, -, hbQ⟩ := SPNodeSize_frame_d c1 cp x0 S (i + 1) fr ctx hfr
  have hij : i + 1 ≤ SPNodeSize_j x0 S := hfr.2.2.2.2.2.1
  have hg1 : 1 ≤ g := SPNodeSize_ghat_pos x0 i
  have hgK : g ≤ SPNodeSize_Kt x0 S :=
    (SPNodeSize_ghat_le_succ x0 i).trans (SPNodeSize_Khat_mono x0 hij)
  have hKK : K ≤ SPNodeSize_Kt x0 S := SPNodeSize_Khat_mono x0 (by omega)
  have hKg : K ≤ g := Khat_le_ghat x0 i
  have hKt1 := SPNodeSize_Kt_pos x0 S
  have hT : ∀ x y, tbl (tableOf fr.K fr.d) x y ≤ 2 ^ b := SPNodeSize_tbl_le _ _ _ hd
  have hlam : lamFrS fr ≤ b + 1 := SPNodeSize_lamFr_le fr b hd
  have hn := nRect_le g
  have hpiL : (listOf g (groupMap g K k)).length = g := SPNodeSize_listOf_length _ _
  have hstl : st.lam = lamFrS fr := by rw [hst]; rfl
  refine ⟨⟨2 * b + 2, ?_, ?_⟩, ?_, ?_, ?_, ?_, by omega, ?_, hpiL, hij, fr, ctx, rfl, rfl, hst,
    hs⟩
  · intro u v
    simp only [SFrame.bD, hpiL]
    apply SPNodeSize_xszN_le
    · exact Nat.one_le_two_pow
    · intro x y; exact (hT x y).trans (SPNodeSize_pow_mono (by omega))
    · intro q
      unfold rS'
      split_ifs with hc
      · refine SPNodeSize_pow_mono (hc.trans ?_)
        rw [hstl]; omega
      · unfold d1N d2N dcN
        calc tbl _ _ _ * tbl _ _ _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul (hT _ _) (hT _ _)
          _ = 2 ^ (2 * b) := by rw [← pow_add]; ring_nf
          _ ≤ _ := SPNodeSize_pow_mono (by omega)
  · simp only [SFrame.g, SFrame.bN, SFrame.pi, hpiL]
    refine le_trans ?_ hbQ
    unfold SPNodeSize_V
    rw [Khat_succ, ← hgdef, ← hKdef]
    exact SPNodeSize_amp_arith g K b i hg1 hKg (nRect g) hn
  · simp only [SFrame.g, SFrame.pi, hpiL]; exact hg1
  · simp only [SFrame.g, SFrame.pi, hpiL]
    exact hgK.trans (Nat.le_self_pow (by norm_num) _)
  · exact hKK
  · simp only [SFrame.bN, hpiL]
    have h1 : g * g ≤ g ^ 4 := by
      rw [← pow_two]; exact Nat.pow_le_pow_right hg1 (by norm_num)
    have h2 : g ^ 4 ≤ SPNodeSize_Kt x0 S ^ 4 := Nat.pow_le_pow_left hgK 4
    omega
  · intro x hx
    simp only [SFrame.pi] at hx
    refine (SPNodeSize_listOf_le _ _ k (fun i => SPNodeSize_mrDigit_le _ _ _) x hx).trans ?_
    refine hk.le.trans ?_
    calc K ^ g ≤ (2 ^ K) ^ g := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (K * g) := by rw [← pow_mul]
      _ ≤ 2 ^ (SPNodeSize_Kt x0 S ^ 7) := by
        apply SPNodeSize_pow_mono
        calc K * g ≤ SPNodeSize_Kt x0 S * SPNodeSize_Kt x0 S := Nat.mul_le_mul hKK hgK
          _ = SPNodeSize_Kt x0 S ^ 2 := by ring
          _ ≤ _ := Nat.pow_le_pow_right hKt1 (by norm_num)

/-! ### Segment tables -/

private theorem SPNodeSize_seg (lam l0 : ℕ) (h1 : 1 ≤ lam) :
    segLen lam l0 ≤ lam ∧ segLen lam l0 ≤ max 1 l0 ∧ 1 ≤ segLen lam l0 ∧
      nSeg lam (segLen lam l0) ≤ lam ∧
      1 ≤ lam - (nSeg lam (segLen lam l0) - 1) * segLen lam l0 ∧
      lam - (nSeg lam (segLen lam l0) - 1) * segLen lam l0 ≤ segLen lam l0 := by
  have hm1 : 1 ≤ segLen lam l0 := le_max_left _ _
  have hml : segLen lam l0 ≤ lam := max_le h1 (min_le_left _ _)
  have hm0 : segLen lam l0 ≤ max 1 l0 := max_le_max le_rfl (min_le_right _ _)
  generalize segLen lam l0 = μ at hm1 hml hm0 ⊢
  have hns' : nSeg lam μ = max 1 ((lam + μ - 1) / μ) := rfl
  rw [hns']
  have hdm := Nat.div_add_mod (lam + μ - 1) μ
  have hmod := Nat.mod_lt (lam + μ - 1) (show 0 < μ by omega)
  have hql : (lam + μ - 1) / μ ≤ lam := by
    apply Nat.div_le_of_le_mul
    obtain ⟨a, rfl⟩ : ∃ a, μ = a + 1 := ⟨μ - 1, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, lam = c + 1 := ⟨lam - 1, by omega⟩
    rw [show c + 1 + (a + 1) - 1 = c + a + 1 by omega]; nlinarith
  generalize (lam + μ - 1) / μ = q at hdm hql ⊢
  generalize (lam + μ - 1) % μ = r at hdm hmod
  have hq1 : 1 ≤ q := by
    rcases q with _ | q
    · simp at hdm; omega
    · omega
  rw [show max 1 q = q by omega]
  have e : (q - 1) * μ = μ * q - μ := by rw [Nat.sub_one_mul, mul_comm]
  rw [e]
  refine ⟨hml, hm0, hm1, hql, ?_, ?_⟩ <;> omega

private theorem SPNodeSize_tabG (c1 cp x0 : ℕ) (S : Shape) (E W : ℕ)
    (hW : SPNodeSize_WOK c1 cp x0 S E W) (pad : List Unit) (w : ℕ) (h1 : 1 ≤ w)
    (h2 : w ≤ lam0 x0 (SPNodeSize_j x0 S - 1)) : SPNodeSize_TabOK E (tabG c1 cp pad w) := by
  unfold tabG
  split_ifs
  · exact hW.2.2.2.2.2.2.2.2.2 w h1 h2
  · exact SPNodeSize_TabOK_default E hW.2.2.2.2.2.2.2.2.1

/-- The facts about the segment tables. -/
private theorem SPNodeSize_stab (c1 cp x0 : ℕ) (S : Shape) (E W : ℕ)
    (hW : SPNodeSize_WOK c1 cp x0 S E W) (pad : List Unit) (lam l0 : ℕ) (hlam : 1 ≤ lam)
    (hl0 : l0 ≤ lam0 x0 (SPNodeSize_j x0 S - 1)) :
    (stabOf c1 cp pad lam l0).lam = lam ∧ (stabOf c1 cp pad lam l0).mu ≤ lam ∧
      (stabOf c1 cp pad lam l0).ns ≤ lam ∧
      SPNodeSize_TabOK E (stabOf c1 cp pad lam l0).tM ∧
      SPNodeSize_TabOK E (stabOf c1 cp pad lam l0).tL ∧
      ∀ t, SPNodeSize_TabOK E ((stabOf c1 cp pad lam l0).tabAt t) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := SPNodeSize_seg lam l0 hlam
  have hL1 := SPNodeSize_lam0_pos x0 (SPNodeSize_j x0 S - 1)
  have hmu : segLen lam l0 ≤ lam0 x0 (SPNodeSize_j x0 S - 1) := a2.trans (max_le hL1 hl0)
  have hM : SPNodeSize_TabOK E (stabOf c1 cp pad lam l0).tM :=
    SPNodeSize_tabG c1 cp x0 S E W hW pad _ a3 hmu
  have hL : SPNodeSize_TabOK E (stabOf c1 cp pad lam l0).tL :=
    SPNodeSize_tabG c1 cp x0 S E W hW pad _ a5 (a6.trans hmu)
  refine ⟨rfl, a1, a4, hM, hL, fun t => ?_⟩
  unfold STab.tabAt
  split_ifs
  · exact hM
  · exact hL

private theorem SPNodeSize_facf (t : PTab) (l : List (List ℤ)) (c : ℕ → ℕ) (M : ℕ)
    (h : ∀ r ∈ l, ∀ x ∈ r, x.natAbs ≤ M) (θ a b ℓ : ℕ) : (t.facf l c θ a b ℓ).natAbs ≤ M := by
  unfold PTab.facf
  split_ifs
  · exact SPNodeSize_getD_getD_abs l M h _ _
  · simp

private theorem SPNodeSize_Af (t : PTab) (M : ℕ) (h : ∀ r ∈ t.A, ∀ x ∈ r, x.natAbs ≤ M)
    (θ x y u v : ℕ) : (t.Af θ x y u v).natAbs ≤ M := by
  unfold PTab.Af
  split_ifs
  · exact SPNodeSize_getD_getD_abs t.A M h _ _
  · simp

private theorem SPNodeSize_prod_abs (l : List ℤ) (E : ℕ) (h : ∀ x ∈ l, x.natAbs ≤ 2 ^ E) :
    l.prod.natAbs ≤ 2 ^ (E * l.length) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.prod_cons, Int.natAbs_mul, List.length_cons]
    have h1 := h x (by simp)
    have h2 := ih fun y hy => h y (by simp [hy])
    calc x.natAbs * l.prod.natAbs ≤ 2 ^ E * 2 ^ (E * l.length) := Nat.mul_le_mul h1 h2
      _ = 2 ^ (E * (l.length + 1)) := by rw [← pow_add]; ring_nf

private theorem SPNodeSize_tab_abs (t : PTab) (E : ℕ) (h : SPNodeSize_TabOK E t) (θ a b ℓ : ℕ) :
    (gFr t θ a b ℓ).natAbs ≤ 2 ^ E ∧ (gHr t θ a b ℓ).natAbs ≤ 2 ^ E ∧
      (gFc t θ a b ℓ).natAbs ≤ 2 ^ E ∧ (gHc t θ a b ℓ).natAbs ≤ 2 ^ E ∧
      ∀ v, (gA t θ a b ℓ v).natAbs ≤ 2 ^ E := by
  obtain ⟨-, -, hA, hfr, hhr, hfc, hhc⟩ := h
  refine ⟨?_, ?_, ?_, ?_, fun v => ?_⟩
  · unfold gFr; split_ifs
    · exact SPNodeSize_facf _ _ _ _ hfr _ _ _ _
    · simp
  · unfold gHr; split_ifs
    · exact SPNodeSize_facf _ _ _ _ hhr _ _ _ _
    · simp
  · unfold gFc; split_ifs
    · exact SPNodeSize_facf _ _ _ _ hfc _ _ _ _
    · simp
  · unfold gHc; split_ifs
    · exact SPNodeSize_facf _ _ _ _ hhc _ _ _ _
    · simp
  · unfold gA; split_ifs
    · exact SPNodeSize_Af _ _ hA _ _ _ _ _
    · simp

private theorem SPNodeSize_facC (st : STab) (E : ℕ) (rd : PTab → ℕ → ℕ → ℕ → ℕ → ℤ)
    (cf : PTab → ℕ → ℕ) (h : ∀ t θ a b ℓ, (rd (st.tabAt t) θ a b ℓ).natAbs ≤ 2 ^ E)
    (θ a b ℓ : ℕ) : (st.facC rd cf θ a b ℓ).natAbs ≤ 2 ^ (E * st.ns) := by
  unfold STab.facC
  have := SPNodeSize_prod_abs ((List.range st.ns).map fun t =>
    rd (st.tabAt t) (st.dig θ t) (st.sb a t) (st.sb b t) (st.labAt cf θ ℓ t)) E (by
      intro x hx
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
      exact h _ _ _ _ _)
  simpa using this

private theorem SPNodeSize_ACb (st : STab) (E : ℕ)
    (h : ∀ t θ x y u v, (gA (st.tabAt t) θ x y u v).natAbs ≤ 2 ^ E)
    (θ x y u v : ℕ) : (st.AC θ x y u v).natAbs ≤ 2 ^ (E * st.ns) := by
  unfold STab.AC
  have := SPNodeSize_prod_abs ((List.range st.ns).map fun t =>
    gA (st.tabAt t) (st.dig θ t) (st.sb x t) (st.sb y t) (st.sb u t) (st.sb v t)) E (by
      intro z hz
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hz
      exact h _ _ _ _ _ _)
  simpa using this

private theorem SPNodeSize_LR (st : STab) (E L : ℕ) (hns : st.ns ≤ L)
    (hT : ∀ t, SPNodeSize_TabOK E (st.tabAt t)) (T : List (List ℕ)) (g s q : ℕ) (w : ℕ → ℕ) :
    (SNode.ampLS T st s g q w).natAbs ≤ 2 ^ (E * L) ∧
      (SNode.ampRS T st s g q w).natAbs ≤ 2 ^ (E * L) := by
  have hab := fun t => SPNodeSize_tab_abs (st.tabAt t) E (hT t)
  have hmono : 2 ^ (E * st.ns) ≤ 2 ^ (E * L) := SPNodeSize_pow_mono (Nat.mul_le_mul_left _ hns)
  have h1 : (1 : ℕ) ≤ 2 ^ (E * L) := Nat.one_le_two_pow
  have hF := fun rd cf (h : ∀ t θ a b ℓ, (rd (st.tabAt t) θ a b ℓ).natAbs ≤ 2 ^ E) θ a b ℓ =>
    (SPNodeSize_facC st E rd cf h θ a b ℓ).trans hmono
  have hAC := fun θ x y u v => (SPNodeSize_ACb st E
    (fun t θ x y u v => (hab t θ x y u).2.2.2.2 v) θ x y u v).trans hmono
  constructor
  · unfold SNode.ampLS LfS' STab.FrC STab.FcC
    split_ifs
    · exact hF _ _ (fun t θ a b ℓ => (hab t θ a b ℓ).1) _ _ _ _
    · exact hF _ _ (fun t θ a b ℓ => (hab t θ a b ℓ).2.2.1) _ _ _ _
    · simpa using h1
    · simp
  · unfold SNode.ampRS RfS' STab.HrC STab.HcC
    split_ifs
    · exact hF _ _ (fun t θ a b ℓ => (hab t θ a b ℓ).2.1) _ _ _ _
    · exact hF _ _ (fun t θ a b ℓ => (hab t θ a b ℓ).2.2.2.1) _ _ _ _
    · exact hAC _ _ _ _ _
    · exact hAC _ _ _ _ _
    · simp

/-- The number of piece codes. -/
private theorem SPNodeSize_NC (st : STab) (E L G g : ℕ) (hns : st.ns ≤ L)
    (hT : SPNodeSize_TabOK E st.tM ∧ SPNodeSize_TabOK E st.tL) (hg : g ≤ G) :
    st.NC ^ nRect g ≤ 2 ^ (E * (G ^ 4 * L)) := by
  have hNB : st.NB ≤ E := max_le hT.1.1 hT.2.1
  have hn := nRect_le g
  have hg4 : g ^ 4 ≤ G ^ 4 := Nat.pow_le_pow_left hg 4
  unfold STab.NC
  calc (st.NB ^ st.ns) ^ nRect g ≤ ((2 ^ st.NB) ^ st.ns) ^ nRect g :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) _
    _ = 2 ^ (st.NB * (nRect g * st.ns)) := by rw [← pow_mul, ← pow_mul]; ring_nf
    _ ≤ 2 ^ (E * (G ^ 4 * L)) := by
        apply SPNodeSize_pow_mono
        apply Nat.mul_le_mul hNB
        exact Nat.mul_le_mul (by omega) hns

private theorem SPNodeSize_size_stab (st : STab) (E L : ℕ) (hl : st.lam ≤ L) (hm : st.mu ≤ L)
    (hT : SPNodeSize_TabOK E st.tM ∧ SPNodeSize_TabOK E st.tL) :
    size st ≤ 4 * L + 2 + 2 * E := by
  show size (unaryU st.lam) + (size (unaryU st.mu) + (size st.tM.rep + size st.tL.rep)) ≤ _
  rw [SPNodeSize_size_unary, SPNodeSize_size_unary]
  have h1 : size st.tM.rep ≤ E := hT.1.2.1
  have h2 : size st.tL.rep ≤ E := hT.2.2.1
  omega

/-! ### The node invariant -/

private def SPNodeSize_ViewOK (W : ℕ) (z : List ℕ) : Prop := z.length ≤ W ∧ ∀ x ∈ z, x ≤ 2 ^ W

private def SPNodeSize_Inv (c1 cp x0 : ℕ) (S : Shape) (W : ℕ) : SNode → Prop
  | .cst v => v.natAbs ≤ 2 ^ W
  | .ev q => q.1 ≤ descLen S ∧ q.2.length ≤ descLen S ∧
      ∀ x ∈ q.2, x ≤ 2 ^ (descLen S * descLen S)
  | .bfAll sd => sd = sdata S
  | .bfAsg sd φ => sd = sdata S ∧ φ ≤ 2 ^ (descLen S * descLen S)
  | .root ks pad sd => ks = SPNodeSize_ksL x0 (SPNodeSize_j x0 S + 1) ∧
      pad = SPNodeSize_pad x0 cp S ∧ sd = sdata S
  | .znf ks pad ctx => pad = SPNodeSize_pad x0 cp S ∧
      ∃ l, ks = SPNodeSize_ksL x0 l ∧ SPNodeSize_CtxOK c1 cp x0 S l ctx
  | .ampSum ks pad st ctx => pad = SPNodeSize_pad x0 cp S ∧
      ∃ l fr ctx', ks = SPNodeSize_ksL x0 l ∧ ctx = fr :: ctx' ∧
        SPNodeSize_CtxOK c1 cp x0 S l ctx ∧
        st = stabOf c1 cp (SPNodeSize_pad x0 cp S) (lamFrS fr) (hL0 ks)
  | .sigma ks pad st s ctx => (pad = SPNodeSize_pad x0 cp S ∧
      ∃ l fr ctx', ks = SPNodeSize_ksL x0 l ∧ ctx = fr :: ctx' ∧
        SPNodeSize_CtxOK c1 cp x0 S l ctx ∧
        st = stabOf c1 cp (SPNodeSize_pad x0 cp S) (lamFrS fr) (hL0 ks)) ∧
      s < st.NC ^ nRect (hG ks)
  | .bfProd y ctx => (∃ l, SPNodeSize_CtxOK c1 cp x0 S l ctx) ∧ y ≤ 2 ^ W
  | .classSum fr ctx A z => (∃ l, SPNodeSize_CtxOK c1 cp x0 S l (fr :: ctx)) ∧ A ≤ W ∧
      SPNodeSize_ViewOK W z
  | .classProd fr ctx A z y => (∃ l, SPNodeSize_CtxOK c1 cp x0 S l (fr :: ctx)) ∧ A ≤ W ∧
      SPNodeSize_ViewOK W z ∧ y ≤ 2 ^ W
  | .lineSum fr ctx a w => (∃ l, SPNodeSize_CtxOK c1 cp x0 S l (fr :: ctx)) ∧ a ≤ W ∧
      SPNodeSize_ViewOK W w
  | .lineProd fr ctx a w y => (∃ l, SPNodeSize_CtxOK c1 cp x0 S l (fr :: ctx)) ∧ a ≤ W ∧
      SPNodeSize_ViewOK W w ∧ y ≤ 2 ^ W
  | .rtSumS sd c w => sd = sdata S ∧ c ≤ descLen S ∧ SPNodeSize_ViewOK W w

private theorem SPNodeSize_headD_le (x0 : ℕ) (S : Shape) (l : ℕ) (hl : l ≤ SPNodeSize_j x0 S) :
    hK (SPNodeSize_ksL x0 l) ≤ SPNodeSize_Kt x0 S ∧ hG (SPNodeSize_ksL x0 l) ≤ SPNodeSize_Kt x0 S ∧
      hL0 (SPNodeSize_ksL x0 l) ≤ lam0 x0 (SPNodeSize_j x0 S - 1) := by
  cases l with
  | zero => simp [SPNodeSize_ksL, hK, hG, hL0]
  | succ i =>
    rw [SPNodeSize_ksL_succ]
    simp only [hK, hG, hL0, List.headD_cons]
    exact ⟨SPNodeSize_Khat_mono x0 (by omega),
      (SPNodeSize_ghat_le_succ x0 i).trans (SPNodeSize_Khat_mono x0 hl),
      SPNodeSize_lam0_mono x0 (by omega)⟩

private theorem SPNodeSize_misc (c1 cp x0 : ℕ) (S : Shape) (E W : ℕ)
    (hW : SPNodeSize_WOK c1 cp x0 S E W) (l : ℕ) (fr : SFrame) (ctx : SCtx)
    (h : SPNodeSize_FrOK c1 cp x0 S l fr ctx) :
    fr.K ≤ W ∧ fr.g ≤ W ∧ fr.bN ≤ W ∧ l ≤ SPNodeSize_j x0 S ∧
      (∃ b, (∀ A B, fr.d A B ≤ 2 ^ b) ∧ (∀ a c, fr.lineD a c ≤ 2 ^ b) ∧
        SPNodeSize_Kt x0 S ^ 2 * b ≤ W ∧ b + 1 ≤ SPNodeSize_Q x0 S) := by
  obtain ⟨hQ, h7, hD, -⟩ := hW
  obtain ⟨-, -, hg, hK, hbN, hl, -⟩ := id h
  have hK1 := SPNodeSize_Kt_pos x0 S
  have p6 : SPNodeSize_Kt x0 S ^ 6 ≤ SPNodeSize_Kt x0 S ^ 7 :=
    Nat.pow_le_pow_right hK1 (by norm_num)
  have p1 : SPNodeSize_Kt x0 S ≤ SPNodeSize_Kt x0 S ^ 6 := Nat.le_self_pow (by norm_num) _
  obtain ⟨b, h1, h2, h3⟩ := SPNodeSize_frame_dQ c1 cp x0 S l fr ctx h
  refine ⟨by omega, by omega, by omega, hl, b, h1, h2, ?_, h3⟩
  exact (Nat.mul_le_mul_left _ (by omega)).trans hQ

/-- The facts about the segment table of a frame (whose frame below is `fr'`). -/
private theorem SPNodeSize_stabF (c1 cp x0 : ℕ) (S : Shape) (E W : ℕ)
    (hW : SPNodeSize_WOK c1 cp x0 S E W) (l : ℕ) (fr' : SFrame) (ctx' : SCtx)
    (hfr : SPNodeSize_FrOK c1 cp x0 S l fr' ctx') (l0 : ℕ)
    (hl0 : l0 ≤ lam0 x0 (SPNodeSize_j x0 S - 1)) (g : ℕ) (hg : g ≤ SPNodeSize_Kt x0 S) :
    (∀ t, SPNodeSize_TabOK E ((stabOf c1 cp (SPNodeSize_pad x0 cp S) (lamFrS fr') l0).tabAt t)) ∧
      (stabOf c1 cp (SPNodeSize_pad x0 cp S) (lamFrS fr') l0).ns ≤ SPNodeSize_Q x0 S ∧
      (stabOf c1 cp (SPNodeSize_pad x0 cp S) (lamFrS fr') l0).NC ^ nRect g ≤ 2 ^ W ∧
      size (stabOf c1 cp (SPNodeSize_pad x0 cp S) (lamFrS fr') l0) ≤ 6 * W + 2 ∧
      E * SPNodeSize_Q x0 S ≤ W := by
  obtain ⟨b, hd, -, hbQ⟩ := SPNodeSize_frame_dQ c1 cp x0 S l fr' ctx' hfr
  have hlam1 : 1 ≤ lamFrS fr' := le_max_left _ _
  have hlam : lamFrS fr' ≤ SPNodeSize_Q x0 S := (SPNodeSize_lamFr_le fr' b hd).trans hbQ
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ :=
    SPNodeSize_stab c1 cp x0 S E W hW (SPNodeSize_pad x0 cp S) _ l0 hlam1 hl0
  have hEW := hW.2.2.2.2.2.2.2.1
  have hK1 := SPNodeSize_Kt_pos x0 S
  have hK4 : 1 ≤ SPNodeSize_Kt x0 S ^ 4 := Nat.one_le_pow _ _ hK1
  have hEQ : E * SPNodeSize_Q x0 S ≤ W := by
    refine le_trans (Nat.mul_le_mul_left _ ?_) hEW
    nlinarith
  have hQW : SPNodeSize_Q x0 S ≤ W := by
    have := hW.1
    have : SPNodeSize_Q x0 S ≤ SPNodeSize_Kt x0 S ^ 2 * SPNodeSize_Q x0 S :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hE9 := hW.2.2.2.2.2.2.2.2.1
  have hEW' : E ≤ W := by
    have : E ≤ E * (SPNodeSize_Kt x0 S ^ 4 * (SPNodeSize_Q x0 S + 1)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    omega
  refine ⟨e6, e3.trans hlam, ?_, ?_, hEQ⟩
  · refine (SPNodeSize_NC _ E (SPNodeSize_Q x0 S) _ g (e3.trans hlam) ⟨e4, e5⟩ hg).trans
      (SPNodeSize_pow_mono ?_)
    refine le_trans ?_ hEW
    apply Nat.mul_le_mul_left
    exact Nat.mul_le_mul_left _ (by omega)
  · have := SPNodeSize_size_stab _ E (SPNodeSize_Q x0 S) (by rw [e1]; exact hlam)
      (e2.trans hlam) ⟨e4, e5⟩
    omega

private theorem SPNodeSize_arity (c1 cp x0 : ℕ) (S : Shape) (E W : ℕ)
    (hW : SPNodeSize_WOK c1 cp x0 S E W) (n : SNode) (h : SPNodeSize_Inv c1 cp x0 S W n) :
    (uTreeS c1 cp).arity n ≤ 2 ^ W := by
  have hW' := hW
  obtain ⟨hQ, h7, hD, -⟩ := hW'
  have hK1 := SPNodeSize_Kt_pos x0 S
  have hWW : W ≤ 2 ^ W := SPNodeSize_le_two_pow W
  have hDD : descLen S * descLen S ≤ W := by omega
  have hK2 : SPNodeSize_Kt x0 S * SPNodeSize_Kt x0 S ≤ W := by
    rw [← pow_two]; exact (Nat.pow_le_pow_right hK1 (by norm_num)).trans h7
  cases n with
  | cst v => simp [uTreeS, SNode.arity]
  | ev q => simp [uTreeS, SNode.arity]
  | bfAll sd =>
    simp only [SPNodeSize_Inv] at h; subst h
    exact (SPNodeSize_domProd_le S).trans (SPNodeSize_pow_mono hDD)
  | bfAsg sd φ =>
    obtain ⟨rfl, -⟩ := h
    simp only [uTreeS, SNode.arity]
    have := (SPNodeSize_sd S).2.2.2.1
    omega
  | root ks pad sd =>
    obtain ⟨rfl, -, -⟩ := h
    simp only [uTreeS, SNode.arity, SPNodeSize_ksL_succ, hK, List.headD_cons]
    calc Khat x0 (SPNodeSize_j x0 S) ^ (Khat x0 (SPNodeSize_j x0 S) ^ 6)
        ≤ (2 ^ SPNodeSize_Kt x0 S) ^ (SPNodeSize_Kt x0 S ^ 6) :=
          Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (SPNodeSize_Kt x0 S ^ 7) := by rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ W := SPNodeSize_pow_mono h7
  | znf ks pad ctx =>
    obtain ⟨-, l, -, hc⟩ := h
    cases ctx with
    | nil => simp [uTreeS, SNode.arity]
    | cons fr ctx =>
      simp only [uTreeS, SNode.arity]
      split_ifs
      · exact Nat.one_le_two_pow
      · obtain ⟨hKW', -, -, -, b, hd, -, hb, -⟩ := SPNodeSize_misc c1 cp x0 S E W hW l fr ctx hc.1
        have hKt := hc.1.2.2.2.1
        refine (SPNodeSize_cdProd_le fr.K fr.d _ 0 0 b hd).trans (SPNodeSize_pow_mono ?_)
        exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hKt 2)).trans hb
  | ampSum ks pad st ctx =>
    obtain ⟨-, l, fr, ctx', rfl, rfl, hc, rfl⟩ := h
    simp only [uTreeS, SNode.arity]
    have hl := hc.1.2.2.2.2.2.1
    obtain ⟨-, hg, hl0⟩ := SPNodeSize_headD_le x0 S l hl
    exact (SPNodeSize_stabF c1 cp x0 S E W hW l fr ctx' hc.1 _ hl0 _ hg).2.2.1
  | sigma ks pad st s ctx =>
    obtain ⟨⟨-, l, fr, ctx', rfl, rfl, hc, -⟩, -⟩ := h
    simp only [uTreeS, SNode.arity]
    have hl := hc.1.2.2.2.2.2.1
    obtain ⟨h1, h2, -⟩ := SPNodeSize_headD_le x0 S l hl
    calc _ ≤ (2 ^ hK (SPNodeSize_ksL x0 l)) ^ hG (SPNodeSize_ksL x0 l) :=
          Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (hK (SPNodeSize_ksL x0 l) * hG (SPNodeSize_ksL x0 l)) := by rw [← pow_mul]
      _ ≤ 2 ^ W := SPNodeSize_pow_mono ((Nat.mul_le_mul h1 h2).trans hK2)
  | bfProd y ctx =>
    obtain ⟨⟨l, hc⟩, -⟩ := h
    cases ctx with
    | nil => simp [uTreeS, SNode.arity]
    | cons fr ctx =>
      simp only [uTreeS, SNode.arity]
      have := (SPNodeSize_misc c1 cp x0 S E W hW l fr ctx hc.1).1
      omega
  | classSum fr ctx A z =>
    obtain ⟨⟨l, hc⟩, -⟩ := h
    simp only [uTreeS, SNode.arity]
    obtain ⟨-, -, -, -, b, hd, -, hb, -⟩ := SPNodeSize_misc c1 cp x0 S E W hW l fr ctx hc.1
    have : b ≤ SPNodeSize_Kt x0 S ^ 2 * b := Nat.le_mul_of_pos_left _ (by positivity)
    exact (hd A A).trans (SPNodeSize_pow_mono (by omega))
  | classProd fr ctx A z y =>
    obtain ⟨⟨l, hc⟩, -⟩ := h
    simp only [uTreeS, SNode.arity]
    have := (SPNodeSize_misc c1 cp x0 S E W hW l fr ctx hc.1).2.1
    have := SPNodeSize_members_length_le fr.g fr.piF A
    omega
  | lineSum fr ctx a w =>
    obtain ⟨⟨l, hc⟩, -⟩ := h
    simp only [uTreeS, SNode.arity]
    obtain ⟨-, -, -, -, b, -, hd, hb, -⟩ := SPNodeSize_misc c1 cp x0 S E W hW l fr ctx hc.1
    have : b ≤ SPNodeSize_Kt x0 S ^ 2 * b := Nat.le_mul_of_pos_left _ (by positivity)
    exact (hd a a).trans (SPNodeSize_pow_mono (by omega))
  | lineProd fr ctx a w y =>
    obtain ⟨⟨l, hc⟩, -⟩ := h
    simp only [uTreeS, SNode.arity]
    have := (SPNodeSize_misc c1 cp x0 S E W hW l fr ctx hc.1).2.2.1
    have := SPNodeSize_members_length_le fr.bN fr.mu a
    omega
  | rtSumS sd c w =>
    obtain ⟨rfl, -⟩ := h
    simp only [uTreeS, SNode.arity]
    exact (SPNodeSize_cProd_le S c).trans (SPNodeSize_pow_mono hDD)

/-! ### The invariant is preserved -/

private theorem SPNodeSize_vertex (c1 cp x0 : ℕ) (S : Shape) (E W : ℕ)
    (hW : SPNodeSize_WOK c1 cp x0 S E W) (l : ℕ) (fr : SFrame) (ctx : SCtx) (v : ℕ)
    (w : List ℕ) (hctx : SPNodeSize_CtxOK c1 cp x0 S l (fr :: ctx)) (hv : v ≤ fr.bN)
    (hw : SPNodeSize_ViewOK W w) :
    SPNodeSize_Inv c1 cp x0 S W (SNode.vertexNode fr ctx v w) := by
  have hfr := hctx.1
  obtain ⟨-, -, hbN, -⟩ := SPNodeSize_misc c1 cp x0 S E W hW l fr ctx hfr
  have hkind := hfr.2.2.2.2.2.2.2
  cases fr with
  | gen sd K pi =>
    obtain ⟨rfl, -⟩ := hkind
    simp only [SNode.vertexNode, SPNodeSize_Inv]
    refine ⟨trivial, hv.trans ?_, hw⟩
    exact (SPNodeSize_sd S).2.2.2.1
  | amp T s st K pi =>
    obtain ⟨-, hl1, fr', ctx', rfl, rfl, rfl, -⟩ := hkind
    have hc' : SPNodeSize_CtxOK c1 cp x0 S (l + 1) (fr' :: ctx') := by
      rcases hctx.2 with h | h
      · simp at h
      · exact h
    have hbN' : pi.length * pi.length ≤ W := by
      refine le_trans ?_ hbN
      simp only [SFrame.bN]; omega
    have hl0 : lam0 x0 l ≤ lam0 x0 (SPNodeSize_j x0 S - 1) := SPNodeSize_lam0_mono x0 (by omega)
    obtain ⟨hT, hns, -, -, hEQ⟩ := SPNodeSize_stabF c1 cp x0 S E W hW (l + 1) fr' ctx' hc'.1
      (lam0 x0 l) hl0 0 (Nat.zero_le _)
    have hLR := SPNodeSize_LR _ E (SPNodeSize_Q x0 S) hns hT
    have hmono : 2 ^ (E * SPNodeSize_Q x0 S) ≤ 2 ^ W := SPNodeSize_pow_mono hEQ
    simp only [SNode.vertexNode]
    split_ifs with h1 h2
    · simp only [SNode.oracleNode, SPNodeSize_Inv]
      refine ⟨⟨l + 1, hc'⟩, hv.trans hbN, ?_, ?_⟩
      · rw [SPNodeSize_listOf_length]; exact hbN'
      · apply SPNodeSize_listOf_le
        intro b
        unfold cellViewN
        split_ifs
        · exact (Nat.mod_le _ _).trans (SPNodeSize_getL_le _ _ hw.2 _)
        · exact (Nat.mod_le _ _).trans (SPNodeSize_getL_le _ _ hw.2 _)
        · exact (Nat.mod_le _ _).trans (SPNodeSize_getL_le _ _ hw.2 _)
        · exact Nat.zero_le _
    · exact (hLR _ _ _ _ _).1.trans hmono
    · exact (hLR _ _ _ _ _).2.trans hmono

private theorem SPNodeSize_step (c1 cp x0 : ℕ) (S : Shape) (E W : ℕ)
    (hW : SPNodeSize_WOK c1 cp x0 S E W) (n : SNode) (h : SPNodeSize_Inv c1 cp x0 S W n)
    (hleaf : ¬ (uTreeS c1 cp).IsLeaf n) (k : ℕ) (hlt : k < (uTreeS c1 cp).arity n) :
    SPNodeSize_Inv c1 cp x0 S W ((uTreeS c1 cp).child n k) := by
  have hkW : k ≤ 2 ^ W := hlt.le.trans (SPNodeSize_arity c1 cp x0 S E W hW n h)
  cases n with
  | cst v => exact absurd (Or.inl rfl) hleaf
  | ev q => exact absurd (Or.inr rfl) hleaf
  | bfAll sd =>
    simp only [SPNodeSize_Inv] at h; subst h
    simp only [uTreeS, SNode.child, SPNodeSize_Inv]
    exact ⟨trivial, hlt.le.trans (SPNodeSize_domProd_le S)⟩
  | bfAsg sd φ =>
    obtain ⟨rfl, hφ⟩ := h
    simp only [uTreeS, SNode.child, SNode.bfQuery, SPNodeSize_Inv]
    simp only [uTreeS, SNode.arity] at hlt
    have := (SPNodeSize_sd S).2.2.2.1
    refine ⟨by omega, by simpa using (SPNodeSize_scope S k).1, ?_⟩
    intro x hx
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
    exact (SPNodeSize_mrDigit_le _ _ _).trans hφ
  | root ks pad sd =>
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [uTreeS, SNode.child, SNode.arity, SPNodeSize_ksL_succ, hK, List.headD_cons,
      List.tail_cons] at hlt ⊢
    exact ⟨rfl, SPNodeSize_j x0 S, rfl, SPNodeSize_gen_ok c1 cp x0 S k hlt, Or.inl rfl⟩
  | znf ks pad ctx =>
    obtain ⟨rfl, l, rfl, hc⟩ := h
    cases ctx with
    | nil => exact absurd hc (by simp [SPNodeSize_CtxOK])
    | cons fr ctx =>
      simp only [uTreeS, SNode.child]
      split_ifs with hA
      · exact ⟨rfl, l, fr, ctx, rfl, rfl, hc, rfl⟩
      · exact ⟨⟨l, hc⟩, hkW⟩
  | ampSum ks pad st ctx =>
    obtain ⟨rfl, l, fr, ctx', rfl, rfl, hc, rfl⟩ := h
    simp only [uTreeS, SNode.child, SNode.arity] at hlt ⊢
    exact ⟨⟨rfl, l, fr, ctx', rfl, rfl, hc, rfl⟩, hlt⟩
  | sigma ks pad st s ctx =>
    obtain ⟨⟨rfl, l, fr, ctx', rfl, rfl, hc, rfl⟩, hs⟩ := h
    cases l with
    | zero =>
      exact absurd (Or.inl (by simp [uTreeS, SNode.kind, sigOKS, SPNodeSize_ksL])) hleaf
    | succ i =>
      simp only [uTreeS, SNode.child, SNode.arity, SPNodeSize_ksL_succ, hK, hG, hL0,
        List.headD_cons, List.tail_cons] at hlt hs ⊢
      refine ⟨rfl, i, rfl, ?_, Or.inr hc⟩
      have := SPNodeSize_amp_ok c1 cp x0 S i _ s k fr ctx' hc rfl hs hlt
      rw [SPNodeSize_ksL_succ] at this
      exact this
  | bfProd y ctx =>
    obtain ⟨⟨l, hc⟩, hy⟩ := h
    cases ctx with
    | nil => exact absurd hc (by simp [SPNodeSize_CtxOK])
    | cons fr ctx =>
      simp only [uTreeS, SNode.child, SNode.oracleNode, SNode.arity, SPNodeSize_Inv] at hlt ⊢
      have hm := SPNodeSize_misc c1 cp x0 S E W hW l fr ctx hc.1
      refine ⟨⟨l, hc⟩, by omega, ?_, ?_⟩
      · rw [SPNodeSize_listOf_length]; exact hm.1
      · exact SPNodeSize_listOf_le _ _ _ fun i =>
          SPNodeSize_mview_le _ _ _ _ _ _ _ _ (fun _ => Nat.zero_le _) hy
  | classSum fr ctx A z =>
    obtain ⟨hc, hA, hz⟩ := h
    simp only [uTreeS, SNode.child, SPNodeSize_Inv]
    exact ⟨hc, hA, hz, hkW⟩
  | classProd fr ctx A z y =>
    obtain ⟨⟨l, hc⟩, -, hz, hy⟩ := h
    simp only [uTreeS, SNode.child, SPNodeSize_Inv]
    have hm := SPNodeSize_misc c1 cp x0 S E W hW l fr ctx hc.1
    refine ⟨⟨l, hc⟩, (SPNodeSize_members_getD_le _ _ _ _).trans hm.2.1, ?_, ?_⟩
    · rw [SPNodeSize_listOf_length]; exact hm.2.1
    · exact SPNodeSize_listOf_le _ _ _ fun i =>
        SPNodeSize_mview_le _ _ _ _ _ _ _ _ (SPNodeSize_getL_le _ _ hz.2) hy
  | lineSum fr ctx a w =>
    obtain ⟨hc, ha, hw⟩ := h
    simp only [uTreeS, SNode.child, SPNodeSize_Inv]
    exact ⟨hc, ha, hw, hkW⟩
  | lineProd fr ctx a w y =>
    obtain ⟨⟨l, hc⟩, -, hw, hy⟩ := h
    simp only [uTreeS, SNode.child]
    have hm := SPNodeSize_misc c1 cp x0 S E W hW l fr ctx hc.1
    refine SPNodeSize_vertex c1 cp x0 S E W hW l fr ctx _ _ hc
      (SPNodeSize_members_getD_le _ _ _ _) ⟨?_, ?_⟩
    · rw [SPNodeSize_listOf_length]; exact hm.2.2.1
    · exact SPNodeSize_listOf_le _ _ _ fun i =>
        SPNodeSize_mview_le _ _ _ _ _ _ _ _ (SPNodeSize_getL_le _ _ hw.2) hy
  | rtSumS sd c w =>
    obtain ⟨rfl, hc, -⟩ := h
    simp only [uTreeS, SNode.child, SNode.arity] at hlt ⊢
    split_ifs
    · simp only [SPNodeSize_Inv, digitsS]
      refine ⟨hc, by simpa using (SPNodeSize_scope S c).1, ?_⟩
      intro x hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact (SPNodeSize_mrDigit_le _ _ _).trans (hlt.le.trans (SPNodeSize_cProd_le S c))
    · simp [SPNodeSize_Inv]

private theorem SPNodeSize_reach (c1 cp x0 : ℕ) (S : Shape) (E W : ℕ)
    (hW : SPNodeSize_WOK c1 cp x0 S E W) (n : SNode)
    (h : (uTreeS c1 cp).Reach (topS x0 cp (sdata S)) n) : SPNodeSize_Inv c1 cp x0 S W n := by
  induction h with
  | refl =>
    unfold topS
    split
    · rfl
    · rename_i j hj
      have : SPNodeSize_j x0 S = j := by simp [SPNodeSize_j, hj]
      exact ⟨by rw [this]; rfl, by rw [SPNodeSize_pad, this], rfl⟩
  | step k hr hleaf hlt ih =>
    exact SPNodeSize_step c1 cp x0 S E W hW _ ih hleaf k hlt

/-! ### Sizes -/

private theorem SPNodeSize_ctx_len (c1 cp x0 : ℕ) (S : Shape) :
    ∀ (ctx : SCtx) (l : ℕ), SPNodeSize_CtxOK c1 cp x0 S l ctx →
      ctx.length + l ≤ SPNodeSize_j x0 S + 1
  | [], _, h => absurd h (by simp [SPNodeSize_CtxOK])
  | fr :: ctx, l, h => by
    have hl := h.1.2.2.2.2.2.1
    rcases h.2 with h2 | h2
    · subst h2; simp; omega
    · have := SPNodeSize_ctx_len c1 cp x0 S ctx (l + 1) h2
      simp; omega

private theorem SPNodeSize_size_view (W : ℕ) (z : List ℕ) (h : SPNodeSize_ViewOK W z) :
    size z ≤ W * (W + 3) + 1 :=
  SPNodeSize_size_list_le z (W + 2) W (fun x hx => SPNodeSize_size_nat x W (h.2 x hx)) h.1

private theorem SPNodeSize_size_frame (c1 cp x0 : ℕ) (S : Shape) (E W : ℕ)
    (hW : SPNodeSize_WOK c1 cp x0 S E W) (l : ℕ) (fr : SFrame) (ctx : SCtx)
    (hctx : SPNodeSize_CtxOK c1 cp x0 S l (fr :: ctx)) :
    size fr.rep ≤ W * (W * (W + 3) + 2) + 12 * W + W * (W + 3) + 12 := by
  have hfr := hctx.1
  obtain ⟨hK, hg, -, -, -⟩ := SPNodeSize_misc c1 cp x0 S E W hW l fr ctx hfr
  have hK7 := hW.2.1
  have hpi : SPNodeSize_ViewOK W fr.pi := ⟨hg, fun x hx =>
    (hfr.2.2.2.2.2.2.1 x hx).trans (SPNodeSize_pow_mono hK7)⟩
  have hkind := hfr.2.2.2.2.2.2.2
  have h1 := SPNodeSize_size_view W _ hpi
  cases fr with
  | gen sd K pi =>
    obtain ⟨rfl, -⟩ := hkind
    have h2 : size (sdata S).rep ≤ W := hW.2.2.2.1
    simp only [SFrame.rep]
    simp only [SPNodeSize_size_inl, SPNodeSize_size_pair, SPNodeSize_size_unary]
    simp only [SFrame.pi, SFrame.K] at h1 hK
    have : W * (W + 3) ≤ W * (W * (W + 3) + 2) + W * (W + 3) := Nat.le_add_left _ _
    omega
  | amp T s st K pi =>
    obtain ⟨-, hl1, fr', ctx', rfl, rfl, rfl, hs⟩ := hkind
    have hc' : SPNodeSize_CtxOK c1 cp x0 S (l + 1) (fr' :: ctx') := by
      rcases hctx.2 with h | h
      · simp at h
      · exact h
    obtain ⟨hK', -, -, hl', b, hd, -, hb, -⟩ :=
      SPNodeSize_misc c1 cp x0 S E W hW (l + 1) fr' ctx' hc'.1
    have hl0 : lam0 x0 l ≤ lam0 x0 (SPNodeSize_j x0 S - 1) := SPNodeSize_lam0_mono x0 (by omega)
    have hgK : ghat x0 l ≤ SPNodeSize_Kt x0 S :=
      (SPNodeSize_ghat_le_succ x0 l).trans (SPNodeSize_Khat_mono x0 hl')
    obtain ⟨-, -, hNC, hst, -⟩ := SPNodeSize_stabF c1 cp x0 S E W hW (l + 1) fr' ctx' hc'.1
      (lam0 x0 l) hl0 _ hgK
    have hst' : size (stabOf c1 cp (SPNodeSize_pad x0 cp S) (lamFrS fr') (lam0 x0 l)).rep ≤
      6 * W + 2 := hst
    simp only [SFrame.rep]
    simp only [SPNodeSize_size_inr, SPNodeSize_size_pair, SPNodeSize_size_unary]
    simp only [SFrame.pi, SFrame.K] at h1 hK
    have hbW : b ≤ W := by
      have := SPNodeSize_Kt_pos x0 S
      have : b ≤ SPNodeSize_Kt x0 S ^ 2 * b := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    have hs' : size s ≤ W + 2 := SPNodeSize_size_nat s W (hs.le.trans hNC)
    have hT : size (tableOf fr'.K fr'.d) ≤ W * (W * (W + 3) + 2) + 1 := by
      apply SPNodeSize_size_list_le
      · intro r hr
        unfold tableOf at hr
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hr
        apply SPNodeSize_size_view
        refine ⟨by simp; omega, ?_⟩
        intro x hx
        obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
        exact (hd a c).trans (SPNodeSize_pow_mono hbW)
      · simp [tableOf]; omega
    omega

private theorem SPNodeSize_size_ctx (c1 cp x0 : ℕ) (S : Shape) (E W : ℕ)
    (hW : SPNodeSize_WOK c1 cp x0 S E W) (l : ℕ) (ctx : SCtx)
    (hctx : ctx = [] ∨ SPNodeSize_CtxOK c1 cp x0 S l ctx) :
    size (ctx.map SFrame.rep) ≤
      W * (W * (W * (W + 3) + 2) + 12 * W + W * (W + 3) + 13) + 1 := by
  rcases hctx with rfl | hctx
  · simp
  apply SPNodeSize_size_list_le
  · intro x hx
    obtain ⟨fr, hfr, rfl⟩ := List.mem_map.1 hx
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hfr
    have : ∃ l', SPNodeSize_CtxOK c1 cp x0 S l' (fr :: l₂) := by
      clear hfr hx
      induction l₁ generalizing l with
      | nil => exact ⟨l, hctx⟩
      | cons a t ih =>
        rcases hctx.2 with h | h
        · simp at h
        · exact ih (l + 1) h
    obtain ⟨l', h'⟩ := this
    exact SPNodeSize_size_frame c1 cp x0 S E W hW l' fr l₂ h'
  · have := SPNodeSize_ctx_len c1 cp x0 S ctx l hctx
    have h1 := SPNodeSize_j_le x0 (SPNodeSize_j x0 S)
    have h2 := hW.2.2.1
    have h3 : SPNodeSize_Kt x0 S ≤ SPNodeSize_Kt x0 S ^ 4 :=
      Nat.le_self_pow (by norm_num) _
    simp only [List.length_map]
    unfold SPNodeSize_Kt at h3 h2
    omega

private theorem SPNodeSize_size_ks (x0 : ℕ) (S : Shape) (W : ℕ) (hKt : SPNodeSize_Kt x0 S ≤ W)
    (hg : ghat x0 (SPNodeSize_j x0 S) ≤ W) (hlj : lam0 x0 (SPNodeSize_j x0 S) ≤ W)
    (hj : SPNodeSize_j x0 S + 1 ≤ W) (l : ℕ) (hl : l ≤ SPNodeSize_j x0 S + 1) :
    size (ksSRep (SPNodeSize_ksL x0 l)) ≤ W * (6 * W + 4) + 1 := by
  apply SPNodeSize_size_list_le
  · intro x hx
    unfold ksSRep at hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    have : ∃ i ≤ SPNodeSize_j x0 S, p = (Khat x0 i, ghat x0 i, lam0 x0 i) := by
      cases l with
      | zero => simp [SPNodeSize_ksL] at hp
      | succ l =>
        simp only [SPNodeSize_ksL, ksS, List.mem_map, List.mem_reverse, List.mem_range] at hp
        obtain ⟨i, hi, rfl⟩ := hp
        exact ⟨i, by omega, rfl⟩
    obtain ⟨i, hi, rfl⟩ := this
    simp only [SPNodeSize_size_pair, SPNodeSize_size_unary]
    have h1 : Khat x0 i ≤ W := (SPNodeSize_Khat_mono x0 hi).trans hKt
    have h2 : ghat x0 i ≤ W := by
      rcases Nat.lt_or_ge i (SPNodeSize_j x0 S) with h | h
      · exact ((SPNodeSize_ghat_le_succ x0 i).trans (SPNodeSize_Khat_mono x0 h)).trans hKt
      · rw [show i = SPNodeSize_j x0 S by omega]; exact hg
    have h3 : lam0 x0 i ≤ W := (SPNodeSize_lam0_mono x0 hi).trans hlj
    omega
  · unfold ksSRep
    cases l with
    | zero => simp [SPNodeSize_ksL]
    | succ l => simp [SPNodeSize_ksL, ksS]; omega

set_option synthInstance.maxSize 4000 in
private theorem SPNodeSize_size_node (c1 cp x0 : ℕ) (S : Shape) (E W : ℕ)
    (hW : SPNodeSize_WOK c1 cp x0 S E W) (n : SNode) (h : SPNodeSize_Inv c1 cp x0 S W n) :
    size n ≤ 300 * W ^ 4 := by
  have hK7 := hW.2.1
  have hD := hW.2.2.1
  have hsd : size (sdata S).rep ≤ W := hW.2.2.2.1
  have hgj := hW.2.2.2.2.1
  have hlj := hW.2.2.2.2.2.1
  have hpad : size (SPNodeSize_pad x0 cp S) ≤ W := hW.2.2.2.2.2.2.1
  have hK1 := SPNodeSize_Kt_pos x0 S
  have hKt : SPNodeSize_Kt x0 S ≤ W := (Nat.le_self_pow (by norm_num) _).trans hK7
  have hW1 : 1 ≤ W := hK1.trans hKt
  have hj : SPNodeSize_j x0 S + 1 ≤ W := by
    have := SPNodeSize_j_le x0 (SPNodeSize_j x0 S)
    have : SPNodeSize_Kt x0 S ≤ SPNodeSize_Kt x0 S ^ 4 := Nat.le_self_pow (by norm_num) _
    unfold SPNodeSize_Kt at *
    omega
  have p2 : W ≤ W ^ 2 := Nat.le_self_pow (by norm_num) _
  have p3 : W ^ 2 ≤ W ^ 3 := Nat.pow_le_pow_right hW1 (by norm_num)
  have p4 : W ^ 3 ≤ W ^ 4 := Nat.pow_le_pow_right hW1 (by norm_num)
  have hF : ∀ l fr ctx, SPNodeSize_CtxOK c1 cp x0 S l (fr :: ctx) → size fr.rep ≤ 34 * W ^ 3 := by
    intro l fr ctx hc
    have := SPNodeSize_size_frame c1 cp x0 S E W hW l fr ctx hc
    have e : W * (W * (W + 3) + 2) + 12 * W + W * (W + 3) + 12 =
      W ^ 3 + 4 * W ^ 2 + 17 * W + 12 := by ring
    omega
  have hC : ∀ l ctx, (ctx = [] ∨ SPNodeSize_CtxOK c1 cp x0 S l ctx) →
      size (ctx.map SFrame.rep) ≤ 40 * W ^ 4 := by
    intro l ctx hc
    have := SPNodeSize_size_ctx c1 cp x0 S E W hW l ctx hc
    have e : W * (W * (W * (W + 3) + 2) + 12 * W + W * (W + 3) + 13) + 1 =
      W ^ 4 + 4 * W ^ 3 + 17 * W ^ 2 + 13 * W + 1 := by ring
    omega
  have hC' : ∀ l fr ctx, SPNodeSize_CtxOK c1 cp x0 S l (fr :: ctx) →
      size (ctx.map SFrame.rep) ≤ 40 * W ^ 4 := by
    intro l fr ctx hc
    rcases hc.2 with h | h
    · exact hC 0 ctx (Or.inl h)
    · exact hC (l + 1) ctx (Or.inr h)
  have hV : ∀ z, SPNodeSize_ViewOK W z → size z ≤ 4 * W ^ 2 + 1 := by
    intro z hz
    have := SPNodeSize_size_view W z hz
    have e : W * (W + 3) = W ^ 2 + 3 * W := by ring
    omega
  have hKs : ∀ l ≤ SPNodeSize_j x0 S + 1, size (ksSRep (SPNodeSize_ksL x0 l)) ≤ 10 * W ^ 2 + 1 := by
    intro l hl
    have := SPNodeSize_size_ks x0 S W hKt hgj hlj hj l hl
    have e : W * (6 * W + 4) = 6 * W ^ 2 + 4 * W := by ring
    omega
  have hN : ∀ x : ℕ, x ≤ 2 ^ W → size x ≤ W + 2 := fun x hx => SPNodeSize_size_nat x W hx
  have hN' : ∀ x : ℕ, x ≤ W → size x ≤ W + 2 := fun x hx =>
    hN x (hx.trans (SPNodeSize_le_two_pow W))
  have hlj' : ∀ l ctx, SPNodeSize_CtxOK c1 cp x0 S l ctx → l ≤ SPNodeSize_j x0 S := by
    intro l ctx hc
    have := SPNodeSize_ctx_len c1 cp x0 S ctx l hc
    cases ctx with
    | nil => exact absurd hc (by simp [SPNodeSize_CtxOK])
    | cons _ _ => simp at this; omega
  have hSt : ∀ l fr ctx, SPNodeSize_CtxOK c1 cp x0 S l (fr :: ctx) →
      size (stabOf c1 cp (SPNodeSize_pad x0 cp S) (lamFrS fr) (hL0 (SPNodeSize_ksL x0 l))).rep ≤
        6 * W + 2 ∧
      (stabOf c1 cp (SPNodeSize_pad x0 cp S) (lamFrS fr) (hL0 (SPNodeSize_ksL x0 l))).NC ^
        nRect (hG (SPNodeSize_ksL x0 l)) ≤ 2 ^ W := by
    intro l fr ctx hc
    have hl := hlj' l _ hc
    obtain ⟨-, hg, hl0⟩ := SPNodeSize_headD_le x0 S l hl
    obtain ⟨-, -, hNC, hst, -⟩ := SPNodeSize_stabF c1 cp x0 S E W hW l fr ctx hc.1 _ hl0 _ hg
    exact ⟨hst, hNC⟩
  have hpad' : size (SPNodeSize_pad x0 cp S) ≤ W := hpad
  show size n.rep ≤ _
  cases n with
  | cst v =>
    simp only [SNode.rep, SPNodeSize_size_inl]
    have := SPNodeSize_size_int v W h
    omega
  | ev q =>
    obtain ⟨h1, h2, h3⟩ := h
    simp only [SNode.rep, SPNodeSize_size_inl, SPNodeSize_size_inr, SPNodeSize_size_prod]
    have a1 := hN' q.1 (by omega)
    have a2 := SPNodeSize_size_view W q.2 ⟨by omega, fun x hx => (h3 x hx).trans
      (SPNodeSize_pow_mono (by omega))⟩
    have e : W * (W + 3) = W ^ 2 + 3 * W := by ring
    omega
  | bfAll sd =>
    simp only [SPNodeSize_Inv] at h; subst h
    simp only [SNode.rep, SPNodeSize_size_inl, SPNodeSize_size_inr]
    omega
  | bfAsg sd φ =>
    obtain ⟨rfl, hφ⟩ := h
    simp only [SNode.rep, SPNodeSize_size_inl, SPNodeSize_size_inr, SPNodeSize_size_pair]
    have := hN φ (hφ.trans (SPNodeSize_pow_mono (by omega)))
    omega
  | root ks pad sd =>
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [SNode.rep, SPNodeSize_size_inl, SPNodeSize_size_inr, SPNodeSize_size_pair]
    have := hKs _ le_rfl
    omega
  | znf ks pad ctx =>
    obtain ⟨rfl, l, rfl, hc⟩ := h
    simp only [SNode.rep, SPNodeSize_size_inl, SPNodeSize_size_inr, SPNodeSize_size_pair]
    have := hKs l (by have := hlj' l ctx hc; omega)
    have := hC l ctx (Or.inr hc)
    omega
  | ampSum ks pad st ctx =>
    obtain ⟨rfl, l, fr, ctx', rfl, rfl, hc, rfl⟩ := h
    simp only [SNode.rep, SPNodeSize_size_inl, SPNodeSize_size_inr, SPNodeSize_size_pair]
    have := hKs l (by have := hlj' l _ hc; omega)
    have := hC l _ (Or.inr hc)
    have := (hSt l fr ctx' hc).1
    omega
  | sigma ks pad st s ctx =>
    obtain ⟨⟨rfl, l, fr, ctx', rfl, rfl, hc, rfl⟩, hs⟩ := h
    simp only [SNode.rep, SPNodeSize_size_inl, SPNodeSize_size_inr, SPNodeSize_size_pair]
    have := hKs l (by have := hlj' l _ hc; omega)
    have := hC l _ (Or.inr hc)
    have := (hSt l fr ctx' hc).1
    have := hN s (hs.le.trans (hSt l fr ctx' hc).2)
    omega
  | bfProd y ctx =>
    obtain ⟨⟨l, hc⟩, hy⟩ := h
    simp only [SNode.rep, SPNodeSize_size_inl, SPNodeSize_size_inr, SPNodeSize_size_pair]
    have := hC l ctx (Or.inr hc)
    have := hN y hy
    omega
  | classSum fr ctx A z =>
    obtain ⟨⟨l, hc⟩, hA, hz⟩ := h
    simp only [SNode.rep, SPNodeSize_size_inl, SPNodeSize_size_inr, SPNodeSize_size_pair]
    have := hF l fr ctx hc
    have := hC' l fr ctx hc
    have := hN' A hA
    have := hV z hz
    omega
  | classProd fr ctx A z y =>
    obtain ⟨⟨l, hc⟩, hA, hz, hy⟩ := h
    simp only [SNode.rep, SPNodeSize_size_inl, SPNodeSize_size_inr, SPNodeSize_size_pair]
    have := hF l fr ctx hc
    have := hC' l fr ctx hc
    have := hN' A hA
    have := hV z hz
    have := hN y hy
    omega
  | lineSum fr ctx a w =>
    obtain ⟨⟨l, hc⟩, ha, hw⟩ := h
    simp only [SNode.rep, SPNodeSize_size_inl, SPNodeSize_size_inr, SPNodeSize_size_pair]
    have := hF l fr ctx hc
    have := hC' l fr ctx hc
    have := hN' a ha
    have := hV w hw
    omega
  | lineProd fr ctx a w y =>
    obtain ⟨⟨l, hc⟩, ha, hw, hy⟩ := h
    simp only [SNode.rep, SPNodeSize_size_inl, SPNodeSize_size_inr, SPNodeSize_size_pair]
    have := hF l fr ctx hc
    have := hC' l fr ctx hc
    have := hN' a ha
    have := hV w hw
    have := hN y hy
    omega
  | rtSumS sd c w =>
    obtain ⟨rfl, hc, hw⟩ := h
    simp only [SNode.rep, SPNodeSize_size_inr, SPNodeSize_size_pair]
    have := hN' c (by omega)
    have := hV w hw
    omega

/-! ### The bound `W` -/

private theorem SPNodeSize_Kt_le (x0 : ℕ) (S : Shape) (hS : S.Reduced) :
    SPNodeSize_Kt x0 S ≤ descLen S + 2 ^ x0 := by
  unfold SPNodeSize_Kt SPNodeSize_j
  cases h : jSel x0 (sdata S) with
  | none => simp [Khat]
  | some j =>
    have := SPNodeSize_Ktop x0 j S hS h
    simp only [Option.getD_some]; exact this.trans (Nat.le_add_right _ _)

private theorem SPNodeSize_c_ge (cH : ℕ) : 3 * (4 * cH + 1) ≤ 4 * (4 * cH + 1) ^ 2 := by
  have : 1 ≤ 4 * cH + 1 := by omega
  nlinarith

private theorem SPNodeSize_q_le (cH Λ M : ℕ) (h0 : 1 ≤ M) (hΛM : Λ ≤ M) :
    4 * cH * Λ ^ 2 + 1 ≤ (4 * cH + 1) * M ^ 2 ∧ 2 * cH * Λ ^ 2 + 1 ≤ (4 * cH + 1) * M ^ 2 := by
  have h2 : Λ ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hΛM 2
  have hM2 : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ h0
  have e1 : 4 * cH * Λ ^ 2 ≤ 4 * cH * M ^ 2 := Nat.mul_le_mul_left _ h2
  have e2 : 2 * cH * Λ ^ 2 ≤ 4 * cH * M ^ 2 := by
    have : 2 * cH ≤ 4 * cH := by omega
    exact Nat.mul_le_mul this h2
  have e3 : (4 * cH + 1) * M ^ 2 = 4 * cH * M ^ 2 + M ^ 2 := by ring
  omega

private theorem SPNodeSize_tabPoly (cH cP c1 M Λ : ℕ) (hM1 : 1 ≤ M) (hΛM : Λ ≤ M) :
    SPNodeSize_NB cH Λ ≤ 4 * (4 * cH + 1) ^ 2 * M ^ (6 + cP + c1) ∧
    SPNodeSize_RB cH cP Λ ≤ 4 * (4 * cH + 1) ^ 2 * M ^ (6 + cP + c1) ∧
    SPNodeSize_BM cH c1 Λ ≤ 4 * (4 * cH + 1) ^ 2 * M ^ (6 + cP + c1) ∧
    SPNodeSize_IL cH cP Λ ≤ 4 * (4 * cH + 1) ^ 2 * M ^ (6 + cP + c1) := by
  have hMk : ∀ k ≤ 6 + cP + c1, M ^ k ≤ M ^ (6 + cP + c1) := fun k hk =>
    Nat.pow_le_pow_right hM1 hk
  have hc := SPNodeSize_c_ge cH
  have hc' : 4 * cH + 1 ≤ 4 * (4 * cH + 1) ^ 2 := by omega
  obtain ⟨q1, q2⟩ := SPNodeSize_q_le cH Λ M hM1 hΛM
  have hΛP' : Λ ^ cP ≤ M ^ cP := Nat.pow_le_pow_left hΛM cP
  have hΛ1 : Λ ^ c1 ≤ M ^ c1 := Nat.pow_le_pow_left hΛM c1
  have hMc1 : 1 ≤ M ^ c1 := Nat.one_le_pow _ _ hM1
  have hRB0 : SPNodeSize_RB cH cP Λ ≤ (4 * cH + 1) * M ^ (2 + cP) := by
    unfold SPNodeSize_RB
    rw [pow_add, ← mul_assoc]; exact Nat.mul_le_mul q2 hΛP'
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold SPNodeSize_NB
    exact q1.trans (Nat.mul_le_mul hc' (hMk 2 (by omega)))
  · exact hRB0.trans (Nat.mul_le_mul hc' (hMk _ (by omega)))
  · unfold SPNodeSize_BM SPNodeSize_NB
    have h2 : Λ ^ c1 + 2 ≤ 3 * M ^ c1 := by omega
    have h3 : 1 ≤ (4 * cH + 1) ^ 2 * M ^ (4 + c1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc (4 * cH * Λ ^ 2 + 1) ^ 2 * (Λ ^ c1 + 2) + 1
        ≤ ((4 * cH + 1) * M ^ 2) ^ 2 * (3 * M ^ c1) + (4 * cH + 1) ^ 2 * M ^ (4 + c1) := by
          gcongr
      _ = 4 * (4 * cH + 1) ^ 2 * M ^ (4 + c1) := by rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hMk _ (by omega))
  · unfold SPNodeSize_IL
    have h0 : 2 * SPNodeSize_RB cH cP Λ + 1 ≤ 3 * ((4 * cH + 1) * M ^ (2 + cP)) := by
      have : 1 ≤ (4 * cH + 1) * M ^ (2 + cP) := Nat.one_le_iff_ne_zero.2 (by positivity)
      omega
    have h4 : Λ ^ 4 ≤ M ^ 4 := Nat.pow_le_pow_left hΛM 4
    calc Λ ^ 4 * (2 * SPNodeSize_RB cH cP Λ + 1) ≤ M ^ 4 * (3 * ((4 * cH + 1) * M ^ (2 + cP))) :=
          Nat.mul_le_mul h4 h0
      _ = 3 * (4 * cH + 1) * M ^ (6 + cP) := by
          rw [show 6 + cP = 4 + (2 + cP) by omega, pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul hc (hMk _ (by omega))

private theorem SPNodeSize_ST_poly (x y z w L a : ℕ) (ha : 1 ≤ a) (hx : x ≤ a) (hy : y ≤ a)
    (hz : z ≤ a) (hw : w ≤ a) (hL : L ≤ a) :
    2 * L + 1 + (x + 2) + 2 * (x * (2 * y + 4) + 1) + 5 * (x * (w * (z + 3) + 2) + 1) ≤
      60 * a ^ 3 := by
  have h1 : a ≤ a ^ 2 := Nat.le_self_pow (by norm_num) _
  have h2 : a ^ 2 ≤ a ^ 3 := Nat.pow_le_pow_right ha (by norm_num)
  calc 2 * L + 1 + (x + 2) + 2 * (x * (2 * y + 4) + 1) + 5 * (x * (w * (z + 3) + 2) + 1)
      ≤ 2 * a + 1 + (a + 2) + 2 * (a * (2 * a + 4) + 1) + 5 * (a * (a * (a + 3) + 2) + 1) := by
        gcongr
    _ = 5 * a ^ 3 + 19 * a ^ 2 + 21 * a + 10 := by ring
    _ ≤ 60 * a ^ 3 := by omega

private theorem SPNodeSize_20 (x0 j : ℕ) : 20 ^ (j + 1) ≤ 640 * Khat x0 j ^ 5 := by
  have h1 := SPNodeSize_two_pow_le x0 j
  calc 20 ^ (j + 1) = 20 * 20 ^ j := by ring
    _ ≤ 20 * 32 ^ j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
    _ = 20 * (2 ^ j) ^ 5 := by
        rw [← pow_mul, show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul]; ring_nf
    _ ≤ 20 * (2 * Khat x0 j) ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 5)
    _ = 640 * Khat x0 j ^ 5 := by ring

private theorem SPNodeSize_Q_poly (x0 : ℕ) (S : Shape) (P : ℕ) (hP1 : 1 ≤ P)
    (hKtP : SPNodeSize_Kt x0 S ≤ P) (hDP : descLen S ≤ P) :
    SPNodeSize_Kt x0 S ^ 2 * SPNodeSize_Q x0 S ≤ 1280 * P ^ 36 := by
  unfold SPNodeSize_Q SPNodeSize_V
  have h20 := SPNodeSize_20 x0 (SPNodeSize_j x0 S)
  have hK : Khat x0 (SPNodeSize_j x0 S) = SPNodeSize_Kt x0 S := rfl
  rw [hK] at h20 ⊢
  calc SPNodeSize_Kt x0 S ^ 2 * ((SPNodeSize_Kt x0 S ^ 12 * descLen S ^ 4 + 1) *
        (20 ^ (SPNodeSize_j x0 S + 1) * SPNodeSize_Kt x0 S ^ 10))
      ≤ P ^ 2 * ((P ^ 12 * P ^ 4 + P ^ 16) * (640 * P ^ 5 * P ^ 10)) := by
        gcongr
        · exact Nat.one_le_pow _ _ hP1
        · exact h20.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hKtP 5))
    _ = 1280 * P ^ 33 := by ring
    _ ≤ 1280 * P ^ 36 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hP1 (by norm_num))

/-- `2^{λ₀,j−1}`: every table width is below its logarithm. -/
private def SPNodeSize_Lam (x0 : ℕ) (S : Shape) : ℕ := 2 ^ lam0 x0 (SPNodeSize_j x0 S - 1)

private def SPNodeSize_E (cH cP c1 x0 : ℕ) (S : Shape) : ℕ :=
  SPNodeSize_ST cH cP c1 (SPNodeSize_Lam x0 S) + SPNodeSize_NB cH (SPNodeSize_Lam x0 S) +
    SPNodeSize_BM cH c1 (SPNodeSize_Lam x0 S) + 9

private def SPNodeSize_Wd (cH cP c1 cp x0 : ℕ) (S : Shape) : ℕ :=
  SPNodeSize_Kt x0 S ^ 2 * SPNodeSize_Q x0 S + SPNodeSize_Kt x0 S ^ 7 +
    (descLen S * descLen S + descLen S + 2 * SPNodeSize_Kt x0 S ^ 4) + 4 * (descLen S + 3) ^ 3 +
    ghat x0 (SPNodeSize_j x0 S) + lam0 x0 (SPNodeSize_j x0 S) + size (SPNodeSize_pad x0 cp S) +
    SPNodeSize_E cH cP c1 x0 S * (SPNodeSize_Kt x0 S ^ 4 * (SPNodeSize_Q x0 S + 1))

private theorem SPNodeSize_WOK_of (cH cP c1 cp x0 : ℕ) (S : Shape)
    (hcH : ∀ lam : ℕ, 1 ≤ lam → hchC lam ≤ cH * lam ^ 2)
    (hcP : ∀ lam : ℕ, 1 ≤ lam → ∀ E ≤ 4 * RingCSP.Rcsp.Pc.hch lam + 1,
      (partsL E).length ≤ 2 ^ (cP * lam)) :
    SPNodeSize_WOK c1 cp x0 S (SPNodeSize_E cH cP c1 x0 S) (SPNodeSize_Wd cH cP c1 cp x0 S) := by
  have hsd := SPNodeSize_size_sd S
  unfold SPNodeSize_Wd
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by unfold SPNodeSize_E; omega, ?_⟩
  intro lam h1 h2
  have h2' : 2 ^ lam ≤ SPNodeSize_Lam x0 S := SPNodeSize_pow_mono h2
  obtain ⟨-, hN, hMC, hA, hfr, hhr, hfc, hhc, hST⟩ :=
    SPNodeSize_tab cH cP c1 hcH hcP lam _ h1 h2'
  have hM : MC c1 lam ≤ 2 ^ SPNodeSize_E cH cP c1 x0 S :=
    hMC.trans (SPNodeSize_pow_mono (by unfold SPNodeSize_E; omega))
  refine ⟨by unfold SPNodeSize_E; omega, by unfold SPNodeSize_E; omega,
    fun r hr x hx => (hA r hr x hx).trans hM,
    fun r hr x hx => (hfr r hr x hx).trans hM, fun r hr x hx => (hhr r hr x hx).trans hM,
    fun r hr x hx => (hfc r hr x hx).trans hM, fun r hr x hx => (hhc r hr x hx).trans hM⟩

private theorem SPNodeSize_size_pad (x0 cp : ℕ) (S : Shape) :
    size (SPNodeSize_pad x0 cp S) = 2 * SPNodeSize_Lam x0 S ^ cp + 1 := by
  have := SPNodeSize_size_unary (2 ^ (cp * lam0 x0 (SPNodeSize_j x0 S - 1)))
  unfold unaryU at this
  unfold SPNodeSize_pad padTop SPNodeSize_Lam
  rw [this, ← pow_mul]; ring_nf

private theorem SPNodeSize_lam0_le (x0 : ℕ) (S : Shape) :
    lam0 x0 (SPNodeSize_j x0 S) ≤ 2 * SPNodeSize_Lam x0 S + 2 ^ (2 * x0) := by
  unfold SPNodeSize_Lam
  rcases Nat.eq_zero_or_pos (SPNodeSize_j x0 S) with h | h
  · rw [h]; unfold lam0; simp
  · have e : lam0 x0 (SPNodeSize_j x0 S) = 2 * lam0 x0 (SPNodeSize_j x0 S - 1) := by
      unfold lam0
      rw [← pow_succ']; congr 1; omega
    have := SPNodeSize_le_two_pow (lam0 x0 (SPNodeSize_j x0 S - 1))
    have : 0 < 2 ^ (2 * x0) := by positivity
    omega

private theorem SPNodeSize_Wd_le (cH cP c1 cp x0 : ℕ) (S : Shape) (hS : S.Reduced) :
    SPNodeSize_Wd cH cP c1 cp x0 S ≤ (2000 + 110000 * (4 * (4 * cH + 1) ^ 2) ^ 3) *
      ((2 ^ x0 * (descLen S + SPNodeSize_Lam x0 S + 1)) ^ (6 + cP + c1 + cp)) ^ 43 := by
  set Λ := SPNodeSize_Lam x0 S with hΛdef
  have hx : 1 ≤ 2 ^ x0 := Nat.one_le_two_pow
  obtain ⟨M, hMdef⟩ : ∃ M, M = 2 ^ x0 * (descLen S + Λ + 1) := ⟨_, rfl⟩
  rw [← hMdef]
  have hM1 : 1 ≤ M := hMdef ▸ Nat.mul_le_mul hx (by omega : 1 ≤ descLen S + Λ + 1)
  have hDM : descLen S ≤ M := hMdef ▸ (show descLen S ≤ descLen S + Λ + 1 by omega).trans
    (Nat.le_mul_of_pos_left _ (by omega))
  have hΛM : Λ ≤ M := hMdef ▸ (show Λ ≤ descLen S + Λ + 1 by omega).trans
    (Nat.le_mul_of_pos_left _ (by omega))
  have hxM : 2 ^ x0 ≤ M := hMdef ▸ Nat.le_mul_of_pos_right _ (by omega)
  have hKtM : SPNodeSize_Kt x0 S ≤ M := by
    have := SPNodeSize_Kt_le x0 S hS
    have h2 : descLen S + 2 ^ x0 ≤ 2 ^ x0 * (descLen S + 1) := by nlinarith
    rw [hMdef]
    exact this.trans (h2.trans (Nat.mul_le_mul_left _ (by omega)))
  obtain ⟨hNB, hRB, hBM, hIL⟩ := SPNodeSize_tabPoly cH cP c1 M Λ hM1 hΛM
  obtain ⟨P, hPdef⟩ : ∃ P, P = M ^ (6 + cP + c1 + cp) := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c, c = 4 * (4 * cH + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hcdef] at hNB hRB hBM hIL
  rw [← hPdef, ← hcdef]
  have hP1 : 1 ≤ P := hPdef ▸ Nat.one_le_pow _ _ hM1
  have hMP : ∀ k ≤ 6 + cP + c1 + cp, M ^ k ≤ P := fun k hk =>
    hPdef ▸ Nat.pow_le_pow_right hM1 hk
  have hM6P : M ^ (6 + cP + c1) ≤ P := hMP _ (by omega)
  replace hNB := hNB.trans (Nat.mul_le_mul_left c hM6P)
  replace hRB := hRB.trans (Nat.mul_le_mul_left c hM6P)
  replace hBM := hBM.trans (Nat.mul_le_mul_left c hM6P)
  replace hIL := hIL.trans (Nat.mul_le_mul_left c hM6P)
  have hP43 : ∀ k ≤ 43, P ^ k ≤ P ^ 43 := fun k hk => Nat.pow_le_pow_right hP1 hk
  have hM_P : M ≤ P := by simpa using hMP 1 (by omega)
  have hDP := hDM.trans hM_P
  have hΛP := hΛM.trans hM_P
  have hKtP := hKtM.trans hM_P
  have hc1 : 1 ≤ c := by
    rw [hcdef]; have : 1 ≤ (4 * cH + 1) ^ 2 := Nat.one_le_pow _ _ (by omega); omega
  have hcP1 : 1 ≤ c * P := Nat.mul_le_mul hc1 hP1
  have hc3 : 1 ≤ c ^ 3 := Nat.one_le_pow _ _ hc1
  have hST : SPNodeSize_ST cH cP c1 Λ ≤ 60 * c ^ 3 * P ^ 3 := by
    unfold SPNodeSize_ST
    have := SPNodeSize_ST_poly _ _ _ _ _ _ hcP1 hNB hRB hBM hIL
      (hΛP.trans (Nat.le_mul_of_pos_left _ (by omega)))
    have e : 60 * (c * P) ^ 3 = 60 * c ^ 3 * P ^ 3 := by ring
    omega
  have hcc : c ≤ c ^ 3 := Nat.le_self_pow (by norm_num) _
  have p13 : P ≤ P ^ 3 := Nat.le_self_pow (by norm_num) _
  have hP3 : 1 ≤ P ^ 3 := Nat.one_le_pow _ _ hP1
  have hE : SPNodeSize_E cH cP c1 x0 S ≤ 80 * (c ^ 3 * P ^ 3) := by
    unfold SPNodeSize_E
    rw [← hΛdef]
    have h1 : c * P ≤ c ^ 3 * P ^ 3 := Nat.mul_le_mul hcc p13
    have h2 : 1 ≤ c ^ 3 * P ^ 3 := Nat.mul_le_mul hc3 hP3
    have e : 60 * c ^ 3 * P ^ 3 = 60 * (c ^ 3 * P ^ 3) := by ring
    omega
  have hQ := SPNodeSize_Q_poly x0 S P hP1 hKtP hDP
  have hQ' : SPNodeSize_Q x0 S ≤ 1280 * P ^ 36 := by
    have := SPNodeSize_Kt_pos x0 S
    have : SPNodeSize_Q x0 S ≤ SPNodeSize_Kt x0 S ^ 2 * SPNodeSize_Q x0 S :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hK4 : SPNodeSize_Kt x0 S ^ 4 ≤ P ^ 4 := Nat.pow_le_pow_left hKtP 4
  have hEK : SPNodeSize_E cH cP c1 x0 S * (SPNodeSize_Kt x0 S ^ 4 * (SPNodeSize_Q x0 S + 1)) ≤
      110000 * c ^ 3 * P ^ 43 := by
    have h36 : 1 ≤ P ^ 36 := Nat.one_le_pow _ _ hP1
    calc SPNodeSize_E cH cP c1 x0 S * (SPNodeSize_Kt x0 S ^ 4 * (SPNodeSize_Q x0 S + 1))
        ≤ (80 * (c ^ 3 * P ^ 3)) * (P ^ 4 * (1281 * P ^ 36)) := by
          gcongr; omega
      _ = 102480 * c ^ 3 * P ^ 43 := by ring
      _ ≤ 110000 * c ^ 3 * P ^ 43 := by gcongr; norm_num
  have hK7 : SPNodeSize_Kt x0 S ^ 7 ≤ P ^ 43 :=
    (Nat.pow_le_pow_left hKtP 7).trans (hP43 _ (by norm_num))
  have p1 := hP43 1 (by norm_num)
  have p2 := hP43 2 (by norm_num)
  have p3 := hP43 3 (by norm_num)
  have p4 := hP43 4 (by norm_num)
  have p36 := hP43 36 (by norm_num)
  simp only [pow_one] at p1
  have hDt : descLen S * descLen S + descLen S + 2 * SPNodeSize_Kt x0 S ^ 4 ≤ 4 * P ^ 43 := by
    have h1 : descLen S * descLen S ≤ P ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hDP hDP
    omega
  have hD3 : 4 * (descLen S + 3) ^ 3 ≤ 256 * P ^ 43 := by
    calc 4 * (descLen S + 3) ^ 3 ≤ 4 * (4 * P) ^ 3 := by gcongr; omega
      _ = 256 * P ^ 3 := by ring
      _ ≤ 256 * P ^ 43 := Nat.mul_le_mul_left _ p3
  have hgj : ghat x0 (SPNodeSize_j x0 S) ≤ 8 * P ^ 43 := by
    have h1 := SPNodeSize_ghat_le x0 (SPNodeSize_j x0 S)
    have hK : Khat x0 (SPNodeSize_j x0 S) = SPNodeSize_Kt x0 S := rfl
    rw [hK] at h1
    have h2 : 2 ^ x0 * SPNodeSize_Kt x0 S ^ 4 ≤ M ^ 5 := by
      calc 2 ^ x0 * SPNodeSize_Kt x0 S ^ 4 ≤ M * M ^ 4 :=
            Nat.mul_le_mul hxM (Nat.pow_le_pow_left hKtM 4)
        _ = M ^ 5 := by ring
    have h3 : M ^ 5 ≤ P := hMP 5 (by omega)
    have : ghat x0 (SPNodeSize_j x0 S) ≤ 8 * (2 ^ x0 * SPNodeSize_Kt x0 S ^ 4) := by
      rw [← mul_assoc]; exact h1
    omega
  have hlj : lam0 x0 (SPNodeSize_j x0 S) ≤ 3 * P ^ 43 := by
    have h1 := SPNodeSize_lam0_le x0 S
    have h2 : 2 ^ (2 * x0) ≤ M ^ 2 := by
      calc 2 ^ (2 * x0) = (2 ^ x0) ^ 2 := by rw [← pow_mul, mul_comm]
        _ ≤ M ^ 2 := Nat.pow_le_pow_left hxM 2
    have h3 : M ^ 2 ≤ P := hMP 2 (by omega)
    rw [← hΛdef] at h1
    omega
  have hpad : size (SPNodeSize_pad x0 cp S) ≤ 3 * P ^ 43 := by
    rw [SPNodeSize_size_pad, ← hΛdef]
    have h1 : Λ ^ cp ≤ M ^ cp := Nat.pow_le_pow_left hΛM cp
    have h2 : M ^ cp ≤ P := hMP cp (by omega)
    omega
  have hc3P : P ^ 43 ≤ c ^ 3 * P ^ 43 := Nat.le_mul_of_pos_left _ (by omega)
  have e : (2000 + 110000 * c ^ 3) * P ^ 43 = 2000 * P ^ 43 + 110000 * c ^ 3 * P ^ 43 := by ring
  unfold SPNodeSize_Wd
  omega

/-- `log₂ Dtot ≤ descLen³`. -/
private theorem SPNodeSize_log_Dtot (S : Shape) :
    Nat.log 2 (Dtot (sdata S)) ≤ descLen S * descLen S * descLen S := by
  have h1 : Dtot (sdata S) ≤ 2 ^ (descLen S * descLen S * descLen S) := by
    unfold Dtot
    refine (List.prod_le_pow_length _ (2 ^ (descLen S * descLen S)) ?_).trans ?_
    · intro x hx
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
      exact SPNodeSize_cProd_le S c
    · rw [← pow_mul]
      apply SPNodeSize_pow_mono
      simp only [List.length_map, List.length_range]
      exact Nat.mul_le_mul_left _ (SPNodeSize_sd S).2.1
  calc Nat.log 2 (Dtot (sdata S)) ≤ Nat.log 2 (2 ^ (descLen S * descLen S * descLen S)) :=
        Nat.log_mono_right h1
    _ = _ := Nat.log_pow (by norm_num) _

/-- `2^{λ₀,j−1}` is polynomial in `descLen`. -/
private theorem SPNodeSize_Lam_le (x0 : ℕ) (hx : 1 ≤ x0) : ∃ A e : ℕ, ∀ S : Shape,
    SPNodeSize_Lam x0 S ≤ A * (descLen S + 1) ^ e := by
  obtain ⟨a0, d0, h0⟩ := padTop_le x0 1 hx
  refine ⟨(a0 + 2 ^ lam0 x0 0) * 2 ^ d0, 3 * d0, fun S => ?_⟩
  set u := descLen S + 1
  have hL : Nat.log 2 (Dtot (sdata S)) + 2 ≤ 2 * u ^ 3 := by
    have := SPNodeSize_log_Dtot S
    have e : u ^ 3 = (descLen S + 1) ^ 3 := rfl
    have : descLen S * descLen S * descLen S + 2 ≤ 2 * (descLen S + 1) ^ 3 := by nlinarith
    omega
  have hL' : (Nat.log 2 (Dtot (sdata S)) + 2) ^ d0 ≤ 2 ^ d0 * u ^ (3 * d0) := by
    calc (Nat.log 2 (Dtot (sdata S)) + 2) ^ d0 ≤ (2 * u ^ 3) ^ d0 := Nat.pow_le_pow_left hL _
      _ = 2 ^ d0 * u ^ (3 * d0) := by rw [mul_pow, ← pow_mul]
  have hu : 1 ≤ u ^ (3 * d0) := Nat.one_le_pow _ _ (by omega)
  unfold SPNodeSize_Lam SPNodeSize_j
  cases hj : jSel x0 (sdata S) with
  | none =>
    simp only [Option.getD_none, Nat.zero_sub]
    have : 1 ≤ 2 ^ d0 * u ^ (3 * d0) := Nat.mul_le_mul Nat.one_le_two_pow hu
    calc 2 ^ lam0 x0 0 ≤ (a0 + 2 ^ lam0 x0 0) * 1 := by omega
      _ ≤ (a0 + 2 ^ lam0 x0 0) * (2 ^ d0 * u ^ (3 * d0)) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  | some j =>
    simp only [Option.getD_some]
    have := h0 (sdata S) j hj
    rw [one_mul] at this
    calc 2 ^ lam0 x0 (j - 1) ≤ a0 * (2 ^ d0 * u ^ (3 * d0)) :=
          this.trans (Nat.mul_le_mul_left _ hL')
      _ ≤ (a0 + 2 ^ lam0 x0 0) * (2 ^ d0 * u ^ (3 * d0)) :=
          Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      _ = _ := by ring

/-- **P10.** Every reachable node (all children) has polynomial size and arity of polynomial
bit size. -/
theorem node_sizeS (c1 cp x0 : ℕ) (hx : 1 ≤ x0) : ∃ a d : ℕ, ∀ S : Shape, S.Reduced →
    ∀ n, (uTreeS c1 cp).Reach (topS x0 cp (sdata S)) n →
      size n ≤ a * (descLen S + 1) ^ d ∧
        (uTreeS c1 cp).arity n ≤ 2 ^ (a * (descLen S + 1) ^ d) := by
  obtain ⟨cH, hcH⟩ := hchC_le
  obtain ⟨cP, hcP⟩ := partsL_length_le
  obtain ⟨A1, e1, hA1⟩ := SPNodeSize_Lam_le x0 hx
  obtain ⟨Cw, hCw⟩ : ∃ Cw, Cw = 2000 + 110000 * (4 * (4 * cH + 1) ^ 2) ^ 3 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = 6 + cP + c1 + cp := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 2 ^ x0 * (1 + A1) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = Cw * B ^ (43 * f) := ⟨_, rfl⟩
  obtain ⟨Ee, hEe⟩ : ∃ Ee, Ee = 43 * ((e1 + 1) * f) := ⟨_, rfl⟩
  refine ⟨300 * A ^ 4 + A + 1, 4 * Ee, fun S hS n hn => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, u = descLen S + 1 := ⟨_, rfl⟩
  rw [← hu]
  have hu1 : 1 ≤ u := by omega
  set W := SPNodeSize_Wd cH cP c1 cp x0 S with hWdef
  have hWOK := SPNodeSize_WOK_of cH cP c1 cp x0 S hcH hcP
  -- `M ≤ B u^{e1+1}`
  have hM : 2 ^ x0 * (descLen S + SPNodeSize_Lam x0 S + 1) ≤ B * u ^ (e1 + 1) := by
    have h1 := hA1 S
    rw [← hu] at h1
    have h2 : u ≤ u ^ (e1 + 1) := Nat.le_self_pow (by omega) _
    have h3 : u ^ e1 ≤ u ^ (e1 + 1) := Nat.pow_le_pow_right hu1 (by omega)
    have h4 : descLen S + SPNodeSize_Lam x0 S + 1 ≤ (1 + A1) * u ^ (e1 + 1) := by
      have : A1 * u ^ e1 ≤ A1 * u ^ (e1 + 1) := Nat.mul_le_mul_left _ h3
      have e : (1 + A1) * u ^ (e1 + 1) = u ^ (e1 + 1) + A1 * u ^ (e1 + 1) := by ring
      omega
    rw [hB, mul_assoc]
    exact Nat.mul_le_mul_left _ h4
  have hWle : W ≤ A * u ^ Ee := by
    have h1 := SPNodeSize_Wd_le cH cP c1 cp x0 S hS
    rw [← hCw, ← hf] at h1
    refine h1.trans ?_
    calc Cw * ((2 ^ x0 * (descLen S + SPNodeSize_Lam x0 S + 1)) ^ f) ^ 43
        ≤ Cw * ((B * u ^ (e1 + 1)) ^ f) ^ 43 := by gcongr
      _ = A * u ^ Ee := by
          rw [hA, hEe, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm f 43,
            show (e1 + 1) * (43 * f) = 43 * ((e1 + 1) * f) by ring, mul_assoc]
  have hI := SPNodeSize_reach c1 cp x0 S _ W hWOK n hn
  have huE : u ^ Ee ≤ u ^ (4 * Ee) := Nat.pow_le_pow_right hu1 (by omega)
  refine ⟨?_, ?_⟩
  · have h1 := SPNodeSize_size_node c1 cp x0 S _ W hWOK n hI
    calc size n ≤ 300 * W ^ 4 := h1
      _ ≤ 300 * (A * u ^ Ee) ^ 4 := by gcongr
      _ = 300 * A ^ 4 * u ^ (4 * Ee) := by ring
      _ ≤ (300 * A ^ 4 + A + 1) * u ^ (4 * Ee) := by gcongr; omega
  · refine (SPNodeSize_arity c1 cp x0 S _ W hWOK n hI).trans (SPNodeSize_pow_mono ?_)
    calc W ≤ A * u ^ Ee := hWle
      _ ≤ (300 * A ^ 4 + A + 1) * u ^ (4 * Ee) := Nat.mul_le_mul (by omega) huE

end RingCSP.UnifSeg
