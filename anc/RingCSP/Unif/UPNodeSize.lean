module

public import RingCSP.Unif.UPathDefs
public import RingCSP.Unif.UPDefs
public import RingCSP.Unif.UNLeaf
public import RingCSP.Unif.SLevel
public import RingCSP.Unif.PcCSize
public import RingCSP.Unif.PcCMod
public import RingCSP.Unif.SValid
public import RingCSP.Alg.RectList
public import RingCSP.Rcsp.SqrtParams
public import RingCSP.Unif.USem

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform RingCSP.Rcsp RingCSP.Alg Groundwork

/-! ### Generic size helpers -/

private theorem UPNodeSize_size_list {α : Type} [HasSize α] (l : List α) :
    size l = (l.map fun x => size x + 1).sum + 1 := rfl
private theorem UPNodeSize_size_inl {α β : Type} [HasSize α] [HasSize β] (a : α) :
    size (Sum.inl a : α ⊕ β) = size a + 1 := rfl
private theorem UPNodeSize_size_inr {α β : Type} [HasSize α] [HasSize β] (b : β) :
    size (Sum.inr b : α ⊕ β) = size b + 1 := rfl
private theorem UPNodeSize_size_prod {α β : Type} [HasSize α] [HasSize β] (p : α × β) :
    size p = size p.1 + size p.2 := rfl

private theorem UPNodeSize_size_pair {α β : Type} [HasSize α] [HasSize β] (a : α) (b : β) :
    size (a, b) = size a + size b := rfl

private theorem UPNodeSize_size_nat (x W : ℕ) (h : x ≤ 2 ^ W) : size x ≤ W + 2 := by
  show x.size + 1 ≤ W + 2
  have : x.size ≤ W + 1 :=
    Nat.size_le.2 (lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  omega

private theorem UPNodeSize_size_int (x : ℤ) (W : ℕ) (h : x.natAbs ≤ 2 ^ W) : size x ≤ W + 2 := by
  show x.natAbs.size + 1 ≤ W + 2
  have : x.natAbs.size ≤ W + 1 :=
    Nat.size_le.2 (lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  omega

private theorem UPNodeSize_size_list_le {α : Type} [HasSize α] (l : List α) (B L : ℕ)
    (hB : ∀ x ∈ l, size x ≤ B) (hL : l.length ≤ L) : size l ≤ L * (B + 1) + 1 := by
  rw [UPNodeSize_size_list]
  have := List.sum_le_length_nsmul (l.map fun x => size x + 1) (B + 1) (by
    intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; have := hB x hx; omega)
  simp only [List.length_map, smul_eq_mul] at this
  have : l.length * (B + 1) ≤ L * (B + 1) := Nat.mul_le_mul_right _ hL
  omega

private theorem UPNodeSize_size_unary (n : ℕ) : size (unaryU n) = 2 * n + 1 := by
  rw [UPNodeSize_size_list]
  simp [unaryU, show ∀ u : Unit, size u = 1 from fun _ => rfl]
  ring

private theorem UPNodeSize_le_two_pow (n : ℕ) : n ≤ 2 ^ n := Nat.lt_two_pow_self.le

private theorem UPNodeSize_pow_mono {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by norm_num) h

private theorem UPNodeSize_mrDigit_le (ds : List ℕ) (code i : ℕ) : mrDigit ds code i ≤ code :=
  (Nat.mod_le _ _).trans (Nat.div_le_self _ _)

private theorem UPNodeSize_mview_le {R : Type} (G : CG R) (μ : ℕ → ℕ) (A : ℕ) (z : ℕ → ℕ)
    (y a b M : ℕ) (hz : ∀ x, z x ≤ M) (hy : y ≤ M) : G.mview μ A z y a b ≤ M := by
  unfold CG.mview CG.edgeDigit
  split_ifs
  · exact (UPNodeSize_mrDigit_le _ _ _).trans hy
  · exact (UPNodeSize_mrDigit_le _ _ _).trans (hz _)
  · exact Nat.zero_le _

private theorem UPNodeSize_getL_le (z : List ℕ) (M : ℕ) (hz : ∀ x ∈ z, x ≤ M) (i : ℕ) :
    getL z i ≤ M := by
  unfold getL
  rw [List.getD_eq_getElem?_getD]
  cases h : z[i]? with
  | none => simp
  | some x => simpa using hz x (List.mem_of_getElem? h)

private theorem UPNodeSize_listOf_le (N : ℕ) (f : ℕ → ℕ) (M : ℕ) (hf : ∀ i, f i ≤ M) :
    ∀ x ∈ listOf N f, x ≤ M := by
  intro x hx
  unfold listOf at hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact hf i

private theorem UPNodeSize_listOf_length (N : ℕ) (f : ℕ → ℕ) : (listOf N f).length = N := by
  simp [listOf]

private theorem UPNodeSize_members_getD_le (N : ℕ) (μ : ℕ → ℕ) (A i : ℕ) :
    (members N μ A).getD i 0 ≤ N := by
  rw [List.getD_eq_getElem?_getD]
  cases h : (members N μ A)[i]? with
  | none => simp
  | some x =>
    have := List.mem_of_getElem? h
    unfold members at this
    simp only [List.mem_filter, List.mem_range] at this
    simp; omega

private theorem UPNodeSize_members_length_le (N : ℕ) (μ : ℕ → ℕ) (A : ℕ) :
    (members N μ A).length ≤ N := by
  unfold members
  exact (List.length_filter_le _ _).trans (by simp)

private theorem UPNodeSize_cdProd_le (N : ℕ) (d : ℕ → ℕ → ℕ) (μ : ℕ → ℕ) (A B β : ℕ)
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

private theorem UPNodeSize_tbl_le (K : ℕ) (d : ℕ → ℕ → ℕ) (M : ℕ) (hd : ∀ a b, d a b ≤ M)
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
  exact UPNodeSize_getL_le _ M h1 b

private theorem UPNodeSize_foldr_max_le (l : List ℕ) (M : ℕ) (h : ∀ x ∈ l, x ≤ M) :
    l.foldr max 0 ≤ M := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldr_cons]
    exact max_le (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

private theorem UPNodeSize_lamFr_le (fr : UFrame) (b : ℕ) (hd : ∀ x y, fr.d x y ≤ 2 ^ b) :
    lamFr fr ≤ b + 1 := by
  unfold lamFr lamOf
  have hm : maxTable (offTable fr.K fr.d) ≤ 2 ^ b := by
    unfold maxTable
    apply UPNodeSize_foldr_max_le
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    apply UPNodeSize_foldr_max_le
    intro y hy
    unfold offTable at hr
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hr
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hy
    split_ifs
    · exact Nat.one_le_two_pow
    · exact hd a c
  have := Nat.clog_le_of_le_pow hm
  omega

private theorem UPNodeSize_xszN_le (g : ℕ) (dN : ℕ → ℕ → ℕ) (o : Bool) (r : ℕ → ℕ) (M : ℕ)
    (hM : 1 ≤ M) (hd : ∀ a b, dN a b ≤ M) (hr : ∀ q, r q ≤ M) (u v : ℕ) :
    xszN g dN o r u v ≤ M := by
  unfold xszN cellLN cellRN d1N d2N dcN
  split_ifs <;> first | exact hM | exact hd _ _ | exact hr _

private theorem UPNodeSize_getD_getD_abs (l : List (List ℤ)) (M : ℕ)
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

private def UPNodeSize_ell (k : ℕ) : ℕ := (encNat k).length

private theorem UPNodeSize_ell_eq (k : ℕ) : UPNodeSize_ell k = 2 * k.size + 1 := by
  unfold UPNodeSize_ell encNat
  simp [List.length_flatMap, Nat.size_eq_bits_len]
  omega

private theorem UPNodeSize_descLen_eq (S : Shape) :
    descLen S = UPNodeSize_ell S.n + UPNodeSize_ell S.m + ∑ x : Fin S.n, UPNodeSize_ell (S.dom x) +
      ∑ c : Fin S.m, (UPNodeSize_ell (scopeList S c).length +
        ((scopeList S c).map fun x => UPNodeSize_ell x.val).sum) := by
  unfold descLen encNats shapeNats UPNodeSize_ell
  rw [List.length_flatMap]
  simp [List.map_append, List.sum_append, List.map_flatten, List.sum_flatten, List.map_map,
    List.map_ofFn, List.sum_ofFn, Function.comp_def]
  ring

private theorem UPNodeSize_dom_lt (S : Shape) (x : Fin S.n) : S.dom x < 2 ^ descLen S := by
  have h1 : UPNodeSize_ell (S.dom x) ≤ ∑ y : Fin S.n, UPNodeSize_ell (S.dom y) :=
    Finset.single_le_sum (f := fun y => UPNodeSize_ell (S.dom y)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ x)
  have h2 := UPNodeSize_descLen_eq S
  rw [UPNodeSize_ell_eq] at h1
  have h3 : (S.dom x).size ≤ descLen S := by omega
  exact lt_of_lt_of_le (Nat.lt_size_self _) (UPNodeSize_pow_mono h3)

/-- The facts about `sdata S` used below. -/
private theorem UPNodeSize_sd (S : Shape) :
    (sdata S).n ≤ descLen S ∧ (sdata S).m ≤ descLen S ∧ (sdata S).dom.length ≤ descLen S ∧
      (sdata S).sc.length ≤ descLen S ∧ (∀ x ∈ (sdata S).dom, x < 2 ^ descLen S) ∧
      (∀ l ∈ (sdata S).sc, l.length ≤ descLen S ∧ ∀ v ∈ l, v < descLen S) := by
  obtain ⟨hn, hm, -⟩ := descLen_bounds S
  refine ⟨hn, hm, by simpa [sdata] using hn, by simpa [sdata] using hm, ?_, ?_⟩
  · intro v hv
    simp only [sdata, List.mem_ofFn] at hv
    obtain ⟨x, rfl⟩ := hv
    exact UPNodeSize_dom_lt S x
  · intro l hl
    simp only [sdata, List.mem_ofFn] at hl
    obtain ⟨c, rfl⟩ := hl
    refine ⟨?_, ?_⟩
    · simp only [List.length_map, scopeList, Finset.length_sort]
      exact (Finset.card_le_univ _).trans (by simpa using hn)
    · intro v hv
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hv
      exact lt_of_lt_of_le y.isLt hn

private theorem UPNodeSize_d_le (S : Shape) (x : ℕ) : (sdata S).d x ≤ 2 ^ descLen S := by
  obtain ⟨-, -, -, -, hdom, -⟩ := UPNodeSize_sd S
  unfold SData.d
  rw [List.getD_eq_getElem?_getD]
  cases h : (sdata S).dom[x]? with
  | none => simpa using Nat.one_le_two_pow
  | some v => exact (hdom v (List.mem_of_getElem? h)).le

private theorem UPNodeSize_scope (S : Shape) (c : ℕ) :
    ((sdata S).scope c).length ≤ descLen S ∧ ∀ v ∈ (sdata S).scope c, v < descLen S := by
  obtain ⟨-, -, -, -, -, hsc⟩ := UPNodeSize_sd S
  unfold SData.scope
  rw [List.getD_eq_getElem?_getD]
  cases h : (sdata S).sc[c]? with
  | none => simp
  | some l => exact hsc l (List.mem_of_getElem? h)

private theorem UPNodeSize_prod_le (l : List ℕ) (D : ℕ) (h1 : l.length ≤ D)
    (h2 : ∀ x ∈ l, x ≤ 2 ^ D) : l.prod ≤ 2 ^ (D * D) := by
  refine (List.prod_le_pow_length l (2 ^ D) h2).trans ?_
  rw [← pow_mul]
  exact UPNodeSize_pow_mono (Nat.mul_le_mul_left _ h1)

private theorem UPNodeSize_cProd_le (S : Shape) (c : ℕ) :
    cProd (sdata S) c ≤ 2 ^ (descLen S * descLen S) := by
  unfold cProd
  apply UPNodeSize_prod_le
  · simpa using (UPNodeSize_scope S c).1
  · intro x hx
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
    exact UPNodeSize_d_le S v

private theorem UPNodeSize_edgeS_le (S : Shape) (a b : ℕ) :
    edgeS (sdata S) a b ≤ 2 ^ (descLen S * descLen S) := by
  unfold edgeS
  apply UPNodeSize_prod_le
  · simp only [List.length_map]
    unfold linkedN linked
    refine (List.length_filter_le _ _).trans ?_
    exact (UPNodeSize_scope S (min a b)).1
  · intro x hx
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
    exact UPNodeSize_d_le S v

private theorem UPNodeSize_domProd_le (S : Shape) :
    (sdata S).dom.prod ≤ 2 ^ (descLen S * descLen S) := by
  obtain ⟨-, -, hl, -, hdom, -⟩ := UPNodeSize_sd S
  exact UPNodeSize_prod_le _ _ hl fun x hx => (hdom x hx).le

private theorem UPNodeSize_size_sd (S : Shape) :
    size (sdata S) ≤ 4 * (descLen S + 3) ^ 3 := by
  obtain ⟨hn, hm, hdl, hsl, hdom, hsc⟩ := UPNodeSize_sd S
  set D := descLen S
  show size (sdata S).rep ≤ _
  simp only [SData.rep, UPNodeSize_size_prod]
  have hDD : D ≤ 2 ^ D := UPNodeSize_le_two_pow D
  have h1 := UPNodeSize_size_nat (sdata S).n D (hn.trans hDD)
  have h2 := UPNodeSize_size_nat (sdata S).m D (hm.trans hDD)
  have h3 := UPNodeSize_size_list_le (sdata S).dom (D + 2) D
    (fun x hx => UPNodeSize_size_nat x D (hdom x hx).le) hdl
  have h4 := UPNodeSize_size_list_le (sdata S).sc (D * (D + 3) + 1) D
    (fun l hl => UPNodeSize_size_list_le l (D + 2) D
      (fun v hv => UPNodeSize_size_nat v D (((hsc l hl).2 v hv).le.trans hDD)) (hsc l hl).1) hsl
  nlinarith

/-! ### Levels -/

private theorem UPNodeSize_Khat_pos (x0 i : ℕ) : 1 ≤ Khat x0 i := by
  rw [Khat_eq]; exact Nat.one_le_two_pow

private theorem UPNodeSize_ghat_pos (x0 i : ℕ) : 1 ≤ ghat x0 i :=
  (UPNodeSize_Khat_pos x0 i).trans (Khat_le_ghat x0 i)

private theorem UPNodeSize_ghat_le_succ (x0 i : ℕ) : ghat x0 i ≤ Khat x0 (i + 1) := by
  rw [Khat_succ]
  exact Nat.le_mul_of_pos_right _ (UPNodeSize_ghat_pos x0 i)

private theorem UPNodeSize_Khat_mono (x0 : ℕ) {i i' : ℕ} (h : i ≤ i') : Khat x0 i ≤ Khat x0 i' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans ((Khat_le_ghat x0 _).trans (UPNodeSize_ghat_le_succ x0 _))

private theorem UPNodeSize_kk_ge (x0 : ℕ) : ∀ j, j ≤ kk x0 j + 1
  | 0 => by simp
  | j + 1 => by
    have := UPNodeSize_kk_ge x0 j
    simp only [kk]
    omega

private theorem UPNodeSize_two_pow_le (x0 j : ℕ) : 2 ^ j ≤ 2 * Khat x0 j := by
  rw [Khat_eq, ← pow_succ']
  exact UPNodeSize_pow_mono (by have := UPNodeSize_kk_ge x0 j; omega)

private theorem UPNodeSize_j_le (x0 j : ℕ) : j + 1 ≤ 2 * Khat x0 j := by
  have := UPNodeSize_two_pow_le x0 j
  have : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
  omega

private theorem UPNodeSize_ghat_le (x0 j : ℕ) : ghat x0 j ≤ 8 * 2 ^ x0 * Khat x0 j ^ 4 := by
  unfold ghat
  have h1 := UPNodeSize_two_pow_le x0 j
  have h2 : 2 ^ (3 * j + x0) = (2 ^ j) ^ 3 * 2 ^ x0 := by rw [← pow_mul, ← pow_add]; ring_nf
  rw [h2]
  have h3 : (2 ^ j) ^ 3 ≤ (2 * Khat x0 j) ^ 3 := Nat.pow_le_pow_left h1 3
  calc (2 ^ j) ^ 3 * 2 ^ x0 * Khat x0 j ≤ (2 * Khat x0 j) ^ 3 * 2 ^ x0 * Khat x0 j := by gcongr
    _ = 8 * 2 ^ x0 * Khat x0 j ^ 4 := by ring

private theorem UPNodeSize_maxWidth_ge_one (S : Shape) (hS : S.Reduced) : 1 ≤ S.maxWidth := by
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

private theorem UPNodeSize_totalWidth_nonneg (S : Shape) (hS : S.Reduced) : 0 ≤ S.totalWidth := by
  obtain ⟨-, -, hd, -⟩ := hS
  unfold Shape.totalWidth Shape.cwidth
  apply Finset.sum_nonneg; intro c _
  apply Finset.sum_nonneg; intro y _
  unfold Shape.width
  apply Real.logb_nonneg (by norm_num)
  exact_mod_cast (show 1 ≤ S.dom y by have := hd y; omega)

private theorem UPNodeSize_firstTrue (p : ℕ → Bool) (N : ℕ) :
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

private theorem UPNodeSize_jSel_false (x0 j : ℕ) (sd : SData) (h : jSel x0 sd = some j) :
    levLt sd (Khat x0 j) = false := by
  unfold jSel at h
  split at h
  · simp at h
  rename_i h0
  simp only [Option.some.injEq] at h
  cases j with
  | zero => simpa using h0
  | succ i =>
    have := UPNodeSize_firstTrue (fun i => levLt sd (Khat x0 (i + 1)))
      (Nat.size (Nat.size (Dtot sd)) + 1) i (by omega)
    simpa using this

private theorem UPNodeSize_Ktop (x0 j : ℕ) (S : Shape) (hS : S.Reduced)
    (h : jSel x0 (sdata S) = some j) : Khat x0 j ≤ descLen S := by
  have h1 := UPNodeSize_jSel_false x0 j _ h
  have h2 : ¬ (S.totalWidth / S.maxWidth < (Khat x0 j : ℝ) ^ 30) := by
    rw [← levLt_iff S hS]; simp [h1]
  have hB := UPNodeSize_maxWidth_ge_one S hS
  have hL := UPNodeSize_totalWidth_nonneg S hS
  have h3 : S.totalWidth / S.maxWidth ≤ S.totalWidth := div_le_self hL hB
  have h4 := (descLen_bounds S).2.2
  have h5 : ((Khat x0 j ^ 30 : ℕ) : ℝ) ≤ ((descLen S ^ 2 : ℕ) : ℝ) := by
    push_cast; linarith
  have h6 : Khat x0 j ^ 30 ≤ descLen S ^ 2 := by exact_mod_cast h5
  have h7 := UPNodeSize_Khat_pos x0 j
  have h8 : Khat x0 j ^ 2 ≤ Khat x0 j ^ 30 := Nat.pow_le_pow_right h7 (by norm_num)
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 (h8.trans h6)

/-! ### The pieces table -/

private theorem UPNodeSize_hom (M : ℕ) (inv : ℕ → ℕ) (hinv : ∀ k, inv k % M = inv k) (K : ℕ) :
    (modOps M inv).Hom (modOps M inv) (· % M) K where
  zero := by simp [modOps]
  one := by simp [modOps]
  add a b := by simp [modOps, Nat.add_mod]
  mul a b := by simp [modOps, Nat.mul_mod]
  neg a := by simp [modOps]
  nat k := by simp [modOps]
  inv k _ _ := by simp [modOps, hinv]

private theorem UPNodeSize_MC_pos (c1 lam : ℕ) : 0 < MC c1 lam := by unfold MC; omega

/-- Every computed value is a residue. -/
private theorem UPNodeSize_vals (c1 lam : ℕ) :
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
  have hf := UPNodeSize_hom (MC c1 lam) (invMod c1 lam) (fun k => by unfold invMod; simp)
    (4 * h)
  have e1 : ht.map (List.map (· % MC c1 lam)) = ht := hf.map_hTab (4 * h) le_rfl
  have e2 : et.map (List.map (· % MC c1 lam)) = et := hf.map_eTab (4 * h) le_rfl
  have hM := UPNodeSize_MC_pos c1 lam
  have key : ∀ v : ℕ, v % MC c1 lam = v → v < MC c1 lam := fun v hv => hv ▸ Nat.mod_lt _ hM
  refine ⟨fun θ x y u v => key _ ?_, fun θ a b ℓ => key _ ?_, fun θ a b ℓ => key _ ?_,
    fun θ a b ℓ => key _ ?_, fun θ a b ℓ => key _ ?_⟩
  · have := hf.map_AC h ht et θ x y u v; rw [e1, e2] at this; exact this
  · have := hf.map_frC h ht et θ a b ℓ; rw [e1, e2] at this; exact this
  · have := hf.map_hrC h ht et θ a b ℓ; rw [e1, e2] at this; exact this
  · have := hf.map_fcC h ht et θ a b ℓ; rw [e1, e2] at this; exact this
  · have := hf.map_hcC h ht et θ a b ℓ; rw [e1, e2] at this; exact this

private theorem UPNodeSize_signed (M v : ℕ) (hv : v < M) : (signedOf M v).natAbs ≤ M := by
  unfold signedOf
  split_ifs <;> omega

private theorem UPNodeSize_facTab_mem (N B : ℕ) (c : ℕ → ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℤ) (M : ℕ)
    (hF : ∀ θ a b ℓ, (F θ a b ℓ).natAbs ≤ M) : ∀ r ∈ facTab N B c F, ∀ x ∈ r, x.natAbs ≤ M := by
  intro r hr x hx
  unfold facTab at hr
  simp only [List.mem_map, List.mem_range] at hr
  obtain ⟨θ, -, rfl⟩ := hr
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hx
  obtain ⟨a, -, b, -, ℓ, -, rfl⟩ := hx
  exact hF θ a b ℓ

private theorem UPNodeSize_facTab_len (N B : ℕ) (c : ℕ → ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℤ) (L : ℕ)
    (hc : ∀ θ < N, B * (B * 2 ^ c θ) ≤ L) : ∀ r ∈ facTab N B c F, r.length ≤ L := by
  intro r hr
  unfold facTab at hr
  simp only [List.mem_map, List.mem_range] at hr
  obtain ⟨θ, hθ, rfl⟩ := hr
  simpa [List.length_flatMap] using hc θ hθ

private theorem UPNodeSize_flatMap_len {β : Type} (n B : ℕ) (f : ℕ → List β)
    (hf : ∀ i < n, (f i).length ≤ B) : ((List.range n).flatMap f).length ≤ n * B := by
  rw [List.length_flatMap]
  have := List.sum_le_length_nsmul (((List.range n).map fun i => (f i).length)) B (by
    intro y hy; obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy; exact hf i (List.mem_range.1 hi))
  simpa using this

private theorem UPNodeSize_clog (n : ℕ) : 2 ^ Nat.clog 2 n ≤ 2 * n + 1 := by
  rcases Nat.lt_or_ge 1 n with h | h
  · have h1 := Nat.pow_pred_clog_lt_self 2 h
    have h2 : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) h
    have h3 : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n).pred := by
      rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos h2).symm
    omega
  · have : Nat.clog 2 n = 0 := Nat.clog_of_right_le_one h 2
    rw [this]; omega

private def UPNodeSize_NB (cH Λ : ℕ) : ℕ := 4 * cH * Λ ^ 2 + 1
private def UPNodeSize_RB (cH cP Λ : ℕ) : ℕ := (2 * cH * Λ ^ 2 + 1) * Λ ^ cP
private def UPNodeSize_BM (cH c1 Λ : ℕ) : ℕ := UPNodeSize_NB cH Λ ^ 2 * (Λ ^ c1 + 2) + 1
private def UPNodeSize_IL (cH cP Λ : ℕ) : ℕ := Λ ^ 4 * (2 * UPNodeSize_RB cH cP Λ + 1)
private def UPNodeSize_ST (cH cP c1 Λ : ℕ) : ℕ :=
  2 * Λ + 1 + (UPNodeSize_NB cH Λ + 2) +
    2 * (UPNodeSize_NB cH Λ * (2 * UPNodeSize_RB cH cP Λ + 4) + 1) +
    5 * (UPNodeSize_NB cH Λ * (UPNodeSize_IL cH cP Λ * (UPNodeSize_BM cH c1 Λ + 3) + 2) + 1)

/-- The bounds on a pieces table. -/
private theorem UPNodeSize_tab (cH cP c1 : ℕ) (hcH : ∀ lam : ℕ, 1 ≤ lam → hchC lam ≤ cH * lam ^ 2)
    (hcP : ∀ lam : ℕ, 1 ≤ lam → ∀ E ≤ 4 * RingCSP.Rcsp.Pc.hch lam + 1, (partsL E).length ≤ 2 ^ (cP * lam))
    (lam Λ : ℕ) (h1 : 1 ≤ lam) (h2 : 2 ^ lam ≤ Λ) :
    (piecesTab c1 lam).lam = lam ∧ (piecesTab c1 lam).N ≤ UPNodeSize_NB cH Λ ∧
      MC c1 lam ≤ 2 ^ UPNodeSize_BM cH c1 Λ ∧
      (∀ r ∈ (piecesTab c1 lam).A, ∀ x ∈ r, x.natAbs ≤ MC c1 lam) ∧
      (∀ r ∈ (piecesTab c1 lam).fr, ∀ x ∈ r, x.natAbs ≤ MC c1 lam) ∧
      (∀ r ∈ (piecesTab c1 lam).hr, ∀ x ∈ r, x.natAbs ≤ MC c1 lam) ∧
      (∀ r ∈ (piecesTab c1 lam).fc, ∀ x ∈ r, x.natAbs ≤ MC c1 lam) ∧
      (∀ r ∈ (piecesTab c1 lam).hc, ∀ x ∈ r, x.natAbs ≤ MC c1 lam) ∧
      size (piecesTab c1 lam) ≤ UPNodeSize_ST cH cP c1 Λ := by
  have hlΛ : lam ≤ Λ := (Nat.lt_two_pow_self).le.trans h2
  have hhe : hchC lam = RingCSP.Rcsp.Pc.hch lam := hchC_eq lam
  set h := hchC lam with hdef
  have hh : h ≤ cH * Λ ^ 2 :=
    (hcH lam h1).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlΛ 2))
  have hP : 2 ^ (cP * lam) ≤ Λ ^ cP := by
    rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left h2 _
  have hparts : ∀ E ≤ 4 * h + 1, (partsL E).length ≤ Λ ^ cP := fun E hE =>
    (hcP lam h1 E (by rw [← hhe]; exact hE)).trans hP
  have hNB : 4 * h + 1 ≤ UPNodeSize_NB cH Λ := by
    unfold UPNodeSize_NB; have : 4 * cH * Λ ^ 2 = 4 * (cH * Λ ^ 2) := by ring
    omega
  have hRB : (2 * h + 1) * Λ ^ cP ≤ UPNodeSize_RB cH cP Λ := by
    unfold UPNodeSize_RB; have : 2 * cH * Λ ^ 2 = 2 * (cH * Λ ^ 2) := by ring
    exact Nat.mul_le_mul_right _ (by omega)
  have hrow : ∀ θ < 4 * h + 1, (rowL h ((θ : ℤ) - 2 * h)).length ≤ UPNodeSize_RB cH cP Λ := by
    intro θ hθ
    refine le_trans ?_ hRB
    unfold rowL
    apply UPNodeSize_flatMap_len
    intro i hi
    split_ifs with hs
    · rw [List.length_map]; exact hparts _ (by omega)
    · simp
  have hcol : ∀ θ < 4 * h + 1, (colL h ((θ : ℤ) - 2 * h)).length ≤ UPNodeSize_RB cH cP Λ := by
    intro θ hθ
    refine le_trans ?_ hRB
    unfold colL
    apply UPNodeSize_flatMap_len
    intro i hi
    split_ifs with hs
    · rw [List.length_map]; exact hparts _ (by omega)
    · simp
  -- the modulus
  have hMC : MC c1 lam ≤ 2 ^ UPNodeSize_BM cH c1 Λ := by
    unfold MC DC NC UPNodeSize_BM
    rw [← hdef]
    have e1 : (4 * h + 1).factorial ≤ 2 ^ ((4 * h + 1) * (4 * h + 1)) := by
      refine (Nat.factorial_le_pow _).trans ?_
      rw [pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    have e2 : 2 ^ (c1 * lam) ≤ Λ ^ c1 := by
      rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left h2 _
    have e3 : (4 * h + 1) * (4 * h + 1) ≤ UPNodeSize_NB cH Λ ^ 2 := by
      rw [← pow_two]; exact Nat.pow_le_pow_left hNB 2
    have e4 : (4 * h + 1).factorial ^ (2 ^ (c1 * lam) + 2) ≤
        2 ^ (UPNodeSize_NB cH Λ ^ 2 * (Λ ^ c1 + 2)) := by
      refine (Nat.pow_le_pow_left e1 _).trans ?_
      rw [← pow_mul]
      exact UPNodeSize_pow_mono (Nat.mul_le_mul e3 (by omega))
    have : 1 ≤ 2 ^ (UPNodeSize_NB cH Λ ^ 2 * (Λ ^ c1 + 2)) := Nat.one_le_two_pow
    have e5 := pow_succ 2 (UPNodeSize_NB cH Λ ^ 2 * (Λ ^ c1 + 2))
    omega
  obtain ⟨vA, vfr, vhr, vfc, vhc⟩ := UPNodeSize_vals c1 lam
  have hS := fun v hv => UPNodeSize_signed (MC c1 lam) v hv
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
    UPNodeSize_facTab_mem _ _ _ _ _ fun θ a b ℓ => hF _ _ (vfr _ _ _ _)
  have hhr : ∀ r ∈ (piecesTab c1 lam).hr, ∀ x ∈ r, x.natAbs ≤ MC c1 lam :=
    UPNodeSize_facTab_mem _ _ _ _ _ fun θ a b ℓ => hF _ _ (vhr _ _ _ _)
  have hfc : ∀ r ∈ (piecesTab c1 lam).fc, ∀ x ∈ r, x.natAbs ≤ MC c1 lam :=
    UPNodeSize_facTab_mem _ _ _ _ _ fun θ a b ℓ => hF _ _ (vfc _ _ _ _)
  have hhc : ∀ r ∈ (piecesTab c1 lam).hc, ∀ x ∈ r, x.natAbs ≤ MC c1 lam :=
    UPNodeSize_facTab_mem _ _ _ _ _ fun θ a b ℓ => hF _ _ (vhc _ _ _ _)
  refine ⟨rfl, hNB, hMC, hA, hfr, hhr, hfc, hhc, ?_⟩
  -- the size
  have hB4 : (2 ^ lam) * ((2 ^ lam) * ((2 ^ lam) * (2 ^ lam))) ≤ UPNodeSize_IL cH cP Λ := by
    unfold UPNodeSize_IL
    have : (2 ^ lam) * ((2 ^ lam) * ((2 ^ lam) * (2 ^ lam))) ≤ Λ * (Λ * (Λ * Λ)) := by
      gcongr
    have e : Λ * (Λ * (Λ * Λ)) = Λ ^ 4 := by ring
    rw [e] at this
    exact this.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hIL : ∀ c : ℕ, 2 ^ c ≤ 2 * UPNodeSize_RB cH cP Λ + 1 →
      2 ^ lam * (2 ^ lam * 2 ^ c) ≤ UPNodeSize_IL cH cP Λ := by
    intro c hc
    unfold UPNodeSize_IL
    have : 2 ^ lam * (2 ^ lam * 2 ^ c) ≤ Λ * (Λ * (2 * UPNodeSize_RB cH cP Λ + 1)) := by gcongr
    have : Λ * Λ ≤ Λ ^ 4 := by
      rcases Nat.eq_zero_or_pos Λ with h0 | h0
      · simp [h0]
      · rw [← pow_two]; exact Nat.pow_le_pow_right h0 (by norm_num)
    nlinarith
  have hent : ∀ l : List (List ℤ), (∀ r ∈ l, ∀ x ∈ r, x.natAbs ≤ MC c1 lam) →
      l.length ≤ UPNodeSize_NB cH Λ → (∀ r ∈ l, r.length ≤ UPNodeSize_IL cH cP Λ) →
      size l ≤ UPNodeSize_NB cH Λ * (UPNodeSize_IL cH cP Λ * (UPNodeSize_BM cH c1 Λ + 3) + 2)
        + 1 := by
    intro l hl hlen hr
    have := UPNodeSize_size_list_le l (UPNodeSize_IL cH cP Λ * (UPNodeSize_BM cH c1 Λ + 3) + 1)
      _ (fun r hr' => UPNodeSize_size_list_le r (UPNodeSize_BM cH c1 Λ + 2) _
        (fun x hx => UPNodeSize_size_int x _ ((hl r hr' x hx).trans hMC)) (hr r hr')) hlen
    exact this
  have hlenN : ∀ {β : Type} (f : ℕ → β), ((List.range (4 * h + 1)).map f).length ≤
      UPNodeSize_NB cH Λ := fun f => by simpa using hNB
  have s1 := hent _ hA (hlenN _) (by
    intro r hr
    simp only [piecesTab, tabOfOps, List.mem_map, List.mem_range] at hr
    obtain ⟨θ, -, rfl⟩ := hr
    simpa [List.length_flatMap] using hB4)
  have hcr : ∀ θ < 4 * h + 1, 2 ^ Nat.clog 2 (rowL h ((θ : ℤ) - 2 * h)).length ≤
      2 * UPNodeSize_RB cH cP Λ + 1 := fun θ hθ =>
    (UPNodeSize_clog _).trans (by have := hrow θ hθ; omega)
  have hcc : ∀ θ < 4 * h + 1, 2 ^ Nat.clog 2 (colL h ((θ : ℤ) - 2 * h)).length ≤
      2 * UPNodeSize_RB cH cP Λ + 1 := fun θ hθ =>
    (UPNodeSize_clog _).trans (by have := hcol θ hθ; omega)
  have s2 := hent _ hfr (hlenN _) (UPNodeSize_facTab_len _ _ _ _ _ fun θ hθ => hIL _ (hcr θ hθ))
  have s3 := hent _ hhr (hlenN _) (UPNodeSize_facTab_len _ _ _ _ _ fun θ hθ => hIL _ (hcr θ hθ))
  have s4 := hent _ hfc (hlenN _) (UPNodeSize_facTab_len _ _ _ _ _ fun θ hθ => hIL _ (hcc θ hθ))
  have s5 := hent _ hhc (hlenN _) (UPNodeSize_facTab_len _ _ _ _ _ fun θ hθ => hIL _ (hcc θ hθ))
  have hclist : ∀ F : ℕ → ℕ, (∀ θ < 4 * h + 1, 2 ^ F θ ≤ 2 * UPNodeSize_RB cH cP Λ + 1) →
      size ((List.range (4 * h + 1)).map F) ≤
        UPNodeSize_NB cH Λ * (2 * UPNodeSize_RB cH cP Λ + 4) + 1 := by
    intro F hF'
    refine UPNodeSize_size_list_le _ (2 * UPNodeSize_RB cH cP Λ + 3) _ ?_ (hlenN _)
    intro x hx
    obtain ⟨θ, hθ, rfl⟩ := List.mem_map.1 hx
    refine UPNodeSize_size_nat _ (2 * UPNodeSize_RB cH cP Λ + 1) ?_
    exact (UPNodeSize_le_two_pow _).trans (UPNodeSize_pow_mono
      ((Nat.lt_two_pow_self (n := F θ)).le.trans (hF' θ (List.mem_range.1 hθ))))
  have s6 := hclist _ hcr
  have s7 := hclist _ hcc
  have s8 := UPNodeSize_size_nat (4 * h + 1) (UPNodeSize_NB cH Λ)
    (hNB.trans (UPNodeSize_le_two_pow _))
  have s9 := UPNodeSize_size_unary lam
  show size (piecesTab c1 lam).rep ≤ _
  simp only [PTab.rep, UPNodeSize_size_prod]
  unfold UPNodeSize_ST
  simp only [piecesTab, tabOfOps] at s1 s2 s3 s4 s5 s6 s7 s8 ⊢
  simp only [← hdef] at s1 s2 s3 s4 s5 ⊢
  have := hlΛ
  omega

/-! ### Parameters and the frame invariant -/

/-- The level of the root (`0` for the brute-force root). -/
private def UPNodeSize_j (x0 : ℕ) (S : Shape) : ℕ := (jSel x0 (sdata S)).getD 0

/-- `K̂_j`. -/
private def UPNodeSize_Kt (x0 : ℕ) (S : Shape) : ℕ := Khat x0 (UPNodeSize_j x0 S)

private def UPNodeSize_V (x0 l : ℕ) : ℕ := 20 ^ (l + 1) * Khat x0 l ^ 10

private def UPNodeSize_Q (x0 : ℕ) (S : Shape) : ℕ :=
  (UPNodeSize_Kt x0 S ^ 12 * descLen S ^ 4 + 1) * UPNodeSize_V x0 (UPNodeSize_j x0 S)

/-- The level lists below the root. -/
private def UPNodeSize_ksL (x0 : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | l + 1 => ksU x0 l

private theorem UPNodeSize_ksL_succ (x0 l : ℕ) :
    UPNodeSize_ksL x0 (l + 1) = (Khat x0 l, ghat x0 l) :: UPNodeSize_ksL x0 l := by
  cases l with
  | zero => simp [UPNodeSize_ksL, ksU]
  | succ l => simp [UPNodeSize_ksL, ksU, List.range_succ]

private theorem UPNodeSize_V_pos (x0 l : ℕ) : 1 ≤ UPNodeSize_V x0 l := by
  unfold UPNodeSize_V
  have := UPNodeSize_Khat_pos x0 l
  have : 1 ≤ 20 ^ (l + 1) := Nat.one_le_pow _ _ (by norm_num)
  have : 1 ≤ Khat x0 l ^ 10 := Nat.one_le_pow _ _ (by omega)
  nlinarith

private theorem UPNodeSize_Kt_pos (x0 : ℕ) (S : Shape) : 1 ≤ UPNodeSize_Kt x0 S :=
  UPNodeSize_Khat_pos x0 _

/-- The invariant of a frame at level `l` (context `ctx` below it). -/
private def UPNodeSize_FrOK (c1 x0 : ℕ) (S : Shape) (Λ l : ℕ) (fr : UFrame) (ctx : UCtx) : Prop :=
  (∃ β, (∀ u v, fr.bD u v ≤ 2 ^ β) ∧
    (fr.g ^ 2 * fr.bN ^ 2 * β + 1) * UPNodeSize_V x0 l ≤ UPNodeSize_Q x0 S) ∧
  1 ≤ fr.g ∧ fr.g ≤ UPNodeSize_Kt x0 S ^ 6 ∧ fr.K ≤ UPNodeSize_Kt x0 S ∧
  fr.bN ≤ descLen S + 2 * UPNodeSize_Kt x0 S ^ 4 ∧ l ≤ UPNodeSize_j x0 S ∧
  (∀ x ∈ fr.pi, x ≤ 2 ^ (UPNodeSize_Kt x0 S ^ 7)) ∧
  match fr with
  | .gen sd _ _ => sd = sdata S ∧ ctx = []
  | .amp T s tab _ pi => pi.length = ghat x0 l ∧
      ∃ fr' ctx', ctx = fr' :: ctx' ∧ T = tableOf fr'.K fr'.d ∧ tab = piecesTab c1 (lamFr fr') ∧
        2 ^ lamFr fr' ≤ Λ ∧ s < tab.N ^ nRect (ghat x0 l)

/-- The invariant of a context whose head is at level `l`. -/
private def UPNodeSize_CtxOK (c1 x0 : ℕ) (S : Shape) (Λ : ℕ) : ℕ → UCtx → Prop
  | _, [] => False
  | l, fr :: ctx => UPNodeSize_FrOK c1 x0 S Λ l fr ctx ∧
      (ctx = [] ∨ UPNodeSize_CtxOK c1 x0 S Λ (l + 1) ctx)

private theorem UPNodeSize_frame_d (c1 x0 : ℕ) (S : Shape) (Λ l : ℕ) (fr : UFrame) (ctx : UCtx)
    (h : UPNodeSize_FrOK c1 x0 S Λ l fr ctx) :
    ∃ b, (∀ A B, fr.d A B ≤ 2 ^ b) ∧ (∀ a c, fr.lineD a c ≤ 2 ^ b) ∧
      (b + 1) * UPNodeSize_V x0 l ≤ UPNodeSize_Q x0 S := by
  obtain ⟨⟨β, hβ, hQ⟩, hg, -⟩ := h
  refine ⟨fr.g ^ 2 * fr.bN ^ 2 * β, ?_, ?_, hQ⟩
  · intro A B
    have := UPNodeSize_cdProd_le fr.g fr.lineD fr.piF A B (fr.bN ^ 2 * β) (fun a c =>
      UPNodeSize_cdProd_le fr.bN fr.bD fr.mu a c β hβ)
    rw [← mul_assoc] at this
    exact this
  · intro a c
    refine (UPNodeSize_cdProd_le fr.bN fr.bD fr.mu a c β hβ).trans (UPNodeSize_pow_mono ?_)
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by positivity)

private theorem UPNodeSize_frame_dQ (c1 x0 : ℕ) (S : Shape) (Λ l : ℕ) (fr : UFrame) (ctx : UCtx)
    (h : UPNodeSize_FrOK c1 x0 S Λ l fr ctx) :
    ∃ b, (∀ A B, fr.d A B ≤ 2 ^ b) ∧ (∀ a c, fr.lineD a c ≤ 2 ^ b) ∧ b ≤ UPNodeSize_Q x0 S := by
  obtain ⟨b, h1, h2, h3⟩ := UPNodeSize_frame_d c1 x0 S Λ l fr ctx h
  refine ⟨b, h1, h2, ?_⟩
  have := UPNodeSize_V_pos x0 l
  nlinarith

private theorem UPNodeSize_gen_ok (c1 x0 : ℕ) (S : Shape) (Λ : ℕ) (k : ℕ)
    (hk : k < UPNodeSize_Kt x0 S ^ (UPNodeSize_Kt x0 S ^ 6)) :
    UPNodeSize_FrOK c1 x0 S Λ (UPNodeSize_j x0 S)
      (genFrameU (sdata S) (UPNodeSize_Kt x0 S) k) [] := by
  set K := UPNodeSize_Kt x0 S with hK
  set D := descLen S
  have hK1 : 1 ≤ K := UPNodeSize_Kt_pos x0 S
  have hg : (genFrameU (sdata S) K k).g = K ^ 6 := by
    simp [genFrameU, UFrame.g, UFrame.pi, listOf]
  have hbN : (genFrameU (sdata S) K k).bN ≤ D := by
    simp only [genFrameU, UFrame.bN]
    exact (UPNodeSize_sd S).2.2.2.1
  refine ⟨⟨D * D, ?_, ?_⟩, ?_, ?_, ?_, ?_, le_rfl, ?_, rfl, rfl⟩
  · intro u v
    exact UPNodeSize_edgeS_le S u v
  · rw [hg]
    unfold UPNodeSize_Q
    rw [← hK]
    apply Nat.mul_le_mul_right
    have h1 : (genFrameU (sdata S) K k).bN ^ 2 ≤ D ^ 2 := Nat.pow_le_pow_left hbN 2
    calc (K ^ 6) ^ 2 * (genFrameU (sdata S) K k).bN ^ 2 * (D * D) + 1
        ≤ (K ^ 6) ^ 2 * D ^ 2 * (D * D) + 1 := by gcongr
      _ = K ^ 12 * D ^ 4 + 1 := by ring
  · rw [hg]; exact Nat.one_le_pow _ _ hK1
  · rw [hg]
  · exact le_rfl
  · have : 2 * K ^ 4 ≥ 0 := Nat.zero_le _
    omega
  · intro x hx
    simp only [genFrameU, UFrame.pi] at hx
    refine (UPNodeSize_listOf_le _ _ k (fun i => UPNodeSize_mrDigit_le _ _ _) x hx).trans ?_
    refine hk.le.trans ?_
    calc K ^ (K ^ 6) ≤ (2 ^ K) ^ (K ^ 6) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (K ^ 7) := by rw [← pow_mul]; ring_nf

private theorem UPNodeSize_amp_arith (g K b I : ℕ) (hg : 1 ≤ g) (hK : K ≤ g) (n : ℕ)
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

private theorem UPNodeSize_amp_ok (c1 x0 : ℕ) (S : Shape) (Λ i : ℕ) (tab : PTab) (s k : ℕ)
    (fr : UFrame) (ctx : UCtx) (hctx : UPNodeSize_CtxOK c1 x0 S Λ (i + 1) (fr :: ctx))
    (htab : tab = piecesTab c1 (lamFr fr)) (hΛ : 2 ^ lamFr fr ≤ Λ)
    (hs : s < tab.N ^ nRect (ghat x0 i)) (hk : k < Khat x0 i ^ ghat x0 i) :
    UPNodeSize_FrOK c1 x0 S Λ i (ampFrame (UPNodeSize_ksL x0 (i + 1)) tab s fr k) (fr :: ctx) := by
  rw [UPNodeSize_ksL_succ]
  simp only [ampFrame, List.headD_cons]
  set g := ghat x0 i with hgdef
  set K := Khat x0 i with hKdef
  have hfr := hctx.1
  obtain ⟨b, hd, -, hbQ⟩ := UPNodeSize_frame_d c1 x0 S Λ (i + 1) fr ctx hfr
  have hij : i + 1 ≤ UPNodeSize_j x0 S := hfr.2.2.2.2.2.1
  have hg1 : 1 ≤ g := UPNodeSize_ghat_pos x0 i
  have hgK : g ≤ UPNodeSize_Kt x0 S :=
    (UPNodeSize_ghat_le_succ x0 i).trans (UPNodeSize_Khat_mono x0 hij)
  have hKK : K ≤ UPNodeSize_Kt x0 S := UPNodeSize_Khat_mono x0 (by omega)
  have hKg : K ≤ g := Khat_le_ghat x0 i
  have hKt1 := UPNodeSize_Kt_pos x0 S
  have hT : ∀ x y, tbl (tableOf fr.K fr.d) x y ≤ 2 ^ b := UPNodeSize_tbl_le _ _ _ hd
  have hlam : lamFr fr ≤ b + 1 := UPNodeSize_lamFr_le fr b hd
  have hn := nRect_le g
  have hpiL : (listOf g (groupMap g K k)).length = g := UPNodeSize_listOf_length _ _
  refine ⟨⟨2 * b + 2, ?_, ?_⟩, ?_, ?_, ?_, ?_, by omega, ?_, hpiL, fr, ctx, rfl, rfl, htab, hΛ, hs⟩
  · intro u v
    simp only [UFrame.bD, hpiL]
    apply UPNodeSize_xszN_le
    · exact Nat.one_le_two_pow
    · intro x y; exact (hT x y).trans (UPNodeSize_pow_mono (by omega))
    · intro q
      unfold rU
      split_ifs with hc
      · refine UPNodeSize_pow_mono (hc.trans ?_)
        rw [htab]; show 2 * lamFr fr ≤ 2 * b + 2; omega
      · unfold d1N d2N dcN
        calc tbl _ _ _ * tbl _ _ _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul (hT _ _) (hT _ _)
          _ = 2 ^ (2 * b) := by rw [← pow_add]; ring_nf
          _ ≤ _ := UPNodeSize_pow_mono (by omega)
  · simp only [UFrame.g, UFrame.bN, UFrame.pi, hpiL]
    refine le_trans ?_ hbQ
    unfold UPNodeSize_V
    rw [Khat_succ, ← hgdef, ← hKdef]
    exact UPNodeSize_amp_arith g K b i hg1 hKg (nRect g) hn
  · simp only [UFrame.g, UFrame.pi, hpiL]; exact hg1
  · simp only [UFrame.g, UFrame.pi, hpiL]
    exact hgK.trans (Nat.le_self_pow (by norm_num) _)
  · exact hKK
  · simp only [UFrame.bN, hpiL]
    have h1 : g * g ≤ g ^ 4 := by
      rw [← pow_two]; exact Nat.pow_le_pow_right hg1 (by norm_num)
    have h2 : g ^ 4 ≤ UPNodeSize_Kt x0 S ^ 4 := Nat.pow_le_pow_left hgK 4
    omega
  · intro x hx
    simp only [UFrame.pi] at hx
    refine (UPNodeSize_listOf_le _ _ k (fun i => UPNodeSize_mrDigit_le _ _ _) x hx).trans ?_
    refine hk.le.trans ?_
    calc K ^ g ≤ (2 ^ K) ^ g := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (K * g) := by rw [← pow_mul]
      _ ≤ 2 ^ (UPNodeSize_Kt x0 S ^ 7) := by
        apply UPNodeSize_pow_mono
        calc K * g ≤ UPNodeSize_Kt x0 S * UPNodeSize_Kt x0 S := Nat.mul_le_mul hKK hgK
          _ = UPNodeSize_Kt x0 S ^ 2 := by ring
          _ ≤ _ := Nat.pow_le_pow_right hKt1 (by norm_num)

/-! ### The node invariant -/

private def UPNodeSize_ViewOK (W : ℕ) (z : List ℕ) : Prop := z.length ≤ W ∧ ∀ x ∈ z, x ≤ 2 ^ W

/-- What the bound `W` has to dominate. -/
private def UPNodeSize_WOK (c1 x0 : ℕ) (S : Shape) (Λ W : ℕ) : Prop :=
  UPNodeSize_Kt x0 S ^ 2 * UPNodeSize_Q x0 S ≤ W ∧ UPNodeSize_Kt x0 S ^ 7 ≤ W ∧
  descLen S * descLen S + descLen S + 2 * UPNodeSize_Kt x0 S ^ 4 ≤ W ∧
  size (sdata S) ≤ W ∧ ghat x0 (UPNodeSize_j x0 S) ≤ W ∧
  ∀ lam, 1 ≤ lam → 2 ^ lam ≤ Λ →
    (piecesTab c1 lam).N * UPNodeSize_Kt x0 S ^ 4 ≤ W ∧ size (piecesTab c1 lam) ≤ W ∧
    (∀ r ∈ (piecesTab c1 lam).A, ∀ x ∈ r, x.natAbs ≤ 2 ^ W) ∧
    (∀ r ∈ (piecesTab c1 lam).fr, ∀ x ∈ r, x.natAbs ≤ 2 ^ W) ∧
    (∀ r ∈ (piecesTab c1 lam).hr, ∀ x ∈ r, x.natAbs ≤ 2 ^ W) ∧
    (∀ r ∈ (piecesTab c1 lam).fc, ∀ x ∈ r, x.natAbs ≤ 2 ^ W) ∧
    (∀ r ∈ (piecesTab c1 lam).hc, ∀ x ∈ r, x.natAbs ≤ 2 ^ W)

private def UPNodeSize_Inv (c1 x0 : ℕ) (S : Shape) (Λ W : ℕ) : UNode → Prop
  | .cst v => v.natAbs ≤ 2 ^ W
  | .ev q => q.1 ≤ descLen S ∧ q.2.length ≤ descLen S ∧
      ∀ x ∈ q.2, x ≤ 2 ^ (descLen S * descLen S)
  | .bfAll sd => sd = sdata S
  | .bfAsg sd φ => sd = sdata S ∧ φ ≤ 2 ^ (descLen S * descLen S)
  | .root ks sd => ks = UPNodeSize_ksL x0 (UPNodeSize_j x0 S + 1) ∧ sd = sdata S
  | .znf ks ctx => ∃ l, ks = UPNodeSize_ksL x0 l ∧ UPNodeSize_CtxOK c1 x0 S Λ l ctx
  | .ampSum ks tab ctx => ∃ l fr ctx', ks = UPNodeSize_ksL x0 l ∧ ctx = fr :: ctx' ∧
      UPNodeSize_CtxOK c1 x0 S Λ l ctx ∧ tab = piecesTab c1 (lamFr fr) ∧ 2 ^ lamFr fr ≤ Λ
  | .sigma ks tab s ctx => (∃ l fr ctx', ks = UPNodeSize_ksL x0 l ∧ ctx = fr :: ctx' ∧
      UPNodeSize_CtxOK c1 x0 S Λ l ctx ∧ tab = piecesTab c1 (lamFr fr) ∧ 2 ^ lamFr fr ≤ Λ) ∧
      s < tab.N ^ nRect (ks.headD (0, 0)).2
  | .bfProd y ctx => (∃ l, UPNodeSize_CtxOK c1 x0 S Λ l ctx) ∧ y ≤ 2 ^ W
  | .classSum fr ctx A z => (∃ l, UPNodeSize_CtxOK c1 x0 S Λ l (fr :: ctx)) ∧ A ≤ W ∧
      UPNodeSize_ViewOK W z
  | .classProd fr ctx A z y => (∃ l, UPNodeSize_CtxOK c1 x0 S Λ l (fr :: ctx)) ∧ A ≤ W ∧
      UPNodeSize_ViewOK W z ∧ y ≤ 2 ^ W
  | .lineSum fr ctx a w => (∃ l, UPNodeSize_CtxOK c1 x0 S Λ l (fr :: ctx)) ∧ a ≤ W ∧
      UPNodeSize_ViewOK W w
  | .lineProd fr ctx a w y => (∃ l, UPNodeSize_CtxOK c1 x0 S Λ l (fr :: ctx)) ∧ a ≤ W ∧
      UPNodeSize_ViewOK W w ∧ y ≤ 2 ^ W
  | .rtSumS sd c w => sd = sdata S ∧ c ≤ descLen S ∧ UPNodeSize_ViewOK W w

private theorem UPNodeSize_headD_le (x0 : ℕ) (S : Shape) (l : ℕ) (hl : l ≤ UPNodeSize_j x0 S) :
    ((UPNodeSize_ksL x0 l).headD (0, 0)).1 ≤ UPNodeSize_Kt x0 S ∧
      ((UPNodeSize_ksL x0 l).headD (0, 0)).2 ≤ UPNodeSize_Kt x0 S := by
  cases l with
  | zero => simp [UPNodeSize_ksL]
  | succ i =>
    rw [UPNodeSize_ksL_succ]
    simp only [List.headD_cons]
    exact ⟨UPNodeSize_Khat_mono x0 (by omega),
      (UPNodeSize_ghat_le_succ x0 i).trans (UPNodeSize_Khat_mono x0 hl)⟩

private theorem UPNodeSize_misc (c1 x0 : ℕ) (S : Shape) (Λ W : ℕ)
    (hW : UPNodeSize_WOK c1 x0 S Λ W) (l : ℕ) (fr : UFrame) (ctx : UCtx)
    (h : UPNodeSize_FrOK c1 x0 S Λ l fr ctx) :
    fr.K ≤ W ∧ fr.g ≤ W ∧ fr.bN ≤ W ∧ l ≤ UPNodeSize_j x0 S ∧
      (∃ b, (∀ A B, fr.d A B ≤ 2 ^ b) ∧ (∀ a c, fr.lineD a c ≤ 2 ^ b) ∧
        UPNodeSize_Kt x0 S ^ 2 * b ≤ W) := by
  obtain ⟨hQ, h7, hD, -⟩ := hW
  obtain ⟨-, -, hg, hK, hbN, hl, -⟩ := id h
  have hK1 := UPNodeSize_Kt_pos x0 S
  have p6 : UPNodeSize_Kt x0 S ^ 6 ≤ UPNodeSize_Kt x0 S ^ 7 := Nat.pow_le_pow_right hK1 (by norm_num)
  have p1 : UPNodeSize_Kt x0 S ≤ UPNodeSize_Kt x0 S ^ 6 := Nat.le_self_pow (by norm_num) _
  obtain ⟨b, h1, h2, h3⟩ := UPNodeSize_frame_dQ c1 x0 S Λ l fr ctx h
  refine ⟨by omega, by omega, by omega, hl, b, h1, h2, ?_⟩
  exact (Nat.mul_le_mul_left _ h3).trans hQ

private theorem UPNodeSize_arity (c1 x0 : ℕ) (S : Shape) (Λ W : ℕ)
    (hW : UPNodeSize_WOK c1 x0 S Λ W) (n : UNode) (h : UPNodeSize_Inv c1 x0 S Λ W n) :
    (uTree c1).arity n ≤ 2 ^ W := by
  have hW' := hW
  obtain ⟨hQ, h7, hD, -, -, hT⟩ := hW'
  have hK1 := UPNodeSize_Kt_pos x0 S
  have hWW : W ≤ 2 ^ W := UPNodeSize_le_two_pow W
  have hDD : descLen S * descLen S ≤ W := by omega
  have hKW : UPNodeSize_Kt x0 S ≤ W :=
    (Nat.le_self_pow (by norm_num) _).trans h7
  have hK2 : UPNodeSize_Kt x0 S * UPNodeSize_Kt x0 S ≤ W := by
    rw [← pow_two]; exact (Nat.pow_le_pow_right hK1 (by norm_num)).trans h7
  cases n with
  | cst v => simp [uTree, UNode.arity]
  | ev q => simp [uTree, UNode.arity]
  | bfAll sd =>
    simp only [UPNodeSize_Inv] at h; subst h
    exact (UPNodeSize_domProd_le S).trans (UPNodeSize_pow_mono hDD)
  | bfAsg sd φ =>
    obtain ⟨rfl, -⟩ := h
    simp only [uTree, UNode.arity]
    have := (UPNodeSize_sd S).2.2.2.1
    omega
  | root ks sd =>
    obtain ⟨rfl, -⟩ := h
    simp only [uTree, UNode.arity, UPNodeSize_ksL_succ, List.headD_cons]
    calc Khat x0 (UPNodeSize_j x0 S) ^ (Khat x0 (UPNodeSize_j x0 S) ^ 6)
        ≤ (2 ^ UPNodeSize_Kt x0 S) ^ (UPNodeSize_Kt x0 S ^ 6) :=
          Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (UPNodeSize_Kt x0 S ^ 7) := by rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ W := UPNodeSize_pow_mono h7
  | znf ks ctx =>
    obtain ⟨l, -, hc⟩ := h
    cases ctx with
    | nil => simp [uTree, UNode.arity]
    | cons fr ctx =>
      simp only [uTree, UNode.arity]
      split_ifs
      · exact Nat.one_le_two_pow
      · obtain ⟨hKW', -, -, -, b, hd, -, hb⟩ := UPNodeSize_misc c1 x0 S Λ W hW l fr ctx hc.1
        have hKt := hc.1.2.2.2.1
        refine (UPNodeSize_cdProd_le fr.K fr.d _ 0 0 b hd).trans (UPNodeSize_pow_mono ?_)
        exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hKt 2)).trans hb
  | ampSum ks tab ctx =>
    obtain ⟨l, fr, ctx', rfl, rfl, hc, rfl, hΛ⟩ := h
    simp only [uTree, UNode.arity]
    have hl := hc.1.2.2.2.2.2.1
    have hg := (UPNodeSize_headD_le x0 S l hl).2
    set g := ((UPNodeSize_ksL x0 l).headD (0, 0)).2
    have hT1 := (hT (lamFr fr) (le_max_left _ _) hΛ).1
    set N := (piecesTab c1 (lamFr fr)).N
    have hn := nRect_le g
    have hg4 : g ^ 4 ≤ UPNodeSize_Kt x0 S ^ 4 := Nat.pow_le_pow_left hg 4
    calc N ^ nRect g ≤ (2 ^ N) ^ nRect g := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (N * nRect g) := by rw [← pow_mul]
      _ ≤ 2 ^ W := by
        apply UPNodeSize_pow_mono
        refine le_trans ?_ hT1
        apply Nat.mul_le_mul_left
        omega
  | sigma ks tab s ctx =>
    obtain ⟨⟨l, fr, ctx', rfl, rfl, hc, -, -⟩, -⟩ := h
    simp only [uTree, UNode.arity]
    have hl := hc.1.2.2.2.2.2.1
    obtain ⟨h1, h2⟩ := UPNodeSize_headD_le x0 S l hl
    calc _ ≤ (2 ^ ((UPNodeSize_ksL x0 l).headD (0, 0)).1) ^ ((UPNodeSize_ksL x0 l).headD (0, 0)).2 :=
          Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (((UPNodeSize_ksL x0 l).headD (0, 0)).1 * ((UPNodeSize_ksL x0 l).headD (0, 0)).2) := by
          rw [← pow_mul]
      _ ≤ 2 ^ W := UPNodeSize_pow_mono ((Nat.mul_le_mul h1 h2).trans hK2)
  | bfProd y ctx =>
    obtain ⟨⟨l, hc⟩, -⟩ := h
    cases ctx with
    | nil => simp [uTree, UNode.arity]
    | cons fr ctx =>
      simp only [uTree, UNode.arity]
      have := (UPNodeSize_misc c1 x0 S Λ W hW l fr ctx hc.1).1
      omega
  | classSum fr ctx A z =>
    obtain ⟨⟨l, hc⟩, -⟩ := h
    simp only [uTree, UNode.arity]
    obtain ⟨-, -, -, -, b, hd, -, hb⟩ := UPNodeSize_misc c1 x0 S Λ W hW l fr ctx hc.1
    have : b ≤ UPNodeSize_Kt x0 S ^ 2 * b := Nat.le_mul_of_pos_left _ (by positivity)
    exact (hd A A).trans (UPNodeSize_pow_mono (by omega))
  | classProd fr ctx A z y =>
    obtain ⟨⟨l, hc⟩, -⟩ := h
    simp only [uTree, UNode.arity]
    have := (UPNodeSize_misc c1 x0 S Λ W hW l fr ctx hc.1).2.1
    have := UPNodeSize_members_length_le fr.g fr.piF A
    omega
  | lineSum fr ctx a w =>
    obtain ⟨⟨l, hc⟩, -⟩ := h
    simp only [uTree, UNode.arity]
    obtain ⟨-, -, -, -, b, -, hd, hb⟩ := UPNodeSize_misc c1 x0 S Λ W hW l fr ctx hc.1
    have : b ≤ UPNodeSize_Kt x0 S ^ 2 * b := Nat.le_mul_of_pos_left _ (by positivity)
    exact (hd a a).trans (UPNodeSize_pow_mono (by omega))
  | lineProd fr ctx a w y =>
    obtain ⟨⟨l, hc⟩, -⟩ := h
    simp only [uTree, UNode.arity]
    have := (UPNodeSize_misc c1 x0 S Λ W hW l fr ctx hc.1).2.2.1
    have := UPNodeSize_members_length_le fr.bN fr.mu a
    omega
  | rtSumS sd c w =>
    obtain ⟨rfl, -⟩ := h
    simp only [uTree, UNode.arity]
    exact (UPNodeSize_cProd_le S c).trans (UPNodeSize_pow_mono hDD)

/-! ### The invariant is preserved -/

private theorem UPNodeSize_facf (t : PTab) (l : List (List ℤ)) (c : ℕ → ℕ) (M : ℕ)
    (h : ∀ r ∈ l, ∀ x ∈ r, x.natAbs ≤ M) (θ a b ℓ : ℕ) : (t.facf l c θ a b ℓ).natAbs ≤ M := by
  unfold PTab.facf
  split_ifs
  · exact UPNodeSize_getD_getD_abs l M h _ _
  · simp

private theorem UPNodeSize_Af (t : PTab) (M : ℕ) (h : ∀ r ∈ t.A, ∀ x ∈ r, x.natAbs ≤ M)
    (θ x y u v : ℕ) : (t.Af θ x y u v).natAbs ≤ M := by
  unfold PTab.Af
  split_ifs
  · exact UPNodeSize_getD_getD_abs t.A M h _ _
  · simp

private theorem UPNodeSize_LR (c1 x0 : ℕ) (S : Shape) (Λ W : ℕ) (hW : UPNodeSize_WOK c1 x0 S Λ W)
    (lam : ℕ) (h1 : 1 ≤ lam) (h2 : 2 ^ lam ≤ Λ) (T : List (List ℕ)) (g s q : ℕ) (w : ℕ → ℕ) :
    (UNode.ampLU T (piecesTab c1 lam) s g q w).natAbs ≤ 2 ^ W ∧
      (UNode.ampRU T (piecesTab c1 lam) s g q w).natAbs ≤ 2 ^ W := by
  obtain ⟨-, -, hA, hfr, hhr, hfc, hhc⟩ := hW.2.2.2.2.2 lam h1 h2
  have h1W : (1 : ℕ) ≤ 2 ^ W := Nat.one_le_two_pow
  constructor
  · unfold UNode.ampLU LfU
    split_ifs
    · exact UPNodeSize_facf _ _ _ _ hfr _ _ _ _
    · exact UPNodeSize_facf _ _ _ _ hfc _ _ _ _
    · simpa using h1W
    · simp
  · unfold UNode.ampRU RfU
    split_ifs
    · exact UPNodeSize_facf _ _ _ _ hhr _ _ _ _
    · exact UPNodeSize_facf _ _ _ _ hhc _ _ _ _
    · exact UPNodeSize_Af _ _ hA _ _ _ _ _
    · exact UPNodeSize_Af _ _ hA _ _ _ _ _
    · simp

private theorem UPNodeSize_vertex (c1 x0 : ℕ) (S : Shape) (Λ W : ℕ)
    (hW : UPNodeSize_WOK c1 x0 S Λ W) (l : ℕ) (fr : UFrame) (ctx : UCtx) (v : ℕ) (w : List ℕ)
    (hctx : UPNodeSize_CtxOK c1 x0 S Λ l (fr :: ctx)) (hv : v ≤ fr.bN)
    (hw : UPNodeSize_ViewOK W w) :
    UPNodeSize_Inv c1 x0 S Λ W (UNode.vertexNode fr ctx v w) := by
  have hfr := hctx.1
  obtain ⟨-, -, hbN, -⟩ := UPNodeSize_misc c1 x0 S Λ W hW l fr ctx hfr
  have hkind := hfr.2.2.2.2.2.2.2
  cases fr with
  | gen sd K pi =>
    obtain ⟨rfl, -⟩ := hkind
    simp only [UNode.vertexNode, UPNodeSize_Inv]
    refine ⟨trivial, hv.trans ?_, hw⟩
    exact (UPNodeSize_sd S).2.2.2.1
  | amp T s tab K pi =>
    obtain ⟨-, fr', ctx', rfl, rfl, rfl, hΛ, -⟩ := hkind
    have hc' : UPNodeSize_CtxOK c1 x0 S Λ (l + 1) (fr' :: ctx') := by
      rcases hctx.2 with h | h
      · simp at h
      · exact h
    have hbN' : pi.length * pi.length ≤ W := by
      refine le_trans ?_ hbN
      simp only [UFrame.bN]; omega
    have hlam : 1 ≤ lamFr fr' := le_max_left _ _
    simp only [UNode.vertexNode]
    split_ifs with h1 h2
    · simp only [UNode.oracleNode, UPNodeSize_Inv]
      refine ⟨⟨l + 1, hc'⟩, hv.trans hbN, ?_, ?_⟩
      · rw [UPNodeSize_listOf_length]; exact hbN'
      · apply UPNodeSize_listOf_le
        intro b
        unfold cellViewN
        split_ifs
        · exact (Nat.mod_le _ _).trans (UPNodeSize_getL_le _ _ hw.2 _)
        · exact (Nat.mod_le _ _).trans (UPNodeSize_getL_le _ _ hw.2 _)
        · exact (Nat.mod_le _ _).trans (UPNodeSize_getL_le _ _ hw.2 _)
        · exact Nat.zero_le _
    · exact (UPNodeSize_LR c1 x0 S Λ W hW _ hlam hΛ _ _ _ _ _).1
    · exact (UPNodeSize_LR c1 x0 S Λ W hW _ hlam hΛ _ _ _ _ _).2

private theorem UPNodeSize_step (c1 x0 : ℕ) (S : Shape) (Λ W : ℕ)
    (hW : UPNodeSize_WOK c1 x0 S Λ W) (n : UNode) (h : UPNodeSize_Inv c1 x0 S Λ W n)
    (hΛ : ∀ ks fr ctx, n = .znf ks (fr :: ctx) → ampOKU ks fr = true → 2 ^ lamFr fr ≤ Λ)
    (hleaf : ¬ (uTree c1).IsLeaf n) (k : ℕ) (hlt : k < (uTree c1).arity n) :
    UPNodeSize_Inv c1 x0 S Λ W ((uTree c1).child n k) := by
  have hkW : k ≤ 2 ^ W := hlt.le.trans (UPNodeSize_arity c1 x0 S Λ W hW n h)
  have hDW : descLen S ≤ W := by have := hW.2.2.1; omega
  have hDD : descLen S * descLen S ≤ W := by have := hW.2.2.1; omega
  cases n with
  | cst v => exact absurd (Or.inl rfl) hleaf
  | ev q => exact absurd (Or.inr rfl) hleaf
  | bfAll sd =>
    simp only [UPNodeSize_Inv] at h; subst h
    simp only [uTree, UNode.child, UPNodeSize_Inv]
    exact ⟨trivial, hlt.le.trans (UPNodeSize_domProd_le S)⟩
  | bfAsg sd φ =>
    obtain ⟨rfl, hφ⟩ := h
    simp only [uTree, UNode.child, UNode.bfQuery, UPNodeSize_Inv]
    simp only [uTree, UNode.arity] at hlt
    have := (UPNodeSize_sd S).2.2.2.1
    refine ⟨by omega, by simpa using (UPNodeSize_scope S k).1, ?_⟩
    intro x hx
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
    exact (UPNodeSize_mrDigit_le _ _ _).trans hφ
  | root ks sd =>
    obtain ⟨rfl, rfl⟩ := h
    simp only [uTree, UNode.child, UNode.arity, UPNodeSize_ksL_succ, List.headD_cons,
      List.tail_cons] at hlt ⊢
    exact ⟨UPNodeSize_j x0 S, rfl, UPNodeSize_gen_ok c1 x0 S Λ k hlt, Or.inl rfl⟩
  | znf ks ctx =>
    obtain ⟨l, rfl, hc⟩ := h
    cases ctx with
    | nil => exact absurd hc (by simp [UPNodeSize_CtxOK])
    | cons fr ctx =>
      simp only [uTree, UNode.child]
      split_ifs with hA
      · exact ⟨l, fr, ctx, rfl, rfl, hc, rfl, hΛ _ fr ctx rfl hA⟩
      · exact ⟨⟨l, hc⟩, hkW⟩
  | ampSum ks tab ctx =>
    obtain ⟨l, fr, ctx', rfl, rfl, hc, rfl, hl⟩ := h
    simp only [uTree, UNode.child, UNode.arity] at hlt ⊢
    exact ⟨⟨l, fr, ctx', rfl, rfl, hc, rfl, hl⟩, hlt⟩
  | sigma ks tab s ctx =>
    obtain ⟨⟨l, fr, ctx', rfl, rfl, hc, rfl, hl⟩, hs⟩ := h
    cases l with
    | zero =>
      exact absurd (Or.inl (by simp [uTree, UNode.kind, sigOKU, UPNodeSize_ksL])) hleaf
    | succ i =>
      simp only [uTree, UNode.child, UNode.arity, UPNodeSize_ksL_succ, List.headD_cons,
        List.tail_cons] at hlt hs ⊢
      refine ⟨i, rfl, ?_, Or.inr hc⟩
      have := UPNodeSize_amp_ok c1 x0 S Λ i _ s k fr ctx' hc rfl hl hs hlt
      rw [UPNodeSize_ksL_succ] at this
      exact this
  | bfProd y ctx =>
    obtain ⟨⟨l, hc⟩, hy⟩ := h
    cases ctx with
    | nil => exact absurd hc (by simp [UPNodeSize_CtxOK])
    | cons fr ctx =>
      simp only [uTree, UNode.child, UNode.oracleNode, UNode.arity, UPNodeSize_Inv] at hlt ⊢
      have hm := UPNodeSize_misc c1 x0 S Λ W hW l fr ctx hc.1
      refine ⟨⟨l, hc⟩, by omega, ?_, ?_⟩
      · rw [UPNodeSize_listOf_length]; exact hm.1
      · exact UPNodeSize_listOf_le _ _ _ fun i =>
          UPNodeSize_mview_le _ _ _ _ _ _ _ _ (fun _ => Nat.zero_le _) hy
  | classSum fr ctx A z =>
    obtain ⟨hc, hA, hz⟩ := h
    simp only [uTree, UNode.child, UPNodeSize_Inv]
    exact ⟨hc, hA, hz, hkW⟩
  | classProd fr ctx A z y =>
    obtain ⟨⟨l, hc⟩, -, hz, hy⟩ := h
    simp only [uTree, UNode.child, UPNodeSize_Inv]
    have hm := UPNodeSize_misc c1 x0 S Λ W hW l fr ctx hc.1
    refine ⟨⟨l, hc⟩, (UPNodeSize_members_getD_le _ _ _ _).trans hm.2.1, ?_, ?_⟩
    · rw [UPNodeSize_listOf_length]; exact hm.2.1
    · exact UPNodeSize_listOf_le _ _ _ fun i =>
        UPNodeSize_mview_le _ _ _ _ _ _ _ _ (UPNodeSize_getL_le _ _ hz.2) hy
  | lineSum fr ctx a w =>
    obtain ⟨hc, ha, hw⟩ := h
    simp only [uTree, UNode.child, UPNodeSize_Inv]
    exact ⟨hc, ha, hw, hkW⟩
  | lineProd fr ctx a w y =>
    obtain ⟨⟨l, hc⟩, -, hw, hy⟩ := h
    simp only [uTree, UNode.child]
    have hm := UPNodeSize_misc c1 x0 S Λ W hW l fr ctx hc.1
    refine UPNodeSize_vertex c1 x0 S Λ W hW l fr ctx _ _ hc
      (UPNodeSize_members_getD_le _ _ _ _) ⟨?_, ?_⟩
    · rw [UPNodeSize_listOf_length]; exact hm.2.2.1
    · exact UPNodeSize_listOf_le _ _ _ fun i =>
        UPNodeSize_mview_le _ _ _ _ _ _ _ _ (UPNodeSize_getL_le _ _ hw.2) hy
  | rtSumS sd c w =>
    obtain ⟨rfl, hc, -⟩ := h
    simp only [uTree, UNode.child, UNode.arity] at hlt ⊢
    split_ifs
    · simp only [UPNodeSize_Inv, digitsS]
      refine ⟨hc, by simpa using (UPNodeSize_scope S c).1, ?_⟩
      intro x hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact (UPNodeSize_mrDigit_le _ _ _).trans (hlt.le.trans (UPNodeSize_cProd_le S c))
    · simp [UPNodeSize_Inv]

private theorem UPNodeSize_reach (c1 x0 : ℕ) (S : Shape) (Λ W : ℕ)
    (hW : UPNodeSize_WOK c1 x0 S Λ W)
    (hΛ : ∀ n, (uTree c1).Reach (top x0 (sdata S)) n → ∀ ks fr ctx, n = .znf ks (fr :: ctx) →
      ampOKU ks fr = true → 2 ^ lamFr fr ≤ Λ)
    (n : UNode) (h : (uTree c1).Reach (top x0 (sdata S)) n) : UPNodeSize_Inv c1 x0 S Λ W n := by
  induction h with
  | refl =>
    unfold top
    split
    · rfl
    · rename_i j hj
      have : UPNodeSize_j x0 S = j := by simp [UPNodeSize_j, hj]
      exact ⟨by rw [this]; rfl, rfl⟩
  | step k hr hleaf hlt ih =>
    exact UPNodeSize_step c1 x0 S Λ W hW _ ih (fun ks fr ctx he hA => hΛ _ hr ks fr ctx he hA)
      hleaf k hlt

private theorem UPNodeSize_reachE (c1 x0 : ℕ) (S : Shape) (Λ W : ℕ)
    (hW : UPNodeSize_WOK c1 x0 S Λ W)
    (hΛ : ∀ n, (uTree c1).ReachE (top x0 (sdata S)) n → ∀ ks fr ctx, n = .znf ks (fr :: ctx) →
      ampOKU ks fr = true → 2 ^ lamFr fr ≤ Λ)
    (n : UNode) (h : (uTree c1).ReachE (top x0 (sdata S)) n) : UPNodeSize_Inv c1 x0 S Λ W n := by
  induction h with
  | refl =>
    unfold top
    split
    · rfl
    · rename_i j hj
      have : UPNodeSize_j x0 S = j := by simp [UPNodeSize_j, hj]
      exact ⟨by rw [this]; rfl, rfl⟩
  | step k hr hleaf _ hlt ih =>
    exact UPNodeSize_step c1 x0 S Λ W hW _ ih (fun ks fr ctx he hA => hΛ _ hr ks fr ctx he hA)
      hleaf k hlt
  | @choose m hr hk hpos ih =>
    have hleaf : ¬ (uTree c1).IsLeaf m := by
      unfold UTree.IsLeaf; rw [hk]; simp
    exact UPNodeSize_step c1 x0 S Λ W hW _ ih (fun ks fr ctx he hA => hΛ _ hr ks fr ctx he hA)
      hleaf _ ((uTree c1).argminIdx_lt m hpos)

/-! ### Sizes -/

private theorem UPNodeSize_ctx_len (c1 x0 : ℕ) (S : Shape) (Λ : ℕ) :
    ∀ (ctx : UCtx) (l : ℕ), UPNodeSize_CtxOK c1 x0 S Λ l ctx →
      ctx.length + l ≤ UPNodeSize_j x0 S + 1
  | [], _, h => absurd h (by simp [UPNodeSize_CtxOK])
  | fr :: ctx, l, h => by
    have hl := h.1.2.2.2.2.2.1
    rcases h.2 with h2 | h2
    · subst h2; simp; omega
    · have := UPNodeSize_ctx_len c1 x0 S Λ ctx (l + 1) h2
      simp; omega

private theorem UPNodeSize_size_view (W : ℕ) (z : List ℕ) (h : UPNodeSize_ViewOK W z) :
    size z ≤ W * (W + 3) + 1 :=
  UPNodeSize_size_list_le z (W + 2) W (fun x hx => UPNodeSize_size_nat x W (h.2 x hx)) h.1

private theorem UPNodeSize_size_frame (c1 x0 : ℕ) (S : Shape) (Λ W : ℕ)
    (hW : UPNodeSize_WOK c1 x0 S Λ W) (l : ℕ) (fr : UFrame) (ctx : UCtx)
    (hctx : UPNodeSize_CtxOK c1 x0 S Λ l (fr :: ctx)) :
    size fr.rep ≤ W * (W * (W + 3) + 2) + 6 * W + W * (W + 3) + 10 := by
  have hfr := hctx.1
  obtain ⟨hK, hg, -, -, -⟩ := UPNodeSize_misc c1 x0 S Λ W hW l fr ctx hfr
  have hK7 := hW.2.1
  have hpi : UPNodeSize_ViewOK W fr.pi := ⟨hg, fun x hx =>
    (hfr.2.2.2.2.2.2.1 x hx).trans (UPNodeSize_pow_mono hK7)⟩
  have hkind := hfr.2.2.2.2.2.2.2
  have h1 := UPNodeSize_size_view W _ hpi
  cases fr with
  | gen sd K pi =>
    obtain ⟨rfl, -⟩ := hkind
    have h2 : size (sdata S).rep ≤ W := hW.2.2.2.1
    simp only [UFrame.rep]
    simp only [UPNodeSize_size_inl, UPNodeSize_size_pair, UPNodeSize_size_unary]
    simp only [UFrame.pi, UFrame.K] at h1 hK
    have : W * (W + 3) ≤ W * (W * (W + 3) + 2) + W * (W + 3) := Nat.le_add_left _ _
    omega
  | amp T s tab K pi =>
    obtain ⟨-, fr', ctx', rfl, rfl, rfl, hΛ, hs⟩ := hkind
    have hc' : UPNodeSize_CtxOK c1 x0 S Λ (l + 1) (fr' :: ctx') := by
      rcases hctx.2 with h | h
      · simp at h
      · exact h
    obtain ⟨hK', -, -, hl', b, hd, -, hb⟩ := UPNodeSize_misc c1 x0 S Λ W hW (l + 1) fr' ctx' hc'.1
    have hlam : 1 ≤ lamFr fr' := le_max_left _ _
    obtain ⟨hN, hst, -⟩ := hW.2.2.2.2.2 _ hlam hΛ
    have hst' : size (piecesTab c1 (lamFr fr')).rep ≤ W := hst
    simp only [UFrame.rep]
    simp only [UPNodeSize_size_inr, UPNodeSize_size_pair, UPNodeSize_size_unary]
    simp only [UFrame.pi, UFrame.K] at h1 hK
    have hbW : b ≤ W := by
      have := UPNodeSize_Kt_pos x0 S
      have : b ≤ UPNodeSize_Kt x0 S ^ 2 * b := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    have hs' : size s ≤ W + 2 := by
      refine UPNodeSize_size_nat s W ?_
      have hg : ghat x0 l ≤ UPNodeSize_Kt x0 S :=
        (UPNodeSize_ghat_le_succ x0 l).trans (UPNodeSize_Khat_mono x0 hl')
      have hn := nRect_le (ghat x0 l)
      have hg4 := Nat.pow_le_pow_left hg 4
      calc s ≤ (piecesTab c1 (lamFr fr')).N ^ nRect (ghat x0 l) := hs.le
        _ ≤ (2 ^ (piecesTab c1 (lamFr fr')).N) ^ nRect (ghat x0 l) :=
          Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
        _ = 2 ^ ((piecesTab c1 (lamFr fr')).N * nRect (ghat x0 l)) := by rw [← pow_mul]
        _ ≤ 2 ^ W := by
          apply UPNodeSize_pow_mono
          refine le_trans (Nat.mul_le_mul_left _ ?_) hN
          omega
    have hT : size (tableOf fr'.K fr'.d) ≤ W * (W * (W + 3) + 2) + 1 := by
      apply UPNodeSize_size_list_le
      · intro r hr
        unfold tableOf at hr
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hr
        apply UPNodeSize_size_view
        refine ⟨by simp; omega, ?_⟩
        intro x hx
        obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
        exact (hd a c).trans (UPNodeSize_pow_mono hbW)
      · simp [tableOf]; omega
    omega

private theorem UPNodeSize_size_ctx (c1 x0 : ℕ) (S : Shape) (Λ W : ℕ)
    (hW : UPNodeSize_WOK c1 x0 S Λ W) (l : ℕ) (ctx : UCtx)
    (hctx : ctx = [] ∨ UPNodeSize_CtxOK c1 x0 S Λ l ctx) :
    size (ctx.map UFrame.rep) ≤ W * (W * (W * (W + 3) + 2) + 6 * W + W * (W + 3) + 11) + 1 := by
  rcases hctx with rfl | hctx
  · simp
  apply UPNodeSize_size_list_le
  · intro x hx
    obtain ⟨fr, hfr, rfl⟩ := List.mem_map.1 hx
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hfr
    have : ∃ l', UPNodeSize_CtxOK c1 x0 S Λ l' (fr :: l₂) := by
      clear hfr hx
      induction l₁ generalizing l with
      | nil => exact ⟨l, hctx⟩
      | cons a t ih =>
        rcases hctx.2 with h | h
        · simp at h
        · exact ih (l + 1) h
    obtain ⟨l', h'⟩ := this
    exact UPNodeSize_size_frame c1 x0 S Λ W hW l' fr l₂ h'
  · have := UPNodeSize_ctx_len c1 x0 S Λ ctx l hctx
    have h1 := UPNodeSize_j_le x0 (UPNodeSize_j x0 S)
    have h2 := hW.2.2.1
    have h3 : UPNodeSize_Kt x0 S ≤ UPNodeSize_Kt x0 S ^ 4 :=
      Nat.le_self_pow (by norm_num) _
    simp only [List.length_map]
    unfold UPNodeSize_Kt at h3 h2
    omega

private theorem UPNodeSize_size_ks (x0 : ℕ) (S : Shape) (W : ℕ) (hKt : UPNodeSize_Kt x0 S ≤ W)
    (hg : ghat x0 (UPNodeSize_j x0 S) ≤ W) (hj : UPNodeSize_j x0 S + 1 ≤ W) (l : ℕ)
    (hl : l ≤ UPNodeSize_j x0 S + 1) :
    size (ksRep (UPNodeSize_ksL x0 l)) ≤ W * (4 * W + 3) + 1 := by
  apply UPNodeSize_size_list_le
  · intro x hx
    unfold ksRep at hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    have : ∃ i ≤ UPNodeSize_j x0 S, p = (Khat x0 i, ghat x0 i) := by
      cases l with
      | zero => simp [UPNodeSize_ksL] at hp
      | succ l =>
        simp only [UPNodeSize_ksL, ksU, List.mem_map, List.mem_reverse, List.mem_range] at hp
        obtain ⟨i, hi, rfl⟩ := hp
        exact ⟨i, by omega, rfl⟩
    obtain ⟨i, hi, rfl⟩ := this
    simp only [UPNodeSize_size_pair, UPNodeSize_size_unary]
    have h1 : Khat x0 i ≤ W := (UPNodeSize_Khat_mono x0 hi).trans hKt
    have h2 : ghat x0 i ≤ W := by
      rcases Nat.lt_or_ge i (UPNodeSize_j x0 S) with h | h
      · exact ((UPNodeSize_ghat_le_succ x0 i).trans (UPNodeSize_Khat_mono x0 h)).trans hKt
      · rw [show i = UPNodeSize_j x0 S by omega]; exact hg
    omega
  · unfold ksRep
    cases l with
    | zero => simp [UPNodeSize_ksL]
    | succ l => simp [UPNodeSize_ksL, ksU]; omega

set_option synthInstance.maxSize 4000 in
private theorem UPNodeSize_size_node (c1 x0 : ℕ) (S : Shape) (Λ W : ℕ)
    (hW : UPNodeSize_WOK c1 x0 S Λ W) (n : UNode) (h : UPNodeSize_Inv c1 x0 S Λ W n) :
    size n ≤ 200 * W ^ 4 := by
  have hK7 := hW.2.1
  have hD := hW.2.2.1
  have hsd : size (sdata S).rep ≤ W := hW.2.2.2.1
  have hgj := hW.2.2.2.2.1
  have hK1 := UPNodeSize_Kt_pos x0 S
  have hKt : UPNodeSize_Kt x0 S ≤ W := (Nat.le_self_pow (by norm_num) _).trans hK7
  have hW1 : 1 ≤ W := hK1.trans hKt
  have hj : UPNodeSize_j x0 S + 1 ≤ W := by
    have := UPNodeSize_j_le x0 (UPNodeSize_j x0 S)
    have : UPNodeSize_Kt x0 S ≤ UPNodeSize_Kt x0 S ^ 4 := Nat.le_self_pow (by norm_num) _
    unfold UPNodeSize_Kt at *
    omega
  have p2 : W ≤ W ^ 2 := Nat.le_self_pow (by norm_num) _
  have p3 : W ^ 2 ≤ W ^ 3 := Nat.pow_le_pow_right hW1 (by norm_num)
  have p4 : W ^ 3 ≤ W ^ 4 := Nat.pow_le_pow_right hW1 (by norm_num)
  have hF : ∀ l fr ctx, UPNodeSize_CtxOK c1 x0 S Λ l (fr :: ctx) → size fr.rep ≤ 26 * W ^ 3 := by
    intro l fr ctx hc
    have := UPNodeSize_size_frame c1 x0 S Λ W hW l fr ctx hc
    have e : W * (W * (W + 3) + 2) + 6 * W + W * (W + 3) + 10 =
      W ^ 3 + 4 * W ^ 2 + 11 * W + 10 := by ring
    omega
  have hC : ∀ l ctx, (ctx = [] ∨ UPNodeSize_CtxOK c1 x0 S Λ l ctx) →
      size (ctx.map UFrame.rep) ≤ 30 * W ^ 4 := by
    intro l ctx hc
    have := UPNodeSize_size_ctx c1 x0 S Λ W hW l ctx hc
    have e : W * (W * (W * (W + 3) + 2) + 6 * W + W * (W + 3) + 11) + 1 =
      W ^ 4 + 4 * W ^ 3 + 11 * W ^ 2 + 11 * W + 1 := by ring
    omega
  have hC' : ∀ l fr ctx, UPNodeSize_CtxOK c1 x0 S Λ l (fr :: ctx) →
      size (ctx.map UFrame.rep) ≤ 30 * W ^ 4 := by
    intro l fr ctx hc
    rcases hc.2 with h | h
    · exact hC 0 ctx (Or.inl h)
    · exact hC (l + 1) ctx (Or.inr h)
  have hV : ∀ z, UPNodeSize_ViewOK W z → size z ≤ 4 * W ^ 2 + 1 := by
    intro z hz
    have := UPNodeSize_size_view W z hz
    have e : W * (W + 3) = W ^ 2 + 3 * W := by ring
    omega
  have hKs : ∀ l ≤ UPNodeSize_j x0 S + 1, size (ksRep (UPNodeSize_ksL x0 l)) ≤ 7 * W ^ 2 + 1 := by
    intro l hl
    have := UPNodeSize_size_ks x0 S W hKt hgj hj l hl
    have e : W * (4 * W + 3) = 4 * W ^ 2 + 3 * W := by ring
    omega
  have hN : ∀ x : ℕ, x ≤ 2 ^ W → size x ≤ W + 2 := fun x hx => UPNodeSize_size_nat x W hx
  have hN' : ∀ x : ℕ, x ≤ W → size x ≤ W + 2 := fun x hx =>
    hN x (hx.trans (UPNodeSize_le_two_pow W))
  have hTab : ∀ l fr ctx, UPNodeSize_CtxOK c1 x0 S Λ l (fr :: ctx) → 2 ^ lamFr fr ≤ Λ →
      size (piecesTab c1 (lamFr fr)).rep ≤ W := fun l fr ctx _ hΛ =>
    (hW.2.2.2.2.2 _ (le_max_left _ _) hΛ).2.1
  have hlj : ∀ l ctx, UPNodeSize_CtxOK c1 x0 S Λ l ctx → l ≤ UPNodeSize_j x0 S := by
    intro l ctx hc
    have := UPNodeSize_ctx_len c1 x0 S Λ ctx l hc
    cases ctx with
    | nil => exact absurd hc (by simp [UPNodeSize_CtxOK])
    | cons _ _ => simp at this; omega
  show size n.rep ≤ _
  cases n with
  | cst v =>
    simp only [UNode.rep, UPNodeSize_size_inl]
    have := UPNodeSize_size_int v W h
    omega
  | ev q =>
    obtain ⟨h1, h2, h3⟩ := h
    simp only [UNode.rep, UPNodeSize_size_inl, UPNodeSize_size_inr, UPNodeSize_size_prod]
    have a1 := hN' q.1 (by omega)
    have a2 := UPNodeSize_size_view W q.2 ⟨by omega, fun x hx => (h3 x hx).trans
      (UPNodeSize_pow_mono (by omega))⟩
    have e : W * (W + 3) = W ^ 2 + 3 * W := by ring
    omega
  | bfAll sd =>
    simp only [UPNodeSize_Inv] at h; subst h
    simp only [UNode.rep, UPNodeSize_size_inl, UPNodeSize_size_inr]
    omega
  | bfAsg sd φ =>
    obtain ⟨rfl, hφ⟩ := h
    simp only [UNode.rep, UPNodeSize_size_inl, UPNodeSize_size_inr, UPNodeSize_size_pair]
    have := hN φ (hφ.trans (UPNodeSize_pow_mono (by omega)))
    omega
  | root ks sd =>
    obtain ⟨rfl, rfl⟩ := h
    simp only [UNode.rep, UPNodeSize_size_inl, UPNodeSize_size_inr, UPNodeSize_size_pair]
    have := hKs _ le_rfl
    omega
  | znf ks ctx =>
    obtain ⟨l, rfl, hc⟩ := h
    simp only [UNode.rep, UPNodeSize_size_inl, UPNodeSize_size_inr, UPNodeSize_size_pair]
    have := hKs l (by have := hlj l ctx hc; omega)
    have := hC l ctx (Or.inr hc)
    omega
  | ampSum ks tab ctx =>
    obtain ⟨l, fr, ctx', rfl, rfl, hc, rfl, hΛ⟩ := h
    simp only [UNode.rep, UPNodeSize_size_inl, UPNodeSize_size_inr, UPNodeSize_size_pair]
    have := hKs l (by have := hlj l _ hc; omega)
    have := hC l _ (Or.inr hc)
    have := hTab l fr ctx' hc hΛ
    omega
  | sigma ks tab s ctx =>
    obtain ⟨⟨l, fr, ctx', rfl, rfl, hc, rfl, hΛ⟩, hs⟩ := h
    simp only [UNode.rep, UPNodeSize_size_inl, UPNodeSize_size_inr, UPNodeSize_size_pair]
    have hl := hlj l _ hc
    have := hKs l (by omega)
    have := hC l _ (Or.inr hc)
    have := hTab l fr ctx' hc hΛ
    have hs' : s ≤ 2 ^ W := by
      have hlt : s < (uTree c1).arity (.ampSum (UPNodeSize_ksL x0 l) (piecesTab c1 (lamFr fr))
          (fr :: ctx')) := by simpa [uTree, UNode.arity] using hs
      exact hlt.le.trans (UPNodeSize_arity c1 x0 S Λ W hW _ ⟨l, fr, ctx', rfl, rfl, hc, rfl, hΛ⟩)
    have := hN s hs'
    omega
  | bfProd y ctx =>
    obtain ⟨⟨l, hc⟩, hy⟩ := h
    simp only [UNode.rep, UPNodeSize_size_inl, UPNodeSize_size_inr, UPNodeSize_size_pair]
    have := hC l ctx (Or.inr hc)
    have := hN y hy
    omega
  | classSum fr ctx A z =>
    obtain ⟨⟨l, hc⟩, hA, hz⟩ := h
    simp only [UNode.rep, UPNodeSize_size_inl, UPNodeSize_size_inr, UPNodeSize_size_pair]
    have := hF l fr ctx hc
    have := hC' l fr ctx hc
    have := hN' A hA
    have := hV z hz
    omega
  | classProd fr ctx A z y =>
    obtain ⟨⟨l, hc⟩, hA, hz, hy⟩ := h
    simp only [UNode.rep, UPNodeSize_size_inl, UPNodeSize_size_inr, UPNodeSize_size_pair]
    have := hF l fr ctx hc
    have := hC' l fr ctx hc
    have := hN' A hA
    have := hV z hz
    have := hN y hy
    omega
  | lineSum fr ctx a w =>
    obtain ⟨⟨l, hc⟩, ha, hw⟩ := h
    simp only [UNode.rep, UPNodeSize_size_inl, UPNodeSize_size_inr, UPNodeSize_size_pair]
    have := hF l fr ctx hc
    have := hC' l fr ctx hc
    have := hN' a ha
    have := hV w hw
    omega
  | lineProd fr ctx a w y =>
    obtain ⟨⟨l, hc⟩, ha, hw, hy⟩ := h
    simp only [UNode.rep, UPNodeSize_size_inl, UPNodeSize_size_inr, UPNodeSize_size_pair]
    have := hF l fr ctx hc
    have := hC' l fr ctx hc
    have := hN' a ha
    have := hV w hw
    have := hN y hy
    omega
  | rtSumS sd c w =>
    obtain ⟨rfl, hc, hw⟩ := h
    simp only [UNode.rep, UPNodeSize_size_inr, UPNodeSize_size_pair]
    have := hN' c (by omega)
    have := hV w hw
    omega

/-! ### The bound `W` -/

private def UPNodeSize_Wd (cH cP c1 x0 : ℕ) (S : Shape) (Λ : ℕ) : ℕ :=
  UPNodeSize_Kt x0 S ^ 2 * UPNodeSize_Q x0 S + UPNodeSize_Kt x0 S ^ 7 +
    (descLen S * descLen S + descLen S + 2 * UPNodeSize_Kt x0 S ^ 4) + 4 * (descLen S + 3) ^ 3 +
    ghat x0 (UPNodeSize_j x0 S) + UPNodeSize_NB cH Λ * UPNodeSize_Kt x0 S ^ 4 +
    UPNodeSize_ST cH cP c1 Λ + UPNodeSize_BM cH c1 Λ

private theorem UPNodeSize_WOK_of (cH cP c1 x0 : ℕ) (S : Shape) (Λ : ℕ)
    (hcH : ∀ lam : ℕ, 1 ≤ lam → hchC lam ≤ cH * lam ^ 2)
    (hcP : ∀ lam : ℕ, 1 ≤ lam → ∀ E ≤ 4 * RingCSP.Rcsp.Pc.hch lam + 1,
      (partsL E).length ≤ 2 ^ (cP * lam)) :
    UPNodeSize_WOK c1 x0 S Λ (UPNodeSize_Wd cH cP c1 x0 S Λ) := by
  have hsd := UPNodeSize_size_sd S
  unfold UPNodeSize_Wd
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
  intro lam h1 h2
  obtain ⟨-, hN, hMC, hA, hfr, hhr, hfc, hhc, hST⟩ := UPNodeSize_tab cH cP c1 hcH hcP lam Λ h1 h2
  have hM : MC c1 lam ≤ 2 ^ UPNodeSize_Wd cH cP c1 x0 S Λ :=
    hMC.trans (UPNodeSize_pow_mono (by unfold UPNodeSize_Wd; omega))
  unfold UPNodeSize_Wd at hM
  refine ⟨?_, by omega, fun r hr x hx => (hA r hr x hx).trans hM,
    fun r hr x hx => (hfr r hr x hx).trans hM, fun r hr x hx => (hhr r hr x hx).trans hM,
    fun r hr x hx => (hfc r hr x hx).trans hM, fun r hr x hx => (hhc r hr x hx).trans hM⟩
  have := Nat.mul_le_mul_right (UPNodeSize_Kt x0 S ^ 4) hN
  omega

private theorem UPNodeSize_Kt_le (x0 : ℕ) (S : Shape) (hS : S.Reduced) :
    UPNodeSize_Kt x0 S ≤ descLen S + 2 ^ x0 := by
  unfold UPNodeSize_Kt UPNodeSize_j
  cases h : jSel x0 (sdata S) with
  | none => simp [Khat]
  | some j =>
    have := UPNodeSize_Ktop x0 j S hS h
    simp only [Option.getD_some]; exact this.trans (Nat.le_add_right _ _)

private theorem UPNodeSize_c_ge (cH : ℕ) : 3 * (4 * cH + 1) ≤ 4 * (4 * cH + 1) ^ 2 := by
  have : 1 ≤ 4 * cH + 1 := by omega
  nlinarith

private theorem UPNodeSize_q_le (cH Λ M : ℕ) (h0 : 1 ≤ M) (hΛM : Λ ≤ M) :
    4 * cH * Λ ^ 2 + 1 ≤ (4 * cH + 1) * M ^ 2 ∧ 2 * cH * Λ ^ 2 + 1 ≤ (4 * cH + 1) * M ^ 2 := by
  have h2 : Λ ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hΛM 2
  have hM2 : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ h0
  have e1 : 4 * cH * Λ ^ 2 ≤ 4 * cH * M ^ 2 := Nat.mul_le_mul_left _ h2
  have e2 : 2 * cH * Λ ^ 2 ≤ 4 * cH * M ^ 2 := by
    have : 2 * cH ≤ 4 * cH := by omega
    exact Nat.mul_le_mul this h2
  have e3 : (4 * cH + 1) * M ^ 2 = 4 * cH * M ^ 2 + M ^ 2 := by ring
  omega

private theorem UPNodeSize_tabPoly (cH cP c1 M Λ : ℕ) (hM1 : 1 ≤ M) (hΛM : Λ ≤ M) :
    UPNodeSize_NB cH Λ ≤ 4 * (4 * cH + 1) ^ 2 * M ^ (6 + cP + c1) ∧
    UPNodeSize_RB cH cP Λ ≤ 4 * (4 * cH + 1) ^ 2 * M ^ (6 + cP + c1) ∧
    UPNodeSize_BM cH c1 Λ ≤ 4 * (4 * cH + 1) ^ 2 * M ^ (6 + cP + c1) ∧
    UPNodeSize_IL cH cP Λ ≤ 4 * (4 * cH + 1) ^ 2 * M ^ (6 + cP + c1) := by
  have hMk : ∀ k ≤ 6 + cP + c1, M ^ k ≤ M ^ (6 + cP + c1) := fun k hk =>
    Nat.pow_le_pow_right hM1 hk
  have hc := UPNodeSize_c_ge cH
  have hc' : 4 * cH + 1 ≤ 4 * (4 * cH + 1) ^ 2 := by omega
  obtain ⟨q1, q2⟩ := UPNodeSize_q_le cH Λ M hM1 hΛM
  have hΛP' : Λ ^ cP ≤ M ^ cP := Nat.pow_le_pow_left hΛM cP
  have hΛ1 : Λ ^ c1 ≤ M ^ c1 := Nat.pow_le_pow_left hΛM c1
  have hMc1 : 1 ≤ M ^ c1 := Nat.one_le_pow _ _ hM1
  have hRB0 : UPNodeSize_RB cH cP Λ ≤ (4 * cH + 1) * M ^ (2 + cP) := by
    unfold UPNodeSize_RB
    rw [pow_add, ← mul_assoc]; exact Nat.mul_le_mul q2 hΛP'
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold UPNodeSize_NB
    exact q1.trans (Nat.mul_le_mul hc' (hMk 2 (by omega)))
  · exact hRB0.trans (Nat.mul_le_mul hc' (hMk _ (by omega)))
  · unfold UPNodeSize_BM UPNodeSize_NB
    have h2 : Λ ^ c1 + 2 ≤ 3 * M ^ c1 := by omega
    have h3 : 1 ≤ (4 * cH + 1) ^ 2 * M ^ (4 + c1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc (4 * cH * Λ ^ 2 + 1) ^ 2 * (Λ ^ c1 + 2) + 1
        ≤ ((4 * cH + 1) * M ^ 2) ^ 2 * (3 * M ^ c1) + (4 * cH + 1) ^ 2 * M ^ (4 + c1) := by
          gcongr
      _ = 4 * (4 * cH + 1) ^ 2 * M ^ (4 + c1) := by rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hMk _ (by omega))
  · unfold UPNodeSize_IL
    have h0 : 2 * UPNodeSize_RB cH cP Λ + 1 ≤ 3 * ((4 * cH + 1) * M ^ (2 + cP)) := by
      have : 1 ≤ (4 * cH + 1) * M ^ (2 + cP) := Nat.one_le_iff_ne_zero.2 (by positivity)
      omega
    have h4 : Λ ^ 4 ≤ M ^ 4 := Nat.pow_le_pow_left hΛM 4
    calc Λ ^ 4 * (2 * UPNodeSize_RB cH cP Λ + 1) ≤ M ^ 4 * (3 * ((4 * cH + 1) * M ^ (2 + cP))) :=
          Nat.mul_le_mul h4 h0
      _ = 3 * (4 * cH + 1) * M ^ (6 + cP) := by
          rw [show 6 + cP = 4 + (2 + cP) by omega, pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul hc (hMk _ (by omega))

private theorem UPNodeSize_ST_poly (x y z w L a : ℕ) (ha : 1 ≤ a) (hx : x ≤ a) (hy : y ≤ a)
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

private theorem UPNodeSize_20 (x0 j : ℕ) : 20 ^ (j + 1) ≤ 640 * Khat x0 j ^ 5 := by
  have h1 := UPNodeSize_two_pow_le x0 j
  calc 20 ^ (j + 1) = 20 * 20 ^ j := by ring
    _ ≤ 20 * 32 ^ j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
    _ = 20 * (2 ^ j) ^ 5 := by
        rw [← pow_mul, show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_mul]; ring_nf
    _ ≤ 20 * (2 * Khat x0 j) ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 5)
    _ = 640 * Khat x0 j ^ 5 := by ring

private theorem UPNodeSize_Q_poly (x0 : ℕ) (S : Shape) (P : ℕ) (hP1 : 1 ≤ P)
    (hKtP : UPNodeSize_Kt x0 S ≤ P) (hDP : descLen S ≤ P) :
    UPNodeSize_Kt x0 S ^ 2 * UPNodeSize_Q x0 S ≤ 1280 * P ^ 36 := by
  unfold UPNodeSize_Q UPNodeSize_V
  have h20 := UPNodeSize_20 x0 (UPNodeSize_j x0 S)
  have hK : Khat x0 (UPNodeSize_j x0 S) = UPNodeSize_Kt x0 S := rfl
  rw [hK] at h20 ⊢
  calc UPNodeSize_Kt x0 S ^ 2 * ((UPNodeSize_Kt x0 S ^ 12 * descLen S ^ 4 + 1) *
        (20 ^ (UPNodeSize_j x0 S + 1) * UPNodeSize_Kt x0 S ^ 10))
      ≤ P ^ 2 * ((P ^ 12 * P ^ 4 + P ^ 16) * (640 * P ^ 5 * P ^ 10)) := by
        gcongr
        · exact Nat.one_le_pow _ _ hP1
        · exact h20.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hKtP 5))
    _ = 1280 * P ^ 33 := by ring
    _ ≤ 1280 * P ^ 36 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hP1 (by norm_num))

private theorem UPNodeSize_Wd_le (cH cP c1 x0 : ℕ) (S : Shape) (hS : S.Reduced) (Λ : ℕ) :
    UPNodeSize_Wd cH cP c1 x0 S Λ ≤ (1600 + 70 * (4 * (4 * cH + 1) ^ 2) ^ 3) *
      ((2 ^ x0 * (descLen S + Λ + 1)) ^ (6 + cP + c1)) ^ 36 := by
  have hx : 1 ≤ 2 ^ x0 := Nat.one_le_two_pow
  obtain ⟨M, hMdef⟩ : ∃ M, M = 2 ^ x0 * (descLen S + Λ + 1) := ⟨_, rfl⟩
  rw [← hMdef]
  have hM1 : 1 ≤ M := hMdef ▸ Nat.mul_le_mul hx (by omega : 1 ≤ descLen S + Λ + 1)
  have hDM : descLen S ≤ M := hMdef ▸ (show descLen S ≤ descLen S + Λ + 1 by omega).trans
    (Nat.le_mul_of_pos_left _ (by omega))
  have hΛM : Λ ≤ M := hMdef ▸ (show Λ ≤ descLen S + Λ + 1 by omega).trans
    (Nat.le_mul_of_pos_left _ (by omega))
  have hxM : 2 ^ x0 ≤ M := hMdef ▸ Nat.le_mul_of_pos_right _ (by omega)
  have hKtM : UPNodeSize_Kt x0 S ≤ M := by
    have := UPNodeSize_Kt_le x0 S hS
    have h2 : descLen S + 2 ^ x0 ≤ 2 ^ x0 * (descLen S + 1) := by nlinarith
    rw [hMdef]
    exact this.trans (h2.trans (Nat.mul_le_mul_left _ (by omega)))
  obtain ⟨hNB, hRB, hBM, hIL⟩ := UPNodeSize_tabPoly cH cP c1 M Λ hM1 hΛM
  obtain ⟨P, hPdef⟩ : ∃ P, P = M ^ (6 + cP + c1) := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c, c = 4 * (4 * cH + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hPdef, ← hcdef] at hNB hRB hBM hIL
  rw [← hPdef, ← hcdef]
  have hP1 : 1 ≤ P := hPdef ▸ Nat.one_le_pow _ _ hM1
  have hMP : ∀ k ≤ 6 + cP + c1, M ^ k ≤ P := fun k hk => hPdef ▸ Nat.pow_le_pow_right hM1 hk
  have hP36 : ∀ k ≤ 36, P ^ k ≤ P ^ 36 := fun k hk => Nat.pow_le_pow_right hP1 hk
  have hM_P : M ≤ P := by simpa using hMP 1 (by omega)
  have hDP := hDM.trans hM_P
  have hΛP := hΛM.trans hM_P
  have hKtP := hKtM.trans hM_P
  have hc1 : 1 ≤ c := by rw [hcdef]; have : 1 ≤ (4 * cH + 1) ^ 2 := Nat.one_le_pow _ _ (by omega); omega
  have hcP1 : 1 ≤ c * P := Nat.mul_le_mul hc1 hP1
  have hST : UPNodeSize_ST cH cP c1 Λ ≤ 60 * c ^ 3 * P ^ 36 := by
    unfold UPNodeSize_ST
    have := UPNodeSize_ST_poly _ _ _ _ _ _ hcP1 hNB hRB hBM hIL
      (hΛP.trans (Nat.le_mul_of_pos_left _ (by omega)))
    have e : 60 * (c * P) ^ 3 = 60 * c ^ 3 * P ^ 3 := by ring
    have h3 : 60 * c ^ 3 * P ^ 3 ≤ 60 * c ^ 3 * P ^ 36 := Nat.mul_le_mul_left _ (hP36 3 (by norm_num))
    omega
  have hQ := UPNodeSize_Q_poly x0 S P hP1 hKtP hDP
  have hK7 : UPNodeSize_Kt x0 S ^ 7 ≤ P ^ 36 :=
    (Nat.pow_le_pow_left hKtP 7).trans (hP36 _ (by norm_num))
  have p1 := hP36 1 (by norm_num)
  have p2 := hP36 2 (by norm_num)
  have p3 := hP36 3 (by norm_num)
  have p4 := hP36 4 (by norm_num)
  have p5 := hP36 5 (by norm_num)
  simp only [pow_one] at p1
  have hDt : descLen S * descLen S + descLen S + 2 * UPNodeSize_Kt x0 S ^ 4 ≤ 4 * P ^ 36 := by
    have h1 : descLen S * descLen S ≤ P ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hDP hDP
    have h2 : UPNodeSize_Kt x0 S ^ 4 ≤ P ^ 4 := Nat.pow_le_pow_left hKtP 4
    omega
  have hD3 : 4 * (descLen S + 3) ^ 3 ≤ 256 * P ^ 36 := by
    calc 4 * (descLen S + 3) ^ 3 ≤ 4 * (4 * P) ^ 3 := by gcongr; omega
      _ = 256 * P ^ 3 := by ring
      _ ≤ 256 * P ^ 36 := Nat.mul_le_mul_left _ p3
  have hgj : ghat x0 (UPNodeSize_j x0 S) ≤ 8 * P ^ 36 := by
    have h1 := UPNodeSize_ghat_le x0 (UPNodeSize_j x0 S)
    have hK : Khat x0 (UPNodeSize_j x0 S) = UPNodeSize_Kt x0 S := rfl
    rw [hK] at h1
    have h2 : 2 ^ x0 * UPNodeSize_Kt x0 S ^ 4 ≤ M ^ 5 := by
      calc 2 ^ x0 * UPNodeSize_Kt x0 S ^ 4 ≤ M * M ^ 4 :=
            Nat.mul_le_mul hxM (Nat.pow_le_pow_left hKtM 4)
        _ = M ^ 5 := by ring
    have h3 : M ^ 5 ≤ P := hMP 5 (by omega)
    have : ghat x0 (UPNodeSize_j x0 S) ≤ 8 * (2 ^ x0 * UPNodeSize_Kt x0 S ^ 4) := by
      rw [← mul_assoc]; exact h1
    omega
  have hNBK : UPNodeSize_NB cH Λ * UPNodeSize_Kt x0 S ^ 4 ≤ c * P ^ 36 := by
    calc UPNodeSize_NB cH Λ * UPNodeSize_Kt x0 S ^ 4 ≤ c * P * P ^ 4 :=
          Nat.mul_le_mul hNB (Nat.pow_le_pow_left hKtP 4)
      _ = c * P ^ 5 := by ring
      _ ≤ c * P ^ 36 := Nat.mul_le_mul_left _ p5
  have hBM' : UPNodeSize_BM cH c1 Λ ≤ c * P ^ 36 := hBM.trans (Nat.mul_le_mul_left _ p1)
  have hcc : c * P ^ 36 ≤ c ^ 3 * P ^ 36 :=
    Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _)
  have e : (1600 + 70 * c ^ 3) * P ^ 36 = 1600 * P ^ 36 + 70 * (c ^ 3 * P ^ 36) := by ring
  have e2 : 60 * c ^ 3 * P ^ 36 = 60 * (c ^ 3 * P ^ 36) := by ring
  unfold UPNodeSize_Wd
  omega

/-- **P15.** -/
theorem node_size (c1 cp x0 : ℕ) : ∃ a d : ℕ, ∀ S : Shape, S.Reduced → ∀ Λ : ℕ,
    (∀ n, (uTree c1).ReachE (top x0 (sdata S)) n → ∀ ks fr ctx, n = .znf ks (fr :: ctx) →
      ampOKU ks fr = true → 2 ^ lamFr fr ≤ Λ) →
    ∀ n, (uTree c1).ReachE (top x0 (sdata S)) n →
      size n ≤ a * (descLen S + Λ + 1) ^ d ∧ needU cp n ≤ a * (Λ + 1) ^ d ∧
        (uTree c1).arity n ≤ 2 ^ (a * (descLen S + Λ + 1) ^ d) := by
  obtain ⟨cH, hcH⟩ := hchC_le
  obtain ⟨cP, hcP⟩ := partsL_length_le
  obtain ⟨Cw, hCw⟩ : ∃ Cw, Cw = 1600 + 70 * (4 * (4 * cH + 1) ^ 2) ^ 3 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = (6 + cP + c1) * 36 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = Cw * 2 ^ (x0 * E) := ⟨_, rfl⟩
  refine ⟨200 * A ^ 4 + 1, 4 * E + cp, fun S hS Λ hΛ n hn => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, u = descLen S + Λ + 1 := ⟨_, rfl⟩
  rw [← hu]
  have hu1 : 1 ≤ u := by omega
  set W := UPNodeSize_Wd cH cP c1 x0 S Λ with hWdef
  have hWOK := UPNodeSize_WOK_of cH cP c1 x0 S Λ hcH hcP
  have hWle : W ≤ A * u ^ E := by
    have := UPNodeSize_Wd_le cH cP c1 x0 S hS Λ
    rw [← hCw, ← hu, ← pow_mul, mul_pow, ← pow_mul, ← hE] at this
    rw [hA]
    calc W ≤ Cw * (2 ^ (x0 * E) * u ^ E) := this
      _ = Cw * 2 ^ (x0 * E) * u ^ E := by ring
  have hI := UPNodeSize_reachE c1 x0 S Λ W hWOK hΛ n hn
  have hA1 : A ≤ 200 * A ^ 4 + 1 := by
    rcases Nat.eq_zero_or_pos A with h0 | h0
    · omega
    · have : A ≤ A ^ 4 := Nat.le_self_pow (by norm_num) _
      omega
  have huE : u ^ E ≤ u ^ (4 * E + cp) := Nat.pow_le_pow_right hu1 (by omega)
  refine ⟨?_, ?_, ?_⟩
  · have h1 := UPNodeSize_size_node c1 x0 S Λ W hWOK n hI
    calc size n ≤ 200 * W ^ 4 := h1
      _ ≤ 200 * (A * u ^ E) ^ 4 := by gcongr
      _ = 200 * A ^ 4 * u ^ (4 * E) := by ring
      _ ≤ (200 * A ^ 4 + 1) * u ^ (4 * E + cp) := by
          gcongr <;> omega
  · have hneed : needU cp n ≤ (Λ + 1) ^ cp := by
      unfold needU
      split
      · rename_i ks fr ctx
        split_ifs with hA'
        · have := hΛ _ hn ks fr ctx rfl hA'
          calc 2 ^ (cp * lamFr fr) = (2 ^ lamFr fr) ^ cp := by rw [← pow_mul, mul_comm]
            _ ≤ (Λ + 1) ^ cp := Nat.pow_le_pow_left (by omega) _
        · exact Nat.zero_le _
      · exact Nat.zero_le _
    calc needU cp n ≤ (Λ + 1) ^ cp := hneed
      _ ≤ (Λ + 1) ^ (4 * E + cp) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ (200 * A ^ 4 + 1) * (Λ + 1) ^ (4 * E + cp) := Nat.le_mul_of_pos_left _ (by omega)
  · refine (UPNodeSize_arity c1 x0 S Λ W hWOK n hI).trans (UPNodeSize_pow_mono ?_)
    calc W ≤ A * u ^ E := hWle
      _ ≤ (200 * A ^ 4 + 1) * u ^ (4 * E + cp) := Nat.mul_le_mul hA1 huE

/- Old proof of `node_size` (before the ReachE revision), for porting:

theorem node_size (c1 cp x0 : ℕ) : ∃ a d : ℕ, ∀ S : Shape, S.Reduced → ∀ Λ : ℕ,
    (∀ n, (uTree c1).Reach (top x0 (sdata S)) n → ∀ ks fr ctx, n = .znf ks (fr :: ctx) →
      ampOKU ks fr = true → 2 ^ lamFr fr ≤ Λ) →
    ∀ n, (uTree c1).Reach (top x0 (sdata S)) n →
      size n ≤ a * (descLen S + Λ + 1) ^ d ∧ needU cp n ≤ a * (Λ + 1) ^ d ∧
        (uTree c1).arity n ≤ 2 ^ (a * (descLen S + Λ + 1) ^ d) := by
  obtain ⟨cH, hcH⟩ := hchC_le
  obtain ⟨cP, hcP⟩ := partsL_length_le
  obtain ⟨Cw, hCw⟩ : ∃ Cw, Cw = 1600 + 70 * (4 * (4 * cH + 1) ^ 2) ^ 3 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = (6 + cP + c1) * 36 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = Cw * 2 ^ (x0 * E) := ⟨_, rfl⟩
  refine ⟨200 * A ^ 4 + 1, 4 * E + cp, fun S hS Λ hΛ n hn => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, u = descLen S + Λ + 1 := ⟨_, rfl⟩
  rw [← hu]
  have hu1 : 1 ≤ u := by omega
  set W := UPNodeSize_Wd cH cP c1 x0 S Λ with hWdef
  have hWOK := UPNodeSize_WOK_of cH cP c1 x0 S Λ hcH hcP
  have hWle : W ≤ A * u ^ E := by
    have := UPNodeSize_Wd_le cH cP c1 x0 S hS Λ
    rw [← hCw, ← hu, ← pow_mul, mul_pow, ← pow_mul, ← hE] at this
    rw [hA]
    calc W ≤ Cw * (2 ^ (x0 * E) * u ^ E) := this
      _ = Cw * 2 ^ (x0 * E) * u ^ E := by ring
  have hI := UPNodeSize_reach c1 x0 S Λ W hWOK hΛ n hn
  have hA1 : A ≤ 200 * A ^ 4 + 1 := by
    rcases Nat.eq_zero_or_pos A with h0 | h0
    · omega
    · have : A ≤ A ^ 4 := Nat.le_self_pow (by norm_num) _
      omega
  have huE : u ^ E ≤ u ^ (4 * E + cp) := Nat.pow_le_pow_right hu1 (by omega)
  refine ⟨?_, ?_, ?_⟩
  · have h1 := UPNodeSize_size_node c1 x0 S Λ W hWOK n hI
    calc size n ≤ 200 * W ^ 4 := h1
      _ ≤ 200 * (A * u ^ E) ^ 4 := by gcongr
      _ = 200 * A ^ 4 * u ^ (4 * E) := by ring
      _ ≤ (200 * A ^ 4 + 1) * u ^ (4 * E + cp) := by
          gcongr <;> omega
  · have hneed : needU cp n ≤ (Λ + 1) ^ cp := by
      unfold needU
      split
      · rename_i ks fr ctx
        split_ifs with hA'
        · have := hΛ _ hn ks fr ctx rfl hA'
          calc 2 ^ (cp * lamFr fr) = (2 ^ lamFr fr) ^ cp := by rw [← pow_mul, mul_comm]
            _ ≤ (Λ + 1) ^ cp := Nat.pow_le_pow_left (by omega) _
        · exact Nat.zero_le _
      · exact Nat.zero_le _
    calc needU cp n ≤ (Λ + 1) ^ cp := hneed
      _ ≤ (Λ + 1) ^ (4 * E + cp) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ (200 * A ^ 4 + 1) * (Λ + 1) ^ (4 * E + cp) := Nat.le_mul_of_pos_left _ (by omega)
  · refine (UPNodeSize_arity c1 x0 S Λ W hWOK n hI).trans (UPNodeSize_pow_mono ?_)
    calc W ≤ A * u ^ E := hWle
      _ ≤ (200 * A ^ 4 + 1) * u ^ (4 * E + cp) := Nat.mul_le_mul hA1 huE
-/

end RingCSP.Unif
