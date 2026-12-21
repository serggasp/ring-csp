module

public import RingCSP.Alg.SizeDefs
public import RingCSP.Alg.NodeHeight
public import RingCSP.Alg.EvalSpace
public import RingCSP.Alg.RateChoice
public import RingCSP.Alg.RectList
public import ToTuring.EncLemmas

@[expose] public section

namespace RingCSP.Alg

open RingCSP.Rcsp RingCSP.Front Groundwork
private theorem NodeBits_size_list {α : Type} [HasSize α] (l : List α) :
    size l = (l.map fun x => size x + 1).sum + 1 := rfl

private theorem NodeBits_len_le_size {α : Type} [HasSize α] (l : List α) : l.length ≤ size l := by
  rw [NodeBits_size_list]
  induction l with
  | nil => simp
  | cons x l ih => simp at ih ⊢; omega

theorem totalLen_le_size (G : RCNF) : totalLen G.scopes ≤ size G := by
  rw [NodeBits_size_list]
  unfold totalLen RCNF.scopes
  induction G with
  | nil => simp
  | cons cl G ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    have h1 : (cl.map Prod.fst).dedup.length ≤ cl.length :=
      (List.dedup_sublist _).length_le.trans (by simp)
    have h2 := NodeBits_len_le_size cl
    omega

theorem length_le_size (G : RCNF) : G.length ≤ size G := NodeBits_len_le_size G
/-! ### Generic bounds -/

private theorem NodeBits_mrDigit_le (ds : List ℕ) (code i : ℕ) : mrDigit ds code i ≤ code :=
  (Nat.mod_le _ _).trans (Nat.div_le_self _ _)

private theorem NodeBits_mview_le {R : Type} (G : CG R) (μ : ℕ → ℕ) (A : ℕ) (z : ℕ → ℕ) (y a b M : ℕ)
    (hz : ∀ x, z x ≤ M) (hy : y ≤ M) : G.mview μ A z y a b ≤ M := by
  unfold CG.mview CG.edgeDigit
  split_ifs
  · exact (NodeBits_mrDigit_le _ _ _).trans hy
  · exact (NodeBits_mrDigit_le _ _ _).trans (hz _)
  · exact Nat.zero_le _

private theorem NodeBits_getL_le (z : List ℕ) (M : ℕ) (hz : ∀ x ∈ z, x ≤ M) (i : ℕ) :
    getL z i ≤ M := by
  unfold getL
  rw [List.getD_eq_getElem?_getD]
  cases h : z[i]? with
  | none => simp
  | some x => simpa using hz x (List.mem_of_getElem? h)

private theorem NodeBits_listOf_le (N : ℕ) (f : ℕ → ℕ) (M : ℕ) (hf : ∀ i, f i ≤ M) :
    ∀ x ∈ listOf N f, x ≤ M := by
  intro x hx
  unfold listOf at hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact hf i

private theorem NodeBits_listOf_length (N : ℕ) (f : ℕ → ℕ) : (listOf N f).length = N := by
  simp [listOf]

private theorem NodeBits_members_getD_le (N : ℕ) (μ : ℕ → ℕ) (A i : ℕ) :
    (members N μ A).getD i 0 ≤ N := by
  rw [List.getD_eq_getElem?_getD]
  cases h : (members N μ A)[i]? with
  | none => simp
  | some x =>
    have := List.mem_of_getElem? h
    unfold members at this
    simp only [List.mem_filter, List.mem_range] at this
    simp; omega

private theorem NodeBits_members_length_le (N : ℕ) (μ : ℕ → ℕ) (A : ℕ) :
    (members N μ A).length ≤ N := by
  unfold members
  exact (List.length_filter_le _ _).trans (by simp)

private theorem NodeBits_cdProd_le (N : ℕ) (d : ℕ → ℕ → ℕ) (μ : ℕ → ℕ) (A B β : ℕ)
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

/-! ### Tables, `λ`, base sizes of amplification frames -/

private theorem NodeBits_tbl_le (K : ℕ) (d : ℕ → ℕ → ℕ) (M : ℕ) (hd : ∀ a b, d a b ≤ M) (a b : ℕ) :
    tbl (tableOf K d) a b ≤ M := by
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
  exact NodeBits_getL_le _ M h1 b

private theorem NodeBits_foldr_max_le (l : List ℕ) (M : ℕ) (h : ∀ x ∈ l, x ≤ M) :
    l.foldr max 0 ≤ M := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldr_cons]
    exact max_le (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

private theorem NodeBits_maxTable_le (K : ℕ) (d : ℕ → ℕ → ℕ) (M : ℕ) (hd : ∀ a b, d a b ≤ M) :
    maxTable (tableOf K d) ≤ M := by
  unfold maxTable
  apply NodeBits_foldr_max_le
  intro x hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
  apply NodeBits_foldr_max_le
  intro y hy
  unfold tableOf at hr
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hr
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
  exact hd a b

private theorem NodeBits_lamOf_le (K : ℕ) (d : ℕ → ℕ → ℕ) (b : ℕ) (hd : ∀ x y, d x y ≤ 2 ^ b) :
    lamOf (tableOf K d) ≤ b + 1 := by
  unfold lamOf
  have := Nat.clog_le_of_le_pow (NodeBits_maxTable_le K d _ hd)
  omega

private theorem NodeBits_cntW_le : ∀ i h : ℕ, cntW i h ≤ 4 ^ i
  | 0, _ => by simp [cntW]
  | i + 1, 0 => by simp [cntW]; exact Nat.one_le_pow _ _ (by norm_num)
  | i + 1, h + 1 => by
    have h1 := NodeBits_cntW_le i (h + 1)
    have h2 := NodeBits_cntW_le i h
    simp only [cntW, pow_succ]
    omega

private theorem NodeBits_xszN_le (g : ℕ) (dN : ℕ → ℕ → ℕ) (o : Bool) (r : ℕ → ℕ) (M : ℕ)
    (hM : 1 ≤ M) (hd : ∀ a b, dN a b ≤ M) (hr : ∀ q, r q ≤ M) (u v : ℕ) :
    xszN g dN o r u v ≤ M := by
  unfold xszN cellLN cellRN d1N d2N dcN
  split_ifs <;> first | exact hM | exact hd _ _ | exact hr _

private theorem NodeBits_ampBD_le (T : List (List ℕ)) (b : ℕ) (hT : ∀ x y, tbl T x y ≤ 2 ^ b)
    (hlam : lamOf T ≤ b + 1) (g s u v : ℕ) :
    xszN g (tbl T) (orientN g s.testBit)
      (rnkN g (tbl T) (lamOf T) s.testBit (orientN g s.testBit)) u v ≤ 2 ^ (2 * b + 2) := by
  have h4 : 4 ^ lamOf T ≤ 2 ^ (2 * b + 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hb : 2 ^ b ≤ 2 ^ (2 * b + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  apply NodeBits_xszN_le
  · exact Nat.one_le_two_pow
  · intro x y; exact (hT x y).trans hb
  · intro q
    unfold rnkN cntRow cntCol
    split_ifs
    · exact (NodeBits_cntW_le _ _).trans h4
    · simp
    · exact (NodeBits_cntW_le _ _).trans h4
    · unfold d1N d2N dcN
      calc tbl T _ _ * tbl T _ _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul (hT _ _) (hT _ _)
        _ = 2 ^ (2 * b) := by rw [← pow_add]; ring_nf
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

/-! ### Leaf values -/

open RingCSP.Rcsp.Cross in
private theorem NodeBits_RL_val (ω : RL) (z z' : Bool) : |ω.val z z'| ≤ 1 := by
  cases ω <;> cases z <;> cases z' <;> simp [RL.val, sgn, chi]

open RingCSP.Rcsp.Cross in
private theorem NodeBits_RL_partner (ω : RL) (z z' : Bool) : |ω.partner z z'| ≤ 1 := by
  cases ω <;> cases z <;> cases z' <;> simp [RL.partner, chi]

open RingCSP.Rcsp.Cross in
private theorem NodeBits_CL_val (ω : CL) (z z' : Bool) : |ω.val z z'| ≤ 1 := by
  cases ω <;> cases z <;> cases z' <;> simp [CL.val, eta, chi]

open RingCSP.Rcsp.Cross in
private theorem NodeBits_CL_partner (ω : CL) (z z' : Bool) : |ω.partner z z'| ≤ 1 := by
  cases ω <;> cases z <;> cases z' <;> simp [CL.partner, chi]

open RingCSP.Rcsp.Cross in
private theorem NodeBits_sgn (z z' : Bool) : |sgn z z'| ≤ 1 := by
  cases z <;> cases z' <;> simp [sgn]

open RingCSP.Rcsp.Cross in
private theorem NodeBits_eta (z z' : Bool) : |eta z z'| ≤ 1 := by
  cases z <;> cases z' <;> simp [eta]

open RingCSP.Rcsp.Cross in
private theorem NodeBits_D0 (x y u v : Bool) : |D0 x y u v| ≤ 1 := by
  cases x <;> cases y <;> cases u <;> cases v <;> simp [D0, eta]

open RingCSP.Rcsp.Cross in
private theorem NodeBits_D1 (x y u v : Bool) : |D1 x y u v| ≤ 1 := by
  cases x <;> cases y <;> cases u <;> cases v <;> simp [D1, sgn]

private theorem NodeBits_prod_range (n : ℕ) (f : ℕ → ℤ) (hf : ∀ i, |f i| ≤ 1) :
    |((List.range n).map f).prod| ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, abs_mul]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    calc _ ≤ (1 : ℤ) * 1 := mul_le_mul ih (hf n) (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num

private theorem NodeBits_sum_range (n : ℕ) (f : ℕ → ℤ) (B : ℤ) (hf : ∀ i, |f i| ≤ B) :
    |((List.range n).map f).sum| ≤ n * B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    calc _ ≤ |((List.range n).map f).sum| + |f n| := abs_add_le _ _
      _ ≤ n * B + B := add_le_add ih (hf n)
      _ = _ := by push_cast; ring

private theorem NodeBits_getD_int (l : List ℤ) (B : ℤ) (hB : 0 ≤ B) (h : ∀ x ∈ l, |x| ≤ B) (i : ℕ) :
    |l.getD i 0| ≤ B := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => simpa using hB
  | some x => simpa using h x (List.mem_of_getElem? hi)

private theorem NodeBits_subsetDP (a b : ℕ → ℤ) (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1) :
    ∀ i h, |(subsetDP a b i).getD h 0| ≤ 2 ^ i := by
  intro i
  induction i with
  | zero =>
    intro h
    apply NodeBits_getD_int _ _ (by norm_num)
    intro x hx; simp [subsetDP] at hx; simp [hx]
  | succ i ih =>
    intro h
    apply NodeBits_getD_int _ _ (by positivity)
    intro x hx
    simp only [subsetDP, List.mem_map, List.mem_range] at hx
    obtain ⟨h', -, rfl⟩ := hx
    have e1 : |(subsetDP a b i).getD h' 0 * b i| ≤ 2 ^ i := by
      rw [abs_mul]
      calc _ ≤ 2 ^ i * 1 := mul_le_mul (ih h') (hb i) (abs_nonneg _) (by positivity)
        _ = _ := mul_one _
    have e2 : |(if h' = 0 then 0 else (subsetDP a b i).getD (h' - 1) 0 * a i)| ≤ 2 ^ i := by
      split_ifs
      · simp
      · rw [abs_mul]
        calc _ ≤ 2 ^ i * 1 := mul_le_mul (ih _) (ha i) (abs_nonneg _) (by positivity)
          _ = _ := mul_one _
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ (2 : ℤ) ^ i + 2 ^ i := add_le_add e1 e2
      _ = _ := by ring

private theorem NodeBits_cardSum (lam : ℕ) (a b : ℕ → ℤ) (P : ℕ → Bool) (ha : ∀ i, |a i| ≤ 1)
    (hb : ∀ i, |b i| ≤ 1) : |cardSum lam a b P| ≤ (lam + 1) * 2 ^ lam := by
  unfold cardSum
  have := NodeBits_sum_range (lam + 1) (fun h => if P h then (subsetDP a b lam).getD h 0 else 0)
    (2 ^ lam) (by
      intro h; split_ifs
      · exact NodeBits_subsetDP a b ha hb lam h
      · simp)
  simpa using this

private theorem NodeBits_one_le_bound (lam : ℕ) : (1 : ℤ) ≤ (lam + 1) * 2 ^ lam := by
  have : (1 : ℤ) ≤ 2 ^ lam := one_le_pow₀ (by norm_num)
  nlinarith

open RingCSP.Rcsp.Cross in
private theorem NodeBits_LfN (g : ℕ) (dN : ℕ → ℕ → ℕ) (lam : ℕ) (σ : ℕ → Bool) (o : Bool)
    (q a b ℓ : ℕ) : |LfN g dN lam σ o q a b ℓ| ≤ (lam + 1) * 2 ^ lam := by
  refine le_trans ?_ (NodeBits_one_le_bound lam)
  unfold LfN
  split_ifs
  · exact NodeBits_prod_range _ _ fun i => NodeBits_RL_val _ _ _
  · exact NodeBits_prod_range _ _ fun i => NodeBits_CL_val _ _ _
  · simp
  · simp

open RingCSP.Rcsp.Cross in
private theorem NodeBits_RfN (g : ℕ) (dN : ℕ → ℕ → ℕ) (lam : ℕ) (σ : ℕ → Bool) (o : Bool)
    (q a b ℓ : ℕ) : |RfN g dN lam σ o q a b ℓ| ≤ (lam + 1) * 2 ^ lam := by
  unfold RfN betaRowN betaColN TcolN TrowN
  split_ifs
  · apply NodeBits_cardSum
    · intro i; split_ifs
      · rw [abs_neg]; exact NodeBits_sgn _ _
      · simp
    · intro i; exact NodeBits_RL_partner _ _ _
  · apply NodeBits_cardSum
    · intro i; exact NodeBits_CL_partner _ _ _
    · intro i; split_ifs
      · exact NodeBits_eta _ _
      · simp
  · exact NodeBits_cardSum _ _ _ _ (fun i => NodeBits_D1 _ _ _ _) (fun i => NodeBits_D0 _ _ _ _)
  · exact NodeBits_cardSum _ _ _ _ (fun i => NodeBits_D1 _ _ _ _) (fun i => NodeBits_D0 _ _ _ _)

private theorem NodeBits_bound_natAbs (z : ℤ) (lam W : ℕ) (hz : |z| ≤ (lam + 1) * 2 ^ lam)
    (hW : 2 * lam ≤ W) : z.natAbs ≤ 2 ^ W := by
  have h1 : lam + 1 ≤ 2 ^ lam := Nat.lt_two_pow_self
  have h2 : (z.natAbs : ℤ) ≤ ((lam + 1) * 2 ^ lam : ℕ) := by
    rw [Int.natCast_natAbs]; push_cast; exact hz
  have h3 : z.natAbs ≤ (lam + 1) * 2 ^ lam := by exact_mod_cast h2
  calc z.natAbs ≤ (lam + 1) * 2 ^ lam := h3
    _ ≤ 2 ^ lam * 2 ^ lam := Nat.mul_le_mul_right _ h1
    _ = 2 ^ (2 * lam) := by rw [← pow_add]; ring_nf
    _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW

/-! ### Parameters -/

private def NodeBits_Q (G : RCNF) (j : ℕ) : ℕ := (size G + 2) ^ 3 * Kseq j ^ 18

private def NodeBits_W (G : RCNF) (j : ℕ) : ℕ := (Kseq j * (size G + 2)) ^ 20

private theorem NodeBits_Kj (j : ℕ) : 256 ≤ Kseq j :=
  le_trans (by simpa using Nat.pow_le_pow_right (show 0 < 256 by norm_num) (Nat.succ_pos j))
    (Kseq_ge j)

private theorem NodeBits_j_le (j : ℕ) : j + 1 ≤ Kseq j :=
  le_trans (Nat.lt_pow_self (by norm_num : 1 < 256)).le (Kseq_ge j)

private theorem NodeBits_Kseq_mono {l j : ℕ} (h : l ≤ j) : Kseq l ≤ Kseq j := by
  rw [Kseq_eq, Kseq_eq]
  exact Nat.pow_le_pow_right (by norm_num)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h))

private theorem NodeBits_QW (G : RCNF) (j : ℕ) : Kseq j ^ 2 * NodeBits_Q G j ≤ NodeBits_W G j := by
  unfold NodeBits_Q NodeBits_W
  have h1 : (size G + 2) ^ 3 ≤ (size G + 2) ^ 20 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc Kseq j ^ 2 * ((size G + 2) ^ 3 * Kseq j ^ 18) = Kseq j ^ 20 * (size G + 2) ^ 3 := by ring
    _ ≤ Kseq j ^ 20 * (size G + 2) ^ 20 := Nat.mul_le_mul_left _ h1
    _ = _ := by ring

private theorem NodeBits_KW (G : RCNF) (j : ℕ) : Kseq j ^ 7 ≤ NodeBits_W G j := by
  unfold NodeBits_W
  have h0 := NodeBits_Kj j
  calc Kseq j ^ 7 ≤ Kseq j ^ 20 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ (Kseq j * (size G + 2)) ^ 20 :=
      Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by omega)) _

private theorem NodeBits_SW (G : RCNF) (j : ℕ) : size G + 2 ≤ NodeBits_W G j := by
  unfold NodeBits_W
  have h0 := NodeBits_Kj j
  calc size G + 2 ≤ Kseq j * (size G + 2) := Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ (Kseq j * (size G + 2)) ^ 20 := Nat.le_self_pow (by norm_num) _

private theorem NodeBits_Q_le (G : RCNF) (j : ℕ) : NodeBits_Q G j ≤ NodeBits_W G j := by
  have := NodeBits_QW G j
  have h0 := NodeBits_Kj j
  have : 1 ≤ Kseq j ^ 2 := Nat.one_le_pow _ _ (by omega)
  nlinarith

private theorem NodeBits_KK_le (G : RCNF) (j K : ℕ) (hK : K ≤ Kseq j) :
    K ^ (K ^ 6) ≤ 2 ^ NodeBits_W G j := by
  rcases Nat.eq_zero_or_pos K with rfl | hK0
  · simpa using Nat.one_le_two_pow
  have h0 := NodeBits_Kj j
  calc K ^ (K ^ 6) ≤ Kseq j ^ (K ^ 6) := Nat.pow_le_pow_left hK _
    _ ≤ Kseq j ^ (Kseq j ^ 6) := Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left hK _)
    _ ≤ 2 ^ (Kseq j ^ 7) := by have := scan_le j; omega
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (NodeBits_KW G j)

/-! ### The frame invariant -/

private def NodeBits_kindOK (G : RCNF) (W : ℕ) : Frame → Ctx → Prop
  | .gen G' _ _, _ => G' = G
  | .amp T s K _, ctx => s ≤ 2 ^ W ∧ ∃ fr' ctx', ctx = fr' :: ctx' ∧ T = tableOf fr'.K fr'.d ∧
      fr'.K = K ^ 12 ∧ 2 ≤ K

private def NodeBits_FrOK (G : RCNF) (j : ℕ) (fr : Frame) (ctx : Ctx) : Prop :=
  (∃ β, (∀ u v, fr.bD u v ≤ 2 ^ β) ∧ (fr.g ^ 2 * fr.bN ^ 2 * β + 1) * fr.K ^ 6 ≤ NodeBits_Q G j) ∧
  ctx.length + 1 + fr.K ≤ Kseq j + 1 ∧ 1 ≤ fr.K ∧ 1 ≤ fr.g ∧ fr.g ≤ Kseq j ^ 6 ∧
  (∀ x ∈ fr.pi, x ≤ 2 ^ NodeBits_W G j) ∧ fr.bN ≤ NodeBits_W G j ∧
  NodeBits_kindOK G (NodeBits_W G j) fr ctx

private def NodeBits_CtxOK (G : RCNF) (j : ℕ) : Ctx → Prop
  | [] => True
  | fr :: ctx => NodeBits_FrOK G j fr ctx ∧ NodeBits_CtxOK G j ctx

private theorem NodeBits_frame_d (G : RCNF) (j : ℕ) (fr : Frame) (ctx : Ctx)
    (h : NodeBits_FrOK G j fr ctx) :
    ∃ b, (∀ A B, fr.d A B ≤ 2 ^ b) ∧ (∀ a c, fr.lineD a c ≤ 2 ^ b) ∧
      (b + 1) * fr.K ^ 6 ≤ NodeBits_Q G j := by
  obtain ⟨⟨β, hβ, hQ⟩, -, -, hg, -⟩ := h
  refine ⟨fr.g ^ 2 * fr.bN ^ 2 * β, ?_, ?_, by simpa using hQ⟩
  · intro A B
    have := NodeBits_cdProd_le fr.g fr.lineD fr.piF A B (fr.bN ^ 2 * β) (fun a c =>
      NodeBits_cdProd_le fr.bN fr.bD fr.mu a c β hβ)
    rw [← mul_assoc] at this
    exact this
  · intro a c
    refine (NodeBits_cdProd_le fr.bN fr.bD fr.mu a c β hβ).trans
      (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by positivity)

private theorem NodeBits_frame_dQ (G : RCNF) (j : ℕ) (fr : Frame) (ctx : Ctx)
    (h : NodeBits_FrOK G j fr ctx) :
    (∀ A B, fr.d A B ≤ 2 ^ NodeBits_Q G j) ∧ (∀ a c, fr.lineD a c ≤ 2 ^ NodeBits_Q G j) := by
  obtain ⟨b, h1, h2, h3⟩ := NodeBits_frame_d G j fr ctx h
  have hK : 1 ≤ fr.K := h.2.2.1
  have hb : b ≤ NodeBits_Q G j := by
    have : 1 ≤ fr.K ^ 6 := Nat.one_le_pow _ _ hK
    nlinarith
  exact ⟨fun A B => (h1 A B).trans (Nat.pow_le_pow_right (by norm_num) hb),
    fun a c => (h2 a c).trans (Nat.pow_le_pow_right (by norm_num) hb)⟩

private theorem NodeBits_arith (P bN b : ℕ) (hP : 9 ≤ P) (hbN : bN ≤ 2 * P ^ 4) :
    (P ^ 2 * bN ^ 2 * (2 * b + 2) + 1) * P ≤ (b + 1) * P ^ 12 := by
  have h1 : bN ^ 2 ≤ 4 * P ^ 8 := by
    calc bN ^ 2 ≤ (2 * P ^ 4) ^ 2 := Nat.pow_le_pow_left hbN 2
      _ = 4 * P ^ 8 := by ring
  have h2 : 1 ≤ P ^ 10 := Nat.one_le_pow _ _ (by omega)
  calc (P ^ 2 * bN ^ 2 * (2 * b + 2) + 1) * P
      ≤ (P ^ 2 * (4 * P ^ 8) * (2 * b + 2) + P ^ 10 * (b + 1)) * P := by
        gcongr
        nlinarith
    _ = 9 * P ^ 11 * (b + 1) := by ring
    _ ≤ P * P ^ 11 * (b + 1) := by gcongr
    _ = (b + 1) * P ^ 12 := by ring

private theorem NodeBits_groupMap_le (N K k : ℕ) (a : ℕ) : groupMap N K k a ≤ k :=
  NodeBits_mrDigit_le _ _ _

private theorem NodeBits_sig_ok (G : RCNF) (j : ℕ) (ks : List ℕ) (s k : ℕ) (fr : Frame) (ctx : Ctx)
    (hctx : NodeBits_CtxOK G j (fr :: ctx)) (hK : 2 ≤ ks.headD 0)
    (hK' : fr.K = ks.headD 0 ^ 6 * ks.headD 0 ^ 6) (hs : s ≤ 2 ^ NodeBits_W G j)
    (hk : k < ks.headD 0 ^ (ks.headD 0 ^ 6)) :
    NodeBits_CtxOK G j (sigFrame ks s fr k :: fr :: ctx) := by
  refine ⟨?_, hctx⟩
  have hfr := hctx.1
  obtain ⟨b, hd, -, hbQ⟩ := NodeBits_frame_d G j fr ctx hfr
  have hlen := hfr.2.1
  set K := ks.headD 0 with hKdef
  have hK12 : fr.K = K ^ 12 := by rw [hK']; ring
  have hKj : K ^ 12 ≤ Kseq j := by omega
  have hKKj : K ≤ Kseq j := le_trans (Nat.le_self_pow (by norm_num) K) hKj
  have hP : 64 ≤ K ^ 6 := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ K ^ 6 := Nat.pow_le_pow_left hK 6
  have hg : (sigFrame ks s fr k).g = K ^ 6 := by
    simp [sigFrame, Frame.g, Frame.pi, listOf, hKdef]
  have hbN : (sigFrame ks s fr k).bN = K ^ 6 * K ^ 6 + 2 * nRect (K ^ 6) := by
    simp [sigFrame, Frame.bN, listOf, hKdef]
  have hbN2 : (sigFrame ks s fr k).bN ≤ 2 * (K ^ 6) ^ 4 := by
    rw [hbN]
    have := nRect_le (K ^ 6)
    have : K ^ 6 * K ^ 6 ≤ (K ^ 6) ^ 4 := by
      rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hKfr : (sigFrame ks s fr k).K = K := by simp [sigFrame, Frame.K, hKdef]
  have hT : ∀ x y, tbl (tableOf fr.K fr.d) x y ≤ 2 ^ b := NodeBits_tbl_le _ _ _ hd
  have hlam : lamOf (tableOf fr.K fr.d) ≤ b + 1 := NodeBits_lamOf_le _ _ _ hd
  have hW1 : 2 * (K ^ 6) ^ 4 ≤ NodeBits_W G j := by
    have h1 : (K ^ 6) ^ 4 = (K ^ 12) ^ 2 := by ring
    have h2 : (K ^ 12) ^ 2 ≤ Kseq j ^ 2 := Nat.pow_le_pow_left hKj 2
    have h3 := NodeBits_QW G j
    have h4 : 2 ≤ NodeBits_Q G j := by
      unfold NodeBits_Q
      have : 1 ≤ Kseq j ^ 18 := Nat.one_le_pow _ _ (by have := NodeBits_Kj j; omega)
      have : 4 ≤ (size G + 2) ^ 3 := by
        calc 4 ≤ 2 ^ 3 := by norm_num
          _ ≤ _ := Nat.pow_le_pow_left (by omega) 3
      nlinarith
    nlinarith
  refine ⟨⟨2 * b + 2, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    exact NodeBits_ampBD_le _ b hT hlam _ s u v
  · rw [hg, hKfr]
    refine le_trans (NodeBits_arith (K ^ 6) _ b (by omega) hbN2) (le_trans (le_of_eq ?_) hbQ)
    rw [hK12]; ring
  · simp only [List.length_cons, hKfr]
    have : K + 1 ≤ K ^ 12 := by
      calc K + 1 ≤ K * K := by nlinarith
        _ = K ^ 2 := by ring
        _ ≤ K ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  · rw [hKfr]; omega
  · rw [hg]; exact Nat.one_le_pow _ _ (by omega)
  · rw [hg]; exact Nat.pow_le_pow_left hKKj 6
  · intro x hx
    simp only [sigFrame, Frame.pi] at hx
    refine (NodeBits_listOf_le _ _ k (fun i => NodeBits_groupMap_le _ _ _ _) x hx).trans ?_
    exact hk.le.trans (NodeBits_KK_le G j K hKKj)
  · exact hbN2.trans hW1
  · exact ⟨hs, fr, ctx, rfl, rfl, hK12, hK⟩

private theorem NodeBits_getD_length_le (sc : List (List ℕ)) (c : ℕ) :
    (sc.getD c []).length ≤ totalLen sc := by
  unfold totalLen
  rw [List.getD_eq_getElem?_getD]
  cases h : sc[c]? with
  | none => simp
  | some l =>
    simp only [Option.getD_some]
    exact List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_getElem? h))

private theorem NodeBits_linkedN_le (G : RCNF) (a c : ℕ) :
    (linkedN G.scopes a c).length ≤ size G := by
  unfold linkedN linked
  refine (List.length_filter_le _ _).trans ?_
  exact (NodeBits_getD_length_le _ _).trans (totalLen_le_size G)

private theorem NodeBits_gen_ok (G : RCNF) (j K k : ℕ) (hK1 : 1 ≤ K) (hK : K ≤ Kseq j)
    (hk : k < K ^ (K ^ 6)) : NodeBits_CtxOK G j [genFrame G K k] := by
  refine ⟨?_, trivial⟩
  have hg : (genFrame G K k).g = K ^ 6 := by simp [genFrame, Frame.g, Frame.pi, listOf]
  have hbN : (genFrame G K k).bN ≤ size G := by
    simp only [genFrame, Frame.bN, RCNF.scopes, List.length_map]
    exact length_le_size G
  have hKfr : (genFrame G K k).K = K := rfl
  have hS := NodeBits_SW G j
  refine ⟨⟨size G, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro u v
    exact Nat.pow_le_pow_right (by norm_num) (NodeBits_linkedN_le G _ _)
  · rw [hg, hKfr]
    unfold NodeBits_Q
    have h1 : (genFrame G K k).bN ^ 2 ≤ size G ^ 2 := Nat.pow_le_pow_left hbN 2
    have h2 : K ^ 18 ≤ Kseq j ^ 18 := Nat.pow_le_pow_left hK 18
    have h3 : 1 ≤ K ^ 12 := Nat.one_le_pow _ _ hK1
    calc ((K ^ 6) ^ 2 * (genFrame G K k).bN ^ 2 * size G + 1) * K ^ 6
        ≤ ((K ^ 6) ^ 2 * size G ^ 2 * size G + K ^ 12) * K ^ 6 := by gcongr
      _ = K ^ 18 * (size G ^ 3 + 1) := by ring
      _ ≤ Kseq j ^ 18 * (size G + 2) ^ 3 := by
        gcongr
        nlinarith [Nat.zero_le (size G)]
      _ = _ := by ring
  · simp [hKfr]; omega
  · exact hK1
  · rw [hg]; exact Nat.one_le_pow _ _ hK1
  · rw [hg]; exact Nat.pow_le_pow_left hK 6
  · intro x hx
    simp only [genFrame, Frame.pi] at hx
    refine (NodeBits_listOf_le _ _ k (fun i => NodeBits_groupMap_le _ _ _ _) x hx).trans ?_
    exact hk.le.trans (NodeBits_KK_le G j K hK)
  · omega

/-! ### The node invariant -/

private def NodeBits_ViewOK (W : ℕ) (z : List ℕ) : Prop := z.length ≤ W ∧ ∀ x ∈ z, x ≤ 2 ^ W

private def NodeBits_KsOK (j : ℕ) (ks : List ℕ) : Prop :=
  (∀ x ∈ ks, 2 ≤ x ∧ x ≤ Kseq j) ∧ ks.length ≤ Kseq j

private def NodeBits_Inv (G : RCNF) (j : ℕ) : Node → Prop
  | .leaf v => v.natAbs ≤ 2 ^ NodeBits_W G j
  | .root ks G' => NodeBits_KsOK j ks ∧ G' = G
  | .znf ks ctx => NodeBits_KsOK j ks ∧ NodeBits_CtxOK G j ctx
  | .sigma ks s ctx => NodeBits_KsOK j ks ∧ NodeBits_CtxOK G j ctx ∧ s ≤ 2 ^ NodeBits_W G j ∧
      ∀ fr ctx', ctx = fr :: ctx' → ampOK ks fr = true
  | .bfProd y ctx => NodeBits_CtxOK G j ctx ∧ y ≤ 2 ^ NodeBits_W G j
  | .classSum fr ctx A z => NodeBits_CtxOK G j (fr :: ctx) ∧ A ≤ NodeBits_W G j ∧
      NodeBits_ViewOK (NodeBits_W G j) z
  | .classProd fr ctx A z y => NodeBits_CtxOK G j (fr :: ctx) ∧ A ≤ NodeBits_W G j ∧
      NodeBits_ViewOK (NodeBits_W G j) z ∧ y ≤ 2 ^ NodeBits_W G j
  | .lineSum fr ctx a w => NodeBits_CtxOK G j (fr :: ctx) ∧ a ≤ NodeBits_W G j ∧
      NodeBits_ViewOK (NodeBits_W G j) w
  | .lineProd fr ctx a w y => NodeBits_CtxOK G j (fr :: ctx) ∧ a ≤ NodeBits_W G j ∧
      NodeBits_ViewOK (NodeBits_W G j) w ∧ y ≤ 2 ^ NodeBits_W G j
  | .rtSum G' c w => G' = G ∧ c ≤ NodeBits_W G j ∧ NodeBits_ViewOK (NodeBits_W G j) w

private theorem NodeBits_ampOK (ks : List ℕ) (fr : Frame) (h : ampOK ks fr = true) :
    ∃ K' rest, ks = K' :: rest ∧ 1 ≤ K' ∧ fr.K = K' ^ 6 * K' ^ 6 := by
  match ks, h with
  | K' :: rest, h =>
    simp only [ampOK, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨K', rest, rfl, h.1.1, h.1.2⟩

private theorem NodeBits_headD_le (j : ℕ) (ks : List ℕ) (h : NodeBits_KsOK j ks) :
    ks.headD 0 ≤ Kseq j := by
  cases ks with
  | nil => simp
  | cons x ks => exact (h.1 x (by simp)).2

private theorem NodeBits_frame_misc (G : RCNF) (j : ℕ) (fr : Frame) (ctx : Ctx)
    (h : NodeBits_FrOK G j fr ctx) :
    fr.K ≤ Kseq j ∧ fr.g ≤ NodeBits_W G j ∧ fr.bN ≤ NodeBits_W G j ∧ ctx.length ≤ Kseq j := by
  obtain ⟨-, hlen, -, -, hg, -, hbN, -⟩ := h
  refine ⟨by omega, ?_, hbN, by omega⟩
  have := NodeBits_KW G j
  have : Kseq j ^ 6 ≤ Kseq j ^ 7 := Nat.pow_le_pow_right (by have := NodeBits_Kj j; omega) (by norm_num)
  omega

private theorem NodeBits_le_two_pow (n : ℕ) : n ≤ 2 ^ n := Nat.lt_two_pow_self.le

private theorem NodeBits_arity (G : RCNF) (j : ℕ) (n : Node) (h : NodeBits_Inv G j n) :
    rcspTree.arity n ≤ 2 ^ NodeBits_W G j := by
  have hQW := NodeBits_QW G j
  have hQ := NodeBits_Q_le G j
  have hKW := NodeBits_KW G j
  have hK0 := NodeBits_Kj j
  have hKK : Kseq j ≤ Kseq j ^ 7 := Nat.le_self_pow (by norm_num) _
  have hpow : ∀ a b, a ≤ b → 2 ^ a ≤ 2 ^ b := fun a b hab => Nat.pow_le_pow_right (by norm_num) hab
  cases n with
  | leaf v => simp [rcspTree, Node.arity]
  | root ks G' =>
    simp only [rcspTree, Node.arity]
    exact NodeBits_KK_le G j _ (NodeBits_headD_le j ks h.1)
  | znf ks ctx =>
    cases ctx with
    | nil => simp [rcspTree, Node.arity]
    | cons fr ctx =>
      simp only [rcspTree, Node.arity]
      have hfr := h.2.1
      have hKfr := (NodeBits_frame_misc G j fr ctx hfr).1
      split_ifs with hA
      · obtain ⟨K', rest, rfl, -, hK'⟩ := NodeBits_ampOK ks fr hA
        apply hpow
        have h1 := nRect_le (K' ^ 6)
        have h2 : (K' ^ 6) ^ 4 = fr.K ^ 2 := by rw [hK']; ring
        have h3 : fr.K ^ 2 ≤ Kseq j ^ 2 := Nat.pow_le_pow_left hKfr 2
        have h4 : 1 ≤ NodeBits_Q G j := by
          unfold NodeBits_Q; exact Nat.one_le_iff_ne_zero.2 (by positivity)
        simp only [List.headD_cons]
        nlinarith
      · refine (NodeBits_cdProd_le fr.K fr.d _ 0 0 _ (NodeBits_frame_dQ G j fr ctx hfr).1).trans
          (hpow _ _ ?_)
        exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hKfr 2)) hQW
  | sigma ks s ctx =>
    simp only [rcspTree, Node.arity]
    exact NodeBits_KK_le G j _ (NodeBits_headD_le j ks h.1)
  | bfProd y ctx =>
    cases ctx with
    | nil => simp [rcspTree, Node.arity]
    | cons fr ctx =>
      simp only [rcspTree, Node.arity]
      have := (NodeBits_frame_misc G j fr ctx h.1.1).1
      exact le_trans (by omega) (NodeBits_le_two_pow _)
  | classSum fr ctx A z =>
    simp only [rcspTree, Node.arity]
    exact ((NodeBits_frame_dQ G j fr ctx h.1.1).1 A A).trans (hpow _ _ hQ)
  | classProd fr ctx A z y =>
    simp only [rcspTree, Node.arity]
    have := (NodeBits_frame_misc G j fr ctx h.1.1).2.1
    have := NodeBits_members_length_le fr.g fr.piF A
    exact le_trans (by omega) (NodeBits_le_two_pow _)
  | lineSum fr ctx a w =>
    simp only [rcspTree, Node.arity]
    exact ((NodeBits_frame_dQ G j fr ctx h.1.1).2 a a).trans (hpow _ _ hQ)
  | lineProd fr ctx a w y =>
    simp only [rcspTree, Node.arity]
    have := (NodeBits_frame_misc G j fr ctx h.1.1).2.2.1
    have := NodeBits_members_length_le fr.bN fr.mu a
    exact le_trans (by omega) (NodeBits_le_two_pow _)
  | rtSum G' c w =>
    simp only [rcspTree, Node.arity]
    apply hpow
    obtain ⟨rfl, -⟩ := h
    have := NodeBits_SW G' j
    have := (NodeBits_getD_length_le G'.scopes c).trans (totalLen_le_size G')
    unfold scopeL
    omega

private theorem NodeBits_KsOK_tail (j : ℕ) (ks : List ℕ) (h : NodeBits_KsOK j ks) :
    NodeBits_KsOK j ks.tail := by
  cases ks with
  | nil => exact h
  | cons x ks =>
    refine ⟨fun y hy => h.1 y (List.mem_cons_of_mem _ hy), ?_⟩
    have := h.2; simp at this ⊢; omega

private theorem NodeBits_lam_le (G : RCNF) (j : ℕ) (fr : Frame) (ctx : Ctx)
    (h : NodeBits_FrOK G j fr ctx) : 2 * lamOf (tableOf fr.K fr.d) ≤ NodeBits_W G j := by
  have h1 := NodeBits_lamOf_le fr.K fr.d _ (NodeBits_frame_dQ G j fr ctx h).1
  have h2 := NodeBits_QW G j
  have h3 : 4 ≤ Kseq j ^ 2 := by
    have := NodeBits_Kj j
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_left (by omega) 2
  have h4 : 1 ≤ NodeBits_Q G j := by
    have := NodeBits_Kj j
    unfold NodeBits_Q; exact Nat.mul_pos (by positivity) (pow_pos (by omega) _)
  nlinarith

private theorem NodeBits_vertex (G : RCNF) (j : ℕ) (fr : Frame) (ctx : Ctx) (v : ℕ) (w : List ℕ)
    (hctx : NodeBits_CtxOK G j (fr :: ctx)) (hv : v ≤ fr.bN)
    (hw : NodeBits_ViewOK (NodeBits_W G j) w) : NodeBits_Inv G j (Node.vertexNode fr ctx v w) := by
  have hfr := hctx.1
  obtain ⟨-, -, hbN, -⟩ := NodeBits_frame_misc G j fr ctx hfr
  have hkind := hfr.2.2.2.2.2.2.2
  cases fr with
  | gen G' K pi =>
    simp only [Node.vertexNode]
    exact ⟨hkind, hv.trans hbN, hw⟩
  | amp T s K pi =>
    obtain ⟨-, fr', ctx', rfl, rfl, -, -⟩ := hkind
    have hbN' : pi.length * pi.length ≤ NodeBits_W G j := by
      refine le_trans ?_ hbN
      simp only [Frame.bN]; omega
    have hlam := NodeBits_lam_le G j fr' ctx' hctx.2.1
    simp only [Node.vertexNode]
    split_ifs with h1 h2
    · refine ⟨hctx.2, hv.trans hbN, ?_, ?_⟩
      · rw [NodeBits_listOf_length]; exact hbN'
      · apply NodeBits_listOf_le
        intro b
        unfold cellViewN
        split_ifs
        · exact (Nat.mod_le _ _).trans (NodeBits_getL_le _ _ hw.2 _)
        · exact (Nat.mod_le _ _).trans (NodeBits_getL_le _ _ hw.2 _)
        · exact (Nat.mod_le _ _).trans (NodeBits_getL_le _ _ hw.2 _)
        · exact Nat.zero_le _
    · exact NodeBits_bound_natAbs _ _ _ (NodeBits_LfN _ _ _ _ _ _ _ _ _) hlam
    · exact NodeBits_bound_natAbs _ _ _ (NodeBits_RfN _ _ _ _ _ _ _ _ _) hlam

private theorem NodeBits_step (G : RCNF) (j : ℕ) (n : Node) (h : NodeBits_Inv G j n)
    (hk : rcspTree.kind n ≠ Kind.leaf) (k : ℕ) (hlt : k < rcspTree.arity n) :
    NodeBits_Inv G j (rcspTree.child n k) := by
  have hkW : k ≤ 2 ^ NodeBits_W G j := hlt.le.trans (NodeBits_arity G j n h)
  have hKK : Kseq j ≤ NodeBits_W G j :=
    (Nat.le_self_pow (by norm_num) _).trans (NodeBits_KW G j)
  cases n with
  | leaf v => exact absurd rfl hk
  | root ks G' =>
    obtain ⟨hks, rfl⟩ := h
    match ks, hks, hk, hlt with
    | [], _, hk, _ => exact absurd (by simp [rcspTree, Node.kind, rootOK]) hk
    | K :: rest, hks, hk, hlt =>
      simp only [rcspTree, Node.child, Node.arity, List.headD_cons, List.tail_cons] at hlt ⊢
      have hK := hks.1 K (by simp)
      exact ⟨NodeBits_KsOK_tail j _ hks, NodeBits_gen_ok G' j K k (by omega) hK.2 hlt⟩
  | znf ks ctx =>
    cases ctx with
    | nil => exact absurd (by simp [rcspTree, Node.kind]) hk
    | cons fr ctx =>
      simp only [rcspTree, Node.child]
      split_ifs with hA
      · exact ⟨h.1, h.2, hkW, fun fr' ctx' he => by
          obtain ⟨rfl, rfl⟩ := List.cons.inj he; exact hA⟩
      · exact ⟨h.2, hkW⟩
  | sigma ks s ctx =>
    obtain ⟨hks, hctx, hs, hA⟩ := h
    match ks, ctx, hks, hctx, hA, hk, hlt with
    | [], _, _, _, _, hk, _ => exact absurd (by simp [rcspTree, Node.kind, sigOK]) hk
    | _ :: _, [], _, _, _, hk, _ => exact absurd (by simp [rcspTree, Node.kind, sigOK]) hk
    | K :: rest, fr :: ctx, hks, hctx, hA, hk, hlt =>
      simp only [rcspTree, Node.child, Node.arity, List.tail_cons] at hlt ⊢
      obtain ⟨K', rest', he, -, hK'⟩ := NodeBits_ampOK _ fr (hA fr ctx rfl)
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      have hK := hks.1 K (by simp)
      exact ⟨NodeBits_KsOK_tail j _ hks,
        NodeBits_sig_ok G j (K :: rest) s k fr ctx hctx (by simpa using hK.1) (by simpa using hK')
          hs (by simpa using hlt)⟩
  | bfProd y ctx =>
    cases ctx with
    | nil => exact absurd (by simp [rcspTree, Node.kind]) hk
    | cons fr ctx =>
      simp only [rcspTree, Node.child, Node.oracleNode, Node.arity] at hlt ⊢
      have hm := NodeBits_frame_misc G j fr ctx h.1.1
      refine ⟨h.1, by omega, ?_, ?_⟩
      · rw [NodeBits_listOf_length]; omega
      · exact NodeBits_listOf_le _ _ _ fun i =>
          NodeBits_mview_le _ _ _ _ _ _ _ _ (fun _ => Nat.zero_le _) h.2
  | classSum fr ctx A z =>
    simp only [rcspTree, Node.child]
    exact ⟨h.1, h.2.1, h.2.2, hkW⟩
  | classProd fr ctx A z y =>
    simp only [rcspTree, Node.child]
    obtain ⟨hctx, -, hz, hy⟩ := h
    have hm := NodeBits_frame_misc G j fr ctx hctx.1
    refine ⟨hctx, (NodeBits_members_getD_le _ _ _ _).trans hm.2.1, ?_, ?_⟩
    · rw [NodeBits_listOf_length]; exact hm.2.1
    · exact NodeBits_listOf_le _ _ _ fun i =>
        NodeBits_mview_le _ _ _ _ _ _ _ _ (NodeBits_getL_le _ _ hz.2) hy
  | lineSum fr ctx a w =>
    simp only [rcspTree, Node.child]
    exact ⟨h.1, h.2.1, h.2.2, hkW⟩
  | lineProd fr ctx a w y =>
    simp only [rcspTree, Node.child]
    obtain ⟨hctx, -, hw, hy⟩ := h
    have hm := NodeBits_frame_misc G j fr ctx hctx.1
    refine NodeBits_vertex G j fr ctx _ _ hctx (NodeBits_members_getD_le _ _ _ _) ⟨?_, ?_⟩
    · rw [NodeBits_listOf_length]; exact hm.2.2.1
    · exact NodeBits_listOf_le _ _ _ fun i =>
        NodeBits_mview_le _ _ _ _ _ _ _ _ (NodeBits_getL_le _ _ hw.2) hy
  | rtSum G' c w =>
    simp only [rcspTree, Node.child, NodeBits_Inv]
    unfold Node.rtLeaf
    split_ifs <;> simp [Nat.one_le_two_pow]

private theorem NodeBits_reach (G : RCNF) (j : ℕ) (n : Node)
    (h : rcspTree.Reach (rootJ G j) n) : NodeBits_Inv G j n := by
  induction h with
  | refl =>
    refine ⟨⟨fun x hx => ?_, ?_⟩, rfl⟩
    · simp only [ksOf, List.mem_map, List.mem_reverse, List.mem_range] at hx
      obtain ⟨l, hl, rfl⟩ := hx
      exact ⟨by have := NodeBits_Kj l; omega, NodeBits_Kseq_mono (by omega)⟩
    · simpa [ksOf] using NodeBits_j_le j
  | step k _ hk hlt ih => exact NodeBits_step G j _ ih hk k hlt

/-! ### Sizes -/

private theorem NodeBits_size_inl {α β : Type} [HasSize α] [HasSize β] (a : α) :
    size (Sum.inl a : α ⊕ β) = size a + 1 := rfl
private theorem NodeBits_size_inr {α β : Type} [HasSize α] [HasSize β] (b : β) :
    size (Sum.inr b : α ⊕ β) = size b + 1 := rfl
private theorem NodeBits_size_prod {α β : Type} [HasSize α] [HasSize β] (p : α × β) :
    size p = size p.1 + size p.2 := rfl

private theorem NodeBits_size_nat (x W : ℕ) (h : x ≤ 2 ^ W) : size x ≤ W + 2 := by
  show x.size + 1 ≤ W + 2
  have : x.size ≤ W + 1 := Nat.size_le.2 (lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  omega

private theorem NodeBits_size_int (x : ℤ) (W : ℕ) (h : x.natAbs ≤ 2 ^ W) : size x ≤ W + 2 := by
  show x.natAbs.size + 1 ≤ W + 2
  have : x.natAbs.size ≤ W + 1 :=
    Nat.size_le.2 (lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  omega

private theorem NodeBits_size_list_le {α : Type} [HasSize α] (l : List α) (B L : ℕ)
    (hB : ∀ x ∈ l, size x ≤ B) (hL : l.length ≤ L) : size l ≤ L * (B + 1) + 1 := by
  rw [NodeBits_size_list]
  have := List.sum_le_length_nsmul (l.map fun x => size x + 1) (B + 1) (by
    intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; have := hB x hx; omega)
  simp only [List.length_map, smul_eq_mul] at this
  have : l.length * (B + 1) ≤ L * (B + 1) := Nat.mul_le_mul_right _ hL
  omega

private theorem NodeBits_size_view (W : ℕ) (z : List ℕ) (h : NodeBits_ViewOK W z) :
    size z ≤ W * (W + 3) + 1 :=
  NodeBits_size_list_le z (W + 2) W (fun x hx => NodeBits_size_nat x W (h.2 x hx)) h.1

private theorem NodeBits_size_unary (n : ℕ) : size (unary n) = 2 * n + 1 := by
  rw [NodeBits_size_list]
  simp [unary, show ∀ u : Unit, size u = 1 from fun _ => rfl]
  ring

private theorem NodeBits_size_frame (G : RCNF) (j : ℕ) (fr : Frame) (ctx : Ctx)
    (hctx : NodeBits_CtxOK G j (fr :: ctx)) :
    size fr.rep ≤ (NodeBits_W G j + 1) * (NodeBits_W G j * (NodeBits_W G j + 3) + 2) +
      4 * NodeBits_W G j + 10 := by
  set W := NodeBits_W G j
  have hfr := hctx.1
  obtain ⟨hK, hg, -, -⟩ := NodeBits_frame_misc G j fr ctx hfr
  have hKW : Kseq j ≤ W := (Nat.le_self_pow (by norm_num) _).trans (NodeBits_KW G j)
  have hpi : NodeBits_ViewOK W fr.pi := ⟨hg, hfr.2.2.2.2.2.1⟩
  have hkind := hfr.2.2.2.2.2.2.2
  cases fr with
  | gen G' K pi =>
    simp only [Frame.rep, NodeBits_size_inl, NodeBits_size_prod, NodeBits_size_unary]
    have h1 := NodeBits_size_view W _ hpi
    have h2 : size G' + 2 ≤ W := by rw [show G' = G from hkind]; exact NodeBits_SW G j
    have h3 : K ≤ W := le_trans hK hKW
    simp only [Frame.pi] at h1
    nlinarith
  | amp T s K pi =>
    obtain ⟨hs, fr', ctx', rfl, rfl, -, -⟩ := hkind
    simp only [Frame.rep, NodeBits_size_inr, NodeBits_size_prod, NodeBits_size_unary]
    have h1 := NodeBits_size_view W _ hpi
    simp only [Frame.pi] at h1
    have h3 : K ≤ W := le_trans hK hKW
    have h4 := NodeBits_size_nat s W hs
    have hK' := (NodeBits_frame_misc G j fr' ctx' hctx.2.1).1
    have hdQ := (NodeBits_frame_dQ G j fr' ctx' hctx.2.1).1
    have hQ := NodeBits_Q_le G j
    have hT : size (tableOf fr'.K fr'.d) ≤ W * (W * (W + 3) + 2) + 1 := by
      apply NodeBits_size_list_le
      · intro r hr
        unfold tableOf at hr
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hr
        apply NodeBits_size_view
        refine ⟨by simp; omega, ?_⟩
        intro x hx
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
        exact (hdQ a b).trans (Nat.pow_le_pow_right (by norm_num) hQ)
      · simp [tableOf]; omega
    nlinarith

private theorem NodeBits_size_ctx (G : RCNF) (j : ℕ) (ctx : Ctx) (hctx : NodeBits_CtxOK G j ctx) :
    size (ctx.map Frame.rep) ≤ NodeBits_W G j * ((NodeBits_W G j + 1) *
      (NodeBits_W G j * (NodeBits_W G j + 3) + 2) + 4 * NodeBits_W G j + 11) + 1 := by
  apply NodeBits_size_list_le
  · intro x hx
    obtain ⟨fr, hfr, rfl⟩ := List.mem_map.1 hx
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hfr
    have : NodeBits_CtxOK G j (fr :: l₂) := by
      clear hfr hx
      induction l₁ with
      | nil => exact hctx
      | cons a l ih => exact ih hctx.2
    exact NodeBits_size_frame G j fr l₂ this
  · cases ctx with
    | nil => simp
    | cons fr ctx =>
      have := hctx.1.2.1
      have := hctx.1.2.2.1
      have hKW : Kseq j ≤ NodeBits_W G j :=
        (Nat.le_self_pow (by norm_num) _).trans (NodeBits_KW G j)
      simp; omega

private theorem NodeBits_size_ks (j : ℕ) (W : ℕ) (hW : Kseq j ≤ W) (ks : List ℕ)
    (h : NodeBits_KsOK j ks) : size (ks.map unary) ≤ W * (2 * W + 2) + 1 := by
  apply NodeBits_size_list_le
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    rw [NodeBits_size_unary]
    have := (h.1 k hk).2; omega
  · simp; have := h.2; omega

set_option synthInstance.maxSize 2000 in
private theorem NodeBits_size_node (G : RCNF) (j : ℕ) (n : Node) (h : NodeBits_Inv G j n) :
    size n ≤ 100 * NodeBits_W G j ^ 4 := by
  set W := NodeBits_W G j with hWdef
  have hKW : Kseq j ≤ W := (Nat.le_self_pow (by norm_num) _).trans (NodeBits_KW G j)
  have hW1 : 1 ≤ W := le_trans (by have := NodeBits_Kj j; omega) hKW
  have p2 : W ≤ W ^ 2 := Nat.le_self_pow (by norm_num) _
  have p3 : W ^ 2 ≤ W ^ 3 := Nat.pow_le_pow_right hW1 (by norm_num)
  have p4 : W ^ 3 ≤ W ^ 4 := Nat.pow_le_pow_right hW1 (by norm_num)
  have hF : ∀ fr ctx, NodeBits_CtxOK G j (fr :: ctx) → size fr.rep ≤ 26 * W ^ 3 := by
    intro fr ctx hc
    have := NodeBits_size_frame G j fr ctx hc
    rw [← hWdef] at this
    have e : (W + 1) * (W * (W + 3) + 2) + 4 * W + 10 = W ^ 3 + 4 * W ^ 2 + 9 * W + 12 := by ring
    omega
  have hC : ∀ ctx, NodeBits_CtxOK G j ctx → size (ctx.map Frame.rep) ≤ 28 * W ^ 4 := by
    intro ctx hc
    have := NodeBits_size_ctx G j ctx hc
    rw [← hWdef] at this
    have e : W * ((W + 1) * (W * (W + 3) + 2) + 4 * W + 11) + 1 =
      W ^ 4 + 4 * W ^ 3 + 9 * W ^ 2 + 13 * W + 1 := by ring
    omega
  have hV : ∀ z, NodeBits_ViewOK W z → size z ≤ 4 * W ^ 2 + 1 := by
    intro z hz
    have := NodeBits_size_view W z hz
    have e : W * (W + 3) = W ^ 2 + 3 * W := by ring
    omega
  have hKs : ∀ ks, NodeBits_KsOK j ks → size (ks.map unary) ≤ 4 * W ^ 2 + 1 := by
    intro ks hks
    have := NodeBits_size_ks j W hKW ks hks
    have e : W * (2 * W + 2) = 2 * W ^ 2 + 2 * W := by ring
    omega
  have hN : ∀ x : ℕ, x ≤ 2 ^ W → size x ≤ W + 2 := fun x hx => NodeBits_size_nat x W hx
  have hN' : ∀ x : ℕ, x ≤ W → size x ≤ W + 2 := fun x hx =>
    hN x (hx.trans (NodeBits_le_two_pow W))
  show size n.rep ≤ _
  cases n with
  | leaf v =>
    simp only [Node.rep, NodeBits_size_inl]
    have := NodeBits_size_int v W h
    omega
  | root ks G' =>
    simp only [Node.rep, NodeBits_size_inl, NodeBits_size_inr, NodeBits_size_prod]
    obtain ⟨hks, rfl⟩ := h
    have := hKs ks hks
    have := NodeBits_SW G' j
    omega
  | znf ks ctx =>
    simp only [Node.rep, NodeBits_size_inl, NodeBits_size_inr, NodeBits_size_prod]
    have := hKs ks h.1
    have := hC ctx h.2
    omega
  | sigma ks s ctx =>
    simp only [Node.rep, NodeBits_size_inl, NodeBits_size_inr, NodeBits_size_prod]
    have := hKs ks h.1
    have := hC ctx h.2.1
    have := hN s h.2.2.1
    omega
  | bfProd y ctx =>
    simp only [Node.rep, NodeBits_size_inl, NodeBits_size_inr, NodeBits_size_prod]
    have := hC ctx h.1
    have := hN y h.2
    omega
  | classSum fr ctx A z =>
    simp only [Node.rep, NodeBits_size_inl, NodeBits_size_inr, NodeBits_size_prod]
    have := hF fr ctx h.1
    have := hC ctx h.1.2
    have := hN' A h.2.1
    have := hV z h.2.2
    omega
  | classProd fr ctx A z y =>
    simp only [Node.rep, NodeBits_size_inl, NodeBits_size_inr, NodeBits_size_prod]
    have := hF fr ctx h.1
    have := hC ctx h.1.2
    have := hN' A h.2.1
    have := hV z h.2.2.1
    have := hN y h.2.2.2
    omega
  | lineSum fr ctx a w =>
    simp only [Node.rep, NodeBits_size_inl, NodeBits_size_inr, NodeBits_size_prod]
    have := hF fr ctx h.1
    have := hC ctx h.1.2
    have := hN' a h.2.1
    have := hV w h.2.2
    omega
  | lineProd fr ctx a w y =>
    simp only [Node.rep, NodeBits_size_inl, NodeBits_size_inr, NodeBits_size_prod]
    have := hF fr ctx h.1
    have := hC ctx h.1.2
    have := hN' a h.2.1
    have := hV w h.2.2.1
    have := hN y h.2.2.2
    omega
  | rtSum G' c w =>
    simp only [Node.rep, NodeBits_size_inr, NodeBits_size_prod]
    obtain ⟨rfl, hc, hw⟩ := h
    have := NodeBits_SW G' j
    have := hN' c hc
    have := hV w hw
    omega

private theorem NodeBits_main (G : RCNF) (j : ℕ) (n : Node) (h : rcspTree.Reach (rootJ G j) n) :
    size n ≤ 100 * (Kseq j * (size G + 2)) ^ 80 ∧
      rcspTree.arity n ≤ 2 ^ ((Kseq j * (size G + 2)) ^ 20) := by
  have hI := NodeBits_reach G j n h
  have h1 := NodeBits_size_node G j n hI
  have h2 := NodeBits_arity G j n hI
  unfold NodeBits_W at h1 h2
  rw [← pow_mul] at h1
  exact ⟨h1, h2⟩

private theorem NodeBits_leafK (G : RCNF) :
    Kseq (jOf (totalLen G.scopes) (maxLen G.scopes)) ≤ 256 + size G := by
  have h1 := Kseq_jOf_le (totalLen G.scopes) (maxLen G.scopes)
  have h2 : totalLen G.scopes / maxLen G.scopes ≤ totalLen G.scopes := Nat.div_le_self _ _
  have h3 := totalLen_le_size G
  omega

private theorem NodeBits_leafX (G : RCNF) (T : ℕ) (hT : size G ≤ T) :
    Kseq (jOf (totalLen G.scopes) (maxLen G.scopes)) * (T + 2) ≤ 129 * (T + 2) ^ 2 := by
  have := NodeBits_leafK G
  have h : Kseq (jOf (totalLen G.scopes) (maxLen G.scopes)) ≤ 129 * (T + 2) := by omega
  calc _ ≤ 129 * (T + 2) * (T + 2) := Nat.mul_le_mul_right _ h
    _ = _ := by ring

/-- **Node sizes and arities at level `j`.** -/
theorem nodeBits : ∃ c d : ℕ, ∀ (G : RCNF) (j : ℕ) (n : Node), rcspTree.Reach (rootJ G j) n →
    size n ≤ c * (Kseq j * (size G + 2)) ^ d ∧
      rcspTree.arity n < 2 ^ (c * (Kseq j * (size G + 2)) ^ d) := by
  refine ⟨100, 80, fun G j n h => ?_⟩
  obtain ⟨h1, h2⟩ := NodeBits_main G j n h
  refine ⟨h1, lt_of_le_of_lt h2 (Nat.pow_lt_pow_right (by norm_num) ?_)⟩
  set X := Kseq j * (size G + 2)
  have hX : 1 ≤ X := Nat.mul_pos (by have := NodeBits_Kj j; omega) (by omega)
  have : X ^ 20 ≤ X ^ 80 := Nat.pow_le_pow_right hX (by norm_num)
  have : 1 ≤ X ^ 20 := Nat.one_le_pow _ _ hX
  omega

/-- **Node sizes and arities at the level of the leaf.** -/
theorem nodeBits_leafRoot : ∃ c d : ℕ, ∀ (G : RCNF) (n : Node), rcspTree.Reach (leafRoot G) n →
    size n ≤ c * (size G + 2) ^ d ∧ rcspTree.arity n < 2 ^ (c * (size G + 2) ^ d) := by
  obtain ⟨c, d, hcd⟩ := nodeBits
  refine ⟨c * 129 ^ d, 2 * d, fun G n h => ?_⟩
  obtain ⟨h1, h2⟩ := hcd G _ n h
  have hX := NodeBits_leafX G (size G) le_rfl
  have hle : c * (Kseq (jOf (totalLen G.scopes) (maxLen G.scopes)) * (size G + 2)) ^ d ≤
      c * 129 ^ d * (size G + 2) ^ (2 * d) := by
    calc _ ≤ c * (129 * (size G + 2) ^ 2) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX d)
      _ = _ := by rw [mul_pow, ← pow_mul]; ring
  exact ⟨h1.trans hle, lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) hle)⟩

private theorem NodeBits_arith2 (j X Y m a : ℕ) (hY1 : 1 ≤ Y) (hjY : j ≤ Y) (hXY : X ≤ Y)
    (hm : m ≤ Y) (ha : a ≤ X ^ 20 + 3) :
    (7 * j + 9 + 2) * (100 * X ^ 80 + 2 * a + 2 * m + 2) ≤ 2200 * Y ^ 81 := by
  have p1 : Y ≤ Y ^ 80 := Nat.le_self_pow (by norm_num) _
  have p20 : X ^ 20 ≤ Y ^ 80 :=
    (Nat.pow_le_pow_left hXY 20).trans (Nat.pow_le_pow_right hY1 (by norm_num))
  have p80 : X ^ 80 ≤ Y ^ 80 := Nat.pow_le_pow_left hXY 80
  have p0 : 1 ≤ Y ^ 80 := Nat.one_le_pow _ _ hY1
  calc (7 * j + 9 + 2) * (100 * X ^ 80 + 2 * a + 2 * m + 2)
      ≤ (18 * Y) * (120 * Y ^ 80) := by
        apply Nat.mul_le_mul
        · omega
        · omega
    _ = 2160 * (Y ^ 80 * Y) := by ring
    _ = 2160 * Y ^ 81 := by rw [← pow_succ]
    _ ≤ _ := by omega

private theorem NodeBits_evalM (G : RCNF) (j M i : ℕ) (hM : 0 < M) :
    size ((rcspTree.evalM).step^[i] ((rcspTree.evalM).init (M, rootJ G j))) ≤
      2200 * (Kseq j * (size G + size M + 2)) ^ 81 := by
  have h := rcspTree.evalM_size_le M hM (rootJ G j) (fun m _ => heightOK_all m)
    (100 * (Kseq j * (size G + 2)) ^ 80) (2 ^ ((Kseq j * (size G + 2)) ^ 20))
    (fun m hm => (NodeBits_main G j m hm).1) (fun m hm => (NodeBits_main G j m hm).2) i
  rw [height_rootJ] at h
  refine h.trans (NodeBits_arith2 _ _ _ _ _ ?_ ?_ ?_ ?_ ?_)
  · exact Nat.mul_pos (by have := NodeBits_Kj j; omega) (by omega)
  · have := NodeBits_j_le j
    have : Kseq j ≤ Kseq j * (size G + size M + 2) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · exact Nat.mul_le_mul_left _ (by omega)
  · have : size G + size M + 2 ≤ Kseq j * (size G + size M + 2) :=
      Nat.le_mul_of_pos_left _ (by have := NodeBits_Kj j; omega)
    omega
  · refine NodeBits_size_nat _ ((Kseq j * (size G + 2)) ^ 20 + 1) ?_
    have : 1 ≤ 2 ^ ((Kseq j * (size G + 2)) ^ 20) := Nat.one_le_two_pow
    have h2 := pow_succ 2 ((Kseq j * (size G + 2)) ^ 20)
    omega

/-- **States of the evaluator at level `j`.** -/
theorem evalM_size_rootJ : ∃ c d : ℕ, ∀ (G : RCNF) (j M i : ℕ), 0 < M →
    size ((rcspTree.evalM).step^[i] ((rcspTree.evalM).init (M, rootJ G j))) ≤
      c * (Kseq j * (size G + size M + 2)) ^ d := by
  exact ⟨2200, 81, fun G j M i hM => NodeBits_evalM G j M i hM⟩

/-- **States of the evaluator at the level of the leaf.** -/
theorem evalM_size_leafRoot : ∃ c d : ℕ, ∀ (G : RCNF) (M i : ℕ), 0 < M →
    size ((rcspTree.evalM).step^[i] ((rcspTree.evalM).init (M, leafRoot G))) ≤
      c * (size G + size M + 2) ^ d := by
  refine ⟨2200 * 129 ^ 81, 162, fun G M i hM => ?_⟩
  refine (NodeBits_evalM G _ M i hM).trans ?_
  have hX := NodeBits_leafX G (size G + size M) (by omega)
  calc 2200 * (Kseq (jOf (totalLen G.scopes) (maxLen G.scopes)) * (size G + size M + 2)) ^ 81
      ≤ 2200 * (129 * (size G + size M + 2) ^ 2) ^ 81 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX _)
    _ = _ := by rw [mul_pow, ← pow_mul, ← mul_assoc]

end RingCSP.Alg
