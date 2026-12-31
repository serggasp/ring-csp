/-
`enc:count` corrected (Paper II, Appendix A, Part F): the bijection between the assignments
extending allowed fields and the consistent bit maps, under `lo ≤ n0^C` (`count_fixed`), and the
values of an extending assignment (`count_values`). Together: `encCountM_of_lo : PF.EncCountM`.
The earlier statement without `lo ≤ n0^C` is false (`Enc7Count.lean`, `encCountOld_false`).
-/
import PaperII.Proofs.Enc7Count
import PaperII.Proofs.Enc6Keys
import PaperII.Proofs.Enc6FirstDiff
import PaperII.Proofs.Enc7Varpi

namespace PaperII.Batch7.Proofs.Count

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF

open Classical

noncomputable section

/-! ### Numbers from bits -/

/-- The number with bits `b 0, …, b (m-1)`. -/
def numOf : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | m + 1, b => Nat.bit (b 0) (numOf m fun p => b (p + 1))

lemma testBit_numOf (m : ℕ) : ∀ (b : ℕ → Bool) (p : ℕ),
    Nat.testBit (numOf m b) p = (decide (p < m) && b p) := by
  induction m with
  | zero => intro b p; simp [numOf]
  | succ m ih =>
    intro b p
    cases p with
    | zero => simp [numOf, Nat.testBit_bit_zero]
    | succ p => rw [numOf, Nat.testBit_bit_succ, ih]; simp

lemma numOf_lt (m : ℕ) (b : ℕ → Bool) : numOf m b < 2 ^ m :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by
    rw [testBit_numOf]; simp [show ¬ i < m by omega]

variable {x : RedInput} {C : ℕ}

lemma fd_symm (q q' : ℕ) : firstDiff x C q q' = firstDiff x C q' q := by
  unfold firstDiff; congr 1; funext j; exact bne_comm

/-! ### The key vector of a bit map -/

/-- The keys read off a bit map at the anchors. -/
def Kof (χ : Fin (D x C) → Fin (nV x) → Bool) (v : Fin (n x)) : ℕ :=
  numOf (D x C) fun p => if h : p < D x C then χ ⟨D x C - 1 - p, by omega⟩ (anchor x v) else false

lemma Kof_lt (χ : Fin (D x C) → Fin (nV x) → Bool) (v : Fin (n x)) : Kof χ v < 2 ^ D x C :=
  numOf_lt _ _

lemma dig_Kof (χ : Fin (D x C) → Fin (nV x) → Bool) (v : Fin (n x)) (j : Fin (D x C)) :
    dig x C (Kof χ v) (dn j) = χ j (anchor x v) := by
  unfold dig NF.digit Kof
  rw [testBit_numOf]
  have := j.2
  unfold dn
  simp only [show D x C - (j + 1) < D x C by omega, decide_true, Bool.true_and, dite_true]
  congr 2
  omega

lemma dig_Kof' (χ : Fin (D x C) → Fin (nV x) → Bool) (v : Fin (n x)) (m : ℕ) (h1 : 1 ≤ m)
    (h2 : m ≤ D x C) : dig x C (Kof χ v) m = χ ⟨m - 1, by omega⟩ (anchor x v) := by
  have := dig_Kof χ v ⟨m - 1, by omega⟩
  rwa [show dn (⟨m - 1, by omega⟩ : Fin (D x C)) = m by unfold dn; simp; omega] at this

lemma reach_anchor (y : Fin (nV x)) : (gr x (copyEdges x)).Reachable (anchor x (task x y)) y := by
  suffices H : ∀ m, ∀ y : Fin (nV x), (y : ℕ) = m →
      (gr x (copyEdges x)).Reachable (anchor x (task x y)) y from H _ y rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
    intro y hym
    by_cases hy : (y : ℕ) < n x
    · rw [task_lt x y hy]
      have : anchor x ⟨y, hy⟩ = y := by ext; rfl
      rw [this]
    · have he : (y : ℕ) - n x < 2 * nI x := by have := y.2; have := nV_eq x; omega
      have hM : (y : ℕ) - n x < M1 x := by have := M1_eq x; omega
      have hc : (⟨y - n x, hM⟩ : Fin (M1 x)) ∈ copyEdges x := by
        simp [copyEdges, IsCopy, he]
      have hadj := adj_ends hc
      rw [ends_copy x _ he] at hadj
      have hyy : (⟨n x + (y - n x), by have := nV_eq x; omega⟩ : Fin (nV x)) = y := by
        ext; simp; omega
      simp only at hadj
      rw [hyy] at hadj
      have hp := pred_spec x y (by omega)
      have ih := ihm (pred x y) (by rw [← hym]; exact hp.1) (pred x y) rfl
      rw [hp.2] at ih
      exact ih.trans hadj.reachable

variable (𝔣 : Fields x C)

lemma copy_sub_gt (m : ℕ) (hm : m ≤ D x C) : copyEdges x ⊆ gt 𝔣 Finset.univ m := by
  intro e he
  simp only [copyEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
  simp only [gt, Finset.mem_filter, Finset.mem_univ, true_and]
  have := (weight_copy 𝔣 e).2 he
  omega

lemma chi_anchor {χ : Fin (D x C) → Fin (nV x) → Bool} (hχ : Cons 𝔣 χ) (j : Fin (D x C))
    (y : Fin (nV x)) : χ j y = χ j (anchor x (task x y)) :=
  ((hχ j).1 _ _ (reach_mono (copy_sub_gt 𝔣 (dn j) (dn_le j)) (reach_anchor y))).symm

lemma chiOf_Kof {χ : Fin (D x C) → Fin (nV x) → Bool} (hχ : Cons 𝔣 χ) : chiOf (Kof χ) = χ := by
  funext j y
  unfold chiOf
  rw [dig_Kof, ← chi_anchor 𝔣 hχ]

lemma pins_port (i : Fin (nI x)) (s : Bool) :
    pins 𝔣 (port x i s) = {(dn (𝔣.j i), if s then !𝔣.b i else 𝔣.b i)} := by
  unfold pins
  have hge : ¬ ((port x i s : Fin (nV x)) : ℕ) < n x := by simp only [port]; split <;> omega
  rw [dif_neg hge]
  have h1 : (((port x i s : Fin (nV x)) : ℕ) - n x) / 2 = i := by
    simp only [port]; split <;> omega
  have h2 : ((((port x i s : Fin (nV x)) : ℕ) - n x) % 2 = 0) ↔ s = false := by
    simp only [port]; cases s <;> simp <;> omega
  have hi : (⟨(((port x i s : Fin (nV x)) : ℕ) - n x) / 2, by have := i.2; omega⟩ : Fin (nI x)) = i :=
    Fin.ext h1
  simp only [hi]
  cases s <;> simp [h2]

lemma anchor_lt (v : Fin (n x)) : ((anchor x v : Fin (nV x)) : ℕ) < n x := v.2

lemma pins_anchor (v : Fin (n x)) :
    pins 𝔣 (anchor x v) =
      ((Finset.Icc 1 (D x C)).filter (· < (𝔣.bdm v).elim (D x C + 1) dn)).image
          (fun i => (i, dig x C (α x v) i)) ∪
        ((𝔣.bdm v).elim ∅ fun j => {(dn j, true)}) ∪
        ((Finset.Icc 1 (D x C)).filter (· < (𝔣.bdp v).elim (D x C + 1) dn)).image
          (fun i => (i, dig x C (ω x v) i)) ∪
        ((𝔣.bdp v).elim ∅ fun j => {(dn j, false)}) ∪
        ((Finset.Icc (NF.Dval x C + 1) (D x C)).image fun i => (i, dig x C (ι x v) i)) := by
  unfold pins
  rw [dif_pos (anchor_lt v)]
  rfl


/-- The item edge of an item. -/
def itemEdge (i : Fin (nI x)) : Fin (M1 x) := ⟨2 * nI x + i, by have := i.2; have := M1_eq x; omega⟩

lemma itemEdge_props (i : Fin (nI x)) :
    ends x (itemEdge i) = (port x i false, port x i true) ∧ weight 𝔣 (itemEdge i) = dn (𝔣.j i) := by
  have h1 : 2 * nI x ≤ (itemEdge i : ℕ) := by simp [itemEdge]
  have h2 : (itemEdge i : ℕ) < 3 * nI x := by simp [itemEdge]; omega
  have hi : itemOf x (itemEdge i) ⟨h1, h2⟩ = i := by ext; simp [itemOf, itemEdge]
  rw [ends_item' _ h1 h2, weight_item 𝔣 _ h1 h2, hi]
  exact ⟨rfl, rfl⟩

lemma kext_Kof {χ : Fin (D x C) → Fin (nV x) → Bool} (hA : 𝔣.Allowed) (hχ : Cons 𝔣 χ) :
    KExt 𝔣 (Kof χ) := by
  have hpin : ∀ (j : Fin (D x C)) (y : Fin (nV x)) (b : Bool), (dn j, b) ∈ pins 𝔣 y → χ j y = b :=
    fun j y b h => (hχ j).2 y b h
  refine ⟨fun i => ?_, fun v => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨he, hw⟩ := itemEdge_props 𝔣 i
    have t1 := task_port (x := x) i false
    have t2 := task_port (x := x) i true
    simp only [Bool.false_eq_true, if_false, if_true] at t1 t2
    have d1 : dig x C (Kof χ ((items x).get i).1) (dn (𝔣.j i)) = 𝔣.b i := by
      rw [dig_Kof, ← t1, ← chi_anchor 𝔣 hχ]
      exact hpin _ _ _ (by rw [pins_port]; simp)
    have d2 : dig x C (Kof χ ((items x).get i).2) (dn (𝔣.j i)) = !𝔣.b i := by
      rw [dig_Kof, ← t2, ← chi_anchor 𝔣 hχ]
      exact hpin _ _ _ (by rw [pins_port]; simp)
    refine ⟨fd_some.2 ⟨⟨dn_pos _, dn_le _⟩, by rw [d1, d2]; cases 𝔣.b i <;> simp, ?_⟩, d1⟩
    intro m' h1 h2
    have hD : m' ≤ D x C := by have := dn_le (𝔣.j i); omega
    rw [dig_Kof' χ _ m' h1 hD, dig_Kof' χ _ m' h1 hD, ← t1, ← t2, ← chi_anchor 𝔣 hχ,
      ← chi_anchor 𝔣 hχ]
    have hmem : itemEdge i ∈ gt 𝔣 Finset.univ (dn (⟨m' - 1, by omega⟩ : Fin (D x C))) := by
      simp only [gt, Finset.mem_filter, Finset.mem_univ, true_and, hw]
      unfold dn at h2 ⊢; simp only; omega
    have := adj_ends hmem
    rw [he] at this
    exact (hχ _).1 _ _ this.reachable
  · cases hb : 𝔣.bdm v with
    | none =>
      simp only [Option.map_none]
      rw [fd_none]
      intro m h1 h2
      rw [dig_Kof' χ v m h1 h2]
      symm
      apply hpin ⟨m - 1, by omega⟩ _ _
      rw [show dn (⟨m - 1, by omega⟩ : Fin (D x C)) = m by unfold dn; simp; omega, pins_anchor, hb]
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image.2 ⟨m, Finset.mem_filter.2
          ⟨Finset.mem_Icc.2 ⟨h1, h2⟩, by simp only [Option.elim_none]; omega⟩, rfl⟩))))
    | some j0 =>
      simp only [Option.map_some]
      have k1 : dig x C (Kof χ v) (dn j0) = true := by
        rw [dig_Kof]
        apply hpin
        rw [pins_anchor, hb]; simp
      refine fd_some.2 ⟨⟨dn_pos _, dn_le _⟩, by rw [k1, (hA v).1 j0 hb]; simp, ?_⟩
      intro m h1 h2
      have hD : m ≤ D x C := by have := dn_le j0; omega
      rw [dig_Kof' χ v m h1 hD]
      symm
      apply hpin ⟨m - 1, by omega⟩ _ _
      rw [show dn (⟨m - 1, by omega⟩ : Fin (D x C)) = m by unfold dn; simp; omega, pins_anchor, hb]
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image.2 ⟨m, Finset.mem_filter.2
          ⟨Finset.mem_Icc.2 ⟨h1, hD⟩, by simp only [Option.elim_some]; omega⟩, rfl⟩))))
  · cases hb : 𝔣.bdp v with
    | none =>
      simp only [Option.map_none]
      rw [fd_none]
      intro m h1 h2
      rw [dig_Kof' χ v m h1 h2]
      symm
      apply hpin ⟨m - 1, by omega⟩ _ _
      rw [show dn (⟨m - 1, by omega⟩ : Fin (D x C)) = m by unfold dn; simp; omega, pins_anchor, hb]
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨m, Finset.mem_filter.2
          ⟨Finset.mem_Icc.2 ⟨h1, h2⟩, by simp only [Option.elim_none]; omega⟩, rfl⟩)))
    | some j0 =>
      simp only [Option.map_some]
      have k1 : dig x C (Kof χ v) (dn j0) = false := by
        rw [dig_Kof]
        apply hpin
        rw [pins_anchor, hb]; simp
      refine fd_some.2 ⟨⟨dn_pos _, dn_le _⟩, by rw [k1, (hA v).2 j0 hb]; simp, ?_⟩
      intro m h1 h2
      have hD : m ≤ D x C := by have := dn_le j0; omega
      rw [dig_Kof' χ v m h1 hD]
      symm
      apply hpin ⟨m - 1, by omega⟩ _ _
      rw [show dn (⟨m - 1, by omega⟩ : Fin (D x C)) = m by unfold dn; simp; omega, pins_anchor, hb]
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨m, Finset.mem_filter.2
          ⟨Finset.mem_Icc.2 ⟨h1, hD⟩, by simp only [Option.elim_some]; omega⟩, rfl⟩)))
  · intro m h1 h2
    have h1' : 1 ≤ m := by omega
    rw [dig_Kof' χ v m h1' h2]
    apply hpin ⟨m - 1, by omega⟩ _ _
    rw [show dn (⟨m - 1, by omega⟩ : Fin (D x C)) = m by unfold dn; simp; omega, pins_anchor]
    exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨m, Finset.mem_Icc.2 ⟨h1, h2⟩, rfl⟩)


/-! ### Bounds and the assignment of a key vector -/

omit 𝔣 in
lemma D_eq : D x C = NF.Dval x C + Di x := rfl

omit 𝔣 in
lemma pow_lt_Dval : x.I0.n0 ^ C < 2 ^ NF.Dval x C :=
  Nat.lt_of_succ_le (Nat.le_pow_clog (by norm_num) _)

omit 𝔣 in
lemma ι_lt_Di (v : Fin (n x)) : ι x v < 2 ^ Di x := (tieRank_spec x).2.1 v

omit 𝔣 in
lemma key_bound (q : ℕ) (hq : q ≤ x.I0.n0 ^ C) (v : Fin (n x)) :
    q * 2 ^ Di x + ι x v < 2 ^ D x C := by
  have h1 := ι_lt_Di (x := x) v
  have h2 : q + 1 ≤ 2 ^ NF.Dval x C := by have := pow_lt_Dval (x := x) (C := C); omega
  rw [D_eq, pow_add]
  calc q * 2 ^ Di x + ι x v < (q + 1) * 2 ^ Di x := by rw [add_mul, one_mul]; omega
    _ ≤ 2 ^ NF.Dval x C * 2 ^ Di x := Nat.mul_le_mul_right _ h2

omit 𝔣 in
lemma hi1_le {B : ℕ} (h : x.Hyp B C) (v : Fin (n x)) : NF.hi1 x v ≤ x.I0.n0 ^ C := by
  unfold NF.hi1; split_ifs
  · exact h.1.1 _
  · exact Nat.zero_le _
  · exact h.1.1 _

omit 𝔣 in
lemma lo1_le (hlo : ∀ u, x.I0.lo u ≤ x.I0.n0 ^ C) (v : Fin (n x)) : NF.lo1 x v ≤ x.I0.n0 ^ C := by
  unfold NF.lo1; split_ifs
  · exact hlo _
  · exact Nat.zero_le _
  · exact hlo _

lemma le_of_kext {B : ℕ} (hH : x.Hyp B C) (hlo : ∀ u, x.I0.lo u ≤ x.I0.n0 ^ C) (hA : 𝔣.Allowed)
    {K : Fin (n x) → ℕ} (hK : KExt 𝔣 K) (hKlt : ∀ v, K v < 2 ^ D x C) (v : Fin (n x)) :
    α x v ≤ K v ∧ K v ≤ ω x v := by
  have ha : α x v < 2 ^ D x C := key_bound _ (lo1_le hlo v) v
  have hw : ω x v < 2 ^ D x C := key_bound _ (hi1_le hH v) v
  obtain ⟨h1, h2, -⟩ := hK.2 v
  constructor
  · cases hb : 𝔣.bdm v with
    | none => rw [hb, Option.map_none, fd_none_eq ha (hKlt v)] at h1; exact h1.le
    | some j0 =>
      rw [hb, Option.map_some] at h1
      exact (lt_of_fd ha (hKlt v) h1 ((hA v).1 j0 hb)).le
  · cases hb : 𝔣.bdp v with
    | none => rw [hb, Option.map_none, fd_none_eq hw (hKlt v)] at h2; exact h2.symm.le
    | some j0 =>
      rw [hb, Option.map_some] at h2
      have hne := (fd_some.1 h2).2.1
      have k : dig x C (K v) (dn j0) = false := by
        have := dig_ne_flip hne ((hA v).2 j0 hb); simpa using this
      rw [fd_symm] at h2
      exact (lt_of_fd (hKlt v) hw h2 k).le

omit 𝔣 in
lemma mod_of_tie {K : ℕ} (v : Fin (n x))
    (h : ∀ i, NF.Dval x C + 1 ≤ i → i ≤ D x C → dig x C K i = dig x C (ι x v) i) :
    K % 2 ^ Di x = ι x v := by
  apply Nat.eq_of_testBit_eq
  intro p
  rw [Nat.testBit_mod_two_pow]
  by_cases hp : p < Di x
  · have := h (D x C - p) (by rw [D_eq]; omega) (by omega)
    unfold dig NF.digit at this
    rw [show D x C - (D x C - p) = p by rw [D_eq]; omega] at this
    simp [hp, this]
  · simp only [hp, decide_false, Bool.false_and]
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (ι_lt_Di v)
      (Nat.pow_le_pow_right (by norm_num) (by omega)))).symm

/-- The assignments of `𝓘_1`, typed on the tasks. -/
def asg (x : RedInput) : Finset (Fin (n x) → ℤ) :=
  Fintype.piFinset fun v => Finset.Icc (NF.lo1 x v : ℤ) (NF.hi1 x v)

omit 𝔣 in
lemma asg_eq : (NF.I1 x).assignments = asg x := rfl

omit 𝔣 in
lemma mem_asg {a : Fin (n x) → ℤ} : a ∈ asg x ↔ ∀ v, (NF.lo1 x v : ℤ) ≤ a v ∧ a v ≤ NF.hi1 x v := by
  unfold asg; rw [Fintype.mem_piFinset]; simp only [Finset.mem_Icc]

/-- The assignment of a key vector. -/
def aOf (K : Fin (n x) → ℕ) : Fin (n x) → ℤ := fun v => ((K v / 2 ^ Di x : ℕ) : ℤ)

omit 𝔣 in
lemma key_aOf {K : Fin (n x) → ℕ} (hmod : ∀ v, K v % 2 ^ Di x = ι x v) :
    κ x (aOf K) = K := by
  funext v
  unfold κ NF.key aOf
  rw [Int.toNat_natCast, ← hmod v]
  exact Nat.div_add_mod' _ _

omit 𝔣 in
lemma aOf_mem {K : Fin (n x) → ℕ} (hmod : ∀ v, K v % 2 ^ Di x = ι x v)
    (hle : ∀ v, α x v ≤ K v ∧ K v ≤ ω x v) : aOf K ∈ asg x := by
  rw [mem_asg]
  intro v
  have hpos : 0 < 2 ^ Di x := by positivity
  have e : K v = K v / 2 ^ Di x * 2 ^ Di x + ι x v := by rw [← hmod v]; exact (Nat.div_add_mod' _ _).symm
  obtain ⟨h1, h2⟩ := hle v
  unfold α at h1; unfold ω at h2
  rw [e] at h1 h2
  have l1 : NF.lo1 x v ≤ K v / 2 ^ Di x := Nat.le_of_mul_le_mul_right (by omega) hpos
  have l2 : K v / 2 ^ Di x ≤ NF.hi1 x v := Nat.le_of_mul_le_mul_right (by omega) hpos
  simp only [aOf]
  exact ⟨by exact_mod_cast l1, by exact_mod_cast l2⟩

omit 𝔣 in
lemma tie_key (a : Fin (n x) → ℤ) (v : Fin (n x)) (i : ℕ) (h1 : NF.Dval x C + 1 ≤ i)
    (h2 : i ≤ D x C) : dig x C (κ x a v) i = dig x C (ι x v) i := by
  unfold dig NF.digit κ NF.key
  rw [mul_comm, Nat.testBit_two_pow_mul_add _ (ι_lt_Di v)]
  rw [if_pos (by rw [D_eq] at h2 ⊢; omega)]

lemma kext_of_extends (a : Fin (n x) → ℤ) (h : Extends 𝔣 a) : KExt 𝔣 (κ x a) :=
  ⟨h.1, fun v => ⟨(h.2 v).2.2.1, (h.2 v).2.2.2, tie_key a v⟩⟩

omit 𝔣 in
lemma assign_nonneg' {a : Fin (n x) → ℤ} (ha : a ∈ asg x) (v : Fin (n x)) : 0 ≤ a v :=
  le_trans (by positivity) ((mem_asg.1 ha) v).1

/-- The bijection: assignments extending `𝔣` and consistent bit maps. -/
lemma card_extends {B : ℕ} (hH : x.Hyp B C) (hlo : ∀ u, x.I0.lo u ≤ x.I0.n0 ^ C)
    (hA : 𝔣.Allowed) :
    ((NF.I1 x).assignments.filter (Extends 𝔣)).card = Fintype.card {χ // Cons 𝔣 χ} := by
  show ((asg x).filter (Extends 𝔣)).card = _
  rw [Fintype.card_subtype]
  apply Finset.card_bij (fun a _ => chiOf (κ x a))
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact fun j => chi_good 𝔣 hA (kext_of_extends 𝔣 a ha.2) j
  · intro a1 ha1 a2 ha2 heq
    simp only [Finset.mem_filter] at ha1 ha2
    funext v
    have hlt : ∀ a, a ∈ asg x → Extends 𝔣 a → κ x a v < 2 ^ D x C := by
      intro a _ he
      exact lt_of_le_of_lt (he.2 v).2.1 (key_bound _ (hi1_le hH v) v)
    have hk : κ x a1 v = κ x a2 v := by
      apply eq_of_digits (hlt a1 ha1.1 ha1.2) (hlt a2 ha2.1 ha2.2)
      intro m h1 h2
      have := congrFun (congrFun heq ⟨m - 1, by omega⟩) (anchor x v)
      unfold chiOf at this
      rw [task_anchor] at this
      rwa [show dn (⟨m - 1, by omega⟩ : Fin (D x C)) = m by unfold dn; simp; omega] at this
    unfold κ NF.key at hk
    have hpos : 0 < 2 ^ Di x := by positivity
    have e1 : (a1 v).toNat = (a2 v).toNat := by
      exact Nat.eq_of_mul_eq_mul_right hpos (Nat.add_right_cancel hk)
    have n1 := assign_nonneg' ha1.1 v
    have n2 := assign_nonneg' ha2.1 v
    omega
  · intro χ hχ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hχ
    have hK := kext_Kof 𝔣 hA hχ
    have hmod : ∀ v, Kof χ v % 2 ^ Di x = ι x v := fun v => mod_of_tie v (hK.2 v).2.2
    have hle := le_of_kext 𝔣 hH hlo hA hK (Kof_lt χ)
    have hk := key_aOf hmod
    refine ⟨aOf (Kof χ), ?_, ?_⟩
    · simp only [Finset.mem_filter]
      refine ⟨aOf_mem hmod hle, ?_⟩
      unfold Extends
      rw [hk]
      exact ⟨hK.1, fun v => ⟨(hle v).1, (hle v).2, (hK.2 v).1, (hK.2 v).2.1⟩⟩
    · rw [hk, chiOf_Kof 𝔣 hχ]

/-- **The count of `enc:count`, corrected**: with every lower end `lo ≤ n0^C` (the paper's
"domains in `{0, …, n0^C}`"). -/
theorem count_fixed {B : ℕ} (hH : x.Hyp B C) (hlo : ∀ u, x.I0.lo u ≤ x.I0.n0 ^ C)
    (hA : 𝔣.Allowed) :
    ((NF.I1 x).assignments.filter (Extends 𝔣)).card =
      if PinCons 𝔣 (Tstar 𝔣) then 2 ^ Fcount 𝔣 (Tstar 𝔣) else 0 := by
  rw [card_extends 𝔣 hH hlo hA, card_cons]


/-! ### Values of an extending assignment -/

omit 𝔣 in
lemma items_test (t : Fin (r' x)) :
    (items x).get (itemOfTest x t) = (((tests x).get t).1, ((tests x).get t).2.1) := by
  have H : ∀ (L : List (Fin (n x) × Fin (n x)))
      (hL : L = arcs x ++ (tests x).map fun t => (t.1, t.2.1)) (h : m1 x + t < L.length),
      L[m1 x + t] = (((tests x).get t).1, ((tests x).get t).2.1) := by
    intro L hL h
    subst hL
    rw [List.getElem_append_right (by simp [m1])]
    simp [m1]
  exact H (items x) rfl _

omit 𝔣 in
lemma items_arc (i : Fin (nI x)) (h : (i : ℕ) < m1 x) :
    (items x).get i = (arcs x).get ⟨i, h⟩ := by
  have H : ∀ (L : List (Fin (n x) × Fin (n x)))
      (hL : L = arcs x ++ (tests x).map fun t => (t.1, t.2.1)) (h' : (i : ℕ) < L.length),
      L[(i : ℕ)] = (arcs x)[(i : ℕ)] := by
    intro L hL h'
    subst hL
    rw [List.getElem_append_left h]
  exact H (items x) rfl _

lemma rel_item {B : ℕ} (hH : x.Hyp B C) {a : Fin (n x) → ℤ} (ha : a ∈ asg x) (he : Extends 𝔣 a)
    (i : Fin (nI x)) : relOf (a ((items x).get i).1) (a ((items x).get i).2) = oc 𝔣 i := by
  have hf := FirstDiffProof.nfFirstDiffM x B C hH (ι x) (tieRank_spec x) a ha _ _ (item_ne x i)
  obtain ⟨-, -, h3⟩ := hf
  obtain ⟨hfd, hb⟩ := he.1 i
  obtain ⟨⟨r1, r2⟩, hne, hbef⟩ := fd_some.1 hfd
  have := h3 (dn (𝔣.j i)) (Finset.mem_Icc.2 ⟨r1, r2⟩) hne
    (fun j' hj' hlt => hbef j' (Finset.mem_Icc.1 hj').1 hlt)
  obtain ⟨-, hlo, hhi⟩ := this
  have hb' : NF.digit (NF.D x C) (NF.key x (ι x) a ((items x).get i).1) (dn (𝔣.j i)) = 𝔣.b i := hb
  unfold oc relOf
  by_cases hD : NF.Dval x C < dn (𝔣.j i)
  · have e := hhi hD
    rw [if_pos hD, if_neg (by omega), if_pos e]
  · obtain ⟨hne', hlt⟩ := hlo (by omega)
    simp only [hD, if_false]
    rw [hb'] at hlt
    cases hbi : 𝔣.b i
    · rw [hbi] at hlt; rw [if_pos (hlt.2 rfl)]; simp
    · rw [hbi] at hlt
      have : ¬ a ((items x).get i).1 < a ((items x).get i).2 := fun h => by simpa using hlt.1 h
      rw [if_neg this, if_neg hne']; simp

omit 𝔣 in
lemma scopeBox_mem {a : Fin (n x) → ℤ} (ha : a ∈ asg x) (s : Finset (Fin (n x))) :
    (fun y : s => a y) ∈ scopeBox s (NF.lo1 x) (NF.hi1 x) := by
  unfold scopeBox
  rw [Fintype.mem_piFinset]
  intro y
  exact Finset.mem_Icc.2 ((mem_asg.1 ha) y)

lemma wcons_eq {B : ℕ} (hH : x.Hyp B C) (hD : NF.Defined x) {a : Fin (n x) → ℤ} (ha : a ∈ asg x)
    (he : Extends 𝔣 a) : wcons x a = varpi 𝔣 := by
  unfold wcons varpi
  rw [← Fin.prod_univ_fun_getElem]
  apply Finset.prod_congr rfl
  intro c _
  unfold varpiC varpiRel
  have hex : ∃ bb ∈ scopeBox ((cons1 x).get c).scope (NF.lo1 x) (NF.hi1 x),
      ∀ t ∈ testsOfCon (x := x) c, ∀ (h1 : ((tests x).get t).1 ∈ ((cons1 x).get c).scope)
        (h2 : ((tests x).get t).2.1 ∈ ((cons1 x).get c).scope),
        relOf (bb ⟨_, h1⟩) (bb ⟨_, h2⟩) = oc 𝔣 (itemOfTest x t) := by
    refine ⟨fun y => a y, scopeBox_mem ha _, fun t _ h1 h2 => ?_⟩
    have := rel_item 𝔣 hH ha he (itemOfTest x t)
    rw [items_test] at this
    exact this
  rw [dif_pos hex]
  obtain ⟨hm, hrel⟩ := hex.choose_spec
  apply varpiWellDefinedM x hD c (fun t => oc 𝔣 (itemOfTest x t)) _ (scopeBox_mem ha _) _ hm
  intro t ht h1 h2
  refine ⟨?_, hrel t ht h1 h2⟩
  have := rel_item 𝔣 hH ha he (itemOfTest x t)
  rw [items_test] at this
  exact this

omit 𝔣 in
lemma tests_get_U (i : Fin (k x)) (h : (tests x).length - k x + i < (tests x).length) :
    (tests x).get ⟨(tests x).length - k x + i, h⟩ = (NF.bot x, uT x i, Sum.inr i) := by
  simp only [List.get_eq_getElem]
  unfold tests
  have hl := List.length_append (as := (List.finRange (nc x)).flatMap (fun c =>
    (((cons1 x).get c).scope ×ˢ ((cons1 x).get c).scope |>.filter fun p =>
      p.1 ≠ p.2 ∧ ι x p.1 < ι x p.2).toList.map fun p => (p.1, p.2, (Sum.inl c : Dest x))))
    (bs := List.ofFn fun i : Fin (k x) => (NF.bot x, uT x i, (Sum.inr i : Dest x)))
  simp only [List.length_ofFn] at hl
  simp only [hl]
  rw [List.getElem_append_right (by omega)]
  simp only [List.getElem_ofFn]
  congr <;> omega

lemma restrU_eq {B : ℕ} (hH : x.Hyp B C) {a : Fin (n x) → ℤ} (ha : a ∈ asg x)
    (he : Extends 𝔣 a) : restrU x a = aU 𝔣 := by
  funext i
  unfold restrU aU
  have hlen : (tests x).length - k x + i < (tests x).length := by
    simp only [tests, List.length_append, List.length_ofFn]; omega
  have := rel_item 𝔣 hH ha he (itemOfTest x ⟨(tests x).length - k x + i, hlen⟩)
  rw [items_test] at this
  simp only [tests_get_U i hlen] at this
  rw [← this]
  have hb := (mem_asg.1 ha) (NF.bot x)
  have hu := (mem_asg.1 ha) (uT x i)
  have hlb : NF.lo1 x (NF.bot x) = 0 := by unfold NF.lo1 NF.bot; simp
  have hhb : NF.hi1 x (NF.bot x) = 0 := by unfold NF.hi1 NF.bot; simp
  have hU := hH.2.2.2 _ (x.uIso i).2
  have hlu : NF.lo1 x (uT x i) = 0 := by
    unfold uT NF.lo1 NF.old; simp only [Fin.is_lt, dite_true]; exact hU.1
  have hhu : NF.hi1 x (uT x i) = 1 := by
    unfold uT NF.hi1 NF.old; simp only [Fin.is_lt, dite_true]; exact hU.2
  rw [hlb, hhb] at hb
  rw [hlu, hhu] at hu
  have hb0 : a (NF.bot x) = 0 := by push_cast at hb; omega
  rw [hb0]
  unfold relOf
  push_cast at hu
  rcases (show a (uT x i) = 0 ∨ a (uT x i) = 1 by omega) with h | h <;> simp [h]

lemma cmp_holds {B : ℕ} (hH : x.Hyp B C) {a : Fin (n x) → ℤ} (ha : a ∈ asg x)
    (he : Extends 𝔣 a) (hdir : 𝔣.Dir) : ∀ c ∈ NF.cmp1 x, c.holds a := by
  have key := (KeysProof.cmp_iff_keys x (ι x) (tieRank_spec x) a ha).2
  apply key
  intro c hc
  obtain ⟨idx, hidx⟩ := List.mem_iff_get.1 hc
  have hm : (idx : ℕ) < m1 x := by
    have := idx.2; simp only [m1, arcs, List.length_map]; exact this
  let i : Fin (nI x) := ⟨idx, by have := nI_eq x; omega⟩
  have hi : (items x).get i = (c.x, c.x') := by
    rw [items_arc i hm]
    simp only [arcs, List.get_eq_getElem, List.getElem_map]
    rw [← hidx]; rfl
  obtain ⟨hfd, hb⟩ := he.1 i
  rw [hi] at hfd hb
  rw [hdir i hm] at hb
  have hlt : ∀ y, κ x a y < 2 ^ D x C := fun y =>
    lt_of_le_of_lt (he.2 y).2.1 (key_bound _ (hi1_le hH y) y)
  exact lt_of_fd (hlt _) (hlt _) hfd hb

/-- The second half of `enc:count` (it holds as stated). -/
theorem count_values {B : ℕ} (hH : PFHyp B C x) :
    ∀ a ∈ (NF.I1 x).assignments, Extends 𝔣 a →
      wcons x a = varpi 𝔣 ∧ restrU x a = aU 𝔣 ∧ (𝔣.Dir → ∀ c ∈ NF.cmp1 x, c.holds a) :=
  fun a ha he => ⟨wcons_eq 𝔣 hH.1 hH.2 ha he, restrU_eq 𝔣 hH.1 ha he, cmp_holds 𝔣 hH.1 ha he⟩

end

/-- **`enc:count`** (`PF.EncCountM`, with its hypothesis `lo ≤ n0^C`: the paper assumes domains in
`{0, …, n0^C}`, `RedInput.Hyp` bounds only `hi`). -/
theorem encCountM_of_lo : PF.EncCountM :=
  fun _ _ _ hH hlo 𝔣 hA => ⟨count_fixed 𝔣 hH.1 hlo hA, count_values 𝔣 hH⟩

noncomputable section

end

end PaperII.Batch7.Proofs.Count

#print axioms PaperII.Batch7.Proofs.Count.encCountM_of_lo
