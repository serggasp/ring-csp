module

public import RingCSP.SpaceLogW.SCWDefs
public import RingCSP.WFree.PowMod

@[expose] public section

namespace RingCSP.SpaceLogW

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.Cont.SC RingCSP.ContSp RingCSP.WFree RingCSP.Unif

/-! ### Helpers -/

private theorem SCWPy_if_pos {c : Prop} [Decidable c] (h : c) {α : Type} {a b : α} :
    (if c then a else b) = a := by simp [h]

private theorem SCWPy_if_neg {c : Prop} [Decidable c] (h : ¬c) {α : Type} {a b : α} :
    (if c then a else b) = b := by simp [h]

/-- `[y^i] Π_{j ∈ l} (1 + y T^{w j})`. -/
private def SCWPy_g (w : ℕ → ℕ) (T : ℕ) : List ℕ → ℕ → ℕ
  | [], i => if i = 0 then 1 else 0
  | j :: l, i => SCWPy_g w T l i + (if 1 ≤ i then SCWPy_g w T l (i - 1) * T ^ w j else 0)

private theorem SCWPy_pyCoeff_zero (w : ℕ → ℕ) (l : List ℕ) (r a : ℕ) (h : (l.map w).sum < a) :
    pyCoeff w l r a = 0 := by
  induction l generalizing r a with
  | nil => simp only [List.map_nil, List.sum_nil] at h; simp only [pyCoeff]; split_ifs <;> omega
  | cons j l ih =>
    simp only [List.map_cons, List.sum_cons] at h
    simp only [pyCoeff]
    rw [ih r a (by omega)]
    split_ifs
    · rw [ih _ _ (by omega)]
    · rfl

private theorem SCWPy_pyCoeff_len (w : ℕ → ℕ) (l : List ℕ) (r a : ℕ) (h : l.length < r) :
    pyCoeff w l r a = 0 := by
  induction l generalizing r a with
  | nil => simp only [pyCoeff]; split_ifs <;> simp_all
  | cons j l ih =>
    simp only [List.length_cons] at h
    simp only [pyCoeff]
    rw [ih r a (by omega)]
    split_ifs
    · rw [ih _ _ (by omega)]
    · rfl

private theorem SCWPy_g_eq (w : ℕ → ℕ) (T : ℕ) (l : List ℕ) (i N : ℕ) (hN : (l.map w).sum < N) :
    SCWPy_g w T l i = ∑ a ∈ Finset.range N, pyCoeff w l i a * T ^ a := by
  induction l generalizing i N with
  | nil =>
    simp only [List.map_nil, List.sum_nil] at hN
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp only [SCWPy_g, pyCoeff]
    rw [Finset.sum_eq_zero (fun a _ => by simp)]
    split_ifs <;> simp_all
  | cons j l ih =>
    simp only [List.map_cons, List.sum_cons] at hN
    simp only [SCWPy_g, pyCoeff, add_mul, Finset.sum_add_distrib]
    rw [← ih i N (by omega)]
    congr 1
    obtain ⟨N', rfl⟩ : ∃ N', N = w j + N' := ⟨N - w j, by omega⟩
    rw [Finset.sum_range_add]
    rw [Finset.sum_eq_zero (s := Finset.range (w j)) (fun a ha => by
      rw [Finset.mem_range] at ha; simp; omega)]
    split_ifs with h1
    · rw [ih (i - 1) N' (by omega), Finset.sum_mul, zero_add]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [SCWPy_if_pos (show 1 ≤ i ∧ w j ≤ w j + a from ⟨h1, by omega⟩), show w j + a - w j = a by omega, pow_add]
      ring
    · simp [h1]

private theorem SCWPy_g_perm (w : ℕ → ℕ) (T : ℕ) {l l' : List ℕ} (h : l.Perm l') (i : ℕ) :
    SCWPy_g w T l i = SCWPy_g w T l' i := by
  induction h generalizing i with
  | nil => rfl
  | cons x _ ih => simp only [SCWPy_g, ih]
  | swap x y l =>
    simp only [SCWPy_g]
    split_ifs <;> ring
  | trans _ _ ih1 ih2 => exact (ih1 i).trans (ih2 i)

private theorem SCWPy_fold (M T r : ℕ) (w : ℕ → ℕ) (hM : 1 ≤ M) (p : List ℕ) :
    p.foldl (fun v j => (List.range (r + 1)).map fun i =>
      (v.getD i 0 + if 1 ≤ i then v.getD (i - 1) 0 * powMod T (w j) (max 1 M) else 0) % M)
      ((List.range (r + 1)).map fun i => if i = 0 then 1 % M else 0) =
    (List.range (r + 1)).map fun i => SCWPy_g w T p.reverse i % M := by
  induction p using List.reverseRecOn with
  | nil =>
    simp only [List.foldl_nil, List.reverse_nil]
    refine List.map_congr_left fun i _ => ?_
    simp only [SCWPy_g]; split_ifs <;> simp
  | append_singleton p j ih =>
    rw [List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, List.reverse_append, List.reverse_singleton,
      List.singleton_append]
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    have hmax : max 1 M = M := max_eq_right hM
    rw [hmax, powMod_eq]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show i < r + 1 from hi),
      Option.map_some, Option.getD_some, SCWPy_g]
    split_ifs with h1
    · rw [List.getElem?_range (show i - 1 < r + 1 by omega), Option.map_some, Option.getD_some]
      conv_rhs => rw [Nat.add_mod, Nat.mul_mod]
      rw [Nat.add_mod_mod]
    · simp

private theorem SCWPy_pyMod_g (M T r : ℕ) (w : ℕ → ℕ) (js : List ℕ) (hM : 1 ≤ M) :
    pyMod M T r w js = SCWPy_g w T js r % M := by
  unfold pyMod
  rw [SCWPy_fold M T r w hM js]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  simp only [Option.map_some, Option.getD_some]
  rw [SCWPy_g_perm w T (List.reverse_perm js)]

private theorem SCWPy_mem_subsetOfBits {xs : List ℕ} {z x : ℕ} :
    x ∈ subsetOfBits xs z ↔ ∃ i < xs.length, z.testBit i = true ∧ xs.getD i 0 = x := by
  simp [subsetOfBits, and_assoc]

private theorem SCWPy_testBit_iff_mem {xs : List ℕ} (hnd : xs.Nodup) {z i : ℕ} (hi : i < xs.length) :
    z.testBit i = true ↔ xs.getD i 0 ∈ subsetOfBits xs z := by
  rw [SCWPy_mem_subsetOfBits]
  constructor
  · intro h; exact ⟨i, hi, h, rfl⟩
  · rintro ⟨i', hi', hb, he⟩
    have : i' = i := by
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at he
      exact (hnd.getElem_inj_iff).1 he
    subst this; exact hb

private theorem SCWPy_subsetOfBits_injOn {xs : List ℕ} (hnd : xs.Nodup) :
    Set.InjOn (subsetOfBits xs) (Finset.range (2 ^ xs.length) : Set ℕ) := by
  intro z hz z' hz' he
  simp only [Finset.coe_range, Set.mem_Iio] at hz hz'
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < xs.length
  · rw [Bool.eq_iff_iff, SCWPy_testBit_iff_mem hnd hi, SCWPy_testBit_iff_mem hnd hi, he]
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hz' (Nat.pow_le_pow_right (by norm_num) (by omega)))]

private theorem SCWPy_sum_subsetOfBits {xs : List ℕ} (hnd : xs.Nodup) (g : Finset ℕ → ℤ) :
    ∑ z ∈ Finset.range (2 ^ xs.length), g (subsetOfBits xs z) = ∑ Z ∈ xs.toFinset.powerset, g Z := by
  have hsub : (Finset.range (2 ^ xs.length)).image (subsetOfBits xs) ⊆ xs.toFinset.powerset := by
    intro Z hZ
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hZ
    rw [Finset.mem_powerset]
    intro x hx
    obtain ⟨i, hi, -, rfl⟩ := SCWPy_mem_subsetOfBits.1 hx
    rw [List.mem_toFinset, List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  have heq : (Finset.range (2 ^ xs.length)).image (subsetOfBits xs) = xs.toFinset.powerset := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injOn (SCWPy_subsetOfBits_injOn hnd), Finset.card_powerset,
      Finset.card_range, List.toFinset_card_of_nodup hnd]
  rw [← heq, Finset.sum_image (SCWPy_subsetOfBits_injOn hnd)]

/-- The sign step: the residue `(M − v mod M) mod M` is `−v` modulo `M`. -/
private theorem SCWPy_neg (M v : ℕ) (hM : 1 ≤ M) :
    (((M - v % M) % M : ℕ) : ℤ) ≡ -(v : ℤ) [ZMOD (M : ℤ)] := by
  have hlt : v % M < M := Nat.mod_lt _ (by omega)
  rw [Int.natCast_mod]
  refine (Int.mod_modEq _ _).trans ?_
  push_cast [Nat.cast_sub hlt.le]
  rw [Int.modEq_iff_dvd]
  refine ⟨-(v / M : ℕ) - 1 + 0, ?_⟩
  have := Nat.mod_add_div v M
  have h2 : ((v % M : ℕ) : ℤ) + (M : ℤ) * ((v / M : ℕ) : ℤ) = v := by exact_mod_cast this
  push_cast at h2 ⊢
  linarith

/-- **C1.** The vector DP computes `[y^r] Π_{j ∈ js} (1 + y T^{w j}) mod M`. -/
theorem pyMod_eq (M T r : ℕ) (w : ℕ → ℕ) (js : List ℕ) (hM : 1 ≤ M) :
    pyMod M T r w js =
      (∑ a ∈ Finset.range ((js.map w).sum + 1), pyCoeff w js r a * T ^ a) % M := by
  rw [SCWPy_pyMod_g M T r w js hM, SCWPy_g_eq w T js r _ (Nat.lt_succ_self _)]

/-- **C1.** The inner sum of `cntM` at the point number `j` is `V(T)` modulo `M`:
`Σ_a ieCountZ I J Y r a T^a`, `T = teich q K (j+1)`. -/
theorem cntTerm_sum (Q : CntQ) (j : ℕ) (hq : 2 ≤ Q.q) (hJ : Q.J.Nodup) (hY : Q.Y.Nodup) :
    ((∑ z ∈ Finset.range (2 ^ Q.Y.length), cntTerm ((Q, j), z) : ℕ) : ℤ) ≡
      ∑ a ∈ Finset.range (setWt (toSC Q.t).wtOf Q.J.toFinset + 1),
        ieCountZ (toSC Q.t) Q.J.toFinset Q.Y.toFinset Q.r a * ((teich Q.q Q.K (j + 1) : ℕ) : ℤ) ^ a
      [ZMOD (Q.M : ℤ)] := by
  set I := toSC Q.t with hI
  set T := teich Q.q Q.K (j + 1) with hT
  have hM : 1 ≤ Q.M := Nat.one_le_pow _ _ (by omega)
  -- the per-subset term
  have hterm : ∀ z, ((cntTerm ((Q, j), z) : ℕ) : ℤ) ≡
      (-1) ^ (subsetOfBits Q.Y z).card *
        ∑ a ∈ Finset.range (setWt I.wtOf Q.J.toFinset + 1),
          (pyCoeff I.wtOf ((Q.J.toFinset.filter fun i => Disjoint (I.setOf i) (subsetOfBits Q.Y z)).sort
            (· ≤ ·)) Q.r a : ℤ) * (T : ℤ) ^ a [ZMOD (Q.M : ℤ)] := by
    intro z
    set Z := subsetOfBits Q.Y z with hZ
    set L := Q.J.filter fun i => decide (Disjoint (I.setOf i) Z) with hL
    set L' := (Q.J.toFinset.filter fun i => Disjoint (I.setOf i) Z).sort (· ≤ ·) with hL'
    have hperm : L.Perm L' := by
      rw [List.perm_ext_iff_of_nodup (hJ.filter _) (Finset.sort_nodup _ _)]
      intro x
      simp [Finset.mem_sort]
    have hsumL' : (L'.map I.wtOf).sum < setWt I.wtOf Q.J.toFinset + 1 := by
      have h1 : (L'.map I.wtOf).sum = ∑ i ∈ Q.J.toFinset.filter (fun i => Disjoint (I.setOf i) Z),
          I.wtOf i := by
        rw [hL', ← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
      rw [h1, setWt]
      exact Nat.lt_succ_of_le (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    -- the value `v` is the polynomial value modulo `M`
    have hv : ((if Q.r ≤ Q.J.length then pyMod Q.M T Q.r I.wtOf L else 0 : ℕ) : ℤ) ≡
        ∑ a ∈ Finset.range (setWt I.wtOf Q.J.toFinset + 1),
          (pyCoeff I.wtOf L' Q.r a : ℤ) * (T : ℤ) ^ a [ZMOD (Q.M : ℤ)] := by
      have hg : SCWPy_g I.wtOf T L Q.r =
          ∑ a ∈ Finset.range (setWt I.wtOf Q.J.toFinset + 1), pyCoeff I.wtOf L' Q.r a * T ^ a := by
        rw [SCWPy_g_perm I.wtOf T hperm, SCWPy_g_eq I.wtOf T L' Q.r _ hsumL']
      split_ifs with hr
      · rw [SCWPy_pyMod_g _ _ _ _ _ hM, hg]
        push_cast
        exact Int.mod_modEq _ _
      · have hlen : L'.length < Q.r := by
          have h1 := hperm.length_eq
          have h2 : L.length ≤ Q.J.length := List.length_filter_le _ _
          omega
        rw [Finset.sum_eq_zero (fun a _ => by rw [SCWPy_pyCoeff_len _ _ _ _ hlen]; simp)]
        simp
    unfold cntTerm
    simp only []
    rw [← hI, ← hZ, ← hT]
    by_cases hpar : Z.card % 2 = 0
    · rw [SCWPy_if_pos hpar, Even.neg_one_pow (Nat.even_iff.mpr hpar), one_mul, Int.natCast_mod]
      exact (Int.mod_modEq _ _).trans hv
    · rw [SCWPy_if_neg hpar]
      have hodd : Odd Z.card := Nat.odd_iff.mpr (by omega)
      rw [hodd.neg_one_pow, neg_one_mul]
      refine (SCWPy_neg _ _ hM).trans ?_
      exact Int.ModEq.neg hv
  push_cast
  refine (Int.ModEq.sum fun z _ => hterm z).trans ?_
  rw [SCWPy_sum_subsetOfBits hY (fun Z => (-1) ^ Z.card *
        ∑ a ∈ Finset.range (setWt I.wtOf Q.J.toFinset + 1),
          (pyCoeff I.wtOf ((Q.J.toFinset.filter fun i => Disjoint (I.setOf i) Z).sort
            (· ≤ ·)) Q.r a : ℤ) * (T : ℤ) ^ a)]
  simp only [ieCountZ, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  unfold Int.ModEq
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun Z _ => ?_
  ring

end RingCSP.SpaceLogW
