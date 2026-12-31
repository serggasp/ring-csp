/-
Proof of `cor:sigma-rho-dense`, reduction form (`PaperII.Batch3.CorSigmaRhoDenseR`). Does not depend
on `TandonHyp`.

* `ED`: assignments as pairs `(x, z)` of the vertex variables and the threshold bits.
* `disj_prod`: the disjunctions multiply to `1[z_{v,j} = 1 whenever j ≤ |N(v) ∩ U|]`.
* `row_sum`: for every vertex, the sum over its threshold bits of `g_v` times its disjunctions is
  `γ^{x_v}_v(d^D_U(v))` (telescoping over the threshold patterns `1^a 0^{D-a}`, `a ≥ d^D_U(v)`).
* `phi_eq`: `Φ_{j₂}(s, h, 1) = Σ_U 1[…] j₂^{Σ_{v ∈ U} d^D_U(v)}`; interpolation gives the count.
-/
import PaperII.Proofs.ConnTools
import PaperII.Proofs.ConnCommon

namespace PaperII.Batch3.SRDenseProof

open PaperII PaperII.Batch1 PaperII.Batch2 PaperII.Batch3 PaperII.ConnTools

/-! ## Threshold patterns -/

/-- The length of the leading run of `1`s. -/
def thrLen {D : ℕ} (zr : Fin D → Bool) : ℕ := ((List.finRange D).takeWhile zr).length

/-- `zr` is a threshold pattern `1^a 0^{D-a}`. -/
def IsThr {D : ℕ} (zr : Fin D → Bool) : Prop := ∀ j : Fin D, zr j = true ↔ (j : ℕ) < thrLen zr

/-- The pattern `1^T 0^{D-T}`. -/
def thr (D T : ℕ) : Fin D → Bool := fun j => decide ((j : ℕ) < T)

lemma takeWhile_length {α : Type} (l : List α) (p : α → Bool) (k : ℕ) (hk : k ≤ l.length)
    (h : ∀ (i : ℕ) (hi : i < l.length), p l[i] = true ↔ i < k) : (l.takeWhile p).length = k := by
  induction l generalizing k with
  | nil => simp at hk; simp [hk]
  | cons a l ih =>
    rcases k with _ | k
    · have := h 0 (by simp)
      simp only [List.getElem_cons_zero, Nat.lt_irrefl, iff_false] at this
      simp [this]
    · have h0 := h 0 (by simp)
      simp only [List.getElem_cons_zero, Nat.zero_lt_succ, iff_true] at h0
      rw [List.takeWhile_cons, if_pos h0, List.length_cons]
      congr 1
      refine ih k (by simp at hk; omega) fun i hi => ?_
      have := h (i + 1) (by simp; omega)
      simpa using this

lemma thrLen_le {D : ℕ} (zr : Fin D → Bool) : thrLen zr ≤ D := by
  unfold thrLen
  exact (List.takeWhile_sublist _).length_le.trans (by simp)

lemma thrLen_thr (D T : ℕ) (hT : T ≤ D) : thrLen (thr D T) = T := by
  unfold thrLen
  refine takeWhile_length _ _ T (by simpa using hT) fun i hi => ?_
  simp [thr]

lemma isThr_thr (D T : ℕ) (hT : T ≤ D) : IsThr (thr D T) := by
  intro j; rw [thrLen_thr D T hT]; simp [thr]

lemma eq_thr {D : ℕ} (zr : Fin D → Bool) (h : IsThr zr) : zr = thr D (thrLen zr) := by
  funext j
  have := h j
  simp only [thr]
  by_cases hj : (j : ℕ) < thrLen zr
  · simp [hj, this.mpr hj]
  · simp only [hj, decide_false]; revert this; cases zr j <;> simp [hj]

/-! ## Sublists of a given length -/

lemma exists_sublist_iff {α : Type} (l : List α) (P : α → Bool) (k : ℕ) :
    (∃ A ∈ l.sublistsLen k, ∀ w ∈ A, P w = true) ↔ k ≤ (l.filter P).length := by
  constructor
  · rintro ⟨A, hA, hP⟩
    rw [List.mem_sublistsLen] at hA
    rw [← hA.2]
    refine List.Sublist.length_le ?_
    have : A.filter P = A := List.filter_eq_self.mpr hP
    rw [← this]
    exact hA.1.filter P
  · intro hk
    refine ⟨(l.filter P).take k, List.mem_sublistsLen.mpr ⟨(List.take_sublist _ _).trans
      (List.filter_sublist), by simp; omega⟩, fun w hw => ?_⟩
    have := List.mem_of_mem_take hw
    exact (List.mem_filter.mp this).2

/-! ## The instance -/

variable (X : VGraph) (D : ℕ)

/-- Assignments as pairs `(x, z)`: `x_v` and `z_{v,j+1}`. -/
def ED : ((Fin X.n → Bool) × (Fin X.n → Fin D → Bool)) ≃ (Fin ((D + 1) * X.n) → Bool) where
  toFun p y := Fin.cases (p.1 (finProdFinEquiv.symm y).2) (fun j => p.2 (finProdFinEquiv.symm y).2 j)
    (finProdFinEquiv.symm y).1
  invFun φ := (fun v => φ (SRDense.xv X D v), fun v j => φ (SRDense.zv X D v j))
  left_inv p := by
    ext v
    · simp [SRDense.xv, xq]
    · simp [SRDense.zv, xq]
  right_inv φ := by
    funext y
    obtain ⟨⟨j, v⟩, rfl⟩ := finProdFinEquiv.surjective y
    cases j using Fin.cases with
    | zero => simp [SRDense.xv, xq]
    | succ j => simp [SRDense.zv, xq]

lemma ED_xv (p : (Fin X.n → Bool) × (Fin X.n → Fin D → Bool)) (v : Fin X.n) :
    ED X D p (SRDense.xv X D v) = p.1 v := by
  simp only [ED, Equiv.coe_fn_mk, SRDense.xv, xq, Equiv.symm_apply_apply, Fin.cases_zero]

lemma ED_zv (p : (Fin X.n → Bool) × (Fin X.n → Fin D → Bool)) (v : Fin X.n) (j : Fin D) :
    ED X D p (SRDense.zv X D v j) = p.2 v j := by
  simp only [ED, Equiv.coe_fn_mk, SRDense.zv, xq, Equiv.symm_apply_apply, Fin.cases_succ]

lemma xv_ne_zv (v w : Fin X.n) (j : Fin D) : SRDense.xv X D v ≠ SRDense.zv X D w j := by
  intro h
  have := congrArg Prod.fst (finProdFinEquiv.injective h)
  exact Fin.succ_ne_zero j this.symm

lemma zv_inj (v : Fin X.n) : Function.Injective (SRDense.zv X D v) := by
  intro j j' h
  have := congrArg Prod.fst (finProdFinEquiv.injective h)
  exact Fin.succ_injective _ this

lemma xv_inj : Function.Injective (SRDense.xv X D) := by
  intro v w h
  exact congrArg Prod.snd (finProdFinEquiv.injective h)

variable (σ ρ : Fin X.n → Finset ℕ) (j2 : ℕ)

/-- The value of `g_v` at `x_v = b` and threshold bits `zr`. -/
def gvVal (v : Fin X.n) (b : Bool) (zr : Fin D → Bool) : ℚ :=
  if ∀ j : Fin D, zr j = true ↔ (j : ℕ) < thrLen zr then SRDense.gam X D σ ρ j2 v b (thrLen zr) - SRDense.gam X D σ ρ j2 v b (thrLen zr + 1)
  else 0

lemma gv_eval (v : Fin X.n) (φ : Fin ((D + 1) * X.n) → Bool) :
    ((SRDense.gv X D σ ρ j2 v).f fun y => φ y.1) =
      gvVal X D σ ρ j2 v (φ (SRDense.xv X D v)) (fun j => φ (SRDense.zv X D v j)) := by
  unfold SRDense.gv bcOf gvVal thrLen
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, exists_apply_eq_apply,
    or_true, true_or, dite_true]

lemma disj_eval (v : Fin X.n) (j : Fin D) (A : List (Fin X.n)) (φ : Fin ((D + 1) * X.n) → Bool) :
    ((SRDense.disj X D v j A).f fun y => φ y.1) =
      if φ (SRDense.zv X D v j) = true ∨ ∃ w ∈ A, φ (SRDense.xv X D w) = false then 1 else 0 := by
  unfold SRDense.disj bcOf
  simp only [Finset.mem_insert, true_or, dite_true]
  have hw : ∀ w ∈ A, SRDense.xv X D w = SRDense.zv X D v j ∨
      SRDense.xv X D w ∈ (A.map (SRDense.xv X D)).toFinset := fun w hw =>
    Or.inr (List.mem_toFinset.mpr (List.mem_map_of_mem hw))
  congr 1
  apply propext
  rw [Bool.or_eq_true, List.any_eq_true]
  constructor
  · rintro (h | ⟨w, hwA, h⟩)
    · exact Or.inl h
    · right; refine ⟨w, hwA, ?_⟩
      rw [dif_pos (hw w hwA)] at h; simpa using h
  · rintro (h | ⟨w, hwA, h⟩)
    · exact Or.inl h
    · right; refine ⟨w, hwA, ?_⟩
      rw [dif_pos (hw w hwA)]; simpa using h

/-! ## The sum over the threshold bits of one vertex -/

lemma tele (g : ℕ → ℚ) (m N : ℕ) (hm : m ≤ N) :
    ∑ T ∈ Finset.range N, (if m ≤ T then g T - g (T + 1) else 0) = g m - g N := by
  induction N with
  | zero => simp at hm; subst hm; simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    by_cases h : m ≤ N
    · rw [ih h, if_pos h]; ring
    · have hm' : m = N + 1 := by omega
      subst hm'
      rw [if_neg h]
      have : ∀ T ∈ Finset.range N, (if N + 1 ≤ T then g T - g (T + 1) else 0) = 0 := by
        intro T hT; simp at hT; rw [if_neg (by omega)]
      rw [Finset.sum_eq_zero this]; ring

lemma gam_top (v : Fin X.n) (b : Bool) : SRDense.gam X D σ ρ j2 v b (D + 1) = 0 := by
  simp [SRDense.gam]

lemma row_sum (v : Fin X.n) (b : Bool) (cnt : ℕ) :
    (∑ zr : Fin D → Bool, gvVal X D σ ρ j2 v b zr *
        (if ∀ j : Fin D, (j : ℕ) + 1 ≤ cnt → zr j = true then 1 else 0)) =
      SRDense.gam X D σ ρ j2 v b (min cnt D) := by
  classical
  have hinj : Function.Injective fun T : Fin (D + 1) => thr D T := by
    intro T T' h
    have := congrArg thrLen h
    simp only at this
    rw [thrLen_thr D T (by omega), thrLen_thr D T' (by omega)] at this
    exact Fin.ext this
  rw [sum_eq_of_section (fun T : Fin (D + 1) => thr D T) hinj _
    (fun T => if min cnt D ≤ (T : ℕ) then SRDense.gam X D σ ρ j2 v b T -
      SRDense.gam X D σ ρ j2 v b (T + 1) else 0)]
  · rw [Fin.sum_univ_eq_sum_range (fun T => if min cnt D ≤ T then SRDense.gam X D σ ρ j2 v b T -
      SRDense.gam X D σ ρ j2 v b (T + 1) else 0) (D + 1)]
    rw [tele _ _ _ (by omega), gam_top, sub_zero]
  · intro zr hzr
    have : ¬ ∀ j : Fin D, zr j = true ↔ (j : ℕ) < thrLen zr := by
      intro h
      exact hzr ⟨thrLen zr, Nat.lt_succ_of_le (thrLen_le zr)⟩ (eq_thr zr h).symm
    simp [gvVal, this]
  · intro T
    have hT : (T : ℕ) ≤ D := Nat.le_of_lt_succ T.isLt
    have hthr : ∀ j : Fin D, thr D T j = true ↔ (j : ℕ) < thrLen (thr D T) := isThr_thr D T hT
    have hthr' : ∀ j : Fin D, thr D T j = true ↔ (j : ℕ) < T := by intro j; simp [thr]
    simp only [gvVal, thrLen_thr D T hT]
    rw [if_pos hthr']
    have hiff : (∀ j : Fin D, (j : ℕ) + 1 ≤ cnt → thr D T j = true) ↔ min cnt D ≤ T := by
      simp only [thr, decide_eq_true_eq]
      constructor
      · intro h
        by_contra hc
        push_neg at hc
        have h1 : 0 < min cnt D := by omega
        have := h ⟨min cnt D - 1, by omega⟩ (by simp; omega)
        simp at this; omega
      · intro h j hj; omega
    by_cases h : min cnt D ≤ (T : ℕ)
    · rw [if_pos (hiff.mpr h), if_pos h, mul_one]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, mul_zero]

/-! ## The weight -/

/-- `|N(v) ∩ U|` read off the list of neighbours. -/
def cnt (x : Fin X.n → Bool) (v : Fin X.n) : ℕ := ((SigmaRho.nbrs X v).filter x).length

lemma cnt_eq (x : Fin X.n → Bool) (v : Fin X.n) :
    cnt X x v = (X.nbhd v ∩ boolEquiv X.n x).card := by
  unfold cnt SigmaRho.nbrs
  rw [List.filter_filter]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1
  ext w
  simp [VGraph.nbhd, boolEquiv, and_comm]

lemma disj_prod (x : Fin X.n → Bool) (z : Fin X.n → Fin D → Bool) :
    ((SRDense.disjs X D).map fun c => c.f fun y => ED X D (x, z) y.1).prod =
      if ∀ v, ∀ j : Fin D, (j : ℕ) + 1 ≤ cnt X x v → z v j = true then 1 else 0 := by
  classical
  rw [prod_map_eq_ite _ _ (fun c => (c.f fun y => ED X D (x, z) y.1) = 1)]
  · congr 1
    apply propext
    simp only [SRDense.disjs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
    constructor
    · intro h v j hj
      by_contra hz
      have hz' : z v j = false := by simpa using hz
      obtain ⟨A, hA, hAx⟩ := (exists_sublist_iff (SigmaRho.nbrs X v) x (j.val + 1)).mpr hj
      have := h _ ⟨v, j, A, hA, rfl⟩
      rw [disj_eval, ED_zv] at this
      simp only [hz', Bool.false_eq_true, false_or] at this
      split_ifs at this with hc
      · obtain ⟨w, hw, hxw⟩ := hc
        rw [ED_xv] at hxw
        have := hAx w hw
        simp_all
      · norm_num at this
    · rintro h c ⟨v, j, A, hA, rfl⟩
      rw [disj_eval, ED_zv, if_pos]
      by_cases hj : (j : ℕ) + 1 ≤ cnt X x v
      · exact Or.inl (h v j hj)
      · right
        by_contra hc
        push_neg at hc
        apply hj
        exact (exists_sublist_iff (SigmaRho.nbrs X v) x (j.val + 1)).mp
          ⟨A, hA, fun w hw => by have := hc w hw; rw [ED_xv] at this; simpa using this⟩
  · intro c hc
    simp only [SRDense.disjs, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hc
    obtain ⟨v, j, A, -, rfl⟩ := hc
    rw [disj_eval]
    split_ifs <;> simp_all

lemma weight_eq (x : Fin X.n → Bool) (z : Fin X.n → Fin D → Bool) :
    (SRDense.data X D σ ρ j2).Dk.weight (ED X D (x, z)) =
      ∏ v, (gvVal X D σ ρ j2 v (x v) (z v) *
        (if ∀ j : Fin D, (j : ℕ) + 1 ≤ cnt X x v → z v j = true then 1 else 0)) := by
  classical
  show (if ∀ c ∈ ([] : List (Clause ((D + 1) * X.n))), c.holds (ED X D (x, z)) then 1 else 0) *
    (((List.finRange X.n).map (SRDense.gv X D σ ρ j2)).map fun c => c.f fun y => ED X D (x, z) y.1).prod *
      ((SRDense.disjs X D).map fun c => c.f fun y => ED X D (x, z) y.1).prod = _
  rw [disj_prod, List.map_map, Finset.prod_mul_distrib, Finset.prod_boole]
  have : ((List.finRange X.n).map ((fun c => c.f fun y => ED X D (x, z) y.1) ∘ SRDense.gv X D σ ρ j2)).prod =
      ∏ v, gvVal X D σ ρ j2 v (x v) (z v) := by
    rw [Fin.prod_univ_def]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    simp only [Function.comp, gv_eval, ED_xv, ED_zv]
  rw [this]
  simp only [List.not_mem_nil, false_imp_iff, imp_true_iff, if_true, one_mul, Finset.mem_univ,
    true_imp_iff]

lemma gam_eq (v : Fin X.n) (b : Bool) (a : ℕ) (ha : a ≤ D) :
    SRDense.gam X D σ ρ j2 v b a =
      (if (b = true → a ∈ σ v) ∧ (b = false → a ∈ ρ v) then 1 else 0) *
        (j2 : ℚ) ^ (if b then a else 0) := by
  unfold SRDense.gam
  cases b <;> by_cases h1 : a ∈ σ v <;> by_cases h2 : a ∈ ρ v <;> simp [h1, h2, ha]

lemma z_sum (x : Fin X.n → Bool) :
    (∑ z : Fin X.n → Fin D → Bool, (SRDense.data X D σ ρ j2).Dk.weight (ED X D (x, z))) =
      (if (∀ v, x v = true → min (cnt X x v) D ∈ σ v) ∧ (∀ v, x v = false → min (cnt X x v) D ∈ ρ v)
        then 1 else 0) * (j2 : ℚ) ^ (∑ v, if x v then min (cnt X x v) D else 0) := by
  classical
  simp only [weight_eq]
  rw [← Fintype.prod_sum (f := fun v (zr : Fin D → Bool) => gvVal X D σ ρ j2 v (x v) zr *
    (if ∀ j : Fin D, (j : ℕ) + 1 ≤ cnt X x v → zr j = true then 1 else 0))]
  simp only [row_sum]
  rw [Finset.prod_congr rfl fun v _ => gam_eq X D σ ρ j2 v (x v) _ (min_le_right _ _)]
  rw [Finset.prod_mul_distrib, Finset.prod_boole, Finset.prod_pow_eq_pow_sum]
  congr 1
  congr 1
  apply propext
  constructor
  · intro h; exact ⟨fun v hv => (h v (Finset.mem_univ _)).1 hv, fun v hv => (h v (Finset.mem_univ _)).2 hv⟩
  · intro h v _; exact ⟨h.1 v, h.2 v⟩

/-! ## `Φ` and the count -/

/-- The exponent `Σ_{v ∈ U} d^D_U(v)`, read off `x`. -/
def eX (x : Fin X.n → Bool) : ℕ := ∑ v, if x v then min (cnt X x v) D else 0

/-- The conditions on `d^D_U` and the connectivity, read off `x`. -/
def condX (x : Fin X.n → Bool) : Prop :=
  (∀ v, x v = true → min (cnt X x v) D ∈ σ v) ∧ (∀ v, x v = false → min (cnt X x v) D ∈ ρ v)

open Classical in
lemma phi_eq (s h : ℤ) : (SRDense.data X D σ ρ j2).Phi s h (fun _ => 1) =
    ∑ x : Fin X.n → Bool, (if ((boolEquiv X.n x).card : ℤ) = s ∧
      (costOf X.κ (boolEquiv X.n x) : ℤ) = h ∧ kInd X.G (boolEquiv X.n x : Set (Fin X.n)) = 1 ∧
      condX X D σ ρ x then 1 else 0) * (j2 : ℚ) ^ eX X D x := by
  rw [phi_eq_sum]
  refine (Equiv.sum_comp (ED X D) _).symm.trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hU0 : ∀ z, (Finset.univ.filter fun w => ED X D (x, z) (SRDense.xv X D w) = true) =
      boolEquiv X.n x := by
    intro z; ext v; simp [ED_xv, boolEquiv]
  have hU : ∀ z, ((SRDense.data X D σ ρ j2).U (ED X D (x, z))).card = (boolEquiv X.n x).card :=
    fun z => congrArg Finset.card (hU0 z)
  have hU' : ∀ z, costOf (SRDense.data X D σ ρ j2).κ ((SRDense.data X D σ ρ j2).U (ED X D (x, z))) =
      costOf X.κ (boolEquiv X.n x) := fun z => congrArg (costOf X.κ) (hU0 z)
  have hk : ∀ z, (SRDense.data X D σ ρ j2).Dk.D.kSel (ED X D (x, z)) 0 =
      kInd X.G (boolEquiv X.n x : Set (Fin X.n)) := by
    intro z
    show kInd X.G {v | ED X D (x, z) (SRDense.xv X D v) = true} = _
    congr 1; ext v; simp [ED_xv, boolEquiv]
  have hF : (SRDense.data X D σ ρ j2).F = [] := rfl
  simp only [hU, hU', Fin.forall_fin_one, hk, hF, List.not_mem_nil, false_imp_iff, imp_true_iff,
    and_true, Nat.cast_eq_one]
  by_cases hP : ((boolEquiv X.n x).card : ℤ) = s ∧ (costOf X.κ (boolEquiv X.n x) : ℤ) = h ∧
      kInd X.G (boolEquiv X.n x : Set (Fin X.n)) = 1
  · simp only [hP, and_self, if_true, true_and]
    rw [z_sum]
    unfold eX
    congr 1
    exact if_congr Iff.rfl rfl rfl
  · rw [if_neg (fun h' => hP ⟨h'.1, h'.2.1, h'.2.2.1⟩)]
    simp only [hP, if_false, Finset.sum_const_zero, zero_mul]

lemma eX_le (x : Fin X.n → Bool) : eX X D x ≤ D * X.n := by
  unfold eX
  calc ∑ v, (if x v then min (cnt X x v) D else 0) ≤ ∑ _v : Fin X.n, D :=
        Finset.sum_le_sum fun v _ => by split_ifs <;> omega
    _ = D * X.n := by simp [mul_comm]

lemma eX_eq (x : Fin X.n → Bool) :
    eX X D x = ∑ v ∈ boolEquiv X.n x, SRDense.dD X D (boolEquiv X.n x) v := by
  unfold eX SRDense.dD
  rw [show (boolEquiv X.n x) = Finset.univ.filter fun v => x v = true from rfl, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← show (boolEquiv X.n x) = Finset.univ.filter fun v => x v = true from rfl, ← cnt_eq]

lemma count_eq (s h : ℤ) (i : ℕ) :
    (SRDense.count X D σ ρ s h i : ℚ) =
      ∑ j2 ∈ Finset.Icc 1 (D * X.n + 1),
        nu (D * X.n) i j2 * (SRDense.data X D σ ρ j2).Phi s h (fun _ => 1) := by
  classical
  simp only [phi_eq]
  rw [ConnCommon.interp1 Finset.univ _ (eX X D) (D * X.n) i (fun x _ => eX_le X D x)]
  rw [SRDense.count, card_filter_eq_sum]
  refine (Equiv.sum_comp (boolEquiv X.n) _).symm.trans ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  have hd : ∀ v, SRDense.dD X D (boolEquiv X.n x) v = min (cnt X x v) D := by
    intro v; unfold SRDense.dD; rw [cnt_eq]
  have hc : (kInd X.G (boolEquiv X.n x : Set (Fin X.n)) = 1) ↔ X.Conn (boolEquiv X.n x) := by
    rw [VGraph.Conn, kInd_eq_one_iff]
  have hmem : ∀ v, v ∈ boolEquiv X.n x ↔ x v = true := by intro v; simp [boolEquiv]
  have hcond : ((∀ v ∈ boolEquiv X.n x, SRDense.dD X D (boolEquiv X.n x) v ∈ σ v) ∧
      ∀ v ∉ boolEquiv X.n x, SRDense.dD X D (boolEquiv X.n x) v ∈ ρ v) ↔ condX X D σ ρ x := by
    unfold condX
    simp only [hd, hmem]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun v hv => h2 v (by simp [hv])⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun v hv => h2 v (by simpa using hv)⟩
  rw [← eX_eq]
  by_cases he : eX X D x = i
  · rw [if_pos he]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨h1, h2, -, h3, h4, h5⟩
      exact ⟨h1, h2, hc.mpr h3, hcond.mp ⟨h4, h5⟩⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, he, hc.mp h3, hcond.mpr h4⟩
  · rw [if_neg he, if_neg]
    exact fun h' => he h'.2.2.1

/-! ## Sizes -/

lemma gv_card (v : Fin X.n) : (SRDense.gv X D σ ρ j2 v).scope.card = D + 1 := by
  show (insert (SRDense.xv X D v) (Finset.univ.image (SRDense.zv X D v))).card = D + 1
  rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (zv_inj X D v)]
  · simp
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun j h => xv_ne_zv X D v v j h.symm

lemma S_eq : (SRDense.data X D σ ρ j2).S = (2 * D + 3) * X.n := by
  show (D + 1) * X.n + (((List.finRange X.n).map (SRDense.gv X D σ ρ j2)).map
    fun c => c.scope.card).sum + ∑ _i : Fin 1, X.n + 0 = (2 * D + 3) * X.n
  rw [List.map_map]
  have : ((fun c : BoolConstraint ((D + 1) * X.n) ℚ => c.scope.card) ∘ SRDense.gv X D σ ρ j2) =
      fun _ => D + 1 := by
    funext v; exact gv_card X D σ ρ j2 v
  rw [this]; simp; ring

lemma disj_card (v : Fin X.n) (j : Fin D) (A : List (Fin X.n)) (hA : A.length = j.val + 1) :
    (SRDense.disj X D v j A).scope.card ≤ D + 1 := by
  show (insert (SRDense.zv X D v j) (A.map (SRDense.xv X D)).toFinset).card ≤ D + 1
  refine (Finset.card_insert_le _ _).trans ?_
  have := (A.map (SRDense.xv X D)).toFinset_card_le
  simp only [List.length_map] at this
  have := j.isLt
  omega

lemma mem_disjs (c : BoolConstraint ((D + 1) * X.n) ℚ) (hc : c ∈ SRDense.disjs X D) :
    ∃ v j A, A.length = (j : Fin D).val + 1 ∧ c = SRDense.disj X D v j A := by
  unfold SRDense.disjs at hc
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
    List.mem_sublistsLen] at hc
  obtain ⟨v, j, A, ⟨-, hA⟩, rfl⟩ := hc
  exact ⟨v, j, A, hA, rfl⟩

lemma zeroOne : (SRDense.data X D σ ρ j2).Dk.ZeroOne (D + 1) := by
  intro c hc
  obtain ⟨v, j, A, hA, rfl⟩ := mem_disjs X D c hc
  refine ⟨disj_card X D v j A hA, fun b => ?_⟩
  simp only [SRDense.disj, bcOf]
  split_ifs <;> simp

lemma disjs_len (hn : 1 ≤ X.n) : (SRDense.disjs X D).length ≤ X.n * (D * X.n ^ D) := by
  unfold SRDense.disjs
  rw [List.length_flatMap]
  refine (sum_map_le _ _ (D * X.n ^ D) fun v _ => ?_).trans (by simp)
  rw [List.length_flatMap]
  refine (sum_map_le _ _ (X.n ^ D) fun j _ => ?_).trans (by simp)
  rw [List.length_map, List.length_sublistsLen]
  have h1 : (SigmaRho.nbrs X v).length ≤ X.n := by
    unfold SigmaRho.nbrs
    exact (List.length_filter_le _ _).trans (by simp)
  have h2 := j.isLt
  calc ((SigmaRho.nbrs X v).length).choose (j.val + 1) ≤ (SigmaRho.nbrs X v).length ^ (j.val + 1) :=
        Nat.choose_le_pow _ _
    _ ≤ X.n ^ (j.val + 1) := Nat.pow_le_pow_left h1 _
    _ ≤ X.n ^ D := Nat.pow_le_pow_right hn (by omega)

lemma ratBits_int (z : ℤ) : ratBits (z : ℚ) ≤ z.natAbs + 2 := by
  have := size_le_self z.natAbs
  simp [ratBits, intBits]
  omega

lemma gam_nat (hj : 1 ≤ j2) (v : Fin X.n) (b : Bool) (a : ℕ) :
    ∃ g : ℕ, g ≤ j2 ^ D ∧ SRDense.gam X D σ ρ (j2 : ℚ) v b a = g := by
  unfold SRDense.gam
  have h1 : 1 ≤ j2 ^ D := Nat.one_le_pow _ _ hj
  split_ifs with h
  · exact ⟨j2 ^ a, Nat.pow_le_pow_right hj h, by push_cast; ring⟩
  · exact ⟨0, by omega, by simp⟩
  · exact ⟨1, h1, by simp⟩
  · exact ⟨0, by omega, by simp⟩
  · exact ⟨0, by omega, by simp⟩

lemma ratBits_ite {R : ℕ} (p : Prop) [Decidable p] {x y : ℚ} (hx : ratBits x ≤ R)
    (hy : ratBits y ≤ R) : ratBits (if p then x else y) ≤ R := by
  split_ifs <;> assumption

lemma ratBits_gsub (hj : 1 ≤ j2) (v : Fin X.n) (b b' : Bool) (a a' : ℕ) :
    ratBits (SRDense.gam X D σ ρ (j2 : ℚ) v b a - SRDense.gam X D σ ρ (j2 : ℚ) v b' a') ≤
      j2 ^ D + 2 := by
  obtain ⟨g1, h1, e1⟩ := gam_nat X D σ ρ j2 hj v b a
  obtain ⟨g2, h2, e2⟩ := gam_nat X D σ ρ j2 hj v b' a'
  rw [e1, e2, show ((g1 : ℚ) - g2) = (((g1 : ℤ) - g2 : ℤ) : ℚ) by push_cast; ring]
  refine (ratBits_int _).trans ?_
  omega

lemma ratBits_gv (hj : 1 ≤ j2) (v : Fin X.n) (b) :
    ratBits ((SRDense.gv X D σ ρ j2 v).f b) ≤ j2 ^ D + 2 := by
  simp only [SRDense.gv, bcOf]
  exact ratBits_ite _ (ratBits_gsub X D σ ρ j2 hj v _ _ _ _) (by rw [ratBits_zero]; omega)

lemma ck_bound (C : ℕ) (hn : 1 ≤ X.n) :
    ((SRDense.disjs X D).map boolConsLen).sum ≤
      D * (2 * D + 2 + 3 * 2 ^ (D + 1)) * ((2 * D + 3) * X.n) ^ (C + D + 3) := by
  set N := (2 * D + 3) * X.n with hNdef
  have hN : 1 ≤ N := by nlinarith
  have hXN : (D + 1) * X.n ≤ N := by nlinarith
  have hnN : X.n ≤ N := by nlinarith
  refine (sum_map_le _ _ ((D + 1) * (N + 1) + 2 ^ (D + 1) * 3) fun c hc => ?_).trans ?_
  · obtain ⟨v, j, A, hA, rfl⟩ := mem_disjs X D c hc
    refine (ConnTools.boolConsLen_le _ (D + 1) 3 (disj_card X D v j A hA)
      (fun x => by simp only [SRDense.disj, bcOf]; exact ratBits_ite01 _)).trans ?_
    have := Nat.mul_le_mul_left (D + 1) (Nat.add_le_add_right hXN 1)
    omega
  · have hper : (D + 1) * (N + 1) + 2 ^ (D + 1) * 3 ≤ (2 * D + 2 + 3 * 2 ^ (D + 1)) * N := by
      have := Nat.mul_le_mul_left (2 ^ (D + 1) * 3) hN
      have := Nat.mul_le_mul_left (D + 1) hN
      nlinarith
    calc (SRDense.disjs X D).length * ((D + 1) * (N + 1) + 2 ^ (D + 1) * 3)
        ≤ (X.n * (D * X.n ^ D)) * ((2 * D + 2 + 3 * 2 ^ (D + 1)) * N) :=
          Nat.mul_le_mul (disjs_len X D hn) hper
      _ ≤ (N * (D * N ^ D)) * ((2 * D + 2 + 3 * 2 ^ (D + 1)) * N) := by
          gcongr
      _ = D * (2 * D + 2 + 3 * 2 ^ (D + 1)) * N ^ (D + 2) := by ring
      _ ≤ D * (2 * D + 2 + 3 * 2 ^ (D + 1)) * N ^ (C + D + 3) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN (by omega))

theorem corSigmaRhoDenseR : CorSigmaRhoDenseR := by
  intro D C hD hC
  refine ⟨C + 2 * D + 3 + (2 * (D + 1) + 2 ^ (D + 1) * 3 + 16 + 0 + D * (2 * D + 2 + 3 * 2 ^ (D + 1))),
    fun X σ ρ hκ => ?_⟩
  refine ⟨fun s h i _ => count_eq X D σ ρ s h i, fun j2 hj1 hj2 =>
    ⟨S_eq X D σ ρ j2, zeroOne X D σ ρ j2, fun hn => ?_⟩⟩
  have hS := S_eq X D σ ρ j2
  have hN : 2 ≤ (2 * D + 3) * X.n := by nlinarith
  have hj2N : j2 ≤ (2 * D + 3) * X.n := by nlinarith
  have hnN : X.n ≤ (2 * D + 3) * X.n := by nlinarith
  have hcons : ∀ c ∈ (SRDense.data X D σ ρ j2).Dk.D.I.cons,
      c.scope.card ≤ D + 1 ∧ ∀ x, ratBits (c.f x) ≤ j2 ^ D + 2 := by
    show ∀ c ∈ (List.finRange X.n).map (SRDense.gv X D σ ρ j2), _
    intro c hc
    rw [List.mem_map] at hc
    obtain ⟨v, -, rfl⟩ := hc
    exact ⟨(gv_card X D σ ρ j2 v).le, fun x => ratBits_gv X D σ ρ j2 hj1 v x⟩
  refine ⟨le_rfl, fun c hc => (hcons c hc).1, xv_inj X D, fun v => ?_, ?_⟩
  · rw [hS]; exact (hκ v).trans (Nat.pow_le_pow_left hnN C)
  · rw [hS]
    have hE := encLen_bound (SRDense.data X D σ ρ j2) ((2 * D + 3) * X.n) (D + 1) (j2 ^ D + 2)
      (C + D) 0 (D * (2 * D + 2 + 3 * 2 ^ (D + 1))) (by omega) ?_ ?_ ?_ ?_ hcons ?_ ?_ ?_ ?_ ?_
    · refine absorb hN (hE.trans ?_)
      have hP : j2 ^ D ≤ ((2 * D + 3) * X.n) ^ D := Nat.pow_le_pow_left hj2N D
      have hP1 : 1 ≤ ((2 * D + 3) * X.n) ^ D := Nat.one_le_pow _ _ (by omega)
      rw [show ((2 * D + 3) * X.n) ^ (C + 2 * D + 3) =
          ((2 * D + 3) * X.n) ^ D * ((2 * D + 3) * X.n) ^ (C + D + 3) by rw [← pow_add]; ring_nf]
      generalize ((2 * D + 3) * X.n) ^ D = P at hP hP1
      generalize ((2 * D + 3) * X.n) ^ (C + D + 3) = M
      generalize D * (2 * D + 2 + 3 * 2 ^ (D + 1)) = KC
      generalize 2 ^ (D + 1) = Q
      have e1 : Q * (j2 ^ D + 2) ≤ Q * 3 * P := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
      have e2 : (2 * (D + 1) + 16 + KC) ≤ (2 * (D + 1) + 16 + KC) * P := Nat.le_mul_of_pos_right _ hP1
      have e3 : 2 * (D + 1) + Q * (j2 ^ D + 2) + 16 + 0 + KC ≤ (2 * (D + 1) + Q * 3 + 16 + 0 + KC) * P := by
        have : (2 * (D + 1) + Q * 3 + 16 + 0 + KC) * P = (2 * (D + 1) + 16 + KC) * P + Q * 3 * P := by ring
        omega
      calc (2 * (D + 1) + Q * (j2 ^ D + 2) + 16 + 0 + KC) * M
          ≤ (2 * (D + 1) + Q * 3 + 16 + 0 + KC) * P * M := Nat.mul_le_mul_right _ e3
        _ = _ := by ring
    · show (D + 1) * X.n ≤ _; nlinarith
    · omega
    · intro i; exact hnN
    · exact hnN
    · show ((List.finRange X.n).map (SRDense.gv X D σ ρ j2)).length ≤ _; simpa using hnN
    · show ([] : List (Clause ((D + 1) * X.n))).length ≤ _; simp
    · intro v; exact (hκ v).trans ((Nat.pow_le_pow_left hnN C).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
    · simp [SRDense.data]
    · exact ck_bound X D C hn

end PaperII.Batch3.SRDenseProof

#print axioms PaperII.Batch3.SRDenseProof.corSigmaRhoDenseR
