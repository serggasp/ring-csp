/-
Paper II, `thm:directed`, reduction form: towards `PaperII.Batch2.ThmDirectedR`.
Does not depend on `TandonHyp`.

Decomposition (`thmDirectedR_of`): `ThmDirectedR` follows from
* `DirIdentity pr` for the five properties: `P_Π = post Π (Z ∘ inst Π)` (the counting identities
  of the proof of thm:directed, lem:reciprocity and the interpolation);
* `DirBounds`: class membership, encoding length, `n0`, `m0`, `r` of the instances;
* `dirGrid` (proved here): the number of grid points.
-/
import PaperII.Proofs.Components

namespace PaperII.Batch2.DirectedProof

open PaperII PaperII.Batch1 PaperII.Batch2 PaperII.Batch2.Comp PaperII.Batch2.ComponentsProof

/-! ## The decomposition -/

/-- The identity part of `ThmDirectedR` for the property `pr`. -/
def DirIdentity (pr : DirProp) : Prop :=
  ∀ (t : ℕ) (Dd : DirData t), Dd.PPi pr = Dir.post Dd pr (fun q p qq => (Dir.inst Dd pr q p qq).Z)

/-- The bounds part of `ThmDirectedR`. -/
def DirBounds : Prop :=
  ∀ B c : ℕ, 1 ≤ B → ∃ c' : ℕ, ∀ (t : ℕ) (Dd : DirData t), Dd.D.Arity B →
    Dd.encLen ≤ Dd.S ^ c → ∀ pr : DirProp,
    ∀ (q : Fin t → ℕ) (p qq : ℕ), (∀ i, 1 ≤ q i ∧ q i ≤ Dd.D.nv i + 1) → p ≤ Dd.nH →
      qq ≤ Dd.nH + 2 →
      (Dir.inst Dd pr q p qq).InClass (max (B + 1) 8) 1 ∧
      (Dir.inst Dd pr q p qq).encLen ≤ (Dir.inst Dd pr q p qq).n0 ^ c' ∧
      (Dir.inst Dd pr q p qq).n0 = Comp.base Dd.D + (4 * Dd.nH + 3) + Dd.S ∧
      (Dir.inst Dd pr q p qq).m0 ≤ Dd.D.clauses.length + Dd.nH + 2 * Dd.D.m + 3 * Dd.mH ∧
      (Dir.inst Dd pr q p qq).r ≤ Dd.S + 1

/-- **The number of grid points.** -/
theorem dirGrid {t : ℕ} (Dd : DirData t) :
    ((∏ i, (Dd.D.nv i + 1) : ℕ) * ((Dd.nH + 1) ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((t + 2) * ell Dd.S) := by
  have hS : Dd.D.n + Dd.nH ≤ Dd.S := by
    unfold DirData.S ComponentRCSPInstance.S; omega
  have h2 : Dd.S + 2 ≤ 2 ^ ell Dd.S := Nat.le_pow_clog (by norm_num) _
  have h : ∀ i, Dd.D.nv i + 1 ≤ 2 ^ ell Dd.S := by
    intro i; have := nv_le_n Dd.D i; omega
  have hH : Dd.nH + 1 ≤ 2 ^ ell Dd.S := by omega
  have : (∏ i, (Dd.D.nv i + 1) : ℕ) * (Dd.nH + 1) ^ 2 ≤ 2 ^ ((t + 2) * ell Dd.S) := by
    calc (∏ i, (Dd.D.nv i + 1) : ℕ) * (Dd.nH + 1) ^ 2
        ≤ (∏ _i : Fin t, 2 ^ ell Dd.S) * (2 ^ ell Dd.S) ^ 2 :=
          Nat.mul_le_mul (Finset.prod_le_prod fun i _ => h i) (Nat.pow_le_pow_left hH 2)
      _ = 2 ^ ((t + 2) * ell Dd.S) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_mul,
            ← pow_add]
          ring_nf
  exact_mod_cast this

/-! ## Bounds: generic versions of the size lemmas of `Components.lean` -/

section generic

variable {t : ℕ} (D : ComponentRCSPInstance t) {N : ℕ} (h : base D ≤ N)

lemma length_edgeCmps' : (edgeCmps D h).length = 2 * D.m := by
  unfold edgeCmps ComponentRCSPInstance.m
  rw [List.length_flatMap, Finset.mul_sum, Fin.sum_univ_def]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [List.length_flatMap]
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd]
  rw [List.map_const', List.sum_replicate, smul_eq_mul, length_edgeList]
  ring

lemma length_baseCmps : (baseCmps D h).length = D.clauses.length + 2 * D.m := by
  unfold baseCmps
  rw [List.length_append, List.length_map, length_edgeCmps']

lemma length_baseFurther : (baseFurther D h).length ≤ D.S + 1 := by
  unfold baseFurther ComponentRCSPInstance.S ComponentRCSPInstance.n
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil,
    List.length_finRange, List.length_flatMap]
  have h1 := length_filter_le_sum D.I.cons
  have h2 : ((List.finRange t).map fun i => (D.nv i)).sum = ∑ i, D.nv i :=
    (Fin.sum_univ_def _).symm
  rw [h2]
  unfold BoolInst.totalWidth
  omega

lemma card_scope_le' (B : ℕ) (hB : D.Arity B) (c : OrderConstraint N ℚ)
    (hc : c ∈ baseFurther D h) : c.scope.card ≤ max (B + 1) 5 := by
  unfold baseFurther at hc
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_finRange, true_and] at hc
  rcases hc with ((⟨c0, hc0, rfl⟩ | rfl) | ⟨x, rfl⟩) | ⟨i, v, rfl⟩
  · show (c0.scope.image (ixX D h) ∪ {ixBot D h}).card ≤ _
    have := hB c0 (List.mem_filter.1 hc0).1
    have := Finset.card_union_le (c0.scope.image (ixX D h)) {ixBot D h}
    have := Finset.card_image_le (s := c0.scope) (f := ixX D h)
    simp only [Finset.card_singleton] at *
    omega
  · show ({ixBot D h} : Finset _).card ≤ _
    simp
  · show ({ixX D h x, ixXb D h x} : Finset _).card ≤ _
    have := Finset.card_le_two (a := ixX D h x) (b := ixXb D h x)
    omega
  · show ({ixX D h (D.var i v), ixBot D h, ixTop D h i, ixSm D h i v,
      ixSp D h i v} : Finset _).card ≤ _
    have := Finset.card_le_five (a := ixX D h (D.var i v)) (b := ixBot D h)
      (c := ixTop D h i) (d := ixSm D h i v) (e := ixSp D h i v)
    omega

lemma value_le' (c : OrderConstraint N ℚ) (hc : c ∈ baseFurther D h)
    (a : c.scope → ℤ) : ratBits (c.f a) ≤ ComponentRCSPInstance.encLen D + 3 := by
  have hE := sum_cons_le D
  unfold baseFurther at hc
  simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_finRange, true_and] at hc
  rcases hc with ((⟨c0, hc0, rfl⟩ | rfl) | ⟨x, rfl⟩) | ⟨i, v, rfl⟩
  · show ratBits (c0.f _) ≤ _
    have h2 := List.le_sum_of_mem (List.mem_map_of_mem (f := boolConsLen)
      (List.mem_filter.1 hc0).1)
    refine (ratBits_le_boolConsLen c0 _).trans ?_
    omega
  · show ratBits (((D.I.cons.filter fun c => ¬ c.scope.Nonempty).map
      fun c => c.f fun _ => false).prod) ≤ _
    refine (ratBits_prod_le _).trans ?_
    have h1 : (((D.I.cons.filter fun c => ¬ c.scope.Nonempty).map
        fun c => c.f fun _ => false).map ratBits).sum ≤
        ((D.I.cons.filter fun c => ¬ c.scope.Nonempty).map boolConsLen).sum := by
      rw [List.map_map]
      exact List.sum_le_sum fun c _ => ratBits_le_boolConsLen c _
    have h2 : ((D.I.cons.filter fun c => ¬ c.scope.Nonempty).map boolConsLen).sum ≤
        (D.I.cons.map boolConsLen).sum :=
      List.Sublist.sum_le_sum (List.filter_sublist.map _) fun _ _ => Nat.zero_le _
    omega
  · unfold negCons ocOfLt; dsimp only
    exact (ratBits_ite_le _).trans (by omega)
  · unfold vertCons ocOfLt; dsimp only
    exact (ratBits_ite_le _).trans (by omega)

end generic

/-! ## Bounds for the instances of thm:directed -/

section bounds

variable {t : ℕ} (Dd : DirData t)

lemma one_le_nH : 1 ≤ Dd.nH := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) Dd.r.isLt)

lemma card_le_seven {α : Type*} [DecidableEq α] (a b c d e f g : α) :
    ({a, b, c, d, e, f, g} : Finset α).card ≤ 7 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_six)

lemma card_le_eight {α : Type*} [DecidableEq α] (a b c d e f g k : α) :
    ({a, b, c, d, e, f, g, k} : Finset α).card ≤ 8 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (card_le_seven _ _ _ _ _ _ _))

variable {N : ℕ} (h : base Dd.D + (4 * Dd.nH + 3) ≤ N)

lemma vtx_scope_le (pr : DirProp) (v : Fin Dd.nH) : (Dir.vtxCons Dd h pr v).scope.card ≤ 8 := by
  unfold Dir.vtxCons
  cases pr
  · exact (Finset.card_le_five).trans (by norm_num)
  · exact card_le_eight _ _ _ _ _ _ _ _
  · exact card_le_eight _ _ _ _ _ _ _ _
  · dsimp only
    split
    · exact (Finset.card_le_six).trans (by norm_num)
    · exact (Finset.card_le_five).trans (by norm_num)
  · dsimp only
    split
    · exact card_le_seven _ _ _ _ _ _ _ |>.trans (by norm_num)
    · exact (Finset.card_le_five).trans (by norm_num)

lemma ratBits_vals (x : ℚ) (hx : x = -1 ∨ x = 0 ∨ x = 1) : ratBits x ≤ 3 := by
  rcases hx with rfl | rfl | rfl <;> simp [ratBits, intBits]

/-- All values in `{-1, 0, 1}`. -/
def Vals {M : ℕ} (c : OrderConstraint M ℚ) : Prop := ∀ a, c.f a = -1 ∨ c.f a = 0 ∨ c.f a = 1

lemma vals_ocOfLt {M : ℕ} (s : Finset (Fin M)) (g : (Fin M → Fin M → Bool) → ℚ)
    (hg : ∀ lt, g lt = -1 ∨ g lt = 0 ∨ g lt = 1) : Vals (ocOfLt s g) := fun a => hg _

lemma vtx_vals (pr : DirProp) (v : Fin Dd.nH) : Vals (Dir.vtxCons Dd h pr v) := by
  unfold Dir.vtxCons
  cases pr
  · exact vals_ocOfLt _ _ fun lt => by split_ifs <;> simp
  · exact vals_ocOfLt _ _ fun lt => by split_ifs <;> simp
  · exact vals_ocOfLt _ _ fun lt => by split_ifs <;> simp
  · dsimp only
    split
    · exact vals_ocOfLt _ _ fun lt => by split_ifs <;> simp
    · exact vals_ocOfLt _ _ fun lt => by split_ifs <;> simp
  · dsimp only
    split
    · exact vals_ocOfLt _ _ fun lt => by split_ifs <;> simp
    · exact vals_ocOfLt _ _ fun lt => by split_ifs <;> simp

lemma vtx_value (pr : DirProp) (v : Fin Dd.nH) (a : (Dir.vtxCons Dd h pr v).scope → ℤ) :
    ratBits ((Dir.vtxCons Dd h pr v).f a) ≤ 3 :=
  ratBits_vals _ (vtx_vals Dd h pr v a)

lemma length_arcCmps (pr : DirProp) : (Dir.arcCmps Dd h pr).length ≤ 3 * Dd.mH := by
  unfold Dir.arcCmps DirData.mH
  rw [List.length_flatMap]
  have : ∀ x ∈ (@arcList _ Dd.H Dd.decH), (fun e : Fin Dd.nH × Fin Dd.nH =>
      ((⟨Dir.ixB Dd h e.1, Dir.ixA Dd h e.2, decide (pr = .acyclic)⟩ : Comparison N) ::
        (if pr = .cyclic ∨ pr = .strong then
          [⟨Dir.ixGm Dd h e.1, Dir.ixGp Dd h e.2, false⟩, ⟨Dir.ixGm Dd h e.2, Dir.ixGp Dd h e.1, false⟩]
        else [])).length) x ≤ 3 := by
    intro x _
    simp only [List.length_cons]
    split <;> simp
  refine (sum_map_le _ _ 3 fun x hx => ?_).trans (by rw [mul_comm])
  simpa using this x hx

lemma length_sepCmps (pr : DirProp) : (Dir.sepCmps Dd h pr).length ≤ Dd.nH := by
  unfold Dir.sepCmps
  split
  · rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  · simp

lemma length_arcList : Dd.mH ≤ Dd.nH ^ 2 := by
  unfold DirData.mH arcList
  refine (List.length_filter_le _ _).trans ?_
  exact (List.length_product (List.finRange Dd.nH) (List.finRange Dd.nH)).le.trans (by simp [sq])

end bounds

section inst

variable {t : ℕ} (Dd : DirData t) (pr : DirProp) (q : Fin t → ℕ) (p qq : ℕ)

lemma extHi_le (hp : p ≤ Dd.nH) (hqq : qq ≤ Dd.nH + 2) (o : ℕ) :
    Dir.extHi Dd pr p qq o ≤ Dd.nH + 3 := by
  unfold Dir.extHi
  cases pr <;> simp only <;> split_ifs <;> omega

lemma extLo_le (hp : p ≤ Dd.nH) (hqq : qq ≤ Dd.nH + 2) (o : ℕ) :
    Dir.extLo Dd pr p qq o ≤ Dd.nH + 3 := by
  unfold Dir.extLo
  cases pr <;> simp only <;> split_ifs <;> omega

lemma hN : base Dd.D + (4 * Dd.nH + 3) ≤ Dir.n0 Dd := Nat.le_add_right _ _

lemma n0_eq : Dir.n0 Dd = base Dd.D + (4 * Dd.nH + 3) + (Dd.D.S + Dd.nH) := rfl

lemma inst_hi_le (hq : ∀ i, 1 ≤ q i ∧ q i ≤ Dd.D.nv i + 1) (hp : p ≤ Dd.nH)
    (hqq : qq ≤ Dd.nH + 2) (x : Fin (Dir.n0 Dd)) :
    (Dir.inst Dd pr q p qq).hi x ≤ Dir.n0 Dd := by
  show (if (x : ℕ) < base Dd.D then baseHi Dd.D q x else Dir.extHi Dd pr p qq (x - base Dd.D)) ≤ _
  split_ifs with hx
  · have h1 := hi_le Dd.D q hq ⟨x, by unfold Comp.n0; omega⟩
    have h2 : Comp.n0 Dd.D = base Dd.D + Dd.D.S := rfl
    have h3 := n0_eq Dd; simp only at h1; omega
  · have := extHi_le Dd pr p qq hp hqq (x - base Dd.D)
    have h3 := n0_eq Dd; omega

lemma inst_lo_le (hq : ∀ i, 1 ≤ q i ∧ q i ≤ Dd.D.nv i + 1) (hp : p ≤ Dd.nH)
    (hqq : qq ≤ Dd.nH + 2) (x : Fin (Dir.n0 Dd)) :
    (Dir.inst Dd pr q p qq).lo x ≤ Dir.n0 Dd := by
  show (if (x : ℕ) < base Dd.D then baseLo Dd.D q x else Dir.extLo Dd pr p qq (x - base Dd.D)) ≤ _
  split_ifs with hx
  · have h0 := lo_le_hi Dd.D q hq ⟨x, by unfold Comp.n0; omega⟩
    have h1 := hi_le Dd.D q hq ⟨x, by unfold Comp.n0; omega⟩
    have h2 : Comp.n0 Dd.D = base Dd.D + Dd.D.S := rfl
    have h3 := n0_eq Dd; simp only at h0 h1; omega
  · have := extLo_le Dd pr p qq hp hqq (x - base Dd.D)
    have h3 := n0_eq Dd; omega

lemma inst_m0_le : (Dir.inst Dd pr q p qq).m0 ≤
    Dd.D.clauses.length + Dd.nH + 2 * Dd.D.m + 3 * Dd.mH := by
  show (baseCmps Dd.D (Dir.base_le Dd (hN Dd)) ++ Dir.arcCmps Dd (hN Dd) pr ++
    Dir.sepCmps Dd (hN Dd) pr).length ≤ _
  rw [List.length_append, List.length_append, length_baseCmps]
  have := length_arcCmps Dd (hN Dd) pr
  have := length_sepCmps Dd (hN Dd) pr
  omega

lemma inst_r_le : (Dir.inst Dd pr q p qq).r ≤ Dd.S + 1 := by
  show (baseFurther Dd.D (Dir.base_le Dd (hN Dd)) ++
    (List.finRange Dd.nH).map (Dir.vtxCons Dd (hN Dd) pr)).length ≤ _
  rw [List.length_append, List.length_map, List.length_finRange]
  have := length_baseFurther Dd.D (Dir.base_le Dd (hN Dd))
  unfold DirData.S
  omega

lemma inst_scope_le (B : ℕ) (hB : Dd.D.Arity B) (c : OrderConstraint (Dir.n0 Dd) ℚ)
    (hc : c ∈ (Dir.inst Dd pr q p qq).further) : c.scope.card ≤ max (B + 1) 8 := by
  have hc' : c ∈ baseFurther Dd.D (Dir.base_le Dd (hN Dd)) ++
      (List.finRange Dd.nH).map (Dir.vtxCons Dd (hN Dd) pr) := hc
  rcases List.mem_append.1 hc' with hc | hc
  · exact (card_scope_le' Dd.D _ B hB c hc).trans (max_le_max le_rfl (by norm_num))
  · obtain ⟨v, _, rfl⟩ := List.mem_map.1 hc
    exact (vtx_scope_le Dd _ pr v).trans (le_max_right _ _)

lemma inst_value_le (c : OrderConstraint (Dir.n0 Dd) ℚ)
    (hc : c ∈ (Dir.inst Dd pr q p qq).further) (a : c.scope → ℤ) :
    ratBits (c.f a) ≤ ComponentRCSPInstance.encLen Dd.D + 3 := by
  have hc' : c ∈ baseFurther Dd.D (Dir.base_le Dd (hN Dd)) ++
      (List.finRange Dd.nH).map (Dir.vtxCons Dd (hN Dd) pr) := hc
  rcases List.mem_append.1 hc' with hc | hc
  · exact value_le' Dd.D _ c hc a
  · obtain ⟨v, _, rfl⟩ := List.mem_map.1 hc
    exact (vtx_value Dd _ pr v a).trans (by omega)

lemma inst_box_card_le (hq : ∀ i, 1 ≤ q i ∧ q i ≤ Dd.D.nv i + 1) (hp : p ≤ Dd.nH)
    (hqq : qq ≤ Dd.nH + 2) (s : Finset (Fin (Dir.inst Dd pr q p qq).n0)) :
    (Fintype.piFinset fun x : ↥s => Finset.Icc ((Dir.inst Dd pr q p qq).lo x : ℤ)
      ((Dir.inst Dd pr q p qq).hi x)).card ≤ (Dir.n0 Dd + 1) ^ s.card := by
  rw [Fintype.card_piFinset]
  calc ∏ x : ↥s, (Finset.Icc ((Dir.inst Dd pr q p qq).lo x : ℤ) ((Dir.inst Dd pr q p qq).hi x)).card
      ≤ ∏ _x : ↥s, (Dir.n0 Dd + 1) := Finset.prod_le_prod fun x _ => by
        rw [Int.card_Icc]
        have := inst_hi_le Dd pr q p qq hq hp hqq (x : Fin (Dir.inst Dd pr q p qq).n0)
        omega
    _ = (Dir.n0 Dd + 1) ^ s.card := by simp

theorem inst_encLen_le (B c : ℕ) (hB : Dd.D.Arity B) (hS : Dd.encLen ≤ Dd.S ^ c)
    (hq : ∀ i, 1 ≤ q i ∧ q i ≤ Dd.D.nv i + 1) (hp : p ≤ Dd.nH) (hqq : qq ≤ Dd.nH + 2) :
    (Dir.inst Dd pr q p qq).encLen ≤ (Dir.n0 Dd) ^ (2 * (B + c + 13)) := by
  obtain ⟨E, hEdef⟩ : ∃ E, E = ComponentRCSPInstance.encLen Dd.D := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = Dir.n0 Dd + 1 := ⟨_, rfl⟩
  have hH1 := one_le_nH Dd
  have hN7 : 7 ≤ Dir.n0 Dd := by have h3 := n0_eq Dd; omega
  have hA3 : 3 ≤ A := by omega
  have hSn : Dd.S ≤ Dir.n0 Dd := by have h3 := n0_eq Dd; unfold DirData.S at *; omega
  have hEnc : Dd.encLen ≤ A ^ c := hS.trans (Nat.pow_le_pow_left (by omega) c)
  have hEc : E ≤ A ^ c := by
    have : ComponentRCSPInstance.encLen Dd.D ≤ Dd.encLen := by unfold DirData.encLen; omega
    omega
  have hHc : Dd.nH ^ 2 ≤ A ^ c := by
    have : Dd.nH ^ 2 ≤ Dd.encLen := by unfold DirData.encLen; omega
    omega
  have hHle : Dd.nH ≤ Dd.nH ^ 2 := by nlinarith
  have hmH := length_arcList Dd
  have hsize : Nat.size (Dir.n0 Dd) ≤ Dir.n0 Dd := Nat.size_le.2 Nat.lt_two_pow_self
  have T2 : (∑ x : Fin (Dir.n0 Dd), (Nat.size ((Dir.inst Dd pr q p qq).lo x) + Nat.size ((Dir.inst Dd pr q p qq).hi x))) ≤ 2 * A ^ 2 := by
    calc (∑ x : Fin (Dir.n0 Dd), (Nat.size ((Dir.inst Dd pr q p qq).lo x) + Nat.size ((Dir.inst Dd pr q p qq).hi x)))
        ≤ ∑ _x : Fin (Dir.n0 Dd), 2 * A := Finset.sum_le_sum fun x _ => by
          have h1 := Nat.size_le_size (inst_lo_le Dd pr q p qq hq hp hqq x)
          have h2 := Nat.size_le_size (inst_hi_le Dd pr q p qq hq hp hqq x)
          omega
      _ ≤ 2 * A ^ 2 := by simp [hA]; nlinarith
  have T3 : (Dir.inst Dd pr q p qq).m0 * (Nat.size (Dir.n0 Dd) + 2) ≤ 14 * A ^ (c + 1) := by
    have h0 := inst_m0_le Dd pr q p qq
    have h1 := m_le Dd.D
    have h2 := sum_sq_le Dd.D
    have h3 := clauses_le Dd.D
    calc (Dir.inst Dd pr q p qq).m0 * (Nat.size (Dir.n0 Dd) + 2) ≤ (7 * A ^ c) * (2 * A) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 14 * A ^ (c + 1) := by ring
  have hper : ∀ cc ∈ (Dir.inst Dd pr q p qq).further, cc.scope.card * (Nat.size (Dir.inst Dd pr q p qq).n0 + 1) +
      ∑ a ∈ Fintype.piFinset (fun x : ↥cc.scope => Finset.Icc ((Dir.inst Dd pr q p qq).lo x : ℤ) ((Dir.inst Dd pr q p qq).hi x)),
        ratBits (cc.f a) ≤ 2 * A ^ (B + 9) + A ^ (B + c + 8) := by
    intro cc hcc
    have hcard' : cc.scope.card ≤ B + 8 :=
      (inst_scope_le Dd pr q p qq B hB cc hcc).trans (max_le (by omega) (by omega))
    have hval := inst_value_le Dd pr q p qq cc hcc
    have hbox := inst_box_card_le Dd pr q p qq hq hp hqq cc.scope
    have hs : Nat.size (Dir.n0 Dd) + 1 ≤ A := by omega
    have hB8 : B + 8 ≤ A ^ (B + 8) := lt_two_pow_le _ _ (by omega)
    have hpow : (Dir.n0 Dd + 1) ^ cc.scope.card ≤ A ^ (B + 8) := by
      rw [← hA]; exact Nat.pow_le_pow_right (by omega) hcard'
    have e1 : cc.scope.card * (Nat.size (Dir.n0 Dd) + 1) ≤ A ^ (B + 9) :=
      calc cc.scope.card * (Nat.size (Dir.n0 Dd) + 1) ≤ A ^ (B + 8) * A :=
            Nat.mul_le_mul (hcard'.trans hB8) hs
        _ = A ^ (B + 9) := by ring
    have e2 : ∑ a ∈ Fintype.piFinset (fun x : ↥cc.scope => Finset.Icc ((Dir.inst Dd pr q p qq).lo x : ℤ) ((Dir.inst Dd pr q p qq).hi x)),
        ratBits (cc.f a) ≤ A ^ (B + 9) + A ^ (B + c + 8) :=
      calc _ ≤ ∑ _a ∈ Fintype.piFinset (fun x : ↥cc.scope => Finset.Icc ((Dir.inst Dd pr q p qq).lo x : ℤ) ((Dir.inst Dd pr q p qq).hi x)),
            (E + 3) := Finset.sum_le_sum fun a _ => (hval a).trans (by omega)
        _ = (Fintype.piFinset (fun x : ↥cc.scope => Finset.Icc ((Dir.inst Dd pr q p qq).lo x : ℤ)
            ((Dir.inst Dd pr q p qq).hi x))).card * (E + 3) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ A ^ (B + 8) * (A ^ c + A) := Nat.mul_le_mul (hbox.trans hpow) (by omega)
        _ = A ^ (B + 9) + A ^ (B + c + 8) := by ring
    exact add_le_add e1 e2 |>.trans (by omega)
  have T4 := sum_map_le _ _ _ hper
  have hr : (Dir.inst Dd pr q p qq).further.length ≤ A := by
    have := inst_r_le Dd pr q p qq
    show (Dir.inst Dd pr q p qq).r ≤ A
    omega
  have T4' : ((Dir.inst Dd pr q p qq).further.map fun (cc : OrderConstraint (Dir.inst Dd pr q p qq).n0 ℚ) => cc.scope.card *
      (Nat.size (Dir.inst Dd pr q p qq).n0 + 1) + ∑ a ∈ Fintype.piFinset (fun x : ↥cc.scope => Finset.Icc ((Dir.inst Dd pr q p qq).lo x : ℤ)
        ((Dir.inst Dd pr q p qq).hi x)), ratBits (cc.f a)).sum ≤ 2 * A ^ (B + 10) + A ^ (B + c + 9) :=
    T4.trans (by
      calc (Dir.inst Dd pr q p qq).further.length * (2 * A ^ (B + 9) + A ^ (B + c + 8))
          ≤ A * (2 * A ^ (B + 9) + A ^ (B + c + 8)) := Nat.mul_le_mul_right _ hr
        _ = 2 * A ^ (B + 10) + A ^ (B + c + 9) := by ring)
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = A ^ (B + c + 10) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by omega
  have z1 : A ≤ Z := by
    rw [hZ]
    calc A = A ^ 1 := (pow_one A).symm
      _ ≤ _ := Nat.pow_le_pow_right hA1 (by omega)
  have z2 : A ^ 2 ≤ Z := by rw [hZ]; exact Nat.pow_le_pow_right hA1 (by omega)
  have z3 : A ^ (c + 1) ≤ Z := by rw [hZ]; exact Nat.pow_le_pow_right hA1 (by omega)
  have z4 : A ^ (B + 10) ≤ Z := by rw [hZ]; exact Nat.pow_le_pow_right hA1 (by omega)
  have z5 : A ^ (B + c + 9) ≤ Z := by rw [hZ]; exact Nat.pow_le_pow_right hA1 (by omega)
  have hsum : (Dir.inst Dd pr q p qq).encLen ≤ 20 * Z := by
    unfold OrderInst.encLen
    have h0 : (Dir.inst Dd pr q p qq).n0 ≤ A := by rw [hA]; exact Nat.le_succ _
    have hT3 : (Dir.inst Dd pr q p qq).m0 * (Nat.size (Dir.inst Dd pr q p qq).n0 + 2) ≤ 14 * A ^ (c + 1) := T3
    have hT2 : (∑ x : Fin (Dir.inst Dd pr q p qq).n0, (Nat.size ((Dir.inst Dd pr q p qq).lo x) + Nat.size ((Dir.inst Dd pr q p qq).hi x))) ≤ 2 * A ^ 2 := T2
    omega
  have h27 : 20 ≤ A ^ 3 := by
    calc 20 ≤ 3 ^ 3 := by norm_num
      _ ≤ A ^ 3 := Nat.pow_le_pow_left hA3 3
  calc (Dir.inst Dd pr q p qq).encLen ≤ 20 * Z := hsum
    _ ≤ A ^ 3 * Z := Nat.mul_le_mul_right _ h27
    _ = A ^ (B + c + 13) := by rw [hZ, ← pow_add]; ring_nf
    _ ≤ (Dir.n0 Dd ^ 2) ^ (B + c + 13) := Nat.pow_le_pow_left (by nlinarith) _
    _ = Dir.n0 Dd ^ (2 * (B + c + 13)) := by rw [← pow_mul]

end inst

/-- **The bounds part.** -/
theorem dirBounds : DirBounds := by
  intro B c _
  refine ⟨2 * (B + c + 13), fun t Dd hAr hS pr q p qq hq hp hqq => ?_⟩
  refine ⟨⟨fun x => ?_, fun cc hcc => inst_scope_le Dd pr q p qq B hAr cc hcc⟩,
    inst_encLen_le Dd pr q p qq B c hAr hS hq hp hqq, rfl, inst_m0_le Dd pr q p qq,
    inst_r_le Dd pr q p qq⟩
  rw [pow_one]
  exact inst_hi_le Dd pr q p qq hq hp hqq x

/-! ## Transfer of the part of `𝓘_q` between index ranges -/

section transfer

variable {t : ℕ} (D : ComponentRCSPInstance t) {N M : ℕ} (hN : base D ≤ N) (hM : base D ≤ M)
  (a : Fin N → ℤ) (b : Fin M → ℤ)
  (hab : ∀ (k : ℕ) (h1 : k < N) (h2 : k < M), k < base D → a ⟨k, h1⟩ = b ⟨k, h2⟩)
include hab

lemma tX (x : Fin D.I.nX) : a (ixX D hN x) = b (ixX D hM x) :=
  hab _ _ _ (by have := x.isLt; simp only [ixX_val, base]; omega)
lemma tXb (x : Fin D.I.nX) : a (ixXb D hN x) = b (ixXb D hM x) :=
  hab _ _ _ (by have := x.isLt; simp only [ixXb_val, base]; omega)
lemma tBot : a (ixBot D hN) = b (ixBot D hM) :=
  hab _ _ _ (by simp only [ixBot_val, base]; omega)
lemma tTop (i : Fin t) : a (ixTop D hN i) = b (ixTop D hM i) :=
  hab _ _ _ (by have := i.isLt; simp only [ixTop_val, base]; omega)
lemma tSm (i : Fin t) (v : Fin (D.nv i)) : a (ixSm D hN i v) = b (ixSm D hM i v) :=
  hab _ _ _ (by have := vflat_lt D i v; simp only [ixSm_val, base]; omega)
lemma tSp (i : Fin t) (v : Fin (D.nv i)) : a (ixSp D hN i v) = b (ixSp D hM i v) :=
  hab _ _ _ (by have := vflat_lt D i v; simp only [ixSp_val, base]; omega)
lemma tLit (x : Fin D.I.nX) (p : Bool) : a (litVar D hN x p) = b (litVar D hM x p) := by
  cases p
  · exact tXb D hN hM a b hab x
  · exact tX D hN hM a b hab x

lemma transfer_further : ((baseFurther D hN).map fun c => c.f fun x => a x).prod =
    ((baseFurther D hM).map fun c => c.f fun x => b x).prod := by
  unfold baseFurther
  simp only [List.map_append, List.prod_append, List.map_map, List.map_cons, List.map_nil,
    List.map_flatMap, Function.comp_def]
  have e1 : ((D.I.cons.filter fun c => c.scope.Nonempty).map fun c => (consI D hN c).f fun x => a x)
      = (D.I.cons.filter fun c => c.scope.Nonempty).map fun c => (consI D hM c).f fun x => b x := by
    refine List.map_congr_left fun c _ => ?_
    rw [consI_f, consI_f]
    simp only [tX D hN hM a b hab, tBot D hN hM a b hab]
  have e2 : (constCons D hN).f (fun x => a x) = (constCons D hM).f (fun x => b x) := by
    rw [constCons_f, constCons_f]
  have e3 : ((List.finRange D.I.nX).map fun x => (negCons D hN x).f fun y => a y) =
      (List.finRange D.I.nX).map fun x => (negCons D hM x).f fun y => b y := by
    refine List.map_congr_left fun x _ => ?_
    rw [negCons_f, negCons_f, tX D hN hM a b hab, tXb D hN hM a b hab]
  have e4 : ((List.finRange t).flatMap fun i => (List.finRange (D.nv i)).map fun v =>
        (vertCons D hN i v).f fun y => a y) =
      (List.finRange t).flatMap fun i => (List.finRange (D.nv i)).map fun v =>
        (vertCons D hM i v).f fun y => b y := by
    refine List.flatMap_congr fun i _ => List.map_congr_left fun v _ => ?_
    rw [vertCons_f, vertCons_f, tX D hN hM a b hab, tBot D hN hM a b hab, tTop D hN hM a b hab,
      tSm D hN hM a b hab, tSp D hN hM a b hab]
  rw [e1, e2, e3, e4]

lemma transfer_cmps : (∀ c ∈ baseCmps D hN, c.holds a) ↔ (∀ c ∈ baseCmps D hM, c.holds b) := by
  unfold baseCmps edgeCmps
  simp only [List.forall_mem_append, List.forall_mem_map, List.mem_flatMap, List.mem_finRange,
    true_and, forall_exists_index, and_imp, List.mem_cons, List.not_mem_nil, or_false]
  have hc : ∀ cl : Clause D.I.nX, (clauseCmp D hN cl).holds a ↔ (clauseCmp D hM cl).holds b := by
    intro cl
    unfold clauseCmp
    rw [holds_iff, holds_iff, tLit D hN hM a b hab, tLit D hN hM a b hab]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun cl hcl => (hc cl).1 (h1 cl hcl), fun c i e he hce => ?_⟩
    rcases hce with rfl | rfl
    · have := h2 _ i e he (Or.inl rfl)
      rw [holds_iff] at this ⊢
      rwa [tSm D hN hM a b hab, tSp D hN hM a b hab] at this
    · have := h2 _ i e he (Or.inr rfl)
      rw [holds_iff] at this ⊢
      rwa [tSm D hN hM a b hab, tSp D hN hM a b hab] at this
  · rintro ⟨h1, h2⟩
    refine ⟨fun cl hcl => (hc cl).2 (h1 cl hcl), fun c i e he hce => ?_⟩
    rcases hce with rfl | rfl
    · have := h2 _ i e he (Or.inl rfl)
      rw [holds_iff] at this ⊢
      rwa [tSm D hN hM a b hab, tSp D hN hM a b hab]
    · have := h2 _ i e he (Or.inr rfl)
      rw [holds_iff] at this ⊢
      rwa [tSm D hN hM a b hab, tSp D hN hM a b hab]

end transfer

/-! ## The added constraints read only `x`, `x̄`, `⊥` and the added variables -/

section good

variable {t : ℕ} (Dd : DirData t) {N : ℕ} (h : base Dd.D + (4 * Dd.nH + 3) ≤ N)

/-- The indices read by the added constraints. -/
def Good (k : Fin N) : Prop := (k : ℕ) ≤ 2 * Dd.D.I.nX ∨ base Dd.D ≤ k

lemma oc_congr (s : Finset (Fin N)) (g : (Fin N → Fin N → Bool) → ℚ) (a a' : Fin N → ℤ)
    (H : ∀ k ∈ s, a k = a' k) : (ocOfLt s g).f (fun x => a x) = (ocOfLt s g).f (fun x => a' x) := by
  rw [ocOfLt_f, ocOfLt_f]
  congr 1
  funext u v
  split_ifs with hh
  · rw [H u hh.1, H v hh.2]
  · rfl

variable (a a' : Fin N → ℤ) (H : ∀ k, Good Dd k → a k = a' k)
include H

lemma vtx_congr (pr : DirProp) (v : Fin Dd.nH) :
    (Dir.vtxCons Dd h pr v).f (fun x => a x) = (Dir.vtxCons Dd h pr v).f (fun x => a' x) := by
  have hv := v.isLt
  have hx := (Dd.xv v).isLt
  have key : ∀ (s : Finset (Fin N)) (g : (Fin N → Fin N → Bool) → ℚ), (∀ k ∈ s, Good Dd k) →
      (ocOfLt s g).f (fun x => a x) = (ocOfLt s g).f (fun x => a' x) :=
    fun s g hs => oc_congr s g a a' fun k hk => H k (hs k hk)
  unfold Dir.vtxCons
  cases pr <;> dsimp only
  on_goal 5 => by_cases hr : v ∈ Dd.W ∨ v ∈ Dd.T <;> first | rw [if_pos hr] | rw [if_neg hr]
  on_goal 4 => by_cases hr : v = Dd.r <;> first | rw [if_pos hr] | rw [if_neg hr]
  all_goals
    refine key _ _ ?_
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    unfold Good
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try split) <;>
      simp only [ixX, ixBot, Dir.ixTopH, Dir.ixA, Dir.ixB, Dir.ixGm, Dir.ixGp, Dir.ixE1,
        Dir.ixE2] <;> omega

lemma cmp_congr (pr : DirProp) (c : Comparison N)
    (hc : c ∈ Dir.arcCmps Dd h pr ++ Dir.sepCmps Dd h pr) : c.holds a ↔ c.holds a' := by
  have hg : Good Dd c.x ∧ Good Dd c.x' := by
    rcases List.mem_append.1 hc with hc | hc
    · unfold Dir.arcCmps at hc
      obtain ⟨e, -, he⟩ := List.mem_flatMap.1 hc
      have h1 := e.1.isLt; have h2 := e.2.isLt
      unfold Good
      rcases List.mem_cons.1 he with rfl | he
      · simp only [Dir.ixA, Dir.ixB]; omega
      · split_ifs at he
        · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl <;> simp only [Dir.ixGm, Dir.ixGp] <;> omega
        · simp at he
    · unfold Dir.sepCmps at hc
      split_ifs at hc
      · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hc
        have := (Dd.xv v).isLt
        unfold Good
        simp [clauseCmp, litVar, ixX, ixXb]; omega
      · simp at hc
  unfold Comparison.holds
  rw [H _ hg.1, H _ hg.2]

lemma EW_congr' (pr : DirProp) :
    (if ∀ c ∈ Dir.arcCmps Dd h pr ++ Dir.sepCmps Dd h pr, c.holds a then (1 : ℚ) else 0) *
      ((List.finRange Dd.nH).map fun v => (Dir.vtxCons Dd h pr v).f fun x => a x).prod =
    (if ∀ c ∈ Dir.arcCmps Dd h pr ++ Dir.sepCmps Dd h pr, c.holds a' then (1 : ℚ) else 0) *
      ((List.finRange Dd.nH).map fun v => (Dir.vtxCons Dd h pr v).f fun x => a' x).prod := by
  have e1 : (∀ c ∈ Dir.arcCmps Dd h pr ++ Dir.sepCmps Dd h pr, c.holds a) ↔
      (∀ c ∈ Dir.arcCmps Dd h pr ++ Dir.sepCmps Dd h pr, c.holds a') :=
    forall₂_congr fun c hc => cmp_congr Dd h a a' H pr c hc
  rw [if_congr e1 rfl rfl]
  congr 2
  exact List.map_congr_left fun v _ => vtx_congr Dd h a a' H pr v

end good

/-! ## Factorisation of `Z` over the assignments of `𝓘` -/

section fact

variable {t : ℕ} (Dd : DirData t)

/-- `base ≤ n0` for the instances of thm:directed. -/
lemma hbD : base Dd.D ≤ Dir.n0 Dd := Dir.base_le Dd (hN Dd)

/-- Glue an assignment of `𝓘_q` (its padding dropped) and one of the added variables. -/
def comb (b : Fin (Comp.n0 Dd.D) → ℤ) (e : Fin (4 * Dd.nH + 3) → ℤ) (k : Fin (Dir.n0 Dd)) : ℤ :=
  if hk : (k : ℕ) < base Dd.D then b ⟨k, by unfold Comp.n0; omega⟩
  else if hk2 : (k : ℕ) < base Dd.D + (4 * Dd.nH + 3) then e ⟨k - base Dd.D, by omega⟩
  else 0

/-- The box of the added variables. -/
def extBox (pr : DirProp) (p qq : ℕ) : Finset (Fin (4 * Dd.nH + 3) → ℤ) :=
  Fintype.piFinset fun o => Finset.Icc (Dir.extLo Dd pr p qq o : ℤ) (Dir.extHi Dd pr p qq o)

/-- The weight of the added part: comparisons of the arcs and of `sepCmps`, vertex constraints. -/
noncomputable def EW (pr : DirProp) (a : Fin (Dir.n0 Dd) → ℤ) : ℚ :=
  (if ∀ c ∈ Dir.arcCmps Dd (hN Dd) pr ++ Dir.sepCmps Dd (hN Dd) pr, c.holds a then 1 else 0) *
    ((List.finRange Dd.nH).map fun v => (Dir.vtxCons Dd (hN Dd) pr v).f fun x => a x).prod

lemma comb_low (b : Fin (Comp.n0 Dd.D) → ℤ) (e : Fin (4 * Dd.nH + 3) → ℤ) :
    ∀ (k : ℕ) (h1 : k < Dir.n0 Dd) (h2 : k < Comp.n0 Dd.D), k < base Dd.D →
      comb Dd b e ⟨k, h1⟩ = b ⟨k, h2⟩ := by
  intro k h1 h2 hk
  unfold comb
  rw [dif_pos hk]

variable (pr : DirProp) (q : Fin t → ℕ) (p qq : ℕ)

lemma weight_comb (b : Fin (Comp.n0 Dd.D) → ℤ) (e : Fin (4 * Dd.nH + 3) → ℤ) :
    (Dir.inst Dd pr q p qq).weight (comb Dd b e) =
      (Comp.inst Dd.D q).weight b * EW Dd pr (comb Dd b e) := by
  have hab := comb_low Dd b e
  show ((baseCmps Dd.D (hbD Dd) ++ Dir.arcCmps Dd (hN Dd) pr ++ Dir.sepCmps Dd (hN Dd) pr).map
      fun c => if c.holds (comb Dd b e) then (1 : ℚ) else 0).prod *
    ((baseFurther Dd.D (hbD Dd) ++ (List.finRange Dd.nH).map (Dir.vtxCons Dd (hN Dd) pr)).map
      fun c => c.f fun x => comb Dd b e x).prod =
    (((baseCmps Dd.D (hb Dd.D)).map fun c => if c.holds b then (1 : ℚ) else 0).prod *
      ((baseFurther Dd.D (hb Dd.D)).map fun c => c.f fun x => b x).prod) * EW Dd pr (comb Dd b e)
  rw [prod_ind, prod_ind, List.map_append, List.prod_append,
    transfer_further Dd.D (hbD Dd) (hb Dd.D) _ b hab, EW, List.map_map]
  have hc := transfer_cmps Dd.D (hbD Dd) (hb Dd.D) _ b hab
  have e1 : (∀ c ∈ baseCmps Dd.D (hbD Dd) ++ Dir.arcCmps Dd (hN Dd) pr ++ Dir.sepCmps Dd (hN Dd) pr,
      c.holds (comb Dd b e)) ↔ (∀ c ∈ baseCmps Dd.D (hb Dd.D), c.holds b) ∧
        ∀ c ∈ Dir.arcCmps Dd (hN Dd) pr ++ Dir.sepCmps Dd (hN Dd) pr, c.holds (comb Dd b e) := by
    rw [List.append_assoc, List.forall_mem_append, hc]
  rw [if_congr e1 rfl rfl]
  simp only [Function.comp_def]
  by_cases h1 : ∀ c ∈ baseCmps Dd.D (hb Dd.D), c.holds b
  · by_cases h2 : ∀ c ∈ Dir.arcCmps Dd (hN Dd) pr ++ Dir.sepCmps Dd (hN Dd) pr, c.holds (comb Dd b e)
    · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2]; ring
    · rw [if_neg (fun h => h2 h.2), if_neg h2]; ring
  · rw [if_neg (fun h => h1 h.1), if_neg h1]; ring

lemma extLo_pad (o : ℕ) (ho : 4 * Dd.nH + 3 ≤ o) : Dir.extLo Dd pr p qq o = 0 := by
  unfold Dir.extLo
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]

lemma extHi_pad (o : ℕ) (ho : 4 * Dd.nH + 3 ≤ o) : Dir.extHi Dd pr p qq o = 0 := by
  unfold Dir.extHi
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega)]

lemma mem_dir (a : Fin (Dir.n0 Dd) → ℤ) : a ∈ (Dir.inst Dd pr q p qq).assignments ↔
    ∀ k : Fin (Dir.n0 Dd), ((if (k : ℕ) < base Dd.D then baseLo Dd.D q k
      else Dir.extLo Dd pr p qq (k - base Dd.D) : ℕ) : ℤ) ≤ a k ∧
      a k ≤ ((if (k : ℕ) < base Dd.D then baseHi Dd.D q k
      else Dir.extHi Dd pr p qq (k - base Dd.D) : ℕ) : ℤ) := by
  unfold OrderInst.assignments
  constructor
  · intro h k; exact Finset.mem_Icc.1 (Fintype.mem_piFinset.1 h k)
  · intro h; exact Fintype.mem_piFinset.2 fun k => Finset.mem_Icc.2 (h k)

/-- The part of an assignment on the variables of `𝓘_q` (padding `0`). -/
def split1 (a : Fin (Dir.n0 Dd) → ℤ) : Fin (Comp.n0 Dd.D) → ℤ := fun k =>
  if hk : (k : ℕ) < base Dd.D then a ⟨k, by have := hbD Dd; omega⟩ else 0

/-- The part of an assignment on the added variables. -/
def split2 (a : Fin (Dir.n0 Dd) → ℤ) : Fin (4 * Dd.nH + 3) → ℤ := fun o =>
  a ⟨base Dd.D + o, by have := hN Dd; omega⟩

theorem Z_split : (Dir.inst Dd pr q p qq).Z =
    ∑ b ∈ (Comp.inst Dd.D q).assignments, ∑ e ∈ extBox Dd pr p qq,
      (Comp.inst Dd.D q).weight b * EW Dd pr (comb Dd b e) := by
  have e1 : ∑ b ∈ (Comp.inst Dd.D q).assignments, ∑ e ∈ extBox Dd pr p qq,
      (Comp.inst Dd.D q).weight b * EW Dd pr (comb Dd b e) =
      ∑ x ∈ (Comp.inst Dd.D q).assignments ×ˢ extBox Dd pr p qq,
        (Dir.inst Dd pr q p qq).weight (comb Dd x.1 x.2) := by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ =>
      (weight_comb Dd pr q p qq b e).symm
  rw [e1]
  unfold OrderInst.Z
  symm
  have hNb := hN Dd
  refine Finset.sum_nbij' (fun x => comb Dd x.1 x.2) (fun a => (split1 Dd a, split2 Dd a))
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨b, e⟩ hbe
    rw [Finset.mem_product] at hbe
    obtain ⟨hb1, he⟩ := hbe
    dsimp only at hb1 he ⊢
    replace hb1 := (box_iff Dd.D q b).1 hb1
    unfold extBox at he
    refine (mem_dir Dd pr q p qq _).2 ?_
    intro k
    unfold comb
    by_cases hk : (k : ℕ) < base Dd.D
    · rw [if_pos hk, if_pos hk, dif_pos hk]
      exact hb1 _
    · rw [if_neg hk, if_neg hk, dif_neg hk]
      by_cases hk2 : (k : ℕ) < base Dd.D + (4 * Dd.nH + 3)
      · rw [dif_pos hk2]
        exact Finset.mem_Icc.1 (Fintype.mem_piFinset.1 he ⟨k - base Dd.D, by omega⟩)
      · rw [dif_neg hk2, extLo_pad _ _ _ _ _ (by omega), extHi_pad _ _ _ _ _ (by omega)]
        simp
  · intro a ha
    replace ha := (mem_dir Dd pr q p qq a).1 ha
    rw [Finset.mem_product]
    constructor
    · refine (box_iff Dd.D q _).2 ?_
      intro k
      unfold split1; dsimp only
      by_cases hk : (k : ℕ) < base Dd.D
      · rw [dif_pos hk]
        have := ha ⟨k, by omega⟩
        simp only [if_pos hk] at this
        exact this
      · rw [dif_neg hk, lo_pad _ _ _ (by omega), hi_pad _ _ _ (by omega)]
        simp
    · unfold extBox split2
      refine Fintype.mem_piFinset.2 fun o => Finset.mem_Icc.2 ?_
      have := ha ⟨base Dd.D + o, by omega⟩
      simp only [show ¬ (base Dd.D + (o : ℕ) < base Dd.D) by omega, if_false,
        Nat.add_sub_cancel_left] at this
      exact this
  · rintro ⟨b, e⟩ hbe
    rw [Finset.mem_product] at hbe
    obtain ⟨hb1, -⟩ := hbe
    dsimp only at hb1 ⊢
    replace hb1 := (box_iff Dd.D q b).1 hb1
    ext1
    · funext k
      unfold split1 comb; dsimp only
      by_cases hk : (k : ℕ) < base Dd.D
      · rw [dif_pos hk, dif_pos hk]; rfl
      · rw [dif_neg hk]
        have := hb1 k
        rw [lo_pad _ _ _ (by omega), hi_pad _ _ _ (by omega)] at this
        push_cast at this
        omega
    · funext o
      unfold split2 comb; dsimp only
      rw [dif_neg (by simp), dif_pos (by simp)]
      congr 1; ext; simp
  · intro a ha
    replace ha := (mem_dir Dd pr q p qq a).1 ha
    funext k
    dsimp only
    unfold comb split1 split2
    by_cases hk : (k : ℕ) < base Dd.D
    · rw [dif_pos hk, dif_pos hk]
    · rw [dif_neg hk]
      by_cases hk2 : (k : ℕ) < base Dd.D + (4 * Dd.nH + 3)
      · rw [dif_pos hk2]
        congr 1; ext; simp; omega
      · rw [dif_neg hk2]
        have := ha k
        rw [if_neg hk, if_neg hk, extLo_pad _ _ _ _ _ (by omega),
          extHi_pad _ _ _ _ _ (by omega)] at this
        push_cast at this
        omega

end fact

/-! ## Summing over the assignments `φ` of `X` -/

section phi

variable {t : ℕ} (Dd : DirData t) (pr : DirProp)

lemma EW_congr (a a' : Fin (Dir.n0 Dd) → ℤ) (H : ∀ k, Good Dd k → a k = a' k) :
    EW Dd pr a = EW Dd pr a' :=
  EW_congr' Dd (hN Dd) a a' H pr

/-- The assignment `asm` of `𝓘_q` at `q = 0` and colouring `0` (only its values on `x`, `x̄`, `⊥`
matter here). -/
def asm0 (φ : Fin Dd.D.I.nX → Bool) : Fin (Comp.n0 Dd.D) → ℤ :=
  asm Dd.D (fun _ => 0) φ (fun _ _ => 0)

/-- The sum over the added variables, for `φ`. -/
noncomputable def gfun (p qq : ℕ) (φ : Fin Dd.D.I.nX → Bool) : ℚ :=
  ∑ e ∈ extBox Dd pr p qq, EW Dd pr (comb Dd (asm0 Dd φ) e)

lemma asm_low (q q' : Fin t → ℕ) (φ : Fin Dd.D.I.nX → Bool) (col col') (k : Fin (Comp.n0 Dd.D))
    (hk : (k : ℕ) ≤ 2 * Dd.D.I.nX) : asm Dd.D q φ col k = asm Dd.D q' φ col' k := by
  unfold asm
  by_cases h0 : (k : ℕ) < Dd.D.I.nX
  · rw [dif_pos h0, dif_pos h0]
  · rw [dif_neg h0, dif_neg h0]
    by_cases h1 : (k : ℕ) < 2 * Dd.D.I.nX
    · rw [dif_pos h1, dif_pos h1]
    · rw [dif_neg h1, dif_neg h1, dif_pos (by omega), dif_pos (by omega)]

lemma sum_asm (q : Fin t → ℕ) (p qq : ℕ) (φ : Fin Dd.D.I.nX → Bool) (col) :
    ∑ e ∈ extBox Dd pr p qq, EW Dd pr (comb Dd (asm Dd.D q φ col) e) = gfun Dd pr p qq φ := by
  refine Finset.sum_congr rfl fun e _ => EW_congr Dd pr _ _ fun k hk => ?_
  unfold comb
  by_cases h : (k : ℕ) < base Dd.D
  · rw [dif_pos h, dif_pos h]
    unfold Good at hk
    exact asm_low Dd q _ φ col _ _ (by show (k : ℕ) ≤ _; omega)
  · rw [dif_neg h, dif_neg h]

lemma step' (q : Fin t → ℕ) (φ : Fin Dd.D.I.nX → Bool) :
    ∑ a ∈ (Comp.inst Dd.D q).assignments.filter (fun a => phiOf Dd.D a = φ),
      (Comp.inst Dd.D q).weight a = Dd.D.weight φ * ∏ i, (q i : ℚ) ^ Dd.D.kSel φ i := by
  have : ∑ col ∈ Valid Dd.D q φ, (Comp.inst Dd.D q).weight (asm Dd.D q φ col) =
      ∑ a ∈ (Comp.inst Dd.D q).assignments.filter (fun a => phiOf Dd.D a = φ),
        (Comp.inst Dd.D q).weight a := by
    refine Finset.sum_bij_ne_zero (fun col _ _ => asm Dd.D q φ col) ?_ ?_ ?_ ?_
    · intro col hcol _
      exact Finset.mem_filter.2 ⟨asm_mem Dd.D q φ col hcol, phiOf_asm Dd.D q φ col⟩
    · intro c1 _ _ c2 _ _ h
      funext i v
      have := congrFun h (ixSm Dd.D (hb Dd.D) i v)
      rwa [asm_Sm, asm_Sm] at this
    · intro a ha hw
      obtain ⟨ha1, hφ⟩ := Finset.mem_filter.1 ha
      subst hφ
      obtain ⟨h1, h2⟩ := back Dd.D q a ha1 hw
      exact ⟨_, h1, by rw [h2]; exact hw, h2⟩
    · intro _ _ _; rfl
  rw [← this, Finset.sum_congr rfl fun col hcol => weight_asm Dd.D q φ col hcol,
    Finset.sum_const, card_Valid, nsmul_eq_mul, mul_comm]
  push_cast
  rfl

theorem Z_phi (q : Fin t → ℕ) (p qq : ℕ) : (Dir.inst Dd pr q p qq).Z =
    ∑ φ : Fin Dd.D.I.nX → Bool,
      gfun Dd pr p qq φ * (Dd.D.weight φ * ∏ i, (q i : ℚ) ^ Dd.D.kSel φ i) := by
  rw [Z_split]
  have e1 : ∀ b ∈ (Comp.inst Dd.D q).assignments,
      ∑ e ∈ extBox Dd pr p qq, (Comp.inst Dd.D q).weight b * EW Dd pr (comb Dd b e) =
        gfun Dd pr p qq (phiOf Dd.D b) * (Comp.inst Dd.D q).weight b := by
    intro b hb1
    rw [← Finset.mul_sum, mul_comm]
    by_cases hw : (Comp.inst Dd.D q).weight b = 0
    · rw [hw, mul_zero, mul_zero]
    · obtain ⟨-, h2⟩ := back Dd.D q b hb1 hw
      congr 1
      conv_lhs => rw [← h2]
      exact sum_asm Dd pr q p qq _ _
  rw [Finset.sum_congr rfl e1]
  refine Eq.trans (Finset.sum_fiberwise _ (phiOf Dd.D) _).symm ?_
  refine Finset.sum_congr rfl fun φ _ => ?_
  refine Eq.trans ?_ (congrArg (fun z => gfun Dd pr p qq φ * z) (step' Dd q φ))
  exact Eq.trans (Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.1 hb).2])
    (Finset.mul_sum _ _ _).symm

end phi

/-! ## Reduction of the identity to one scalar identity per `φ` -/

section reduce

/-- The post-processing functional of `Dir.post` on one function `g p qq` (without `mvInterp`). -/
noncomputable def Lfun {t : ℕ} (Dd : DirData t) (pr : DirProp) (g : ℕ → ℕ → ℚ) : ℚ :=
  let s := Finset.range (Dd.nH + 1)
  match pr with
  | .acyclic => ∑ qq ∈ s, lagAt s qq (-1) * g 0 qq
  | .cyclic => ∑ p ∈ s, ∑ qq ∈ s, lagAt s p (-1) * lagAt s qq (-1) * g p qq
  | .strong => -∑ p ∈ s, ∑ qq ∈ s, (lagBasis s p).coeff 1 * lagAt s qq (-1) * g p qq
  | .rooted => ∑ qq ∈ Finset.Icc 1 Dd.nH, lagAt (Finset.Icc 1 Dd.nH) qq 0 * g 0 qq
  | .separated => ∑ qq ∈ Finset.Icc 2 (Dd.nH + 2), lagAt (Finset.Icc 2 (Dd.nH + 2)) qq 1 * g 0 qq

open Classical in
/-- **The scalar identity** for the property `Π` (what is left of thm:directed): for every `φ`,
the post-processing functional applied to the sums over the added variables is `1[D_φ has Π]`. -/
def DirScalar (pr : DirProp) : Prop :=
  ∀ (t : ℕ) (Dd : DirData t) (φ : Fin Dd.D.I.nX → Bool),
    Lfun Dd pr (fun p qq => gfun Dd pr p qq φ) = if Dd.holds pr (Dd.sel φ) then 1 else 0

lemma swap1 {ι κ : Type*} (s : Finset ι) (u : Finset κ) (c : ι → ℚ) (F : ι → κ → ℚ) (w : κ → ℚ) :
    ∑ i ∈ s, c i * ∑ k ∈ u, F i k * w k = ∑ k ∈ u, (∑ i ∈ s, c i * F i k) * w k := by
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

lemma swap2 {ι κ : Type*} (s s' : Finset ι) (u : Finset κ) (c : ι → ι → ℚ) (F : ι → ι → κ → ℚ)
    (w : κ → ℚ) : ∑ i ∈ s, ∑ j ∈ s', c i j * ∑ k ∈ u, F i j k * w k =
      ∑ k ∈ u, (∑ i ∈ s, ∑ j ∈ s', c i j * F i j k) * w k := by
  simp_rw [swap1, Finset.sum_mul]
  exact Finset.sum_comm

lemma lin_interp {t : ℕ} (D : ComponentRCSPInstance t) (c : (Fin D.I.nX → Bool) → ℚ) :
    mvInterp D.nv (fun q => ∑ φ : Fin D.I.nX → Bool, c φ * (D.weight φ *
      ∏ i, (q i : ℚ) ^ D.kSel φ i)) = ∑ φ : Fin D.I.nX → Bool, MvPolynomial.C (c φ * D.weight φ) *
      ∏ i, MvPolynomial.X i ^ D.kSel φ i := by
  have lin : mvInterp D.nv (fun q => ∑ φ : Fin D.I.nX → Bool, c φ * (D.weight φ *
      ∏ i, (q i : ℚ) ^ D.kSel φ i)) = ∑ φ : Fin D.I.nX → Bool, MvPolynomial.C (c φ * D.weight φ) *
      mvInterp D.nv (fun q => ∏ i, (q i : ℚ) ^ D.kSel φ i) := by
    unfold mvInterp
    simp_rw [← mul_assoc, map_sum, Finset.sum_mul, Finset.mul_sum, map_mul, mul_assoc]
    exact Finset.sum_comm
  rw [lin]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [mvInterp_monomial D.nv _ (fun i => kSel_le D φ i)]

lemma post_eq {t : ℕ} (Dd : DirData t) (pr : DirProp) :
    Dir.post Dd pr (fun q p qq => (Dir.inst Dd pr q p qq).Z) =
      mvInterp Dd.D.nv (fun q => ∑ φ : Fin Dd.D.I.nX → Bool,
        Lfun Dd pr (fun p qq => gfun Dd pr p qq φ) *
          (Dd.D.weight φ * ∏ i, (q i : ℚ) ^ Dd.D.kSel φ i)) := by
  simp_rw [Z_phi]
  cases pr <;> simp only [Dir.post, Lfun]
  · simp_rw [swap1]
  · simp_rw [swap2]
  · simp_rw [swap2, neg_mul, Finset.sum_neg_distrib]
  · simp_rw [swap1]
  · simp_rw [swap1]

theorem dirIdentity_of (pr : DirProp) (h : DirScalar pr) : DirIdentity pr := by
  intro t Dd
  classical
  rw [post_eq, lin_interp]
  unfold DirData.PPi
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [h t Dd φ]
  congr 2
  split_ifs <;> simp

end reduce

/-- **Assembly.** -/
theorem thmDirectedR_of (hI : ∀ pr, DirIdentity pr) (hB : DirBounds) : ThmDirectedR := by
  intro B c hB1
  obtain ⟨c', hc'⟩ := hB B c hB1
  exact ⟨c', fun t Dd hAr hE pr =>
    ⟨hI pr t Dd, fun q p qq hq hp hqq => hc' t Dd hAr hE pr q p qq hq hp hqq, dirGrid Dd⟩⟩

/-- **thm:directed from the five scalar identities.** -/
theorem thmDirectedR_of_scalar (h : ∀ pr, DirScalar pr) : ThmDirectedR :=
  thmDirectedR_of (fun pr => dirIdentity_of pr (h pr)) dirBounds

end PaperII.Batch2.DirectedProof

#print axioms PaperII.Batch2.DirectedProof.dirBounds
#print axioms PaperII.Batch2.DirectedProof.dirGrid
#print axioms PaperII.Batch2.DirectedProof.thmDirectedR_of
#print axioms PaperII.Batch2.DirectedProof.thmDirectedR_of_scalar
