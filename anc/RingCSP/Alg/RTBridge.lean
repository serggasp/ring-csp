module

public import RingCSP.Alg.GIRelabel
public import RingCSP.Alg.MixedRadix
public import RingCSP.Rcsp.RTZ

@[expose] public section

namespace RingCSP.Alg

open RingCSP.Rcsp

/-! ### Generic bit codes -/

/-- Variables `x : Fin n` with `P x ↔ x ∈ L` numbered by their position in `L`. -/
private def RTBridge_eqv {n : ℕ} (L : List ℕ) (hL : L.Nodup) (hn : ∀ k ∈ L, k < n) (P : Fin n → Prop)
    (hP : ∀ x, P x ↔ x.val ∈ L) : {x // P x} ≃ Fin L.length where
  toFun x := ⟨L.idxOf x.1.val, List.idxOf_lt_length_iff.2 ((hP _).1 x.2)⟩
  invFun i := ⟨⟨L[i], hn _ (List.getElem_mem _)⟩, (hP _).2 (List.getElem_mem _)⟩
  left_inv x := by
    apply Subtype.ext; apply Fin.ext
    exact List.getElem_idxOf _
  right_inv i := by
    apply Fin.ext
    exact hL.idxOf_getElem i i.2

private theorem RTBridge_eqv_symm_val {n : ℕ} (L : List ℕ) (hL : L.Nodup) (hn : ∀ k ∈ L, k < n) (P : Fin n → Prop)
    (hP : ∀ x, P x ↔ x.val ∈ L) (i : Fin L.length) :
    ((RTBridge_eqv L hL hn P hP).symm i).1.val = L[i] := rfl

private def RTBridge_bits {n : ℕ} (L : List ℕ) (hL : L.Nodup) (hn : ∀ k ∈ L, k < n) (P : Fin n → Prop)
    (hP : ∀ x, P x ↔ x.val ∈ L) : ({x // P x} → Fin 2) ≃ Fin (2 ^ L.length) :=
  ((RTBridge_eqv L hL hn P hP).arrowCongr (Equiv.refl _)).trans finFunctionFinEquiv

private theorem RTBridge_bits_testBit {n : ℕ} (L : List ℕ) (hL : L.Nodup) (hn : ∀ k ∈ L, k < n) (P : Fin n → Prop)
    (hP : ∀ x, P x ↔ x.val ∈ L) (z : {x // P x} → Fin 2) (i : ℕ) (hi : i < L.length) :
    (RTBridge_bits L hL hn P hP z).val.testBit i =
      decide (z ((RTBridge_eqv L hL hn P hP).symm ⟨i, hi⟩) = 1) := by
  set k := RTBridge_bits L hL hn P hP z
  have h1 : z = (RTBridge_bits L hL hn P hP).symm k := by simp [k]
  have h2 := finFunctionFinEquiv_symm_apply_val k ⟨i, hi⟩
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rw [h1]
  simp only [RTBridge_bits, Equiv.symm_trans_apply, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply,
    Equiv.symm_symm, Equiv.refl_symm, Equiv.refl_apply, Function.comp_apply, Equiv.apply_symm_apply]
  rw [decide_eq_decide, Fin.ext_iff, h2]
  simp

private theorem RTBridge_bits_val {n : ℕ} (L : List ℕ) (hL : L.Nodup) (hn : ∀ k ∈ L, k < n) (P : Fin n → Prop)
    (hP : ∀ x, P x ↔ x.val ∈ L) (z : {x // P x} → Fin 2) :
    (RTBridge_bits L hL hn P hP z).val =
      ∑ i : Fin L.length, (z ((RTBridge_eqv L hL hn P hP).symm i)).val * 2 ^ (i : ℕ) := by
  simp [RTBridge_bits, Equiv.arrowCongr_apply]

private theorem RTBridge_bits_testBit_idx {n : ℕ} (L : List ℕ) (hL : L.Nodup) (hn : ∀ k ∈ L, k < n)
    (P : Fin n → Prop) (hP : ∀ x, P x ↔ x.val ∈ L) (z : {x // P x} → Fin 2) (x : {x // P x}) :
    (RTBridge_bits L hL hn P hP z).val.testBit (L.idxOf x.1.val) = decide (z x = 1) := by
  rw [RTBridge_bits_testBit L hL hn P hP z _ (List.idxOf_lt_length_iff.2 ((hP _).1 x.2))]
  exact congrArg (fun t => decide (z t = 1)) ((RTBridge_eqv L hL hn P hP).symm_apply_apply x)

private theorem RTBridge_fin2 (p q : Fin 2) : decide (p = 1) = decide (q = 1) ↔ p = q := by
  fin_cases p <;> fin_cases q <;> simp

private theorem RTBridge_agree {n : ℕ} (La Lb : List ℕ) (hLa : La.Nodup) (hLb : Lb.Nodup)
    (hna : ∀ k ∈ La, k < n) (hnb : ∀ k ∈ Lb, k < n) (Pa Pb : Fin n → Prop)
    (hPa : ∀ x, Pa x ↔ x.val ∈ La) (hPb : ∀ x, Pb x ↔ x.val ∈ Lb) (hsub : ∀ x, Pb x → Pa x)
    (zb : {x // Pb x} → Fin 2) (y : {x // Pa x} → Fin 2) :
    (∀ i < Lb.length, (RTBridge_bits Lb hLb hnb Pb hPb zb).val.testBit i =
        (RTBridge_bits La hLa hna Pa hPa y).val.testBit (La.idxOf (Lb.getD i 0))) ↔
      ∀ x : {x // Pb x}, zb x = y ⟨x.1, hsub _ x.2⟩ := by
  constructor
  · intro h x
    have hi := List.idxOf_lt_length_iff.2 ((hPb _).1 x.2)
    have h1 := h _ hi
    rw [RTBridge_bits_testBit_idx] at h1
    have h2 : Lb.getD (Lb.idxOf x.1.val) 0 = x.1.val := by
      rw [List.getD_eq_getElem _ _ hi, List.getElem_idxOf]
    rw [h2, RTBridge_bits_testBit_idx La hLa hna Pa hPa y ⟨x.1, hsub _ x.2⟩] at h1
    exact (RTBridge_fin2 _ _).1 h1
  · intro h i hi
    set x := (RTBridge_eqv Lb hLb hnb Pb hPb).symm ⟨i, hi⟩
    have hx : x.1.val = Lb[i] := rfl
    have hix : i = Lb.idxOf x.1.val := by rw [hx, hLb.idxOf_getElem]
    have h2 : Lb.getD i 0 = x.1.val := by rw [List.getD_eq_getElem _ _ hi, hx]
    rw [h2]
    conv_lhs => rw [hix]
    rw [RTBridge_bits_testBit_idx, RTBridge_bits_testBit_idx La hLa hna Pa hPa y ⟨x.1, hsub _ x.2⟩,
      RTBridge_fin2]
    exact h x

/-! ### Consecutive elements of a sorted list -/

private theorem RTBridge_zip {α : Type} [LinearOrder α] (l : List α) (hl : l.Pairwise (· < ·)) (u v : α) :
    (u, v) ∈ l.zip l.tail ↔ u ∈ l ∧ v ∈ l ∧ u < v ∧ ∀ w ∈ l, u < w → v ≤ w := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp only [List.tail_cons, List.zip_nil_right, List.not_mem_nil, false_iff,
        List.mem_singleton]; rintro ⟨rfl, rfl, h, -⟩; exact lt_irrefl _ h
    | cons b t' =>
      have hab : ∀ w ∈ b :: t', a < w := fun w hw => List.rel_of_pairwise_cons hl hw
      have ih := ih hl.of_cons
      simp only [List.tail_cons] at ih ⊢
      rw [List.zip_cons_cons, List.mem_cons, ih, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨hu, hv, huv, hmin⟩)
        · refine ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
            hab _ List.mem_cons_self, fun w hw huw => ?_⟩
          rcases List.mem_cons.1 hw with rfl | hw
          · exact absurd huw (lt_irrefl _)
          rcases List.mem_cons.1 hw with rfl | hw
          · exact le_rfl
          · exact (List.rel_of_pairwise_cons hl.of_cons hw).le
        · refine ⟨List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv, huv, fun w hw huw => ?_⟩
          rcases List.mem_cons.1 hw with rfl | hw
          · exact absurd (lt_trans (hab _ hu) huw) (lt_irrefl _)
          · exact hmin w hw huw
      · rintro ⟨hu, hv, huv, hmin⟩
        rcases List.mem_cons.1 hu with rfl | hu
        · left
          refine ⟨rfl, ?_⟩
          rcases List.mem_cons.1 hv with rfl | hv
          · exact absurd huv (lt_irrefl _)
          · exact le_antisymm (hmin b (List.mem_cons_of_mem _ List.mem_cons_self)
              (hab _ List.mem_cons_self)) (by
                rcases List.mem_cons.1 hv with rfl | hv
                · exact le_rfl
                · exact (List.rel_of_pairwise_cons hl.of_cons hv).le)
        · right
          have hv' : v ∈ b :: t' := by
            rcases List.mem_cons.1 hv with hva | hv
            · rw [hva] at huv; exact absurd (lt_trans (hab _ hu) huv) (lt_irrefl _)
            · exact hv
          exact ⟨hu, hv', huv, fun w hw huw => hmin w (List.mem_cons_of_mem _ hw) huw⟩

/-! ### The shape `shapeOf n sc` -/

private theorem RTBridge_mem_scope (n : ℕ) (sc : List (List ℕ)) (c : Fin (shapeOf n sc).m)
    (x : Fin (shapeOf n sc).n) : x ∈ (shapeOf n sc).scope c ↔ x.val ∈ scopeL sc c := by
  have key : ∀ y : Fin n, y ∈ ((scopeL sc c.1).filterMap fun x =>
      if h : x < n then some (⟨x, h⟩ : Fin n) else none).toFinset ↔ y.val ∈ scopeL sc c := by
    intro y
    rw [List.mem_toFinset, List.mem_filterMap]
    constructor
    · rintro ⟨k, hk, he⟩
      split_ifs at he with h
      obtain rfl := Option.some.inj he
      exact hk
    · intro hx
      exact ⟨y.val, hx, by simp [y.2]⟩
  exact key x

private theorem RTBridge_scope_nodup (n : ℕ) (sc : List (List ℕ)) (hsc : ScopesOK n sc) (c : ℕ) :
    (scopeL sc c).Nodup := by
  by_cases h : c < sc.length
  · exact (hsc c h).1
  · simp [scopeL, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : sc.length ≤ c)]

private theorem RTBridge_scope_lt (n : ℕ) (sc : List (List ℕ)) (hsc : ScopesOK n sc) (c : ℕ) :
    ∀ k ∈ scopeL sc c, k < n := by
  by_cases h : c < sc.length
  · exact (hsc c h).2
  · simp [scopeL, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : sc.length ≤ c)]

private theorem RTBridge_card_scope (n : ℕ) (sc : List (List ℕ)) (hsc : ScopesOK n sc)
    (c : Fin (shapeOf n sc).m) : ((shapeOf n sc).scope c).card = (scopeL sc c).length := by
  rw [← Fintype.card_coe, ← Fintype.card_fin (scopeL sc c).length]
  exact Fintype.card_congr (RTBridge_eqv (scopeL sc c) (RTBridge_scope_nodup n sc hsc c)
    (RTBridge_scope_lt n sc hsc c) (fun x => x ∈ (shapeOf n sc).scope c)
    (RTBridge_mem_scope n sc c))

private theorem RTBridge_prefixLen (sc : List (List ℕ)) (c : ℕ) :
    prefixLen sc c = ∑ j ∈ Finset.range c, (scopeL sc j).length := by
  induction c with
  | zero => simp [prefixLen]
  | succ c ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold prefixLen scopeL
    rw [List.take_add_one, List.map_append, List.sum_append, List.getD_eq_getElem?_getD]
    cases sc[c]? <;> simp

private theorem RTBridge_totalLen (sc : List (List ℕ)) :
    totalLen sc = ∑ j ∈ Finset.range sc.length, (scopeL sc j).length := by
  rw [← RTBridge_prefixLen, prefixLen, List.take_length, totalLen]

/-! ### Copies on pairs of constraints -/

private theorem RTBridge_mem_cons (n : ℕ) (sc : List (List ℕ)) (x : Fin (shapeOf n sc).n)
    (c : Fin (shapeOf n sc).m) : c ∈ RT.cons (shapeOf n sc) x ↔ x.val ∈ scopeL sc c := by
  rw [← RTBridge_mem_scope]; simp [RT.cons]

private theorem RTBridge_cons_sorted (n : ℕ) (sc : List (List ℕ)) (x : Fin (shapeOf n sc).n) :
    (RT.cons (shapeOf n sc) x).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange _).filter _

private theorem RTBridge_linked_iff (n : ℕ) (sc : List (List ℕ)) (a b : Fin (shapeOf n sc).m)
    (hab : a < b) (x : Fin (shapeOf n sc).n) :
    RT.Linked (shapeOf n sc) s(a, b) x ↔ x.val ∈ linked sc a b := by
  unfold RT.Linked RT.links
  simp only [linked, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨u, v⟩, hp, he⟩
    rw [RTBridge_zip _ (RTBridge_cons_sorted n sc x)] at hp
    obtain ⟨hu, hv, huv, hmin⟩ := hp
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only at h1 h2
      rw [h1, h2] at hmin
      rw [h1, RTBridge_mem_cons] at hu
      rw [h2, RTBridge_mem_cons] at hv
      refine ⟨hu, hv, fun c'' hc'' hac'' hx => ?_⟩
      have hc''m : c'' < (shapeOf n sc).m := lt_trans hc'' b.2
      have := hmin ⟨c'', hc''m⟩ ((RTBridge_mem_cons n sc x _).2 hx) (Fin.lt_def.2 hac'')
      exact absurd this (not_le.2 (Fin.lt_def.2 hc''))
    · simp only at h1 h2
      rw [h1, h2] at huv
      exact absurd (lt_trans huv hab) (lt_irrefl _)
  · rintro ⟨hu, hv, hmin⟩
    refine ⟨(a, b), (RTBridge_zip _ (RTBridge_cons_sorted n sc x) a b).2
      ⟨(RTBridge_mem_cons n sc x a).2 hu, (RTBridge_mem_cons n sc x b).2 hv, hab,
        fun w hw haw => ?_⟩, rfl⟩
    by_contra hwb
    push Not at hwb
    exact hmin w.val hwb haw ((RTBridge_mem_cons n sc x w).1 hw)

private theorem RTBridge_not_linked_diag (n : ℕ) (sc : List (List ℕ)) (a : Fin (shapeOf n sc).m)
    (x : Fin (shapeOf n sc).n) : ¬ RT.Linked (shapeOf n sc) s(a, a) x := by
  rintro ⟨⟨u, v⟩, hp, he⟩
  obtain ⟨-, -, huv, -⟩ := (RTBridge_zip _ (RTBridge_cons_sorted n sc x) u v).1 hp
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    · simp only at h1 h2; rw [h1, h2] at huv; exact lt_irrefl _ huv

/-- The variables copied on the pair `e` (none on the diagonal). -/
private def RTBridge_L (n : ℕ) (sc : List (List ℕ)) : Sym2 (Fin (shapeOf n sc).m) → List ℕ :=
  Sym2.lift ⟨fun a b => if a = b then [] else linkedN sc a b, fun a b => by
    dsimp only; unfold linkedN; split_ifs <;> simp_all [min_comm, max_comm, eq_comm]⟩

private theorem RTBridge_L_mk (n : ℕ) (sc : List (List ℕ)) (a b : Fin (shapeOf n sc).m) :
    RTBridge_L n sc s(a, b) = if a = b then [] else linkedN sc a b := rfl

private theorem RTBridge_L_sub (n : ℕ) (sc : List (List ℕ)) (e : Sym2 (Fin (shapeOf n sc).m)) :
    ∃ c, ∀ k ∈ RTBridge_L n sc e, k ∈ scopeL sc c := by
  induction e using Sym2.ind with
  | h a b =>
    rw [RTBridge_L_mk]
    split_ifs
    · exact ⟨0, by simp⟩
    · exact ⟨min a.1 b.1, fun k hk => (List.mem_filter.1 hk).1⟩

private theorem RTBridge_L_nodup (n : ℕ) (sc : List (List ℕ)) (hsc : ScopesOK n sc)
    (e : Sym2 (Fin (shapeOf n sc).m)) : (RTBridge_L n sc e).Nodup := by
  induction e using Sym2.ind with
  | h a b =>
    rw [RTBridge_L_mk]
    split_ifs
    · exact List.nodup_nil
    · exact (RTBridge_scope_nodup n sc hsc _).filter _

private theorem RTBridge_L_lt (n : ℕ) (sc : List (List ℕ)) (hsc : ScopesOK n sc)
    (e : Sym2 (Fin (shapeOf n sc).m)) : ∀ k ∈ RTBridge_L n sc e, k < n := by
  obtain ⟨c, hc⟩ := RTBridge_L_sub n sc e
  exact fun k hk => RTBridge_scope_lt n sc hsc c k (hc k hk)

private theorem RTBridge_L_iff (n : ℕ) (sc : List (List ℕ)) (e : Sym2 (Fin (shapeOf n sc).m))
    (x : Fin (shapeOf n sc).n) : RT.Linked (shapeOf n sc) e x ↔ x.val ∈ RTBridge_L n sc e := by
  induction e using Sym2.ind with
  | h a b =>
    rw [RTBridge_L_mk]
    rcases lt_trichotomy a b with h | h | h
    · rw [ite_eq_right (ne_of_lt h), linkedN, min_eq_left (Fin.le_def.1 h.le),
        max_eq_right (Fin.le_def.1 h.le)]
      exact RTBridge_linked_iff n sc a b h x
    · subst h
      rw [ite_eq_left rfl]
      simp only [List.not_mem_nil, iff_false]
      exact RTBridge_not_linked_diag n sc a x
    · rw [ite_eq_right (ne_of_gt h), linkedN, min_eq_right (Fin.le_def.1 h.le),
        max_eq_left (Fin.le_def.1 h.le), Sym2.eq_swap]
      exact RTBridge_linked_iff n sc b a h x

/-- The bit code of the copies on the pair `e`. -/
private def RTBridge_enc (n : ℕ) (sc : List (List ℕ)) (hsc : ScopesOK n sc)
    (e : Sym2 (Fin (shapeOf n sc).m)) :
    (RT.rtGI (shapeOf n sc)).D e ≃ Fin (2 ^ (RTBridge_L n sc e).length) :=
  RTBridge_bits (RTBridge_L n sc e) (RTBridge_L_nodup n sc hsc e) (RTBridge_L_lt n sc hsc e)
    (RT.Linked (shapeOf n sc) e) (RTBridge_L_iff n sc e)

/-- The bit code of the assignments of the scope of `c`. -/
private def RTBridge_A (n : ℕ) (sc : List (List ℕ)) (hsc : ScopesOK n sc)
    (c : Fin (shapeOf n sc).m) :
    (shapeOf n sc).Assign ((shapeOf n sc).scope c) ≃ Fin (2 ^ (scopeL sc c).length) :=
  RTBridge_bits (scopeL sc c) (RTBridge_scope_nodup n sc hsc c) (RTBridge_scope_lt n sc hsc c)
    (fun x => x ∈ (shapeOf n sc).scope c) (RTBridge_mem_scope n sc c)

private theorem RTBridge_sub (n : ℕ) (sc : List (List ℕ)) (a b : Fin (shapeOf n sc).m)
    (x : Fin (shapeOf n sc).n) (hx : RT.Linked (shapeOf n sc) s(a, b) x) :
    x ∈ (shapeOf n sc).scope a := by
  rw [RTBridge_L_iff, RTBridge_L_mk] at hx
  rw [RTBridge_mem_scope]
  split_ifs at hx with hab
  · simp at hx
  · unfold linkedN linked at hx
    rw [List.mem_filter, decide_eq_true_eq] at hx
    obtain ⟨h1, h2, -⟩ := hx
    rcases le_total a.1 b.1 with h | h
    · rw [min_eq_left h] at h1; exact h1
    · rw [max_eq_left h] at h2; exact h2

private theorem RTBridge_agree_iff (n : ℕ) (sc : List (List ℕ)) (hsc : ScopesOK n sc)
    (a : Fin (shapeOf n sc).m)
    (z : (b : {b : Fin (shapeOf n sc).m // b ≠ a}) → (RT.rtGI (shapeOf n sc)).D s(a, b.1))
    (y : (shapeOf n sc).Assign ((shapeOf n sc).scope a)) :
    (∀ (b : {b : Fin (shapeOf n sc).m // b ≠ a})
      (x : {x // RT.Linked (shapeOf n sc) s(a, b.1) x}) (hx : x.1 ∈ (shapeOf n sc).scope a),
        z b x = y ⟨x.1, hx⟩) ↔
    rtAgree sc a (fun b => if h : b < sc.length then
        (if h' : (⟨b, h⟩ : Fin (shapeOf n sc).m) ≠ a then
          (RTBridge_enc n sc hsc s(a, ⟨b, h⟩) (z ⟨⟨b, h⟩, h'⟩)).val else 0) else 0)
      (RTBridge_A n sc hsc a y).val := by
  have hL : ∀ B : Fin (shapeOf n sc).m, B ≠ a → linkedN sc a B = RTBridge_L n sc s(a, B) :=
    fun B hB => by rw [RTBridge_L_mk, ite_eq_right (Ne.symm hB)]
  have key : ∀ (B : Fin (shapeOf n sc).m) (hB : B ≠ a), _ :=
    fun B hB => RTBridge_agree (scopeL sc a) (RTBridge_L n sc s(a, B))
      (RTBridge_scope_nodup n sc hsc a) (RTBridge_L_nodup n sc hsc _)
      (RTBridge_scope_lt n sc hsc a) (RTBridge_L_lt n sc hsc _)
      (fun x => x ∈ (shapeOf n sc).scope a) (RT.Linked (shapeOf n sc) s(a, B))
      (RTBridge_mem_scope n sc a) (RTBridge_L_iff n sc _) (RTBridge_sub n sc a B)
      (z ⟨B, hB⟩) y
  unfold rtAgree
  constructor
  · intro h b hb hba i hi
    have hBa : (⟨b, hb⟩ : Fin (shapeOf n sc).m) ≠ a := fun e => hba (congrArg Fin.val e)
    dsimp only
    simp only [dite_eq_left hb, dite_eq_left hBa]
    rw [hL _ hBa] at hi ⊢
    exact (key _ hBa).2 (fun x => h ⟨_, hBa⟩ x (RTBridge_sub n sc a _ x.1 x.2)) i hi
  · intro h b x hx
    refine (key b.1 b.2).1 (fun i hi => ?_) x
    have h1 := h b.1.val b.1.2 (fun e => b.2 (Fin.ext e)) i (by rw [hL _ b.2]; exact hi)
    dsimp only at h1
    simp only [dite_eq_left (show b.1.val < sc.length from b.1.2), dite_eq_left b.2] at h1
    rw [hL _ b.2] at h1
    exact h1

private theorem RTBridge_env {R : Type} (n : ℕ) (sc : List (List ℕ)) (hsc : ScopesOK n sc)
    (f : ℕ → ℕ → R) (a : Fin (shapeOf n sc).m)
    (y : (shapeOf n sc).Assign ((shapeOf n sc).scope a)) :
    rtEnvOf n sc f ⟨a, y⟩ = f a (RTBridge_A n sc hsc a y).val := by
  unfold rtEnvOf
  congr 1
  unfold RTBridge_A
  symm
  refine (RTBridge_bits_val _ _ _ _ _ y).trans ?_
  refine Eq.trans ?_ (Finset.sum_range _).symm
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 1
  symm
  have hi : (scopeL sc a).getD i 0 = (scopeL sc a)[i] := List.getD_eq_getElem _ _ i.2
  have hlt : (scopeL sc a)[i] < n := RTBridge_scope_lt n sc hsc a _ (List.getElem_mem _)
  have hmem : (⟨(scopeL sc a)[i], hlt⟩ : Fin (shapeOf n sc).n) ∈ (shapeOf n sc).scope a :=
    (RTBridge_mem_scope n sc a _).2 (List.getElem_mem _)
  simp only [hi, dite_eq_left hlt, dite_eq_left hmem]
  congr 2
  apply Subtype.ext; apply Fin.ext; exact hi

variable {R : Type} [CommRing R]

theorem CG_rt_Z (n : ℕ) (sc : List (List ℕ)) (hsc : ScopesOK n sc) (f : ℕ → ℕ → R) :
    (CG_rt sc f).Z = (RT.rtGI (shapeOf n sc)).Z R (rtEnvOf n sc f) := by
  refine CG_Z_eq_GI_Z (RT.rtGI (shapeOf n sc)) (rtEnvOf n sc f) (CG_rt sc f) (Equiv.refl _)
    (fun e => 2 ^ (RTBridge_L n sc e).length) (RTBridge_enc n sc hsc) ?_ ?_
  · intro a b hab
    show 2 ^ (linkedN sc a b).length = 2 ^ (if a = b then [] else linkedN sc a b).length
    rw [ite_eq_right (ne_of_lt hab)]
  · intro a z
    simp only [CG_rt, RT.rtGI, OVal.sum, OVal.ev]
    rw [Finset.sum_range, Finset.sum_filter]
    symm
    apply Fintype.sum_equiv (RTBridge_A n sc hsc a)
    intro y
    refine if_congr ?_ ?_ rfl
    · exact RTBridge_agree_iff n sc hsc a z y
    · exact RTBridge_env n sc hsc f a y

theorem CG_rt_Z_eq_partitionFn (n : ℕ) (sc : List (List ℕ)) (hsc : ScopesOK n sc)
    (hcov : ∀ x < n, ∃ c < sc.length, x ∈ scopeL sc c) (f : ℕ → ℕ → R) :
    (CG_rt sc f).Z =
      RingCSPSpec.partitionFn (shapeOf n sc) R (fun c y => rtEnvOf n sc f ⟨c, y⟩) := by
  rw [CG_rt_Z n sc hsc f]
  have hcov' : ∀ x : Fin (shapeOf n sc).n, ∃ c, x ∈ (shapeOf n sc).scope c := by
    intro x
    obtain ⟨c, hc, hx⟩ := hcov x.val x.2
    exact ⟨⟨c, hc⟩, (RTBridge_mem_scope n sc ⟨c, hc⟩ x).2 hx⟩
  exact RT.Z_rtGI (shapeOf n sc) hcov' R (rtEnvOf n sc f)

theorem cwidth_shapeOf (n : ℕ) (sc : List (List ℕ)) (hsc : ScopesOK n sc)
    (c : Fin (shapeOf n sc).m) : (shapeOf n sc).cwidth c = ((scopeL sc c).length : ℝ) := by
  unfold RingCSPSpec.Shape.cwidth RingCSPSpec.Shape.width
  have h2 : ∀ x, Real.logb 2 ((shapeOf n sc).dom x : ℝ) = 1 := fun x => by
    simp [shapeOf, Real.logb_self_eq_one]
  simp only [h2, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [RTBridge_card_scope n sc hsc c]

theorem totalWidth_shapeOf (n : ℕ) (sc : List (List ℕ)) (hsc : ScopesOK n sc) :
    (shapeOf n sc).totalWidth = (totalLen sc : ℝ) := by
  unfold RingCSPSpec.Shape.totalWidth
  simp only [cwidth_shapeOf n sc hsc]
  rw [RTBridge_totalLen]
  push_cast
  exact Fin.sum_univ_eq_sum_range (fun j => ((scopeL sc j).length : ℝ)) sc.length

theorem blockOf_eq_blockNat (n : ℕ) (sc : List (List ℕ)) (hsc : ScopesOK n sc) (g : ℕ)
    (hg : 0 < g) (c : Fin (shapeOf n sc).m) :
    (RT.blockOf (shapeOf n sc) g hg c).val = blockNat g sc c := by
  have hP : RT.prefixW (shapeOf n sc) c = (prefixLen sc c : ℝ) := by
    unfold RT.prefixW
    simp only [cwidth_shapeOf n sc hsc]
    rw [RTBridge_prefixLen, Finset.sum_filter]
    simp only [Fin.lt_def]
    rw [show (∑ x : Fin (shapeOf n sc).m, if x.val < c.val then ((scopeL sc x).length : ℝ) else 0) =
      ∑ j ∈ Finset.range sc.length, if j < c.val then ((scopeL sc j).length : ℝ) else 0 from
      Fin.sum_univ_eq_sum_range (fun j => if j < c.val then ((scopeL sc j).length : ℝ) else 0)
      sc.length, ← Finset.sum_filter]
    have hr : (Finset.range sc.length).filter (fun j => j < c.val) = Finset.range c.val := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]
      have := c.2; simp only [shapeOf] at this; omega
    rw [hr]; push_cast; rfl
  show min (g - 1) ⌊(g : ℝ) * RT.prefixW (shapeOf n sc) c / (shapeOf n sc).totalWidth⌋₊ = _
  rw [hP, totalWidth_shapeOf n sc hsc, blockNat]
  congr 1
  rw [← Nat.floor_div_eq_div (K := ℝ)]
  push_cast; rfl

theorem blockNat_lt (g : ℕ) (hg : 0 < g) (sc : List (List ℕ)) (c : ℕ) : blockNat g sc c < g := by
  unfold blockNat; omega

end RingCSP.Alg
