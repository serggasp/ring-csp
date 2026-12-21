module

public import RingCSP.Unif.UNodeDefs
public import RingCSP.Unif.SInstr
public import RingCSP.Unif.UNRtCard
public import RingCSP.Alg.RTBridge
public import RingCSP.Rcsp.RTZ

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg

/-! ### Generic mixed-radix codes -/

private def UNRtZ_eqv {n : ℕ} (L : List ℕ) (hL : L.Nodup) (hn : ∀ k ∈ L, k < n)
    (P : Fin n → Prop) (hP : ∀ x, P x ↔ x.val ∈ L) : {x // P x} ≃ Fin L.length where
  toFun x := ⟨L.idxOf x.1.val, List.idxOf_lt_length_iff.2 ((hP _).1 x.2)⟩
  invFun i := ⟨⟨L[i], hn _ (List.getElem_mem _)⟩, (hP _).2 (List.getElem_mem _)⟩
  left_inv x := by
    apply Subtype.ext; apply Fin.ext
    exact List.getElem_idxOf _
  right_inv i := by
    apply Fin.ext
    exact hL.idxOf_getElem i i.2

set_option linter.unusedVariables false in
private theorem UNRtZ_dsget {n : ℕ} (dom : Fin n → ℕ) (hpos : ∀ x, 0 < dom x) (dl : ℕ → ℕ)
    (hdl : ∀ x : Fin n, dl x.val = dom x) (L : List ℕ) (hL : L.Nodup) (hn : ∀ k ∈ L, k < n)
    (P : Fin n → Prop) (hP : ∀ x, P x ↔ x.val ∈ L) (x : {x // P x}) :
    (L.map dl).getD (L.idxOf x.1.val) 1 = dom x.1 := by
  have hi := List.idxOf_lt_length_iff.2 ((hP _).1 x.2)
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_idxOf, hdl]

set_option linter.unusedVariables false in
private theorem UNRtZ_dsget' {n : ℕ} (dom : Fin n → ℕ) (hpos : ∀ x, 0 < dom x) (dl : ℕ → ℕ)
    (hdl : ∀ x : Fin n, dl x.val = dom x) (L : List ℕ) (hL : L.Nodup) (hn : ∀ k ∈ L, k < n)
    (P : Fin n → Prop) (hP : ∀ x, P x ↔ x.val ∈ L) (i : ℕ) (hi : i < L.length) :
    (L.map dl).getD i 1 = dom ⟨L[i], hn _ (List.getElem_mem _)⟩ := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, ← hdl]

set_option linter.unusedVariables false in
private def UNRtZ_word {n : ℕ} (dom : Fin n → ℕ) (hpos : ∀ x, 0 < dom x) (dl : ℕ → ℕ)
    (hdl : ∀ x : Fin n, dl x.val = dom x) (L : List ℕ) (hL : L.Nodup) (hn : ∀ k ∈ L, k < n)
    (P : Fin n → Prop) (hP : ∀ x, P x ↔ x.val ∈ L) (v : (x : {x // P x}) → Fin (dom x.1)) : List ℕ :=
  List.ofFn fun i : Fin L.length => (v ((UNRtZ_eqv L hL hn P hP).symm i)).val

private theorem UNRtZ_word_ok {n : ℕ} (dom : Fin n → ℕ) (hpos : ∀ x, 0 < dom x) (dl : ℕ → ℕ)
    (hdl : ∀ x : Fin n, dl x.val = dom x) (L : List ℕ) (hL : L.Nodup) (hn : ∀ k ∈ L, k < n)
    (P : Fin n → Prop) (hP : ∀ x, P x ↔ x.val ∈ L) (v : (x : {x // P x}) → Fin (dom x.1)) :
    (UNRtZ_word dom hpos dl hdl L hL hn P hP v).length = (L.map dl).length ∧
    ∀ i < (UNRtZ_word dom hpos dl hdl L hL hn P hP v).length,
      (UNRtZ_word dom hpos dl hdl L hL hn P hP v).getD i 0 < (L.map dl).getD i 1 := by
  refine ⟨by simp [UNRtZ_word], fun i hi => ?_⟩
  have hi' : i < L.length := by simpa [UNRtZ_word] using hi
  rw [UNRtZ_dsget' dom hpos dl hdl L hL hn P hP i hi', List.getD_eq_getElem _ _ hi]
  simp only [UNRtZ_word, List.getElem_ofFn]
  exact (v _).isLt

private def UNRtZ_enc {n : ℕ} (dom : Fin n → ℕ) (hpos : ∀ x, 0 < dom x) (dl : ℕ → ℕ)
    (hdl : ∀ x : Fin n, dl x.val = dom x) (L : List ℕ) (hL : L.Nodup) (hn : ∀ k ∈ L, k < n)
    (P : Fin n → Prop) (hP : ∀ x, P x ↔ x.val ∈ L) : ((x : {x // P x}) → Fin (dom x.1)) ≃ Fin ((L.map dl).prod) where
  toFun v := ⟨mrEncode (L.map dl) (UNRtZ_word dom hpos dl hdl L hL hn P hP v),
    mrEncode_lt _ _ (UNRtZ_word_ok dom hpos dl hdl L hL hn P hP v).1 (UNRtZ_word_ok dom hpos dl hdl L hL hn P hP v).2⟩
  invFun k x := ⟨mrDigit (L.map dl) k (L.idxOf x.1.val), by
    rw [← UNRtZ_dsget dom hpos dl hdl L hL hn P hP x]
    exact mrDigit_lt _ _ _ (by rw [UNRtZ_dsget dom hpos dl hdl L hL hn P hP x]; exact hpos _)⟩
  left_inv v := by
    funext x
    apply Fin.ext
    have hi := List.idxOf_lt_length_iff.2 ((hP _).1 x.2)
    simp only
    rw [mrDigit_mrEncode _ _ (UNRtZ_word_ok dom hpos dl hdl L hL hn P hP v).1 (UNRtZ_word_ok dom hpos dl hdl L hL hn P hP v).2 _ (by simpa using hi)]
    rw [List.getD_eq_getElem _ _ (by simpa [UNRtZ_word] using hi)]
    simp only [UNRtZ_word, List.getElem_ofFn]
    exact congrArg (fun t => (v t).val) ((UNRtZ_eqv L hL hn P hP).symm_apply_apply x)
  right_inv k := by
    apply Fin.ext
    simp only
    apply mrDigit_inj (L.map dl) _ _
      (mrEncode_lt _ _ (UNRtZ_word_ok dom hpos dl hdl L hL hn P hP _).1 (UNRtZ_word_ok dom hpos dl hdl L hL hn P hP _).2) k.2
    intro i hi
    rw [mrDigit_mrEncode _ _ (UNRtZ_word_ok dom hpos dl hdl L hL hn P hP _).1 (UNRtZ_word_ok dom hpos dl hdl L hL hn P hP _).2 _ hi]
    have hi' : i < L.length := by simpa using hi
    rw [List.getD_eq_getElem _ _ (by simpa [UNRtZ_word] using hi')]
    simp only [UNRtZ_word, List.getElem_ofFn]
    show mrDigit _ _ (L.idxOf L[i]) = _
    rw [hL.idxOf_getElem i hi']

/-- The key property: digit `idxOf x` of the code is the value at `x`. -/
private theorem UNRtZ_enc_digit {n : ℕ} (dom : Fin n → ℕ) (hpos : ∀ x, 0 < dom x) (dl : ℕ → ℕ)
    (hdl : ∀ x : Fin n, dl x.val = dom x) (L : List ℕ) (hL : L.Nodup) (hn : ∀ k ∈ L, k < n)
    (P : Fin n → Prop) (hP : ∀ x, P x ↔ x.val ∈ L) (v : (x : {x // P x}) → Fin (dom x.1)) (x : {x // P x}) :
    mrDigit (L.map dl) (UNRtZ_enc dom hpos dl hdl L hL hn P hP v).val (L.idxOf x.1.val) = (v x).val := by
  have := congrArg (fun w => (w x).val) ((UNRtZ_enc dom hpos dl hdl L hL hn P hP).left_inv v)
  exact this

/-! ### Consecutive elements of a sorted list -/

private theorem UNRtZ_zip {α : Type} [LinearOrder α] (l : List α) (hl : l.Pairwise (· < ·)) (u v : α) :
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

/-! ### The data of a shape -/

private theorem UNRtZ_len (S : Shape) : (sdata S).sc.length = S.m := by simp [sdata]

private theorem UNRtZ_d (S : Shape) (x : Fin S.n) : (sdata S).d x.val = S.dom x := by
  simp [SData.d, sdata, List.getD_eq_getElem?_getD]

private theorem UNRtZ_scope (S : Shape) (c : Fin S.m) :
    (sdata S).scope c.val = (RingCSPSpecUniform.scopeList S c).map Fin.val := by
  simp [SData.scope, sdata, List.getD_eq_getElem?_getD]

private theorem UNRtZ_scope_nodup (S : Shape) (c : Fin S.m) : ((sdata S).scope c.val).Nodup := by
  rw [UNRtZ_scope]
  exact (Finset.sort_nodup _ _).map Fin.val_injective

private theorem UNRtZ_scope_lt (S : Shape) (c : Fin S.m) : ∀ k ∈ (sdata S).scope c.val, k < S.n := by
  rw [UNRtZ_scope]
  intro k hk
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hk
  exact x.2

private theorem UNRtZ_mem_scope (S : Shape) (c : Fin S.m) (x : Fin S.n) :
    x ∈ S.scope c ↔ x.val ∈ (sdata S).scope c.val := by
  rw [UNRtZ_scope, List.mem_map]
  constructor
  · intro h
    exact ⟨x, (Finset.mem_sort _).2 h, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    rw [← Fin.ext hyx]
    exact (Finset.mem_sort _).1 hy

/-! ### Copies on pairs of constraints -/

private theorem UNRtZ_mem_cons (S : Shape) (x : Fin S.n) (c : Fin S.m) :
    c ∈ RT.cons S x ↔ x.val ∈ scopeL (sdata S).sc c := by
  show _ ↔ x.val ∈ (sdata S).scope c.val
  rw [← UNRtZ_mem_scope]; simp [RT.cons]

private theorem UNRtZ_cons_sorted (S : Shape) (x : Fin S.n) : (RT.cons S x).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange _).filter _

private theorem UNRtZ_linked_iff (S : Shape) (a b : Fin S.m) (hab : a < b) (x : Fin S.n) :
    RT.Linked S s(a, b) x ↔ x.val ∈ linked (sdata S).sc a b := by
  unfold RT.Linked RT.links
  simp only [linked, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨u, v⟩, hp, he⟩
    rw [UNRtZ_zip _ (UNRtZ_cons_sorted S x)] at hp
    obtain ⟨hu, hv, huv, hmin⟩ := hp
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only at h1 h2
      rw [h1, h2] at hmin
      rw [h1, UNRtZ_mem_cons] at hu
      rw [h2, UNRtZ_mem_cons] at hv
      refine ⟨hu, hv, fun c'' hc'' hac'' hx => ?_⟩
      have hc''m : c'' < S.m := lt_trans hc'' b.2
      have := hmin ⟨c'', hc''m⟩ ((UNRtZ_mem_cons S x _).2 hx) (Fin.lt_def.2 hac'')
      exact absurd this (not_le.2 (Fin.lt_def.2 hc''))
    · simp only at h1 h2
      rw [h1, h2] at huv
      exact absurd (lt_trans huv hab) (lt_irrefl _)
  · rintro ⟨hu, hv, hmin⟩
    refine ⟨(a, b), (UNRtZ_zip _ (UNRtZ_cons_sorted S x) a b).2
      ⟨(UNRtZ_mem_cons S x a).2 hu, (UNRtZ_mem_cons S x b).2 hv, hab,
        fun w hw haw => ?_⟩, rfl⟩
    by_contra hwb
    push Not at hwb
    exact hmin w.val hwb haw ((UNRtZ_mem_cons S x w).1 hw)

private theorem UNRtZ_not_linked_diag (S : Shape) (a : Fin S.m) (x : Fin S.n) :
    ¬ RT.Linked S s(a, a) x := by
  rintro ⟨⟨u, v⟩, hp, he⟩
  obtain ⟨-, -, huv, -⟩ := (UNRtZ_zip _ (UNRtZ_cons_sorted S x) u v).1 hp
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    · simp only at h1 h2; rw [h1, h2] at huv; exact lt_irrefl _ huv

/-- The variables copied on the pair `e` (none on the diagonal). -/
private def UNRtZ_L (S : Shape) : Sym2 (Fin S.m) → List ℕ :=
  Sym2.lift ⟨fun a b => if a = b then [] else linkedN (sdata S).sc a b, fun a b => by
    dsimp only; unfold linkedN; split_ifs <;> simp_all [min_comm, max_comm, eq_comm]⟩

private theorem UNRtZ_L_mk (S : Shape) (a b : Fin S.m) :
    UNRtZ_L S s(a, b) = if a = b then [] else linkedN (sdata S).sc a b := rfl

private theorem UNRtZ_L_sub (S : Shape) (e : Sym2 (Fin S.m)) :
    ∃ c : Fin S.m, ∀ k ∈ UNRtZ_L S e, k ∈ (sdata S).scope c.val := by
  induction e using Sym2.ind with
  | h a b =>
    rw [UNRtZ_L_mk]
    split_ifs
    · exact ⟨a, by simp⟩
    · refine ⟨if a.1 ≤ b.1 then a else b, fun k hk => ?_⟩
      have := (List.mem_filter.1 hk).1
      split_ifs with h
      · rwa [min_eq_left h] at this
      · rwa [min_eq_right (by omega)] at this

private theorem UNRtZ_L_nodup (S : Shape) (e : Sym2 (Fin S.m)) : (UNRtZ_L S e).Nodup := by
  induction e using Sym2.ind with
  | h a b =>
    rw [UNRtZ_L_mk]
    split_ifs
    · exact List.nodup_nil
    · unfold linkedN linked
      refine List.Nodup.filter _ ?_
      have h1 := UNRtZ_scope_nodup S a
      have h2 := UNRtZ_scope_nodup S b
      rcases le_total a.1 b.1 with h | h
      · rw [min_eq_left h]; exact h1
      · rw [min_eq_right h]; exact h2

private theorem UNRtZ_L_lt (S : Shape) (e : Sym2 (Fin S.m)) : ∀ k ∈ UNRtZ_L S e, k < S.n := by
  obtain ⟨c, hc⟩ := UNRtZ_L_sub S e
  exact fun k hk => UNRtZ_scope_lt S c k (hc k hk)

private theorem UNRtZ_L_iff (S : Shape) (e : Sym2 (Fin S.m)) (x : Fin S.n) :
    RT.Linked S e x ↔ x.val ∈ UNRtZ_L S e := by
  induction e using Sym2.ind with
  | h a b =>
    rw [UNRtZ_L_mk]
    rcases lt_trichotomy a b with h | h | h
    · rw [ite_eq_right (ne_of_lt h), linkedN, min_eq_left (Fin.le_def.1 h.le),
        max_eq_right (Fin.le_def.1 h.le)]
      exact UNRtZ_linked_iff S a b h x
    · subst h
      rw [ite_eq_left rfl]
      simp only [List.not_mem_nil, iff_false]
      exact UNRtZ_not_linked_diag S a x
    · rw [ite_eq_right (ne_of_gt h), linkedN, min_eq_right (Fin.le_def.1 h.le),
        max_eq_left (Fin.le_def.1 h.le), Sym2.eq_swap]
      exact UNRtZ_linked_iff S b a h x

private theorem UNRtZ_sub (S : Shape) (a b : Fin S.m) (x : Fin S.n) (hx : RT.Linked S s(a, b) x) :
    x ∈ S.scope a := by
  rw [UNRtZ_L_iff, UNRtZ_L_mk] at hx
  rw [UNRtZ_mem_scope]
  split_ifs at hx with hab
  · simp at hx
  · unfold linkedN linked at hx
    rw [List.mem_filter, decide_eq_true_eq] at hx
    obtain ⟨h1, h2, -⟩ := hx
    rcases le_total a.1 b.1 with h | h
    · rw [min_eq_left h] at h1; exact h1
    · rw [max_eq_left h] at h2; exact h2

/-- The mixed-radix code of the copies on the pair `e`. -/
private def UNRtZ_E (S : Shape) (e : Sym2 (Fin S.m)) :
    (RT.rtGI S).D e ≃ Fin (((UNRtZ_L S e).map (sdata S).d).prod) :=
  UNRtZ_enc (fun x => S.dom x) S.dom_pos (sdata S).d (UNRtZ_d S) (UNRtZ_L S e) (UNRtZ_L_nodup S e)
    (UNRtZ_L_lt S e) (RT.Linked S e) (UNRtZ_L_iff S e)

/-- The mixed-radix code of the assignments of the scope of `c`. -/
private def UNRtZ_A (S : Shape) (c : Fin S.m) : S.Assign (S.scope c) ≃ Fin (cProd (sdata S) c) :=
  UNRtZ_enc (fun x => S.dom x) S.dom_pos (sdata S).d (UNRtZ_d S) ((sdata S).scope c.val)
    (UNRtZ_scope_nodup S c) (UNRtZ_scope_lt S c) (fun x => x ∈ S.scope c) (UNRtZ_mem_scope S c)

private theorem UNRtZ_E_digit (S : Shape) (a b : Fin S.m) (hab : a ≠ b)
    (v : (RT.rtGI S).D s(a, b)) (x : {x // RT.Linked S s(a, b) x}) :
    mrDigit ((linkedN (sdata S).sc a b).map (sdata S).d) (UNRtZ_E S s(a, b) v).val
      ((linkedN (sdata S).sc a b).idxOf x.1.val) = (v x).val := by
  have h := UNRtZ_enc_digit (fun x => S.dom x) S.dom_pos (sdata S).d (UNRtZ_d S) (UNRtZ_L S s(a, b))
    (UNRtZ_L_nodup S _) (UNRtZ_L_lt S _) (RT.Linked S s(a, b)) (UNRtZ_L_iff S _) v x
  obtain ⟨k, hk⟩ : ∃ k, (UNRtZ_E S s(a, b) v).val = k := ⟨_, rfl⟩
  have hk' : (UNRtZ_enc (fun x => S.dom x) S.dom_pos (sdata S).d (UNRtZ_d S) (UNRtZ_L S s(a, b))
    (UNRtZ_L_nodup S _) (UNRtZ_L_lt S _) (RT.Linked S s(a, b)) (UNRtZ_L_iff S _) v).val = k := hk
  rw [hk'] at h
  rw [hk]
  have hL : UNRtZ_L S s(a, b) = linkedN (sdata S).sc a b := by rw [UNRtZ_L_mk, ite_eq_right hab]
  rw [hL] at h
  exact h

private theorem UNRtZ_A_digit (S : Shape) (c : Fin S.m) (y : S.Assign (S.scope c))
    (x : Fin S.n) (hx : x ∈ S.scope c) :
    mrDigit (((sdata S).scope c.val).map (sdata S).d) (UNRtZ_A S c y).val
      (((sdata S).scope c.val).idxOf x.val) = (y ⟨x, hx⟩).val :=
  UNRtZ_enc_digit (fun x => S.dom x) S.dom_pos (sdata S).d (UNRtZ_d S) ((sdata S).scope c.val)
    (UNRtZ_scope_nodup S c) (UNRtZ_scope_lt S c) (fun x => x ∈ S.scope c) (UNRtZ_mem_scope S c) y
    ⟨x, hx⟩

variable {R : Type} [CommRing R]

/-- **N02.** The read-twice instance of `sdata S`, answered by the constraint functions, has the
partition function as its `Z`. -/
private theorem UNRtZ_agree (S : Shape) (c : Fin S.m)
    (z : (b : {b : Fin S.m // b ≠ c}) → (RT.rtGI S).D s(c, b.1)) (w : ℕ → ℕ)
    (hw : ∀ (b : Fin S.m) (hb : b ≠ c), w b.val = (UNRtZ_E S s(c, b) (z ⟨b, hb⟩)).val)
    (y : S.Assign (S.scope c)) :
    agreeS (sdata S) c.val w (UNRtZ_A S c y).val = true ↔
      ∀ (b : {b : Fin S.m // b ≠ c}) (x : {x : Fin S.n // RT.Linked S s(c, b.1) x})
        (hx : x.1 ∈ S.scope c), z b x = y ⟨x.1, hx⟩ := by
  unfold agreeS
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, UNRtZ_len]
  constructor
  · intro h b x hx
    have hbc : b.1.val ≠ c.val := fun e => b.2 (Fin.ext e)
    have hxl : x.1.val ∈ linkedN (sdata S).sc c b.1 := by
      have := (UNRtZ_L_iff S _ x.1).1 x.2
      rwa [UNRtZ_L_mk, ite_eq_right (Ne.symm b.2)] at this
    have hi := List.idxOf_lt_length_iff.2 hxl
    rcases h b.1.val b.1.2 with h1 | h1
    · exact absurd h1 hbc
    have h2 := h1 _ hi
    rw [List.getD_eq_getElem _ _ hi, List.getElem_idxOf, hw b.1 b.2,
      UNRtZ_E_digit S c b.1 (Ne.symm b.2), UNRtZ_A_digit S c y x.1 hx] at h2
    exact Fin.ext h2
  · intro h b hb
    by_cases hbc : b = c.val
    · exact Or.inl hbc
    right
    intro i hi
    have hBc : (⟨b, hb⟩ : Fin S.m) ≠ c := fun e => hbc (congrArg Fin.val e)
    have hLB : UNRtZ_L S s(c, ⟨b, hb⟩) = linkedN (sdata S).sc c b := by
      rw [UNRtZ_L_mk, ite_eq_right (Ne.symm hBc)]
    have hmem : (linkedN (sdata S).sc c b)[i] ∈ UNRtZ_L S s(c, ⟨b, hb⟩) := by
      rw [hLB]; exact List.getElem_mem _
    have hnd : (linkedN (sdata S).sc c b).Nodup := hLB ▸ UNRtZ_L_nodup S _
    have hlt : (linkedN (sdata S).sc c b)[i] < S.n := UNRtZ_L_lt S _ _ hmem
    have hlk : RT.Linked S s(c, ⟨b, hb⟩) ⟨_, hlt⟩ := (UNRtZ_L_iff S _ ⟨_, hlt⟩).2 hmem
    have hx : (⟨_, hlt⟩ : Fin S.n) ∈ S.scope c := UNRtZ_sub S c _ _ hlk
    have e1 := UNRtZ_E_digit S c ⟨b, hb⟩ (Ne.symm hBc) (z ⟨⟨b, hb⟩, hBc⟩) ⟨⟨_, hlt⟩, hlk⟩
    have e2 := UNRtZ_A_digit S c y ⟨_, hlt⟩ hx
    simp only at e1 e2
    rw [hnd.idxOf_getElem i hi] at e1
    rw [List.getD_eq_getElem _ _ hi]
    have hw' := hw ⟨b, hb⟩ hBc
    simp only at hw'
    rw [hw', e1, e2, h ⟨⟨b, hb⟩, hBc⟩ ⟨⟨_, hlt⟩, hlk⟩ hx]

private theorem UNRtZ_env (S : Shape) (f : Fns S R) (c : Fin S.m) (y : S.Assign (S.scope c)) :
    envS S f (c.val, digitsS (sdata S) c.val (UNRtZ_A S c y).val) = f c y := by
  unfold envS
  rw [dite_eq_left c.2]
  congr 1
  funext x
  apply Fin.ext
  unfold assignOf digitsS
  have hnd : (RingCSPSpecUniform.scopeList S c).Nodup := Finset.sort_nodup _ _
  have hmem : x.1 ∈ RingCSPSpecUniform.scopeList S c := (Finset.mem_sort _).2 x.2
  have hj := List.idxOf_lt_length_iff.2 hmem
  have hlen : ((sdata S).scope c.val).length = (RingCSPSpecUniform.scopeList S c).length := by
    rw [UNRtZ_scope, List.length_map]
  have hj2 : (RingCSPSpecUniform.scopeList S c).idxOf x.1 < ((sdata S).scope c.val).length := by
    rw [hlen]; exact hj
  have hidx : ((sdata S).scope c.val).idxOf x.1.val = (RingCSPSpecUniform.scopeList S c).idxOf x.1 := by
    have h1 : ((sdata S).scope c.val)[(RingCSPSpecUniform.scopeList S c).idxOf x.1]'hj2 = x.1.val := by
      simp only [UNRtZ_scope, List.getElem_map, List.getElem_idxOf]
    conv_lhs => rw [← h1]
    exact (UNRtZ_scope_nodup S c).idxOf_getElem _ hj2
  show ((List.range ((sdata S).scope c.val).length).map (fun i =>
    mrDigit (((sdata S).scope c.val).map (sdata S).d) (UNRtZ_A S c y).val i)).getD
      ((RingCSPSpecUniform.scopeList S c).idxOf x.1) 0 % S.dom x.1 = (y x).val
  rw [List.getD_eq_getElem _ _ (by simpa using hj2)]
  simp only [List.getElem_map, List.getElem_range]
  rw [← hidx, UNRtZ_A_digit S c y x.1 x.2]
  exact Nat.mod_eq_of_lt (y x).isLt

theorem CG_rtS_Z (S : Shape) (hS : S.Reduced) (f : Fns S R) :
    (CG_rtS (sdata S) (envS S f)).Z = partitionFn S R f := by
  have hZ := RT.Z_rtGI S hS.2.2.2 R (fun q => f q.1 q.2)
  have hP : partitionFn S R f = (RT.rtGI S).Z R (fun q => f q.1 q.2) := hZ.symm
  rw [hP]
  have hN : (CG_rtS (sdata S) (envS S f)).N = S.m := UNRtZ_len S
  refine CG_Z_eq_GI_Z (RT.rtGI S) (fun q => f q.1 q.2) (CG_rtS (sdata S) (envS S f))
    (finCongr hN.symm) (fun e => ((UNRtZ_L S e).map (sdata S).d).prod) (UNRtZ_E S) ?_ ?_
  · intro a b hab
    have ha : a.val < S.m := hN ▸ a.2
    have hb : b.val < S.m := hN ▸ b.2
    have hab' : a.val < b.val := hab
    show edgeS (sdata S) a b =
      ((UNRtZ_L S s((⟨a.val, ha⟩ : Fin S.m), ⟨b.val, hb⟩)).map (sdata S).d).prod
    rw [UNRtZ_L_mk, ite_eq_right (by intro e; have := congrArg Fin.val e; simp at this; omega)]
    rfl
  · intro a z
    simp only [CG_rtS, RT.rtGI, OVal.sum, OVal.ev]
    rw [Finset.sum_range, Finset.sum_filter]
    symm
    apply Fintype.sum_equiv (UNRtZ_A S ((finCongr hN.symm).symm a))
    intro y
    refine if_congr ?_ ?_ rfl
    · refine (UNRtZ_agree S _ z _ ?_ y).symm
      intro b hb
      have hb' : b.val < (CG_rtS (sdata S) (envS S f)).N := by rw [hN]; exact b.2
      have hba : (⟨b.val, hb'⟩ : Fin (CG_rtS (sdata S) (envS S f)).N) ≠ a := fun e => hb (by
        apply Fin.ext; have := congrArg Fin.val e; exact this)
      exact (dite_eq_left hb').trans ((dite_eq_left hba).trans rfl)
    · exact (UNRtZ_env S f _ y).symm

end RingCSP.Unif
