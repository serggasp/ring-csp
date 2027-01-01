module

public import RingCSP.Unif.UNodeDefs
public import RingCSP.Rcsp.GenDefs

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform RingCSP.Rcsp RingCSP.Alg

private theorem UNRtCard_scope (S : Shape) (c : Fin S.m) :
    (sdata S).scope c.val = (scopeList S c).map Fin.val := by
  simp [SData.scope, sdata, List.getD_eq_getElem?_getD]

private theorem UNRtCard_d (S : Shape) (x : Fin S.n) : (sdata S).d x.val = S.dom x := by
  simp [SData.d, sdata, List.getD_eq_getElem?_getD]

private theorem UNRtCard_nodup (S : Shape) (c : Fin S.m) : ((sdata S).scope c.val).Nodup := by
  rw [UNRtCard_scope]
  exact List.Nodup.map Fin.val_injective (Finset.sort_nodup _ _)

private theorem UNRtCard_mem (S : Shape) (c : Fin S.m) (x : Fin S.n) :
    x ∈ S.scope c ↔ x.val ∈ scopeL (sdata S).sc c.val := by
  show _ ↔ x.val ∈ (sdata S).scope c.val
  rw [UNRtCard_scope, List.mem_map]
  constructor
  · intro h
    exact ⟨x, by simpa [scopeList] using h, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    have hyx' : y = x := Fin.ext hyx
    rw [hyx'] at hy
    simpa [scopeList] using hy

private theorem UNRtCard_lt (S : Shape) (c : Fin S.m) (k : ℕ)
    (hk : k ∈ (sdata S).scope c.val) : k < S.n := by
  rw [UNRtCard_scope, List.mem_map] at hk
  obtain ⟨y, -, rfl⟩ := hk
  exact y.2

private theorem UNRtCard_cProd (S : Shape) (c : Fin S.m) :
    cProd (sdata S) c.val = ∏ x ∈ S.scope c, S.dom x := by
  have h1 : ((scopeList S c).map (fun x => S.dom x)).prod = ∏ x ∈ S.scope c, S.dom x := by
    unfold scopeList
    rw [← Finset.prod_map_toList]
    exact ((Finset.sort_perm_toList _ _).map _).prod_eq
  rw [← h1, cProd, UNRtCard_scope, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp [UNRtCard_d]

private theorem UNRtCard_zip {α : Type} [LinearOrder α] (l : List α) (hl : l.Pairwise (· < ·))
    (u v : α) :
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

private theorem UNRtCard_cons_sorted (S : Shape) (x : Fin S.n) :
    (RT.cons S x).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange _).filter _

private theorem UNRtCard_mem_cons (S : Shape) (x : Fin S.n) (c : Fin S.m) :
    c ∈ RT.cons S x ↔ x.val ∈ scopeL (sdata S).sc c.val := by
  rw [← UNRtCard_mem]; simp [RT.cons]

private theorem UNRtCard_linked_iff (S : Shape) (a b : Fin S.m) (hab : a < b) (x : Fin S.n) :
    RT.Linked S s(a, b) x ↔ x.val ∈ linked (sdata S).sc a.val b.val := by
  unfold RT.Linked RT.links
  simp only [linked, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨u, v⟩, hp, he⟩
    rw [UNRtCard_zip _ (UNRtCard_cons_sorted S x)] at hp
    obtain ⟨hu, hv, huv, hmin⟩ := hp
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only at h1 h2
      rw [h1, h2] at hmin
      rw [h1, UNRtCard_mem_cons] at hu
      rw [h2, UNRtCard_mem_cons] at hv
      refine ⟨hu, hv, fun c'' hc'' hac'' hx => ?_⟩
      have hc''m : c'' < S.m := lt_trans hc'' b.2
      have := hmin ⟨c'', hc''m⟩ ((UNRtCard_mem_cons S x _).2 hx) (Fin.lt_def.2 hac'')
      exact absurd this (not_le.2 (Fin.lt_def.2 hc''))
    · simp only at h1 h2
      rw [h1, h2] at huv
      exact absurd (lt_trans huv hab) (lt_irrefl _)
  · rintro ⟨hu, hv, hmin⟩
    refine ⟨(a, b), (UNRtCard_zip _ (UNRtCard_cons_sorted S x) a b).2
      ⟨(UNRtCard_mem_cons S x a).2 hu, (UNRtCard_mem_cons S x b).2 hv, hab,
        fun w hw haw => ?_⟩, rfl⟩
    by_contra hwb
    push Not at hwb
    exact hmin w.val hwb haw ((UNRtCard_mem_cons S x w).1 hw)

private theorem UNRtCard_card (S : Shape) (a b : Fin S.m) :
    Fintype.card ((RT.rtGI S).D s(a, b)) =
      ∏ x ∈ Finset.univ.filter (fun x => RT.Linked S s(a, b) x), S.dom x := by
  have h1 : Fintype.card ((RT.rtGI S).D s(a, b)) =
      ∏ x : {x : Fin S.n // RT.Linked S s(a, b) x}, S.dom x.1 := by
    show Fintype.card ((x : {x : Fin S.n // RT.Linked S s(a, b) x}) → Fin (S.dom x.1)) = _
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
  rw [h1]
  exact (Finset.prod_subtype _ (fun x => by simp) _).symm

private theorem UNRtCard_edge (S : Shape) (a b : Fin S.m) (h : a < b) :
    edgeS (sdata S) a.val b.val =
      ∏ x ∈ Finset.univ.filter (fun x => RT.Linked S s(a, b) x), S.dom x := by
  have hl : linkedN (sdata S).sc a.val b.val = linked (sdata S).sc a.val b.val := by
    unfold linkedN
    rw [min_eq_left (Fin.le_def.1 h.le), max_eq_right (Fin.le_def.1 h.le)]
  have hnd : (linked (sdata S).sc a.val b.val).Nodup :=
    List.Nodup.filter _ (UNRtCard_nodup S a)
  have hsum : edgeS (sdata S) a.val b.val =
      ∏ x ∈ (linked (sdata S).sc a.val b.val).toFinset, (sdata S).d x := by
    unfold edgeS
    rw [hl, List.prod_toFinset _ hnd]
  rw [hsum]
  have hT : (linked (sdata S).sc a.val b.val).toFinset =
      (Finset.univ.filter (fun x => RT.Linked S s(a, b) x)).map Fin.valEmbedding := by
    ext x
    rw [List.mem_toFinset, Finset.mem_map]
    constructor
    · intro hx
      have hxn : x < S.n := UNRtCard_lt S a x (List.mem_of_mem_filter hx)
      refine ⟨⟨x, hxn⟩, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (UNRtCard_linked_iff S a b h _).2 hx⟩
    · rintro ⟨y, hy, rfl⟩
      rw [Finset.mem_filter] at hy
      exact (UNRtCard_linked_iff S a b h y).1 hy.2
  rw [hT, Finset.prod_map]
  exact Finset.prod_congr rfl (fun x _ => UNRtCard_d S x)

private theorem UNRtCard_edge_comm (sd : SData) (a b : ℕ) : edgeS sd a b = edgeS sd b a := by
  unfold edgeS linkedN
  rw [min_comm, max_comm]

/-- The edge size of `{a, b}` is the number of values of the variables linked on it. -/
theorem edgeS_card (S : Shape) (a b : Fin S.m) (hab : a ≠ b) :
    edgeS (sdata S) a b = Fintype.card ((RT.rtGI S).D s(a, b)) := by
  rw [UNRtCard_card]
  rcases lt_or_gt_of_ne hab with h | h
  · exact UNRtCard_edge S a b h
  · rw [Sym2.eq_swap, UNRtCard_edge_comm, UNRtCard_edge S b a h]

/-- The number of scope assignments of `c`. -/
theorem cProd_card (S : Shape) (c : Fin S.m) :
    cProd (sdata S) c = Fintype.card (S.Assign (S.scope c)) := by
  rw [UNRtCard_cProd]
  show _ = Fintype.card ((x : S.scope c) → Fin (S.dom x))
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact (Finset.prod_coe_sort _ _).symm

end RingCSP.Unif
