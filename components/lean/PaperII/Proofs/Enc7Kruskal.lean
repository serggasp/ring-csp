import PaperII.Proofs.Enc7Graph

/-! `enc:kruskal`: the Kruskal tree of the copy graph. -/

namespace PaperII.Batch7.Proofs

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF

open Classical

section General

variable {V : Type*} {G H : SimpleGraph V}

lemma reach_of_adj_reach (h : ∀ a b, G.Adj a b → H.Reachable a b) {u v : V} (hr : G.Reachable u v) :
    H.Reachable u v := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

lemma mem_of_reach (S : Set V) (h : ∀ a b, G.Adj a b → (a ∈ S ↔ b ∈ S)) {u v : V}
    (hr : G.Reachable u v) : (u ∈ S ↔ v ∈ S) := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

end General

variable {x : RedInput}

lemma gr_adj (K : Finset (Fin (M1 x))) (u v : Fin (nV x)) :
    (gr x K).Adj u v ↔ u ≠ v ∧ ∃ f ∈ K, ends x f = (u, v) ∨ ends x f = (v, u) := by
  unfold gr
  simp only [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h, ⟨f, hf, he⟩ | ⟨f, hf, he⟩⟩
    · exact ⟨h, f, hf, Or.inl he⟩
    · exact ⟨h, f, hf, Or.inr he⟩
  · rintro ⟨h, f, hf, he | he⟩
    · exact ⟨h, Or.inl ⟨f, hf, he⟩⟩
    · exact ⟨h, Or.inr ⟨f, hf, he⟩⟩

lemma gr_mono {K K' : Finset (Fin (M1 x))} (h : K ⊆ K') : gr x K ≤ gr x K' := by
  intro u v huv
  rw [gr_adj] at huv ⊢
  obtain ⟨hne, f, hf, he⟩ := huv
  exact ⟨hne, f, h hf, he⟩

lemma reach_mono {K K' : Finset (Fin (M1 x))} (h : K ⊆ K') {u v : Fin (nV x)}
    (hr : (gr x K).Reachable u v) : (gr x K').Reachable u v := hr.mono (gr_mono h)

lemma adj_ends {K : Finset (Fin (M1 x))} {f : Fin (M1 x)} (hf : f ∈ K) :
    (gr x K).Adj (ends x f).1 (ends x f).2 := gr_adj_of_mem x K f hf (ends_ne x f)

lemma gr_insert (K : Finset (Fin (M1 x))) (e : Fin (M1 x)) :
    gr x (insert e K) = gr x K ⊔ SimpleGraph.edge (ends x e).1 (ends x e).2 := by
  ext u v
  simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj, gr_adj, Finset.mem_insert]
  constructor
  · rintro ⟨hne, f, rfl | hf, he⟩
    · right; refine ⟨?_, hne⟩
      rcases he with he | he <;> rw [he] <;> simp
    · left; exact ⟨hne, f, hf, he⟩
  · rintro (⟨hne, f, hf, he⟩ | ⟨h, hne⟩)
    · exact ⟨hne, f, Or.inr hf, he⟩
    · refine ⟨hne, e, Or.inl rfl, ?_⟩
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [h1, h2]
      · right; rw [h1, h2]

/-- One step of Kruskal's algorithm. -/
noncomputable def kstep (kept : Finset (Fin (M1 x))) (e : Fin (M1 x)) : Finset (Fin (M1 x)) :=
  if (gr x kept).Reachable (ends x e).1 (ends x e).2 then kept else insert e kept

/-- The invariant: `K ⊆ P`, same reachability, `K` acyclic. -/
def KInv (K P : Finset (Fin (M1 x))) : Prop :=
  K ⊆ P ∧ (∀ u v, (gr x K).Reachable u v ↔ (gr x P).Reachable u v) ∧ (gr x K).IsAcyclic

lemma kstep_inv {K P : Finset (Fin (M1 x))} (h : KInv K P) (e : Fin (M1 x)) :
    KInv (kstep K e) (insert e P) := by
  obtain ⟨hsub, hreach, hac⟩ := h
  have adjP : ∀ a b, (gr x (insert e P)).Adj a b → (gr x P).Reachable a b ∨
      ((a = (ends x e).1 ∧ b = (ends x e).2) ∨ (a = (ends x e).2 ∧ b = (ends x e).1)) := by
    intro a b hab
    rw [gr_insert, SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hab
    rcases hab with hab | ⟨hab, _⟩
    · exact Or.inl hab.reachable
    · exact Or.inr hab
  unfold kstep
  split_ifs with hr
  · refine ⟨hsub.trans (Finset.subset_insert _ _), fun u v => ⟨fun h => reach_mono
      (Finset.subset_insert _ _) ((hreach u v).1 h), fun h => ?_⟩, hac⟩
    refine reach_of_adj_reach (fun a b hab => ?_) h
    rcases adjP a b hab with h' | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact (hreach a b).2 h'
    · exact hr
    · exact hr.symm
  · refine ⟨Finset.insert_subset_insert _ hsub, fun u v => ⟨fun h => reach_mono
      (Finset.insert_subset_insert _ hsub) h, fun h => ?_⟩, ?_⟩
    · refine reach_of_adj_reach (fun a b hab => ?_) h
      rcases adjP a b hab with h' | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact reach_mono (Finset.subset_insert _ _) ((hreach a b).2 h')
      · exact (adj_ends (Finset.mem_insert_self _ _)).reachable
      · exact (adj_ends (Finset.mem_insert_self _ _)).reachable.symm
    · rw [gr_insert]; exact hac.sup_edge_of_not_reachable hr

lemma fold_inv (l : List (Fin (M1 x))) {K P : Finset (Fin (M1 x))} (h : KInv K P) :
    KInv (l.foldl kstep K) (P ∪ l.toFinset) := by
  induction l generalizing K P with
  | nil => simpa using h
  | cons e l ih =>
    simp only [List.foldl_cons, List.toFinset_cons]
    have := ih (kstep_inv h e)
    rwa [show insert e P ∪ l.toFinset = P ∪ insert e l.toFinset by
      ext; simp] at this

lemma fold_mono (l : List (Fin (M1 x))) (K : Finset (Fin (M1 x))) : K ⊆ l.foldl kstep K := by
  induction l generalizing K with
  | nil => exact le_rfl
  | cons e l ih =>
    refine le_trans ?_ (ih _)
    unfold kstep; split_ifs
    · exact le_rfl
    · exact Finset.subset_insert _ _

lemma fold_sub (l : List (Fin (M1 x))) (K : Finset (Fin (M1 x))) :
    l.foldl kstep K ⊆ K ∪ l.toFinset := by
  induction l generalizing K with
  | nil => simp
  | cons e l ih =>
    refine (ih _).trans ?_
    intro a ha
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons] at ha ⊢
    unfold kstep at ha
    split_ifs at ha
    · tauto
    · simp only [Finset.mem_insert] at ha; tauto

lemma kInv_empty : KInv (x := x) ∅ ∅ := ⟨le_rfl, fun _ _ => Iff.rfl, by
  have : gr x ∅ = ⊥ := by ext u v; simp [gr_adj]
  rw [this]; exact SimpleGraph.isAcyclic_bot⟩

variable {C : ℕ} (𝔣 : Fields x C)

lemma Tstar_eq : Tstar 𝔣 = (sortedDesc 𝔣).foldl kstep ∅ := rfl

lemma sorted_perm : (sortedDesc 𝔣).Perm (List.finRange (M1 x)) := List.mergeSort_perm _ _

lemma sorted_nodup : (sortedDesc 𝔣).Nodup := (sorted_perm 𝔣).nodup_iff.2 (List.nodup_finRange _)

lemma sorted_mem (e : Fin (M1 x)) : e ∈ sortedDesc 𝔣 := (sorted_perm 𝔣).mem_iff.2 (List.mem_finRange _)

lemma sorted_pw : (sortedDesc 𝔣).Pairwise fun a b => prioN 𝔣 b ≤ prioN 𝔣 a := by
  have := List.pairwise_mergeSort (le := fun e e' => decide (prioN 𝔣 e' ≤ prioN 𝔣 e))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) (List.finRange (M1 x))
  unfold sortedDesc; simpa using this

lemma prioN_inj : Function.Injective (prioN 𝔣) := by
  intro a b h
  unfold prioN at h
  have ha := a.2; have hb := b.2
  have h1 : (weight 𝔣 a * M1 x + a) % M1 x = (weight 𝔣 b * M1 x + b) % M1 x := by rw [h]
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  exact Fin.ext (by simpa [Nat.add_mul_mod_self_right] using h1)

lemma dn_le (j : Fin (D x C)) : dn j ≤ D x C := by unfold dn; have := j.2; omega

lemma weight_le (e : Fin (M1 x)) : weight 𝔣 e ≤ D x C + 1 := by
  unfold weight; split_ifs
  · exact le_rfl
  · exact (dn_le _).trans (by omega)
  · omega

lemma weight_copy (e : Fin (M1 x)) : D x C < weight 𝔣 e ↔ IsCopy x e := by
  unfold weight IsCopy; split_ifs with h1 h2
  · simp [h1]
  · simp only [h1, iff_false, not_lt]; exact dn_le _
  · simp [h1]

lemma Inv_Tstar : KInv (Tstar 𝔣) Finset.univ := by
  have := fold_inv (sortedDesc 𝔣) kInv_empty
  rw [← Tstar_eq] at this
  have e : (∅ : Finset (Fin (M1 x))) ∪ (sortedDesc 𝔣).toFinset = Finset.univ := by
    ext e; simp [sorted_mem]
  rwa [e] at this

/-- The skip property: an edge not in `T*` has its ends joined by edges of `T*` of higher priority. -/
lemma skip (e : Fin (M1 x)) (he : e ∉ Tstar 𝔣) :
    (gr x (above 𝔣 (Tstar 𝔣) e)).Reachable (ends x e).1 (ends x e).2 := by
  obtain ⟨l1, l2, hl⟩ := List.append_of_mem (sorted_mem 𝔣 e)
  have hT : Tstar 𝔣 = l2.foldl kstep (kstep (l1.foldl kstep ∅) e) := by
    rw [Tstar_eq, hl, List.foldl_append, List.foldl_cons]
  set K1 := l1.foldl kstep ∅
  have hr : (gr x K1).Reachable (ends x e).1 (ends x e).2 := by
    by_contra hr
    apply he
    rw [hT]
    apply fold_mono
    unfold kstep; rw [if_neg hr]; exact Finset.mem_insert_self _ _
  have hK1T : K1 ⊆ Tstar 𝔣 := by
    rw [hT]; refine le_trans ?_ (fold_mono _ _)
    unfold kstep; rw [if_pos hr]
  have hnd := sorted_nodup 𝔣
  have hpw := sorted_pw 𝔣
  rw [hl] at hnd hpw
  have hK1 : K1 ⊆ above 𝔣 (Tstar 𝔣) e := by
    intro f hf
    have hfl : f ∈ l1 := by
      have := fold_sub l1 ∅ hf; simpa using this
    simp only [above, Finset.mem_filter]
    refine ⟨hK1T hf, ?_⟩
    have h1 := List.pairwise_append.1 hpw
    have hle : prioN 𝔣 e ≤ prioN 𝔣 f := h1.2.2 f hfl e (List.mem_cons_self)
    have hne : f ≠ e := by
      intro h; subst h
      exact (List.nodup_append.1 hnd).2.2 f hfl f List.mem_cons_self rfl
    exact lt_of_le_of_ne hle (fun h => hne (prioN_inj 𝔣 h).symm)
  exact reach_mono hK1 hr

/-- `p` upward closed along priorities splits the sorted list. -/
lemma drop_not (j : ℕ) : ∀ e ∈ (sortedDesc 𝔣).dropWhile (fun e => decide (j < weight 𝔣 e)),
    ¬ j < weight 𝔣 e := by
  intro e he
  set l := (sortedDesc 𝔣).dropWhile (fun e => decide (j < weight 𝔣 e))
  have hne : l ≠ [] := List.ne_nil_of_mem he
  have hh : ¬ j < weight 𝔣 (l.head hne) := by
    have := List.head_dropWhile_not (fun e => decide (j < weight 𝔣 e)) hne
    simpa using this
  have hpw : l.Pairwise fun a b => prioN 𝔣 b ≤ prioN 𝔣 a :=
    (sorted_pw 𝔣).sublist (List.dropWhile_suffix _).sublist
  intro hj
  obtain ⟨t, ht⟩ : ∃ t, l = l.head hne :: t := ⟨l.tail, (List.cons_head_tail hne).symm⟩
  rw [ht] at he hpw
  rcases List.mem_cons.1 he with rfl | het
  · exact hh hj
  · have hle := (List.pairwise_cons.1 hpw).1 e het
    apply hh
    unfold prioN at hle
    have := e.2; have := (l.head hne).2
    by_contra hc
    have h1 : weight 𝔣 (l.head hne) * M1 x + M1 x ≤ (j + 1) * M1 x := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have h2 : (j + 1) * M1 x ≤ weight 𝔣 e * M1 x := Nat.mul_le_mul_right _ hj
    omega

lemma gt_Tstar (j : ℕ) :
    gt 𝔣 (Tstar 𝔣) j = ((sortedDesc 𝔣).takeWhile (fun e => decide (j < weight 𝔣 e))).foldl kstep ∅ ∧
    ((sortedDesc 𝔣).takeWhile (fun e => decide (j < weight 𝔣 e))).toFinset = gt 𝔣 Finset.univ j := by
  set p := fun e => decide (j < weight 𝔣 e)
  set K1 := ((sortedDesc 𝔣).takeWhile p).foldl kstep ∅
  have hT : Tstar 𝔣 = ((sortedDesc 𝔣).dropWhile p).foldl kstep K1 := by
    rw [Tstar_eq, ← List.foldl_append, List.takeWhile_append_dropWhile]
  have hdrop := drop_not 𝔣 j
  constructor
  · ext f
    simp only [gt, Finset.mem_filter]
    constructor
    · rintro ⟨hf, hj⟩
      rw [hT] at hf
      have := fold_sub _ _ hf
      simp only [Finset.mem_union, List.mem_toFinset] at this
      rcases this with h | h
      · exact h
      · exact absurd hj (hdrop f h)
    · intro hf
      refine ⟨by rw [hT]; exact fold_mono _ _ hf, ?_⟩
      have := fold_sub _ _ hf
      simp only [Finset.empty_union, List.mem_toFinset] at this
      simpa [p] using List.mem_takeWhile_imp this
  · ext f
    simp only [List.mem_toFinset, gt, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; simpa [p] using List.mem_takeWhile_imp h
    · intro h
      have hm := sorted_mem 𝔣 f
      rw [← List.takeWhile_append_dropWhile (p := p) (l := sortedDesc 𝔣)] at hm
      rcases List.mem_append.1 hm with h' | h'
      · exact h'
      · exact absurd h (hdrop f h')

lemma reach_gt (j : ℕ) (u v : Fin (nV x)) :
    (gr x (gt 𝔣 (Tstar 𝔣) j)).Reachable u v ↔ (gr x (gt 𝔣 Finset.univ j)).Reachable u v := by
  obtain ⟨h1, h2⟩ := gt_Tstar 𝔣 j
  have := fold_inv ((sortedDesc 𝔣).takeWhile (fun e => decide (j < weight 𝔣 e))) kInv_empty
  rw [Finset.empty_union, h2, ← h1] at this
  exact this.2.1 u v

omit 𝔣 in
lemma pred_anchor (z : Fin (nV x)) (hz : (z : ℕ) < n x) : pred x z = z := by
  unfold pred
  simp only
  rw [dif_neg]
  · ext; simp [anchor, task_lt x z hz]
  · rintro ⟨y', hy'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy'
    have : (y' : ℕ) < z := hy'.2.1
    omega

omit 𝔣 in
lemma pred_le (z : Fin (nV x)) : pred x z ≤ z := by
  by_cases hz : (z : ℕ) < n x
  · rw [pred_anchor z hz]
  · exact (pred_spec x z (by omega)).1.le

omit 𝔣 in
lemma iter_le (k : ℕ) (z : Fin (nV x)) : (pred x)^[k] z ≤ z := by
  induction k generalizing z with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact (ih _).trans (pred_le z)

omit 𝔣 in
/-- A copy edge is a bridge of the copy edges. -/
lemma copy_bridge (f : Fin (M1 x)) (hf : IsCopy x f) :
    ¬ (gr x ((copyEdges x).erase f)).Reachable (ends x f).1 (ends x f).2 := by
  unfold IsCopy at hf
  set y0 : Fin (nV x) := ⟨n x + f, by have := nV_eq x; omega⟩
  have hef : ends x f = (pred x y0, y0) := ends_copy x f hf
  let S : Set (Fin (nV x)) := {z | ∃ k, (pred x)^[k] z = y0}
  have key : ∀ a b, (gr x ((copyEdges x).erase f)).Adj a b → (a ∈ S ↔ b ∈ S) := by
    have one : ∀ g ∈ (copyEdges x).erase f, ((ends x g).1 ∈ S ↔ (ends x g).2 ∈ S) := by
      intro g hg
      simp only [Finset.mem_erase, copyEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        IsCopy] at hg
      rw [ends_copy x g hg.2]
      set w : Fin (nV x) := ⟨n x + g, by have := nV_eq x; omega⟩
      have hw : w ≠ y0 := by
        intro h; apply hg.1; ext; have := Fin.val_eq_of_eq h; simp [w, y0] at this; omega
      constructor
      · rintro ⟨k, hk⟩; exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero => exact absurd hk hw
        | succ k => exact ⟨k, by rw [Function.iterate_succ_apply] at hk; exact hk⟩
    intro a b hab
    rw [gr_adj] at hab
    obtain ⟨_, g, hg, he | he⟩ := hab
    · have := one g hg; rw [he] at this; exact this
    · have := one g hg; rw [he] at this; exact this.symm
  intro hr
  have := mem_of_reach S key hr
  rw [hef] at this
  have h1 : y0 ∈ S := ⟨0, rfl⟩
  obtain ⟨k, hk⟩ := this.2 h1
  have h2 := iter_le k (pred x y0)
  have h3 := (pred_spec x y0 (by simp [y0])).1
  rw [hk] at h2
  exact absurd (lt_of_le_of_lt h2 h3) (lt_irrefl _)

lemma copy_sub : copyEdges x ⊆ Tstar 𝔣 := by
  intro f hf
  by_contra hfT
  have hgt : gt 𝔣 Finset.univ (D x C) = copyEdges x := by
    ext e; simp [gt, copyEdges, weight_copy]
  have hr := (reach_gt 𝔣 (D x C) (ends x f).1 (ends x f).2).2 (by
    rw [hgt]; exact (adj_ends hf).reachable)
  apply copy_bridge f (by simpa [copyEdges] using hf)
  refine reach_mono ?_ hr
  intro e he
  simp only [gt, Finset.mem_filter] at he
  rw [Finset.mem_erase]
  refine ⟨fun h => hfT (h ▸ he.1), ?_⟩
  simp only [copyEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (weight_copy 𝔣 e).1 he.2

omit 𝔣 in
lemma card_of_tree (T : Finset (Fin (M1 x))) (h : (gr x T).IsTree) : T.card + 1 = nV x := by
  have h1 := h.card_edgeFinset
  have h2 : (gr x T).edgeFinset = T.image (fun e => s((ends x e).1, (ends x e).2)) := by
    ext z
    induction z using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, gr_adj, Finset.mem_image,
        Sym2.eq_iff]
      constructor
      · rintro ⟨_, f, hf, he | he⟩
        · exact ⟨f, hf, Or.inl (by rw [he]; simp)⟩
        · exact ⟨f, hf, Or.inr (by rw [he]; simp)⟩
      · rintro ⟨f, hf, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · refine ⟨fun h => ends_ne x f (by rw [h1, h2, h]), f, hf, Or.inl ?_⟩
          rw [← h1, ← h2]
        · refine ⟨fun h => ends_ne x f (by rw [h1, h2, h]), f, hf, Or.inr ?_⟩
          rw [← h1, ← h2]
  rw [h2, Finset.card_image_of_injective _ (ends_inj x)] at h1
  simpa using h1

lemma Tstar_tree : (gr x (Tstar 𝔣)).IsTree := by
  obtain ⟨_, hreach, hac⟩ := Inv_Tstar 𝔣
  have hc := Γ_connected x
  refine ⟨(SimpleGraph.connected_iff _).2 ⟨fun u v => (hreach u v).2 (hc.preconnected u v),
    hc.nonempty⟩, hac⟩

lemma Tstar_mem : Tstar 𝔣 ∈ STC x := by
  simp only [STC, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨copy_sub 𝔣, Tstar_tree 𝔣, card_of_tree _ (Tstar_tree 𝔣)⟩

lemma tree_unique (T : Finset (Fin (M1 x))) (hT : T ∈ STC x)
    (H : ∀ e ∉ T, (gr x (above 𝔣 T e)).Reachable (ends x e).1 (ends x e).2) : T = Tstar 𝔣 := by
  simp only [STC, Finset.mem_filter, Finset.mem_univ, true_and] at hT
  have hsub : Tstar 𝔣 ⊆ T := by
    intro f hf
    by_contra hfT
    have hr : (gr x (above 𝔣 (Tstar 𝔣) f)).Reachable (ends x f).1 (ends x f).2 := by
      refine reach_of_adj_reach (fun a b hab => ?_) (H f hfT)
      rw [gr_adj] at hab
      obtain ⟨_, g, hg, he⟩ := hab
      simp only [above, Finset.mem_filter] at hg
      have hgr : (gr x (above 𝔣 (Tstar 𝔣) f)).Reachable (ends x g).1 (ends x g).2 := by
        by_cases hgT : g ∈ Tstar 𝔣
        · exact (adj_ends (by simp [above, hgT, hg.2])).reachable
        · refine reach_mono ?_ (skip 𝔣 g hgT)
          intro e he
          simp only [above, Finset.mem_filter] at he ⊢
          exact ⟨he.1, lt_trans hg.2 he.2⟩
      rcases he with he | he
      · rw [he] at hgr; exact hgr
      · rw [he] at hgr; exact hgr.symm
    have hac := (Inv_Tstar 𝔣).2.2
    have hb := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hac (adj_ends hf)
    rw [SimpleGraph.isBridge_iff] at hb
    apply hb
    refine hr.mono ?_
    intro a b hab
    rw [gr_adj] at hab
    obtain ⟨hne, g, hg, he⟩ := hab
    simp only [above, Finset.mem_filter] at hg
    rw [SimpleGraph.deleteEdges_adj, gr_adj]
    refine ⟨⟨hne, g, hg.1, he⟩, ?_⟩
    have hgf : g ≠ f := fun h => by subst h; exact lt_irrefl _ hg.2
    intro hmem
    rw [Set.mem_singleton_iff] at hmem
    apply hgf
    apply ends_inj x
    simp only
    rcases he with he | he
    · rw [he, hmem]
    · rw [he]; simp only; rw [Sym2.eq_swap, hmem]
  have h1 := card_of_tree _ (Tstar_tree 𝔣)
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

end PaperII.Batch7.Proofs

namespace PaperII.Batch7.Proofs

open PaperII.Batch7.PF

theorem encKruskalM : PF.EncKruskalM := by
  intro x C 𝔣 w ν hν
  refine ⟨Tstar_mem 𝔣, fun T hT => ⟨fun H => tree_unique 𝔣 T hT fun e he =>
    (hν T hT e _ _).1 (H e he), ?_⟩, fun j y y' => reach_gt 𝔣 j y y'⟩
  rintro rfl e he
  exact (hν _ hT e _ _).2 (skip 𝔣 e he)

end PaperII.Batch7.Proofs

#print axioms PaperII.Batch7.Proofs.encKruskalM
