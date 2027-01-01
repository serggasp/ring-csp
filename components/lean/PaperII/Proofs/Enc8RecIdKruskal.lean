/-
Paper II, Appendix A, Part G: the Kruskal tree of a general copy graph `CopyData` (as
`Enc7Kruskal` for Part F): `T*` is a spanning tree containing the copy edges (`Tstar_mem`) and the
components of `T*_{>j}` are those of `Γ_{>j}` (`reach_gt`). Used by the record identity.
-/
import PaperII.Proofs.Enc8CopyGraph
import PaperII.Proofs.Enc7Kruskal

namespace PaperII.Batch8

namespace G

namespace Enc8RecId

open Finset PaperII.Batch7.Proofs

open Classical

variable {G : CopyData}

lemma gr_adj' (K : Finset (Fin G.M1)) (u v : Fin G.nV) :
    (G.gr K).Adj u v ↔ u ≠ v ∧ ∃ f ∈ K, G.ends f = (u, v) ∨ G.ends f = (v, u) := by
  unfold CopyData.gr
  simp only [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h, ⟨f, hf, he⟩ | ⟨f, hf, he⟩⟩
    · exact ⟨h, f, hf, Or.inl he⟩
    · exact ⟨h, f, hf, Or.inr he⟩
  · rintro ⟨h, f, hf, he | he⟩
    · exact ⟨h, Or.inl ⟨f, hf, he⟩⟩
    · exact ⟨h, Or.inr ⟨f, hf, he⟩⟩

lemma gr_mono {K K' : Finset (Fin G.M1)} (h : K ⊆ K') : G.gr K ≤ G.gr K' := by
  intro u v huv
  rw [gr_adj'] at huv ⊢
  obtain ⟨hne, f, hf, he⟩ := huv
  exact ⟨hne, f, h hf, he⟩

lemma reach_mono {K K' : Finset (Fin G.M1)} (h : K ⊆ K') {u v : Fin G.nV}
    (hr : (G.gr K).Reachable u v) : (G.gr K').Reachable u v := hr.mono (gr_mono h)

lemma adj_ends {K : Finset (Fin G.M1)} {f : Fin G.M1} (hf : f ∈ K) :
    (G.gr K).Adj (G.ends f).1 (G.ends f).2 :=
  (gr_adj' K _ _).2 ⟨Enc8CopyGraph.CG.ends_ne G f, f, hf, Or.inl rfl⟩

lemma gr_insert (K : Finset (Fin G.M1)) (e : Fin G.M1) :
    G.gr (insert e K) = G.gr K ⊔ SimpleGraph.edge (G.ends e).1 (G.ends e).2 := by
  ext u v
  simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj, gr_adj', Finset.mem_insert]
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

variable (G) in
/-- One step of Kruskal's algorithm. -/
noncomputable def kstep (kept : Finset (Fin G.M1)) (e : Fin G.M1) : Finset (Fin G.M1) :=
  if (G.gr kept).Reachable (G.ends e).1 (G.ends e).2 then kept else insert e kept

/-- The invariant: `K ⊆ P`, same reachability, `K` acyclic. -/
def KInv (K P : Finset (Fin G.M1)) : Prop :=
  K ⊆ P ∧ (∀ u v, (G.gr K).Reachable u v ↔ (G.gr P).Reachable u v) ∧ (G.gr K).IsAcyclic

lemma kstep_inv {K P : Finset (Fin G.M1)} (h : KInv K P) (e : Fin G.M1) :
    KInv (kstep G K e) (insert e P) := by
  obtain ⟨hsub, hreach, hac⟩ := h
  have adjP : ∀ a b, (G.gr (insert e P)).Adj a b → (G.gr P).Reachable a b ∨
      ((a = (G.ends e).1 ∧ b = (G.ends e).2) ∨ (a = (G.ends e).2 ∧ b = (G.ends e).1)) := by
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

lemma fold_inv (l : List (Fin G.M1)) {K P : Finset (Fin G.M1)} (h : KInv K P) :
    KInv (l.foldl (kstep G) K) (P ∪ l.toFinset) := by
  induction l generalizing K P with
  | nil => simpa using h
  | cons e l ih =>
    simp only [List.foldl_cons, List.toFinset_cons]
    have := ih (kstep_inv h e)
    rwa [show insert e P ∪ l.toFinset = P ∪ insert e l.toFinset by
      ext; simp] at this

lemma fold_mono (l : List (Fin G.M1)) (K : Finset (Fin G.M1)) : K ⊆ l.foldl (kstep G) K := by
  induction l generalizing K with
  | nil => exact le_rfl
  | cons e l ih =>
    refine le_trans ?_ (ih _)
    unfold kstep; split_ifs
    · exact le_rfl
    · exact Finset.subset_insert _ _

lemma fold_sub (l : List (Fin G.M1)) (K : Finset (Fin G.M1)) :
    l.foldl (kstep G) K ⊆ K ∪ l.toFinset := by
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

lemma kInv_empty : KInv (G := G) ∅ ∅ := ⟨le_rfl, fun _ _ => Iff.rfl, by
  have : G.gr ∅ = ⊥ := by ext u v; simp [gr_adj']
  rw [this]; exact SimpleGraph.isAcyclic_bot⟩

variable (𝔣 : G.Fields)

/-- The edges in decreasing priority. -/
noncomputable def sortedDesc : List (Fin G.M1) :=
  (List.finRange G.M1).mergeSort fun e e' => decide (CopyData.prioN 𝔣 e' ≤ CopyData.prioN 𝔣 e)

lemma Tstar_eq : CopyData.Tstar 𝔣 = (sortedDesc 𝔣).foldl (kstep G) ∅ := rfl

lemma sorted_perm : (sortedDesc 𝔣).Perm (List.finRange G.M1) := List.mergeSort_perm _ _

lemma sorted_nodup : (sortedDesc 𝔣).Nodup := (sorted_perm 𝔣).nodup_iff.2 (List.nodup_finRange _)

lemma sorted_mem (e : Fin G.M1) : e ∈ sortedDesc 𝔣 :=
  (sorted_perm 𝔣).mem_iff.2 (List.mem_finRange _)

lemma sorted_pw : (sortedDesc 𝔣).Pairwise
    fun a b => CopyData.prioN 𝔣 b ≤ CopyData.prioN 𝔣 a := by
  have := List.pairwise_mergeSort
    (le := fun e e' => decide (CopyData.prioN 𝔣 e' ≤ CopyData.prioN 𝔣 e))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) (List.finRange G.M1)
  unfold sortedDesc; simpa using this

lemma prioN_inj : Function.Injective (CopyData.prioN 𝔣) := by
  intro a b h
  unfold CopyData.prioN at h
  have ha := a.2; have hb := b.2
  have h1 : (CopyData.weight 𝔣 a * G.M1 + a) % G.M1 = (CopyData.weight 𝔣 b * G.M1 + b) % G.M1 := by
    rw [h]
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1
  exact Fin.ext (by simpa [Nat.add_mul_mod_self_right] using h1)

lemma weight_copy (e : Fin G.M1) : G.D < CopyData.weight 𝔣 e ↔ G.IsCopy e := by
  unfold CopyData.weight CopyData.IsCopy; split_ifs with h1 h2
  · simp [h1]
  · simp only [h1, iff_false, not_lt]; have := (𝔣.j ⟨e - 2 * G.nI, by omega⟩).2; omega
  · simp [h1]

lemma Inv_Tstar : KInv (CopyData.Tstar 𝔣) Finset.univ := by
  have := fold_inv (sortedDesc 𝔣) kInv_empty
  rw [← Tstar_eq] at this
  have e : (∅ : Finset (Fin G.M1)) ∪ (sortedDesc 𝔣).toFinset = Finset.univ := by
    ext e; simp [sorted_mem]
  rwa [e] at this

lemma drop_not (j : ℕ) : ∀ e ∈ (sortedDesc 𝔣).dropWhile (fun e => decide (j < CopyData.weight 𝔣 e)),
    ¬ j < CopyData.weight 𝔣 e := by
  intro e he
  set l := (sortedDesc 𝔣).dropWhile (fun e => decide (j < CopyData.weight 𝔣 e))
  have hne : l ≠ [] := List.ne_nil_of_mem he
  have hh : ¬ j < CopyData.weight 𝔣 (l.head hne) := by
    have := List.head_dropWhile_not (fun e => decide (j < CopyData.weight 𝔣 e)) hne
    simpa using this
  have hpw : l.Pairwise fun a b => CopyData.prioN 𝔣 b ≤ CopyData.prioN 𝔣 a :=
    (sorted_pw 𝔣).sublist (List.dropWhile_suffix _).sublist
  intro hj
  obtain ⟨t, ht⟩ : ∃ t, l = l.head hne :: t := ⟨l.tail, (List.cons_head_tail hne).symm⟩
  rw [ht] at he hpw
  rcases List.mem_cons.1 he with rfl | het
  · exact hh hj
  · have hle := (List.pairwise_cons.1 hpw).1 e het
    apply hh
    unfold CopyData.prioN at hle
    have := e.2; have := (l.head hne).2
    by_contra hc
    have h1 : CopyData.weight 𝔣 (l.head hne) * G.M1 + G.M1 ≤ (j + 1) * G.M1 := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    have h2 : (j + 1) * G.M1 ≤ CopyData.weight 𝔣 e * G.M1 := Nat.mul_le_mul_right _ hj
    omega

lemma gt_Tstar (j : ℕ) :
    CopyData.gt 𝔣 (CopyData.Tstar 𝔣) j =
      ((sortedDesc 𝔣).takeWhile (fun e => decide (j < CopyData.weight 𝔣 e))).foldl (kstep G) ∅ ∧
    ((sortedDesc 𝔣).takeWhile (fun e => decide (j < CopyData.weight 𝔣 e))).toFinset =
      CopyData.gt 𝔣 Finset.univ j := by
  set p := fun e => decide (j < CopyData.weight 𝔣 e)
  set K1 := ((sortedDesc 𝔣).takeWhile p).foldl (kstep G) ∅
  have hT : CopyData.Tstar 𝔣 = ((sortedDesc 𝔣).dropWhile p).foldl (kstep G) K1 := by
    rw [Tstar_eq, ← List.foldl_append, List.takeWhile_append_dropWhile]
  have hdrop := drop_not 𝔣 j
  constructor
  · ext f
    simp only [CopyData.gt, Finset.mem_filter]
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
    simp only [List.mem_toFinset, CopyData.gt, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; simpa [p] using List.mem_takeWhile_imp h
    · intro h
      have hm := sorted_mem 𝔣 f
      rw [← List.takeWhile_append_dropWhile (p := p) (l := sortedDesc 𝔣)] at hm
      rcases List.mem_append.1 hm with h' | h'
      · exact h'
      · exact absurd h (hdrop f h')

lemma reach_gt (j : ℕ) (u v : Fin G.nV) :
    (G.gr (CopyData.gt 𝔣 (CopyData.Tstar 𝔣) j)).Reachable u v ↔
      (G.gr (CopyData.gt 𝔣 Finset.univ j)).Reachable u v := by
  obtain ⟨h1, h2⟩ := gt_Tstar 𝔣 j
  have := fold_inv ((sortedDesc 𝔣).takeWhile (fun e => decide (j < CopyData.weight 𝔣 e))) kInv_empty
  rw [Finset.empty_union, h2, ← h1] at this
  exact this.2.1 u v

omit 𝔣 in
lemma pred_anchor (z : Fin G.nV) (hz : (z : ℕ) < G.n) : G.pred z = z := by
  unfold CopyData.pred
  simp only
  rw [dif_neg]
  · ext; simp [CopyData.anchor, CopyData.task, hz]
  · rintro ⟨y', hy'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy'
    have : (y' : ℕ) < z := hy'.2.1
    omega

omit 𝔣 in
lemma pred_le (z : Fin G.nV) : G.pred z ≤ z := by
  by_cases hz : (z : ℕ) < G.n
  · rw [pred_anchor z hz]
  · exact (Enc8CopyGraph.CG.pred_spec G z (by omega)).1.le

omit 𝔣 in
lemma iter_le (k : ℕ) (z : Fin G.nV) : (G.pred)^[k] z ≤ z := by
  induction k generalizing z with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact (ih _).trans (pred_le z)

omit 𝔣 in
/-- A copy edge is a bridge of the copy edges. -/
lemma copy_bridge (f : Fin G.M1) (hf : G.IsCopy f) :
    ¬ (G.gr (G.copyEdges.erase f)).Reachable (G.ends f).1 (G.ends f).2 := by
  unfold CopyData.IsCopy at hf
  set y0 : Fin G.nV := ⟨G.n + f, by have := G.nV_eq; omega⟩
  have hef : G.ends f = (G.pred y0, y0) := Enc8CopyGraph.CG.ends_copy G f hf
  let S : Set (Fin G.nV) := {z | ∃ k, (G.pred)^[k] z = y0}
  have key : ∀ a b, (G.gr (G.copyEdges.erase f)).Adj a b → (a ∈ S ↔ b ∈ S) := by
    have one : ∀ g ∈ G.copyEdges.erase f, ((G.ends g).1 ∈ S ↔ (G.ends g).2 ∈ S) := by
      intro g hg
      simp only [Finset.mem_erase, CopyData.copyEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        CopyData.IsCopy] at hg
      rw [Enc8CopyGraph.CG.ends_copy G g hg.2]
      set w : Fin G.nV := ⟨G.n + g, by have := G.nV_eq; omega⟩
      have hw : w ≠ y0 := by
        intro h; apply hg.1; ext; have := Fin.val_eq_of_eq h; simp [w, y0] at this; omega
      constructor
      · rintro ⟨k, hk⟩; exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero => exact absurd hk hw
        | succ k => exact ⟨k, by rw [Function.iterate_succ_apply] at hk; exact hk⟩
    intro a b hab
    rw [gr_adj'] at hab
    obtain ⟨_, g, hg, he | he⟩ := hab
    · have := one g hg; rw [he] at this; exact this
    · have := one g hg; rw [he] at this; exact this.symm
  intro hr
  have := mem_of_reach S key hr
  rw [hef] at this
  have h1 : y0 ∈ S := ⟨0, rfl⟩
  obtain ⟨k, hk⟩ := this.2 h1
  have h2 := iter_le k (G.pred y0)
  have h3 := (Enc8CopyGraph.CG.pred_spec G y0 (by simp [y0])).1
  rw [hk] at h2
  exact absurd (lt_of_le_of_lt h2 h3) (lt_irrefl _)

lemma copy_sub : G.copyEdges ⊆ CopyData.Tstar 𝔣 := by
  intro f hf
  by_contra hfT
  have hgt : CopyData.gt 𝔣 Finset.univ G.D = G.copyEdges := by
    ext e; simp [CopyData.gt, CopyData.copyEdges, weight_copy]
  have hr := (reach_gt 𝔣 G.D (G.ends f).1 (G.ends f).2).2 (by
    rw [hgt]; exact (adj_ends hf).reachable)
  apply copy_bridge f (by simpa [CopyData.copyEdges] using hf)
  refine reach_mono ?_ hr
  intro e he
  simp only [CopyData.gt, Finset.mem_filter] at he
  rw [Finset.mem_erase]
  refine ⟨fun h => hfT (h ▸ he.1), ?_⟩
  simp only [CopyData.copyEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (weight_copy 𝔣 e).1 he.2

omit 𝔣 in
lemma card_of_tree (hI : ∀ p ∈ G.items, p.1 ≠ p.2) (T : Finset (Fin G.M1)) (h : (G.gr T).IsTree) :
    T.card + 1 = G.nV := by
  have h1 := h.card_edgeFinset
  have h2 : (G.gr T).edgeFinset = T.image (fun e => s((G.ends e).1, (G.ends e).2)) := by
    ext z
    induction z using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, gr_adj', Finset.mem_image,
        Sym2.eq_iff]
      constructor
      · rintro ⟨_, f, hf, he | he⟩
        · exact ⟨f, hf, Or.inl (by rw [he]; simp)⟩
        · exact ⟨f, hf, Or.inr (by rw [he]; simp)⟩
      · rintro ⟨f, hf, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · refine ⟨fun h => Enc8CopyGraph.CG.ends_ne G f (by rw [h1, h2, h]), f, hf, Or.inl ?_⟩
          rw [← h1, ← h2]
        · refine ⟨fun h => Enc8CopyGraph.CG.ends_ne G f (by rw [h1, h2, h]), f, hf, Or.inr ?_⟩
          rw [← h1, ← h2]
  rw [h2, Finset.card_image_of_injective _ (Enc8CopyGraph.CG.ends_inj hI)] at h1
  simpa using h1

omit 𝔣 in
/-- Every vertex is reachable from its anchor along copy edges. -/
lemma reach_anchor (y : Fin G.nV) :
    (G.gr G.copyEdges).Reachable (G.anchor (G.task y)) y := by
  suffices H : ∀ m, ∀ y : Fin G.nV, (y : ℕ) = m →
      (G.gr G.copyEdges).Reachable (G.anchor (G.task y)) y from H _ y rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
    intro y hym
    by_cases hy : (y : ℕ) < G.n
    · have : G.anchor (G.task y) = y := by
        ext; simp [CopyData.anchor, CopyData.task, hy]
      rw [this]
    · have he : (y : ℕ) - G.n < 2 * G.nI := by have := y.2; have := G.nV_eq; omega
      have hM : (y : ℕ) - G.n < G.M1 := by have := G.M1_eq; omega
      have hc : (⟨y - G.n, hM⟩ : Fin G.M1) ∈ G.copyEdges := by
        simp [CopyData.copyEdges, CopyData.IsCopy, he]
      have hadj := adj_ends hc
      rw [Enc8CopyGraph.CG.ends_copy G _ he] at hadj
      have hyy : (⟨G.n + (y - G.n), by have := G.nV_eq; omega⟩ : Fin G.nV) = y := by
        ext; simp; omega
      simp only at hadj
      rw [hyy] at hadj
      have hp := Enc8CopyGraph.CG.pred_spec G y (by omega)
      have ih := ihm (G.pred y) (by rw [← hym]; exact hp.1) (G.pred y) rfl
      rw [hp.2] at ih
      exact ih.trans hadj.reachable

omit 𝔣 in
lemma connected (hn : 0 < G.n) : (G.gr Finset.univ).Connected := by
  have h0 : (0 : ℕ) < G.nV := by have := G.nV_eq; omega
  let z : Fin G.nV := ⟨0, h0⟩
  have hanc : ∀ v (hv : v < G.n), (G.gr Finset.univ).Reachable z ⟨v, by have := G.nV_eq; omega⟩ := by
    intro v
    induction v with
    | zero => intro _; rfl
    | succ v ih =>
      intro hv
      refine (ih (by omega)).trans ?_
      have hM : 3 * G.nI + v < G.M1 := by have := G.M1_eq; omega
      have := adj_ends (Finset.mem_univ (⟨3 * G.nI + v, hM⟩ : Fin G.M1))
      have hd := Enc8CopyGraph.CG.ends_dummy G ⟨3 * G.nI + v, hM⟩ (by simp)
      have e1 : (G.ends ⟨3 * G.nI + v, hM⟩).1 = ⟨v, by have := G.nV_eq; omega⟩ := by
        ext; simp only at hd ⊢; omega
      have e2 : (G.ends ⟨3 * G.nI + v, hM⟩).2 = ⟨v + 1, by have := G.nV_eq; omega⟩ := by
        ext; simp only at hd ⊢; omega
      rw [e1, e2] at this
      exact this.reachable
  have hall : ∀ y, (G.gr Finset.univ).Reachable z y := by
    intro y
    have h1 := hanc (G.task y) (G.task y).2
    have h2 := reach_mono (Finset.subset_univ _) (reach_anchor y)
    exact h1.trans h2
  have : Nonempty (Fin G.nV) := ⟨z⟩
  exact ⟨fun a b => (hall a).symm.trans (hall b)⟩

lemma Tstar_tree (hn : 0 < G.n) : (G.gr (CopyData.Tstar 𝔣)).IsTree := by
  obtain ⟨_, hreach, hac⟩ := Inv_Tstar 𝔣
  have hc := connected (G := G) hn
  exact ⟨(SimpleGraph.connected_iff _).2 ⟨fun u v => (hreach u v).2 (hc.preconnected u v),
    hc.nonempty⟩, hac⟩

/-- `T*` is a spanning tree containing the copy edges. -/
lemma Tstar_mem (hI : ∀ p ∈ G.items, p.1 ≠ p.2) (hn : 0 < G.n) :
    CopyData.Tstar 𝔣 ∈ CopyData.STC G := by
  simp only [CopyData.STC, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨copy_sub 𝔣, Tstar_tree 𝔣 hn, card_of_tree hI _ (Tstar_tree 𝔣 hn)⟩

end Enc8RecId

end G

end PaperII.Batch8
