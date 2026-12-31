import PaperII.Spec.Batch7

/-! Structure of the copy graph `Γ` of Part F: ends, predecessors, adjacency. -/

namespace PaperII.Batch7.Proofs

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF

open Classical

variable (x : RedInput)

lemma n_pos : 0 < n x := by unfold n NF.nT; omega

lemma task_anchor (v : Fin (n x)) : task x (anchor x v) = v := by
  unfold task anchor; simp [v.2]

lemma task_lt (y : Fin (nV x)) (h : (y : ℕ) < n x) : task x y = ⟨y, h⟩ := by
  unfold task; simp [h]

lemma pred_spec (y : Fin (nV x)) (hy : n x ≤ y) :
    pred x y < y ∧ task x (pred x y) = task x y := by
  unfold pred
  simp only
  split_ifs with h
  · have := Finset.max'_mem _ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact ⟨this.2.1, this.2.2⟩
  · refine ⟨?_, task_anchor _ _⟩
    show (anchor x (task x y) : ℕ) < y
    unfold anchor; simp only
    have := (task x y).2; omega

lemma pred_inj (y1 y2 : Fin (nV x)) (h1 : n x ≤ y1) (h2 : n x ≤ y2)
    (h : pred x y1 = pred x y2) : y1 = y2 := by
  have k : ∀ a b : Fin (nV x), n x ≤ a → n x ≤ b → pred x a = pred x b → a < b → False := by
    intro a b ha hb hab hlt
    have ta := pred_spec x a ha
    have tb := pred_spec x b hb
    have hs : a ∈ Finset.univ.filter fun y' : Fin (nV x) => n x ≤ y' ∧ y' < b ∧ task x y' = task x b := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨ha, hlt, ?_⟩
      rw [← ta.2, hab, tb.2]
    have hne : (Finset.univ.filter fun y' : Fin (nV x) =>
        n x ≤ y' ∧ y' < b ∧ task x y' = task x b).Nonempty := ⟨a, hs⟩
    have : pred x b = (Finset.univ.filter fun y' : Fin (nV x) =>
        n x ≤ y' ∧ y' < b ∧ task x y' = task x b).max' hne := by
      unfold pred; rw [dif_pos hne]
    have := Finset.le_max' _ a hs
    have := ta.1
    rw [hab] at this
    order
  rcases lt_trichotomy y1 y2 with hl | he | hl
  · exact (k _ _ h1 h2 h hl).elim
  · exact he
  · exact (k _ _ h2 h1 h.symm hl).elim

lemma ends_copy (e : Fin (M1 x)) (he : (e : ℕ) < 2 * nI x) :
    ends x e = (pred x ⟨n x + e, by have := nV_eq x; omega⟩, ⟨n x + e, by have := nV_eq x; omega⟩) := by
  unfold ends; rw [dif_pos he]

lemma ends_item (e : Fin (M1 x)) (he : 2 * nI x ≤ e) (he' : (e : ℕ) < 3 * nI x) :
    ((ends x e).1 : ℕ) = n x + 2 * (e - 2 * nI x) ∧
      ((ends x e).2 : ℕ) = n x + 2 * (e - 2 * nI x) + 1 := by
  unfold ends; rw [dif_neg (by omega), dif_pos he']; simp [port, itemOf]

lemma ends_dummy (e : Fin (M1 x)) (he : 3 * nI x ≤ e) :
    ((ends x e).1 : ℕ) = e - 3 * nI x ∧ ((ends x e).2 : ℕ) = e - 3 * nI x + 1 := by
  unfold ends; rw [dif_neg (by omega), dif_neg (by omega)]; simp

lemma Γ_adj (u v : Fin (nV x)) :
    (Γ x).Adj u v ↔ u ≠ v ∧ ∃ e, ends x e = (u, v) ∨ ends x e = (v, u) := by
  unfold Γ gr
  simp only [SimpleGraph.fromRel_adj, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h, ⟨e, he⟩ | ⟨e, he⟩⟩
    · exact ⟨h, e, Or.inl he⟩
    · exact ⟨h, e, Or.inr he⟩
  · rintro ⟨h, e, he | he⟩
    · exact ⟨h, Or.inl ⟨e, he⟩⟩
    · exact ⟨h, Or.inr ⟨e, he⟩⟩

lemma gr_adj_of_mem (T : Finset (Fin (M1 x))) (e : Fin (M1 x)) (he : e ∈ T)
    (hne : (ends x e).1 ≠ (ends x e).2) : (gr x T).Adj (ends x e).1 (ends x e).2 := by
  unfold gr
  rw [SimpleGraph.fromRel_adj]
  exact ⟨hne, Or.inl ⟨e, he, rfl⟩⟩

/-- No loops. -/
lemma ends_ne (e : Fin (M1 x)) : (ends x e).1 ≠ (ends x e).2 := by
  by_cases h1 : (e : ℕ) < 2 * nI x
  · rw [ends_copy x e h1]
    intro h
    simp only at h
    have := (pred_spec x ⟨n x + e, by have := nV_eq x; omega⟩ (by simp)).1
    rw [h] at this; exact lt_irrefl _ this
  · by_cases h2 : (e : ℕ) < 3 * nI x
    · have := ends_item x e (by omega) h2
      intro h; rw [h] at this; omega
    · have := ends_dummy x e (by omega)
      intro h; rw [h] at this; omega


lemma item_ne_mem : ∀ p ∈ items x, p.1 ≠ p.2 := by
  intro p hp
  unfold items arcs at hp
  simp only [List.mem_append, List.mem_map] at hp
  rcases hp with ⟨c, hc, rfl⟩ | ⟨t, ht, rfl⟩
  · unfold NF.cmp1 at hc
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hc
    obtain ⟨c0, ⟨_, hns⟩, rfl⟩ := hc
    have hne : c0.x ≠ c0.x' := by
      intro h; apply hns; rw [h]; exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    split_ifs
    · simp only [NF.twin, ne_eq, Fin.ext_iff]; intro h; exact hne (Fin.ext (by omega))
    · simp only [NF.old, ne_eq, Fin.ext_iff]; intro h; exact hne (Fin.ext (by omega))
  · unfold tests at ht
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, Finset.mem_toList,
      Finset.mem_filter, List.mem_ofFn] at ht
    rcases ht with ⟨c, _, q, ⟨_, hq, _⟩, rfl⟩ | ⟨i, rfl⟩
    · exact hq
    · simp only [uT, NF.bot, NF.old, ne_eq, Fin.ext_iff]; have := (x.uIso i).1.2; omega

lemma item_ne (i : Fin (nI x)) : ((items x).get i).1 ≠ ((items x).get i).2 :=
  item_ne_mem x _ (List.get_mem _ _)

lemma task_port_lo (y : Fin (nV x)) (i : Fin (nI x)) (hy : (y : ℕ) = n x + 2 * i) :
    task x y = ((items x).get i).1 := by
  unfold task; rw [dif_neg (by omega)]
  have h0 : ((y : ℕ) - n x) % 2 = 0 := by omega
  simp only [h0, if_true]
  congr 2; ext; simp; omega

lemma task_port_hi (y : Fin (nV x)) (i : Fin (nI x)) (hy : (y : ℕ) = n x + 2 * i + 1) :
    task x y = ((items x).get i).2 := by
  unfold task; rw [dif_neg (by omega)]
  have h0 : ((y : ℕ) - n x) % 2 = 1 := by omega
  simp only [h0]
  simp only [one_ne_zero, if_false]
  congr 2; ext; simp; omega

/-- The copy edge of a port is not an item edge: `pred` of a second port is not the first port. -/
lemma pred_ne_partner (y : Fin (nV x)) (i : Fin (nI x)) (hy : (y : ℕ) = n x + 2 * i + 1) :
    ((pred x y : Fin (nV x)) : ℕ) ≠ n x + 2 * i := by
  intro h
  have hp := pred_spec x y (by omega)
  have h1 := task_port_lo x (pred x y) i h
  have h2 := task_port_hi x y i hy
  rw [hp.2, h2] at h1
  exact item_ne x i h1.symm

lemma copy_eq_of_hi (e : Fin (M1 x)) (he : (e : ℕ) < 2 * nI x) :
    ((ends x e).2 : ℕ) = n x + e ∧ ((ends x e).1 : ℕ) < n x + e := by
  rw [ends_copy x e he]
  exact ⟨rfl, (pred_spec x _ (by simp)).1⟩

/-- Edges are determined by their ends. -/
lemma ends_inj : Function.Injective (fun e => s((ends x e).1, (ends x e).2)) := by
  intro e e' h
  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
  -- classify
  have key : ∀ a b : Fin (M1 x), (ends x a).1 = (ends x b).1 ∧ (ends x a).2 = (ends x b).2 ∨
      (ends x a).1 = (ends x b).2 ∧ (ends x a).2 = (ends x b).1 → (a : ℕ) ≤ b → a = b := by
    intro a b hab hle
    have na := ends_ne x a; have nb := ends_ne x b
    by_cases ha1 : (a : ℕ) < 2 * nI x
    · have ca := copy_eq_of_hi x a ha1
      by_cases hb1 : (b : ℕ) < 2 * nI x
      · have cb := copy_eq_of_hi x b hb1
        rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · apply Fin.ext; rw [h2] at ca; omega
        · rw [h1] at ca; rw [h2] at ca
          have := Fin.val_eq_of_eq h1; have := Fin.val_eq_of_eq h2; omega
      · by_cases hb2 : (b : ℕ) < 3 * nI x
        · have ib := ends_item x b (by omega) hb2
          rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · -- copy a = (pred y, y) with y the second port of item b, pred y the first
            have e1 := Fin.val_eq_of_eq h1; have e2 := Fin.val_eq_of_eq h2
            rw [ends_copy x a ha1] at e1 e2
            simp only at e1 e2
            exact absurd (pred_ne_partner x ⟨n x + a, by have := nV_eq x; omega⟩
              ⟨b - 2 * nI x, by omega⟩ (by simp; omega) (by simp; omega)) id
          · have e1 := Fin.val_eq_of_eq h1; have e2 := Fin.val_eq_of_eq h2; omega
        · have db := ends_dummy x b (by omega)
          rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have e2 := Fin.val_eq_of_eq h2; have := b.2; have := M1_eq x; omega
          · have e1 := Fin.val_eq_of_eq h1; have := b.2; have := M1_eq x; omega
    · by_cases ha2 : (a : ℕ) < 3 * nI x
      · have ia := ends_item x a (by omega) ha2
        have hb1 : ¬ (b : ℕ) < 2 * nI x := by omega
        by_cases hb2 : (b : ℕ) < 3 * nI x
        · have ib := ends_item x b (by omega) hb2
          rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have e1 := Fin.val_eq_of_eq h1; apply Fin.ext; omega
          · have e1 := Fin.val_eq_of_eq h1; have e2 := Fin.val_eq_of_eq h2; omega
        · have db := ends_dummy x b (by omega)
          have := b.2; have := M1_eq x
          rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have e1 := Fin.val_eq_of_eq h1; omega
          · have e1 := Fin.val_eq_of_eq h1; omega
      · have da := ends_dummy x a (by omega)
        have db := ends_dummy x b (by omega)
        rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have e1 := Fin.val_eq_of_eq h1; apply Fin.ext; omega
        · have e1 := Fin.val_eq_of_eq h1; have e2 := Fin.val_eq_of_eq h2; omega
  rcases le_total (e : ℕ) e' with hl | hl
  · exact key e e' h hl
  · refine (key e' e ?_ hl).symm
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩


lemma Γ_adj_ends (e : Fin (M1 x)) : (Γ x).Adj (ends x e).1 (ends x e).2 :=
  gr_adj_of_mem x _ e (Finset.mem_univ _) (ends_ne x e)

/-- Every vertex is reachable from the anchor `0`. -/
lemma reach_all (y : Fin (nV x)) :
    (Γ x).Reachable ⟨0, by have := n_pos x; have := nV_eq x; omega⟩ y := by
  have hanc : ∀ v (hv : v < n x), (Γ x).Reachable ⟨0, by have := n_pos x; have := nV_eq x; omega⟩
      ⟨v, by have := nV_eq x; omega⟩ := by
    intro v
    induction v with
    | zero => intro _; rfl
    | succ v ih =>
      intro hv
      refine (ih (by omega)).trans ?_
      have hM : 3 * nI x + v < M1 x := by have := M1_eq x; omega
      have := Γ_adj_ends x ⟨3 * nI x + v, hM⟩
      have hd := ends_dummy x ⟨3 * nI x + v, hM⟩ (by simp)
      have e1 : (ends x ⟨3 * nI x + v, hM⟩).1 = ⟨v, by have := nV_eq x; omega⟩ := by
        ext; simp only at hd ⊢; omega
      have e2 : (ends x ⟨3 * nI x + v, hM⟩).2 = ⟨v + 1, by have := nV_eq x; omega⟩ := by
        ext; simp only at hd ⊢; omega
      rw [e1, e2] at this
      exact this.reachable
  suffices H : ∀ m, ∀ y : Fin (nV x), (y : ℕ) = m →
      (Γ x).Reachable ⟨0, by have := n_pos x; have := nV_eq x; omega⟩ y from H _ y rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
    intro y hym
    have ih : ∀ z : Fin (nV x), z < y →
        (Γ x).Reachable ⟨0, by have := n_pos x; have := nV_eq x; omega⟩ z :=
      fun z hz => ihm z (by rw [← hym]; exact hz) z rfl
    by_cases hy : (y : ℕ) < n x
    · exact hanc y hy
    · have he : (y : ℕ) - n x < 2 * nI x := by have := y.2; have := nV_eq x; omega
      have hM : (y : ℕ) - n x < M1 x := by have := M1_eq x; omega
      have := Γ_adj_ends x ⟨y - n x, hM⟩
      rw [ends_copy x _ he] at this
      have hyy : (⟨n x + (y - n x), by have := nV_eq x; omega⟩ : Fin (nV x)) = y := by
        ext; simp; omega
      simp only at this
      rw [hyy] at this
      have hp := (pred_spec x y (by omega)).1
      exact (ih _ hp).trans this.reachable

lemma Γ_connected : (Γ x).Connected := by
  have h0 : (0 : ℕ) < nV x := by have := n_pos x; have := nV_eq x; omega
  have : Nonempty (Fin (nV x)) := ⟨⟨0, h0⟩⟩
  refine ⟨fun a b => (reach_all x a).symm.trans (reach_all x b)⟩

/-- The edges at `y`. -/
noncomputable def inc (y : Fin (nV x)) : Finset (Fin (M1 x)) :=
  Finset.univ.filter fun e => (ends x e).1 = y ∨ (ends x e).2 = y

lemma inc_card (y : Fin (nV x)) : (inc x y).card ≤ 3 := by
  set SP := (inc x y).filter fun e : Fin (M1 x) => (e : ℕ) < 2 * nI x ∧ (ends x e).1 = y
  set R := (inc x y).filter fun e : Fin (M1 x) => ¬ ((e : ℕ) < 2 * nI x ∧ (ends x e).1 = y)
  have hsplit : SP.card + R.card = (inc x y).card := Finset.card_filter_add_card_filter_not _
  have hSP : SP.card ≤ 1 := by
    apply Finset.card_le_one.2
    intro a ha b hb
    simp only [SP, Finset.mem_filter] at ha hb
    rw [ends_copy x a ha.2.1] at ha
    rw [ends_copy x b hb.2.1] at hb
    have := pred_inj x _ _ (by simp) (by simp) (ha.2.2.trans hb.2.2.symm)
    ext; simpa using this
  have hR : R.card ≤ 2 := by
    let ab : ℕ × ℕ := if (y : ℕ) < n x then (3 * nI x + y, 3 * nI x + y - 1)
      else (y - n x, 2 * nI x + (y - n x) / 2)
    have hsub : R.image Fin.val ⊆ {ab.1, ab.2} := by
      intro v hv
      simp only [Finset.mem_image, R, Finset.mem_filter, inc, Finset.mem_univ, true_and] at hv
      obtain ⟨e, ⟨hinc, hnot⟩, rfl⟩ := hv
      simp only [Finset.mem_insert, Finset.mem_singleton, ab]
      have hM := M1_eq x
      have he := e.2
      by_cases h1 : (e : ℕ) < 2 * nI x
      · have c := copy_eq_of_hi x e h1
        have h2 : (ends x e).2 = y := by tauto
        have := Fin.val_eq_of_eq h2
        split_ifs <;> omega
      · by_cases h2 : (e : ℕ) < 3 * nI x
        · have c := ends_item x e (by omega) h2
          rcases hinc with h | h <;> have := Fin.val_eq_of_eq h <;> split_ifs <;> omega
        · have c := ends_dummy x e (by omega)
          rcases hinc with h | h <;> have := Fin.val_eq_of_eq h <;> split_ifs <;> omega
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective] at this
    exact this.trans (Finset.card_le_two)
  omega

lemma deg_le (y : Fin (nV x)) : (Finset.univ.filter ((Γ x).Adj y)).card ≤ 3 := by
  refine le_trans ?_ (inc_card x y)
  refine le_trans (Finset.card_le_card (t := (inc x y).image fun e => other x e y) ?_)
    Finset.card_image_le
  intro z hz
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Γ_adj] at hz
  obtain ⟨hne, e, he | he⟩ := hz
  · simp only [Finset.mem_image, inc, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨e, Or.inl (by rw [he]), ?_⟩
    simp [other, he]
  · simp only [Finset.mem_image, inc, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨e, Or.inr (by rw [he]), ?_⟩
    simp [other, he, Ne.symm hne]

end PaperII.Batch7.Proofs
