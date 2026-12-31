import PaperII.Proofs.Enc8CopyGraph

/-! `enc:bijection` (Part G), vertex part: **the copy graph `Γ` of a general `CopyData`** (as
`Enc7Graph` for Part F): predecessors are injective, `Γ = gr univ` is connected (for `n ≥ 1`) and
has maximum degree `3`, and `gr T ≤ Γ`. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.Enc8CopyGraph.CG

open Finset PaperII.Batch6

open Classical

variable (G : CopyData)

/-- `Γ`, the graph of all edges. -/
abbrev Gam : SimpleGraph (Fin G.nV) := G.gr univ

lemma pred_inj (y1 y2 : Fin G.nV) (h1 : G.n ≤ y1) (h2 : G.n ≤ y2)
    (h : G.pred y1 = G.pred y2) : y1 = y2 := by
  have k : ∀ a b : Fin G.nV, G.n ≤ a → G.n ≤ b → G.pred a = G.pred b → a < b → False := by
    intro a b ha hb hab hlt
    have ta := pred_spec G a ha
    have tb := pred_spec G b hb
    have hs : a ∈ univ.filter fun y' : Fin G.nV => G.n ≤ y' ∧ y' < b ∧ G.task y' = G.task b := by
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨ha, hlt, ?_⟩
      rw [← ta.2, hab, tb.2]
    have hne : (univ.filter fun y' : Fin G.nV =>
        G.n ≤ y' ∧ y' < b ∧ G.task y' = G.task b).Nonempty := ⟨a, hs⟩
    have : G.pred b = (univ.filter fun y' : Fin G.nV =>
        G.n ≤ y' ∧ y' < b ∧ G.task y' = G.task b).max' hne := by
      unfold CopyData.pred; rw [dif_pos hne]
    have := le_max' _ a hs
    have := ta.1
    rw [hab] at this
    order
  rcases lt_trichotomy y1 y2 with hl | he | hl
  · exact (k _ _ h1 h2 h hl).elim
  · exact he
  · exact (k _ _ h2 h1 h.symm hl).elim

lemma gr_adj_ends {T : Finset (Fin G.M1)} {e : Fin G.M1} (he : e ∈ T) :
    (G.gr T).Adj (G.ends e).1 (G.ends e).2 := by
  unfold CopyData.gr
  rw [SimpleGraph.fromRel_adj]
  exact ⟨ends_ne G e, Or.inl ⟨e, he, rfl⟩⟩

lemma gr_le_gam (T : Finset (Fin G.M1)) : G.gr T ≤ Gam G := by
  intro u v h
  show (G.gr univ).Adj u v
  unfold CopyData.gr at h ⊢
  rw [SimpleGraph.fromRel_adj] at h ⊢
  obtain ⟨hne, ⟨e, -, he⟩ | ⟨e, -, he⟩⟩ := h
  · exact ⟨hne, Or.inl ⟨e, mem_univ _, he⟩⟩
  · exact ⟨hne, Or.inr ⟨e, mem_univ _, he⟩⟩

lemma gam_adj (u v : Fin G.nV) :
    (Gam G).Adj u v ↔ u ≠ v ∧ ∃ e, G.ends e = (u, v) ∨ G.ends e = (v, u) := by
  unfold Gam CopyData.gr
  simp only [SimpleGraph.fromRel_adj, mem_univ, true_and]
  constructor
  · rintro ⟨h, ⟨e, he⟩ | ⟨e, he⟩⟩
    · exact ⟨h, e, Or.inl he⟩
    · exact ⟨h, e, Or.inr he⟩
  · rintro ⟨h, e, he | he⟩
    · exact ⟨h, Or.inl ⟨e, he⟩⟩
    · exact ⟨h, Or.inr ⟨e, he⟩⟩

/-- Every vertex is reachable from the anchor `0`. -/
lemma reach_all (hn : 0 < G.n) (y : Fin G.nV) :
    (Gam G).Reachable ⟨0, by have := G.nV_eq; omega⟩ y := by
  have hanc : ∀ v (hv : v < G.n), (Gam G).Reachable ⟨0, by have := G.nV_eq; omega⟩
      ⟨v, by have := G.nV_eq; omega⟩ := by
    intro v
    induction v with
    | zero => intro _; rfl
    | succ v ih =>
      intro hv
      refine (ih (by omega)).trans ?_
      have hM : 3 * G.nI + v < G.M1 := by have := G.M1_eq; omega
      have := gr_adj_ends G (T := univ) (e := ⟨3 * G.nI + v, hM⟩) (mem_univ _)
      have hd := ends_dummy G ⟨3 * G.nI + v, hM⟩ (by simp)
      have e1 : (G.ends ⟨3 * G.nI + v, hM⟩).1 = ⟨v, by have := G.nV_eq; omega⟩ := by
        ext; simp only at hd ⊢; omega
      have e2 : (G.ends ⟨3 * G.nI + v, hM⟩).2 = ⟨v + 1, by have := G.nV_eq; omega⟩ := by
        ext; simp only at hd ⊢; omega
      rw [e1, e2] at this
      exact this.reachable
  suffices H : ∀ m, ∀ y : Fin G.nV, (y : ℕ) = m →
      (Gam G).Reachable ⟨0, by have := G.nV_eq; omega⟩ y from H _ y rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
    intro y hym
    have ih : ∀ z : Fin G.nV, z < y → (Gam G).Reachable ⟨0, by have := G.nV_eq; omega⟩ z :=
      fun z hz => ihm z (by rw [← hym]; exact hz) z rfl
    by_cases hy : (y : ℕ) < G.n
    · exact hanc y hy
    · have he : (y : ℕ) - G.n < 2 * G.nI := by have := y.2; have := G.nV_eq; omega
      have hM : (y : ℕ) - G.n < G.M1 := by have := G.M1_eq; omega
      have := gr_adj_ends G (T := univ) (e := ⟨y - G.n, hM⟩) (mem_univ _)
      rw [ends_copy G _ he] at this
      have hyy : (⟨G.n + (y - G.n), by have := G.nV_eq; omega⟩ : Fin G.nV) = y := by
        ext; simp; omega
      simp only at this
      rw [hyy] at this
      have hp := (pred_spec G y (by omega)).1
      exact (ih _ hp).trans this.reachable

lemma gam_connected (hn : 0 < G.n) : (Gam G).Connected := by
  have : Nonempty (Fin G.nV) := ⟨⟨0, by have := G.nV_eq; omega⟩⟩
  exact ⟨fun a b => (reach_all G hn a).symm.trans (reach_all G hn b)⟩

/-- The edges at `y`. -/
noncomputable def inc (y : Fin G.nV) : Finset (Fin G.M1) :=
  univ.filter fun e => (G.ends e).1 = y ∨ (G.ends e).2 = y

lemma inc_card (y : Fin G.nV) : (inc G y).card ≤ 3 := by
  set SP := (inc G y).filter fun e : Fin G.M1 => (e : ℕ) < 2 * G.nI ∧ (G.ends e).1 = y
  set R := (inc G y).filter fun e : Fin G.M1 => ¬ ((e : ℕ) < 2 * G.nI ∧ (G.ends e).1 = y)
  have hsplit : SP.card + R.card = (inc G y).card := card_filter_add_card_filter_not _
  have hSP : SP.card ≤ 1 := by
    apply card_le_one.2
    intro a ha c hc
    simp only [SP, mem_filter] at ha hc
    rw [ends_copy G a ha.2.1] at ha
    rw [ends_copy G c hc.2.1] at hc
    have := pred_inj G _ _ (by simp) (by simp) (ha.2.2.trans hc.2.2.symm)
    ext; simpa using this
  have hR : R.card ≤ 2 := by
    let ab : ℕ × ℕ := if (y : ℕ) < G.n then (3 * G.nI + y, 3 * G.nI + y - 1)
      else (y - G.n, 2 * G.nI + (y - G.n) / 2)
    have hsub : R.image Fin.val ⊆ {ab.1, ab.2} := by
      intro v hv
      simp only [mem_image, R, mem_filter, inc, mem_univ, true_and] at hv
      obtain ⟨e, ⟨hinc, hnot⟩, rfl⟩ := hv
      simp only [mem_insert, mem_singleton, ab]
      have hM := G.M1_eq
      have he := e.2
      by_cases h1 : (e : ℕ) < 2 * G.nI
      · have c := copy_eq_of_hi e h1
        have h2 : (G.ends e).2 = y := by tauto
        have := Fin.val_eq_of_eq h2
        split_ifs <;> omega
      · by_cases h2 : (e : ℕ) < 3 * G.nI
        · have c := ends_item G e (by omega) h2
          rcases hinc with h | h <;> have := Fin.val_eq_of_eq h <;> split_ifs <;> omega
        · have c := ends_dummy G e (by omega)
          rcases hinc with h | h <;> have := Fin.val_eq_of_eq h <;> split_ifs <;> omega
    have := card_le_card hsub
    rw [card_image_of_injective _ Fin.val_injective] at this
    exact this.trans card_le_two
  omega

/-- The other end of `e` from `y`. -/
noncomputable def otherE (e : Fin G.M1) (y : Fin G.nV) : Fin G.nV :=
  if (G.ends e).1 = y then (G.ends e).2 else (G.ends e).1

lemma gam_deg_le (y : Fin G.nV) : (univ.filter ((Gam G).Adj y)).card ≤ 3 := by
  refine le_trans ?_ (inc_card G y)
  refine le_trans (card_le_card (t := (inc G y).image fun e => otherE G e y) ?_) card_image_le
  intro z hz
  simp only [mem_filter, mem_univ, true_and, gam_adj] at hz
  obtain ⟨hne, e, he | he⟩ := hz
  · simp only [mem_image, inc, mem_filter, mem_univ, true_and]
    refine ⟨e, Or.inl (by rw [he]), ?_⟩
    simp [otherE, he]
  · simp only [mem_image, inc, mem_filter, mem_univ, true_and]
    refine ⟨e, Or.inr (by rw [he]), ?_⟩
    simp [otherE, he, Ne.symm hne]

lemma gr_deg_le (T : Finset (Fin G.M1)) (y : Fin G.nV) : (univ.filter ((G.gr T).Adj y)).card ≤ 3 :=
  (card_le_card fun w hw => by
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    exact gr_le_gam G T hw).trans (gam_deg_le G y)

end PaperII.Batch8.G.Enc8CopyGraph.CG

#print axioms PaperII.Batch8.G.Enc8CopyGraph.CG.gam_connected
#print axioms PaperII.Batch8.G.Enc8CopyGraph.CG.gr_deg_le
