/-
Paper II, Appendix A, Part G: structure of a copy graph `CopyData` (as `Enc7Graph` for Part F):
predecessors, ends, no loops, edges determined by their ends (for loop-free items), `eid`, and
the graph `T^{>θ}` of the frame as the graph of `above`.
-/
import PaperII.Spec.Batch8c
import PaperII.Proofs.Enc7Graph

namespace PaperII.Batch8

namespace G

namespace Enc8CopyGraph

open Finset PaperII.Batch5.Enc PaperII.Batch6

open Classical

namespace CG

variable (G : CopyData)

lemma task_anchor (v : Fin G.n) : G.task (G.anchor v) = v := by
  unfold CopyData.task CopyData.anchor; simp [v.2]

lemma pred_spec (y : Fin G.nV) (hy : G.n ≤ y) : G.pred y < y ∧ G.task (G.pred y) = G.task y := by
  unfold CopyData.pred
  simp only
  split_ifs with h
  · have := Finset.max'_mem _ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact ⟨this.2.1, this.2.2⟩
  · refine ⟨?_, task_anchor _ _⟩
    show (G.anchor (G.task y) : ℕ) < y
    unfold CopyData.anchor; simp only
    have := (G.task y).2; omega

lemma ends_copy (e : Fin G.M1) (he : (e : ℕ) < 2 * G.nI) :
    G.ends e = (G.pred ⟨G.n + e, by have := G.nV_eq; omega⟩, ⟨G.n + e, by have := G.nV_eq; omega⟩) := by
  unfold CopyData.ends; rw [dif_pos he]

lemma ends_item (e : Fin G.M1) (he : 2 * G.nI ≤ e) (he' : (e : ℕ) < 3 * G.nI) :
    ((G.ends e).1 : ℕ) = G.n + 2 * (e - 2 * G.nI) ∧
      ((G.ends e).2 : ℕ) = G.n + 2 * (e - 2 * G.nI) + 1 := by
  unfold CopyData.ends; rw [dif_neg (by omega), dif_pos he']; simp [CopyData.port]

lemma ends_dummy (e : Fin G.M1) (he : 3 * G.nI ≤ e) :
    ((G.ends e).1 : ℕ) = e - 3 * G.nI ∧ ((G.ends e).2 : ℕ) = e - 3 * G.nI + 1 := by
  unfold CopyData.ends; rw [dif_neg (by omega), dif_neg (by omega)]; exact ⟨rfl, rfl⟩

lemma ends_ne (e : Fin G.M1) : (G.ends e).1 ≠ (G.ends e).2 := by
  by_cases h1 : (e : ℕ) < 2 * G.nI
  · rw [ends_copy G e h1]
    intro h
    simp only at h
    have := (pred_spec G ⟨G.n + e, by have := G.nV_eq; omega⟩ (by simp)).1
    rw [h] at this; exact lt_irrefl _ this
  · by_cases h2 : (e : ℕ) < 3 * G.nI
    · have := ends_item G e (by omega) h2
      intro h; rw [h] at this; omega
    · have := ends_dummy G e (by omega)
      intro h; rw [h] at this; omega

lemma task_port_lo (y : Fin G.nV) (i : Fin G.nI) (hy : (y : ℕ) = G.n + 2 * i) :
    G.task y = (G.items.get i).1 := by
  unfold CopyData.task; rw [dif_neg (by omega)]
  have h0 : ((y : ℕ) - G.n) % 2 = 0 := by omega
  simp only [h0, if_true]
  congr 2; ext; simp; omega

lemma task_port_hi (y : Fin G.nV) (i : Fin G.nI) (hy : (y : ℕ) = G.n + 2 * i + 1) :
    G.task y = (G.items.get i).2 := by
  unfold CopyData.task; rw [dif_neg (by omega)]
  have h0 : ((y : ℕ) - G.n) % 2 = 1 := by omega
  simp only [h0]
  simp only [one_ne_zero, if_false]
  congr 2; ext; simp; omega

variable {G}

lemma pred_ne_partner (hI : ∀ p ∈ G.items, p.1 ≠ p.2) (y : Fin G.nV) (i : Fin G.nI)
    (hy : (y : ℕ) = G.n + 2 * i + 1) : ((G.pred y : Fin G.nV) : ℕ) ≠ G.n + 2 * i := by
  intro h
  have hp := pred_spec G y (by omega)
  have h1 := task_port_lo G (G.pred y) i h
  have h2 := task_port_hi G y i hy
  rw [hp.2, h2] at h1
  exact hI _ (List.get_mem _ _) h1.symm

lemma copy_eq_of_hi (e : Fin G.M1) (he : (e : ℕ) < 2 * G.nI) :
    ((G.ends e).2 : ℕ) = G.n + e ∧ ((G.ends e).1 : ℕ) < G.n + e := by
  rw [ends_copy G e he]
  exact ⟨rfl, (pred_spec G _ (by simp)).1⟩

/-- Edges are determined by their ends. -/
lemma ends_inj (hI : ∀ p ∈ G.items, p.1 ≠ p.2) :
    Function.Injective (fun e => s((G.ends e).1, (G.ends e).2)) := by
  intro e e' h
  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
  have key : ∀ a b : Fin G.M1, (G.ends a).1 = (G.ends b).1 ∧ (G.ends a).2 = (G.ends b).2 ∨
      (G.ends a).1 = (G.ends b).2 ∧ (G.ends a).2 = (G.ends b).1 → (a : ℕ) ≤ b → a = b := by
    intro a b hab hle
    have na := ends_ne G a; have nb := ends_ne G b
    by_cases ha1 : (a : ℕ) < 2 * G.nI
    · have ca := copy_eq_of_hi a ha1
      by_cases hb1 : (b : ℕ) < 2 * G.nI
      · have cb := copy_eq_of_hi b hb1
        rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · apply Fin.ext; rw [h2] at ca; omega
        · rw [h1] at ca; rw [h2] at ca
          have := Fin.val_eq_of_eq h1; have := Fin.val_eq_of_eq h2; omega
      · by_cases hb2 : (b : ℕ) < 3 * G.nI
        · have ib := ends_item G b (by omega) hb2
          rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have e1 := Fin.val_eq_of_eq h1; have e2 := Fin.val_eq_of_eq h2
            rw [ends_copy G a ha1] at e1 e2
            simp only at e1 e2
            exact absurd (pred_ne_partner hI ⟨G.n + a, by have := G.nV_eq; omega⟩
              ⟨b - 2 * G.nI, by omega⟩ (by simp; omega) (by simp; omega)) id
          · have e1 := Fin.val_eq_of_eq h1; have e2 := Fin.val_eq_of_eq h2; omega
        · have db := ends_dummy G b (by omega)
          rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have e2 := Fin.val_eq_of_eq h2; have := b.2; have := G.M1_eq; omega
          · have e1 := Fin.val_eq_of_eq h1; have := b.2; have := G.M1_eq; omega
    · by_cases ha2 : (a : ℕ) < 3 * G.nI
      · have ia := ends_item G a (by omega) ha2
        have hb1 : ¬ (b : ℕ) < 2 * G.nI := by omega
        by_cases hb2 : (b : ℕ) < 3 * G.nI
        · have ib := ends_item G b (by omega) hb2
          rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have e1 := Fin.val_eq_of_eq h1; apply Fin.ext; omega
          · have e1 := Fin.val_eq_of_eq h1; have e2 := Fin.val_eq_of_eq h2; omega
        · have db := ends_dummy G b (by omega)
          have := b.2; have := G.M1_eq
          rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have e1 := Fin.val_eq_of_eq h1; omega
          · have e1 := Fin.val_eq_of_eq h1; omega
      · have da := ends_dummy G a (by omega)
        have db := ends_dummy G b (by omega)
        rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have e1 := Fin.val_eq_of_eq h1; apply Fin.ext; omega
        · have e1 := Fin.val_eq_of_eq h1; have e2 := Fin.val_eq_of_eq h2; omega
  rcases le_total (e : ℕ) e' with hl | hl
  · exact key e e' h hl
  · refine (key e' e ?_ hl).symm
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩

lemma eid_ends (hI : ∀ p ∈ G.items, p.1 ≠ p.2) (e : Fin G.M1) :
    G.eid s((G.ends e).1, (G.ends e).2) = some e := by
  unfold CopyData.eid
  have h : ∃ e', s((G.ends e').1, (G.ends e').2) = s((G.ends e).1, (G.ends e).2) := ⟨e, rfl⟩
  rw [dif_pos h]
  exact congrArg some (ends_inj hI h.choose_spec)

lemma gr_adj (T : Finset (Fin G.M1)) (u v : Fin G.nV) :
    (G.gr T).Adj u v ↔ ∃ e ∈ T, s((G.ends e).1, (G.ends e).2) = s(u, v) := by
  unfold CopyData.gr
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨e, he, h⟩ | ⟨e, he, h⟩⟩
    · exact ⟨e, he, by rw [h]⟩
    · exact ⟨e, he, by rw [h, Sym2.eq_swap]⟩
  · rintro ⟨e, he, h⟩
    have hne := ends_ne G e
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨fun c => hne (by rw [h1, h2, c]), Or.inl ⟨e, he, by rw [← h1, ← h2]⟩⟩
    · refine ⟨fun c => hne (by rw [h1, h2, c]), Or.inr ⟨e, he, by rw [← h1, ← h2]⟩⟩

/-- `T^{>θ_e}` of the frame is the graph of `above T e`. -/
lemma above_eq (hI : ∀ p ∈ G.items, p.1 ≠ p.2) (𝔣 : G.Fields) (T : Finset (Fin G.M1))
    (e : Fin G.M1) :
    Expo.above (CopyData.frame 𝔣) (G.gr T)
      (.prio (toLex (CopyData.weight 𝔣 e, (e : ℕ)))) = G.gr (CopyData.above 𝔣 T e) := by
  ext u v
  rw [gr_adj (CopyData.above 𝔣 T e)]
  unfold Expo.above
  rw [SimpleGraph.fromRel_adj]
  simp only [gr_adj]
  have key : ∀ e' : Fin G.M1, Expo.Above (.prio (toLex (CopyData.weight 𝔣 e, (e : ℕ))))
      ((CopyData.frame 𝔣).prio s((G.ends e').1, (G.ends e').2)) ↔
      CopyData.prioN 𝔣 e < CopyData.prioN 𝔣 e' := by
    intro e'
    simp only [CopyData.frame, eid_ends hI, Option.map_some, Option.getD_some, Expo.Above,
      Prod.Lex.toLex_lt_toLex, CopyData.prioN]
    have := e.2; have := e'.2
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · have : (CopyData.weight 𝔣 e + 1) * G.M1 ≤ CopyData.weight 𝔣 e' * G.M1 :=
          Nat.mul_le_mul_right _ h
        nlinarith
      · rw [h1]; omega
    · intro h
      rcases lt_trichotomy (CopyData.weight 𝔣 e) (CopyData.weight 𝔣 e') with h1 | h1 | h1
      · exact Or.inl h1
      · right; refine ⟨h1, ?_⟩; rw [h1] at h; omega
      · have : (CopyData.weight 𝔣 e' + 1) * G.M1 ≤ CopyData.weight 𝔣 e * G.M1 :=
          Nat.mul_le_mul_right _ h1
        nlinarith
  constructor
  · rintro ⟨huv, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · obtain ⟨e', he', hs⟩ := h1
      exact ⟨e', mem_filter.2 ⟨he', (key e').1 (by rw [hs]; exact h2)⟩, hs⟩
    · obtain ⟨e', he', hs⟩ := h1
      refine ⟨e', mem_filter.2 ⟨he', (key e').1 (by rw [hs]; exact h2)⟩,
        by rw [hs, Sym2.eq_swap]⟩
  · rintro ⟨e', he', hs⟩
    have hne := ends_ne G e'
    have huv : u ≠ v := by
      rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · intro c; exact hne (by rw [h1, h2, c])
      · intro c; exact hne (by rw [h1, h2, c])
    unfold CopyData.above at he'
    rw [mem_filter] at he'
    exact ⟨huv, Or.inl ⟨⟨e', he'.1, hs⟩, by rw [← hs]; exact (key e').2 he'.2⟩⟩

end CG

end Enc8CopyGraph

end G

end PaperII.Batch8
