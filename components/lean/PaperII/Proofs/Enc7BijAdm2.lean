import PaperII.Proofs.Enc7BijAdm1
import PaperII.Proofs.Enc7Rounding

/-! `enc:bijection-fixed`, admissibility of the outer data of a locally valid term: sending and
receiving bounds on the sent links, read in `Link x`. -/

namespace PaperII.Batch7.Proofs.Bij

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.Proofs

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ}

/-- The links sent by a term (in `Link x`). -/
def SLx (t : (δ : Cell x) → LV x C δ) : Finset (Link x) :=
  Finset.univ.filter fun ψ => (pay x C ψ (t (snd x ψ))).isSome

lemma mem_SLx {t : (δ : Cell x) → LV x C δ} {ψ : Link x} :
    ψ ∈ SLx t ↔ (pay x C ψ (t (snd x ψ))).isSome := by
  unfold SLx; simp

lemma send_le_one (t : (δ : Cell x) → LV x C δ) (δ : Cell x) (κ : Fin 3) (A : Finset (Link x))
    (hA : ∀ ψ ∈ A, ψ ∈ SLx t ∧ kindOf (ty x ψ) = κ ∧ snd x ψ = δ) : A.card ≤ 1 := by
  refine le_trans (Finset.card_le_card fun ψ hψ => ?_) (sends_le_one (C := C) t δ κ)
  obtain ⟨h1, h2, h3⟩ := hA ψ hψ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨h3, h2, mem_SLx.1 h1⟩

lemma card_le_kinds {α : Type*} (A : Finset α) (f : α → Fin 3) (m0 m1 m2 : ℕ)
    (h0 : (A.filter fun a => f a = 0).card ≤ m0) (h1 : (A.filter fun a => f a = 1).card ≤ m1)
    (h2 : (A.filter fun a => f a = 2).card ≤ m2) : A.card ≤ m0 + m1 + m2 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [Fin.sum_univ_three]
  omega

/-- A cell sends at most three links. -/
lemma send_le_three (t : (δ : Cell x) → LV x C δ) (δ : Cell x) (A : Finset (Link x))
    (hA : ∀ ψ ∈ A, ψ ∈ SLx t ∧ snd x ψ = δ) : A.card ≤ 3 := by
  have key : ∀ κ : Fin 3, (A.filter fun ψ => kindOf (ty x ψ) = κ).card ≤ 1 := fun κ =>
    send_le_one t δ κ _ fun ψ hψ => by
      rw [Finset.mem_filter] at hψ
      exact ⟨(hA ψ hψ.1).1, hψ.2, (hA ψ hψ.1).2⟩
  exact (card_le_kinds A (fun ψ => kindOf (ty x ψ)) 1 1 1 (key 0) (key 1) (key 2)).trans
    (by norm_num)

/-- A cell receives at most `Δ_F` links. -/
lemma recv_le_ΔF' {B : ℕ} (hx : x.Hyp B C) (t : (δ : Cell x) → LV x C δ)
    (hasm : ∀ δ, (Finset.univ.filter fun ψ : Link x => rcv x ψ = δ ∧ kindOf (ty x ψ) = 2 ∧
      (pay x C ψ (t (snd x ψ))).isSome).card ≤ 4 ^ ℓ0 x) (δ : Cell x) (A : Finset (Link x))
    (hA : ∀ ψ ∈ A, ψ ∈ SLx t ∧ rcv x ψ = δ) : A.card ≤ ΔF x B := by
  unfold ΔF
  refine card_le_kinds A (fun ψ => kindOf (ty x ψ)) _ _ _ ?_ ?_ ?_
  · refine le_trans (Finset.card_le_card fun ψ hψ => ?_) (recv_edge_le (x := x) δ)
    obtain ⟨hψ1, hψ2⟩ := Finset.mem_filter.1 hψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(hA ψ hψ1).2, hψ2⟩
  · refine le_trans (Finset.card_le_card fun ψ hψ => ?_) (recv_outcome_le hx δ)
    obtain ⟨hψ1, hψ2⟩ := Finset.mem_filter.1 hψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(hA ψ hψ1).2, hψ2⟩
  · refine le_trans (Finset.card_le_card fun ψ hψ => ?_) (hasm δ)
    obtain ⟨hψ1, hψ2⟩ := Finset.mem_filter.1 hψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h4 := mem_SLx.1 (hA ψ hψ1).1
    have h5 := (hA ψ hψ1).2
    exact ⟨h5, hψ2, h4⟩

lemma recv_le_ΔF {B : ℕ} (hx : x.Hyp B C) {X : Expo.Cand (nV x)} (t : (Lsys x C X).Term)
    (hv : (Lsys x C X).Valid t) (δ : Cell x) (A : Finset (Link x))
    (hA : ∀ ψ ∈ A, ψ ∈ SLx (C := C) t ∧ rcv x ψ = δ) : A.card ≤ ΔF x B :=
  recv_le_ΔF' hx t (recv_asm_le X t hv) δ A hA

/-- Sent links counted by a map to cells (at most `m` per cell meeting `Q`). -/
lemma card_by_cells (A : Finset (Link x)) (Q : Cell x → Prop) [DecidablePred Q] (f : Link x → Cell x)
    (hf : ∀ ψ ∈ A, Q (f ψ)) (m : ℕ) (hm : ∀ δ, Q δ → (A.filter fun ψ => f ψ = δ).card ≤ m) :
    A.card ≤ m * (Finset.univ.filter Q).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ.filter Q)
    (fun ψ hψ => Finset.mem_filter.2 ⟨Finset.mem_univ _, hf ψ hψ⟩)]
  rw [mul_comm]
  refine (Finset.sum_le_sum fun δ hδ => hm δ (Finset.mem_filter.1 hδ).2).trans ?_
  rw [Finset.sum_const, smul_eq_mul]

lemma blkSize_eq (g : Fin (J x)) :
    (Finset.univ.filter fun δ : Cell x => blk x δ = g).card = blkSize x g := by
  unfold blkSize
  congr 1

/-- Links sent from block `g`. -/
lemma from_block_le {B : ℕ} (t : (δ : Cell x) → LV x C δ) (g : Fin (J x)) (A : Finset (Link x))
    (hA : ∀ ψ ∈ A, ψ ∈ SLx t ∧ blk x (snd x ψ) = g) : A.card ≤ ΔF x B * blkSize x g := by
  have h1 := card_by_cells A (fun δ => blk x δ = g) (snd x) (fun ψ hψ => (hA ψ hψ).2) 3
    fun δ _ => send_le_three t δ _ fun ψ hψ => by
      rw [Finset.mem_filter] at hψ; exact ⟨(hA ψ hψ.1).1, hψ.2⟩
  have h2 : 3 * blkSize x g ≤ ΔF x B * blkSize x g := by
    unfold ΔF
    exact Nat.mul_le_mul_right _ (show 3 ≤ 3 + max B 2 ^ 2 + 4 ^ ℓ0 x by
      rw [add_assoc]; exact Nat.le_add_right _ _)
  refine h1.trans ?_
  rw [blkSize_eq] at h1
  exact h2

/-- Links received in block `g`. -/
lemma into_block_le {B : ℕ} (hx : x.Hyp B C) {X : Expo.Cand (nV x)} (t : (Lsys x C X).Term)
    (hv : (Lsys x C X).Valid t) (g : Fin (J x)) (A : Finset (Link x))
    (hA : ∀ ψ ∈ A, ψ ∈ SLx (C := C) t ∧ blk x (rcv x ψ) = g) : A.card ≤ ΔF x B * blkSize x g := by
  have h1 := card_by_cells A (fun δ => blk x δ = g) (rcv x) (fun ψ hψ => (hA ψ hψ).2) (ΔF x B)
    fun δ _ => recv_le_ΔF hx t hv δ _ fun ψ hψ => by
      rw [Finset.mem_filter] at hψ; exact ⟨(hA ψ hψ.1).1, hψ.2⟩
  unfold blkSize; convert h1

end

end PaperII.Batch7.Proofs.Bij
