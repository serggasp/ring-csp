module

public import RingCSP.HSM.Bridge

@[expose] public section

namespace RingCSP.HSM

open RingCSPSpecHamSparse RingCSPSpecUniform Groundwork

theorem B05_iter_mem (f : ℕ → ℕ) (T : Finset ℕ) (hT : ∀ y ∈ T, f y ∈ T) {x : ℕ}
    (hx : x ∈ T) (k : ℕ) : f^[k] x ∈ T := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact hT _ ih

theorem B05_shift (f : ℕ → ℕ) (x y k a b : ℕ) (hab : a < b) (hbk : b ≤ k)
    (heq : f^[a] x = f^[b] x) (hk : f^[k] x = y) : f^[k - (b - a)] x = y := by
  have hk1 : f^[k] x = f^[k - b] (f^[b] x) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hbk]
  have hk2 : f^[k - (b - a)] x = f^[k - b] (f^[a] x) := by
    rw [← Function.iterate_add_apply, show k - b + a = k - (b - a) by omega]
  rw [hk2, heq, ← hk1, hk]

theorem iterL_eq (I : HI) (N : List ℕ) (ρL : List (ℕ × ℕ)) (k x : ℕ) :
    iterL I N ρL k x = (sigmaL I N ρL)^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

theorem exists_iterate_lt {f : ℕ → ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, f x ∈ S) {x y : ℕ}
    (hx : x ∈ S) (h : ∃ k, f^[k] x = y) : ∃ k < S.card, f^[k] x = y := by
  obtain ⟨k0, hk0⟩ := h
  have key : ∀ k : ℕ, f^[k] x = y → ∃ k' < S.card, f^[k'] x = y := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      by_cases hlt : k < S.card
      · exact ⟨k, hlt, hk⟩
      · have hle : S.card ≤ k := not_lt.mp hlt
        have hcard : S.card < (Finset.range (k + 1)).card := by
          rw [Finset.card_range]; omega
        obtain ⟨a, ha, b, hb, hne, heq⟩ :=
          Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
            (f := fun a => f^[a] x) (fun a _ => B05_iter_mem f S hS hx a)
        have ha' := Finset.mem_range.mp ha
        have hb' := Finset.mem_range.mp hb
        have hfin : ∃ a' b' : ℕ, a' < b' ∧ b' ≤ k ∧ f^[a'] x = f^[b'] x := by
          rcases lt_or_gt_of_ne hne with h1 | h1
          · exact ⟨a, b, h1, by omega, heq⟩
          · exact ⟨b, a, h1, by omega, heq.symm⟩
        obtain ⟨a', b', hab, hbk, he⟩ := hfin
        have hy := B05_shift f x y k a' b' hab hbk he hk
        exact ih (k - (b' - a')) (by omega) hy
  exact key k0 hk0

theorem headOf_mem_heads (G : ZDigraph) {N : Finset ℕ} {x : ℕ} (hx : x ∈ G.tails N) :
    G.headOf N x ∈ G.heads N := by
  unfold ZDigraph.tails at hx
  obtain ⟨j, hj, hjx⟩ := Finset.mem_image.mp hx
  have h : ∃ j ∈ N, G.tl j = x := ⟨j, hj, hjx⟩
  unfold ZDigraph.headOf
  rw [dif_pos h]
  unfold ZDigraph.heads
  exact Finset.mem_image.mpr ⟨h.choose, h.choose_spec.1, rfl⟩

theorem completes_congr (G : ZDigraph) {N : Finset ℕ} {ρ ρ' : ℕ → ℕ}
    (hmap : ∀ y ∈ G.heads N, ρ y ∈ G.tails N) (heq : ∀ y ∈ G.heads N, ρ y = ρ' y) :
    G.Completes N ρ ↔ G.Completes N ρ' := by
  unfold ZDigraph.Completes
  have hσ : ∀ x ∈ G.tails N, ρ (G.headOf N x) = ρ' (G.headOf N x) :=
    fun x hx => heq _ (headOf_mem_heads G hx)
  have hinv : ∀ x ∈ G.tails N, ρ (G.headOf N x) ∈ G.tails N :=
    fun x hx => hmap _ (headOf_mem_heads G hx)
  have hiter : ∀ k : ℕ, ∀ x ∈ G.tails N,
      (fun v => ρ (G.headOf N v))^[k] x = (fun v => ρ' (G.headOf N v))^[k] x := by
    intro k
    induction k with
    | zero => intro x _; rfl
    | succ k ih =>
      intro x hx
      have hm := B05_iter_mem (fun v => ρ (G.headOf N v)) (G.tails N) hinv hx k
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [← ih x hx]
      exact hσ _ hm
  constructor
  · intro h x hx x' hx'
    obtain ⟨k, hk⟩ := h x hx x' hx'
    exact ⟨k, (hiter k x hx).symm.trans hk⟩
  · intro h x hx x' hx'
    obtain ⟨k, hk⟩ := h x hx x' hx'
    exact ⟨k, (hiter k x hx).trans hk⟩

theorem complB_iff (G : ZDigraph) (r : ℕ) {N : List ℕ} (ρL : List (ℕ × ℕ))
    (hinj : Set.InjOn G.tl (N.toFinset : Set ℕ))
    (hmap : ∀ y ∈ G.heads N.toFinset, rhoF ρL y ∈ G.tails N.toFinset) :
    complB (hsI G r) N ρL = true ↔ G.Completes N.toFinset (rhoF ρL) := by
  have hσ : sigmaL (hsI G r) N ρL = fun v => rhoF ρL (G.headOf N.toFinset v) := by
    funext v
    unfold sigmaL
    rw [headOfL_eq G r hinj v]
  have hit : ∀ k x, iterL (hsI G r) N ρL k x =
      (fun v => rhoF ρL (G.headOf N.toFinset v))^[k] x := by
    intro k x
    rw [iterL_eq, hσ]
  have hmem : ∀ x, x ∈ G.tails N.toFinset ↔ x ∈ N.map (tlI (hsI G r)) := by
    intro x
    rw [tails_toFinset G r N, List.mem_toFinset]
  have hlen : (G.tails N.toFinset).card ≤ N.length := by
    rw [tails_toFinset G r N]
    exact (List.toFinset_card_le _).trans (by simp)
  have hS : ∀ y ∈ G.tails N.toFinset,
      (fun v => rhoF ρL (G.headOf N.toFinset v)) y ∈ G.tails N.toFinset :=
    fun y hy => hmap _ (headOf_mem_heads G hy)
  unfold complB
  unfold ZDigraph.Completes
  constructor
  · intro h x hx x' hx'
    have h1 := List.all_eq_true.mp h x ((hmem x).mp hx)
    have h2 := List.all_eq_true.mp h1 x' ((hmem x').mp hx')
    obtain ⟨k, _, he⟩ := List.any_eq_true.mp h2
    exact ⟨k, (hit k x).symm.trans (beq_iff_eq.mp he)⟩
  · intro h
    refine List.all_eq_true.mpr fun x hx => List.all_eq_true.mpr fun x' hx' => ?_
    have hx1 : x ∈ G.tails N.toFinset := (hmem x).mpr hx
    have hx2 : x' ∈ G.tails N.toFinset := (hmem x').mpr hx'
    obtain ⟨k, hk, hkx⟩ :=
      exists_iterate_lt (f := fun v => rhoF ρL (G.headOf N.toFinset v)) hS hx1 (h x hx1 x' hx2)
    exact List.any_eq_true.mpr
      ⟨k, List.mem_range.mpr (lt_of_lt_of_le hk hlen), beq_iff_eq.mpr ((hit k x).trans hkx)⟩

end RingCSP.HSM
