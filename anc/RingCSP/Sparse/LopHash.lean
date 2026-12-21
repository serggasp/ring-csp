module

public import RingCSP.Sparse.HashColl

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

theorem LopHash_exists (N a c : ℕ) (hN : 1 ≤ N) (ha : 1 ≤ a) (hac : a ≤ c)
    (X Y : Finset ℕ) (hX : X ⊆ Icc 1 N) (hY : Y ⊆ Icc 1 N) (hXY : Disjoint X Y)
    (hXa : X.card ≤ a) (hYc : Y.card ≤ c) :
    ∃ h ∈ hashList N,
      (Y.filter fun y => hashApply N c h y ∈ X.image (hashApply N c h)).card ≤ a := by
  have hcpos : 1 ≤ c := le_trans ha hac
  have hU := hash_universal
  unfold HashUniversal at hU
  have hnd := HashLen_nodup N
  have hPp := (HashLen_prime N hN).1.two_le
  set S := (hashList N).toFinset with hS
  have hSc : S.card = (hashList N).length := List.toFinset_card_of_nodup hnd
  have hSne : S.Nonempty := by
    apply Finset.card_pos.mp
    rw [hSc, HashLen_length]
    exact Nat.mul_pos (by omega) (by omega)
  by_contra hcon
  push_neg at hcon
  -- each column count, scaled by `c`, is at most `|S|`
  have hcol : ∀ x ∈ X, ∀ y ∈ Y,
      (∑ h ∈ S, if hashApply N c h x = hashApply N c h y then 1 else 0) * c ≤ S.card := by
    intro x hx y hy
    have hxy : x ≠ y := by
      rintro rfl
      exact (Finset.disjoint_left.mp hXY hx) hy
    obtain ⟨_, hcl⟩ := hU N c hN hcpos
    have hbound := hcl x y (hX hx) (hY hy) hxy
    have hfc : ((hashList N).filter fun h => hashApply N c h x = hashApply N c h y).length
        = ∑ h ∈ S, if hashApply N c h x = hashApply N c h y then 1 else 0 := by
      rw [← Finset.card_filter, ← List.toFinset_card_of_nodup (hnd.filter _), List.toFinset_filter]
      simp only [decide_eq_true_eq]
      rfl
    rw [hfc, ← hSc] at hbound
    exact hbound
  -- the count for one entry is at most the column sum over `X × Y`
  have hpt : ∀ h ∈ S, (Y.filter fun y => hashApply N c h y ∈ X.image (hashApply N c h)).card
      ≤ ∑ y ∈ Y, ∑ x ∈ X, if hashApply N c h x = hashApply N c h y then 1 else 0 := by
    intro h _
    rw [Finset.card_filter]
    apply Finset.sum_le_sum
    intro y _
    split_ifs with hy'
    · obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy'
      have h1 : (if hashApply N c h x = hashApply N c h y then 1 else 0)
          ≤ ∑ x' ∈ X, if hashApply N c h x' = hashApply N c h y then 1 else 0 :=
        Finset.single_le_sum (f := fun x' => if hashApply N c h x' = hashApply N c h y then 1 else 0)
          (fun _ _ => Nat.zero_le _) hx
      rw [if_pos hxy] at h1
      exact h1
    · exact Nat.zero_le _
  have hsum : ∑ h ∈ S, (Y.filter fun y => hashApply N c h y ∈ X.image (hashApply N c h)).card
      ≤ ∑ y ∈ Y, ∑ x ∈ X, ∑ h ∈ S, if hashApply N c h x = hashApply N c h y then 1 else 0 := by
    calc ∑ h ∈ S, (Y.filter fun y => hashApply N c h y ∈ X.image (hashApply N c h)).card
        ≤ ∑ h ∈ S, ∑ y ∈ Y, ∑ x ∈ X, if hashApply N c h x = hashApply N c h y then 1 else 0 :=
          Finset.sum_le_sum fun h hh => hpt h hh
      _ = ∑ y ∈ Y, ∑ h ∈ S, ∑ x ∈ X, if hashApply N c h x = hashApply N c h y then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ y ∈ Y, ∑ x ∈ X, ∑ h ∈ S, if hashApply N c h x = hashApply N c h y then 1 else 0 :=
          Finset.sum_congr rfl fun y _ => Finset.sum_comm
  -- the double sum, scaled by `c`, is at most `|Y| |X| |S| ≤ c a |S|`
  have hT : (∑ y ∈ Y, ∑ x ∈ X, ∑ h ∈ S, if hashApply N c h x = hashApply N c h y then 1 else 0) * c
      ≤ (a * S.card) * c := by
    have h1 : (∑ y ∈ Y, ∑ x ∈ X, ∑ h ∈ S, if hashApply N c h x = hashApply N c h y then 1 else 0) * c
        ≤ ∑ y ∈ Y, ∑ x ∈ X, S.card := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro y hy
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro x hx
      exact hcol x hx y hy
    have h2 : ∑ y ∈ Y, ∑ x ∈ X, S.card = Y.card * (X.card * S.card) := by
      simp only [Finset.sum_const, smul_eq_mul]
    have h3 : Y.card * (X.card * S.card) ≤ c * (a * S.card) :=
      Nat.mul_le_mul hYc (Nat.mul_le_mul_right _ hXa)
    have h4 : c * (a * S.card) = (a * S.card) * c := Nat.mul_comm _ _
    omega
  have hTa : (∑ y ∈ Y, ∑ x ∈ X, ∑ h ∈ S, if hashApply N c h x = hashApply N c h y then 1 else 0)
      ≤ a * S.card :=
    Nat.le_of_mul_le_mul_right hT (by omega)
  have hlt : ∑ _h ∈ S, a < ∑ h ∈ S, (Y.filter fun y => hashApply N c h y ∈ X.image (hashApply N c h)).card :=
    Finset.sum_lt_sum_of_nonempty hSne (fun h hh => hcon h (List.mem_toFinset.mp hh))
  rw [Finset.sum_const, smul_eq_mul] at hlt
  linarith

end RingCSP.Sparse
