module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcD1Leibniz
public import RingCSP.Rcsp.PcD2PerpHE

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private lemma pcD4PerpHM_one (k : ℕ) : perp (eN k) (1 : V) = if k = 0 then 1 else 0 := by
  have := perp_eN_hN k 0
  rw [hN_zero] at this
  rw [this]; split_ifs <;> simp_all

private lemma pcD4PerpHM_aux (l : List ℕ) (hl : ∀ p ∈ l, 1 ≤ p) (k : ℕ) :
    perp (eN k) (l.map hN).prod =
      ∑ S ∈ (Finset.univ : Finset (Fin l.length)).powersetCard k,
        ((List.ofFn fun i : Fin l.length => if i ∈ S then l[i] - 1 else l[i]).map hN).prod := by
  induction l generalizing k with
  | nil =>
    rcases k with _ | k
    · simp [pcD4PerpHM_one]
    · simp [pcD4PerpHM_one]
  | cons a l ih =>
    have ha : 1 ≤ a := hl a (by simp)
    have hl' : ∀ p ∈ l, 1 ≤ p := fun p hp => hl p (by simp [hp])
    rw [List.map_cons, List.prod_cons, perp_eN_mul]
    rcases k with _ | k
    · simp [eN_zero]
      left; rw [← List.map_ofFn, List.ofFn_getElem]
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    rw [Finset.sum_eq_zero (fun i _ => by rw [perp_eN_hN]; simp)]
    simp only [perp_eN_hN, zero_add, Nat.add_sub_cancel, Nat.sub_zero, ih hl' k, ih hl' (k+1)]
    simp only [one_ne_zero, true_and, ite_false, ite_true, ha]
    have hU : (Finset.univ : Finset (Fin (a :: l).length)) =
        insert 0 ((Finset.univ : Finset (Fin l.length)).map ⟨Fin.succ, Fin.succ_injective _⟩) := by
      rw [Fin.univ_succ, Finset.cons_eq_insert]
    have h0 : (0 : Fin (a :: l).length) ∉
        (Finset.univ : Finset (Fin l.length)).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
      simp [Fin.succ_ne_zero]
    rw [hU, Finset.powersetCard_succ_insert h0, Finset.sum_union, Finset.sum_image,
      Finset.powersetCard_map, Finset.powersetCard_map, Finset.sum_map, Finset.sum_map,
      Finset.mul_sum, Finset.mul_sum, add_comm]
    · congr 1
      · refine Finset.sum_congr rfl fun T _ => ?_
        simp [List.ofFn_succ]
      · refine Finset.sum_congr rfl fun T _ => ?_
        simp [List.ofFn_succ, Fin.succ_ne_zero]
    · intro S hS T hT h
      have h0S : (0 : Fin (a :: l).length) ∉ S := fun h' =>
        h0 ((Finset.mem_powersetCard.1 (Finset.mem_coe.1 hS)).1 h')
      have h0T : (0 : Fin (a :: l).length) ∉ T := fun h' =>
        h0 ((Finset.mem_powersetCard.1 (Finset.mem_coe.1 hT)).1 h')
      rw [← Finset.erase_insert h0S, ← Finset.erase_insert h0T, h]
    · refine Finset.disjoint_left.2 fun S hS hS' => ?_
      obtain ⟨T, -, rfl⟩ := Finset.mem_image.1 hS'
      exact h0 ((Finset.mem_powersetCard.1 hS).1 (Finset.mem_insert_self _ _))

theorem perp_eN_hM (k : ℕ) (l : List ℕ) (hl : ∀ p ∈ l, 1 ≤ p) :
    perp (eN k) (hM (l : Multiset ℕ)) =
      ∑ S ∈ (Finset.univ : Finset (Fin l.length)).powersetCard k,
        hM ((List.ofFn fun i : Fin l.length => if i ∈ S then l[i] - 1 else l[i] : List ℕ) :
          Multiset ℕ) := by
  simp only [hM, Multiset.map_coe, Multiset.prod_coe]
  exact pcD4PerpHM_aux l hl k

end RingCSP.Rcsp.Pc
