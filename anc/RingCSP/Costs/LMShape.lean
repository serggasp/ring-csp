module

public import RingCSP.Costs.LinBitDefs

@[expose] public section

namespace RingCSP.Costs.Lin

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecCosts RingCSP.Group2.Mps

private theorem LMShape_filterMap_val (n : ℕ) (cl : List ℕ) (hv : ∀ v ∈ cl, v < n) :
    ((cl.filterMap fun v => if h : v < n then some (⟨v, h⟩ : Fin n) else none).map Fin.val) = cl := by
  induction cl with
  | nil => simp
  | cons a t ih =>
    have ha : a < n := hv a (by simp)
    simp only [List.filterMap_cons, dif_pos ha, List.map_cons]
    rw [ih (fun v hv' => hv v (by simp [hv']))]

private theorem LMShape_clFin_val (n : ℕ) (cl : List ℕ) (hv : ∀ v ∈ cl, v < n)
    (hnd : cl.Nodup) : (clFin n cl).map Fin.val = cl := by
  have h1 := LMShape_filterMap_val n cl hv
  have h2 : (cl.filterMap fun v => if h : v < n then some (⟨v, h⟩ : Fin n) else none).Nodup := by
    refine List.Nodup.of_map Fin.val ?_
    rw [h1]; exact hnd
  unfold clFin
  rw [h2.dedup, h1]

private theorem LMShape_getD_mem (F : List (List (ℕ × Bool))) (c : ℕ) (h : c < F.length) :
    F.getD c [] ∈ F := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

private theorem LMShape_occ_getD (F : List (List (ℕ × Bool))) (c : ℕ) :
    (occ F).getD c [] = (F.getD c []).map Prod.fst := by
  unfold occ
  by_cases h : c < F.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp h)]

private theorem LMShape_getD_prop (F : List (List (ℕ × Bool))) (P : List (ℕ × Bool) → Prop)
    (hP : ∀ cl ∈ F, P cl) (h0 : P []) (c : ℕ) : P (F.getD c []) := by
  by_cases h : c < F.length
  · exact hP _ (LMShape_getD_mem F c h)
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp h), h0]

theorem lM_reduced (n : ℕ) (F : List (List (ℕ × Bool))) (hn : 0 < n)
    (hv : ∀ cl ∈ F, ∀ l ∈ cl, l.1 < n) (hne : ∀ cl ∈ F, cl ≠ []) :
    (lM n (occ F)).S.Reduced := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 0 < n + (occ F).length
    omega
  · intro c
    show ((ordL n (occ F) c).toFinset).Nonempty
    unfold ordL
    split
    · simp
    · rename_i h
      have hc : (c : ℕ) - n < F.length := by
        have h0 : (c : ℕ) < n + (occ F).length := c.2
        simp only [occ, List.length_map] at h0 h
        omega
      have hmem := LMShape_getD_mem F _ hc
      have hv' : ∀ v ∈ (occ F).getD (c - n) [], v < n := by
        rw [LMShape_occ_getD]
        intro v hv0
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv0
        exact hv _ hmem l hl
      have hne' : (occ F).getD (c - n) [] ≠ [] := by
        rw [LMShape_occ_getD]
        simpa using hne _ hmem
      obtain ⟨v, hv1⟩ := List.exists_mem_of_ne_nil _ hne'
      refine ⟨⟨v, hv' v hv1⟩, ?_⟩
      simp only [clFin, List.mem_toFinset, List.mem_dedup, List.mem_filterMap]
      exact ⟨v, hv1, by simp [hv' v hv1]⟩
  · intro x; show 2 ≤ 2; exact le_rfl
  · intro x
    have hx : (x : ℕ) < n := x.2
    refine ⟨⟨x, by show (x : ℕ) < n + (occ F).length; omega⟩, ?_⟩
    show x ∈ (ordL n (occ F) _).toFinset
    simp [ordL, hx]
    exact Finset.mem_singleton.mpr (Fin.ext rfl)

theorem ordL_clause (n : ℕ) (F : List (List (ℕ × Bool))) (hv : ∀ cl ∈ F, ∀ l ∈ cl, l.1 < n)
    (hnd : ∀ cl ∈ F, (cl.map Prod.fst).Nodup) (c : ℕ) (h : n + c < n + (occ F).length) :
    (ordL n (occ F) ⟨n + c, h⟩).map Fin.val = (F.getD c []).map Prod.fst := by
  unfold ordL
  rw [dif_neg (by simp)]
  simp only [Nat.add_sub_cancel_left]
  rw [LMShape_occ_getD]
  apply LMShape_clFin_val
  · intro v hv0
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv0
    exact LMShape_getD_prop F (fun cl => ∀ l ∈ cl, l.1 < n) hv (by simp) c l hl
  · exact LMShape_getD_prop F (fun cl => (cl.map Prod.fst).Nodup) hnd (by simp) c

private theorem LMShape_cwidth (n : ℕ) (F : List (List (ℕ × Bool))) :
    ∀ c : Fin (n + (occ F).length),
      (lM n (occ F)).S.cwidth c = ((ordL n (occ F) c).length : ℝ) := by
  intro c
  unfold Shape.cwidth
  have hw : ∀ x, (lM n (occ F)).S.width x = 1 := by
    intro x
    show Real.logb 2 ((2 : ℕ) : ℝ) = 1
    simp
  simp only [hw, Finset.sum_const, nsmul_eq_mul, mul_one]
  show (((ordL n (occ F) c).toFinset.card : ℕ) : ℝ) = _
  rw [List.toFinset_card_of_nodup (ordL_nodup n (occ F) c)]

theorem lM_totalWidth (n : ℕ) (F : List (List (ℕ × Bool))) (hv : ∀ cl ∈ F, ∀ l ∈ cl, l.1 < n)
    (hnd : ∀ cl ∈ F, (cl.map Prod.fst).Nodup) :
    (lM n (occ F)).S.totalWidth = n + ((F.map List.length).sum : ℕ) := by
  have hcw := LMShape_cwidth n F
  have hlen : ∀ j : ℕ, (hj : n + j < n + (occ F).length) →
      (ordL n (occ F) ⟨n + j, hj⟩).length = (F.getD j []).length := by
    intro j hj
    have := congrArg List.length (ordL_clause n F hv hnd j hj)
    simpa using this
  show ∑ c : Fin (n + (occ F).length), (lM n (occ F)).S.cwidth c = _
  simp only [hcw]
  rw [Fin.sum_univ_add]
  have h1 : ∀ i : Fin n, ((ordL n (occ F) (Fin.castAdd _ i)).length : ℝ) = 1 := by
    intro i
    simp [ordL]
  have h2 : ∀ j : Fin (occ F).length, ((ordL n (occ F) (Fin.natAdd n j)).length : ℝ)
      = ((F.getD j []).length : ℝ) := by
    intro j
    have := hlen j (by omega)
    exact_mod_cast this
  simp only [h1, h2]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hl : (occ F).length = F.length := by simp [occ]
  have key : ∀ (G : List (List (ℕ × Bool))),
      ∑ j : Fin G.length, ((G.getD j []).length : ℝ) = ((G.map List.length).sum : ℕ) := by
    intro G
    rw [Fin.sum_univ_eq_sum_range (fun j => ((G.getD j []).length : ℝ))]
    induction G with
    | nil => simp
    | cons a t ih =>
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.map_cons, List.sum_cons]
      rw [ih]; push_cast; ring
  have key2 : ∑ j : Fin (occ F).length, ((F.getD j []).length : ℝ) = ((F.map List.length).sum : ℕ) := by
    rw [← key F]
    exact Fintype.sum_equiv (finCongr hl) _ _ (fun _ => rfl)
  rw [key2]

theorem lP_m (n : ℕ) (F : List (List (ℕ × Bool))) (hv : ∀ cl ∈ F, ∀ l ∈ cl, l.1 < n)
    (hnd : ∀ cl ∈ F, (cl.map Prod.fst).Nodup) :
    (lP n (occ F)).m = n + (F.map List.length).sum := by
  have h := lM_totalWidth n F hv hnd
  have hcw := LMShape_cwidth n F
  have : ((lP n (occ F)).m : ℝ) = (lM n (occ F)).S.totalWidth := by
    show ((pm (lM n (occ F)) : ℕ) : ℝ) = _
    unfold pm Shape.totalWidth
    push_cast
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hcw c]
    rfl
  rw [h] at this
  exact_mod_cast this

end RingCSP.Costs.Lin
