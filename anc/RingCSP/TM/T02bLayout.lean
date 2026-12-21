module

public import RingCSP.TM.SimDefs

@[expose] public section

namespace RingCSP.TM

open Cslib.Turing (BiTape StackTape)

variable (tm : Turing.FinTM2)

/-! ## The stacks of `initList` and `haltList` -/

theorem initList_stk_self (s : List (tm.Γ tm.k₀)) : (Turing.initList tm s).stk tm.k₀ = s := by
  simp [Turing.initList]

theorem initList_stk_of_ne (s : List (tm.Γ tm.k₀)) {k : tm.K} (hk : k ≠ tm.k₀) :
    (Turing.initList tm s).stk k = [] := by
  simp [Turing.initList, hk]

theorem haltList_stk_self (l : List (tm.Γ tm.k₁)) : (Turing.haltList tm l).stk tm.k₁ = l := by
  simp [Turing.haltList]

theorem haltList_stk_of_ne (l : List (tm.Γ tm.k₁)) {k : tm.K} (hk : k ≠ tm.k₁) :
    (Turing.haltList tm l).stk k = [] := by
  simp [Turing.haltList, hk]

/-! ## `layout` -/

@[simp] theorem layout_length (R : ℕ) (stk : ∀ k, List (tm.Γ k)) :
    (layout tm R stk).length = R := by
  simp [layout]

theorem layout_getElem (R : ℕ) (stk : ∀ k, List (tm.Γ k)) (j : ℕ) (hj : j < R) :
    (layout tm R stk)[j]'(by simpa using hj) = fun k => (stk k)[j]? := by
  simp [layout]

/-- Growing the region appends empty cells. -/
theorem layout_add (R m : ℕ) (stk : ∀ k, List (tm.Γ k)) (h : Fits tm R stk) :
    layout tm (R + m) stk = layout tm R stk ++ List.replicate m (emptyCell tm) := by
  unfold layout
  rw [List.range_add, List.map_append]
  congr 1
  rw [List.eq_replicate_iff]
  refine ⟨by simp, ?_⟩
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨i, _, rfl⟩ := hx
  funext k
  have hk := h k
  simp only [emptyCell]
  exact List.getElem?_eq_none (by omega)

@[simp] theorem simCells_length (R : ℕ) (stk : ∀ k, List (tm.Γ k)) :
    (simCells tm R stk).length = R + 1 := by
  simp [simCells, layout]

/-- The cell under the head of `simTape` (position 0) when the region is nonempty: its tracks
are the tops of the stacks. -/
theorem simTape_head_of_pos (R : ℕ) (stk : ∀ k, List (tm.Γ k)) (hR : 0 < R) :
    (simTape tm R stk).head = some (.cell fun k => (stk k).head?) := by
  simp [simTape, tapeAt, simCells, layout, hR, List.getD_eq_getElem?_getD]
  funext k
  simp [List.head?_eq_getElem?]

/-- With an empty region the head of `simTape` reads a blank. -/
theorem simTape_head_zero (stk : ∀ k, List (tm.Γ k)) : (simTape tm 0 stk).head = none := by
  simp [simTape, tapeAt, simCells, layout]

/-- The input conversion writes exactly the layout of `initList`. -/
theorem layout_initList (s : List (tm.Γ tm.k₀)) :
    layout tm s.length (Turing.initList tm s).stk = s.map (inCell tm) := by
  apply List.ext_getElem
  · simp [layout]
  · intro j h1 h2
    rw [layout_getElem tm _ _ j (by simpa using h2)]
    simp only [List.getElem_map]
    funext k
    by_cases hk : k = tm.k₀
    · subst hk
      rw [initList_stk_self]
      simp [inCell, Function.update_self]
    · rw [initList_stk_of_ne tm _ hk]
      simp [inCell, emptyCell, Function.update_of_ne hk]

/-- The output sweep turns the layout of `haltList l` into `l` followed by blanks. -/
theorem layout_haltList_map_outCell (l : List (tm.Γ tm.k₁)) (R : ℕ) (h : l.length ≤ R) :
    (layout tm R (Turing.haltList tm l).stk).map (outCell tm) =
      l.map (fun g => some (Sym.out g)) ++ List.replicate (R - l.length) none := by
  apply List.ext_getElem?
  intro n
  rw [List.getElem?_map]
  by_cases hRn : n < R
  · rw [List.getElem?_eq_getElem (by rw [layout_length]; exact hRn), layout_getElem tm R _ n hRn]
    by_cases hn : n < l.length
    · rw [List.getElem?_append_left (by rw [List.length_map]; exact hn), List.getElem?_map,
        List.getElem?_eq_getElem hn]
      simp [outCell, haltList_stk_self]
    · rw [List.getElem?_append_right (by rw [List.length_map]; omega), List.getElem?_replicate]
      simp [outCell, haltList_stk_self, List.getElem?_eq_none (Nat.le_of_not_lt hn)]
      omega
  · rw [List.getElem?_eq_none (by rw [layout_length]; omega)]
    rw [List.getElem?_append_right (by rw [List.length_map]; omega), List.getElem?_replicate]
    simp
    omega

/-! ## `Fits` -/

theorem Fits.mono {R R' : ℕ} {stk : ∀ k, List (tm.Γ k)} (h : Fits tm R stk) (hR : R ≤ R') :
    Fits tm R' stk := by
  intro k
  exact le_trans (h k) hR

theorem fits_initList (s : List (tm.Γ tm.k₀)) : Fits tm s.length (Turing.initList tm s).stk := by
  intro k
  by_cases hk : k = tm.k₀
  · subst hk
    rw [initList_stk_self]
  · rw [initList_stk_of_ne tm _ hk]
    simp

theorem Fits.haltList_length {l : List (tm.Γ tm.k₁)} {R : ℕ}
    (h : Fits tm R (Turing.haltList tm l).stk) : l.length ≤ R := by
  have := h tm.k₁
  rwa [haltList_stk_self] at this

/-- After `push k a` the stacks fit in a region that grew by at most one cell. -/
theorem Fits.push {R : ℕ} {stk : ∀ k, List (tm.Γ k)} (h : Fits tm R stk) (k : tm.K)
    (a : tm.Γ k) :
    Fits tm (max R ((stk k).length + 1)) (Function.update stk k (a :: stk k)) := by
  intro k'
  by_cases hk : k' = k
  · subst hk
    rw [Function.update_self]
    exact le_trans (le_max_right _ _) (le_refl _) |>.trans' (by simp)
  · rw [Function.update_of_ne hk]
    exact le_trans (h k') (le_max_left _ _)

theorem Fits.pop {R : ℕ} {stk : ∀ k, List (tm.Γ k)} (h : Fits tm R stk) (k : tm.K) :
    Fits tm R (Function.update stk k (stk k).tail) := by
  intro k'
  by_cases hk : k' = k
  · subst hk
    rw [Function.update_self, List.length_tail]
    have := h k'
    omega
  · rw [Function.update_of_ne hk]
    exact h k'

/-- With `Fits`, an empty region means all stacks are empty, so every top is `none`. -/
theorem Fits.head?_eq_none {stk : ∀ k, List (tm.Γ k)} (h : Fits tm 0 stk) (k : tm.K) :
    (stk k).head? = none := by
  have h0 : (stk k).length = 0 := by
    have := h k
    omega
  simp [List.eq_nil_of_length_eq_zero h0]

/-! ## Cells of the layout after push and pop -/

/-- The cells after `push k a`: track `k` is shifted right by one (the new top `a` at position
0), the other tracks are unchanged. Stated for every position `j` of the new region. -/
theorem layout_push_getElem {R : ℕ} {stk : ∀ k, List (tm.Γ k)} (k : tm.K) (a : tm.Γ k)
    (j : ℕ) (hj : j < max R ((stk k).length + 1)) :
    (layout tm (max R ((stk k).length + 1)) (Function.update stk k (a :: stk k)))[j]'
        (by simpa using hj) =
      Function.update (fun k' => (stk k')[j]?) k ((a :: stk k)[j]?) := by
  rw [layout_getElem tm _ _ j hj]
  funext k'
  by_cases hk : k' = k
  · subst hk
    simp
  · simp [Function.update_of_ne hk]

/-- The cells after `pop k`: track `k` is shifted left by one, the other tracks are unchanged. -/
theorem layout_pop_getElem {R : ℕ} {stk : ∀ k, List (tm.Γ k)} (k : tm.K) (j : ℕ) (hj : j < R) :
    (layout tm R (Function.update stk k (stk k).tail))[j]'(by simpa using hj) =
      Function.update (fun k' => (stk k')[j]?) k ((stk k)[j + 1]?) := by
  rw [layout_getElem tm _ _ j hj]
  funext k'
  by_cases hk : k' = k
  · subst hk
    simp
  · simp [Function.update_of_ne hk]

end RingCSP.TM
