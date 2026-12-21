module

public import RingCSP.Value.VDefs

@[expose] public section

namespace RingCSP.Value

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Unif RingCSP.Rcsp Groundwork

private theorem PrepSem_tabIdx_eq (I : VInst) (φ : ℕ → ℕ) (s : List ℕ) :
    (⟨0, I.dom, []⟩ : VInst).tabIdx φ s = I.tabIdx φ s := by
  induction s with
  | nil => rfl
  | cons x s ih => simp only [VInst.tabIdx, VInst.domOf, ih]

private theorem PrepSem_tabIdx_eff (I : VInst) (φ : ℕ → ℕ)
    (hφ : ∀ x < I.dom.length, φ x < domL I.dom x) (s : List ℕ)
    (hs : ∀ x ∈ s, x < I.dom.length) : I.tabIdx φ s = I.tabIdx φ (effScope I.dom s) := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    have hx := hφ x (hs x (by simp))
    have ih' := ih (fun y hy => hs y (by simp [hy]))
    simp only [effScope] at ih' ⊢
    have hd : I.domOf x = domL I.dom x := rfl
    by_cases h2 : 2 ≤ domL I.dom x
    · rw [List.filter_cons_of_pos (by simpa using h2)]
      simp only [VInst.tabIdx, ih']
    · rw [List.filter_cons_of_neg (by simpa using h2)]
      have h0 : φ x = 0 := by omega
      have h1 : I.domOf x = 1 := by omega
      simp only [VInst.tabIdx, h0, h1, ih']
      omega

private theorem PrepSem_split {α : Type} (p : α → Bool) (f : α → ℕ) (l : List α) :
    (l.map f).sum = ((l.filter p).map f).sum + ((l.filter fun a => !p a).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases hp : p a <;> simp [hp, ih] <;> omega

private theorem PrepSem_filter_zero {α : Type} (p q : α → Bool) (f : α → ℕ) (l : List α)
    (hz : ∀ a, q a = false → f a = 0) :
    ((l.filter p).map f).sum = ((l.filter fun a => p a && q a).map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    cases hp : p a <;> cases hq : q a <;> simp [hp, hq, ih, hz a]

private theorem PrepSem_min_sum (B : ℕ) (l : List ℕ) :
    min l.sum B ≤ (l.map fun a => min a B).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.map_cons]
    have := min_le_left (List.sum l) B
    have := min_le_right (List.sum l) B
    omega

private theorem PrepSem_sum_min_le (B : ℕ) (l : List ℕ) :
    (l.map fun a => min a B).sum ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.map_cons]
    have := min_le_left a B
    omega

private theorem PrepSem_cap (B : ℕ) (l : List ℕ) :
    B ≤ l.sum ↔ B ≤ (l.map fun a => min a B).sum := by
  constructor
  · intro h
    have := PrepSem_min_sum B l
    omega
  · intro h
    exact le_trans h (PrepSem_sum_min_le B l)

private theorem PrepSem_sum_min_lt (h : ℕ) (l : List ℕ)
    (hl : (l.map fun a => min a h).sum < h) : (l.map fun a => min a h).sum = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.map_cons] at hl ⊢
    have ha : min a h = a := by
      rcases le_total a h with hh | hh
      · exact min_eq_left hh
      · rw [min_eq_right hh] at hl; omega
    rw [ha, ih (by omega)]

private theorem PrepSem_getD_zero (t : List ℕ) (ht : t.any (· != 0) = false) (i : ℕ) :
    t.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : t[i]? with
  | none => rfl
  | some v =>
    have hv : v ∈ t := List.mem_of_getElem? hi
    simp only [List.any_eq_false] at ht
    have := ht v hv
    simpa using this

private theorem PrepSem_capT_getD (b : ℕ) (t : List ℕ) (i : ℕ) :
    (capT b t).getD i 0 = min (t.getD i 0) b := by
  simp only [capT, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases t[i]? <;> simp

/-- The cost of a constraint at `φ`, read on its effective scope. -/
private def PrepSem_f (I : VInst) (φ : ℕ → ℕ) (c : VCon) : ℕ :=
  c.2.getD (I.tabIdx φ (effScope I.dom c.1)) 0

private theorem PrepSem_total (I : VInst) (hI : I.WellFormed) (φ : ℕ → ℕ)
    (hφ : ∀ x < I.dom.length, φ x < domL I.dom x) :
    I.totalCost φ = ((toVT I).2.2.map (PrepSem_f I φ)).sum := by
  simp only [VInst.totalCost, toVT, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c hc
  simp only [Function.comp, VInst.costAt, PrepSem_f]
  rw [PrepSem_tabIdx_eff I φ hφ]
  intro x hx
  rw [hI.1]
  exact (hI.2.2 c hc).1 x hx

private theorem PrepSem_const (I : VInst) (φ : ℕ → ℕ) (c : VCon) (hc : isConst I.dom c = true) :
    PrepSem_f I φ c = c.2.getD 0 0 := by
  simp only [isConst, List.isEmpty_iff] at hc
  simp only [PrepSem_f, hc, VInst.tabIdx]

/-- `totalCost = κ₀ + rest`. -/
private theorem PrepSem_decomp (I : VInst) (hI : I.WellFormed) (φ : ℕ → ℕ)
    (hφ : ∀ x < I.dom.length, φ x < domL I.dom x) :
    I.totalCost φ = (((toVT I).2.2.filter (isConst I.dom)).map fun c => c.2.getD 0 0).sum +
      (((toVT I).2.2.filter fun c => !isConst I.dom c && c.2.any (· != 0)).map
        (PrepSem_f I φ)).sum := by
  rw [PrepSem_total I hI φ hφ, PrepSem_split (isConst I.dom)]
  congr 1
  · congr 1
    apply List.map_congr_left
    intro c hc
    exact PrepSem_const I φ c (List.mem_filter.1 hc).2
  · exact PrepSem_filter_zero _ _ _ _ fun c hc => PrepSem_getD_zero c.2 hc _

private theorem PrepSem_kap (h : ℕ) (I : VInst) :
    kapV h I.dom (toVT I).2.2 =
      (((((toVT I).2.2.filter (isConst I.dom)).map fun c => c.2.getD 0 0).map
        fun a => min a h).sum) := by
  simp only [kapV, List.map_map]
  rfl

private theorem PrepSem_costR (h' : ℕ) (I : VInst) (φ : ℕ → ℕ) :
    costR I.dom (remV h' I.dom (toVT I).2.2) φ =
      ((((toVT I).2.2.filter fun c => !isConst I.dom c && c.2.any (· != 0)).map
        (PrepSem_f I φ)).map fun a => min a h').sum := by
  simp only [costR, remV, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  simp only [Function.comp, costAtR, PrepSem_tabIdx_eq, PrepSem_capT_getD, PrepSem_f]

private theorem PrepSem_assign (I : VInst) (hI : I.WellFormed) (φ : ℕ → ℕ) :
    I.IsAssign φ ↔ ∀ x < I.dom.length, φ x < domL I.dom x := by
  rw [hI.1]
  rfl

/-- **V03.** Enough constant cost: yes. -/
theorem hasCost_of_kap (h : ℕ) (I : VInst) (hI : I.WellFormed)
    (hk : h ≤ kapV h I.dom (toVT I).2.2) : I.HasCost h := by
  have h0 : ∀ x < I.dom.length, (fun _ => 0 : ℕ → ℕ) x < domL I.dom x := by
    intro x hx
    simp only [domL, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some]
    exact hI.2.1 _ (List.getElem_mem hx)
  refine ⟨fun _ => 0, (PrepSem_assign I hI _).2 h0, ?_⟩
  rw [PrepSem_decomp I hI _ h0]
  rw [PrepSem_kap] at hk
  have := PrepSem_sum_min_le h
    ((((toVT I).2.2.filter (isConst I.dom)).map fun c => c.2.getD 0 0))
  omega

/-- **V03.** Otherwise the answer is read on the remaining constraints. -/
theorem hasCost_iff_costR (h : ℕ) (I : VInst) (hI : I.WellFormed)
    (hk : kapV h I.dom (toVT I).2.2 < h) :
    I.HasCost h ↔ ∃ φ : ℕ → ℕ, (∀ x < I.dom.length, φ x < domL I.dom x) ∧
      h - kapV h I.dom (toVT I).2.2 ≤
        costR I.dom (remV (h - kapV h I.dom (toVT I).2.2) I.dom (toVT I).2.2) φ := by
  have hκ := PrepSem_kap h I
  have hκ' := PrepSem_sum_min_lt h _ (hκ ▸ hk)
  rw [hκ'] at hκ
  unfold VInst.HasCost
  apply exists_congr
  intro φ
  rw [PrepSem_assign I hI φ]
  constructor
  · rintro ⟨hφ, hc⟩
    refine ⟨hφ, ?_⟩
    rw [PrepSem_decomp I hI φ hφ, ← hκ] at hc
    rw [PrepSem_costR, ← PrepSem_cap]
    omega
  · rintro ⟨hφ, hc⟩
    refine ⟨hφ, ?_⟩
    rw [PrepSem_decomp I hI φ hφ, ← hκ]
    rw [PrepSem_costR, ← PrepSem_cap] at hc
    omega

end RingCSP.Value
