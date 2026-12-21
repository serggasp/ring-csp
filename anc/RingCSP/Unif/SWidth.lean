module

public import RingCSP.Unif.ShapeDefs

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform

private theorem SWidth_scope (S : Shape) (c : Fin S.m) :
    (sdata S).scope c = (scopeList S c).map Fin.val := by
  simp [SData.scope, sdata, List.getD_eq_getElem?_getD]

private theorem SWidth_d (S : Shape) (x : Fin S.n) : (sdata S).d x = S.dom x := by
  simp [SData.d, sdata, List.getD_eq_getElem?_getD]

private theorem SWidth_cProd (S : Shape) (c : Fin S.m) :
    cProd (sdata S) c = ∏ x ∈ S.scope c, S.dom x := by
  have h1 : ((scopeList S c).map (fun x => S.dom x)).prod = ∏ x ∈ S.scope c, S.dom x := by
    unfold scopeList
    rw [← Finset.prod_map_toList]
    exact ((Finset.sort_perm_toList _ _).map _).prod_eq
  rw [← h1, cProd, SWidth_scope, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp [SWidth_d]

private theorem SWidth_cProd_pos (S : Shape) (c : Fin S.m) : 0 < cProd (sdata S) c := by
  rw [SWidth_cProd]
  exact Finset.prod_pos (fun x _ => S.dom_pos x)

private theorem SWidth_m (S : Shape) : (sdata S).m = S.m := rfl

private theorem SWidth_foldr_le (l : List ℕ) : ∀ a ∈ l, a ≤ l.foldr max 1 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    intro a ha
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 ha with h | h
    · subst h; exact le_max_left _ _
    · exact le_trans (ih a h) (le_max_right _ _)

private theorem SWidth_foldr_mem (l : List ℕ) (hl : l ≠ []) (h1 : ∀ a ∈ l, 1 ≤ a) :
    l.foldr max 1 ∈ l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons b l ih =>
    simp only [List.foldr_cons]
    by_cases hl' : l = []
    · subst hl'
      simp only [List.foldr_nil, List.mem_singleton]
      exact max_eq_left (h1 b (by simp))
    · have := ih hl' (fun a ha => h1 a (List.mem_cons_of_mem _ ha))
      rcases le_total b (l.foldr max 1) with h | h
      · rw [max_eq_right h]; exact List.mem_cons_of_mem _ this
      · rw [max_eq_left h]; exact List.mem_cons_self

private theorem SWidth_prod_range (m : ℕ) (g : ℕ → ℝ) :
    ∏ x : Fin m, g x = ((List.range m).map g).prod := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc, List.range_succ, List.map_append, List.prod_append, ← ih]; simp

/-- **S03.** `2^{cwidth c} = cProd`. -/
theorem two_rpow_cwidth (S : Shape) (c : Fin S.m) :
    (2 : ℝ) ^ (S.cwidth c) = (cProd (sdata S) c : ℝ) := by
  rw [SWidth_cProd, Shape.cwidth, Real.rpow_sum_of_pos (by norm_num)]
  push_cast
  refine Finset.prod_congr rfl (fun x _ => ?_)
  rw [Shape.width, Real.rpow_logb (by norm_num) (by norm_num)]
  exact_mod_cast S.dom_pos x

/-- **S03.** `2^L = Dtot`. -/
theorem two_rpow_totalWidth (S : Shape) : (2 : ℝ) ^ S.totalWidth = (Dtot (sdata S) : ℝ) := by
  rw [Shape.totalWidth, Real.rpow_sum_of_pos (by norm_num)]
  simp_rw [two_rpow_cwidth]
  rw [Dtot, SWidth_m, Nat.cast_list_prod, List.map_map]
  exact SWidth_prod_range S.m (fun i => (cProd (sdata S) i : ℝ))

/-- **S03.** `2^B = Dmax` (at least one constraint). -/
theorem two_rpow_maxWidth (S : Shape) (hm : 0 < S.m) :
    (2 : ℝ) ^ S.maxWidth = (Dmax (sdata S) : ℝ) := by
  set l := (List.range S.m).map (cProd (sdata S)) with hl
  have hD : Dmax (sdata S) = l.foldr max 1 := rfl
  have hne : l ≠ [] := by simp [hl]; omega
  have hpos : ∀ a ∈ l, 1 ≤ a := by
    intro a ha
    simp only [hl, List.mem_map, List.mem_range] at ha
    obtain ⟨c, hc, rfl⟩ := ha
    exact SWidth_cProd_pos S ⟨c, hc⟩
  obtain ⟨c0, hc0, hc0e⟩ := by
    have := SWidth_foldr_mem l hne hpos
    simpa [hl] using this
  have hle : ∀ c : Fin S.m, S.cwidth c ≤ S.cwidth ⟨c0, hc0⟩ := by
    intro c
    rw [← Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2), two_rpow_cwidth,
      two_rpow_cwidth]
    have : cProd (sdata S) c ≤ cProd (sdata S) c0 := by
      rw [hc0e]
      exact SWidth_foldr_le l _ (by simp only [hl, List.mem_map, List.mem_range]; exact ⟨c, c.2, rfl⟩)
    exact_mod_cast this
  have : S.maxWidth = S.cwidth ⟨c0, hc0⟩ := by
    have : Nonempty (Fin S.m) := ⟨⟨0, hm⟩⟩
    exact le_antisymm (ciSup_le hle) (le_ciSup (Finite.bddAbove_range _) _)
  rw [this, two_rpow_cwidth, hD, ← hc0e]

end RingCSP.Unif
