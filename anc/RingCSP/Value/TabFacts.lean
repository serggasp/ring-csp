module

public import RingCSP.Value.SdV

@[expose] public section

namespace RingCSP.Value

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Unif RingCSP.Rcsp Groundwork

private theorem TabFacts_domL_pos {dom : List ℕ} (hdom : ∀ k ∈ dom, 1 ≤ k) (x : ℕ) :
    1 ≤ domL dom x := by
  unfold domL
  rcases lt_or_ge x dom.length with hx | hx
  · rw [List.getD_eq_getElem _ _ hx]
    exact hdom _ (List.getElem_mem hx)
  · rw [List.getD_eq_default _ _ hx]

private theorem TabFacts_mem_R (dom : List ℕ) (C : List VCon) (h' : ℕ) (k : ℕ)
    (hk : k < (remV h' dom C).length) :
    ∃ s0 t, (s0, t) ∈ C ∧ isConst dom (s0, t) = false ∧ t.any (· != 0) = true ∧
      (remV h' dom C)[k] = (effScope dom s0, capT h' t) := by
  unfold remV at hk ⊢
  rw [List.getElem_map]
  have hk' : k < (C.filter fun c => !isConst dom c && c.2.any (· != 0)).length := by
    simpa using hk
  have hm := List.getElem_mem hk'
  rw [List.mem_filter] at hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm
  exact ⟨_, _, hm.1, hm.2.1, hm.2.2, rfl⟩

private theorem TabFacts_getD_le (l : List ℕ) (b j : ℕ) (hl : ∀ v ∈ l, v ≤ b) :
    l.getD j 0 ≤ b := by
  rcases lt_or_ge j l.length with hj | hj
  · rw [List.getD_eq_getElem _ _ hj]
    exact hl _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ hj]
    exact Nat.zero_le _

private theorem TabFacts_prod_effScope {dom : List ℕ} (hdom : ∀ k ∈ dom, 1 ≤ k) :
    ∀ s0 : List ℕ, prodDom dom (effScope dom s0) = prodDom dom s0
  | [] => rfl
  | x :: s0 => by
    have ih := TabFacts_prod_effScope hdom s0
    unfold prodDom effScope at ih ⊢
    rw [List.filter_cons]
    by_cases hx : 2 ≤ domL dom x
    · simp [hx, ih]
    · have h1 := TabFacts_domL_pos hdom x
      have : domL dom x = 1 := by omega
      simp [ih, this]

private theorem TabFacts_le_tabLenMax :
    ∀ (R : List VCon) (p : VCon), p ∈ R → p.2.length ≤ tabLenMax R
  | [], _, hp => by simp at hp
  | q :: R, p, hp => by
    unfold tabLenMax
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · exact le_max_left _ _
    · exact le_trans (TabFacts_le_tabLenMax R p hp) (le_max_right _ _)

private theorem TabFacts_kvars_sorted (dom : List ℕ) (R : List VCon) :
    (kvars dom R).Pairwise (· < ·) := by
  unfold kvars
  exact (List.pairwise_lt_range).filter _

private theorem TabFacts_vS_dom {dom : List ℕ} (hdom : ∀ k ∈ dom, 1 ≤ k) (R : List VCon)
    (x : Fin (vS dom R).n) :
    (vS dom R).dom x = domL dom ((kvars dom R).getD x.val 0) := by
  have hx : x.val < (kvars dom R).length := x.isLt
  show max 1 (SData.d (sdV dom R) x.val) = _
  unfold SData.d sdV
  simp only
  rw [List.getD_eq_getElem _ _ (by simpa using hx), List.getD_eq_getElem _ _ hx,
    List.getElem_map]
  exact max_eq_right (TabFacts_domL_pos hdom _)

private theorem TabFacts_mem_scope (dom : List ℕ) (R : List VCon) (c : Fin (vS dom R).m)
    (hc : c.val < R.length) (x : Fin (vS dom R).n) (hx : x ∈ (vS dom R).scope c) :
    (kvars dom R).getD x.val 0 ∈ (R[c.val]'hc).1 := by
  change x ∈ ((List.finRange (sdV dom R).n).filter
    fun x => ((sdV dom R).scope c).contains x.val).toFinset at hx
  replace hx := (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
  change ((R.map fun c => (List.range (kvars dom R).length).filter
    fun i => c.1.contains ((kvars dom R).getD i 0)).getD c.val []).contains x.val = true at hx
  rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map] at hx
  simp only [List.contains_iff_mem, List.mem_filter, List.mem_range] at hx
  simpa using hx.2

private theorem TabFacts_card {dom : List ℕ} (hdom : ∀ k ∈ dom, 1 ≤ k) (R : List VCon)
    (c : Fin (vS dom R).m) (hc : c.val < R.length) (s : List ℕ) (hs : (R[c.val]'hc).1 = s)
    (hsnd : s.Nodup) :
    Fintype.card ((vS dom R).Assign ((vS dom R).scope c)) ≤ prodDom dom s := by
  let g : Fin (vS dom R).n → ℕ := fun x => (kvars dom R).getD x.val 0
  have hginj : Set.InjOn g ((vS dom R).scope c : Set (Fin (vS dom R).n)) := by
    intro a _ b _ hab
    have ha : a.val < (kvars dom R).length := a.isLt
    have hb : b.val < (kvars dom R).length := b.isLt
    simp only [g, List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at hab
    have hXnd : (kvars dom R).Nodup := (TabFacts_kvars_sorted dom R).imp (fun h => ne_of_lt h)
    exact Fin.ext ((List.Nodup.getElem_inj_iff hXnd).mp hab)
  have hsub : ((vS dom R).scope c).image g ⊆ s.toFinset := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have := TabFacts_mem_scope dom R c hc x hx
    rw [hs] at this
    exact List.mem_toFinset.mpr this
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Finset.prod_coe_sort ((vS dom R).scope c) (fun x => (vS dom R).dom x)]
  calc ∏ x ∈ (vS dom R).scope c, (vS dom R).dom x
      = ∏ x ∈ (vS dom R).scope c, domL dom (g x) :=
        Finset.prod_congr rfl (fun x _ => TabFacts_vS_dom hdom R x)
    _ = ∏ y ∈ ((vS dom R).scope c).image g, domL dom y := (Finset.prod_image hginj).symm
    _ ≤ ∏ y ∈ s.toFinset, domL dom y :=
        Finset.prod_le_prod_of_subset_of_one_le hsub (fun y _ _ => TabFacts_domL_pos hdom y)
    _ = prodDom dom s := List.prod_toFinset _ hsnd

private theorem TabFacts_digits {dom : List ℕ} (hdom : ∀ k ∈ dom, 1 ≤ k) :
    ∀ s : List ℕ, s.Nodup → ∀ i < prodDom dom s, ∃ v : ℕ → ℕ, (∀ x, v x < domL dom x) ∧
      s.foldr (fun x acc => v x + domL dom x * acc) 0 = i
  | [], _, i, hi => by
    refine ⟨fun _ => 0, fun x => TabFacts_domL_pos hdom x, ?_⟩
    simp [prodDom] at hi
    simp [hi]
  | x :: s, hnd, i, hi => by
    rw [List.nodup_cons] at hnd
    have hd := TabFacts_domL_pos hdom x
    have hi' : i / domL dom x < prodDom dom s := by
      unfold prodDom at hi ⊢
      simp only [List.map_cons, List.prod_cons] at hi
      exact Nat.div_lt_of_lt_mul hi
    obtain ⟨v, hv, hvi⟩ := TabFacts_digits hdom s hnd.2 _ hi'
    refine ⟨Function.update v x (i % domL dom x), ?_, ?_⟩
    · intro z
      by_cases hz : z = x
      · subst hz; simp only [Function.update_self]; exact Nat.mod_lt _ (by omega)
      · rw [Function.update_of_ne hz]; exact hv z
    · simp only [List.foldr_cons, Function.update_self]
      have : s.foldr (fun z acc => Function.update v x (i % domL dom x) z + domL dom z * acc) 0 =
          s.foldr (fun z acc => v z + domL dom z * acc) 0 := by
        clear hvi hi' hi
        induction s with
        | nil => rfl
        | cons a s ih =>
          have ha : a ≠ x := fun h => hnd.1 (h ▸ List.mem_cons_self)
          simp only [List.foldr_cons, Function.update_of_ne ha]
          rw [ih ⟨fun h => hnd.1 (List.mem_cons_of_mem _ h), (List.nodup_cons.mp hnd.2).2⟩]
      rw [this, hvi]
      exact Nat.mod_add_div i (domL dom x)

private theorem TabFacts_foldr_congr (d f g : ℕ → ℕ) :
    ∀ s : List ℕ, (∀ x ∈ s, f x = g x) →
      s.foldr (fun x acc => f x + d x * acc) 0 = s.foldr (fun x acc => g x + d x * acc) 0
  | [], _ => rfl
  | x :: s, h => by
    simp only [List.foldr_cons]
    rw [h x List.mem_cons_self, TabFacts_foldr_congr d f g s
      (fun z hz => h z (List.mem_cons_of_mem _ hz))]

private theorem TabFacts_sorted_idx :
    ∀ L : List ℕ, L.Pairwise (· < ·) → ∀ x ∈ L,
      ∃ h : L.countP (· < x) < L.length, L[L.countP (· < x)] = x
  | [], _, x, hx => by simp at hx
  | a :: L, hL, x, hx => by
    rw [List.pairwise_cons] at hL
    rcases List.mem_cons.mp hx with hxa | hx
    · subst hxa
      have h0 : (x :: L).countP (· < x) = 0 := by
        rw [List.countP_eq_zero]
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · simp
        · have := hL.1 b hb; simp; omega
      refine ⟨by rw [h0]; simp, ?_⟩
      simp only [h0, List.getElem_cons_zero]
    · have hax : a < x := hL.1 x hx
      obtain ⟨h1, h2⟩ := TabFacts_sorted_idx L hL.2 x hx
      have h0 : (a :: L).countP (· < x) = L.countP (· < x) + 1 := by
        rw [List.countP_cons]; simp [hax]
      refine ⟨by rw [h0, List.length_cons]; exact Nat.succ_lt_succ h1, ?_⟩
      simp only [h0, List.getElem_cons_succ]
      exact h2

private theorem TabFacts_scopeList (dom : List ℕ) (C : List VCon) (h' : ℕ) (hwf : VWF dom C)
    (hR : remV h' dom C ≠ []) (c : Fin (vS dom (remV h' dom C)).m)
    (hc : c.val < (remV h' dom C).length) :
    (scopeList (vS dom (remV h' dom C)) c).map (fun z => (kvars dom (remV h' dom C)).getD z.val 0)
      = (kvars dom (remV h' dom C)).filter
          fun x => ((remV h' dom C)[c.val]'hc).1.contains x := by
  have h1 := congrArg (fun sd : SData => sd.sc.getD c.val [])
    (sdata_shapeOfSD _ (sdV_valid dom C h' hwf hR))
  have hm : c.val < (vS dom (remV h' dom C)).m := c.isLt
  unfold sdata at h1
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hm), List.getElem_ofFn] at h1
  change _ = ((remV h' dom C).map fun c => (List.range (kvars dom (remV h' dom C)).length).filter
    fun i => c.1.contains ((kvars dom (remV h' dom C)).getD i 0)).getD c.val [] at h1
  rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map] at h1
  have h2 : (scopeList (vS dom (remV h' dom C)) c).map
      (fun z => (kvars dom (remV h' dom C)).getD z.val 0) =
      ((scopeList (vS dom (remV h' dom C)) c).map Fin.val).map
        (fun i => (kvars dom (remV h' dom C)).getD i 0) := by
    rw [List.map_map]; rfl
  rw [h2]
  erw [h1]
  rw [show (List.range (kvars dom (remV h' dom C)).length).filter
      (fun i => ((remV h' dom C)[c.val]'hc).1.contains ((kvars dom (remV h' dom C)).getD i 0)) =
      (List.range (kvars dom (remV h' dom C)).length).filter
      ((fun x => ((remV h' dom C)[c.val]'hc).1.contains x) ∘
        (fun i => (kvars dom (remV h' dom C)).getD i 0)) from rfl, ← List.filter_map]
  congr 1
  apply List.ext_getElem (by simp)
  intro n h3 h4
  simp only [List.getElem_map, List.getElem_range]
  exact List.getD_eq_getElem _ _ h4

/-- **V05.** Every entry is capped at `h'`. -/
theorem costF_le (S : Shape) (dom : List ℕ) (C : List VCon) (h' : ℕ) (c : Fin S.m)
    (y : S.Assign (S.scope c)) : costF S dom (remV h' dom C) c y ≤ h' := by
  unfold costF costQ
  apply TabFacts_getD_le
  intro v hv
  rcases lt_or_ge c.val (remV h' dom C).length with hk | hk
  · rw [List.getD_eq_getElem _ _ hk] at hv
    obtain ⟨s0, t, -, -, -, he⟩ := TabFacts_mem_R dom C h' _ hk
    rw [he] at hv
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hv
    exact min_le_right _ _
  · rw [List.getD_eq_default _ _ hk] at hv
    simp at hv

/-- **V05.** A scope of `S'` has at most `tabLenMax R` assignments. -/
theorem card_assign_le (dom : List ℕ) (C : List VCon) (h' : ℕ) (hwf : VWF dom C)
    (hR : remV h' dom C ≠ []) (c : Fin (vS dom (remV h' dom C)).m) :
    Fintype.card ((vS dom (remV h' dom C)).Assign ((vS dom (remV h' dom C)).scope c)) ≤
      tabLenMax (remV h' dom C) := by
  have hc : c.val < (remV h' dom C).length := c.isLt
  obtain ⟨s0, t, hmem, -, -, hRc⟩ := TabFacts_mem_R dom C h' c.val hc
  obtain ⟨hdom, hC⟩ := hwf
  obtain ⟨-, hnd, htl⟩ := hC _ hmem
  calc _ ≤ prodDom dom (effScope dom s0) :=
        TabFacts_card hdom _ c hc _ (by rw [hRc]) (hnd.filter _)
    _ = t.length := by rw [TabFacts_prod_effScope hdom, htl]
    _ = ((remV h' dom C)[c.val]).2.length := by rw [hRc]; simp [capT]
    _ ≤ tabLenMax (remV h' dom C) := TabFacts_le_tabLenMax _ _ (List.getElem_mem hc)

/-- **V05.** Every remaining constraint has an assignment of cost `≥ 1`. -/
theorem costF_pos (dom : List ℕ) (C : List VCon) (h' : ℕ) (hwf : VWF dom C)
    (hR : remV h' dom C ≠ []) (hh' : 1 ≤ h') (c : Fin (vS dom (remV h' dom C)).m) :
    ∃ y, 1 ≤ costF (vS dom (remV h' dom C)) dom (remV h' dom C) c y := by
  have hc : c.val < (remV h' dom C).length := c.isLt
  obtain ⟨s0, t, hmem, -, hany, hRc⟩ := TabFacts_mem_R dom C h' c.val hc
  have hwf' := hwf
  obtain ⟨hdom, hC⟩ := hwf'
  obtain ⟨hlt, hnd, htl⟩ := hC _ hmem
  have hsnd : (effScope dom s0).Nodup := hnd.filter _
  obtain ⟨i, hi, hti⟩ : ∃ i, ∃ hi : i < t.length, t[i] ≠ 0 := by
    rw [List.any_eq_true] at hany
    obtain ⟨w, hw, hw0⟩ := hany
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    exact ⟨i, hi, by simpa using hw0⟩
  have hi' : i < prodDom dom (effScope dom s0) := by
    rw [TabFacts_prod_effScope hdom]; exact htl ▸ hi
  obtain ⟨v, hv, hvi⟩ := TabFacts_digits hdom _ hsnd i hi'
  have hL := TabFacts_scopeList dom C h' hwf hR c hc
  rw [show ((remV h' dom C)[c.val]'hc).1 = effScope dom s0 by rw [hRc]] at hL
  set X := kvars dom (remV h' dom C) with hX
  set L := (scopeList (vS dom (remV h' dom C)) c).map (fun z => X.getD z.val 0) with hLdef
  have hLs : L.Pairwise (· < ·) := by
    rw [hL]; exact (TabFacts_kvars_sorted _ _).filter _
  have hperm : L.Perm (effScope dom s0) := by
    rw [List.perm_ext_iff_of_nodup (hLs.imp (fun h => ne_of_lt h)) hsnd]
    intro a
    rw [hL, List.mem_filter]
    constructor
    · intro ha; simpa using ha.2
    · intro ha
      refine ⟨?_, by simpa using ha⟩
      rw [hX]
      unfold kvars
      rw [List.mem_filter, List.mem_range]
      refine ⟨hlt a (List.mem_of_mem_filter ha), ?_⟩
      rw [List.any_eq_true]
      exact ⟨_, List.getElem_mem hc, by rw [hRc]; simpa using ha⟩
  let y : (vS dom (remV h' dom C)).Assign ((vS dom (remV h' dom C)).scope c) :=
    fun z => ⟨v (X.getD z.1.val 0), by rw [TabFacts_vS_dom hdom]; exact hv _⟩
  refine ⟨y, ?_⟩
  have hkey : ∀ x ∈ effScope dom s0,
      (ysOf (vS dom (remV h' dom C)) c y).getD ((effScope dom s0).countP (· < x)) 0 = v x := by
    intro x hx
    rw [← hperm.countP_eq]
    obtain ⟨hk, hLk⟩ := TabFacts_sorted_idx L hLs x (hperm.mem_iff.mpr hx)
    have hk' : L.countP (· < x) < (ysOf (vS dom (remV h' dom C)) c y).length := by
      simpa [ysOf, hLdef] using hk
    rw [List.getD_eq_getElem _ _ hk']
    simp only [ysOf, List.getElem_map]
    show v (X.getD _ 0) = v x
    conv_rhs => rw [← hLk]
    congr 1
    simp only [hLdef, List.getElem_map]
    congr 2
    simp
  unfold costF costQ
  simp only
  rw [List.getD_eq_getElem _ _ hc, hRc]
  unfold idxQ
  simp only
  rw [TabFacts_foldr_congr _ _ v _ hkey, hvi]
  unfold capT
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  have := Nat.one_le_iff_ne_zero.mpr hti
  exact le_min this hh'

end RingCSP.Value
