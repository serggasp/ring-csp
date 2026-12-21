module

public import RingCSP.Value.SdV

@[expose] public section

namespace RingCSP.Value

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Unif RingCSP.Rcsp Groundwork

private theorem Transfer_kvars_sorted (dom : List ℕ) (R : List VCon) :
    (kvars dom R).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

private theorem Transfer_kvars_lt (dom : List ℕ) (R : List VCon) {x : ℕ}
    (hx : x ∈ kvars dom R) : x < dom.length := by
  simp only [kvars, List.mem_filter, List.mem_range] at hx
  exact hx.1

private theorem Transfer_mem_kvars (dom : List ℕ) (R : List VCon) {x : ℕ} {c : VCon}
    (hc : c ∈ R) (hxc : x ∈ c.1) (hx : x < dom.length) : x ∈ kvars dom R := by
  simp only [kvars, List.mem_filter, List.mem_range, List.any_eq_true]
  exact ⟨hx, c, hc, by simpa using hxc⟩

private theorem Transfer_remV_mem (dom : List ℕ) (C : List VCon) (h' : ℕ) (hwf : VWF dom C)
    {c : VCon} (hc : c ∈ remV h' dom C) : c.1.Nodup ∧ ∀ x ∈ c.1, x < dom.length := by
  simp only [remV, List.mem_map, List.mem_filter] at hc
  obtain ⟨c0, ⟨hc0, _⟩, rfl⟩ := hc
  obtain ⟨h1, h2, _⟩ := hwf.2 c0 hc0
  exact ⟨h2.filter _, fun x hx => h1 x (List.mem_of_mem_filter hx)⟩

private theorem Transfer_getD_countP (σ : List ℕ) (hσ : σ.Pairwise (· < ·)) {x : ℕ}
    (hx : x ∈ σ) : σ.getD (σ.countP (· < x)) 0 = x := by
  induction σ with
  | nil => simp at hx
  | cons a t ih =>
    rw [List.pairwise_cons] at hσ
    rcases List.mem_cons.1 hx with rfl | hx
    · have : t.countP (· < x) = 0 :=
        List.countP_eq_zero.2 (fun y hy => by have := hσ.1 y hy; simp; omega)
      simp [this]
    · have hax : a < x := hσ.1 x hx
      have := ih hσ.2 hx
      simp only [List.countP_cons, decide_eq_true hax, ite_true, List.getD_cons_succ]
      exact this

private theorem Transfer_idxQ (dom s ys : List ℕ) (ψ : ℕ → ℕ)
    (h : ∀ x ∈ s, ys.getD (s.countP (· < x)) 0 = ψ x) :
    idxQ dom s ys = (⟨0, dom, []⟩ : VInst).tabIdx ψ s := by
  unfold idxQ
  suffices ∀ t : List ℕ, (∀ x ∈ t, x ∈ s) →
      t.foldr (fun x acc => ys.getD (s.countP (· < x)) 0 + domL dom x * acc) 0 =
        (⟨0, dom, []⟩ : VInst).tabIdx ψ t from this s (fun _ hx => hx)
  intro t ht
  induction t with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldr_cons, VInst.tabIdx]
    rw [ih (fun x hx => ht x (List.mem_cons_of_mem _ hx)), h a (ht a List.mem_cons_self)]
    rfl

private theorem Transfer_tabIdx_congr (dom : List ℕ) (φ ψ : ℕ → ℕ) (s : List ℕ)
    (h : ∀ x ∈ s, φ x = ψ x) :
    (⟨0, dom, []⟩ : VInst).tabIdx φ s = (⟨0, dom, []⟩ : VInst).tabIdx ψ s := by
  induction s with
  | nil => rfl
  | cons a t ih =>
    simp only [VInst.tabIdx]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- The assignment of the original variables read off a full assignment of the reduced shape. -/
private def Transfer_psi (dom : List ℕ) (R : List VCon) (φ' : (vS dom R).FullAssign) (x : ℕ) :
    ℕ :=
  if h : (kvars dom R).idxOf x < (vS dom R).n then (φ' ⟨_, h⟩).val else 0

private theorem Transfer_n (dom : List ℕ) (R : List VCon) :
    (vS dom R).n = (kvars dom R).length := rfl

private theorem Transfer_m (dom : List ℕ) (R : List VCon) :
    (vS dom R).m = R.length := rfl

private theorem Transfer_psi_get (dom : List ℕ) (R : List VCon) (φ' : (vS dom R).FullAssign)
    (i : Fin (vS dom R).n) :
    Transfer_psi dom R φ' ((kvars dom R).getD i.val 0) = (φ' i).val := by
  have hi : i.val < (kvars dom R).length := i.2
  have hnd : (kvars dom R).Nodup := (Transfer_kvars_sorted dom R).imp (fun h => Nat.ne_of_lt h)
  have hidx : (kvars dom R).idxOf ((kvars dom R).getD i.val 0) = i.val := by
    rw [List.getD_eq_getElem _ _ hi]
    exact List.Nodup.idxOf_getElem hnd _ hi
  unfold Transfer_psi
  rw [dite_eq_left_of_eq_true (eq_true (by rw [hidx]; exact i.2))]
  generalize_proofs h
  have : (⟨_, h⟩ : Fin (vS dom R).n) = i := Fin.ext hidx
  rw [this]

private theorem Transfer_mem_scope (dom : List ℕ) (R : List VCon) (c : Fin (vS dom R).m)
    (i : Fin (vS dom R).n) :
    i ∈ (vS dom R).scope c ↔ (kvars dom R).getD i.val 0 ∈ (R[c.val]'c.2).1 := by
  have hc : c.val < R.length := c.2
  have hi : i.val < (kvars dom R).length := i.2
  have key : ∀ (n : ℕ) (j : Fin n) (p : Fin n → Bool),
      j ∈ ((List.finRange n).filter p).toFinset ↔ p j = true := by
    intro n j p; simp
  refine (key (sdV dom R).n i (fun x => ((sdV dom R).scope c.val).contains x.val)).trans ?_
  simp [SData.scope, sdV, List.getD_eq_getElem?_getD, hc, hi]
  exact Iff.rfl

private theorem Transfer_costF (dom : List ℕ) (C : List VCon) (h' : ℕ) (hwf : VWF dom C)
    (φ' : (vS dom (remV h' dom C)).FullAssign) (c : Fin (vS dom (remV h' dom C)).m) :
    costF (vS dom (remV h' dom C)) dom (remV h' dom C) c (fun x => φ' x) =
      costAtR dom ((remV h' dom C)[c.val]'c.2) (Transfer_psi dom (remV h' dom C) φ') := by
  have hc : c.val < (remV h' dom C).length := c.2
  have hcm : (remV h' dom C)[c.val] ∈ remV h' dom C := List.getElem_mem hc
  obtain ⟨hnd, hlt⟩ := Transfer_remV_mem dom C h' hwf hcm
  generalize remV h' dom C = R at *
  set s := (R[c.val]).1 with hs
  set X := kvars dom R with hXdef
  set sl := scopeList (vS dom R) c with hsldef
  have hsX : ∀ x ∈ s, x ∈ X := fun x hx => Transfer_mem_kvars dom R hcm hx (hlt x hx)
  have hsl : sl.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  have hmsl : ∀ i, i ∈ sl ↔ X.getD i.val 0 ∈ s := fun i =>
    (Finset.mem_sort _).trans (Transfer_mem_scope dom R c i)
  set σ := sl.map (fun i => X.getD i.val 0) with hσdef
  have hX := Transfer_kvars_sorted dom R
  have hσ : σ.Pairwise (· < ·) := by
    refine List.Pairwise.map _ (fun a b hab => ?_) hsl
    have ha : a.val < X.length := a.2
    have hb : b.val < X.length := b.2
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
    exact List.pairwise_iff_getElem.1 hX _ _ ha hb hab
  have hmσ : ∀ y, y ∈ σ ↔ y ∈ s := by
    intro y; constructor
    · intro hy
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      exact (hmsl i).1 hi
    · intro hy
      have hk : X.idxOf y < X.length := List.idxOf_lt_length_iff.2 (hsX y hy)
      have hy' : X.getD (X.idxOf y) 0 = y := by
        rw [List.getD_eq_getElem _ _ hk, List.getElem_idxOf hk]
      refine List.mem_map.2 ⟨⟨X.idxOf y, hk⟩, (hmsl _).2 ?_, hy'⟩
      rw [hy']; exact hy
  have hperm : s.Perm σ :=
    (List.perm_ext_iff_of_nodup hnd (hσ.imp Nat.ne_of_lt)).2 (fun a => (hmσ a).symm)
  have hys : ysOf (vS dom R) c (fun x => φ' x) = sl.map (fun i => (φ' i).val) := by
    unfold ysOf
    simp [hsldef]
  unfold costF costQ costAtR
  simp only [List.getD_eq_getElem _ _ hc]
  congr 1
  apply Transfer_idxQ
  intro x hx
  rw [hys, hperm.countP_eq]
  have hxσ : x ∈ σ := (hmσ x).2 hx
  have hlen : σ.countP (· < x) < σ.length := by
    rw [List.countP_eq_length_filter]
    exact List.length_filter_lt_length_iff_exists.2 ⟨x, hxσ, by simp⟩
  have h1 := Transfer_getD_countP σ hσ hxσ
  have hj : σ.countP (· < x) < sl.length := by simpa [hσdef] using hlen
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
  rw [List.getD_eq_getElem _ _ hlen] at h1
  simp only [hσdef, List.getElem_map] at h1
  exact (Transfer_psi_get dom R φ' (sl[σ.countP (· < x)]'hj)).symm.trans
    (congrArg (Transfer_psi dom R φ') h1)

private theorem Transfer_costR_congr (dom : List ℕ) (C : List VCon) (h' : ℕ) (hwf : VWF dom C)
    (φ ψ : ℕ → ℕ) (h : ∀ x ∈ kvars dom (remV h' dom C), φ x = ψ x) :
    costR dom (remV h' dom C) φ = costR dom (remV h' dom C) ψ := by
  unfold costR
  congr 1
  apply List.map_congr_left
  intro c hc
  obtain ⟨_, hlt⟩ := Transfer_remV_mem dom C h' hwf hc
  unfold costAtR
  rw [Transfer_tabIdx_congr dom φ ψ c.1
    (fun x hx => h x (Transfer_mem_kvars dom _ hc hx (hlt x hx)))]

private theorem Transfer_dom (dom : List ℕ) (R : List VCon) (i : Fin (vS dom R).n) :
    (vS dom R).dom i = max 1 (domL dom ((kvars dom R).getD i.val 0)) := by
  have hi : i.val < (kvars dom R).length := i.2
  show max 1 (SData.d _ i.val) = _
  simp [SData.d, sdV, List.getD_eq_getElem?_getD, hi]

private theorem Transfer_domL_pos (dom : List ℕ) (C : List VCon) (hwf : VWF dom C) (x : ℕ) :
    1 ≤ domL dom x := by
  unfold domL
  rw [List.getD_eq_getElem?_getD]
  cases h : dom[x]? with
  | none => simp
  | some k => exact hwf.1 k (List.mem_of_getElem? h)

/-- **V04.** The answer on the original variables is the answer on the reduced shape. -/
theorem transfer_iff (dom : List ℕ) (C : List VCon) (h' B : ℕ) (hwf : VWF dom C)
    (hR : remV h' dom C ≠ []) :
    (∃ φ : ℕ → ℕ, (∀ x < dom.length, φ x < domL dom x) ∧ B ≤ costR dom (remV h' dom C) φ) ↔
      ∃ φ' : (vS dom (remV h' dom C)).FullAssign,
        B ≤ ∑ c, costF (vS dom (remV h' dom C)) dom (remV h' dom C) c (fun x => φ' x) := by
  have hsum : ∀ φ' : (vS dom (remV h' dom C)).FullAssign,
      ∑ c, costF (vS dom (remV h' dom C)) dom (remV h' dom C) c (fun x => φ' x) =
        costR dom (remV h' dom C) (Transfer_psi dom (remV h' dom C) φ') := by
    intro φ'
    simp only [Transfer_costF dom C h' hwf φ']
    unfold costR
    exact Fin.sum_univ_fun_getElem (remV h' dom C) (fun c => costAtR dom c _)
  have hX := Transfer_kvars_sorted dom (remV h' dom C)
  constructor
  · rintro ⟨φ, hφ, hB⟩
    let φ' : (vS dom (remV h' dom C)).FullAssign := fun i =>
      ⟨φ ((kvars dom (remV h' dom C)).getD i.val 0), by
        have hi : i.val < (kvars dom (remV h' dom C)).length := i.2
        rw [Transfer_dom]
        have hm : (kvars dom (remV h' dom C)).getD i.val 0 ∈ kvars dom (remV h' dom C) := by
          rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
        exact lt_of_lt_of_le (hφ _ (Transfer_kvars_lt _ _ hm)) (le_max_right _ _)⟩
    refine ⟨φ', ?_⟩
    rw [hsum, Transfer_costR_congr dom C h' hwf _ φ]
    · exact hB
    · intro x hx
      have hk : (kvars dom (remV h' dom C)).idxOf x < (kvars dom (remV h' dom C)).length :=
        List.idxOf_lt_length_iff.2 hx
      have hx' : (kvars dom (remV h' dom C)).getD
          ((kvars dom (remV h' dom C)).idxOf x) 0 = x := by
        rw [List.getD_eq_getElem _ _ hk, List.getElem_idxOf hk]
      have := Transfer_psi_get dom (remV h' dom C) φ' ⟨_, hk⟩
      simp only [hx'] at this
      rw [this]
      show φ _ = φ x
      rw [hx']
  · rintro ⟨φ', hB⟩
    refine ⟨Transfer_psi dom (remV h' dom C) φ', ?_, by rw [← hsum]; exact hB⟩
    intro x _
    unfold Transfer_psi
    split_ifs with hk
    · have hk' : (kvars dom (remV h' dom C)).idxOf x < (kvars dom (remV h' dom C)).length := hk
      have hx' : (kvars dom (remV h' dom C)).getD
          ((kvars dom (remV h' dom C)).idxOf x) 0 = x := by
        rw [List.getD_eq_getElem _ _ hk', List.getElem_idxOf hk']
      have h1 := (φ' ⟨_, hk⟩).2
      have h2 := Transfer_dom dom (remV h' dom C) ⟨_, hk⟩
      simp only [hx', max_eq_right (Transfer_domL_pos dom C hwf x)] at h2
      exact lt_of_lt_of_eq h1 h2
    · exact Transfer_domL_pos dom C hwf x

end RingCSP.Value
