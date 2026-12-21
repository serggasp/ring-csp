module

public import RingCSP.Sparse3.HBSet
public import RingCSP.Sparse2.LComb

@[expose] public section

namespace RingCSP.Sparse3

open RingCSP.Sparse2

theorem HBSubs_candOfR_inj (R R' : List ℕ) (h : ∀ x ∈ R, 1 ≤ x) (h' : ∀ x ∈ R', 1 ≤ x)
    (e : candOfR R = candOfR R') : R = R' := by
  have key : ∀ L : List ℕ, (∀ x ∈ L, 1 ≤ x) → (L.map (· - 1)).map (· + 1) = L := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons x L ih =>
      intro hL
      simp only [List.map_cons]
      rw [show x - 1 + 1 = x by have := hL x (by simp); omega,
        ih (fun y hy => hL y (by simp [hy]))]
  have e2 : R.map (· - 1) = R'.map (· - 1) := by
    have := congrArg List.reverse e
    simpa [candOfR] using this
  have := congrArg (List.map (· + 1)) e2
  rwa [key R h, key R' h'] at this

theorem HBSubs_cand_ge (c a : ℕ) (ha : 1 ≤ a) (hac : a ≤ c) (R : List ℕ) (hR : R ∈ combList c a) :
    ∀ x ∈ R, 1 ≤ x := fun x hx => ((LComb_mem c a ha hac R).1 hR).2.2 x hx |>.1

theorem HBSubs_cand_fwd (c a : ℕ) (ha : 1 ≤ a) (hac : a ≤ c) (R : List ℕ) (hR : R ∈ combList c a) :
    (candOfR R).Pairwise (· < ·) ∧ (candOfR R).length = R.length ∧ ∀ v ∈ candOfR R, v < c := by
  obtain ⟨-, hp, hb⟩ := (LComb_mem c a ha hac R).1 hR
  refine ⟨?_, ?_, ?_⟩
  · simp only [candOfR, List.pairwise_reverse, List.pairwise_map]
    refine hp.imp_of_mem fun {x y} hx hy hxy => ?_
    have h1 := hb x hx
    have h2 := hb y hy
    omega
  · simp [candOfR]
  · intro v hv
    simp only [candOfR, List.mem_reverse, List.mem_map] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    have := hb x hx
    omega

theorem HBSubs_cand_back (c a : ℕ) (ha : 1 ≤ a) (hac : a ≤ c) (l : List ℕ)
    (hp : l.Pairwise (· < ·)) (hlt : ∀ v ∈ l, v < c) (hlen : l.length ≤ a) :
    (l.map (· + 1)).reverse ∈ combList c a ∧ candOfR ((l.map (· + 1)).reverse) = l := by
  have hcand : candOfR ((l.map (· + 1)).reverse) = l := by
    simp [candOfR, List.map_reverse, List.map_map, Function.comp_def]
  refine ⟨?_, hcand⟩
  rw [LComb_mem c a ha hac]
  refine ⟨?_, ?_, ?_⟩
  · simpa using hlen
  · simp only [List.pairwise_reverse, List.pairwise_map]
    refine hp.imp fun {x y} h => ?_
    omega
  · intro v hv
    simp only [List.mem_reverse, List.mem_map] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    have := hlt x hx
    omega

theorem HBSubs_candL (c a : ℕ) (ha : 1 ≤ a) (hac : a ≤ c) :
    (candL c a).Nodup ∧ ∀ l, l ∈ candL c a ↔ l.Pairwise (· < ·) ∧ l.length ≤ a ∧ ∀ v ∈ l, v < c := by
  have hnd : (candL c a).Nodup := by
    unfold candL
    exact List.Nodup.map_on
      (fun R hR R' hR' e => HBSubs_candOfR_inj R R' (HBSubs_cand_ge c a ha hac R hR)
        (HBSubs_cand_ge c a ha hac R' hR') e)
      (LComb_nodup c a ha hac)
  refine ⟨hnd, fun l => ?_⟩
  unfold candL
  rw [List.mem_map]
  constructor
  · rintro ⟨R, hR, rfl⟩
    obtain ⟨h1, h2, h3⟩ := HBSubs_cand_fwd c a ha hac R hR
    refine ⟨h1, ?_, h3⟩
    rw [h2]
    exact ((LComb_mem c a ha hac R).1 hR).1
  · rintro ⟨hp, hlen, hlt⟩
    obtain ⟨h1, h2⟩ := HBSubs_cand_back c a ha hac l hp hlt hlen
    exact ⟨_, h1, h2⟩

theorem HBSubs_sCandL (c m : ℕ) (hc : 1 ≤ c) :
    (sCandL c m).Nodup ∧ ∀ l, l ∈ sCandL c m ↔ l.Pairwise (· < ·) ∧ l.length ≤ m ∧ ∀ v ∈ l, v < c := by
  have ha : 1 ≤ max 1 (min m c) := le_max_left _ _
  have hac : max 1 (min m c) ≤ c := max_le hc (min_le_right _ _)
  have hnd : (sCandL c m).Nodup := by
    unfold sCandL
    exact List.Nodup.map_on
      (fun R hR R' hR' e => HBSubs_candOfR_inj R R'
        (HBSubs_cand_ge c _ ha hac R (List.mem_filter.1 hR).1)
        (HBSubs_cand_ge c _ ha hac R' (List.mem_filter.1 hR').1) e)
      ((LComb_nodup c _ ha hac).filter _)
  refine ⟨hnd, fun l => ?_⟩
  unfold sCandL
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨R, ⟨hR, hRm⟩, rfl⟩
    obtain ⟨h1, h2, h3⟩ := HBSubs_cand_fwd c _ ha hac R hR
    exact ⟨h1, by rw [h2]; exact hRm, h3⟩
  · rintro ⟨hp, hlen, hlt⟩
    have hnd' : l.Nodup := hp.imp (fun h => ne_of_lt h)
    have hle : l.length ≤ c := by
      calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hnd').symm
        _ ≤ (Finset.range c).card :=
          Finset.card_le_card (fun v hv => Finset.mem_range.2 (hlt v (List.mem_toFinset.1 hv)))
        _ = c := Finset.card_range c
    obtain ⟨h1, h2⟩ := HBSubs_cand_back c _ ha hac l hp hlt
      (le_trans (le_min hlen hle) (le_max_right _ _))
    exact ⟨(l.map (· + 1)).reverse, ⟨h1, by simpa using hlen⟩, h2⟩

theorem HBSubs_nil (j : ℕ) : subOfIdx [] j = [] := by
  simp [subOfIdx]

theorem HBSubs_fold (t : List ℕ) : ∀ (acc : List ℕ) (j : ℕ),
    (t.foldl (fun (acc : List ℕ × ℕ) v => (if acc.2 % 2 = 1 then acc.1 ++ [v] else acc.1, acc.2 / 2))
      (acc, j)).1 = acc ++ subOfIdx t j := by
  induction t with
  | nil => intro acc j; simp [subOfIdx]
  | cons w t ih =>
    intro acc j
    have h1 := ih (if j % 2 = 1 then acc ++ [w] else acc) (j / 2)
    have h2 := ih (if j % 2 = 1 then [w] else []) (j / 2)
    show (t.foldl _ ((if j % 2 = 1 then acc ++ [w] else acc), j / 2)).1
      = acc ++ (t.foldl _ ((if j % 2 = 1 then [w] else []), j / 2)).1
    rw [h1, h2]
    split_ifs <;> simp [List.append_assoc]

theorem HBSubs_cons (v : ℕ) (t : List ℕ) (j : ℕ) :
    subOfIdx (v :: t) j = (if j % 2 = 1 then [v] else []) ++ subOfIdx t (j / 2) := by
  have h := HBSubs_fold t (if j % 2 = 1 then [v] else []) (j / 2)
  unfold subOfIdx
  exact h

theorem HBSubs_sub (hi : List ℕ) : ∀ j, (subOfIdx hi j).Sublist hi := by
  induction hi with
  | nil => intro j; simp [HBSubs_nil]
  | cons v t ih =>
    intro j
    rw [HBSubs_cons]
    split_ifs
    · exact List.Sublist.cons_cons v (ih (j / 2))
    · exact List.Sublist.cons _ (ih (j / 2))

theorem HBSubs_inj (hi : List ℕ) : hi.Pairwise (· < ·) → ∀ j j' : ℕ, j < 2 ^ hi.length →
    j' < 2 ^ hi.length → subOfIdx hi j = subOfIdx hi j' → j = j' := by
  induction hi with
  | nil => intro _ j j' hj hj' _; simp at hj hj'; omega
  | cons v t ih =>
    intro hp j j' hj hj' e
    obtain ⟨hvt, hpt⟩ := List.pairwise_cons.1 hp
    rw [List.length_cons, pow_succ] at hj hj'
    rw [HBSubs_cons, HBSubs_cons] at e
    have hnot : ∀ k, v ∉ subOfIdx t k := fun k hv =>
      lt_irrefl v (hvt v ((HBSubs_sub t k).subset hv))
    have hjt : j / 2 < 2 ^ t.length := by omega
    have hjt' : j' / 2 < 2 ^ t.length := by omega
    by_cases hjp : j % 2 = 1 <;> by_cases hjp' : j' % 2 = 1
    · rw [if_pos hjp, if_pos hjp', List.singleton_append, List.singleton_append,
        List.cons.injEq] at e
      have := ih hpt (j / 2) (j' / 2) hjt hjt' e.2
      omega
    · rw [if_pos hjp, if_neg hjp', List.singleton_append, List.nil_append] at e
      have hv : v ∈ v :: subOfIdx t (j / 2) := List.mem_cons_self
      rw [e] at hv
      exact absurd hv (hnot _)
    · rw [if_neg hjp, if_pos hjp', List.singleton_append, List.nil_append] at e
      have hv : v ∈ v :: subOfIdx t (j' / 2) := List.mem_cons_self
      rw [← e] at hv
      exact absurd hv (hnot _)
    · rw [if_neg hjp, if_neg hjp', List.nil_append, List.nil_append] at e
      have := ih hpt (j / 2) (j' / 2) hjt hjt' e
      omega

theorem HBSubs_exist (hi : List ℕ) : ∀ l, l.Sublist hi → ∃ j, j < 2 ^ hi.length ∧ subOfIdx hi j = l := by
  induction hi with
  | nil =>
    intro l hl
    have : l = [] := List.sublist_nil.1 hl
    exact ⟨0, by simp, by rw [this, HBSubs_nil]⟩
  | cons v t ih =>
    intro l hl
    rcases List.sublist_cons_iff.1 hl with h | ⟨r, rfl, hr⟩
    · obtain ⟨j, hj, e⟩ := ih l h
      refine ⟨2 * j, ?_, ?_⟩
      · rw [List.length_cons, pow_succ]; omega
      · have h1 : 2 * j % 2 ≠ 1 := by omega
        have h2 : 2 * j / 2 = j := by omega
        rw [HBSubs_cons, if_neg h1, h2, e, List.nil_append]
    · obtain ⟨j, hj, e⟩ := ih r hr
      refine ⟨2 * j + 1, ?_, ?_⟩
      · rw [List.length_cons, pow_succ]; omega
      · have h1 : (2 * j + 1) % 2 = 1 := by omega
        have h2 : (2 * j + 1) / 2 = j := by omega
        rw [HBSubs_cons, if_pos h1, h2, e, List.singleton_append]

theorem HBSubs_subOfIdx (hi : List ℕ) (hp : hi.Pairwise (· < ·)) :
    ((List.range (2 ^ hi.length)).map (subOfIdx hi)).Nodup ∧
      ∀ l, l ∈ (List.range (2 ^ hi.length)).map (subOfIdx hi) ↔ l.Sublist hi := by
  have hnd : ((List.range (2 ^ hi.length)).map (subOfIdx hi)).Nodup :=
    List.Nodup.map_on
      (fun j hj j' hj' e => HBSubs_inj hi hp j j' (List.mem_range.1 hj) (List.mem_range.1 hj') e)
      List.nodup_range
  refine ⟨hnd, fun l => ?_⟩
  rw [List.mem_map]
  constructor
  · rintro ⟨j, _, rfl⟩
    exact HBSubs_sub hi j
  · intro hl
    obtain ⟨j, hj, e⟩ := HBSubs_exist hi l hl
    exact ⟨j, List.mem_range.2 hj, e⟩

theorem HBSubs_aux (hi : List ℕ) : hi.Pairwise (· < ·) → ∀ l : List ℕ, l.Pairwise (· < ·) →
    l.toFinset ⊆ hi.toFinset → l.Sublist hi := by
  induction hi with
  | nil =>
    intro _ l _ hsub
    cases l with
    | nil => exact List.Sublist.slnil
    | cons x xs =>
      exfalso
      have : x ∈ ([] : List ℕ).toFinset := hsub (List.mem_toFinset.2 (by simp))
      simp at this
  | cons v t ih =>
    intro hp l hl hsub
    obtain ⟨hvt, hpt⟩ := List.pairwise_cons.1 hp
    by_cases hv : v ∈ l
    · cases l with
      | nil => simp at hv
      | cons x r =>
        have hxhi : x ∈ v :: t := List.mem_toFinset.1 (hsub (List.mem_toFinset.2 (by simp)))
        have hl' := List.pairwise_cons.1 hl
        have hxv : x = v := by
          rcases List.mem_cons.1 hv with h | h
          · exact h.symm
          · exfalso
            have h3 := hl'.1 v h
            rcases List.mem_cons.1 hxhi with h2 | h2
            · omega
            · have := hvt x h2
              omega
        rw [hxv]
        apply List.Sublist.cons_cons v
        apply ih hpt r hl'.2
        intro y hy
        have hyv := List.mem_cons.1 (List.mem_toFinset.1 (hsub (List.mem_toFinset.2
          (List.mem_cons_of_mem _ (List.mem_toFinset.1 hy)))))
        rcases hyv with h | h
        · exfalso
          have h3 := hl'.1 y (List.mem_toFinset.1 hy)
          omega
        · exact List.mem_toFinset.2 h
    · apply List.Sublist.cons _ 
      apply ih hpt l hl
      intro y hy
      rcases List.mem_cons.1 (List.mem_toFinset.1 (hsub hy)) with h | h
      · exfalso
        rw [h] at hy
        exact hv (List.mem_toFinset.1 hy)
      · exact List.mem_toFinset.2 h

theorem HBSubs_sublist (hi l : List ℕ) (hp : hi.Pairwise (· < ·)) :
    l.Sublist hi ↔ l.Pairwise (· < ·) ∧ l.toFinset ⊆ hi.toFinset := by
  constructor
  · intro h
    exact ⟨List.Pairwise.sublist h hp, fun x hx => List.mem_toFinset.2 (h.subset (List.mem_toFinset.1 hx))⟩
  · rintro ⟨hl, hsub⟩
    exact HBSubs_aux hi hp l hl hsub

end RingCSP.Sparse3
