module

public import RingCSP.Cont.TMDefs
public import RingCSP.Cont.HMember
public import RingCSP.Cont.SCEta

@[expose] public section

namespace RingCSP.Cont.TM

open Finset RingCSPSpecCont RingCSP.Cont

private theorem nextArc_some {G : Digraph} {S : Finset ℕ} {i j : ℕ} (h : nextArc G S i = some j) :
    j ∈ S ∧ (arcAt G j).1 = (arcAt G i).2 := by
  unfold nextArc at h
  refine ⟨?_, by simpa using List.find?_some h⟩
  have := List.mem_of_find?_eq_some h
  unfold sortL at this
  exact (Finset.mem_sort _).1 this

private theorem nextArc_ne_none {G : Digraph} {S : Finset ℕ} {i j : ℕ} (hj : j ∈ S)
    (h : (arcAt G j).1 = (arcAt G i).2) : nextArc G S i ≠ none := by
  unfold nextArc
  intro hn
  rw [List.find?_eq_none] at hn
  exact hn j (by unfold sortL; exact (Finset.mem_sort _).2 hj) (by simpa using h)

private theorem iter_none (f : Option ℕ → Option ℕ) (hf : f none = none) (k : ℕ) :
    f^[k] none = none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, hf]

private theorem walk_iff (G : Digraph) (S : Finset ℕ)
    (h2 : ∀ i ∈ S, ∀ j ∈ S, (arcAt G i).1 = (arcAt G j).1 → i = j) :
    (∀ i ∈ S, (fun o : Option ℕ => o.bind (nextArc G S))^[S.card] (some i) = none) ↔
      ∀ T ∈ S.powerset, T.Nonempty → ¬ headsOf G T ⊆ tailsOf G T := by
  set f := fun o : Option ℕ => o.bind (nextArc G S) with hfdef
  have hfn : f none = none := rfl
  have hfs : ∀ j, f (some j) = nextArc G S j := fun j => rfl
  constructor
  · intro hw T hT ⟨i, hi⟩ hcl
    have hTS := Finset.mem_powerset.1 hT
    have key : ∀ k, ∃ j ∈ T, f^[k] (some i) = some j := by
      intro k
      induction k with
      | zero => exact ⟨i, hi, rfl⟩
      | succ k ih =>
        obtain ⟨j, hj, hk⟩ := ih
        rw [Function.iterate_succ_apply', hk, hfs]
        have hv : (arcAt G j).2 ∈ tailsOf G T :=
          hcl (Finset.mem_image.2 ⟨j, hj, rfl⟩)
        obtain ⟨j', hj', hj'e⟩ := Finset.mem_image.1 hv
        obtain ⟨j'', hn⟩ := Option.ne_none_iff_exists'.1 (nextArc_ne_none (hTS hj') hj'e)
        obtain ⟨hj''S, hj''e⟩ := nextArc_some hn
        have : j'' = j' := h2 _ hj''S _ (hTS hj') (hj''e.trans hj'e.symm)
        exact ⟨j'', this ▸ hj', hn⟩
    obtain ⟨j, -, hj⟩ := key S.card
    rw [hw i (hTS hi)] at hj
    exact absurd hj (by simp)
  · intro hnc
    let U : ℕ → Finset ℕ := fun k => S.filter fun j => f^[k] (some j) ≠ none
    have hsub : ∀ k, U (k + 1) ⊆ U k := by
      intro k j hj
      simp only [U, Finset.mem_filter] at hj ⊢
      refine ⟨hj.1, fun h => hj.2 ?_⟩
      rw [Function.iterate_succ_apply', h, hfn]
    have hclosed : ∀ k, U (k + 1) = U k → U k = ∅ := by
      intro k heq
      by_contra hne
      apply hnc (U k) (Finset.mem_powerset.2 (Finset.filter_subset _ _))
        (Finset.nonempty_iff_ne_empty.2 hne)
      intro v hv
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
      rw [← heq] at hj
      simp only [U, Finset.mem_filter] at hj
      obtain ⟨hjS, hjk⟩ := hj
      rw [Function.iterate_succ_apply, hfs] at hjk
      obtain ⟨j', hn⟩ : ∃ j', nextArc G S j = some j' := by
        cases h : nextArc G S j with
        | none => rw [h, iter_none f hfn] at hjk; exact absurd rfl hjk
        | some j' => exact ⟨j', rfl⟩
      rw [hn] at hjk
      obtain ⟨hj'S, hj'e⟩ := nextArc_some hn
      exact Finset.mem_image.2 ⟨j', by simp only [U, Finset.mem_filter]; exact ⟨hj'S, hjk⟩, hj'e⟩
    have hcard : ∀ k, (U k).card ≤ S.card - k := by
      intro k
      induction k with
      | zero => exact Finset.card_filter_le _ _
      | succ k ih =>
        rcases Nat.lt_or_ge (U (k + 1)).card (U k).card with h | h
        · omega
        · have heq := Finset.eq_of_subset_of_card_le (hsub k) h
          have h0 := hclosed k heq
          rw [heq, h0]; simp
    intro i hi
    by_contra hne
    have hiU : i ∈ U S.card := by simp only [U, Finset.mem_filter]; exact ⟨hi, hne⟩
    have := hcard S.card
    rw [Nat.sub_self, Nat.le_zero, Finset.card_eq_zero] at this
    rw [this] at hiU
    exact Finset.notMem_empty _ hiU

theorem isLinkB_eq (G : Digraph) (S : Finset ℕ) : isLinkB G S = decide (IsLinkage G S) := by
  unfold isLinkB IsLinkage
  rw [decide_eq_decide]
  exact and_congr_right fun _ => and_congr_right fun h2 => and_congr_right fun _ =>
    walk_iff G S h2

private theorem permUnrank_perm_aux (k : ℕ) : ∀ (L : List ℕ) (j : ℕ), L.length = k →
    j < k.factorial → (permUnrank k L j).Perm L := by
  induction k with
  | zero =>
    intro L j hL _
    rw [List.length_eq_zero_iff.1 hL]
    simp [permUnrank]
  | succ k ih =>
    intro L j hL hj
    have hk := Nat.factorial_pos k
    have hi : j / k.factorial < L.length := by
      rw [hL, Nat.div_lt_iff_lt_mul hk]
      rw [Nat.factorial_succ] at hj
      linarith
    simp only [permUnrank]
    rw [List.getD_eq_getElem _ _ hi]
    exact ((ih _ _ (by rw [List.length_eraseIdx_of_lt hi]; omega)
      (Nat.mod_lt _ hk)).cons _).trans (List.getElem_cons_eraseIdx_perm hi)

theorem permUnrank_perm (L : List ℕ) (j : ℕ) (hj : j < L.length.factorial) :
    (permUnrank L.length L j).Perm L :=
  permUnrank_perm_aux _ L j rfl hj

private theorem permUnrank_surj_aux (k : ℕ) : ∀ (L L' : List ℕ), L.length = k → L'.Perm L →
    ∃ j < k.factorial, permUnrank k L j = L' := by
  induction k with
  | zero =>
    intro L L' hL h
    rw [List.length_eq_zero_iff.1 hL, List.perm_nil] at h
    exact ⟨0, by simp, by rw [h]; rfl⟩
  | succ k ih =>
    intro L L' hL h
    cases L' with
    | nil =>
      have := h.length_eq
      simp at this; omega
    | cons a t =>
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (h.subset List.mem_cons_self)
      have ht : t.Perm (L.eraseIdx i) :=
        (h.trans (List.getElem_cons_eraseIdx_perm hi).symm).cons_inv
      obtain ⟨j', hj', hje⟩ := ih (L.eraseIdx i) t
        (by rw [List.length_eraseIdx_of_lt hi]; omega) ht
      have hk := Nat.factorial_pos k
      have hdiv : (i * k.factorial + j') / k.factorial = i := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hj', Nat.zero_add]
      have hmod : (i * k.factorial + j') % k.factorial = j' := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj']
      refine ⟨i * k.factorial + j', ?_, ?_⟩
      · rw [Nat.factorial_succ]
        have : i ≤ k := by omega
        nlinarith
      · simp only [permUnrank, hdiv, hmod, hje]
        rw [List.getD_eq_getElem _ _ hi]

theorem permUnrank_surj (L L' : List ℕ) (h : L'.Perm L) :
    ∃ j < L.length.factorial, permUnrank L.length L j = L' :=
  permUnrank_surj_aux _ L L' rfl h

private theorem eligB_eq (G : Digraph) (k : HClass) (S : Finset ℕ) :
    eligB G k S = decide (LinkElig G k S) := by
  unfold eligB LinkElig
  rw [isLinkB_eq]
  simp only [Bool.decide_and]

private theorem pm_any (X Y : Finset ℕ) (R : Finset (ℕ × ℕ) → Prop) :
    (∃ j < X.card.factorial, R ((sortL Y).zip (permUnrank X.card (sortL X) j)).toFinset) ↔
      ∃ M ∈ pmList X Y, R M := by
  have hlen : (sortL X).length = X.card := Finset.length_sort _
  rw [← hlen]
  unfold pmList
  unfold sortL at *
  simp only [List.mem_map, List.mem_permutations]
  constructor
  · rintro ⟨j, hj, hR⟩
    exact ⟨_, ⟨_, permUnrank_perm _ j hj, rfl⟩, hR⟩
  · rintro ⟨M, ⟨xs, hxs, rfl⟩, hR⟩
    obtain ⟨j, hj, hje⟩ := permUnrank_surj _ _ hxs
    refine ⟨j, hj, ?_⟩
    rw [hje]
    exact hR

private theorem inner_iff (G : Digraph) (S : Finset ℕ) (k : HClass) :
    (∀ c < G.arcs.length.choose S.card, ¬ (LinkElig G k (arcSetAt G S.card c) ∧
        setWt (hWt G) (arcSetAt G S.card c) < setWt (hWt G) S)) ↔
      ∀ S' ∈ (range G.arcs.length).powersetCard S.card, LinkElig G k S' →
        setWt (hWt G) S ≤ setWt (hWt G) S' := by
  have hb := SC.unrankSub_bijOn G.arcs.length S.card
  constructor
  · intro h S' hS' hel
    obtain ⟨c, hc, hce⟩ := hb.surjOn (by simpa using hS')
    have := h c hc
    unfold arcSetAt at this
    simp only at hce
    rw [hce] at this
    by_contra hlt
    exact this ⟨hel, by omega⟩
  · intro h c hc ⟨hel, hlt⟩
    unfold arcSetAt at hel hlt
    have hm := hb.mapsTo (show c ∈ Set.Iio _ from hc)
    have := h _ (by simpa using hm) hel
    omega

theorem memHB_eq (G : Digraph) (S : Finset ℕ) : memHB G S = memH G S := by
  rw [← memHOracle_eq]
  unfold memHB memHOracle
  rw [isLinkB_eq]
  congr 2
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, eligB_eq, innerOK, Bool.not_eq_true', Bool.and_eq_false_iff]
  simp only [decide_eq_false_iff_not]
  rw [← pm_any]
  refine exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [← inner_iff]
  refine forall_congr' fun c => imp_congr_right fun _ => ?_
  unfold hClassAt pmAt
  tauto

end RingCSP.Cont.TM
