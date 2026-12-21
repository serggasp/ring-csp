module

public import RingCSP.Cont.PSparsify
public import RingCSP.Cont.PGen
public import RingCSP.Cont.PRate

@[expose] public section

namespace RingCSP.Cont.Pack

open Finset RingCSPSpecCont

/-! Helpers (private). -/

private theorem bPar_two' (d k : ℕ) : 2 ≤ bPar d k := by
  unfold bPar
  exact le_max_left _ _

private theorem last_max_aux (l : List ℕ) (hl : l.Pairwise (· < ·)) (a : ℕ)
    (h : l.getLast? = some a) : ∀ x ∈ l, x ≤ a := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 h
  intro x hx
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · have := (List.pairwise_append.1 hl).2.2 x hx a (List.mem_singleton_self a)
    omega
  · rw [List.mem_singleton.1 hx]

private theorem setWt_lt_bigB (w : ℕ → ℕ) (F Q : Finset ℕ) (hQ : Q ⊆ F) :
    setWt w Q < bigB w F := by
  unfold bigB
  have h := Finset.sum_le_sum_of_subset (f := w) hQ
  unfold setWt
  omega

open Classical in
private theorem pc_eq_card (A : ℕ → Finset ℕ) (w : ℕ → ℕ) (j : ℕ) (F : Finset ℕ) (a : ℕ)
    (ha : a < bigB w F) :
    pcCount (pkCsp A w (bigB w F) (F.sort (· ≤ ·))) (a + j * bigB w F) =
      (F.powerset.filter fun Q : Finset ℕ =>
        Q.card = j ∧ (Q : Set ℕ).PairwiseDisjoint A ∧ setWt w Q = a).card := by
  have hnd : (F.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  have hB : setWt w (F.sort (· ≤ ·)).toFinset < bigB w F := by
    rw [Finset.sort_toFinset]
    unfold bigB
    omega
  have h := pcCount_pkCsp A w (bigB w F) (F.sort (· ≤ ·)) hnd hB j a ha
  rw [h, Finset.sort_toFinset]

open Classical in
private theorem famBest_mem (A : ℕ → Finset ℕ) (w : ℕ → ℕ) (j : ℕ) (F : Finset ℕ) (x : ℕ) :
    x ∈ (List.range (bigB w F)).filter (fun a => decide
        (pcCount (pkCsp A w (bigB w F) (F.sort (· ≤ ·))) (a + j * bigB w F) ≠ 0)) ↔
      x < bigB w F ∧ ∃ Q : Finset ℕ, Q ⊆ F ∧ Q.card = j ∧
        (Q : Set ℕ).PairwiseDisjoint A ∧ setWt w Q = x := by
  rw [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hx, hp⟩
    have hp' := of_decide_eq_true hp
    rw [pc_eq_card A w j F x hx] at hp'
    obtain ⟨Q, hQ⟩ := Finset.card_ne_zero.1 hp'
    rw [Finset.mem_filter, Finset.mem_powerset] at hQ
    exact ⟨hx, Q, hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2⟩
  · rintro ⟨hx, Q, hQF, hQc, hQPD, hQw⟩
    refine ⟨hx, decide_eq_true ?_⟩
    rw [pc_eq_card A w j F x hx]
    apply Finset.card_ne_zero.2
    exact ⟨Q, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hQF, hQc, hQPD, hQw⟩⟩

private theorem foldr_max_mem (l : List ℕ) : l.foldr max 0 = 0 ∨ l.foldr max 0 ∈ l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldr_cons]
    rcases max_choice x (l.foldr max 0) with h | h
    · right
      rw [h]
      exact List.mem_cons_self
    · rw [h]
      rcases ih with h0 | hm
      · left
        exact h0
      · right
        exact List.mem_cons_of_mem _ hm

private theorem le_foldr_max (l : List ℕ) : ∀ x ∈ l, x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons y l ih =>
    intro x hx
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih x hx) (le_max_right _ _)

/-! Main statements. -/

open Classical in
theorem famBest_spec (A : ℕ → Finset ℕ) (w : ℕ → ℕ) (j : ℕ) (F : Finset ℕ) :
    (famBest A w j F = none ↔
        ∀ Q ⊆ F, Q.card = j → ¬ (Q : Set ℕ).PairwiseDisjoint A) ∧
      ∀ a, famBest A w j F = some a →
        IsMax a (fun Q : Finset ℕ => Q ⊆ F ∧ Q.card = j ∧ (Q : Set ℕ).PairwiseDisjoint A) (setWt w) := by
  constructor
  · unfold famBest
    rw [List.getLast?_eq_none_iff, List.eq_nil_iff_forall_not_mem]
    constructor
    · intro h Q hQF hQc hQPD
      exact h (setWt w Q) ((famBest_mem A w j F _).2 ⟨setWt_lt_bigB w F Q hQF, Q, hQF, hQc, hQPD, rfl⟩)
    · intro h x hx
      obtain ⟨_, Q, hQF, hQc, hQPD, _⟩ := (famBest_mem A w j F x).1 hx
      exact h Q hQF hQc hQPD
  · intro a ha
    unfold famBest at ha
    have hP : ((List.range (bigB w F)).filter (fun a => decide
        (pcCount (pkCsp A w (bigB w F) (F.sort (· ≤ ·))) (a + j * bigB w F) ≠ 0))).Pairwise (· < ·) :=
      List.Pairwise.sublist List.filter_sublist (List.pairwise_lt_range)
    obtain ⟨_, Q, hQF, hQc, hQPD, hQw⟩ := (famBest_mem A w j F a).1 (List.mem_of_getLast? ha)
    unfold RingCSPSpecCont.IsMax
    refine ⟨⟨Q, ⟨hQF, hQc, hQPD⟩, hQw⟩, fun R hR => ?_⟩
    obtain ⟨hRF, hRc, hRPD⟩ := hR
    have hm := (famBest_mem A w j F (setWt w R)).2 ⟨setWt_lt_bigB w F R hRF, R, hRF, hRc, hRPD, rfl⟩
    exact last_max_aux _ hP a ha _ hm

theorem pkBest_spec (d k j m : ℕ) (A : ℕ → Finset ℕ) (w : ℕ → ℕ) (hd : 1 ≤ d)
    (hA : ∀ i < m, (A i).card ≤ d) :
    (pkBest d k j m A w = none ↔ ∀ Q, ¬ IsPack m A j Q) ∧
      ∀ a, pkBest d k j m A w = some a → IsMax a (IsPack m A j) (setWt w) := by
  have hb := bPar_two' d k
  by_cases hj : j < bPar d k
  · have hLP := localPacking_spec d j m A w hd hA
    have hpre := hLP.1
    have hdef : pkBest d k j m A w = ((localPacking d j m A w).map (setWt w)).max? := by
      unfold pkBest
      rw [if_pos hj]
    rw [hdef]
    constructor
    · constructor
      · intro h Q hQ
        have h1 := List.max?_eq_none_iff.1 h
        have h2 : localPacking d j m A w = [] := List.map_eq_nil_iff.1 h1
        exact hLP.2 ⟨Q, hQ⟩ h2
      · intro h
        have h2 : localPacking d j m A w = [] := by
          rw [List.eq_nil_iff_forall_not_mem]
          intro S hS
          exact h S (hpre S hS).1
        rw [h2]
        rfl
    · intro a ha
      obtain ⟨S, hS, rfl⟩ := List.mem_map.1 (List.max?_mem ha)
      unfold RingCSPSpecCont.IsMax
      refine ⟨⟨S, (hpre S hS).1, rfl⟩, fun R hR => ?_⟩
      exact preferred_max (hpre S hS) hR
  · have hbj : bPar d k ≤ j := by omega
    have hdef : pkBest d k j m A w =
        ((sparsify d (bPar d k) j m A w).filterMap (famBest A w j)).max? := by
      unfold pkBest
      rw [if_neg hj]
    rw [hdef]
    -- every value of the list comes from a packing
    have hVpack : ∀ a ∈ (sparsify d (bPar d k) j m A w).filterMap (famBest A w j),
        ∃ Q, IsPack m A j Q ∧ setWt w Q = a := by
      intro a ha
      obtain ⟨F, hF, hFa⟩ := List.mem_filterMap.1 ha
      obtain ⟨⟨Q, ⟨hQF, hQc, hQPD⟩, hQw⟩, _⟩ := (famBest_spec A w j F).2 a hFa
      have hFm := sparsify_sub d (bPar d k) j m A w F hF
      exact ⟨Q, ⟨hFm.trans' hQF, hQc, hQPD⟩, hQw⟩
    -- every pack is dominated by a value of the list
    have hVbound : ∀ R, IsPack m A j R → ∃ a ∈ (sparsify d (bPar d k) j m A w).filterMap
        (famBest A w j), setWt w R ≤ a := by
      intro R hR
      obtain ⟨S, hS⟩ := exists_preferred m A w j ⟨R, hR⟩
      obtain ⟨F, hF, hSF⟩ := sparsify_covers d (bPar d k) j m A w hd (bPar_two' d k) hbj hA S hS
      have hnone : famBest A w j F ≠ none := by
        intro h
        exact ((famBest_spec A w j F).1.1 h) S hSF hS.1.2.1 hS.1.2.2
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hnone
      refine ⟨a, List.mem_filterMap.2 ⟨F, hF, ha⟩, ?_⟩
      have hmax := (famBest_spec A w j F).2 a ha
      exact le_trans (preferred_max hS hR) (hmax.2 S ⟨hSF, hS.1.2.1, hS.1.2.2⟩)
    constructor
    · constructor
      · intro hn Q hQ
        obtain ⟨a, haV, _⟩ := hVbound Q hQ
        have hV : (sparsify d (bPar d k) j m A w).filterMap (famBest A w j) = [] :=
          List.max?_eq_none_iff.1 hn
        rw [hV] at haV
        simp at haV
      · intro h
        apply List.max?_eq_none_iff.2
        rw [List.eq_nil_iff_forall_not_mem]
        intro a ha
        obtain ⟨Q, hQ, _⟩ := hVpack a ha
        exact h Q hQ
    · intro a ha
      unfold RingCSPSpecCont.IsMax
      refine ⟨?_, fun R hR => ?_⟩
      · obtain ⟨Q, hQ, hQa⟩ := hVpack a (List.max?_mem ha)
        exact ⟨Q, hQ, hQa⟩
      · obtain ⟨a', ha'V, hle⟩ := hVbound R hR
        have := (List.max?_eq_some_iff.1 ha).2 a' ha'V
        exact le_trans hle this

theorem pkSolve_isMax (d : ℕ) (hd : 1 ≤ d) (I : PackInst) (hA : ∀ i < I.m, (I.setOf i).card ≤ d) :
    IsMax (pkSolve d I) I.IsPacking I.weight := by
  unfold RingCSPSpecCont.IsMax
  unfold pkSolve
  refine ⟨?_, fun R hR => ?_⟩
  · rcases foldr_max_mem ((List.range (min I.k I.m + 1)).filterMap fun j =>
        pkBest d I.k j I.m I.setOf I.wtOf) with h0 | hmem
    · refine ⟨∅, ?_, ?_⟩
      · unfold PackInst.IsPacking
        simp
      · rw [h0]
        simp [PackInst.weight]
    · obtain ⟨j, hj, hpb⟩ := List.mem_filterMap.1 hmem
      have hj' : j < min I.k I.m + 1 := List.mem_range.1 hj
      obtain ⟨Q, ⟨hQm, hQc, hQPD⟩, hQw⟩ := ((pkBest_spec d I.k j I.m I.setOf I.wtOf hd hA).2 _ hpb).1
      refine ⟨Q, ⟨fun i hi => Finset.mem_range.1 (hQm hi), ?_, hQPD⟩, hQw⟩
      omega
  · unfold PackInst.IsPacking at hR
    obtain ⟨hRm, hRk, hRPD⟩ := hR
    have hRsub : R ⊆ Finset.range I.m := fun i hi => Finset.mem_range.2 (hRm i hi)
    have hcardm : R.card ≤ I.m := by simpa using Finset.card_le_card hRsub
    have hpack : IsPack I.m I.setOf R.card R := ⟨hRsub, rfl, hRPD⟩
    have hne : pkBest d I.k R.card I.m I.setOf I.wtOf ≠ none := fun h =>
      (pkBest_spec d I.k R.card I.m I.setOf I.wtOf hd hA).1.1 h R hpack
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hne
    have hbound := (pkBest_spec d I.k R.card I.m I.setOf I.wtOf hd hA).2 a ha
    unfold RingCSPSpecCont.IsMax at hbound
    have hmem : a ∈ (List.range (min I.k I.m + 1)).filterMap fun j =>
        pkBest d I.k j I.m I.setOf I.wtOf :=
      List.mem_filterMap.2 ⟨R.card, List.mem_range.2 (by omega), ha⟩
    exact le_trans (hbound.2 R hpack) (le_foldr_max _ a hmem)

end RingCSP.Cont.Pack
