module

public import RingCSP.Unif.UKDefs
public import RingCSP.Group2.MpsReindex

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup2 RingCSP.Rcsp Groundwork

private theorem UKPlusData_sum_range (f : ℕ → ℕ) (c : ℕ) :
    ((List.range c).map f).sum = ∑ i ∈ Finset.range c, f i := by
  induction c with
  | zero => simp
  | succ c ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem UKPlusData_nat {m : ℕ} (a : Fin m → ℕ) :
    (List.ofFn fun c : Fin m => List.ofFn fun i : Fin (a c) =>
      ∑ j : Fin c, a (Fin.castLE c.2.le j) + (i : ℕ)).flatten = List.range (∑ c, a c) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, Fin.sum_univ_castSucc,
      List.range_add]
    have := ih (fun c => a c.castSucc)

    rw [← this]
    congr 1
    simp only [Fin.val_last, List.flatten_singleton]
    apply List.ext_getElem <;> simp
    intros; rfl

private theorem UKPlusData_ofFn_sigma {m : ℕ} (a : Fin m → ℕ) {β : Type} (g : (Σ c, Fin (a c)) → β) :
    List.ofFn (fun k => g (finSigmaFinEquiv.symm k)) =
      (List.ofFn fun c => List.ofFn fun i => g ⟨c, i⟩).flatten := by
  set L : List (Σ c, Fin (a c)) := (List.ofFn fun c => List.ofFn fun i => (⟨c, i⟩ : Σ c, Fin (a c))).flatten
    with hLdef
  have hL : L.map finSigmaFinEquiv = List.finRange _ := by
    apply List.map_injective_iff.mpr Fin.val_injective
    have hr : (List.finRange (∑ c, a c)).map Fin.val = List.range (∑ c, a c) :=
      List.ext_getElem (by simp) (by simp)
    rw [List.map_map, hr, hLdef, List.map_flatten, List.map_ofFn]
    rw [← UKPlusData_nat a]
    congr 1
    simp [Function.comp_def, List.map_ofFn, finSigmaFinEquiv_apply]
  have h2 : (List.ofFn fun c => List.ofFn fun i => g ⟨c, i⟩).flatten = L.map g := by
    simp [hLdef, List.map_flatten, List.map_ofFn, Function.comp_def]
  rw [h2, List.ofFn_eq_map, ← hL, List.map_map]
  congr 1
  funext s
  simp

private theorem UKPlusData_range_map {β : Type} (m : ℕ) (f : ℕ → β) :
    (List.range m).map f = List.ofFn fun i : Fin m => f i :=
  List.ext_getElem (by simp) (by simp)

private theorem UKPlusData_sort {N : ℕ} (l : List (Fin N)) (h : (l.map Fin.val).Pairwise (· < ·)) :
    l.toFinset.sort (· ≤ ·) = l := by
  rw [List.pairwise_map] at h
  exact (List.toFinset_sort _ (h.imp fun h => Fin.ne_of_lt h)).mpr (h.imp fun h => Fin.le_of_lt h)

private theorem UKPlusData_scope (M : MPSShape) (c : Fin M.S.m) (i : Fin (M.arity c)) :
    (((Group2.Mps.pscope M ⟨c, i⟩).map (Group2.Mps.varEquiv M).toEmbedding).sort (· ≤ ·)).map Fin.val =
      [((M.ord c).get i : ℕ)] ++
        (if 1 ≤ (i : ℕ) ∧ (i : ℕ) < M.arity c then
          [M.S.n + ∑ j : Fin c, (M.arity (Fin.castLE c.2.le j) - 1) + i - 1] else []) ++
        (if (i : ℕ) + 1 < M.arity c then
          [M.S.n + ∑ j : Fin c, (M.arity (Fin.castLE c.2.le j) - 1) + i] else []) := by
  have hb : ∀ k : Fin (M.arity c - 1),
      ((Group2.Mps.varEquiv M (.inr ⟨c, k⟩ : Group2.Mps.PVar M)) : ℕ) =
      M.S.n + ∑ j : Fin c, (M.arity (Fin.castLE c.2.le j) - 1) + k := by
    intro k
    show M.S.n + (finSigmaFinEquiv (n := fun c => M.arity c - 1) ⟨c, k⟩ : ℕ) = _
    rw [finSigmaFinEquiv_apply, Nat.add_assoc]
  have ha : ((Group2.Mps.varEquiv M (.inl ((M.ord c).get i))) : ℕ) = ((M.ord c).get i : ℕ) := rfl
  have hlt := ((M.ord c).get i).isLt
  unfold Group2.Mps.pscope Group2.Mps.bondVar
  split_ifs with h1 h2 h3 h3 h2 h3 h3
  all_goals simp only at h1 h2
  all_goals try (exfalso; omega)
  all_goals simp only [Option.toFinset_some, Option.toFinset_none, Finset.union_empty,
    Finset.empty_union, Finset.map_insert, Finset.map_singleton,
    Finset.map_empty, ← Finset.insert_eq]
  all_goals repeat rw [Finset.sort_insert]
  all_goals try rw [Finset.sort_singleton]
  all_goals simp only [Equiv.coe_toEmbedding, List.map_cons, List.map_nil, Finset.sort_empty,
    Finset.mem_singleton, Finset.mem_insert, Fin.le_def, 
    Fin.ext_iff, hb, ha, List.cons_append, List.nil_append, List.append_nil, Finset.notMem_empty,
    not_false_eq_true, List.cons.injEq, and_true, not_or, true_and]
  all_goals first | omega | (intro b hb'; omega) | (intro b hb'; exact hb'.elim)

/-- **K09.** -/
theorem plusSData_eq (M : MPSShape) (hp : 0 < M.p) :
    plusSData (sdata M.S) M.p (ordsOf M) = sdata (RingCSP.Group2.Mps.plusShape M hp) := by
  have hm : ∀ c : Fin M.S.m, arOf (ordsOf M) c = M.arity c := by
    intro c; simp [arOf, ordsOf, List.getD_eq_getElem?_getD]
  have hsum1 : ((List.range M.S.m).map fun c => arOf (ordsOf M) c - 1).sum = ∑ c, (M.arity c - 1) := by
    rw [UKPlusData_sum_range, ← Fin.sum_univ_eq_sum_range]
    simp only [hm]
  have hsum2 : ((List.range M.S.m).map (arOf (ordsOf M))).sum = ∑ c, M.arity c := by
    rw [UKPlusData_sum_range, ← Fin.sum_univ_eq_sum_range]
    simp only [hm]
  have hbb : ∀ c : Fin M.S.m, bondBase M.S.n (ordsOf M) c =
      M.S.n + ∑ j : Fin c, (M.arity (Fin.castLE c.2.le j) - 1) := by
    intro c
    rw [bondBase, UKPlusData_sum_range, ← Fin.sum_univ_eq_sum_range]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hm]; rfl
  have hvl : ∀ x : Fin M.S.n, ((Group2.Mps.varEquiv M (.inl x)) : ℕ) = x := fun _ => rfl
  have hvr : ∀ s, ((Group2.Mps.varEquiv M (.inr s)) : ℕ) = M.S.n + finSigmaFinEquiv s := fun _ => rfl
  simp only [plusSData, sdata, SData.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsum1]; rfl
  · rw [hsum2]; rfl
  · rw [hsum1]
    show _ = List.ofFn (n := M.S.n + ∑ c, (M.arity c - 1))
      fun x => Group2.Mps.pdom M ((Group2.Mps.varEquiv M).symm x)
    rw [List.ofFn_add, ← List.ofFn_const]
    congr 1
    · congr 1; funext x
      have : (Group2.Mps.varEquiv M).symm (Fin.castAdd _ x) = .inl x := by
        exact (Group2.Mps.varEquiv M).symm_apply_eq.mpr (Fin.ext (hvl x).symm)
      exact (congrArg (Group2.Mps.pdom M) this).symm
    · congr 1; funext x
      have : (Group2.Mps.varEquiv M).symm (Fin.natAdd _ x) = .inr (finSigmaFinEquiv.symm x) := by
        refine (Group2.Mps.varEquiv M).symm_apply_eq.mpr (Fin.ext ?_)
        rw [hvr]; simp
      exact (congrArg (Group2.Mps.pdom M) this).symm
  · show _ = List.ofFn (n := ∑ c, M.arity c) fun k =>
      (((Group2.Mps.pscope M (finSigmaFinEquiv.symm k)).map (Group2.Mps.varEquiv M).toEmbedding).sort
        (· ≤ ·)).map Fin.val
    rw [UKPlusData_ofFn_sigma (fun c => M.arity c) (fun s =>
      (((Group2.Mps.pscope M s).map (Group2.Mps.varEquiv M).toEmbedding).sort (· ≤ ·)).map Fin.val),
      List.flatMap_def, UKPlusData_range_map]
    congr 1
    congr 1
    funext c
    apply List.ext_getElem
    · simp [hm]
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      rw [UKPlusData_scope, hbb, hm]
      have hi : i < M.arity c := by simpa using h2
      have : ((ordsOf M).getD c []).getD i 0 = ((M.ord c).get ⟨i, hi⟩ : ℕ) := by
        simp [ordsOf, List.getD_eq_getElem?_getD, hi]
      rw [this]

end RingCSP.Unif
