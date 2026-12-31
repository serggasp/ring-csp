module

public import RingCSP.Group3W.WTreeDefs
public import RingCSP.Alg.RTBridge

@[expose] public section

namespace RingCSP.Group3W

open RingCSP.Front RingCSP.Alg

private theorem CGrtSum_ofDigits (b : ℕ → Bool) : ∀ s : List ℕ,
    ∑ i ∈ Finset.range s.length, (if b (s.getD i 0) then 1 else 0) * 2 ^ i =
      Nat.ofDigits 2 (s.map fun x => if b x then 1 else 0)
  | [] => by simp
  | x :: t => by
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, Nat.ofDigits_cons,
      ← CGrtSum_ofDigits b t, Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

private theorem CGrtSum_fin2 (q : Fin 2) : q.val = if finTwoEquiv q then 1 else 0 := by
  fin_cases q <;> rfl

private theorem CGrtSum_mem_scope (n : ℕ) (sc : List (List ℕ)) (c : Fin (shapeOf n sc).m)
    (x : Fin (shapeOf n sc).n) : x ∈ (shapeOf n sc).scope c ↔ x.val ∈ scopeL sc c := by
  have key : ∀ y : Fin n, y ∈ ((scopeL sc c.1).filterMap fun x =>
      if h : x < n then some (⟨x, h⟩ : Fin n) else none).toFinset ↔ y.val ∈ scopeL sc c := by
    intro y
    rw [List.mem_toFinset, List.mem_filterMap]
    constructor
    · rintro ⟨k, hk, he⟩
      split_ifs at he with h
      obtain rfl := Option.some.inj he
      exact hk
    · intro hx
      exact ⟨y.val, hx, by simp [y.2]⟩
  exact key x

private theorem CGrtSum_env {R : Type} [CommRing R] (n : ℕ) (sc : List (List ℕ))
    (hsc : ScopesOK n sc) (f : ℕ → ℕ → R)
    (φ : (shapeOf n sc).FullAssign) (c : Fin (shapeOf n sc).m) :
    rtEnvOf n sc f ⟨c, fun x => φ x⟩ =
      f c (yOf (scopeL sc c) (extB (fun x : Fin n => finTwoEquiv (φ x)))) := by
  set s := scopeL sc c with hs
  have hslt : ∀ k ∈ s, k < n := (hsc c c.2).2
  unfold rtEnvOf
  congr 1
  rw [yOf, ← CGrtSum_ofDigits]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hmem : s.getD i 0 ∈ s := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
  have hlt : s.getD i 0 < n := hslt _ hmem
  have hsc' : (⟨s.getD i 0, hlt⟩ : Fin (shapeOf n sc).n) ∈ (shapeOf n sc).scope c :=
    (CGrtSum_mem_scope n sc c _).2 hmem
  rw [dite_eq_left hlt, dite_eq_left hsc']
  show (φ ⟨s.getD i 0, hlt⟩).val * 2 ^ i = _
  congr 1
  refine (CGrtSum_fin2 (φ ⟨s.getD i 0, hlt⟩)).trans ?_
  simp only [extB, dite_eq_left hlt]
  rfl

/-- **`Z` of a read-twice instance**: the sum over the `2^n` assignments of the product of the
constraint values at the scope assignments (every variable `< n` in some scope). -/
theorem CG_rt_Z_sum {R : Type} [CommRing R] (n : ℕ) (sc : List (List ℕ)) (hsc : ScopesOK n sc)
    (hcov : ∀ x < n, ∃ c < sc.length, x ∈ scopeL sc c) (f : ℕ → ℕ → R) :
    (CG_rt sc f).Z =
      ∑ a : Fin n → Bool, ∏ c ∈ Finset.range sc.length, f c (yOf (scopeL sc c) (extB a)) := by
  classical
  rw [CG_rt_Z_eq_partitionFn n sc hsc hcov f]
  unfold RingCSPSpec.partitionFn
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin n)) finTwoEquiv) _ _
    (fun φ => ?_)
  simp only [CGrtSum_env n sc hsc f φ]
  exact Fin.prod_univ_eq_prod_range (fun c => f c (yOf (scopeL sc c) (extB _))) sc.length

end RingCSP.Group3W
