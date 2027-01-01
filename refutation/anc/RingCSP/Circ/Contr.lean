module

public import RingCSP.Circ.OpB
public import RingCSP.Circ.Split
public import RingCSP.Circ.Gates

@[expose] public section

namespace RingCSP.Circ

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCircuits Groundwork
/-- The projection that sets the qubits of `qs` to `0`; its fibres are the classes of basis
states that agree outside `qs`. -/
theorem Contr_proj_idem (n : ℕ) (qs : List ℕ) (u : Fin n → Bool) :
    setLoc qs (setLoc qs u 0) 0 = setLoc qs u 0 := by
  funext k
  by_cases hk : (k : ℕ) ∈ qs
  · simp [setLoc, hk]
  · rw [setLoc_outside qs _ 0 k hk, setLoc_outside qs u 0 k hk]

theorem Contr_proj_iff (n : ℕ) (qs : List ℕ) (j : Fin n → Bool) (hj : setLoc qs j 0 = j)
    (u : Fin n → Bool) :
    setLoc qs u 0 = j ↔ ∀ i : Fin n, (i : ℕ) ∉ qs → u i = j i := by
  constructor
  · intro h i hi
    have := congrFun h i
    rwa [setLoc_outside qs u 0 i hi] at this
  · intro h
    funext k
    by_cases hk : (k : ℕ) ∈ qs
    · have h1 := congrFun hj k
      simpa [setLoc, hk] using h1
    · rw [setLoc_outside qs u 0 k hk]
      exact h k hk

/-- The coordinates of `G v` on the fibre of `z`, in terms of `v` on the basis states of the
fibre: the gate acts on the local index only. -/
theorem Contr_apply_fiber (n : ℕ) (g : Gate ℂ) (hq : g.qubits.Nodup) (hqn : ∀ q ∈ g.qubits, q < n)
    (v : (Fin n → Bool) → ℂ) (z : Fin n → Bool) (u : ℕ) (hu : u < 2 ^ g.qubits.length) :
    Matrix.mulVec (gateMat ℂ n g) v (setLoc g.qubits z u) =
      ∑ w ∈ Finset.range (2 ^ g.qubits.length), g.entry u w * v (setLoc g.qubits z w) := by
  have h1 : localIdx g.qubits (setLoc g.qubits z u) = u := localIdx_setLoc g.qubits hq hqn z u hu
  have hA : ∀ x : Fin n → Bool,
      (if ∀ i : Fin n, (i : ℕ) ∉ g.qubits → (setLoc g.qubits z u) i = x i then (1 : ℂ) else 0) *
        g.entry (localIdx g.qubits (setLoc g.qubits z u)) (localIdx g.qubits x) * v x
      = if (∀ i : Fin n, (i : ℕ) ∉ g.qubits → x i = z i) then
          g.entry u (localIdx g.qubits x) * v x else 0 := by
    intro x
    rw [h1]
    have hc : (∀ i : Fin n, (i : ℕ) ∉ g.qubits → (setLoc g.qubits z u) i = x i) ↔
        (∀ i : Fin n, (i : ℕ) ∉ g.qubits → x i = z i) := by
      refine forall_congr' fun i => imp_congr_right fun hi => ?_
      rw [setLoc_outside g.qubits z u i hi]
      exact eq_comm
    by_cases hx : ∀ i : Fin n, (i : ℕ) ∉ g.qubits → x i = z i
    · rw [if_pos (hc.mpr hx), if_pos hx]; ring
    · rw [if_neg (fun h => hx (hc.mp h)), if_neg hx]; ring
  simp only [Matrix.mulVec, dotProduct, gateMat_apply]
  refine (Finset.sum_congr rfl fun x _ => hA x).trans ?_
  rw [← Finset.sum_filter]
  refine Eq.trans (sum_split (n := n) g.qubits hq hqn
    (fun x : Fin n → Bool => g.entry u (localIdx g.qubits x) * v x) z).symm ?_
  refine Finset.sum_congr rfl fun w hw => ?_
  show g.entry u (localIdx g.qubits (setLoc g.qubits z w)) * v (setLoc g.qubits z w) =
    g.entry u w * v (setLoc g.qubits z w)
  rw [localIdx_setLoc g.qubits hq hqn z w (Finset.mem_range.mp hw)]

/-- On each fibre of the projection, the gate does not increase the squared norm. -/
theorem Contr_fiber (n : ℕ) (g : Gate ℂ) (hq : g.qubits.Nodup) (hqn : ∀ q ∈ g.qubits, q < n)
    (hg : IsContraction g) (v : (Fin n → Bool) → ℂ) (z : Fin n → Bool) :
    ∑ y ∈ Finset.univ.filter (fun u : Fin n → Bool => ∀ i : Fin n, (i : ℕ) ∉ g.qubits → u i = z i),
        ‖Matrix.mulVec (gateMat ℂ n g) v y‖ ^ 2 ≤
      ∑ x ∈ Finset.univ.filter (fun u : Fin n → Bool => ∀ i : Fin n, (i : ℕ) ∉ g.qubits → u i = z i),
        ‖v x‖ ^ 2 := by
  rw [← sum_split (n := n) g.qubits hq hqn (fun y => ‖Matrix.mulVec (gateMat ℂ n g) v y‖ ^ 2) z,
    ← sum_split (n := n) g.qubits hq hqn (fun x => ‖v x‖ ^ 2) z]
  have hmv : ∀ u ∈ Finset.range (2 ^ g.qubits.length),
      ‖Matrix.mulVec (gateMat ℂ n g) v (setLoc g.qubits z u)‖ ^ 2 =
        ‖∑ w ∈ Finset.range (2 ^ g.qubits.length), g.entry u w * v (setLoc g.qubits z w)‖ ^ 2 :=
    fun u hu => by rw [Contr_apply_fiber n g hq hqn v z u (Finset.mem_range.mp hu)]
  rw [Finset.sum_congr rfl hmv]
  simp only [Finset.sum_range]
  exact hg (fun w : Fin g.dim => v (setLoc g.qubits z (w : ℕ)))

/-- The class of `j` under the projection: the sum over it is bounded by the sum of `v` over it. -/
theorem Contr_class (n : ℕ) (g : Gate ℂ) (hq : g.qubits.Nodup) (hqn : ∀ q ∈ g.qubits, q < n)
    (hg : IsContraction g) (v : (Fin n → Bool) → ℂ) (j : Fin n → Bool) :
    ∑ y ∈ Finset.univ.filter (fun y => setLoc g.qubits y 0 = j),
        ‖Matrix.mulVec (gateMat ℂ n g) v y‖ ^ 2 ≤
      ∑ x ∈ Finset.univ.filter (fun x => setLoc g.qubits x 0 = j), ‖v x‖ ^ 2 := by
  by_cases hj : setLoc g.qubits j 0 = j
  · have hf : Finset.univ.filter (fun y => setLoc g.qubits y 0 = j) =
        Finset.univ.filter (fun u : Fin n → Bool => ∀ i : Fin n, (i : ℕ) ∉ g.qubits → u i = j i) :=
      Finset.filter_congr fun y _ => Contr_proj_iff n g.qubits j hj y
    rw [hf]
    exact Contr_fiber n g hq hqn hg v j
  · have hE : Finset.univ.filter (fun y => setLoc g.qubits y 0 = j) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro y _ hy
      apply hj
      rw [← hy]
      exact Contr_proj_idem n g.qubits y
    rw [hE]
    simp

theorem opB_gateMat (n : ℕ) (g : Gate ℂ) (hq : g.qubits.Nodup) (hn : ∀ q ∈ g.qubits, q < n)
    (hm : g.mat.length = 4 ^ g.arity) (hg : IsContraction g) : OpB 1 (gateMat ℂ n g) := by
  unfold OpB
  intro v
  rw [one_pow, one_mul]
  calc ∑ y, ‖Matrix.mulVec (gateMat ℂ n g) v y‖ ^ 2
      = ∑ j, ∑ y ∈ Finset.univ.filter (fun y => setLoc g.qubits y 0 = j),
          ‖Matrix.mulVec (gateMat ℂ n g) v y‖ ^ 2 :=
        (Finset.sum_fiberwise Finset.univ (fun y => setLoc g.qubits y 0)
          (fun y => ‖Matrix.mulVec (gateMat ℂ n g) v y‖ ^ 2)).symm
    _ ≤ ∑ j, ∑ x ∈ Finset.univ.filter (fun x => setLoc g.qubits x 0 = j), ‖v x‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => Contr_class n g hq hn hg v j
    _ = ∑ x, ‖v x‖ ^ 2 :=
        Finset.sum_fiberwise Finset.univ (fun y => setLoc g.qubits y 0) (fun x => ‖v x‖ ^ 2)

end RingCSP.Circ
