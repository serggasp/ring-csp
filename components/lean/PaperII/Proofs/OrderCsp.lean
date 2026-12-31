/-
Paper II, `thm:order-csp`, reduction form: proof of `PaperII.Batch2.ThmOrderCspR`.
Does not depend on `TandonHyp`.

Informal proof (main.tex): add the comparisons of `ℋ` to `𝒞` as order-invariant `0/1`
constraints; then the sum over surjections is `Z_j` of lem:surjections, and `Z(𝓘^{(i)})` is the
box sum of lem:surjections. The box `{0, …, i-1}` lies in `{0, …, n-1}`, so the degree bound and
the encoding bound pass from `𝓘^{(n)}` to `𝓘^{(i)}` (take `c' = c`).
-/
import PaperII.Spec.Batch2
import PaperII.Proofs.Surjections

namespace PaperII.Batch2.Proofs.OrderCsp

open PaperII PaperII.Batch1 PaperII.Batch2 Polynomial Finset

variable {R : Type} [CommRing R] {n : ℕ}

/-- The truth of a comparison on its two variables, read off an assignment of a scope that
contains them. -/
def cmpTest (h : Comparison n) (b : ({h.x, h.x'} : Finset (Fin n)) → ℤ) : Prop :=
  if h.strict then b ⟨h.x, by simp⟩ < b ⟨h.x', by simp⟩ else b ⟨h.x, by simp⟩ ≤ b ⟨h.x', by simp⟩

instance (h : Comparison n) (b : ({h.x, h.x'} : Finset (Fin n)) → ℤ) : Decidable (cmpTest h b) := by
  unfold cmpTest; split <;> infer_instance

/-- A comparison as an order-invariant `0/1` constraint. -/
def cmpCons (h : Comparison n) : OrderConstraint n R :=
  ⟨{h.x, h.x'}, fun b => if cmpTest h b then 1 else 0, by
    intro a a' hs
    have e1 := hs ⟨h.x, by simp⟩ ⟨h.x', by simp⟩
    have e2 := hs ⟨h.x', by simp⟩ ⟨h.x, by simp⟩
    unfold cmpTest
    by_cases hst : h.strict = true
    · simp only [hst, ↓reduceIte]
      exact if_congr e1 rfl rfl
    · simp only [hst, Bool.false_eq_true, ↓reduceIte]
      have : a ⟨h.x, by simp⟩ ≤ a ⟨h.x', by simp⟩ ↔ a' ⟨h.x, by simp⟩ ≤ a' ⟨h.x', by simp⟩ := by
        rw [← not_lt, ← not_lt, e2]
      exact if_congr this rfl rfl⟩

lemma cmpCons_f (h : Comparison n) (v : Fin n → ℤ) :
    (cmpCons h : OrderConstraint n R).f (fun x => v x) = if h.holds v then 1 else 0 := by
  have : cmpTest h (fun x => v x) ↔ h.holds v := by
    unfold cmpTest Comparison.holds; exact Iff.rfl
  simp only [cmpCons]
  exact if_congr this rfl rfl

lemma prod_ite {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] :
    (l.map fun a => if p a then (1 : R) else 0).prod = if ∀ a ∈ l, p a then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.mem_cons, forall_eq_or_imp]
    by_cases ha : p a <;> by_cases hl : ∀ a ∈ l, p a <;> simp [ha, hl]

variable (A : OrderCspData)

/-- The constraints of lem:surjections: `𝒞` and the comparisons of `ℋ`. -/
noncomputable def cs : List (OrderConstraint A.n (Polynomial ℚ)) := A.C ++ A.H.map cmpCons

lemma prod_cs (v : Fin A.n → ℤ) :
    ((cs A).map fun c => c.f fun x => v x).prod =
      (A.C.map fun c => c.f fun x => v x).prod * if ∀ h ∈ A.H, h.holds v then 1 else 0 := by
  unfold cs
  rw [List.map_append, List.prod_append, List.map_map, ← prod_ite]
  congr 2

lemma weight_boxInst (i : ℕ) (v : Fin A.n → ℤ) :
    (A.boxInst i).weight v = ((cs A).map fun c => c.f fun x => v x).prod := by
  show (A.H.map fun c => if c.holds v then (1 : ℚ[X]) else 0).prod *
    (A.C.map fun c => c.f fun x => v x).prod = _
  rw [prod_cs, prod_ite, mul_comm]

lemma surjSum_eq (j : ℕ) : A.surjSum j = surjZ (cs A) j := by
  unfold OrderCspData.surjSum surjZ
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [prod_cs A (fun x => ((a x : ℕ) : ℤ))]
  by_cases hs : Function.Surjective a <;> by_cases hh : ∀ h ∈ A.H, h.holds fun x => ((a x : ℕ) : ℤ)
    <;> simp [hs, hh]

lemma boxZ_zero (hn : 1 ≤ A.n) : boxZ (cs A) 0 = 0 := by
  unfold boxZ
  have : IsEmpty (Fin A.n → Fin 0) := by
    refine ⟨fun f => ?_⟩
    exact (f ⟨0, hn⟩).elim0
  simp

lemma Z_boxInst_zero (hn : 1 ≤ A.n) : (A.boxInst 0).Z = 0 := by
  unfold OrderInst.Z OrderInst.assignments
  have : Fintype.piFinset (fun x : Fin (A.boxInst 0).n0 =>
      Finset.Icc ((A.boxInst 0).lo x : ℤ) ((A.boxInst 0).hi x)) = ∅ := by
    rw [Fintype.piFinset_eq_empty]
    refine ⟨⟨0, hn⟩, ?_⟩
    simp [OrderCspData.boxInst]
  rw [this, Finset.sum_empty]

lemma boxZ_eq (i : ℕ) (hi : 1 ≤ i) : boxZ (cs A) i = (A.boxInst i).Z := by
  unfold boxZ OrderInst.Z OrderInst.assignments
  have hi0 : i ≠ 0 := by omega
  symm
  refine Finset.sum_bij' (fun v _ => fun x => (⟨(v x).toNat, ?_⟩ : Fin i))
    (fun a _ => fun x => ((a x : ℕ) : ℤ)) ?_ ?_ ?_ ?_ ?_
  · have := (Fintype.mem_piFinset.1 ‹_›) x
    simp only [OrderCspData.boxInst, hi0, ite_false, Finset.mem_Icc] at this
    omega
  · intro v _; exact Finset.mem_univ _
  · intro a _
    rw [Fintype.mem_piFinset]
    intro x
    simp only [OrderCspData.boxInst, hi0, ite_false, Finset.mem_Icc]
    have := (a x).isLt
    omega
  · intro v hv
    funext x
    have := (Fintype.mem_piFinset.1 hv) x
    simp only [OrderCspData.boxInst, hi0, ite_false, Finset.mem_Icc] at this
    simp only
    omega
  · intro a _
    funext x
    simp
  · intro v hv
    refine (weight_boxInst A i v).trans ?_
    congr 1
    refine List.map_congr_left fun c _ => ?_
    congr 1
    funext x
    have := (Fintype.mem_piFinset.1 hv) (x : Fin A.n)
    simp only [OrderCspData.boxInst, hi0, ite_false, Finset.mem_Icc] at this
    simp only
    omega

lemma box_sub (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ A.n) (s : Finset (Fin A.n)) :
    Fintype.piFinset (fun x : ↥s => Finset.Icc (((A.boxInst i).lo (x : Fin A.n) : ℕ) : ℤ) ((A.boxInst i).hi (x : Fin A.n)))
      ⊆ Fintype.piFinset (fun x : ↥s =>
          Finset.Icc (((A.boxInst A.n).lo (x : Fin A.n) : ℕ) : ℤ) ((A.boxInst A.n).hi (x : Fin A.n))) := by
  intro a ha
  rw [Fintype.mem_piFinset] at ha ⊢
  intro x
  have := ha x
  simp only [OrderCspData.boxInst, Finset.mem_Icc] at this ⊢
  split_ifs at this ⊢ <;> omega

lemma encLen_le (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ A.n) :
    OrderInst.encLenBy polyBits (A.boxInst i) ≤ A.encLen := by
  unfold OrderCspData.encLen OrderInst.encLenBy
  have h1 : ∀ x : Fin A.n, Nat.size ((A.boxInst i).lo x) + Nat.size ((A.boxInst i).hi x) ≤
      Nat.size ((A.boxInst A.n).lo x) + Nat.size ((A.boxInst A.n).hi x) := by
    intro x
    simp only [OrderCspData.boxInst]
    simp only [show A.n ≠ 0 by omega, show i ≠ 0 by omega, ↓reduceIte]
    exact add_le_add le_rfl (Nat.size_le_size (by omega))
  have h2 := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset (Fin A.n))) => h1 x
  have h3 : (A.C.map fun (c : OrderConstraint A.n ℚ[X]) => c.scope.card * (Nat.size A.n + 1) +
      ∑ a ∈ Fintype.piFinset (fun x : ↥c.scope =>
        Finset.Icc (((A.boxInst i).lo (x : Fin A.n) : ℕ) : ℤ) ((A.boxInst i).hi (x : Fin A.n))),
          polyBits (c.f a)).sum ≤
      (A.C.map fun (c : OrderConstraint A.n ℚ[X]) => c.scope.card * (Nat.size A.n + 1) +
      ∑ a ∈ Fintype.piFinset (fun x : ↥c.scope =>
        Finset.Icc (((A.boxInst A.n).lo (x : Fin A.n) : ℕ) : ℤ) ((A.boxInst A.n).hi (x : Fin A.n))),
          polyBits (c.f a)).sum := by
    refine List.sum_le_sum fun c _ => ?_
    exact add_le_add le_rfl (Finset.sum_le_sum_of_subset (box_sub A i hi hin c.scope))
  exact add_le_add (add_le_add (add_le_add le_rfl h2) le_rfl) h3

/-- **thm:order-csp**, reduction. -/
theorem thmOrderCspR : ThmOrderCspR := by
  intro B C c hB hC
  refine ⟨c, fun A hscope hdeg henc j hj hjn => ?_⟩
  have hn : 1 ≤ A.n := le_trans hj hjn
  refine ⟨?_, Z_boxInst_zero A hn, fun i hi => ?_⟩
  · rw [surjSum_eq, PaperII.Proofs.Surjections.surj_eq (cs A) j (by omega)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; rw [boxZ_zero A hn, Z_boxInst_zero A hn]
    · rw [boxZ_eq A i hpos]
  · rw [Finset.mem_Icc] at hi
    have hin : i ≤ A.n := le_trans hi.2 hjn
    refine ⟨⟨fun x => ?_, hscope⟩, ?_, ?_, rfl, rfl, rfl⟩
    · show i - 1 ≤ A.n ^ C
      calc i - 1 ≤ A.n := by omega
        _ ≤ A.n ^ C := Nat.le_self_pow (by omega) _
    · intro g hg a ha
      exact hdeg g hg a (box_sub A i hi.1 hin g.scope ha)
    · exact (encLen_le A i hi.1 hin).trans henc

end PaperII.Batch2.Proofs.OrderCsp

#print axioms PaperII.Batch2.Proofs.OrderCsp.thmOrderCspR
