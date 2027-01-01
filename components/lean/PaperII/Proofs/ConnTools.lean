/-
Shared tools for the batch 3 reduction proofs of cor:steiner-cost-values, cor:oct,
cor:connected-separators, cor:connected-local, cor:connected-H-free and cor:sigma-rho-dense.

* `absorb`: `x ≤ K S^d` and `S ≥ 2` give `x ≤ S^{d+K}` (constants into exponents).
* `phi_eq_sum`: `Φ` as a sum over all assignments of an indicator times the weight.
* `sum_eq_of_section`: a sum over a type equals a sum over a smaller type mapped injectively into
  it, if the summand vanishes off the image.
* `kInd_eq_one_iff`: `k(G[U]) = 1` iff `G[U]` is connected.
* `boolEquiv`: `(Fin n → Bool) ≃ Finset (Fin n)`.
-/
import PaperII.Spec.Batch3

namespace PaperII.ConnTools

open PaperII PaperII.Batch1 PaperII.Batch2 PaperII.Batch3

lemma absorb {x K S d : ℕ} (hS : 2 ≤ S) (h : x ≤ K * S ^ d) : x ≤ S ^ (d + K) := by
  have hK : K ≤ S ^ K := by
    calc K ≤ 2 ^ K := (Nat.lt_two_pow_self).le
      _ ≤ S ^ K := Nat.pow_le_pow_left hS K
  calc x ≤ K * S ^ d := h
    _ ≤ S ^ K * S ^ d := Nat.mul_le_mul_right _ hK
    _ = S ^ (d + K) := by rw [← pow_add, add_comm]

lemma size_le_self (x : ℕ) : Nat.size x ≤ x := by
  rw [Nat.size_le]; exact Nat.lt_two_pow_self

lemma ratBits_zero : ratBits 0 = 2 := by decide

lemma ratBits_one : ratBits 1 = 3 := by decide

lemma ratBits_ite01 (p : Prop) [Decidable p] : ratBits (if p then (1 : ℚ) else 0) ≤ 3 := by
  split_ifs <;> decide

/-- Bound on the table part of a constraint whose values all have at most `b` bits. -/
lemma table_le {nX : ℕ} (c : BoolConstraint nX ℚ) (b : ℕ) (h : ∀ x, ratBits (c.f x) ≤ b) :
    ∑ x : c.scope → Bool, ratBits (c.f x) ≤ 2 ^ c.scope.card * b := by
  calc ∑ x : c.scope → Bool, ratBits (c.f x) ≤ ∑ _x : c.scope → Bool, b :=
        Finset.sum_le_sum fun x _ => h x
    _ = 2 ^ c.scope.card * b := by simp [Finset.card_univ]

lemma boolConsLen_le {nX : ℕ} (c : BoolConstraint nX ℚ) (B b : ℕ) (hB : c.scope.card ≤ B)
    (h : ∀ x, ratBits (c.f x) ≤ b) : boolConsLen c ≤ B * (nX + 1) + 2 ^ B * b := by
  unfold boolConsLen
  have h1 := table_le c b h
  have h2 : 2 ^ c.scope.card ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB
  have h3 : Nat.size nX ≤ nX := size_le_self nX
  have h4 : c.scope.card * (Nat.size nX + 1) ≤ B * (nX + 1) :=
    Nat.mul_le_mul hB (by omega)
  have h5 : 2 ^ c.scope.card * b ≤ 2 ^ B * b := Nat.mul_le_mul_right _ h2
  omega

lemma sum_map_le {α : Type} (l : List α) (f : α → ℕ) (b : ℕ) (h : ∀ x ∈ l, f x ≤ b) :
    (l.map f).sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := h a (List.mem_cons_self ..)
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [Nat.succ_mul]; omega

/-- `Φ` as a sum over all assignments. -/
lemma phi_eq_sum {t : ℕ} (A : VEData t) (s h : ℤ) (a : Fin t → ℤ) :
    A.Phi s h a = ∑ φ : Fin A.Dk.D.I.nX → Bool,
      if ((A.U φ).card : ℤ) = s ∧ (costOf A.κ (A.U φ) : ℤ) = h ∧
          (∀ i, (A.Dk.D.kSel φ i : ℤ) = a i) ∧ ∀ F ∈ A.F, (A.U φ ∩ F).Nonempty
      then A.Dk.weight φ else 0 := by
  classical
  unfold VEData.Phi
  rw [Finset.sum_filter]

lemma sum_eq_of_section {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] (ι : β → α)
    (hι : Function.Injective ι) (g : α → ℚ) (f : β → ℚ) (h0 : ∀ x, (∀ y, ι y ≠ x) → g x = 0)
    (h1 : ∀ y, g (ι y) = f y) : ∑ x, g x = ∑ y, f y := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι)) (fun x _ hx => h0 x
    (fun y hy => hx (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, hy⟩)))]
  rw [Finset.sum_image (fun x _ y _ h => hι h)]
  exact Finset.sum_congr rfl fun y _ => h1 y

lemma kInd_eq_one_iff {V : Type} (G : SimpleGraph V) (U : Set V) :
    kInd G U = 1 ↔ (G.induce U).Connected := by
  unfold kInd; exact SimpleGraph.card_connectedComponent_eq_one_iff

/-- Boolean assignments of `Fin n` and sets of `Fin n`. -/
def boolEquiv (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun φ := Finset.univ.filter fun v => φ v = true
  invFun U v := decide (v ∈ U)
  left_inv φ := by funext v; simp
  right_inv U := by ext v; simp

/-- A count of sets as a sum of indicators. -/
lemma card_filter_eq_sum {n : ℕ} (P : Finset (Fin n) → Prop) [DecidablePred P] :
    ((Finset.univ.filter P).card : ℚ) = ∑ U, if P U then 1 else 0 := by
  rw [Finset.card_filter]; push_cast; rfl

/-- The weight of a list-product of `0/1` values. -/
lemma prod_map_eq_ite {α : Type} (l : List α) (f : α → ℚ) (P : α → Prop) [DecidablePred P]
    (h : ∀ x ∈ l, f x = if P x then 1 else 0) :
    (l.map f).prod = if ∀ x ∈ l, P x then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.mem_cons, forall_eq_or_imp]
    rw [h a (List.mem_cons_self ..), ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
    by_cases ha : P a <;> by_cases hl : ∀ x ∈ l, P x <;> simp [ha, hl]

/-- A generic encoding bound for the instances of this batch: `N` bounds `|X|`, `t`, `n_i`, `|V|`
and the number of constraints, there are at most `N²` clauses, the constraints have arity `≤ B`
and values of at most `R` bits, costs are `≤ N^C`, and the family and `𝒞_k` are bounded
separately. -/
lemma encLen_bound {t : ℕ} (A : VEData t) (N B R C KF KC : ℕ) (hN : 1 ≤ N)
    (hX : A.Dk.D.I.nX ≤ N) (ht : t ≤ N) (hnv : ∀ i, A.Dk.D.nv i ≤ N) (hnV : A.nV ≤ N)
    (hcons : ∀ c ∈ A.Dk.D.I.cons, c.scope.card ≤ B ∧ ∀ x, ratBits (c.f x) ≤ R)
    (hlen : A.Dk.D.I.cons.length ≤ N) (hcl : A.Dk.D.clauses.length ≤ N ^ 2)
    (hκ : ∀ v, A.κ v ≤ N ^ C)
    (hF : (A.F.map fun F => F.card * (Nat.size A.nV + 1) + 1).sum ≤ KF * N ^ (C + 3))
    (hCk : (A.Dk.Ck.map boolConsLen).sum ≤ KC * N ^ (C + 3)) :
    A.encLen ≤ (2 * B + 2 ^ B * R + 16 + KF + KC) * N ^ (C + 3) := by
  have hsX : Nat.size A.Dk.D.I.nX ≤ N := (size_le_self _).trans hX
  have hp : ∀ a, a ≤ C + 3 → N ^ a ≤ N ^ (C + 3) := fun a h => Nat.pow_le_pow_right hN h
  have h1 : 1 ≤ N ^ (C + 3) := Nat.one_le_pow _ _ hN
  have hN1 : N ≤ N ^ (C + 3) := by simpa using hp 1 (by omega)
  have hN2 : N ^ 2 ≤ N ^ (C + 3) := hp 2 (by omega)
  have hN3 : N ^ 3 ≤ N ^ (C + 3) := hp 3 (by omega)
  have hNC : N * N ^ C ≤ N ^ (C + 3) := by rw [← pow_succ']; exact hp _ (by omega)
  -- constraints
  have hc1 : (A.Dk.D.I.cons.map boolConsLen).sum ≤ N * (B * (N + 1) + 2 ^ B * R) := by
    refine (sum_map_le _ _ _ fun c hc => boolConsLen_le c B R (hcons c hc).1 (hcons c hc).2).trans ?_
    refine Nat.mul_le_mul hlen (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _)
  have hc1' : N * (B * (N + 1) + 2 ^ B * R) ≤ (2 * B + 2 ^ B * R) * N ^ (C + 3) := by
    have e : N * (B * (N + 1) + 2 ^ B * R) ≤ (2 * B + 2 ^ B * R) * N ^ 2 := by
      have h2 : N ≤ N ^ 2 := by nlinarith
      have a1 := Nat.mul_le_mul_left B h2
      have a2 := Nat.mul_le_mul_left (2 ^ B * R) h2
      calc N * (B * (N + 1) + 2 ^ B * R) = B * N ^ 2 + B * N + 2 ^ B * R * N := by ring
        _ ≤ B * N ^ 2 + B * N ^ 2 + 2 ^ B * R * N ^ 2 := by omega
        _ = (2 * B + 2 ^ B * R) * N ^ 2 := by ring
    exact e.trans (Nat.mul_le_mul_left _ hN2)
  -- clauses
  have hc2 : A.Dk.D.clauses.length * (2 * Nat.size A.Dk.D.I.nX + 4) ≤ 6 * N ^ (C + 3) := by
    calc A.Dk.D.clauses.length * (2 * Nat.size A.Dk.D.I.nX + 4) ≤ N ^ 2 * (6 * N) :=
          Nat.mul_le_mul hcl (by omega)
      _ = 6 * N ^ 3 := by ring
      _ ≤ 6 * N ^ (C + 3) := Nat.mul_le_mul_left _ hN3
  -- graphs
  have hc3 : ∑ i, (A.Dk.D.nv i + A.Dk.D.nv i ^ 2 + A.Dk.D.nv i * (Nat.size A.Dk.D.I.nX + 1)) ≤
      4 * N ^ (C + 3) := by
    calc ∑ i, (A.Dk.D.nv i + A.Dk.D.nv i ^ 2 + A.Dk.D.nv i * (Nat.size A.Dk.D.I.nX + 1))
        ≤ ∑ _i : Fin t, (N + N ^ 2 + N * (N + 1)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := hnv i
          have : A.Dk.D.nv i ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left this 2
          have : A.Dk.D.nv i * (Nat.size A.Dk.D.I.nX + 1) ≤ N * (N + 1) :=
            Nat.mul_le_mul (hnv i) (by omega)
          omega
      _ = t * (N + N ^ 2 + N * (N + 1)) := by simp
      _ ≤ N * (N + N ^ 2 + N * (N + 1)) := Nat.mul_le_mul_right _ ht
      _ ≤ 4 * N ^ 3 := by nlinarith
      _ ≤ 4 * N ^ (C + 3) := Nat.mul_le_mul_left _ hN3
  have hc4 : A.nV * (Nat.size A.Dk.D.I.nX + 1) ≤ 2 * N ^ (C + 3) := by
    calc A.nV * (Nat.size A.Dk.D.I.nX + 1) ≤ N * (2 * N) := Nat.mul_le_mul hnV (by omega)
      _ = 2 * N ^ 2 := by ring
      _ ≤ 2 * N ^ (C + 3) := Nat.mul_le_mul_left _ hN2
  have hc5 : ∑ v, Nat.size (A.κ v) ≤ N ^ (C + 3) := by
    calc ∑ v, Nat.size (A.κ v) ≤ ∑ _v : Fin A.nV, N ^ C :=
          Finset.sum_le_sum fun v _ => (size_le_self _).trans (hκ v)
      _ = A.nV * N ^ C := by simp
      _ ≤ N * N ^ C := Nat.mul_le_mul_right _ hnV
      _ ≤ N ^ (C + 3) := hNC
  have henc : A.encLen = (t + A.Dk.D.I.nX + (A.Dk.D.I.cons.map boolConsLen).sum +
      A.Dk.D.clauses.length * (2 * Nat.size A.Dk.D.I.nX + 4) +
      ∑ i, (A.Dk.D.nv i + A.Dk.D.nv i ^ 2 + A.Dk.D.nv i * (Nat.size A.Dk.D.I.nX + 1))) +
      (A.Dk.Ck.map boolConsLen).sum + A.nV * (Nat.size A.Dk.D.I.nX + 1) + 1 +
      (A.F.map fun F => F.card * (Nat.size A.nV + 1) + 1).sum + ∑ v, Nat.size (A.κ v) := rfl
  rw [henc]
  have : t + A.Dk.D.I.nX ≤ 2 * N ^ (C + 3) := by omega
  nlinarith

end PaperII.ConnTools
