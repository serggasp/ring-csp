/-
Proof of `cor:tutte`, reduction form (`PaperII.Batch2.CorTutteR`). Does not depend on `TandonHyp`.

* (a) Boolean assignments of the edge variables are the edge sets `A` (`φ ↦ {e : φ e}`); the
  weight is `Π_{e ∈ A} ω_e` and `k(φ) = k(A)`.
* (b) `[y^i] Z_G(y, (j)_e) = Σ_{A : k(A) = i} j^{|A|}`, and `Σ_j ν_{h,j} j^s = 1[h = s]`
  (`SizeCostProof.nu_sum`); for `h > m` both sides vanish.
* (c) regroup the sum defining `T(G;x,y)` by `(k(A), |A|)`, with `k(A) ≤ n` and `|A| ≤ m`.
-/
import PaperII.Spec.Batch2
import PaperII.Proofs.SizeCost

namespace PaperII.Batch2.TutteProof

open PaperII PaperII.Batch1 Polynomial

variable {n : ℕ} (G : Multigraph n)

/-- At most `n` components. -/
lemma k_le (A : Finset (Fin G.m)) : G.k A ≤ n := by
  unfold Multigraph.k kGraph
  have := Nat.card_le_card_of_surjective (G.spanning A).connectedComponentMk
    (fun c => c.exists_rep)
  simpa using this

lemma weight_weightData (ω : Fin G.m → ℚ) (φ : Fin G.m → Bool) :
    (weightData G ω).I.weight φ = ∏ e ∈ Finset.univ.filter (fun e => φ e = true), ω e := by
  unfold BoolInst.weight weightData
  simp only [List.map_map]
  rw [Finset.prod_filter, ← List.prod_ofFn]
  · congr 1
    rw [List.ofFn_eq_map]
    refine List.map_congr_left fun e _ => ?_
    simp [unaryC]

lemma kSel_weightData (ω : Fin G.m → ℚ) (φ : Fin G.m → Bool) :
    (weightData G ω).kSel φ = G.k (Finset.univ.filter fun e => φ e = true) := rfl

/-- The bijection between Boolean assignments of the edges and edge sets. -/
lemma filter_bijective :
    Function.Bijective (fun φ : Fin G.m → Bool => Finset.univ.filter fun e => φ e = true) := by
  constructor
  · intro φ ψ h
    funext e
    have := congrArg (e ∈ ·) h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at this
    cases hφ : φ e <;> cases hψ : ψ e <;> simp_all
  · intro A
    exact ⟨fun e => decide (e ∈ A), by ext e; simp⟩

lemma part_a (ω : Fin G.m → ℚ) :
    multiTutte G Polynomial.X (fun e => Polynomial.C (ω e)) = (weightData G ω).poly := by
  unfold multiTutte SelEdgeData.poly
  symm
  refine Fintype.sum_bijective _ (filter_bijective G) _ _ fun φ => ?_
  rw [weight_weightData, kSel_weightData, map_prod, mul_comm]

lemma coeff_multiTutte_const (j : ℚ) (i : ℕ) :
    (multiTutte G Polynomial.X (fun _ => Polynomial.C j)).coeff i =
      ∑ A : Finset (Fin G.m), if G.k A = i then j ^ A.card else 0 := by
  unfold multiTutte
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.prod_const, ← Polynomial.C_pow, mul_comm, Polynomial.coeff_C_mul_X_pow]
  by_cases h : G.k A = i
  · simp [h]
  · simp [h, Ne.symm h]

lemma part_b (i h : ℕ) : (tutteCount G i h : ℚ) =
    ∑ j ∈ Finset.Icc 1 (G.m + 1),
      nu G.m h j * (multiTutte G Polynomial.X (fun _ => Polynomial.C (j : ℚ))).coeff i := by
  simp_rw [coeff_multiTutte_const, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold tutteCount
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hA : A.card ≤ G.m := by simpa using Finset.card_le_univ A
  by_cases hk : G.k A = i
  · simp only [hk, true_and, ite_true]
    by_cases hh : h ≤ G.m
    · rw [SizeCostProof.nu_sum G.m h A.card hh hA]
      by_cases e : A.card = h
      · simp [e]
      · simp [e, Ne.symm e]
    · have : ∀ j, nu G.m h j = 0 := fun j => by unfold nu; simp [hh]
      have hne : A.card ≠ h := by omega
      simp [this, hne]
  · simp [hk]

lemma part_c : tutte G = ∑ i ∈ Finset.range (n + 1), ∑ h ∈ Finset.range (G.m + 1),
      (tutteCount G i h : MvPolynomial (Fin 2) ℤ) *
        (MvPolynomial.X 0 - 1) ^ (i - G.k Finset.univ) * (MvPolynomial.X 1 - 1) ^ (h + i - n) := by
  have key : ∀ i h, (tutteCount G i h : MvPolynomial (Fin 2) ℤ) *
      (MvPolynomial.X 0 - 1) ^ (i - G.k Finset.univ) * (MvPolynomial.X 1 - 1) ^ (h + i - n) =
      ∑ A : Finset (Fin G.m), if G.k A = i ∧ A.card = h then
        (MvPolynomial.X 0 - 1) ^ (G.k A - G.k Finset.univ) *
          (MvPolynomial.X 1 - 1) ^ (A.card + G.k A - n) else 0 := by
    intro i h
    unfold tutteCount
    rw [Finset.card_filter]; push_cast; rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => ?_
    split_ifs with hA
    · obtain ⟨rfl, rfl⟩ := hA; simp
    · simp
  simp_rw [key]
  unfold tutte
  conv_rhs => arg 2; ext i; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  symm
  have hA : A.card < G.m + 1 := by have := Finset.card_le_univ A; simp at this; omega
  have hk : G.k A < n + 1 := Nat.lt_succ_of_le (k_le G A)
  rw [Finset.sum_eq_single (G.k A)]
  · rw [Finset.sum_eq_single A.card]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hn; exact absurd (Finset.mem_range.2 hA) hn
  · intro b _ hb
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [Ne.symm hb]
  · intro hn; exact absurd (Finset.mem_range.2 hk) hn

lemma totalWidth_weightData (ω : Fin G.m → ℚ) : (weightData G ω).I.totalWidth = G.m := by
  unfold BoolInst.totalWidth weightData
  simp only [List.map_map]
  rw [List.map_congr_left (g := fun _ => 1) (fun e _ => by simp [unaryC])]
  simp [Multigraph.m]

end TutteProof

open TutteProof in
theorem corTutteR : CorTutteR := by
  intro n G ω
  refine ⟨⟨part_a G ω, ?_, ?_, ?_⟩, part_b G, part_c G⟩
  · intro x
    left
    exact ⟨unaryC x (ω x) 1, List.mem_map.2 ⟨x, List.mem_finRange x, rfl⟩, by simp [unaryC]⟩
  · intro c hc
    obtain ⟨e, _, rfl⟩ := List.mem_map.1 hc
    exact (Finset.card_singleton _).le
  · unfold SelEdgeData.S
    rw [totalWidth_weightData]
    simp [weightData, Multigraph.m]
    omega

end PaperII.Batch2

#print axioms PaperII.Batch2.corTutteR
