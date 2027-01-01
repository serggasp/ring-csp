/-
Paper II, `lem:surjections` (Tandon): proof of `PaperII.Batch1.LemSurjections`.

Informal proof (main.tex): group the maps `a : V → {0, …, q-1}` by their set `J` of values; the
increasing bijection `J → {0, …, |J|-1}` turns `a` into a surjection with the same order type,
hence the same weight. The second identity is binomial inversion.
-/
import PaperII.Spec.Batch1

namespace PaperII.Proofs.Surjections

open PaperII PaperII.Batch1 Finset

variable {R : Type} [CommRing R] {n : ℕ}

/-- The weight `Π_c f_c(a|_{S_c})` of a map `a : Fin n → Fin q`. -/
def wt (cs : List (OrderConstraint n R)) {q : ℕ} (a : Fin n → Fin q) : R :=
  (cs.map fun c => c.f fun x => ((a x : ℕ) : ℤ)).prod

/-- Composing with an order embedding does not change the weight (order-invariance). -/
lemma wt_comp (cs : List (OrderConstraint n R)) {j q : ℕ} (e : Fin j ↪o Fin q)
    (b : Fin n → Fin j) : wt cs (fun x => e (b x)) = wt cs b := by
  unfold wt
  congr 1
  apply List.map_congr_left
  intro c _
  apply c.inv
  intro x x'
  simp only [Nat.cast_lt, Fin.val_fin_lt, e.lt_iff_lt]

/-- No surjection from `Fin n` onto `Fin j` for `j > n`. -/
lemma surjZ_eq_zero (cs : List (OrderConstraint n R)) {j : ℕ} (hj : n < j) :
    surjZ cs j = 0 := by
  unfold surjZ
  rw [Finset.sum_eq_zero]
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
  have := Fintype.card_le_of_surjective a ha
  simp at this
  omega

/-- The maps with set of values `J` contribute `Z_{|J|}`. -/
lemma fiber_sum (cs : List (OrderConstraint n R)) {q : ℕ} (J : Finset (Fin q)) :
    ∑ a ∈ univ.filter (fun a : Fin n → Fin q => univ.image a = J), wt cs a = surjZ cs J.card := by
  classical
  set e := J.orderEmbOfFin rfl
  unfold surjZ
  symm
  refine Finset.sum_bij (fun b _ => fun x => e (b x)) ?_ ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩; exact J.orderEmbOfFin_mem rfl _
    · intro hy
      have : y ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hy
      obtain ⟨i, rfl⟩ := this
      obtain ⟨x, rfl⟩ := hb i
      exact ⟨x, rfl⟩
  · intro b₁ _ b₂ _ h
    funext x
    exact e.injective (congrFun h x)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have hmem : ∀ x, a x ∈ Set.range e := by
      intro x; rw [Finset.range_orderEmbOfFin, ← ha]; simp
    choose b hb using hmem
    refine ⟨b, ?_, funext hb⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    have : e i ∈ (univ.image a : Finset (Fin q)) := by rw [ha]; exact J.orderEmbOfFin_mem rfl _
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at this
    obtain ⟨x, hx⟩ := this
    exact ⟨x, e.injective (by rw [hb x, hx])⟩
  · intro b _
    exact (wt_comp cs e b).symm

/-- First identity of `lem:surjections`. -/
theorem box_eq (cs : List (OrderConstraint n R)) (q : ℕ) :
    boxZ cs q = ∑ j ∈ range (n + 1), (q.choose j : R) * surjZ cs j := by
  classical
  have h1 : boxZ cs q = ∑ J : Finset (Fin q), surjZ cs J.card := by
    unfold boxZ
    rw [← Finset.sum_fiberwise (s := univ) (g := fun a : Fin n → Fin q => univ.image a)]
    refine Finset.sum_congr rfl fun J _ => ?_
    exact fiber_sum cs J
  have h2 : ∑ J : Finset (Fin q), surjZ cs J.card
      = ∑ j ∈ range (q + 1), (q.choose j : R) * surjZ cs j := by
    rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card]
    simp [nsmul_eq_mul]
  rw [h1, h2]
  have key : ∀ N, q ≤ N → n ≤ N →
      ∑ j ∈ range (N + 1), (q.choose j : R) * surjZ cs j
        = ∑ j ∈ range (q + 1), (q.choose j : R) * surjZ cs j ∧
      ∑ j ∈ range (N + 1), (q.choose j : R) * surjZ cs j
        = ∑ j ∈ range (n + 1), (q.choose j : R) * surjZ cs j := by
    intro N hq hn
    constructor
    · symm
      apply Finset.sum_subset
      · intro j; simp only [Finset.mem_range]; omega
      · intro j _ hj
        simp only [Finset.mem_range, not_lt] at hj
        rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    · symm
      apply Finset.sum_subset
      · intro j; simp only [Finset.mem_range]; omega
      · intro j _ hj
        simp only [Finset.mem_range, not_lt] at hj
        rw [surjZ_eq_zero cs (by omega)]; simp
  obtain ⟨k1, k2⟩ := key (q + n) (by omega) (by omega)
  rw [← k1, k2]

/-- `(-1)^(N-l) = (-1)^N (-1)^l` for `l ≤ N`. -/
lemma neg_one_pow_sub {N l : ℕ} (h : l ≤ N) :
    ((-1 : ℤ) ^ (N - l)) = (-1) ^ N * (-1) ^ l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, mul_comm ((-1 : ℤ) ^ l), mul_assoc, ← pow_add,
    ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]

/-- `Σ_{l ≤ N} (-1)^{N-l} C(N,l) = [N = 0]`. -/
lemma alt_sum (N : ℕ) :
    ∑ l ∈ range (N + 1), ((-1 : ℤ) ^ (N - l) * N.choose l) = if N = 0 then 1 else 0 := by
  have : ∑ l ∈ range (N + 1), ((-1 : ℤ) ^ (N - l) * N.choose l)
      = (-1) ^ N * ∑ l ∈ range (N + 1), ((-1 : ℤ) ^ l * N.choose l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [neg_one_pow_sub (by simp at hl; omega)]; ring
  rw [this, Int.alternating_sum_range_choose]
  split_ifs with h
  · subst h; simp
  · simp

/-- The inversion identity `Σ_i (-1)^{j-i} C(j,i) C(i,k) = [k = j]`. -/
lemma inversion (j k : ℕ) :
    ∑ i ∈ range (j + 1), ((-1 : ℤ) ^ (j - i) * j.choose i * i.choose k)
      = if k = j then 1 else 0 := by
  rcases lt_or_ge j k with hjk | hkj
  · rw [show (if k = j then (1 : ℤ) else 0) = 0 by split_ifs <;> omega]
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_range] at hi
    rw [Nat.choose_eq_zero_of_lt (n := i) (k := k) (by omega)]; simp
  · -- terms with `i < k` vanish; reindex `i = k + l`
    have hsplit : ∑ i ∈ range (j + 1), ((-1 : ℤ) ^ (j - i) * j.choose i * i.choose k)
        = ∑ l ∈ range (j - k + 1), ((-1 : ℤ) ^ (j - (k + l)) * j.choose (k + l) *
            (k + l).choose k) := by
      have hj : j + 1 = k + (j - k + 1) := by omega
      rw [hj, Finset.sum_range_add]
      rw [Finset.sum_eq_zero (s := range k), zero_add]
      intro i hi
      simp only [Finset.mem_range] at hi
      rw [Nat.choose_eq_zero_of_lt hi]; simp
    rw [hsplit]
    have hterm : ∀ l ∈ range (j - k + 1),
        ((-1 : ℤ) ^ (j - (k + l)) * j.choose (k + l) * (k + l).choose k)
          = (j.choose k : ℤ) * ((-1 : ℤ) ^ ((j - k) - l) * (j - k).choose l) := by
      intro l hl
      have hc := Nat.choose_mul (n := j) (k := k + l) (s := k) (by omega)
      rw [Nat.add_sub_cancel_left] at hc
      rw [mul_assoc, ← Nat.cast_mul, hc, Nat.cast_mul, show j - (k + l) = j - k - l by omega]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, alt_sum]
    by_cases h : k = j
    · subst h; simp
    · rw [show (if j - k = 0 then (1 : ℤ) else 0) = 0 by split_ifs <;> omega]; simp [h]

/-- Second identity of `lem:surjections`. -/
theorem surj_eq (cs : List (OrderConstraint n R)) (j : ℕ) (hj : j ≤ n) :
    surjZ cs j = ∑ i ∈ range (j + 1), (-1 : R) ^ (j - i) * (j.choose i : R) * boxZ cs i := by
  simp_rw [box_eq cs, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ k ∈ range (n + 1),
      ∑ i ∈ range (j + 1), (-1 : R) ^ (j - i) * (j.choose i : R) * ((i.choose k : R) * surjZ cs k)
        = ((∑ i ∈ range (j + 1), ((-1 : ℤ) ^ (j - i) * j.choose i * i.choose k) : ℤ) : R)
            * surjZ cs k := by
    intro k _
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [Finset.sum_congr rfl this]
  simp_rw [inversion]
  simp only [Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  have hjn : j ∈ range (n + 1) := by simp; omega
  simp [hjn]

/-- **lem:surjections**. -/
theorem _root_.PaperII.Batch1.lemSurjections : PaperII.Batch1.LemSurjections := by
  intro R _ n _ cs
  exact ⟨box_eq cs, surj_eq cs⟩

#print axioms PaperII.Batch1.lemSurjections

end PaperII.Proofs.Surjections
