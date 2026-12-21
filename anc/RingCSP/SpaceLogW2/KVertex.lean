module

public import RingCSP.SpecSpaceLogW2
public import RingCSP.SpaceLogW.LinRateLogW

@[expose] public section

namespace RingCSP.SpaceLogW2

open RingCSPSpec RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecWRate RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2

open Classical in
/-- The pairs `(u, v)`, `u < v`, with `Q u v` (a list, for the clauses). -/
noncomputable def KVertex_pairs {n : ℕ} (Q : Fin n → Fin n → Prop) : List (Fin n × Fin n) :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ Q p.1 p.2).toList

theorem KVertex_mem_pairs {n : ℕ} {Q : Fin n → Fin n → Prop} {p : Fin n × Fin n} :
    p ∈ KVertex_pairs Q ↔ p.1 < p.2 ∧ Q p.1 p.2 := by
  classical
  simp [KVertex_pairs]

/-- The clauses of a (K) vertex problem: two literals per pair, all of length `2`. -/
noncomputable def KVertex_form {n : ℕ} (G : SimpleGraph (Fin n)) : VProb → Clauses n
  | .indep => (KVertex_pairs G.Adj).map fun p => [(p.1, false), (p.2, false)]
  | .clique => (KVertex_pairs fun u v => u ≠ v ∧ ¬ G.Adj u v).map fun p => [(p.1, false), (p.2, false)]
  | .cover => (KVertex_pairs G.Adj).map fun p => [(p.1, true), (p.2, true)]

theorem KVertex_len {n : ℕ} (G : SimpleGraph (Fin n)) (P : VProb) :
    ∀ cl ∈ KVertex_form G P, cl.length ≤ 2 := by
  intro cl hcl
  cases P <;> simp only [KVertex_form] at hcl <;> obtain ⟨p, _, rfl⟩ := List.mem_map.1 hcl <;> simp

/-- A generic clause family: `b` on both ends of a symmetric irreflexive relation. -/
theorem KVertex_sat_iff {n : ℕ} (Q : Fin n → Fin n → Prop) (hsymm : ∀ u v, Q u v → Q v u)
    (hirr : ∀ u, ¬ Q u u) (φ : Fin n → Bool) (b : Bool) :
    (∀ cl ∈ (KVertex_pairs Q).map (fun p => [(p.1, b), (p.2, b)]), ∃ l ∈ cl, φ l.1 = l.2) ↔
      ∀ u v, Q u v → (φ u = b ∨ φ v = b) := by
  constructor
  · intro H u v huv
    have hne : u ≠ v := fun h => hirr u (h ▸ huv)
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨l, hl, hφ⟩ := H [(u, b), (v, b)]
        (List.mem_map.2 ⟨(u, v), KVertex_mem_pairs.2 ⟨h, huv⟩, rfl⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact Or.inl hφ
      · exact Or.inr hφ
    · obtain ⟨l, hl, hφ⟩ := H [(v, b), (u, b)]
        (List.mem_map.2 ⟨(v, u), KVertex_mem_pairs.2 ⟨h, hsymm u v huv⟩, rfl⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact Or.inr hφ
      · exact Or.inl hφ
  · intro H cl hcl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hcl
    have hp' := KVertex_mem_pairs.1 hp
    rcases H p.1 p.2 hp'.2 with h | h
    · exact ⟨(p.1, b), by simp, h⟩
    · exact ⟨(p.2, b), by simp, h⟩

/-- The clauses of `G, P` are satisfied by `φ` iff `X = {i | φ i}` solves `P`. -/
theorem KVertex_sat {n : ℕ} (G : SimpleGraph (Fin n)) (P : VProb) (φ : Fin n → Bool) :
    (∀ cl ∈ KVertex_form G P, ∃ l ∈ cl, φ l.1 = l.2) ↔
      P.Holds G (Finset.univ.filter fun i => φ i = true) := by
  cases P with
  | indep =>
    refine (KVertex_sat_iff G.Adj (fun u v h => G.adj_symm h) (fun u h => G.irrefl h) φ false).trans ?_
    simp only [VProb.Holds, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro K u hu v hv huv
      rcases K u v huv with h | h
      · rw [hu] at h
        cases h
      · rw [hv] at h
        cases h
    · intro K u v huv
      cases hu : φ u
      · exact Or.inl rfl
      · cases hv : φ v
        · exact Or.inr rfl
        · exact absurd huv (K u hu v hv)
  | clique =>
    refine (KVertex_sat_iff (fun u v => u ≠ v ∧ ¬ G.Adj u v)
      (fun u v h => ⟨Ne.symm h.1, fun h' => h.2 (G.adj_symm h')⟩) (fun u h => h.1 rfl) φ false).trans ?_
    simp only [VProb.Holds, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro K u hu v hv hne
      by_contra hna
      rcases K u v ⟨hne, hna⟩ with h | h
      · rw [hu] at h
        cases h
      · rw [hv] at h
        cases h
    · intro K u v huv
      obtain ⟨hne, hna⟩ := huv
      cases hu : φ u
      · exact Or.inl rfl
      · cases hv : φ v
        · exact Or.inr rfl
        · exact absurd (K u hu v hv hne) hna
  | cover =>
    refine (KVertex_sat_iff G.Adj (fun u v h => G.adj_symm h) (fun u h => G.irrefl h) φ true).trans ?_
    simp only [VProb.Holds, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The single-row target: the value `min a (nW)`. -/
def KVertex_tgt (n W a : ℕ) : Fin 1 → Fin (n * W + 1) :=
  fun _ => ⟨min a (n * W), Nat.lt_succ_of_le (min_le_right a (n * W))⟩

theorem KVertex_wSum {n W : ℕ} (w : Fin n → Fin (W + 1)) (φ : Fin n → Bool) :
    wSum w (Finset.univ.filter fun i => φ i = true) = ∑ i, if φ i = true then (w i : ℕ) else 0 := by
  unfold wSum
  rw [Finset.sum_filter]

theorem KVertex_count {n W : ℕ} (G : SimpleGraph (Fin n)) (P : VProb) (w : Fin n → Fin (W + 1))
    (a : ℕ) (ha : a ≤ n * W) :
    numV (KVertex_form G P) (fun _ : Fin 1 => w) (KVertex_tgt n W a) = vCount G P w a := by
  classical
  unfold numV vCount
  have hcond : ∀ φ : Fin n → Bool,
      ((∀ j : Fin 1, (∑ i, if φ i = true then ((fun _ : Fin 1 => w) j i : ℕ) else 0) =
          ((KVertex_tgt n W a j : Fin (n * W + 1)) : ℕ))) ↔
        (∑ i, if φ i = true then (w i : ℕ) else 0) = a := by
    intro φ
    rw [Fin.forall_fin_one]
    simp [KVertex_tgt, min_eq_left ha]
  refine Finset.card_nbij' (fun φ => Finset.univ.filter fun i => φ i = true)
    (fun X i => decide (i ∈ X)) ?_ ?_ ?_ ?_
  · intro φ hφ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
    refine ⟨(KVertex_sat G P φ).1 hφ.1, ?_⟩
    rw [KVertex_wSum]
    exact (hcond φ).1 hφ.2
  · intro X hX
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
    have hf : Finset.univ.filter (fun i => decide (i ∈ X) = true) = X := by
      ext i; simp
    refine ⟨(KVertex_sat G P (fun i => decide (i ∈ X))).2 (by rw [hf]; exact hX.1), ?_⟩
    have key := KVertex_wSum w (fun i => decide (i ∈ X))
    rw [hf] at key
    exact (hcond (fun i => decide (i ∈ X))).2 (by rw [← key]; exact hX.2)
  · intro φ _
    funext i
    cases h : φ i <;> simp [h]
  · intro X _
    ext i
    simp

/-- **K1.** Row (K): Independent Set, Clique, Vertex Cover with vertex weights. -/
theorem tabKVertexLogW : TabKVertexLogW := by
  obtain ⟨c, hc, A₀, hA⟩ := RingCSP.SpaceLogW.corLinearRateLogW 2 le_rfl
  refine ⟨c, hc, fun n W G P a => A₀ n 1 W (KVertex_form G P) (KVertex_tgt n W a), ?_⟩
  intro n W G P hW
  obtain ⟨hcorr, hsum, hspace⟩ := hA n 1 W (KVertex_form G P) le_rfl hW (KVertex_len G P)
  refine ⟨?_, ?_, ?_⟩
  · intro w f hf a ha
    obtain ⟨u, hu1, hu2⟩ := hcorr (fun _ => w) f hf (KVertex_tgt n W a)
    exact ⟨u, hu1, by rw [hu2, KVertex_count G P w a ha]⟩
  · have hinj : Set.InjOn (KVertex_tgt n W) (Finset.range (n * W + 1) : Set ℕ) := by
      intro a ha a' ha' h
      rw [Finset.mem_coe, Finset.mem_range] at ha ha'
      have h0 : min a (n * W) = min a' (n * W) := congrArg (fun v : Fin 1 → Fin (n * W + 1) => (v 0 : ℕ)) h
      rw [min_eq_left (by omega : a ≤ n * W), min_eq_left (by omega : a' ≤ n * W)] at h0
      exact h0
    calc ∑ a ∈ Finset.range (n * W + 1),
          ((gCost (n + 1) (betaFor 1 (n * W)) (A₀ n 1 W (KVertex_form G P) (KVertex_tgt n W a)) : ℕ) : ℝ)
        = ∑ v ∈ (Finset.range (n * W + 1)).image (KVertex_tgt n W),
          ((gCost (n + 1) (betaFor 1 (n * W)) (A₀ n 1 W (KVertex_form G P) v) : ℕ) : ℝ) := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑ v, ((gCost (n + 1) (betaFor 1 (n * W)) (A₀ n 1 W (KVertex_form G P) v) : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ linBound c n 1 W := hsum
  · intro a _
    exact hspace (KVertex_tgt n W a)

end RingCSP.SpaceLogW2
