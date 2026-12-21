module

public import RingCSP.Par.ParDefs

@[expose] public section

namespace RingCSP.Par

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecParity

private lemma scope_cl {n : ℕ} (I : PInst n) (c : Fin I.F.length) :
    (rShape I).scope (Fin.castAdd I.N (Fin.castAdd n c)) = ((I.F.get c).map Prod.fst).toFinset := by
  simp [rShape]

private lemma card_xv {n : ℕ} (I : PInst n) (v : Fin n) :
    ((rShape I).scope (Fin.castAdd I.N (Fin.natAdd I.F.length v))).card = 1 := by
  simp [rShape]

private lemma card_x {n : ℕ} (I : PInst n) (x : Fin I.N) :
    ((rShape I).scope (Fin.natAdd (I.F.length + n) x)).card = 1 := by
  simp [rShape]

private lemma scope_xv {n : ℕ} (I : PInst n) (v : Fin n) :
    (rShape I).scope (Fin.castAdd I.N (Fin.natAdd I.F.length v)) = {I.xv v} := by
  simp [rShape] <;> rfl

private lemma scope_x {n : ℕ} (I : PInst n) (x : Fin I.N) :
    (rShape I).scope (Fin.natAdd (I.F.length + n) x) = {x} := by
  simp [rShape] <;> rfl

private lemma width_rShape {n : ℕ} (I : PInst n) (x : Fin (rShape I).n) :
    (rShape I).width x = 1 := by
  simp [Shape.width, rShape, Real.logb_self_eq_one]

private lemma cwidth_rShape {n : ℕ} (I : PInst n) (c : Fin (rShape I).m) :
    (rShape I).cwidth c = (((rShape I).scope c).card : ℝ) := by
  simp [Shape.cwidth, width_rShape]

private lemma totalWidth_rShape {n : ℕ} (I : PInst n) :
    (rShape I).totalWidth = ∑ c : Fin (I.F.length + n + I.N), (((rShape I).scope c).card : ℝ) := by
  unfold Shape.totalWidth
  exact Finset.sum_congr rfl fun c _ => cwidth_rShape I c

private lemma card_clause_le {n k : ℕ} (I : PInst n) (hk : I.IsKCNF k) (c : Fin I.F.length) :
    ((I.F.get c).map Prod.fst).toFinset.card ≤ k := by
  have hk' : ∀ cl ∈ I.F, cl.length ≤ k := hk
  have h := List.toFinset_card_le ((I.F.get c).map Prod.fst)
  rw [List.length_map] at h
  exact h.trans (hk' _ (List.get_mem _ _))

theorem rShape_reduced {n : ℕ} (I : PInst n) (hne : [] ∉ I.F) (hN : 0 < I.N) :
    (rShape I).Reduced := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 0 < I.F.length + n + I.N
    omega
  · intro c
    induction c using Fin.addCases with
    | left c' =>
      induction c' using Fin.addCases with
      | left c =>
        rw [scope_cl]
        have hmem : I.F.get c ∈ I.F := List.get_mem _ _
        have hne' : I.F.get c ≠ [] := fun h => hne (h ▸ hmem)
        cases hl : I.F.get c with
        | nil => exact absurd hl hne'
        | cons p rest =>
          exact ⟨p.1, List.mem_toFinset.mpr
            (List.mem_map_of_mem (f := Prod.fst) (List.mem_cons.mpr (Or.inl rfl)))⟩
      | right v => rw [scope_xv]; exact Finset.singleton_nonempty _
    | right x => rw [scope_x]; exact Finset.singleton_nonempty _
  · intro x
    show 2 ≤ 2
    exact le_rfl
  · have hx : ∀ y : Fin I.N, ∃ c, y ∈ (rShape I).scope c := fun y =>
      ⟨Fin.natAdd (I.F.length + n) y, by rw [scope_x]; exact Finset.mem_singleton_self _⟩
    intro x
    exact hx x

theorem rShape_totalWidth_le {n : ℕ} (I : PInst n) (k : ℕ) (hk : I.IsKCNF k) :
    (rShape I).totalWidth ≤ (k : ℝ) * I.F.length + n + I.N := by
  rw [totalWidth_rShape, Fin.sum_univ_add (a := I.F.length + n) (b := I.N),
    Fin.sum_univ_add (a := I.F.length) (b := n)]
  simp only [card_x, card_xv, scope_cl, Nat.cast_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h1 : ∑ c : Fin I.F.length, (((I.F.get c).map Prod.fst).toFinset.card : ℝ)
      ≤ (k : ℝ) * I.F.length := by
    calc ∑ c : Fin I.F.length, (((I.F.get c).map Prod.fst).toFinset.card : ℝ)
        ≤ ∑ _c : Fin I.F.length, (k : ℝ) :=
          Finset.sum_le_sum fun c _ => by exact_mod_cast card_clause_le I hk c
      _ = (k : ℝ) * I.F.length := by simp [mul_comm]
  exact add_le_add (add_le_add h1 le_rfl) le_rfl

theorem rShape_totalWidth_ge {n : ℕ} (I : PInst n) : (n : ℝ) ≤ (rShape I).totalWidth := by
  rw [totalWidth_rShape, Fin.sum_univ_add (a := I.F.length + n) (b := I.N),
    Fin.sum_univ_add (a := I.F.length) (b := n)]
  simp only [card_x, card_xv, scope_cl, Nat.cast_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h1 : (0 : ℝ) ≤ ∑ c : Fin I.F.length, (((I.F.get c).map Prod.fst).toFinset.card : ℝ) :=
    Finset.sum_nonneg fun c _ => by positivity
  have h2 : (0 : ℝ) ≤ I.N := Nat.cast_nonneg _
  exact le_trans (le_add_of_nonneg_left h1) (le_add_of_nonneg_right h2)

theorem rShape_maxWidth_le {n : ℕ} (I : PInst n) (k : ℕ) (hk : I.IsKCNF k) (hk1 : 1 ≤ k) :
    (rShape I).maxWidth ≤ k := by
  unfold Shape.maxWidth
  refine Real.iSup_le (fun c => ?_) (Nat.cast_nonneg k)
  rw [cwidth_rShape]
  have key : ((rShape I).scope c).card ≤ k := by
    induction c using Fin.addCases with
    | left c' =>
      induction c' using Fin.addCases with
      | left c => rw [scope_cl]; exact card_clause_le I hk c
      | right v => exact (le_of_eq (card_xv I v)).trans hk1
    | right x => exact (le_of_eq (card_x I x)).trans hk1
  exact_mod_cast key

private lemma cwidth_x {n : ℕ} (I : PInst n) (x : Fin I.N) :
    (rShape I).cwidth (Fin.natAdd (I.F.length + n) x) = 1 := by
  simp [Shape.cwidth, Shape.width, rShape, Real.logb_self_eq_one]

theorem rShape_maxWidth_pos {n : ℕ} (I : PInst n) (hne : [] ∉ I.F) (hN : 0 < I.N) :
    0 < (rShape I).maxWidth := by
  unfold Shape.maxWidth
  exact lt_of_lt_of_le (lt_of_lt_of_eq zero_lt_one (cwidth_x I ⟨0, hN⟩).symm)
    (le_ciSup (f := (rShape I).cwidth) (Set.finite_range _).bddAbove
      (Fin.natAdd (I.F.length + n) (⟨0, hN⟩ : Fin I.N)))

end RingCSP.Par
