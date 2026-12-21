module

public import RingCSP.Par.ParDefs

@[expose] public section

namespace RingCSP.Par

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecParity

private lemma scope_xv {n : ℕ} (I : PInst n) (v : Fin n) :
    (rShape I).scope (Fin.castAdd I.N (Fin.natAdd I.F.length v)) = {I.xv v} := by
  unfold rShape; dsimp only
  erw [Fin.addCases_left, Fin.addCases_right]

private lemma scope_cl {n : ℕ} (I : PInst n) (c : Fin I.F.length) :
    (rShape I).scope (Fin.castAdd I.N (Fin.castAdd n c)) = ((I.F.get c).map Prod.fst).toFinset := by
  unfold rShape; dsimp only
  erw [Fin.addCases_left, Fin.addCases_left]

private lemma val_xv {n : ℕ} (I : PInst n) {R : Type} [CommRing R] (regs : List R)
    (φ : (rShape I).FullAssign) (v : Fin n) :
    (sigS I ⟨(Fin.castAdd I.N (Fin.natAdd I.F.length v) : Fin (rShape I).m), fun y => φ y⟩).val regs = if (φ (I.xv v) : ℕ) = 1 then regs.getD (uIdx n v) 0 else 1 := by
  unfold sigS
  erw [Fin.addCases_left, Fin.addCases_right]
  dsimp only
  have hm : I.xv v ∈ (rShape I).scope (Fin.castAdd I.N (Fin.natAdd I.F.length v)) := by
    rw [scope_xv]; exact Finset.mem_singleton_self _
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (by obtain ⟨⟨x, hx⟩, e, h⟩ := h1; simp only at e; subst e; exact h) h2
  · exact absurd ⟨⟨I.xv v, hm⟩, rfl, h2⟩ h1
  · rfl

private lemma val_cl {n : ℕ} (I : PInst n) {R : Type} [CommRing R] (regs : List R)
    (φ : (rShape I).FullAssign) (c : Fin I.F.length) :
    (sigS I ⟨(Fin.castAdd I.N (Fin.castAdd n c) : Fin (rShape I).m), fun y => φ y⟩).val regs = if ∃ l ∈ I.F.get c, decide ((φ l.1 : ℕ) = 1) = l.2 then 1 else 0 := by
  unfold sigS
  erw [Fin.addCases_left, Fin.addCases_left]
  dsimp only
  have : (∃ x : ((rShape I).scope (Fin.castAdd I.N (Fin.castAdd n c))),
          (x.val, decide ((φ x : ℕ) = 1)) ∈ I.F.get c) ↔
      ∃ l ∈ I.F.get c, decide ((φ l.1 : ℕ) = 1) = l.2 := by
    constructor
    · rintro ⟨x, hx⟩; exact ⟨_, hx, rfl⟩
    · rintro ⟨l, hl, h⟩
      refine ⟨⟨l.1, ?_⟩, ?_⟩
      · rw [scope_cl]
        exact List.mem_toFinset.2 (List.mem_map.2 ⟨l, hl, rfl⟩)
      · simp only [h]; exact hl
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (this.1 h1) h2
  · exact absurd (this.2 h2) h1
  · rfl

private lemma val_x {n : ℕ} (I : PInst n) {R : Type} [CommRing R] (regs : List R)
    (φ : (rShape I).FullAssign) (x : Fin I.N) :
    (sigS I ⟨(Fin.natAdd (I.F.length + n) x : Fin (rShape I).m), fun y => φ y⟩).val regs = 1 := by
  unfold sigS
  erw [Fin.addCases_right]
  rfl

private lemma finTwoEquiv_eq (a : Fin 2) : finTwoEquiv a = decide ((a : ℕ) = 1) := by
  fin_cases a <;> rfl

theorem partitionFn_rShape {n : ℕ} (I : PInst n) {R : Type} [CommRing R] (regs : List R)
    (u : Fin n → R) (h0 : regs.getD 0 0 = 0) (h1 : regs.getD 1 0 = 1)
    (hu : ∀ v, regs.getD (uIdx n v) 0 = u v) :
    partitionFn (rShape I) R (fun c y => (sigS I ⟨c, y⟩).val regs) = (toWR I).Z R (uVals I u) := by
  classical
  unfold partitionFn WRInst.Z
  let e : (rShape I).FullAssign ≃ (Fin I.N → Bool) :=
    Equiv.piCongrRight (fun _ : Fin I.N => finTwoEquiv)
  refine Fintype.sum_equiv e _ _ (fun φ => ?_)
  have he : ∀ x, e φ x = decide ((φ x : ℕ) = 1) := fun x => finTwoEquiv_eq _
  have hprod : ∏ c : Fin (rShape I).m, (sigS I ⟨c, fun x => φ x⟩).val regs =
      (∏ c : Fin I.F.length, (sigS I ⟨(Fin.castAdd I.N (Fin.castAdd n c) : Fin (rShape I).m),
        fun x => φ x⟩).val regs) *
      (∏ v : Fin n, (sigS I ⟨(Fin.castAdd I.N (Fin.natAdd I.F.length v) : Fin (rShape I).m),
        fun x => φ x⟩).val regs) *
      ∏ x : Fin I.N, (sigS I ⟨(Fin.natAdd (I.F.length + n) x : Fin (rShape I).m),
        fun y => φ y⟩).val regs := by
    erw [Fin.prod_univ_add, Fin.prod_univ_add]
  rw [hprod]
  simp only [val_cl, val_xv, val_x, Finset.prod_const_one, mul_one, Finset.prod_boole, hu]
  have hsat : (∀ i ∈ (Finset.univ : Finset (Fin I.F.length)),
      ∃ l ∈ I.F.get i, decide ((φ l.1 : ℕ) = 1) = l.2) ↔ (toWR I).Sat (e φ) := by
    simp only [Finset.mem_univ, true_implies, WRInst.Sat]
    constructor
    · intro h cl hcl
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hcl
      exact h i
    · intro h i
      exact h _ (List.get_mem _ _)
  have hu' : ∀ c : Fin n, uVals I u c (fun x : (toWR I).scope c => e φ x.1) =
      if (φ (I.xv c) : ℕ) = 1 then u c else 1 := by
    intro c
    simp only [uVals, he, decide_eq_true_eq]
  by_cases h : (toWR I).Sat (e φ)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hsat.2 h)), ite_eq_left_of_eq_true _ _ (eq_true h), one_mul]
    exact (Finset.prod_congr rfl (fun c _ => hu' c)).symm
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h (hsat.1 h'))),
      ite_eq_right_of_eq_false _ _ (eq_false h), zero_mul]

end RingCSP.Par
