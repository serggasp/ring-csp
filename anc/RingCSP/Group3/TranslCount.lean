module

public import RingCSP.Group3.TranslSem

@[expose] public section

namespace RingCSP.Group3

open RingCSPSpecGroup3 RingCSP.Front

/-- **Group3-05.** A CNF with an empty clause has no model. -/
theorem numSat_of_nil_mem (n : ℕ) (G : RCNF) (h : [] ∈ G) : G.numSat n = 0 := by
  rw [RCNF.numSat, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a _
  simp only [RCNF.eval, List.all_eq_true, not_forall, Bool.not_eq_true]
  exact ⟨[], h, rfl⟩

private theorem TranslCount_domOf (I : CSPInst) (hI : I.WellFormed) (x : Fin I.n) :
    I.domOf x = I.dom.getD x 0 ∧ I.domOf x ∈ I.dom := by
  have hx : (x : ℕ) < I.dom.length := by rw [hI.1]; exact x.2
  constructor
  · simp only [CSPInst.domOf, List.getD_eq_getElem _ _ hx]
  · simp only [CSPInst.domOf, List.getD_eq_getElem _ _ hx]
    exact List.getElem_mem hx

private theorem TranslCount_scope (I : CSPInst) (hI : I.WellFormed) (c : CConstr) (hc : c ∈ I.C)
    (f : ℕ → ℕ) (φ : (x : Fin I.n) → Fin (I.domOf x)) (hf : ∀ x : Fin I.n, f x = φ x) :
    (c.scope.map fun x => if h : x < I.n then (φ ⟨x, h⟩ : ℕ) else 0) = c.scope.map f := by
  apply List.map_congr_left
  intro x hx
  have hxn := (hI.2.2 c hc).1 x hx
  rw [dif_pos hxn, ← hf ⟨x, hxn⟩]

/-- **Group3-05.** The translation preserves the count. -/
theorem numSat_transl (b r : ℕ) (hb : 1 ≤ b) (I : CSPInst) (hI : I.WellFormed)
    (hdom : ∀ x ∈ I.dom, x ≤ 2 ^ b) (hr : ∀ c ∈ I.C, c.scope.length ≤ r) :
    (psiOf b r I).numSat (b * I.n) = I.numSol := by
  classical
  set ext : (Fin (b * I.n) → Bool) → ℕ → Bool :=
    fun a v => if h : v < b * I.n then a ⟨v, h⟩ else false with hext
  have hbx : ∀ x : Fin I.n, ∀ i < b, b * (x : ℕ) + i < b * I.n := by
    intro x i hi
    calc b * (x : ℕ) + i < b * x + b := by omega
      _ = b * (x + 1) := by ring
      _ ≤ b * I.n := Nat.mul_le_mul_left _ x.2
  have hvb : ∀ v < b * I.n, v / b < I.n := fun v hv =>
    (Nat.div_lt_iff_lt_mul (by omega)).2 (by rwa [Nat.mul_comm])
  let J : ((x : Fin I.n) → Fin (I.domOf x)) → Fin (b * I.n) → Bool :=
    fun φ v => (φ ⟨v / b, hvb v v.2⟩ : ℕ).testBit (v % b)
  have hJ : ∀ φ, ∀ x : Fin I.n, blkVal b (ext (J φ)) x = φ x := by
    intro φ x
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_blkVal]
    by_cases hi : i < b
    · have h1 := hbx x i hi
      simp only [hi, decide_true, Bool.true_and, hext, dif_pos h1, J]
      have hd : (b * (x : ℕ) + i) / b = x := by
        rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt hi, Nat.zero_add]
      have hm : (b * (x : ℕ) + i) % b = i := by
        rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
      have : (⟨(b * (x : ℕ) + i) / b, hvb _ h1⟩ : Fin I.n) = x := Fin.ext hd
      rw [this, hm]
    · simp only [hi, decide_false, Bool.false_and]
      symm
      apply Nat.testBit_lt_two_pow
      have h1 := (φ x).2
      have h2 := hdom _ (TranslCount_domOf I hI x).2
      calc ((φ x : ℕ)) < 2 ^ b := lt_of_lt_of_le h1 h2
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [RCNF.numSat, CSPInst.numSol]
  apply Finset.card_bij'
    (fun a ha => fun x => ⟨blkVal b (ext a) x, by
      have := ((eval_transl b r hb I hI hdom hr (ext a)).1 (Finset.mem_filter.1 ha).2).1 x x.2
      rwa [(TranslCount_domOf I hI x).1]⟩)
    (fun φ _ => J φ)
  case hi =>
    intro a ha
    have h := (eval_transl b r hb I hI hdom hr (ext a)).1 (Finset.mem_filter.1 ha).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    intro c hc
    convert h.2 c hc using 1
    apply List.map_congr_left
    intro x hx
    simp [(hI.2.2 c hc).1 x hx]
  case hj =>
    intro φ hφ
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    refine (eval_transl b r hb I hI hdom hr (ext (J φ))).2 ⟨?_, ?_⟩
    · intro x hx
      rw [hJ φ ⟨x, hx⟩, ← (TranslCount_domOf I hI ⟨x, hx⟩).1]
      exact (φ ⟨x, hx⟩).2
    · intro c hc
      rw [← TranslCount_scope I hI c hc (blkVal b (ext (J φ))) φ (hJ φ)]
      exact (Finset.mem_filter.1 hφ).2 c hc
  case left_inv =>
    intro a ha
    funext v
    have hv := hvb v v.2
    simp only [J, testBit_blkVal]
    have hlt : v % b < b := Nat.mod_lt _ (by omega)
    have h1 : b * (v / b) + v % b = v := Nat.div_add_mod v b
    simp only [hlt, decide_true, Bool.true_and, hext, h1, dif_pos v.2]
  case right_inv =>
    intro φ hφ
    funext x
    exact Fin.ext (hJ φ x)

end RingCSP.Group3
