/-
The step *wide blocks* of thm:tandon-width: the union of an instance `𝒬` with the block
constraints `c_𝒲` has partition function `Z(𝒬^A)`, and every variable lies in at most two scopes.
Does not depend on `TandonHyp`.
-/
import PaperII.Proofs.TWBlocksBasic

namespace PaperII.Batch5
namespace TWBlocksProof

open TW

variable (I : WideInst) (π : ℕ) (Q : Enc.YInst)

/-- The scope of `c_𝒲` in the union. -/
noncomputable def bscope (j : ℕ) : Finset (Fin (Q.nX + Fintype.card (CVar I))) :=
  (blockCopyScope I j).image (fun v => Fin.natAdd Q.nX (cEquiv I v)) ∪
    (blockY I j).biUnion fun i =>
      if h : (i : ℕ) < Q.nY then {Fin.castAdd _ (Q.y ⟨i, h⟩)} else ∅

/-- The function of `c_𝒲` in the union. -/
noncomputable def blockF (j : ℕ) (bb : ↥(bscope I Q j) → Bool) : ℤ :=
  let φ : Fin (Q.nX + Fintype.card (CVar I)) → Bool := fun z =>
    if h : z ∈ bscope I Q j then bb ⟨z, h⟩ else false
  (Tval I π (fun i => if h : (i : ℕ) < Q.nY then φ (Fin.castAdd _ (Q.y ⟨i, h⟩)) else false)
    (fun v => φ (Fin.natAdd Q.nX (cEquiv I v))) j : ℤ)

lemma union_cons : (union I π Q).cons = Q.cons.map (liftZ (Fintype.card (CVar I))) ++
    (List.range (nBlocks I)).map (fun j => ⟨bscope I Q j, blockF I π Q j⟩) := rfl

/-- The values of the `y_u` read off an assignment of the union. -/
noncomputable def aOf (φ : Fin (Q.nX + Fintype.card (CVar I)) → Bool) : Fin (Uset I).card → Bool :=
  fun i => if h : (i : ℕ) < Q.nY then φ (Fin.castAdd _ (Q.y ⟨i, h⟩)) else false

/-- The copy variables read off an assignment of the union. -/
noncomputable def ωOf (φ : Fin (Q.nX + Fintype.card (CVar I)) → Bool) : CVar I → Bool :=
  fun v => φ (Fin.natAdd Q.nX (cEquiv I v))

variable {I Q}

lemma block_value (hQ : Q.nY = (Uset I).card) (φ : Fin (Q.nX + Fintype.card (CVar I)) → Bool)
    (j : ℕ) : blockF I π Q j (fun x => φ x) = (Tval I π (aOf I Q φ) (ωOf I Q φ) j : ℤ) := by
  unfold blockF
  show (Tval I π (fun i => _) (fun v => _) j : ℤ) = _
  congr 1
  apply Tval_local
  · intro i hi
    have hlt : (i : ℕ) < Q.nY := lt_of_lt_of_eq i.isLt hQ.symm
    unfold aOf
    rw [dif_pos hlt, dif_pos hlt]
    have hm : Fin.castAdd (Fintype.card (CVar I)) (Q.y ⟨i, hlt⟩) ∈ bscope I Q j := by
      unfold bscope
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩)
      rw [dif_pos hlt]; exact Finset.mem_singleton_self _
    beta_reduce
    rw [dif_pos hm]
  · intro v hv
    have hm : Fin.natAdd Q.nX (cEquiv I v) ∈ bscope I Q j := by
      unfold bscope
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv)
    unfold ωOf
    beta_reduce
    rw [dif_pos hm]

lemma union_eq : union I π Q = (⟨Q.nX + Fintype.card (CVar I),
    Q.cons.map (liftZ (Fintype.card (CVar I))) ++
      (List.range (nBlocks I)).map (fun j => ⟨bscope I Q j, blockF I π Q j⟩)⟩ : BoolInst ℤ) := rfl

lemma union_weight (hQ : Q.nY = (Uset I).card) (φ : Fin (Q.nX + Fintype.card (CVar I)) → Bool) :
    ((Q.cons.map (liftZ (Fintype.card (CVar I))) ++
      (List.range (nBlocks I)).map (fun j => (⟨bscope I Q j, blockF I π Q j⟩ :
        BoolConstraint (Q.nX + Fintype.card (CVar I)) ℤ))).map fun c => c.f fun x => φ x).prod =
      (Q.cons.map fun c => c.f fun z => φ (Fin.castAdd _ z)).prod *
      ∏ j ∈ Finset.range (nBlocks I), (Tval I π (aOf I Q φ) (ωOf I Q φ) j : ℤ) := by
  rw [List.map_append, List.prod_append, List.map_map, List.map_map]
  congr 1
  rw [show ((List.range (nBlocks I)).map _).prod = ∏ j ∈ Finset.range (nBlocks I), _ from rfl]
  apply Finset.prod_congr rfl
  intro j _
  exact block_value π hQ φ j

theorem union_Z (hQ : Q.nY = (Uset I).card) : (union I π Q).Z = Q.ZA (Afun I π) := by
  rw [union_eq]
  unfold BoolInst.Z BoolInst.weight
  dsimp only
  simp only [union_weight π hQ]
  rw [← (Fin.appendEquiv Q.nX (Fintype.card (CVar I))).sum_comp, Fintype.sum_prod_type]
  unfold Enc.YInst.ZA
  apply Finset.sum_congr rfl
  intro φ1 _
  have hA : ∀ φ2 : Fin (Fintype.card (CVar I)) → Bool,
      aOf I Q (Fin.appendEquiv Q.nX (Fintype.card (CVar I)) (φ1, φ2)) = Q.readY φ1 := by
    intro φ2; funext i; unfold aOf Enc.YInst.readY
    split_ifs <;> simp [Fin.appendEquiv]
  have hW : ∀ φ2 : Fin (Fintype.card (CVar I)) → Bool,
      ωOf I Q (Fin.appendEquiv Q.nX (Fintype.card (CVar I)) (φ1, φ2)) = φ2 ∘ cEquiv I := by
    intro φ2; funext v; unfold ωOf; simp [Fin.appendEquiv]
  have hL : ∀ φ2 : Fin (Fintype.card (CVar I)) → Bool,
      (Q.cons.map fun c => c.f fun z =>
        Fin.appendEquiv Q.nX (Fintype.card (CVar I)) (φ1, φ2) (Fin.castAdd _ z)) =
        Q.cons.map fun c => c.f fun z => φ1 z := by
    intro φ2; simp [Fin.appendEquiv]
  simp only [hA, hW, hL]
  rw [← Finset.mul_sum, mul_comm]
  congr 1
  unfold Afun
  push_cast
  have := ((cEquiv I).arrowCongr (Equiv.refl Bool)).symm.sum_comp
    (fun ω => ∏ j ∈ Finset.range (nBlocks I), (Tval I π (Q.readY φ1) ω j : ℤ))
  refine Eq.trans ?_ this
  rfl

/-! ### Occurrences -/

lemma nodup_length_le {l : List ℕ} (hl : l.Nodup) (S : Finset ℕ) (h : ∀ x ∈ l, x ∈ S) :
    l.length ≤ S.card := by
  rw [← List.toFinset_card_of_nodup hl]
  exact Finset.card_le_card fun x hx => h x (List.mem_toFinset.mp hx)

lemma castAdd_ne_natAdd {m n : ℕ} (x : Fin m) (y : Fin n) : Fin.castAdd n x ≠ Fin.natAdd m y := by
  intro h; have := congrArg Fin.val h; simp at this; omega

lemma mem_bscope_castAdd (j : ℕ) (z1 : Fin Q.nX) :
    Fin.castAdd (Fintype.card (CVar I)) z1 ∈ bscope I Q j ↔
      ∃ i ∈ blockY I j, ∃ h : (i : ℕ) < Q.nY, Q.y ⟨i, h⟩ = z1 := by
  unfold bscope
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
  constructor
  · rintro (⟨v, _, hv⟩ | ⟨i, hi, hz⟩)
    · exact absurd hv.symm (castAdd_ne_natAdd _ _)
    · split_ifs at hz with h
      · exact ⟨i, hi, h, (Fin.castAdd_inj.mp (Finset.mem_singleton.mp hz)).symm⟩
      · simp at hz
  · rintro ⟨i, hi, h, rfl⟩
    exact Or.inr ⟨i, hi, by rw [dif_pos h]; exact Finset.mem_singleton_self _⟩

lemma mem_bscope_natAdd (j : ℕ) (z2 : Fin (Fintype.card (CVar I))) :
    Fin.natAdd Q.nX z2 ∈ bscope I Q j ↔ (cEquiv I).symm z2 ∈ blockCopyScope I j := by
  unfold bscope
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
  constructor
  · rintro (⟨v, hv, he⟩ | ⟨i, _, hz⟩)
    · have h2 : cEquiv I v = z2 := Fin.ext (by have := congrArg Fin.val he; simp at this; omega)
      rw [← h2, Equiv.symm_apply_apply]; exact hv
    · split_ifs at hz with h
      · exact absurd (Finset.mem_singleton.mp hz).symm (castAdd_ne_natAdd _ _)
      · simp at hz
  · intro h
    exact Or.inl ⟨_, h, by rw [Equiv.apply_symm_apply]⟩

lemma occ_aux (hQ : Q.nY = (Uset I).card) (hT : Q.TwoScopes)
    (z : Fin (Q.nX + Fintype.card (CVar I))) :
    ((Q.cons.map (liftZ (Fintype.card (CVar I))) ++
      (List.range (nBlocks I)).map (fun j => (⟨bscope I Q j, blockF I π Q j⟩ :
        BoolConstraint (Q.nX + Fintype.card (CVar I)) ℤ))).filter
          fun c => decide (z ∈ c.scope)).length ≤ 2 := by
  rw [List.filter_append, List.length_append, List.filter_map, List.filter_map, List.length_map,
    List.length_map]
  have hnd : ∀ q : ℕ → Bool, ((List.range (nBlocks I)).filter q).Nodup :=
    fun q => List.nodup_range.filter _
  refine Fin.addCases (fun z1 => ?_) (fun z2 => ?_) z
  · -- a variable of `𝒬`
    have hA : (Q.cons.filter ((fun c => decide (Fin.castAdd (Fintype.card (CVar I)) z1 ∈ c.scope)) ∘
        liftZ (Fintype.card (CVar I)))).length = Q.occ z1 := by
      unfold Enc.YInst.occ
      congr 2
      funext c
      simp [liftZ, Function.comp]
    rw [hA]
    have hocc := hT.2 z1
    by_cases hy : ∃ i, Q.y i = z1
    · rw [if_pos hy] at hocc
      rw [hocc]
      obtain ⟨i0, hi0⟩ := hy
      have hi0' : (i0 : ℕ) < (Uset I).card := lt_of_lt_of_eq i0.isLt hQ
      let i0' : Fin (Uset I).card := ⟨i0, hi0'⟩
      obtain ⟨j0, hj0⟩ : ∃ j0, (blocksOf I (.inl ((uIso I) i0').1)).head? = some j0 ∨
          (blocksOf I (.inl ((uIso I) i0').1)).head? = none := by
        cases (blocksOf I (.inl ((uIso I) i0').1)).head? with
        | none => exact ⟨0, Or.inr rfl⟩
        | some j => exact ⟨j, Or.inl rfl⟩
      have hB : (List.filter ((fun c => decide (Fin.castAdd (Fintype.card (CVar I)) z1 ∈ c.scope)) ∘
          fun j => (⟨bscope I Q j, blockF I π Q j⟩ :
            BoolConstraint (Q.nX + Fintype.card (CVar I)) ℤ)) (List.range (nBlocks I))).length ≤
          ({j0} : Finset ℕ).card := by
        apply nodup_length_le (hnd _)
        intro j hj
        have := (List.mem_filter.mp hj).2
        simp only [Function.comp, decide_eq_true_eq] at this
        obtain ⟨i, hi, h, he⟩ := (mem_bscope_castAdd j z1).1 this
        have hii : i = i0' := by
          have := hT.1 (he.trans hi0.symm)
          have h' := congrArg (fun t : Fin Q.nY => (t : ℕ)) this
          exact Fin.ext (by simpa using h')
        rw [hii, mem_blockY] at hi
        rcases hj0 with h0 | h0
        · rw [h0] at hi; simp at hi; rw [hi]; exact Finset.mem_singleton_self _
        · rw [h0] at hi; simp at hi
      simp at hB
      omega
    · rw [if_neg hy] at hocc
      rw [hocc]
      have hB : (List.filter ((fun c => decide (Fin.castAdd (Fintype.card (CVar I)) z1 ∈ c.scope)) ∘
          fun j => (⟨bscope I Q j, blockF I π Q j⟩ :
            BoolConstraint (Q.nX + Fintype.card (CVar I)) ℤ)) (List.range (nBlocks I))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro j _
        simp only [Function.comp, decide_eq_true_eq]
        intro hm
        obtain ⟨i, _, h, he⟩ := (mem_bscope_castAdd j z1).1 hm
        exact hy ⟨_, he⟩
      rw [hB]; simp
  · -- a copy variable
    have hA : (Q.cons.filter ((fun c => decide (Fin.natAdd Q.nX z2 ∈ c.scope)) ∘
        liftZ (Fintype.card (CVar I)))) = [] := by
      rw [List.filter_eq_nil_iff]
      intro c _
      simp only [Function.comp, liftZ, decide_eq_true_eq, Finset.mem_map]
      rintro ⟨w, _, hw⟩
      exact castAdd_ne_natAdd _ _ hw
    rw [hA, List.length_nil, zero_add]
    have hB : (List.filter ((fun c => decide (Fin.natAdd Q.nX z2 ∈ c.scope)) ∘
        fun j => (⟨bscope I Q j, blockF I π Q j⟩ :
          BoolConstraint (Q.nX + Fintype.card (CVar I)) ℤ)) (List.range (nBlocks I))).length ≤
        ({(blocksOf I ((cEquiv I).symm z2).1).getD ((cEquiv I).symm z2).2.1 0,
          (blocksOf I ((cEquiv I).symm z2).1).getD (((cEquiv I).symm z2).2.1 + 1) 0} :
            Finset ℕ).card := by
      apply nodup_length_le (hnd _)
      intro j hj
      have := (List.mem_filter.mp hj).2
      simp only [Function.comp, decide_eq_true_eq] at this
      obtain ⟨hjm, hidx⟩ := (mem_blockCopyScope I).1 ((mem_bscope_natAdd j z2).1 this)
      have hget := get_idxOf I hjm
      have hlt : (blocksOf I ((cEquiv I).symm z2).1).idxOf j <
          (blocksOf I ((cEquiv I).symm z2).1).length := (idxOf_lt I).2 hjm
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hidx with h | h
      · right
        rw [List.getD_eq_getElem _ _ (by omega)]
        simp only [h]; exact hget.symm
      · left
        rw [List.getD_eq_getElem _ _ (by omega)]
        simp only [h]; exact hget.symm
    exact hB.trans (Finset.card_le_two)

theorem union_occ (hQ : Q.nY = (Uset I).card) (hT : Q.TwoScopes) :
    ∀ z, occB (union I π Q) z ≤ 2 := fun z => occ_aux π hQ hT z

theorem union_nX : (union I π Q).nX = Q.nX + Fintype.card (CVar I) := rfl

theorem union_len : (union I π Q).cons.length = Q.cons.length + nBlocks I := by
  rw [union_eq]; simp

variable (I) in
theorem sigma_eq : sigma I π = ∑ a, (Afun I π a : ℤ) := by
  unfold sigma
  rw [union_Z π rfl]
  simp only [Enc.YInst.ZA, trivY, List.map_nil, List.prod_nil, mul_one]
  apply Finset.sum_congr rfl
  intro φ _
  congr 2
  funext i
  unfold Enc.YInst.readY
  dsimp only
  rw [dif_pos i.isLt]
  rfl

end TWBlocksProof
end PaperII.Batch5
