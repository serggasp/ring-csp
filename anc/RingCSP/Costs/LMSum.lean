module

public import RingCSP.Costs.LinBitDefs
public import RingCSP.Costs.LMChain
public import RingCSP.Costs.LMUnary

@[expose] public section

namespace RingCSP.Costs.Lin

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecCosts RingCSP.Group2.Mps

open Classical in
theorem lM_partitionFn (n s : ℕ) (F : List (List (ℕ × Bool))) (a : Fin s → Fin n → ℕ)
    (hv : ∀ cl ∈ F, ∀ l ∈ cl, l.1 < n) (hnd : ∀ cl ∈ F, (cl.map Prod.fst).Nodup)
    (hne : ∀ cl ∈ F, cl ≠ []) :
    (lM n (occ F)).partitionFn _ (lH n s (occ F) (polOf F) a) =
      ∑ φ : Fin n → Bool, if SatF F (asgnN n φ) then
        MvPolynomial.monomial (∑ i, if φ i then colE a i else 0) 1 else 0 := by
  classical
  unfold MPSShape.partitionFn
  let e : (Fin n → Fin 2) ≃ (Fin n → Bool) :=
    { toFun := fun φ i => decide ((φ i : ℕ) = 1)
      invFun := fun ψ i => if ψ i then (1 : Fin 2) else 0
      left_inv := by
        intro φ; funext i
        have h2 : (φ i : ℕ) < 2 := (φ i).isLt
        apply Fin.ext
        by_cases h : (φ i : ℕ) = 1 <;> simp [h] <;> omega
      right_inv := by
        intro ψ; funext i
        cases h : ψ i <;> simp [h] }
  refine Fintype.sum_equiv e _ _ ?_
  intro φ
  have hsplit := Fin.prod_univ_add (a := n) (b := (occ F).length)
    (fun c => (lM n (occ F)).constraintFn (lH n s (occ F) (polOf F) a) c φ)
  refine Eq.trans hsplit ?_
  have hlen : (occ F).length = F.length := by simp [occ]
  have hU : (∏ i : Fin n, (lM n (occ F)).constraintFn (lH n s (occ F) (polOf F) a)
      (Fin.castAdd (occ F).length i) φ) =
      MvPolynomial.monomial (∑ i, if e φ i then colE a i else 0) 1 := by
    rw [MvPolynomial.monomial_sum_one]
    refine Finset.prod_congr rfl ?_
    intro i _
    refine Eq.trans (constraintFn_lH_unary n s (occ F) (polOf F) a
      (Fin.castAdd (occ F).length i) (by exact i.isLt) φ) ?_
    show (if ((φ i : Fin 2) : ℕ) = 1 then MvPolynomial.monomial (colE a i) 1 else 1) = _
    by_cases h : ((φ i : Fin 2) : ℕ) = 1 <;> simp [e, h]
  have hC : (∏ j : Fin (occ F).length,
      (lM n (occ F)).constraintFn (lH n s (occ F) (polOf F) a) (Fin.natAdd n j) φ) =
      if SatF F (asgnN n (e φ)) then 1 else 0 := by
    have hfac : ∀ j : Fin (occ F).length,
        (lM n (occ F)).constraintFn (lH n s (occ F) (polOf F) a) (Fin.natAdd n j) φ =
          if ∃ l ∈ F.getD j [], ∃ h : l.1 < n, decide (((φ ⟨l.1, h⟩ : Fin 2) : ℕ) = 1) = l.2
          then 1 else 0 := by
      intro j
      have hjF : (j : ℕ) < F.length := hlen ▸ j.isLt
      have hsub : ((Fin.natAdd n j : Fin (n + (occ F).length)) : ℕ) - n = j := by simp
      have hne' : F.getD ((Fin.natAdd n j : Fin (n + (occ F).length)) - n) [] ≠ [] := by
        rw [hsub, List.getD_eq_getElem _ _ hjF]
        exact hne _ (List.getElem_mem hjF)
      refine Eq.trans (constraintFn_lH_clause n s F a hv hnd (Fin.natAdd n j)
        (by simp) hne' φ) ?_
      rw [hsub]
      rfl
    rw [Finset.prod_congr rfl (fun j _ => hfac j), Finset.prod_boole]
    have hiff : (∀ j ∈ (Finset.univ : Finset (Fin (occ F).length)),
        ∃ l ∈ F.getD j [], ∃ h : l.1 < n, decide (((φ ⟨l.1, h⟩ : Fin 2) : ℕ) = 1) = l.2) ↔
        SatF F (asgnN n (e φ)) := by
      constructor
      · intro H cl hcl
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hcl
        obtain ⟨l, hl, h, hd⟩ := H ⟨k, hlen ▸ hk⟩ (Finset.mem_univ _)
        rw [List.getD_eq_getElem _ _ hk] at hl
        refine ⟨l, hl, ?_⟩
        simp only [asgnN, dif_pos h]
        exact hd
      · intro H j _
        have hjF : (j : ℕ) < F.length := hlen ▸ j.isLt
        rw [List.getD_eq_getElem _ _ hjF]
        obtain ⟨l, hl, hd⟩ := H _ (List.getElem_mem hjF)
        have h := hv _ (List.getElem_mem hjF) l hl
        refine ⟨l, hl, h, ?_⟩
        simp only [asgnN, dif_pos h] at hd
        exact hd
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.1 h1) h2
    · exact absurd (hiff.2 h2) h1
    · rfl
  rw [hU, hC]
  split_ifs <;> simp

end RingCSP.Costs.Lin
