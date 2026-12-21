module

public import RingCSP.Circ.SelSem
public import RingCSP.Circ.Kron
public import RingCSP.Circ.RedPhi
public import RingCSP.Circ.PartFn
public import RingCSP.Circ.MapHom

@[expose] public section

namespace RingCSP.Circ

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCircuits RingCSPSpecHamSparse RingCSP.Unif RingCSP.Value RingCSP.Cont RingCSP.Rcsp Groundwork

/-! ### Helpers (prefix `PostVal_`) -/

/-- The assignment of a scope read as a total segment assignment (`asgOf` with the shape given). -/
def PostVal_asg (S : Shape) (c : Fin S.m) (y : S.Assign (S.scope c)) : ℕ → Bool := fun v =>
  if h : v < S.n then
    (if hv : (⟨v, h⟩ : Fin S.n) ∈ S.scope c then decide ((y ⟨⟨v, h⟩, hv⟩).val = 1) else false)
  else false

theorem PostVal_transport {R : Type} [CommRing R] (S1 S2 : Shape) (h : S1 = S2)
    (G1 G2 : ℕ → (ℕ → Bool) → R) (hG : ∀ c σ, G1 c σ = G2 c σ) :
    partitionFn S1 R (fun c y => G1 c.val (PostVal_asg S1 c y)) =
      partitionFn S2 R (fun c y => G2 c.val (PostVal_asg S2 c y)) := by
  subst h
  have hGG : G1 = G2 := funext fun c => funext fun σ => hG c σ
  subst hGG
  rfl

theorem PostVal_fac {R : Type} [CommRing R] (S : Shape) (a : ℕ → R)
    (G : ℕ → (ℕ → Bool) → R) :
    partitionFn S R (fun c y => a c.val * G c.val (PostVal_asg S c y)) =
      (∏ c : Fin S.m, a c.val) * partitionFn S R (fun c y => G c.val (PostVal_asg S c y)) := by
  unfold partitionFn
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.prod_mul_distrib]

theorem PostVal_range_prod {R : Type} [CommRing R] (f : ℕ → ℕ) (n : ℕ) :
    ∏ c ∈ Finset.range n, ((f c : ℕ) : R) = ((((List.range n).map f).prod : ℕ) : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, List.range_succ, List.map_append, List.prod_append]
    simp [Nat.cast_mul]

theorem PostVal_Pi {R : Type} [CommRing R] (C : Circ (List (ℤ × ℕ))) :
    ∏ c : Fin (cShape C).m, ((qdenC C c.val : ℕ) : R) =
      ((((List.range (keptG C).length).map (qdenC C)).prod : ℕ) : R) := by
  have hK : (keptG C).length ≤ (cShape C).m := by
    show (keptG C).length ≤ (cScopes C).length
    simp only [cScopes, List.length_append, List.length_map]
    omega
  have hone : ∏ k ∈ Finset.Ico (keptG C).length (cShape C).m, ((qdenC C k : ℕ) : R) = 1 := by
    apply Finset.prod_eq_one
    intro c hc
    rw [Finset.mem_Ico] at hc
    simp [qdenC, not_lt.mpr hc.1]
  rw [Fin.prod_univ_eq_prod_range (fun c => ((qdenC C c : ℕ) : R)) (cShape C).m,
    ← Finset.prod_range_mul_prod_Ico _ hK, hone, mul_one, PostVal_range_prod]

theorem PostVal_padTo (d : ℕ) (l : List ℤ) (hl : l.length = d) : padTo d l = l := by
  unfold padTo
  rw [List.take_append_of_le_length (le_of_eq hl.symm), List.take_of_length_le (le_of_eq hl)]

theorem PostVal_foldl (φ : Polynomial ℤ) (hφ : φ.Monic) (hd : 1 ≤ φ.natDegree)
    (F : ℕ → List ℤ) : ∀ (L : List ℕ) (acc : List ℤ),
      phiHom φ (polyOf (L.foldl (fun a j => mulRed φ.natDegree (redOf φ) a (F j)) acc)) =
        phiHom φ (polyOf acc) * (L.map fun j => phiHom φ (polyOf (F j))).prod := by
  intro L
  induction L with
  | nil => intro acc; simp
  | cons j L ih =>
    intro acc
    rw [List.foldl_cons, ih, List.map_cons, List.prod_cons, phiHom_mulRed φ hφ hd, mul_assoc]

theorem PostVal_shape_map {α β : Type} (f : α → β) (C : Circ α) (hC : C.Shape) :
    (C.map f).Shape := by
  unfold Circ.Shape at hC ⊢
  obtain ⟨h1, h2, h3⟩ := hC
  refine ⟨h1, h2, ?_⟩
  intro g hg
  simp only [Circ.map, List.mem_map] at hg
  obtain ⟨g0, hg0, rfl⟩ := hg
  obtain ⟨a, b, c⟩ := h3 g0 hg0
  exact ⟨a, b, by simp [Gate.map, Gate.arity, c]⟩

theorem PostVal_idleOK_map {α β : Type} (f : α → β) (C : Circ α) :
    idleOK (C.map f) = idleOK C := by
  unfold idleOK
  rw [Z2_actQ_map]
  rfl

theorem PostVal_cancel (φ : Polynomial ℤ) (D : ℕ) (hD : 1 ≤ D) (x y : Kφ φ)
    (h : (D : Kφ φ) * x = (D : Kφ φ) * y) : x = y := by
  have h1 : IsUnit ((D : ℚ)) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  have h2 : IsUnit (algebraMap ℚ (Kφ φ) (D : ℚ)) := h1.map _
  rw [map_natCast] at h2
  exact h2.mul_left_cancel h

theorem PostVal_gNum (φ : Polynomial ℤ) (hφ : φ.Monic) (hd : 1 ≤ φ.natDegree) (C : Circ (List ℚ))
    (hC : C.Shape) (hcl : CoordsLen φ.natDegree C) :
    phiHom φ (polyOf (gNumOf φ.natDegree (redOf φ) (toParsed C))) =
      ((((List.range (toParsed C).gates.length).filter fun j =>
          (gateAt (toParsed C) j).qubits.isEmpty).map
        fun j => qden (gateAt (toParsed C) j)).prod : Kφ φ) *
        scalF (Kφ φ) (C.map (ofCoords φ)) := by
  have hgp : ∀ j, gateAt (toParsed C) j = (gateAt C j).map
      (fun l : List ℚ => l.map fun q => (q.num, q.den)) := fun j => Z2_gateAt_map _ C j
  have hjfact : ∀ j < C.gates.length, (gateAt (toParsed C) j).qubits.isEmpty = true →
      phiHom φ (polyOf (padTo φ.natDegree (scaleE (qden (gateAt (toParsed C) j))
        ((gateAt (toParsed C) j).mat.getD 0 [])))) =
        ((qden (gateAt (toParsed C) j) : ℕ) : Kφ φ) * ofCoords φ ((gateAt C j).mat.getD 0 []) := by
    intro j hj hq
    have hgm : gateAt C j ∈ C.gates := by
      unfold gateAt
      rw [List.getD_eq_getElem _ _ hj]
      exact List.getElem_mem _
    have hsh := hC.2.2 (gateAt C j) hgm
    have hq' : (gateAt C j).qubits.isEmpty = true := by
      rw [hgp] at hq
      exact hq
    have hlen1 : (gateAt C j).mat.length = 1 := by
      rw [hsh.2.2]
      simp [Gate.arity, List.isEmpty_iff.mp hq']
    have hpos : 0 < (gateAt C j).mat.length := by omega
    have hmem : (gateAt C j).mat.getD 0 [] ∈ (gateAt C j).mat := by
      rw [List.getD_eq_getElem _ _ hpos]
      exact List.getElem_mem _
    have hlenE : ((gateAt C j).mat.getD 0 []).length = φ.natDegree := hcl _ hgm _ hmem
    have hlen2 : (scaleE (qden (gateAt (toParsed C) j))
        ((gateAt (toParsed C) j).mat.getD 0 [])).length = φ.natDegree := by
      rw [hgp, Z2_getD_entry_pairs]
      simp only [scaleE, List.length_map]
      exact hlenE
    rw [PostVal_padTo _ _ hlen2, hgp]
    exact Z2_kept φ (gateAt C j) 0 0 rfl
  have hf := PostVal_foldl φ hφ hd
    (fun j => padTo φ.natDegree (scaleE (qden (gateAt (toParsed C) j))
      ((gateAt (toParsed C) j).mat.getD 0 [])))
    ((List.range (toParsed C).gates.length).filter fun j =>
      (gateAt (toParsed C) j).qubits.isEmpty) (oneCoords φ.natDegree)
  have h1 : phiHom φ (polyOf (oneCoords φ.natDegree)) = 1 := by
    unfold oneCoords
    rw [Z2_polyOf_oneCoords _ hd, map_one]
  have hmapEq : ((List.range (toParsed C).gates.length).filter fun j =>
        (gateAt (toParsed C) j).qubits.isEmpty).map
          (fun j => phiHom φ (polyOf (padTo φ.natDegree (scaleE (qden (gateAt (toParsed C) j))
            ((gateAt (toParsed C) j).mat.getD 0 []))))) =
      ((List.range (toParsed C).gates.length).filter fun j =>
        (gateAt (toParsed C) j).qubits.isEmpty).map
          (fun j => ((qden (gateAt (toParsed C) j) : ℕ) : Kφ φ) *
            ofCoords φ ((gateAt C j).mat.getD 0 [])) := by
    apply List.map_congr_left
    intro j hj
    rw [List.mem_filter, List.mem_range] at hj
    have hj' : j < C.gates.length := by
      have := hj.1
      rwa [Z2_toParsed_len] at this
    exact hjfact j hj' (by simpa using hj.2)
  unfold gNumOf
  rw [hf, h1, one_mul, hmapEq, List.prod_map_mul, Nat.cast_list_prod, List.map_map]
  unfold scalF
  simp only [Z2_len_map, Z2_gateAt_map, Z2_entry_map _ (Z2_ofCoords_nil φ)]
  have hLeq : (List.range (toParsed C).gates.length).filter (fun j =>
      (gateAt (toParsed C) j).qubits.isEmpty) =
      (List.range C.gates.length).filter (fun j =>
        ((gateAt C j).map (ofCoords φ)).qubits.isEmpty) := by
    rw [Z2_toParsed_len]
    apply List.filter_congr
    intro j _
    rw [hgp]
    rfl
  rw [hLeq]
  simp only [zero_mul, zero_add, Function.comp_def]

theorem cPost_eq (φ : Polynomial ℤ) (hφ : φ.Monic) (hd : 1 ≤ φ.natDegree) (C : Circ (List ℚ))
    (hC : C.Shape) (hcl : CoordsLen φ.natDegree C) (p : CPrep) (Z : ℕ)
    (hp : cSel φ.natDegree (redOf φ) (exactInput C) = .inr p) (hZ : Z < 2 ^ p.N)
    (hZv : ((Z : ℕ) : ZMod (2 ^ p.N)) = kronHom p.K p.N (cPartZ φ.natDegree (toParsed C))) :
    ∃ (N : List ℤ) (D : ℕ), 1 ≤ D ∧ N.length = φ.natDegree ∧
      ofFrac φ N D = amp (C.map (ofCoords φ)) ∧
      cPost φ.natDegree (redOf φ) (p, Z) = exactOutput N D := by
  -- the front end
  have hparse : cParse φ.natDegree (exactInput C) = toParsed C :=
    cParse_exactInput φ.natDegree hd C hC hcl
  have hI : idleOK (toParsed C) = true ∧ actQ (toParsed C) ≠ [] := by
    by_cases h1 : idleOK (toParsed C) = true
    · by_cases h2 : actQ (toParsed C) = []
      · exfalso
        simp [cSel, hparse, h1, h2] at hp
      · exact ⟨h1, h2⟩
    · exfalso
      have h1' : idleOK (toParsed C) = false := by simpa using h1
      simp [cSel, hparse, h1'] at hp
  obtain ⟨p', hp', -, hK, hD, hden, hgNum, -⟩ := cSel_inr φ hφ hd C hC hcl hI.1 hI.2
  have hpp : p' = p := Sum.inr_injective (hp'.symm.trans hp)
  rw [hpp] at hK hD hden hgNum
  -- the scalars and the denominator
  have hX : (C.map (ofCoords φ)).Shape := PostVal_shape_map _ C hC
  have hidle : idleOK (C.map (ofCoords φ)) = true := by
    rw [PostVal_idleOK_map]
    have h := hI.1
    unfold toParsed at h
    rwa [PostVal_idleOK_map] at h
  have hamp : amp (C.map (ofCoords φ)) = scalF (Kφ φ) (C.map (ofCoords φ)) *
      partitionFn (cShape (C.map (ofCoords φ))) (Kφ φ) (cFns (Kφ φ) (C.map (ofCoords φ))) := by
    rw [partitionFn_cFns (Kφ φ) _ hX]
    simp [idleF, hidle]
  have hsh : cShape (toParsed C) = cShape (C.map (ofCoords φ)) := by
    unfold toParsed
    rw [cShape_map, cShape_map]
  have hcP : phiHom φ (cPartZ φ.natDegree (toParsed C)) =
      ((((List.range (keptG (toParsed C)).length).map (qdenC (toParsed C))).prod : ℕ) : Kφ φ) *
        partitionFn (cShape (C.map (ofCoords φ))) (Kφ φ)
          (cFns (Kφ φ) (C.map (ofCoords φ))) := by
    unfold cPartZ
    rw [partitionFn_map]
    have h1 : ∀ (c : Fin (cShape (toParsed C)).m)
        (y : (cShape (toParsed C)).Assign ((cShape (toParsed C)).scope c)),
        phiHom φ (polyOf (cValZ φ.natDegree (toParsed C) c.val (asgOf (toParsed C) c y))) =
          (qdenC (toParsed C) c.val : Kφ φ) *
            cVal (Kφ φ) (C.map (ofCoords φ)) c.val (PostVal_asg (cShape (toParsed C)) c y) :=
      fun c y => cValZ_spec φ hφ hd C hC hcl c.val (asgOf (toParsed C) c y)
    have h2 : partitionFn (cShape (toParsed C)) (Kφ φ)
        (fun c y => phiHom φ (polyOf (cValZ φ.natDegree (toParsed C) c.val
          (asgOf (toParsed C) c y)))) =
        partitionFn (cShape (toParsed C)) (Kφ φ)
          (fun c y => (qdenC (toParsed C) c.val : Kφ φ) *
            cVal (Kφ φ) (C.map (ofCoords φ)) c.val (PostVal_asg (cShape (toParsed C)) c y)) := by
      unfold partitionFn
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.prod_congr rfl
      intro c _
      exact h1 c _
    rw [h2, PostVal_fac (cShape (toParsed C)) (fun c => ((qdenC (toParsed C) c : ℕ) : Kφ φ))
      (fun c σ => cVal (Kφ φ) (C.map (ofCoords φ)) c σ), PostVal_Pi]
    exact congrArg (fun t => ((((List.range (keptG (toParsed C)).length).map
      (qdenC (toParsed C))).prod : ℕ) : Kφ φ) * t)
      (PostVal_transport (cShape (toParsed C)) (cShape (C.map (ofCoords φ))) hsh
        (fun c σ => cVal (Kφ φ) (C.map (ofCoords φ)) c σ)
        (fun c σ => cVal (Kφ φ) (C.map (ofCoords φ)) c σ) (fun _ _ => rfl))
  have hDc : ((p.den : ℕ) : Kφ φ) =
      ((((List.range (keptG (toParsed C)).length).map (qdenC (toParsed C))).prod : ℕ) : Kφ φ) *
        ((((List.range (toParsed C).gates.length).filter fun j =>
          (gateAt (toParsed C) j).qubits.isEmpty).map
            fun j => qden (gateAt (toParsed C) j)).prod : Kφ φ) := by
    rw [hden, Dden_split, Nat.cast_mul]
  have hscal := PostVal_gNum φ hφ hd C hC hcl
  rw [← hgNum] at hscal
  have hK2 : 2 ≤ p.K := by
    rw [hK]
    exact two_le_Kpar _ _
  have hdeg : (cPartZ φ.natDegree (toParsed C)).natDegree ≤ p.D := by
    rw [hD]
    exact cPartZ_natDegree φ hd C hC hcl
  have hc : ∀ e, |(cPartZ φ.natDegree (toParsed C)).coeff e| < 2 ^ (p.K - 2) := by
    intro e
    rw [hK]
    exact cPartZ_coeff_lt φ hd C hC hcl e
  have hpoly : polyOf (signedDigits p.K p.D p.N Z) = cPartZ φ.natDegree (toParsed C) :=
    signedDigits_eq p.K p.D p.N Z hK2 rfl _ hdeg hc hZ hZv
  have hDpos : 1 ≤ p.den := by
    rw [hden]
    exact Dden_pos _
  have hmain : ofFrac φ (mulRed φ.natDegree (redOf φ) p.gNum (signedDigits p.K p.D p.N Z))
      p.den = amp (C.map (ofCoords φ)) := by
    rw [hamp]
    apply PostVal_cancel φ p.den hDpos
    rw [ofFrac_eq φ _ _ hDpos, phiHom_mulRed φ hφ hd, hpoly, hscal, hcP, hDc]
    ring
  refine ⟨mulRed φ.natDegree (redOf φ) p.gNum (signedDigits p.K p.D p.N Z), p.den, hDpos,
    mulRed_length _ _ _ _, hmain, rfl⟩

end RingCSP.Circ
