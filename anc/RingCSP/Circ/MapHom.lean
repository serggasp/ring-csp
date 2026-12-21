module

public import RingCSP.Circ.Defs

@[expose] public section

namespace RingCSP.Circ

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCircuits Groundwork

/-! Helpers (private, prefixed `M6_`). -/

theorem M6_gateAt_map {R S : Type} (f : R → S) (C : Circ R) (j : ℕ) :
    gateAt (C.map f) j = (gateAt C j).map f := by
  unfold gateAt Circ.map
  exact List.getD_map C.gates ⟨[], []⟩ (n := j) (fun g : Gate R => g.map f)

theorem M6_gateAt_qubits {R S : Type} (f : R → S) (C : Circ R) (j : ℕ) :
    (gateAt (C.map f) j).qubits = (gateAt C j).qubits := by
  rw [M6_gateAt_map]; rfl

theorem M6_glen {R S : Type} (f : R → S) (C : Circ R) :
    (C.map f).gates.length = C.gates.length := by
  simp [Circ.map]

theorem M6_occList {R S : Type} (f : R → S) (C : Circ R) (i : ℕ) :
    occList (C.map f) i = occList C i := by
  unfold occList
  rw [M6_glen]
  simp only [M6_gateAt_qubits]

theorem M6_tcnt {R S : Type} (f : R → S) (C : Circ R) (i : ℕ) :
    tcnt (C.map f) i = tcnt C i := by
  unfold tcnt
  rw [M6_occList]

theorem M6_flat {R S : Type} (f : R → S) : ∀ gs : List (Gate R),
    (gs.map fun g => g.map f).flatMap (fun g => g.qubits) = gs.flatMap (fun g => g.qubits) := by
  intro gs
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, ih]
    rfl

theorem M6_actQ {R S : Type} (f : R → S) (C : Circ R) :
    actQ (C.map f) = actQ C := by
  unfold actQ
  simp only [Circ.map]
  rw [M6_flat]

theorem M6_segBase {R S : Type} (f : R → S) (C : Circ R) (i : ℕ) :
    segBase (C.map f) i = segBase C i := by
  unfold segBase
  rw [M6_actQ]
  simp only [M6_tcnt]

theorem M6_nSeg {R S : Type} (f : R → S) (C : Circ R) :
    nSeg (C.map f) = nSeg C := by
  unfold nSeg
  rw [M6_actQ]
  simp only [M6_tcnt]

theorem M6_keptG {R S : Type} (f : R → S) (C : Circ R) :
    keptG (C.map f) = keptG C := by
  unfold keptG
  rw [M6_glen]
  simp only [M6_gateAt_qubits]

theorem M6_inSeg {R S : Type} (f : R → S) (C : Circ R) (j q : ℕ) :
    inSeg (C.map f) j q = inSeg C j q := by
  unfold inSeg
  rw [M6_segBase, M6_occList]

theorem M6_outSeg {R S : Type} (f : R → S) (C : Circ R) (j q : ℕ) :
    outSeg (C.map f) j q = outSeg C j q := by
  unfold outSeg
  rw [M6_inSeg]

theorem M6_inSeg_fun {R S : Type} (f : R → S) (C : Circ R) (j : ℕ) :
    inSeg (C.map f) j = inSeg C j := funext fun q => M6_inSeg f C j q

theorem M6_outSeg_fun {R S : Type} (f : R → S) (C : Circ R) (j : ℕ) :
    outSeg (C.map f) j = outSeg C j := funext fun q => M6_outSeg f C j q

theorem M6_gateScope {R S : Type} (f : R → S) (C : Circ R) (j : ℕ) :
    gateScope (C.map f) j = gateScope C j := by
  unfold gateScope
  rw [M6_inSeg_fun, M6_outSeg_fun]
  simp only [M6_gateAt_qubits]

theorem M6_gateScope_fun {R S : Type} (f : R → S) (C : Circ R) :
    gateScope (C.map f) = gateScope C := funext fun j => M6_gateScope f C j

theorem M6_cScopes {R S : Type} (f : R → S) (C : Circ R) :
    cScopes (C.map f) = cScopes C := by
  unfold cScopes
  simp only [M6_keptG, M6_gateScope_fun, M6_actQ, M6_segBase, M6_tcnt]

theorem M6_cSD {R S : Type} (f : R → S) (C : Circ R) :
    cSD (C.map f) = cSD C := by
  unfold cSD
  rw [M6_nSeg, M6_cScopes]

theorem M6_locOut {R S : Type} (f : R → S) (C : Circ R) (j : ℕ) (σ : ℕ → Bool) :
    locOut (C.map f) j σ = locOut C j σ := by
  unfold locOut
  simp only [M6_gateAt_qubits, M6_outSeg]

theorem M6_locIn {R S : Type} (f : R → S) (C : Circ R) (j : ℕ) (σ : ℕ → Bool) :
    locIn (C.map f) j σ = locIn C j σ := by
  unfold locIn
  simp only [M6_gateAt_qubits, M6_inSeg]

theorem M6_entry {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (g : Gate R) (r c : ℕ) :
    (g.map f).entry r c = f (g.entry r c) := by
  show (g.mat.map f).getD (r * g.dim + c) 0 = f (g.mat.getD (r * g.dim + c) 0)
  have h := List.getD_map g.mat (0 : R) (n := r * g.dim + c) f
  rwa [map_zero] at h

theorem M6_gateMat {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) (g : Gate R) :
    gateMat S n (g.map f) = (gateMat R n g).map f := by
  funext y x
  rw [Matrix.map_apply]
  unfold gateMat
  by_cases h : ∀ i : Fin n, (i : ℕ) ∉ g.qubits → y i = x i
  · have h' : ∀ i : Fin n, (i : ℕ) ∉ (g.map f).qubits → y i = x i := h
    rw [if_pos h', if_pos h]
    exact M6_entry f g _ _
  · have h' : ¬ ∀ i : Fin n, (i : ℕ) ∉ (g.map f).qubits → y i = x i := h
    rw [if_neg h', if_neg h, map_zero]

theorem M6_circMat {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)
    (gs : List (Gate R)) :
    circMat S n (gs.map fun g => g.map f) = (circMat R n gs).map f := by
  unfold circMat
  rw [← RingHom.mapMatrix_apply, map_list_prod]
  congr 1
  simp only [List.map_reverse, List.map_map, Function.comp_def, M6_gateMat,
    RingHom.mapMatrix_apply]

theorem M6_mapIdx_sum {A M : Type} [AddCommMonoid M] (a0 : A) (l : List A) :
    ∀ g : ℕ → A → M, (l.mapIdx g).sum = ∑ i ∈ Finset.range l.length, g i (l.getD i a0) := by
  induction l with
  | nil => intro g; simp
  | cons a l ih =>
    intro g
    rw [List.mapIdx_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ']
    rw [ih (fun i => g (i + 1))]
    simp [List.getD_cons_succ, List.getD_cons_zero, add_comm]

theorem M6_mapIdx_aeval {A : Type} [CommRing A] (x : A) (l : List ℤ) :
    ∀ g : ℕ → ℤ → Polynomial ℤ,
      Polynomial.aeval x (l.mapIdx g).sum = (l.mapIdx fun i a => Polynomial.aeval x (g i a)).sum := by
  induction l with
  | nil => intro g; simp
  | cons a l ih =>
    intro g
    rw [List.mapIdx_cons, List.mapIdx_cons, List.sum_cons, List.sum_cons, map_add, ih]

theorem M6_polyOf_aeval {A : Type} [CommRing A] (x : A) (N : List ℤ) :
    Polynomial.aeval x (polyOf N) =
      ∑ i ∈ Finset.range N.length, algebraMap ℤ A (N.getD i 0) * x ^ i := by
  unfold polyOf
  rw [M6_mapIdx_aeval, M6_mapIdx_sum (0 : ℤ)]
  simp

theorem M6_coe (N : List ℤ) : ((N : List ℚ)) = N.map (fun a : ℤ => (a : ℚ)) := by
  simp [List.map_eq_flatMap]

theorem M6_ofCoords_sum (φ : Polynomial ℤ) (l : List ℚ) :
    ofCoords φ l = ∑ i ∈ Finset.range l.length,
      algebraMap ℚ (Kφ φ) (l.getD i 0) * AdjoinRoot.root _ ^ i := by
  unfold ofCoords
  exact M6_mapIdx_sum (0 : ℚ) l _

/-! Statements. -/

theorem partitionFn_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (S0 : Shape)
    (g : Fns S0 R) : f (partitionFn S0 R g) = partitionFn S0 S (fun c y => f (g c y)) := by
  unfold partitionFn
  simp only [map_sum, map_prod]

theorem cShape_map {R S : Type} (f : R → S) (C : Circ R) : cShape (C.map f) = cShape C := by
  unfold cShape
  rw [M6_cSD]

theorem cVal_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (C : Circ R) (c : ℕ)
    (σ : ℕ → Bool) : cVal S (C.map ⇑f) c σ = f (cVal R C c σ) := by
  unfold cVal
  simp only [M6_keptG, M6_actQ, M6_segBase, M6_tcnt, M6_locOut, M6_locIn, M6_gateAt_map,
    M6_entry]
  rw [show (C.map f).x = C.x from rfl, show (C.map f).y = C.y from rfl]
  split_ifs <;> simp

theorem ampMap : AmpMap := by
  intro R S _ _ f C
  unfold amp
  show f (circMat R C.n C.gates (basisOf C.n C.y) (basisOf C.n C.x)) =
    circMat S C.n (C.gates.map fun g => g.map f) (basisOf C.n C.y) (basisOf C.n C.x)
  rw [M6_circMat]
  rfl

theorem ofCoordsInj : OfCoordsInj := by
  intro φ hφ l l' hl hl'
  have hm : (φ.map (Int.castRingHom ℚ)).Monic := hφ.map _
  have hdeg : (φ.map (Int.castRingHom ℚ)).natDegree = φ.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective φ
  let pb := AdjoinRoot.powerBasis' hm
  have hdim : pb.dim = l.length := by rw [AdjoinRoot.powerBasis'_dim, hdeg, hl]
  have hdim' : pb.dim = l'.length := by rw [AdjoinRoot.powerBasis'_dim, hdeg, hl']
  have e : ∀ L : List ℚ, L.length = pb.dim →
      ofCoords φ L = ∑ i : Fin pb.dim, algebraMap ℚ (Kφ φ) (L.getD i 0) * pb.gen ^ (i : ℕ) := by
    intro L hL
    rw [M6_ofCoords_sum, hL, AdjoinRoot.powerBasis'_gen hm]
    exact (Fin.sum_univ_eq_sum_range
      (fun i => algebraMap ℚ (Kφ φ) (L.getD i 0) * AdjoinRoot.root _ ^ i) pb.dim).symm
  intro hinj
  have hsum : ∑ i : Fin pb.dim, (l.getD i 0 - l'.getD i 0) • pb.basis i = 0 := by
    simp only [pb.basis_eq_pow, Algebra.smul_def, map_sub, sub_mul, Finset.sum_sub_distrib]
    rw [sub_eq_zero, ← e l hdim.symm, ← e l' hdim'.symm, hinj]
  have hzero := (Fintype.linearIndependent_iff.mp pb.basis.linearIndependent)
    (fun i => l.getD i 0 - l'.getD i 0) hsum
  apply List.ext_getElem (hdim.symm.trans hdim')
  intro i h1 h2
  have hi : i < pb.dim := by rw [hdim]; exact h1
  have := hzero ⟨i, hi⟩
  simp only at this
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
  exact sub_eq_zero.mp this

theorem ofFrac_eq (φ : Polynomial ℤ) (N : List ℤ) (D : ℕ) (hD : 1 ≤ D) :
    (D : Kφ φ) * ofFrac φ N D = phiHom φ (polyOf N) := by
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  have h2 : ∀ p : Polynomial ℤ,
      AdjoinRoot.mk (φ.map (Int.castRingHom ℚ)) (Polynomial.map (Int.castRingHom ℚ) p) =
        Polynomial.aeval (AdjoinRoot.root (φ.map (Int.castRingHom ℚ))) p := by
    intro p
    rw [← AdjoinRoot.aeval_eq]
    exact Polynomial.aeval_map_algebraMap ℚ _ p
  have hphi : phiHom φ (polyOf N) =
      Polynomial.aeval (AdjoinRoot.root (φ.map (Int.castRingHom ℚ))) (polyOf N) := h2 _
  rw [hphi, ofFrac, M6_ofCoords_sum, M6_coe]
  simp only [List.length_map]
  rw [Finset.mul_sum]
  refine Eq.trans ?_ (M6_polyOf_aeval _ N).symm
  apply Finset.sum_congr rfl
  intro i _
  have hget : ((N.map fun a : ℤ => (a : ℚ)).map fun a : ℚ => a / (D : ℚ)).getD i 0 =
      ((N.getD i 0 : ℤ) : ℚ) / (D : ℚ) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases N[i]? with _ | a <;> simp
  rw [hget]
  have hq : (D : ℚ) * (((N.getD i 0 : ℤ) : ℚ) / (D : ℚ)) = ((N.getD i 0 : ℤ) : ℚ) := by
    field_simp
  have key : (D : Kφ φ) * algebraMap ℚ (Kφ φ) (((N.getD i 0 : ℤ) : ℚ) / (D : ℚ)) =
      algebraMap ℤ (Kφ φ) (N.getD i 0) := by
    rw [← map_natCast (algebraMap ℚ (Kφ φ)) D, ← map_mul, hq]
    simp
  rw [← mul_assoc, key]
  rfl

end RingCSP.Circ
