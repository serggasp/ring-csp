module

public import RingCSP.Circ.Parse
public import RingCSP.Circ.Shape
public import RingCSP.Circ.Scale
public import RingCSP.Circ.PartFn
public import RingCSP.Circ.Kron
public import RingCSP.Circ.RedPhi

@[expose] public section

namespace RingCSP.Circ

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCircuits RingCSPSpecHamSparse RingCSP.Unif RingCSP.Value RingCSP.Cont RingCSP.Rcsp Groundwork
/-! ### Helpers -/

theorem SelSem_idleOK_map {α β : Type} (f : α → β) (C : Circ α) :
    idleOK (C.map f) = idleOK C := by
  unfold idleOK
  rw [Z2_actQ_map]
  rfl

theorem SelSem_shape_map {α β : Type} (f : α → β) (C : Circ α) (hC : C.Shape) :
    (C.map f).Shape := by
  obtain ⟨h1, h2, h3⟩ := hC
  refine ⟨h1, h2, fun g hg => ?_⟩
  have hg' : g ∈ C.gates.map (fun g => g.map f) := hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg'
  obtain ⟨q1, q2, q3⟩ := h3 g0 hg0
  exact ⟨q1, q2, by simpa [Gate.map, Gate.arity] using q3⟩

theorem SelSem_ofCoords_zero (φ : Polynomial ℤ) : ∀ (l : List ℚ), (∀ a ∈ l, a = 0) →
    ofCoords φ l = 0 := by
  intro l
  induction l with
  | nil => intro _; exact Z2_ofCoords_nil φ
  | cons a l ih =>
    intro h
    rw [Z2_ofCoords_cons, ih (fun b hb => h b (List.mem_cons_of_mem _ hb)), h a (by simp)]
    simp

theorem SelSem_ofFrac_zero (φ : Polynomial ℤ) (d : ℕ) :
    ofFrac φ (List.replicate d (0 : ℤ)) 1 = 0 := by
  unfold ofFrac
  apply SelSem_ofCoords_zero
  intro b hb
  obtain ⟨a, ha, hba⟩ := List.mem_map.1 hb
  have ha0 : a = 0 := by
    simp at ha
    exact ha.2
  rw [← hba, ha0]
  simp

theorem SelSem_keptG_nil {α : Type} (C : Circ α) (h0 : actQ C = []) : keptG C = [] := by
  unfold keptG
  rw [List.filter_eq_nil_iff]
  intro j hj hp
  have hne : (gateAt C j).qubits ≠ [] := by
    intro h
    simp [h] at hp
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ hne
  have hj' : j < C.gates.length := List.mem_range.1 hj
  have hmem : gateAt C j ∈ C.gates := by
    unfold gateAt
    rw [List.getD_eq_getElem _ _ hj']
    exact List.getElem_mem hj'
  have hqa : q ∈ actQ C := (M4_mem_actQ C q).2 ⟨gateAt C j, hmem, hq⟩
  rw [h0] at hqa
  exact List.not_mem_nil hqa

theorem SelSem_card {α : Type} (C : Circ α) :
    Fintype.card (cShape C).FullAssign = 2 ^ nSeg C := by
  rw [Fintype.card_pi]
  simp only [cShape_dom]
  rw [Finset.prod_const, Finset.card_univ]
  simp only [Fintype.card_fin]
  exact congrArg (2 ^ ·) (cShape_n C)

theorem SelSem_part_one (R : Type) [CommRing R] (C : Circ R) (h0 : actQ C = []) :
    partitionFn (cShape C) R (cFns R C) = 1 := by
  have hk := SelSem_keptG_nil C h0
  have hm : (cShape C).m = 0 := by
    rw [cShape_m, M5_len, hk, h0]
    rfl
  have hn : nSeg C = 0 := by
    unfold nSeg
    rw [h0]
    rfl
  have : IsEmpty (Fin (cShape C).m) := by
    rw [hm]
    infer_instance
  have hprod : ∀ φ' : (cShape C).FullAssign,
      ∏ c : Fin (cShape C).m, cFns R C c (fun x => φ' x) = 1 :=
    fun φ' => Finset.prod_eq_one (fun c _ => (IsEmpty.false c).elim)
  unfold partitionFn
  simp only [hprod]
  rw [Finset.sum_const, Finset.card_univ, SelSem_card, hn]
  simp

theorem SelSem_foldl_phi (φ : Polynomial ℤ) (hφ : φ.Monic) (hd : 1 ≤ φ.natDegree)
    (g : ℕ → List ℤ) : ∀ (L : List ℕ) (acc : List ℤ),
    phiHom φ (polyOf (L.foldl (fun a j => mulRed φ.natDegree (redOf φ) a (g j)) acc)) =
      phiHom φ (polyOf acc) * (L.map fun j => phiHom φ (polyOf (g j))).prod := by
  intro L
  induction L with
  | nil => intro acc; simp
  | cons j L ih =>
    intro acc
    rw [List.foldl_cons, ih, List.map_cons, List.prod_cons, phiHom_mulRed φ hφ hd]
    ring

theorem SelSem_foldl_len (d : ℕ) (red : List ℤ) (g : ℕ → List ℤ) : ∀ (L : List ℕ)
    (acc : List ℤ), acc.length = d →
    (L.foldl (fun a j => mulRed d red a (g j)) acc).length = d := by
  intro L
  induction L with
  | nil => intro acc h; simpa using h
  | cons j L ih =>
    intro acc _
    rw [List.foldl_cons]
    exact ih _ (mulRed_length d red _ _)

theorem SelSem_oneCoords_len (d : ℕ) (hd : 1 ≤ d) : (oneCoords d).length = d := by
  unfold oneCoords
  rw [if_neg (by omega)]
  simp only [List.length_cons, List.length_replicate]
  omega

theorem cSel_inl_idle (φ : Polynomial ℤ) (hφ : φ.Monic) (hd : 1 ≤ φ.natDegree)
    (C : Circ (List ℚ)) (hC : C.Shape) (hcl : CoordsLen φ.natDegree C)
    (h : idleOK (toParsed C) = false) :
    cSel φ.natDegree (redOf φ) (exactInput C) =
      .inl (exactOutput (List.replicate φ.natDegree 0) 1) ∧
      ofFrac φ (List.replicate φ.natDegree (0 : ℤ)) 1 = amp (C.map (ofCoords φ)) := by
  have hp := cParse_exactInput φ.natDegree hd C hC hcl
  have h' : idleOK C = false := by
    rw [← SelSem_idleOK_map (fun l : List ℚ => l.map fun q => (q.num, q.den)) C]
    exact h
  refine ⟨?_, ?_⟩
  · simp [cSel, hp, h]
  · have hC' := SelSem_shape_map (ofCoords φ) C hC
    have hamp : amp (C.map (ofCoords φ)) = 0 := by
      rw [partitionFn_cFns _ _ hC']
      simp [idleF, SelSem_idleOK_map, h']
    rw [hamp]
    exact SelSem_ofFrac_zero φ _

theorem cSel_inl_scalar (φ : Polynomial ℤ) (hφ : φ.Monic) (hd : 1 ≤ φ.natDegree)
    (C : Circ (List ℚ)) (hC : C.Shape) (hcl : CoordsLen φ.natDegree C)
    (h : idleOK (toParsed C) = true) (h0 : actQ (toParsed C) = []) :
    cSel φ.natDegree (redOf φ) (exactInput C) =
      .inl (exactOutput (gNumOf φ.natDegree (redOf φ) (toParsed C)) (Dden (toParsed C))) ∧
      (gNumOf φ.natDegree (redOf φ) (toParsed C)).length = φ.natDegree ∧
      ofFrac φ (gNumOf φ.natDegree (redOf φ) (toParsed C)) (Dden (toParsed C)) =
        amp (C.map (ofCoords φ)) := by
  have hp := cParse_exactInput φ.natDegree hd C hC hcl
  have hsel : cSel φ.natDegree (redOf φ) (exactInput C) =
      .inl (exactOutput (gNumOf φ.natDegree (redOf φ) (toParsed C)) (Dden (toParsed C))) := by
    simp [cSel, hp, h, h0]
  have h0C : actQ C = [] := by
    rw [← Z2_actQ_map (fun l : List ℚ => l.map fun q => (q.num, q.den)) C]
    exact h0
  have hidC : idleOK C = true := by
    rw [← SelSem_idleOK_map (fun l : List ℚ => l.map fun q => (q.num, q.den)) C]
    exact h
  have hC' := SelSem_shape_map (ofCoords φ) C hC
  set d := φ.natDegree with hd_def
  set C' := toParsed C with hC'_def
  have hDpos : 1 ≤ Dden C' := Dden_pos C'
  have hkept : keptG C' = [] := SelSem_keptG_nil C' h0
  have hS : ((List.range C'.gates.length).filter fun j => (gateAt C' j).qubits.isEmpty) =
      (List.range C.gates.length).filter fun j => (gateAt C j).qubits.isEmpty := by
    rw [hC'_def, Z2_toParsed_len]
    apply List.filter_congr
    intro j _
    exact congrArg List.isEmpty (Z2_qub_map
      (fun l : List ℚ => l.map fun q : ℚ => (q.num, q.den)) C j)
  have hDd : Dden C' = (((List.range C.gates.length).filter fun j => (gateAt C j).qubits.isEmpty).map
      fun j => qden (gateAt C' j)).prod := by
    rw [Dden_split]
    simp only [hkept, List.length_nil, List.range_zero, List.map_nil, List.prod_nil, one_mul]
    rw [hS]
  have hsc : scalF (Kφ φ) (C.map (ofCoords φ)) =
      ((((List.range C.gates.length).filter fun j => (gateAt C j).qubits.isEmpty).map
        fun j => ofCoords φ ((gateAt C j).mat.getD 0 []))).prod := by
    unfold scalF
    simp only [Z2_len_map, Z2_gateAt_map, Z2_entry_map _ (Z2_ofCoords_nil φ),
      zero_mul, zero_add]
    rfl
  have h1 : phiHom φ (polyOf (oneCoords d)) = 1 := by
    unfold oneCoords
    rw [Z2_polyOf_oneCoords _ hd, map_one]
  have hfold : phiHom φ (polyOf (gNumOf d (redOf φ) C')) =
      phiHom φ (polyOf (oneCoords d)) *
        ((((List.range C.gates.length).filter fun j => (gateAt C j).qubits.isEmpty).map
          fun j => phiHom φ (polyOf (padTo d (scaleE (qden (gateAt C' j))
            ((gateAt C' j).mat.getD 0 []))))).prod) := by
    unfold gNumOf
    rw [hS]
    exact SelSem_foldl_phi φ hφ hd (fun j => padTo d (scaleE (qden (gateAt C' j))
      ((gateAt C' j).mat.getD 0 []))) _ _
  have hpj : ∀ j, phiHom φ (polyOf (padTo d (scaleE (qden (gateAt C' j))
      ((gateAt C' j).mat.getD 0 [])))) =
      ((qden (gateAt C' j) : ℕ) : Kφ φ) * ofCoords φ ((gateAt C j).mat.getD 0 []) := by
    intro j
    have hlen : (scaleE (qden (gateAt C' j)) ((gateAt C' j).mat.getD 0 [])).length ≤ d := by
      unfold scaleE
      rw [List.length_map]
      exact Z2_entry_len d C' (Z2_toParsed_L d C hcl) j 0
    rw [Z3_polyOf_padTo d _ hlen]
    have hg : gateAt C' j = (gateAt C j).map (fun l : List ℚ => l.map fun q : ℚ => (q.num, q.den)) :=
      Z2_gateAt_map _ C j
    rw [hg]
    exact Z2_kept φ (gateAt C j) 0 0 rfl
  have hkeyN : phiHom φ (polyOf (gNumOf d (redOf φ) C')) =
      ((Dden C' : ℕ) : Kφ φ) * scalF (Kφ φ) (C.map (ofCoords φ)) := by
    rw [hfold, h1, one_mul, hsc]
    have hmap : ((List.range C.gates.length).filter fun j => (gateAt C j).qubits.isEmpty).map
        (fun j => phiHom φ (polyOf (padTo d (scaleE (qden (gateAt C' j))
          ((gateAt C' j).mat.getD 0 []))))) =
        ((List.range C.gates.length).filter fun j => (gateAt C j).qubits.isEmpty).map
          (fun j => ((qden (gateAt C' j) : ℕ) : Kφ φ) * ofCoords φ ((gateAt C j).mat.getD 0 [])) :=
      List.map_congr_left (fun j _ => hpj j)
    rw [hmap, hDd, Nat.cast_list_prod, List.map_map, ← List.prod_map_mul]
    simp
  have hamp : amp (C.map (ofCoords φ)) = scalF (Kφ φ) (C.map (ofCoords φ)) := by
    rw [partitionFn_cFns _ _ hC']
    have hi : idleF (Kφ φ) (C.map (ofCoords φ)) = 1 := by
      simp [idleF, SelSem_idleOK_map, hidC]
    rw [hi, SelSem_part_one _ _ (by rw [Z2_actQ_map]; exact h0C)]
    ring
  refine ⟨hsel, ?_, ?_⟩
  · unfold gNumOf
    exact SelSem_foldl_len d (redOf φ) _ _ _ (SelSem_oneCoords_len d hd)
  · have hu : IsUnit ((Dden C' : ℕ) : Kφ φ) := by
      have h1 : IsUnit ((Dden C' : ℕ) : ℚ) :=
        isUnit_iff_ne_zero.2 (by exact_mod_cast (show Dden C' ≠ 0 by omega))
      simpa using h1.map (algebraMap ℚ (Kφ φ))
    rw [hamp]
    apply IsUnit.mul_left_cancel hu
    rw [ofFrac_eq φ _ _ hDpos, hkeyN]

/-! ### Helpers for the table lookup -/

theorem SelSem_range_getD {β : Type} (M : ℕ) (F : ℕ → β) (x : ℕ) (d : β) (hx : x < M) :
    ((List.range M).map F).getD x d = F x := by
  rw [List.getD_eq_getElem _ _ (by simpa using hx), List.getElem_map, List.getElem_range]

theorem SelSem_binIdx_cons (a : ℕ) (ys : List ℕ) : binIdx (a :: ys) = a + 2 * binIdx ys := rfl

theorem SelSem_binIdx_lt : ∀ ys : List ℕ, (∀ a ∈ ys, a < 2) → binIdx ys < 2 ^ ys.length
  | [], _ => by simp [binIdx]
  | a :: ys, h => by
    have ha : a < 2 := h a (by simp)
    have ih := SelSem_binIdx_lt ys (fun b hb => h b (by simp [hb]))
    rw [SelSem_binIdx_cons, List.length_cons, pow_succ]
    omega

theorem SelSem_digit : ∀ (ys : List ℕ), (∀ a ∈ ys, a < 2) → ∀ r : ℕ, r < ys.length →
    binIdx ys / 2 ^ r % 2 = ys.getD r 0
  | [], _, r, hr => by simp at hr
  | a :: ys, h, 0, _ => by
    have ha : a < 2 := h a (by simp)
    simp only [SelSem_binIdx_cons, pow_zero, Nat.div_one, List.getD_cons_zero]
    omega
  | a :: ys, h, r + 1, hr => by
    have ha : a < 2 := h a (by simp)
    have ih := SelSem_digit ys (fun b hb => h b (by simp [hb])) r (by simpa using hr)
    rw [SelSem_binIdx_cons, List.getD_cons_succ, ← ih, pow_succ', ← Nat.div_div_eq_div_mul]
    have h2 : (a + 2 * binIdx ys) / 2 = binIdx ys := by omega
    rw [h2]

theorem SelSem_flatRat_len (e : List ℚ) : (e.flatMap ratNats).length = 2 * e.length := by
  induction e with
  | nil => rfl
  | cons a e ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil,
      ratNats] at ih ⊢
    omega

theorem SelSem_encNats_ge : ∀ l : List ℕ, l.length ≤ (encNats l).length
  | [] => by simp [encNats]
  | a :: l => by
    have ih := SelSem_encNats_ge l
    have ha : 1 ≤ (encNat a).length := by
      unfold encNat
      simp
    unfold encNats at ih ⊢
    simp only [List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

theorem SelSem_flat_ge : ∀ (M : List (List ℚ)), (∀ e ∈ M, 1 ≤ e.length) →
    M.length ≤ ((M.map fun l => l.flatMap ratNats).flatten).length
  | [], _ => by simp
  | e :: M, h => by
    have he : 1 ≤ e.length := h e (by simp)
    have ih := SelSem_flat_ge M (fun e' he' => h e' (by simp [he']))
    have hl := SelSem_flatRat_len e
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    omega

theorem SelSem_mem_flatten_le {β : Type} : ∀ (L : List (List β)) (l : List β), l ∈ L →
    l.length ≤ L.flatten.length
  | [], _, h => by simp at h
  | L :: Ls, l, h => by
    rcases List.mem_cons.1 h with rfl | h'
    · simp
    · have ih := SelSem_mem_flatten_le Ls l h'
      simp only [List.flatten_cons, List.length_append]
      omega

theorem SelSem_gate_le (d : ℕ) (hd : 1 ≤ d) (C : Circ (List ℚ)) (hC : C.Shape)
    (hcl : CoordsLen d C) (g : RingCSPSpecCircuits.Gate (List ℚ)) (hg : g ∈ C.gates) :
    4 ^ g.arity ≤ (exactInput C).length := by
  have hgm : g.mat.length = 4 ^ g.arity := (hC.2.2 g hg).2.2
  have h1 : g.mat.length ≤ ((g.mat.map fun l => l.flatMap ratNats).flatten).length := by
    have := SelSem_flat_ge g.mat (fun e he => by
      have := hcl g hg e he
      omega)
    simpa using this
  have h2 : ((g.mat.map fun l => l.flatMap ratNats).flatten).length ≤
      (C.nats fun l => l.flatMap ratNats).length := by
    have hmem : (g.qubits.length :: g.qubits ++ (g.mat.map fun l => l.flatMap ratNats).flatten) ∈
        C.gates.map (fun g => g.qubits.length :: g.qubits ++
          (g.mat.map fun l => l.flatMap ratNats).flatten) :=
      List.mem_map_of_mem hg
    have h3 := SelSem_mem_flatten_le _ _ hmem
    unfold Circ.nats
    simp only [List.length_append, List.length_cons] at h3 ⊢
    omega
  have h3 := SelSem_encNats_ge (C.nats fun l => l.flatMap ratNats)
  unfold exactInput
  rw [← hgm]
  omega

theorem SelSem_sdScope {α : Type} (C : Circ α) (c : Fin (cShape C).m) :
    (cSDn C).scope c.val = (scopeList (cShape C) c).map Fin.val := by
  unfold cSDn sdata SData.scope
  rw [List.getD_eq_getElem _ _ (by simpa using c.isLt)]
  simp

theorem SelSem_scope_le (d : ℕ) (hd : 1 ≤ d) (C : Circ (List ℚ)) (hC : C.Shape)
    (hcl : CoordsLen d C) (c : Fin (cShape (toParsed C)).m) :
    ((cSDn (toParsed C)).scope c.val).length ≤ 2 * Nat.log 2 ((exactInput C).length + 2) + 2 := by
  have hk : (toParsed C).ArityLE (Nat.log 2 ((exactInput C).length + 2) + 1) := by
    intro g' hg'
    have hg'' : g' ∈ C.gates.map (fun g => g.map fun l : List ℚ => l.map fun q : ℚ => (q.num, q.den)) :=
      hg'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hg''
    have h4 := SelSem_gate_le d hd C hC hcl g hg
    have h5 : g.arity ≤ Nat.log 2 ((exactInput C).length + 2) := by
      apply Nat.le_log_of_pow_le (by norm_num)
      calc 2 ^ g.arity ≤ 4 ^ g.arity := Nat.pow_le_pow_left (by norm_num) _
        _ ≤ (exactInput C).length := h4
        _ ≤ (exactInput C).length + 2 := by omega
    show (g.map _).arity ≤ _
    simp only [Gate.arity, Gate.map] at h5 ⊢
    omega
  have hlen := M4_cScope_len (toParsed C) (Nat.log 2 ((exactInput C).length + 2) + 1) hk (by omega)
  have hmem := hlen _ (M4_getD_mem (cScopes (toParsed C)) c.val c.isLt [])
  have hcard := M4_card_le (toParsed C) c
  rw [M4_filter_scope] at hcard
  rw [SelSem_sdScope, List.length_map]
  have hl : (scopeList (cShape (toParsed C)) c).length = ((cShape (toParsed C)).scope c).card := by
    unfold scopeList
    exact Finset.length_sort _
  rw [hl]
  omega

theorem SelSem_val_congr {α : Type} (C : Circ α) (c : Fin (cShape C).m)
    (y : (cShape C).Assign ((cShape C).scope c)) (a b : Fin (cShape C).n)
    (ha : a ∈ (cShape C).scope c) (hb : b ∈ (cShape C).scope c) (h : a = b) :
    (y ⟨a, ha⟩).val = (y ⟨b, hb⟩).val := by
  subst h
  rfl

theorem SelSem_ysOf_getD {α : Type} (C : Circ α) (c : Fin (cShape C).m)
    (y : (cShape C).Assign ((cShape C).scope c)) (r : ℕ)
    (hr : r < (scopeList (cShape C) c).length) :
    (ysOf (cShape C) c y).getD r 0 =
      (y ⟨(scopeList (cShape C) c)[r], (Finset.mem_sort _).1 (List.getElem_mem hr)⟩).val := by
  have hr' : r < (scopeList (cShape C) c).attach.length := by simpa using hr
  have e : ((scopeList (cShape C) c).attach[r]'hr').1 = (scopeList (cShape C) c)[r] := by
    simp [List.getElem_attach]
  unfold ysOf
  rw [List.getD_eq_getElem _ _ (by simpa using hr'), List.getElem_map]
  exact SelSem_val_congr C c y _ _ _ _ e

theorem SelSem_asgV_agree {α : Type} (C : Circ α) (c : Fin (cShape C).m)
    (y : (cShape C).Assign ((cShape C).scope c)) (v : ℕ) :
    asgV ((cSDn C).scope c.val) (binIdx (ysOf (cShape C) c y)) v = asgOf C c y v := by
  rw [SelSem_sdScope]
  have hdom : ∀ (a : Fin (cShape C).n) (ha : a ∈ (cShape C).scope c),
      (y ⟨a, ha⟩).val < 2 :=
    fun a ha => lt_of_lt_of_eq (y ⟨a, ha⟩).isLt (cShape_dom C a)
  have hlt : ∀ a ∈ ysOf (cShape C) c y, a < 2 := by
    intro a ha
    unfold ysOf at ha
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha
    exact hdom _ _
  have hlenYs : (ysOf (cShape C) c y).length = (scopeList (cShape C) c).length := by
    unfold ysOf
    simp
  have hnd : ((scopeList (cShape C) c).map Fin.val).Nodup :=
    (Finset.sort_nodup _ _).map Fin.val_injective
  by_cases hvs : v ∈ (scopeList (cShape C) c).map Fin.val
  · obtain ⟨x, hxL, rfl⟩ := List.mem_map.1 hvs
    obtain ⟨r, hr, hrx⟩ := List.getElem_of_mem hxL
    have hidx : ((scopeList (cShape C) c).map Fin.val).idxOf x.val = r := by
      have h := hnd.idxOf_getElem r (by simpa using hr)
      rw [List.getElem_map, hrx] at h
      exact h
    have hxmem : x ∈ (cShape C).scope c := (Finset.mem_sort _).1 hxL
    have hxmem' : (⟨x.val, x.isLt⟩ : Fin (cShape C).n) ∈ (cShape C).scope c := by
      simpa using hxmem
    unfold asgV
    rw [hidx, SelSem_digit _ hlt r (by rw [hlenYs]; exact hr), SelSem_ysOf_getD C c y r hr]
    simp only [asgOf]
    rw [dif_pos x.isLt, dif_pos hxmem']
    exact congrArg (fun z => decide (z = 1)) (SelSem_val_congr C c y _ _ _ _ (by rw [hrx]))
  · have hidx : ((scopeList (cShape C) c).map Fin.val).idxOf v =
        ((scopeList (cShape C) c).map Fin.val).length := List.idxOf_of_notMem hvs
    unfold asgV
    rw [hidx, List.length_map]
    have hB := SelSem_binIdx_lt _ hlt
    rw [hlenYs] at hB
    have hz : binIdx (ysOf (cShape C) c y) / 2 ^ (scopeList (cShape C) c).length = 0 :=
      Nat.div_eq_of_lt hB
    rw [hz]
    simp only [asgOf]
    by_cases hin : v < (cShape C).n
    · rw [dif_pos hin]
      by_cases hm : (⟨v, hin⟩ : Fin (cShape C).n) ∈ (cShape C).scope c
      · exact absurd (show v ∈ (scopeList (cShape C) c).map Fin.val from
          List.mem_map.2 ⟨⟨v, hin⟩, (Finset.mem_sort _).2 hm, rfl⟩) hvs
      · rw [dif_neg hm]
        rfl
    · rw [dif_neg hin]
      rfl

theorem SelSem_cValZ_congr (d : ℕ) (C : Circ (List (ℤ × ℕ))) (c : ℕ)
    (hc : c < (cScopes C).length) (σ σ' : ℕ → Bool)
    (h : ∀ v ∈ (cScopes C).getD c [], σ v = σ' v) :
    cValZ d C c σ = cValZ d C c σ' := by
  have hlen := M5_len C
  unfold cValZ
  by_cases h1 : c < (keptG C).length
  · rw [M5_getD_kept C c h1] at h
    generalize (keptG C).getD c 0 = j at h ⊢
    have hin : ∀ q ∈ (gateAt C j).qubits, σ (inSeg C j q) = σ' (inSeg C j q) := fun q hq =>
      h _ (by unfold gateScope; exact List.mem_append_left _ (List.mem_map_of_mem hq))
    have hout : ∀ q ∈ (gateAt C j).qubits, σ (outSeg C j q) = σ' (outSeg C j q) := fun q hq =>
      h _ (by unfold gateScope; exact List.mem_append_right _ (List.mem_map_of_mem hq))
    have hl1 : locIn C j σ = locIn C j σ' := by
      unfold locIn; congr 1; apply List.map_congr_left; intro q hq
      show (if σ (inSeg C j q) then 1 else 0) = (if σ' (inSeg C j q) then 1 else 0)
      rw [hin q hq]
    have hl2 : locOut C j σ = locOut C j σ' := by
      unfold locOut; congr 1; apply List.map_congr_left; intro q hq
      show (if σ (outSeg C j q) then 1 else 0) = (if σ' (outSeg C j q) then 1 else 0)
      rw [hout q hq]
    simp only [if_pos h1, hl1, hl2]
  · by_cases h2 : c < (keptG C).length + (actQ C).length
    · rw [M5_getD_act C c (by omega) h2] at h
      have hv := h _ (List.mem_singleton_self _)
      simp only [if_neg h1, if_pos h2, hv]
    · have h3 : c < (keptG C).length + (actQ C).length + (actQ C).length := by omega
      rw [M5_getD_last C c (by omega) h3] at h
      have hv := h _ (List.mem_singleton_self _)
      have e : c - (keptG C).length - (actQ C).length
          = c - ((keptG C).length + (actQ C).length) := by omega
      simp only [if_neg h1, if_neg h2, e, hv]

theorem SelSem_ys_lt {α : Type} (C : Circ α) (c : Fin (cShape C).m)
    (y : (cShape C).Assign ((cShape C).scope c)) : ∀ a ∈ ysOf (cShape C) c y, a < 2 := by
  have hdom : ∀ (a : Fin (cShape C).n) (ha : a ∈ (cShape C).scope c),
      (y ⟨a, ha⟩).val < 2 :=
    fun a ha => lt_of_lt_of_eq (y ⟨a, ha⟩).isLt (cShape_dom C a)
  intro a ha
  unfold ysOf at ha
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha
  exact hdom _ _

theorem SelSem_entry (d K N L : ℕ) (C : Circ (List (ℤ × ℕ))) (c : Fin (cShape C).m)
    (y : (cShape C).Assign ((cShape C).scope c)) (hL : ((cSDn C).scope c.val).length ≤ L) :
    ((cTab d K N L C).getD c.val []).getD (binIdx (ysOf (cShape C) c y)) 0 =
      packZ K N (cValZ d C c.val (asgOf C c y)) := by
  have hc : c.val < (cSDn C).m := c.isLt
  have hlenYs : (ysOf (cShape C) c y).length = ((cSDn C).scope c.val).length := by
    rw [SelSem_sdScope]
    unfold ysOf
    simp
  have hB := SelSem_binIdx_lt _ (SelSem_ys_lt C c y)
  rw [hlenYs] at hB
  have hbd : binIdx (ysOf (cShape C) c y) < 2 ^ min ((cSDn C).scope c.val).length L := by
    rw [Nat.min_eq_left hL]
    exact hB
  unfold cTab
  rw [SelSem_range_getD _ _ _ _ hc]
  rw [SelSem_range_getD _ _ _ _ hbd]
  congr 1
  exact SelSem_cValZ_congr d C c.val c.isLt _ _ (fun v _ => SelSem_asgV_agree C c y v)

theorem SelSem_cEnv_final (d K N L : ℕ) (C : Circ (List (ℤ × ℕ))) (p : CPrep)
    (hK : p.K = K) (hN : p.N = N) (htab : p.tab = cTab d K N L C)
    (hL : ∀ c : Fin (cShape C).m, ((cSDn C).scope c.val).length ≤ L)
    (c : Fin (cShape C).m) (y : (cShape C).Assign ((cShape C).scope c)) :
    cEnv p (c.val, ysOf (cShape C) c y) = kronHom p.K p.N (polyOf (cValZ d C c.val (asgOf C c y))) := by
  dsimp only [cEnv, cOr]
  rw [htab, ZMod.natCast_mod, SelSem_entry d K N L C c y (hL c)]
  rw [hK, hN]
  exact packZ_cast K N _

theorem cSel_inr (φ : Polynomial ℤ) (hφ : φ.Monic) (hd : 1 ≤ φ.natDegree) (C : Circ (List ℚ))
    (hC : C.Shape) (hcl : CoordsLen φ.natDegree C) (h : idleOK (toParsed C) = true)
    (h0 : actQ (toParsed C) ≠ []) :
    ∃ p : CPrep, cSel φ.natDegree (redOf φ) (exactInput C) = .inr p ∧
      p.sd = sdata (cShape (toParsed C)) ∧ p.K = Kpar φ.natDegree (toParsed C) ∧
      p.D = Dpar φ.natDegree (toParsed C) ∧ p.den = Dden (toParsed C) ∧
      p.gNum = gNumOf φ.natDegree (redOf φ) (toParsed C) ∧
      ∀ (c : Fin (cShape (toParsed C)).m)
        (y : (cShape (toParsed C)).Assign ((cShape (toParsed C)).scope c)),
        cEnv p (c.val, ysOf (cShape (toParsed C)) c y) =
          kronHom p.K p.N
            (polyOf (cValZ φ.natDegree (toParsed C) c.val (asgOf (toParsed C) c y))) := by
  have hp := cParse_exactInput φ.natDegree hd C hC hcl
  have hsel : cSel φ.natDegree (redOf φ) (exactInput C) =
      .inr (cSDn (toParsed C), cTab φ.natDegree (Kpar φ.natDegree (toParsed C))
        (Kpar φ.natDegree (toParsed C) * (Dpar φ.natDegree (toParsed C) + 1))
        (2 * Nat.log 2 ((exactInput C).length + 2) + 2) (toParsed C),
        List.replicate (Kpar φ.natDegree (toParsed C)) (),
        List.replicate (Dpar φ.natDegree (toParsed C)) (),
        (gNumOf φ.natDegree (redOf φ) (toParsed C)).map zcode, Dden (toParsed C)) := by
    simp [cSel, hp, h, h0]
  refine ⟨_, hsel, rfl, ?_, ?_, rfl, ?_, ?_⟩
  · simp [CPrep.K]
  · simp [CPrep.D]
  · have hid : (zdecC ∘ zcode : ℤ → ℤ) = id := funext fun a => zdecC_zcode a
    simp only [CPrep.gNum, List.map_map, hid, List.map_id]
  · intro c y
    exact SelSem_cEnv_final φ.natDegree (Kpar φ.natDegree (toParsed C))
      (Kpar φ.natDegree (toParsed C) * (Dpar φ.natDegree (toParsed C) + 1))
      (2 * Nat.log 2 ((exactInput C).length + 2) + 2) (toParsed C) _
      (by simp [CPrep.K]) (by simp [CPrep.N, CPrep.K, CPrep.D]) rfl
      (fun c' => SelSem_scope_le φ.natDegree hd C hC hcl c') c y

end RingCSP.Circ
