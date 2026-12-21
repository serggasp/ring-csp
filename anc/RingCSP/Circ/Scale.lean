module

public import RingCSP.Circ.MDefs
public import RingCSP.Circ.Shape
public import RingCSP.Circ.MapHom

@[expose] public section

namespace RingCSP.Circ

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCircuits RingCSPSpecHamSparse RingCSP.Unif RingCSP.Value RingCSP.Cont RingCSP.Rcsp Groundwork

/-! ### Elementary list lemmas -/

theorem Z2_getD_mem {α : Type} (l : List α) (i : ℕ) (d : α) :
    l.getD i d = d ∨ l.getD i d ∈ l := by
  by_cases h : i < l.length
  · right
    rw [List.getD_eq_getElem _ _ h]
    exact List.getElem_mem h
  · left
    rw [List.getD_eq_default _ _ (by omega)]

theorem Z2_getD_bound (l : List ℤ) (B : ℤ) (hB : 0 ≤ B) (h : ∀ x ∈ l, |x| ≤ B) (e : ℕ) :
    |l.getD e 0| ≤ B := by
  rcases Z2_getD_mem l e 0 with h0 | h0
  · rw [h0, abs_zero]
    exact hB
  · exact h _ h0

theorem Z2_prod_filter (p q : ℕ → Bool) (hpq : ∀ x, q x = !p x) (f : ℕ → ℕ) :
    ∀ L : List ℕ, (L.map f).prod = ((L.filter q).map f).prod * ((L.filter p).map f).prod
  | [] => by simp
  | a :: L => by
    have ih := Z2_prod_filter p q hpq f L
    rw [List.map_cons, List.prod_cons, List.filter_cons, List.filter_cons, ih]
    cases h : p a
    · simp [h, hpq] <;> ring
    · simp [h, hpq] <;> ring

/-! ### Polynomials and coordinate lists -/

theorem Z2_shift {R β : Type} [CommRing R] (f : β → R) (x : R) (l : List β) :
    ∀ k : ℕ, (l.mapIdx fun i a => f a * x ^ (i + k)).sum =
      x ^ k * (l.mapIdx fun i a => f a * x ^ i).sum := by
  induction l with
  | nil => intro k; simp
  | cons b l ih =>
    intro k
    have h1 := ih (k + 1)
    have h2 := ih 1
    simp only [List.mapIdx_cons, List.sum_cons, Nat.zero_add, pow_zero, mul_one,
      show ∀ i, i + 1 + k = i + (k + 1) from fun i => by omega]
    rw [h1, h2]
    ring

theorem Z2_polyOf_nil : polyOf [] = 0 := by
  simp [polyOf]

theorem Z2_polyOf_cons (a : ℤ) (l : List ℤ) :
    polyOf (a :: l) = Polynomial.C a + Polynomial.X * polyOf l := by
  unfold polyOf
  simp only [List.mapIdx_cons, List.sum_cons, pow_zero, mul_one]
  have h := Z2_shift (Polynomial.C : ℤ →+* Polynomial ℤ) Polynomial.X l 1
  simp only [pow_one] at h
  rw [h]

theorem Z2_polyOf_coeff (l : List ℤ) (e : ℕ) : (polyOf l).coeff e = l.getD e 0 := by
  induction l generalizing e with
  | nil => simp [Z2_polyOf_nil]
  | cons a l ih =>
    rw [Z2_polyOf_cons]
    cases e with
    | zero =>
      rw [Polynomial.coeff_add, Polynomial.coeff_C, if_pos rfl, Polynomial.coeff_X_mul_zero,
        add_zero, List.getD_cons_zero]
    | succ e =>
      rw [Polynomial.coeff_add, Polynomial.coeff_C, if_neg (Nat.succ_ne_zero e), zero_add,
        Polynomial.coeff_X_mul, ih, List.getD_cons_succ]

theorem Z2_natDeg_polyOf (l : List ℤ) (D : ℕ) (h : ∀ e, D < e → l.getD e 0 = 0) :
    (polyOf l).natDegree ≤ D := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [Z2_polyOf_coeff]
  exact h N hN

theorem Z2_natDeg_of_len (l : List ℤ) (D : ℕ) (h : l.length ≤ D + 1) :
    (polyOf l).natDegree ≤ D := by
  apply Z2_natDeg_polyOf
  intro e he
  rw [List.getD_eq_default _ _ (by omega)]

theorem Z2_polyOf_replicate_zero (k : ℕ) : polyOf (List.replicate k 0) = 0 := by
  induction k with
  | zero => simp [Z2_polyOf_nil]
  | succ k ih => rw [List.replicate_succ, Z2_polyOf_cons, ih]; simp

theorem Z2_polyOf_oneCoords (d : ℕ) (hd : 1 ≤ d) : polyOf (if d = 0 then [] else 1 :: List.replicate (d - 1) 0) = 1 := by
  rw [if_neg (by omega), Z2_polyOf_cons, Z2_polyOf_replicate_zero]
  simp

theorem Z2_coeff_mul_le (f g : Polynomial ℤ) (A B : ℤ) (D : ℕ) (hg : g.natDegree ≤ D)
    (hf : ∀ e, |f.coeff e| ≤ A) (hgB : ∀ e, |g.coeff e| ≤ B) (e : ℕ) :
    |(f * g).coeff e| ≤ ((D : ℤ) + 1) * A * B := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (hf 0)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hgB 0)
  rw [Polynomial.coeff_mul]
  have hterm : ∀ x : ℕ × ℕ, |f.coeff x.1 * g.coeff x.2| ≤ if x.2 ≤ D then A * B else 0 := by
    intro x
    split_ifs with h
    · rw [abs_mul]
      exact mul_le_mul (hf _) (hgB _) (abs_nonneg _) hA
    · have hg0 : g.coeff x.2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hg0, mul_zero, abs_zero]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum fun x _ => hterm x) ?_)
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : ((Finset.HasAntidiagonal.antidiagonal e).filter fun x => x.2 ≤ D).card ≤ D + 1 := by
      calc _ ≤ (Finset.range (D + 1)).card := by
            apply Finset.card_le_card_of_injOn Prod.snd
            · intro x hx
              have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
              exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
            · intro x hx y hy hxy
              have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
              have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
              rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx' hy'
              exact Prod.ext (by omega) hxy
        _ = D + 1 := Finset.card_range _
    have hc' : (((Finset.HasAntidiagonal.antidiagonal e).filter fun x => x.2 ≤ D).card : ℤ) ≤
        (D : ℤ) + 1 := by
      exact_mod_cast hc
    calc (((Finset.HasAntidiagonal.antidiagonal e).filter fun x => x.2 ≤ D).card : ℤ) * (A * B)
        ≤ ((D : ℤ) + 1) * (A * B) := mul_le_mul_of_nonneg_right hc' (mul_nonneg hA hB)
      _ = ((D : ℤ) + 1) * A * B := by ring

theorem Z2_prod_coeff_le {ι : Type} [DecidableEq ι] (g : ι → Polynomial ℤ)
    (D : ι → ℕ) (B : ι → ℤ) : ∀ s : Finset ι, (∀ c ∈ s, (g c).natDegree ≤ D c) →
    (∀ c ∈ s, ∀ e, |(g c).coeff e| ≤ B c) →
    ∀ e, |(∏ c ∈ s, g c).coeff e| ≤ ∏ c ∈ s, ((D c : ℤ) + 1) * B c := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ _ e
    rw [Finset.prod_empty, Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> simp
  | insert a s ha ih =>
    intro hg hB e
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_comm (g a)]
    have ih' := ih (fun c hc => hg c (Finset.mem_insert_of_mem hc))
      (fun c hc => hB c (Finset.mem_insert_of_mem hc))
    refine le_trans (Z2_coeff_mul_le _ _ _ _ (D a) (hg a (Finset.mem_insert_self _ _)) ih'
      (hB a (Finset.mem_insert_self _ _)) e) (le_of_eq ?_)
    ring

theorem Z2_prod_natDeg_le {ι : Type} (s : Finset ι) (g : ι → Polynomial ℤ) (D : ι → ℕ)
    (hg : ∀ c ∈ s, (g c).natDegree ≤ D c) : (∏ c ∈ s, g c).natDegree ≤ ∑ c ∈ s, D c :=
  (Polynomial.natDegree_prod_le s g).trans (Finset.sum_le_sum hg)

theorem Z2_card_lt (M k : ℕ) : (Finset.univ.filter fun c : Fin M => c.val < k).card ≤ k := by
  have h := Finset.card_le_card_of_injOn (fun c : Fin M => c.val)
    (s := Finset.univ.filter fun c : Fin M => c.val < k) (t := Finset.range k) ?_ ?_
  · simpa using h
  · intro c hc
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hc)).2)
  · intro a _ b _ hab
    exact Fin.ext hab

theorem Z2_sum_ite_le (M k D : ℕ) : ∑ c : Fin M, (if c.val < k then D else 0) ≤ k * D := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right D (Z2_card_lt M k)

theorem Z2_prod_ite_le (M k : ℕ) (X : ℤ) (hX : 1 ≤ X) :
    ∏ c : Fin M, (if c.val < k then X else 1) ≤ X ^ k := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  exact pow_le_pow_right₀ hX (Z2_card_lt M k)

theorem Z2_card_full (C : Circ (List (ℤ × ℕ))) :
    Fintype.card (cShape C).FullAssign = 2 ^ nSeg C := by
  rw [Fintype.card_pi]
  simp only [cShape_dom]
  rw [Finset.prod_const, Finset.card_univ]
  simp only [Fintype.card_fin]
  exact congrArg (2 ^ ·) (cShape_n C)

/-! ### Values in `ℚ[t]/(φ)` -/

theorem Z2_ofCoords_nil (φ : Polynomial ℤ) : ofCoords φ [] = 0 := by
  simp [ofCoords]

theorem Z2_ofCoords_cons (φ : Polynomial ℤ) (a : ℚ) (l : List ℚ) :
    ofCoords φ (a :: l) =
      algebraMap ℚ (Kφ φ) a + AdjoinRoot.root (φ.map (Int.castRingHom ℚ)) * ofCoords φ l := by
  unfold ofCoords
  simp only [List.mapIdx_cons, List.sum_cons, pow_zero, mul_one]
  have h := Z2_shift (algebraMap ℚ (Kφ φ)) (AdjoinRoot.root (φ.map (Int.castRingHom ℚ))) l 1
  simp only [pow_one] at h
  rw [h]

theorem Z2_ofCoords_smul (φ : Polynomial ℤ) (c : ℚ) : ∀ l : List ℚ,
    ofCoords φ (l.map fun x => c * x) = algebraMap ℚ (Kφ φ) c * ofCoords φ l := by
  intro l
  induction l with
  | nil => simp [Z2_ofCoords_nil]
  | cons a l ih =>
    rw [List.map_cons, Z2_ofCoords_cons, Z2_ofCoords_cons, ih, map_mul]
    ring

theorem Z2_phiHom_C (φ : Polynomial ℤ) (a : ℤ) :
    phiHom φ (Polynomial.C a) = algebraMap ℚ (Kφ φ) (a : ℚ) := by
  simp [phiHom, AdjoinRoot.algebraMap_eq]

theorem Z2_phiHom_X (φ : Polynomial ℤ) :
    phiHom φ Polynomial.X = AdjoinRoot.root (φ.map (Int.castRingHom ℚ)) := by
  simp only [phiHom, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X]
  rfl

theorem Z2_phi_polyOf (φ : Polynomial ℤ) : ∀ l : List ℤ,
    phiHom φ (polyOf l) = ofCoords φ (l.map fun a : ℤ => (a : ℚ)) := by
  intro l
  induction l with
  | nil => simp [Z2_polyOf_nil, Z2_ofCoords_nil]
  | cons a l ih =>
    rw [Z2_polyOf_cons, map_add, map_mul, ih, Z2_phiHom_X, List.map_cons, Z2_ofCoords_cons,
      Z2_phiHom_C]

theorem Z2_coord_val (q : ℕ) (x : ℚ) (hd : x.den ∣ q) :
    (((x.num * ((q / max 1 x.den : ℕ) : ℤ)) : ℤ) : ℚ) = (q : ℚ) * x := by
  have hpos : 0 < x.den := Rat.den_pos x
  have hden : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [max_eq_right hpos, Int.cast_mul, Int.cast_natCast, Nat.cast_div hd hden]
  have hx : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
  rw [hx]
  field_simp

/-! ### Circuits mapped entrywise -/

theorem Z2_gateAt_map {α β : Type} (f : α → β) (C : Circ α) (j : ℕ) :
    gateAt (C.map f) j = (gateAt C j).map f := by
  unfold gateAt Circ.map
  exact List.getD_map C.gates ⟨[], []⟩ (n := j) (fun g => g.map f)

theorem Z2_qub_map {α β : Type} (f : α → β) (C : Circ α) (j : ℕ) :
    (gateAt (C.map f) j).qubits = (gateAt C j).qubits := by
  rw [Z2_gateAt_map]
  rfl

theorem Z2_len_map {α β : Type} (f : α → β) (C : Circ α) : (C.map f).gates.length = C.gates.length := by
  simp [Circ.map]

theorem Z2_occList_map {α β : Type} (f : α → β) (C : Circ α) (i : ℕ) :
    occList (C.map f) i = occList C i := by
  unfold occList
  rw [Z2_len_map]
  simp only [Z2_qub_map]

theorem Z2_tcnt_map {α β : Type} (f : α → β) (C : Circ α) (i : ℕ) :
    tcnt (C.map f) i = tcnt C i := by
  unfold tcnt
  rw [Z2_occList_map]

theorem Z2_actQ_map {α β : Type} (f : α → β) (C : Circ α) : actQ (C.map f) = actQ C := by
  have key : ∀ G : List (Gate α), (G.map (fun g => g.map f)).flatMap (fun g => g.qubits) =
      G.flatMap (fun g => g.qubits) := by
    intro G
    induction G with
    | nil => rfl
    | cons a G ih => rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, ih] <;> rfl
  unfold actQ
  rw [show (C.map f).gates.flatMap (fun g => g.qubits) = C.gates.flatMap (fun g => g.qubits) from
    key C.gates]

theorem Z2_segBase_map {α β : Type} (f : α → β) (C : Circ α) (i : ℕ) :
    segBase (C.map f) i = segBase C i := by
  unfold segBase
  rw [Z2_actQ_map]
  simp only [Z2_tcnt_map]

theorem Z2_keptG_map {α β : Type} (f : α → β) (C : Circ α) : keptG (C.map f) = keptG C := by
  unfold keptG
  rw [Z2_len_map]
  simp only [Z2_qub_map]

theorem Z2_inSeg_map {α β : Type} (f : α → β) (C : Circ α) (j q : ℕ) :
    inSeg (C.map f) j q = inSeg C j q := by
  unfold inSeg
  rw [Z2_segBase_map, Z2_occList_map]

theorem Z2_outSeg_map {α β : Type} (f : α → β) (C : Circ α) (j q : ℕ) :
    outSeg (C.map f) j q = outSeg C j q := by
  unfold outSeg
  rw [Z2_inSeg_map]

theorem Z2_locIn_map {α β : Type} (f : α → β) (C : Circ α) (j : ℕ) (σ : ℕ → Bool) :
    locIn (C.map f) j σ = locIn C j σ := by
  unfold locIn
  simp only [Z2_qub_map, Z2_inSeg_map]

theorem Z2_locOut_map {α β : Type} (f : α → β) (C : Circ α) (j : ℕ) (σ : ℕ → Bool) :
    locOut (C.map f) j σ = locOut C j σ := by
  unfold locOut
  simp only [Z2_qub_map, Z2_outSeg_map]

theorem Z2_entry_map {β : Type} [Zero β] (F : List ℚ → β) (hF : F [] = 0) (g : Gate (List ℚ))
    (r c : ℕ) : (g.map F).entry r c = F (g.mat.getD (r * g.dim + c) []) := by
  unfold Gate.entry
  have h := List.getD_map g.mat ([] : List ℚ) (n := r * g.dim + c) F
  rw [hF] at h
  exact h

theorem Z2_getD_entry_pairs (g : Gate (List ℚ)) (idx : ℕ) :
    (g.map fun l : List ℚ => l.map fun q : ℚ => (q.num, q.den)).mat.getD idx [] =
      (g.mat.getD idx []).map fun q : ℚ => (q.num, q.den) :=
  List.getD_map g.mat ([] : List ℚ) (n := idx) (fun l : List ℚ => l.map fun q : ℚ => (q.num, q.den))

theorem Z2_dvd_qden (g : Gate (List (ℤ × ℕ))) (E : List (ℤ × ℕ)) (hE : E ∈ g.mat)
    (y : ℤ × ℕ) (hy : y ∈ E) (hpos : ∀ E' ∈ g.mat, ∀ z ∈ E', 0 < z.2) : y.2 ∣ qden g := by
  have hmem : y.2 ∈ (g.mat.flatMap fun e => e.map Prod.snd) :=
    List.mem_flatMap.mpr ⟨E, hE, List.mem_map.mpr ⟨y, hy, rfl⟩⟩
  have hdvd : y.2 ∣ (g.mat.flatMap fun e => e.map Prod.snd).prod := List.dvd_prod hmem
  have hP : 0 < (g.mat.flatMap fun e => e.map Prod.snd).prod := by
    apply List.prod_pos
    intro a ha
    obtain ⟨E', hE', ha'⟩ := List.mem_flatMap.mp ha
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ha'
    exact hpos E' hE' z hz
  unfold qden
  rw [max_eq_right hP]
  exact hdvd

theorem Z2_dvd_qden_rat (g : Gate (List ℚ)) (Ec : List ℚ) (hEc : Ec ∈ g.mat) (x : ℚ)
    (hx : x ∈ Ec) :
    x.den ∣ qden (g.map fun l : List ℚ => l.map fun q => (q.num, q.den)) := by
  refine Z2_dvd_qden _ (Ec.map fun q => (q.num, q.den)) (List.mem_map_of_mem hEc)
    (x.num, x.den) (List.mem_map_of_mem hx) ?_
  intro E' hE' z hz
  obtain ⟨E0, _, rfl⟩ := List.mem_map.mp hE'
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hz
  exact Rat.den_pos y

theorem Z2_kept (φ : Polynomial ℤ) (g : Gate (List ℚ)) (idx idx' : ℕ) (h : idx = idx') :
    phiHom φ (polyOf (scaleE (qden (g.map fun l : List ℚ => l.map fun q => (q.num, q.den)))
        ((g.map fun l : List ℚ => l.map fun q => (q.num, q.den)).mat.getD idx []))) =
      ((qden (g.map fun l : List ℚ => l.map fun q => (q.num, q.den)) : ℕ) : Kφ φ) *
        ofCoords φ (g.mat.getD idx' []) := by
  subst h
  rw [Z2_getD_entry_pairs]
  unfold scaleE
  rw [Z2_phi_polyOf]
  rcases Z2_getD_mem g.mat idx [] with hE | hE
  · rw [hE]
    simp [Z2_ofCoords_nil]
  · have hL : ((((g.mat.getD idx []).map (fun q : ℚ => (q.num, q.den))).map
        (fun p : ℤ × ℕ => p.1 * ((qden (g.map fun l : List ℚ => l.map fun q => (q.num, q.den)) /
          max 1 p.2 : ℕ) : ℤ))).map (fun a : ℤ => (a : ℚ))) =
        (g.mat.getD idx []).map (fun x : ℚ => (qden (g.map fun l : List ℚ =>
          l.map fun q => (q.num, q.den)) : ℚ) * x) := by
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro x hx
      simp only [Function.comp_apply]
      exact Z2_coord_val _ x (Z2_dvd_qden_rat g _ hE x hx)
    rw [hL, Z2_ofCoords_smul, map_natCast]

theorem Z2_bnd (φ : Polynomial ℤ) (hd : 1 ≤ φ.natDegree) (P : Prop) [Decidable P] :
    phiHom φ (polyOf (if P then oneCoords φ.natDegree else List.replicate φ.natDegree 0)) =
      if P then 1 else 0 := by
  split_ifs
  · unfold oneCoords
    rw [Z2_polyOf_oneCoords _ hd, map_one]
  · rw [Z2_polyOf_replicate_zero, map_zero]

/-! ### Size bounds on the coordinates -/

theorem Z2_sum_le (L : List (ℤ × ℕ)) :
    (L.map fun y => Nat.size y.2).sum ≤ (L.map fun y => Nat.size y.1.natAbs + Nat.size y.2).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons]; omega

theorem Z2_size_mem (L : List (ℤ × ℕ)) (p : ℤ × ℕ) (hp : p ∈ L) :
    Nat.size p.1.natAbs + (L.map fun y => Nat.size y.2).sum ≤
      (L.map fun y => Nat.size y.1.natAbs + Nat.size y.2).sum := by
  induction L with
  | nil => simp at hp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hp with rfl | hp'
    · have := Z2_sum_le L
      omega
    · have := ih hp'
      omega

theorem Z2_prod_le (L : List ℕ) : L.prod ≤ 2 ^ (L.map Nat.size).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.prod_cons, List.map_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (Nat.lt_size_self a).le ih

theorem Z2_coord_bound (L : List (ℤ × ℕ)) (p : ℤ × ℕ) (hp : p ∈ L) :
    p.1.natAbs * max 1 (L.map Prod.snd).prod ≤
      2 ^ (L.map fun y => Nat.size y.1.natAbs + Nat.size y.2).sum := by
  have hP : (L.map Prod.snd).prod ≤ 2 ^ (L.map fun y => Nat.size y.2).sum := by
    have := Z2_prod_le (L.map Prod.snd)
    rwa [List.map_map] at this
  have h1 : 1 ≤ 2 ^ (L.map fun y => Nat.size y.2).sum := Nat.one_le_two_pow
  have hq : max 1 (L.map Prod.snd).prod ≤ 2 ^ (L.map fun y => Nat.size y.2).sum := max_le h1 hP
  have hs := Nat.lt_size_self p.1.natAbs
  have hm := Z2_size_mem L p hp
  calc p.1.natAbs * max 1 (L.map Prod.snd).prod
      ≤ 2 ^ Nat.size p.1.natAbs * 2 ^ (L.map fun y => Nat.size y.2).sum :=
        Nat.mul_le_mul hs.le hq
    _ = 2 ^ (Nat.size p.1.natAbs + (L.map fun y => Nat.size y.2).sum) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (L.map fun y => Nat.size y.1.natAbs + Nat.size y.2).sum :=
        Nat.pow_le_pow_right (by norm_num) hm

theorem Z2_flat_map {α β : Type} (f : α → β) (mat : List (List α)) :
    mat.flatMap (fun e => e.map f) = (mat.flatMap id).map f := by
  induction mat with
  | nil => rfl
  | cons E mat ih => simp [List.flatMap_cons, ih]

theorem Z2_le_flat {α : Type} (G : List α) (F : α → List ℕ) (g : α) (hg : g ∈ G) :
    (F g).sum ≤ (G.flatMap F).sum := by
  induction G with
  | nil => simp at hg
  | cons a G ih =>
    rw [List.flatMap_cons, List.sum_append]
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact Nat.le_add_right _ _
    · exact le_trans (ih hg') (Nat.le_add_left _ _)

theorem Z2_coord (C : Circ (List (ℤ × ℕ))) (g : Gate (List (ℤ × ℕ))) (hg : g ∈ C.gates)
    (E : List (ℤ × ℕ)) (hE : E ∈ g.mat) (p : ℤ × ℕ) (hp : p ∈ E) :
    |p.1 * ((qden g / max 1 p.2 : ℕ) : ℤ)| ≤ 2 ^ Apar C := by
  have hmemL : p ∈ g.mat.flatMap id := List.mem_flatMap.mpr ⟨E, hE, hp⟩
  have key := Z2_coord_bound (g.mat.flatMap id) p hmemL
  rw [← Z2_flat_map Prod.snd, ← Z2_flat_map (fun y : ℤ × ℕ => Nat.size y.1.natAbs + Nat.size y.2)] at key
  have hA : (g.mat.flatMap fun e => e.map fun y : ℤ × ℕ => Nat.size y.1.natAbs + Nat.size y.2).sum
      ≤ Apar C :=
    Z2_le_flat C.gates (fun g => g.mat.flatMap fun e => e.map fun y : ℤ × ℕ =>
      Nat.size y.1.natAbs + Nat.size y.2) g hg
  have hk : qden g / max 1 p.2 ≤ qden g := Nat.div_le_self _ _
  have hfin : p.1.natAbs * (qden g / max 1 p.2) ≤ 2 ^ Apar C := by
    calc p.1.natAbs * (qden g / max 1 p.2) ≤ p.1.natAbs * qden g := Nat.mul_le_mul_left _ hk
      _ = p.1.natAbs * max 1 (g.mat.flatMap fun e => e.map Prod.snd).prod := rfl
      _ ≤ 2 ^ (g.mat.flatMap fun e => e.map fun y : ℤ × ℕ => Nat.size y.1.natAbs + Nat.size y.2).sum :=
        key
      _ ≤ 2 ^ Apar C := Nat.pow_le_pow_right (by norm_num) hA
  rw [abs_mul, Nat.abs_cast, Int.abs_eq_natAbs]
  exact_mod_cast hfin

/-! ### Constraints of the parsed instance -/

theorem Z2_gateAt_mem {α : Type} (C : Circ α) (j : ℕ) :
    gateAt C j ∈ C.gates ∨ gateAt C j = ⟨[], []⟩ := by
  unfold gateAt
  rcases Z2_getD_mem C.gates j ⟨[], []⟩ with h | h
  · right
    exact h
  · left
    exact h

theorem Z2_entry_len (d : ℕ) (C : Circ (List (ℤ × ℕ)))
    (hL : ∀ g ∈ C.gates, ∀ E ∈ g.mat, E.length ≤ d) (j idx : ℕ) :
    ((gateAt C j).mat.getD idx []).length ≤ d := by
  rcases Z2_getD_mem (gateAt C j).mat idx [] with h | h
  · rw [h]
    simp
  · rcases Z2_gateAt_mem C j with hg | hg
    · exact hL _ hg _ h
    · rw [hg] at h
      simp at h

theorem Z2_entry_coord (C : Circ (List (ℤ × ℕ))) (j idx : ℕ) :
    ∀ p ∈ (gateAt C j).mat.getD idx [],
      |p.1 * ((qden (gateAt C j) / max 1 p.2 : ℕ) : ℤ)| ≤ 2 ^ Apar C := by
  intro p hp
  rcases Z2_getD_mem (gateAt C j).mat idx [] with h | h
  · rw [h] at hp
    simp at hp
  · rcases Z2_gateAt_mem C j with hg | hg
    · exact Z2_coord C _ hg _ h p hp
    · rw [hg] at h
      simp at h

theorem Z2_bnd_natDeg (d : ℕ) (hd : 1 ≤ d) (P : Prop) [Decidable P] :
    (polyOf (if P then oneCoords d else List.replicate d 0)).natDegree ≤ 0 := by
  split_ifs
  · unfold oneCoords
    rw [Z2_polyOf_oneCoords d hd]
    simp
  · rw [Z2_polyOf_replicate_zero]
    simp

theorem Z2_bnd_coeff (d : ℕ) (P : Prop) [Decidable P] (e : ℕ) :
    |(polyOf (if P then oneCoords d else List.replicate d 0)).coeff e| ≤ 1 := by
  rw [Z2_polyOf_coeff]
  apply Z2_getD_bound _ 1 zero_le_one _ e
  intro x hx
  split_ifs at hx with hP
  · unfold oneCoords at hx
    split_ifs at hx with hd0
    · simp at hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · rw [(List.mem_replicate.mp hx).2]
        simp
  · rw [(List.mem_replicate.mp hx).2]
    simp

theorem Z2_natDeg_cV (d : ℕ) (hd : 1 ≤ d) (C : Circ (List (ℤ × ℕ)))
    (hL : ∀ g ∈ C.gates, ∀ E ∈ g.mat, E.length ≤ d) (c : ℕ) (σ : ℕ → Bool) :
    (polyOf (cValZ d C c σ)).natDegree ≤ (if c < (keptG C).length then d - 1 else 0) := by
  unfold cValZ
  by_cases h1 : c < (keptG C).length
  · simp only [h1, ↓reduceIte]
    apply Z2_natDeg_of_len
    unfold scaleE
    rw [List.length_map]
    have := Z2_entry_len d C hL ((keptG C).getD c 0)
      (locOut C ((keptG C).getD c 0) σ * (gateAt C ((keptG C).getD c 0)).dim +
        locIn C ((keptG C).getD c 0) σ)
    omega
  · simp only [h1, ↓reduceIte]
    by_cases h2 : c < (keptG C).length + (actQ C).length
    · simp only [h2, ↓reduceIte]
      exact Z2_bnd_natDeg d hd _
    · simp only [h2, ↓reduceIte]
      exact Z2_bnd_natDeg d hd _

theorem Z2_coeff_cV (d : ℕ) (hd : 1 ≤ d) (C : Circ (List (ℤ × ℕ)))
    (hL : ∀ g ∈ C.gates, ∀ E ∈ g.mat, E.length ≤ d) (c : ℕ) (σ : ℕ → Bool) (e : ℕ) :
    |(polyOf (cValZ d C c σ)).coeff e| ≤ (if c < (keptG C).length then 2 ^ Apar C else 1) := by
  unfold cValZ
  by_cases h1 : c < (keptG C).length
  · simp only [h1, ↓reduceIte]
    rw [Z2_polyOf_coeff]
    apply Z2_getD_bound _ _ (by positivity) _ e
    intro x hx
    unfold scaleE at hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact Z2_entry_coord C _ _ p hp
  · simp only [h1, ↓reduceIte]
    by_cases h2 : c < (keptG C).length + (actQ C).length
    · simp only [h2, ↓reduceIte]
      exact Z2_bnd_coeff d _ e
    · simp only [h2, ↓reduceIte]
      exact Z2_bnd_coeff d _ e

theorem Z2_toParsed_L (d : ℕ) (C : Circ (List ℚ)) (hcl : CoordsLen d C) :
    ∀ g ∈ (toParsed C).gates, ∀ E ∈ g.mat, E.length ≤ d := by
  intro g hg E hE
  simp only [toParsed, Circ.map, List.mem_map] at hg
  obtain ⟨g0, hg0, rfl⟩ := hg
  simp only [Gate.map] at hE
  obtain ⟨E0, hE0, rfl⟩ := List.mem_map.mp hE
  rw [List.length_map]
  exact le_of_eq (hcl g0 hg0 E0 hE0)

theorem Z2_toParsed_len (C : Circ (List ℚ)) : (toParsed C).gates.length = C.gates.length := by
  simp [toParsed, Circ.map]

theorem Z2_keptG_le (C : Circ (List (ℤ × ℕ))) : (keptG C).length ≤ C.gates.length := by
  unfold keptG
  exact le_trans (List.length_filter_le _ _) (by simp)

/-! ### The partition function of the parsed instance -/

theorem Z2_arith (nS m k a s d : ℕ) (hk : k ≤ m) (hd : d ≤ 2 ^ s) :
    2 ^ nS * (d * 2 ^ a) ^ k < 2 ^ (2 * nS + m * (a + s) + 2) := by
  have h1 : d * 2 ^ a ≤ 2 ^ (s + a) := by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ hd
  have h2 : (d * 2 ^ a) ^ k ≤ 2 ^ ((s + a) * m) := by
    calc (d * 2 ^ a) ^ k ≤ (2 ^ (s + a)) ^ k := Nat.pow_le_pow_left h1 k
      _ = 2 ^ ((s + a) * k) := by rw [← pow_mul]
      _ ≤ 2 ^ ((s + a) * m) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hk)
  calc 2 ^ nS * (d * 2 ^ a) ^ k ≤ 2 ^ nS * 2 ^ ((s + a) * m) := Nat.mul_le_mul_left _ h2
    _ = 2 ^ (nS + (s + a) * m) := by rw [pow_add]
    _ < 2 ^ (2 * nS + m * (a + s) + 2) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)

theorem Z2_cPartZ_natDeg (d : ℕ) (hd : 1 ≤ d) (C : Circ (List (ℤ × ℕ)))
    (hL : ∀ g ∈ C.gates, ∀ E ∈ g.mat, E.length ≤ d) :
    (cPartZ d C).natDegree ≤ (keptG C).length * (d - 1) := by
  unfold cPartZ partitionFn
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro φ' _
  refine le_trans (Z2_prod_natDeg_le Finset.univ
    (fun c : Fin (cShape C).m => polyOf (cValZ d C c.val (asgOf C c (fun x => φ' x))))
    (fun c : Fin (cShape C).m => if c.val < (keptG C).length then d - 1 else 0)
    (fun c _ => Z2_natDeg_cV d hd C hL c.val _)) ?_
  exact Z2_sum_ite_le (cShape C).m (keptG C).length (d - 1)

theorem Z2_cPartZ_coeff (d : ℕ) (hd : 1 ≤ d) (C : Circ (List (ℤ × ℕ)))
    (hL : ∀ g ∈ C.gates, ∀ E ∈ g.mat, E.length ≤ d) (e : ℕ) :
    |(cPartZ d C).coeff e| ≤
      (2 : ℤ) ^ nSeg C * ((d : ℤ) * 2 ^ Apar C) ^ (keptG C).length := by
  have hX : (1 : ℤ) ≤ (d : ℤ) * 2 ^ Apar C := by
    have h1 : (1 : ℤ) ≤ d := by exact_mod_cast hd
    have h2 : (1 : ℤ) ≤ 2 ^ Apar C := one_le_pow₀ (by norm_num)
    nlinarith
  have hterm : ∀ φ' : (cShape C).FullAssign,
      |(∏ c : Fin (cShape C).m, polyOf (cValZ d C c.val (asgOf C c (fun x => φ' x)))).coeff e| ≤
        ((d : ℤ) * 2 ^ Apar C) ^ (keptG C).length := by
    intro φ'
    refine le_trans (Z2_prod_coeff_le
      (fun c : Fin (cShape C).m => polyOf (cValZ d C c.val (asgOf C c (fun x => φ' x))))
      (fun c : Fin (cShape C).m => if c.val < (keptG C).length then d - 1 else 0)
      (fun c : Fin (cShape C).m => if c.val < (keptG C).length then (2 : ℤ) ^ Apar C else 1)
      Finset.univ (fun c _ => Z2_natDeg_cV d hd C hL c.val _)
      (fun c _ e' => Z2_coeff_cV d hd C hL c.val _ e') e) ?_
    have hprod : ∏ c : Fin (cShape C).m,
        ((((if c.val < (keptG C).length then d - 1 else 0 : ℕ)) : ℤ) + 1) *
          (if c.val < (keptG C).length then (2 : ℤ) ^ Apar C else 1) =
        ∏ c : Fin (cShape C).m, (if c.val < (keptG C).length then (d : ℤ) * 2 ^ Apar C else 1) := by
      apply Finset.prod_congr rfl
      intro c _
      split_ifs with h
      · have hdd : ((d - 1 : ℕ) : ℤ) + 1 = d := by omega
        rw [hdd]
      · simp
    rw [hprod]
    exact Z2_prod_ite_le _ _ _ hX
  calc |(cPartZ d C).coeff e|
      = |(∑ φ' : (cShape C).FullAssign,
          ∏ c : Fin (cShape C).m, polyOf (cValZ d C c.val (asgOf C c (fun x => φ' x)))).coeff e| := by
        rfl
    _ = |∑ φ' : (cShape C).FullAssign,
          (∏ c : Fin (cShape C).m, polyOf (cValZ d C c.val (asgOf C c (fun x => φ' x)))).coeff e| := by
        rw [Polynomial.finsetSum_coeff]
    _ ≤ ∑ φ' : (cShape C).FullAssign,
          |(∏ c : Fin (cShape C).m, polyOf (cValZ d C c.val (asgOf C c (fun x => φ' x)))).coeff e| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ φ' : (cShape C).FullAssign, ((d : ℤ) * 2 ^ Apar C) ^ (keptG C).length :=
        Finset.sum_le_sum (fun φ' _ => hterm φ')
    _ = (2 : ℤ) ^ nSeg C * ((d : ℤ) * 2 ^ Apar C) ^ (keptG C).length := by
        rw [Finset.sum_const, Finset.card_univ, Z2_card_full, nsmul_eq_mul]
        push_cast
        ring

/-! ### Basic facts on the scaling -/

theorem qden_pos (g : Gate (List (ℤ × ℕ))) : 1 ≤ qden g := by
  unfold qden
  exact le_max_left _ _

theorem Dden_pos (C : Circ (List (ℤ × ℕ))) : 1 ≤ Dden C := by
  unfold Dden
  show 0 < _
  apply List.prod_pos
  intro a ha
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one (qden_pos _)

theorem Dden_split (C : Circ (List (ℤ × ℕ))) :
    Dden C = ((List.range (keptG C).length).map (qdenC C)).prod *
      (((List.range C.gates.length).filter fun j => (gateAt C j).qubits.isEmpty).map
        fun j => qden (gateAt C j)).prod := by
  unfold Dden
  have hK : (List.range (keptG C).length).map (qdenC C) =
      (keptG C).map (fun j => qden (gateAt C j)) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      have hi : i < (keptG C).length := by simpa using h1
      simp only [List.getElem_map, List.getElem_range, qdenC, if_pos hi]
      rw [List.getD_eq_getElem _ _ hi]
  rw [hK]
  exact Z2_prod_filter (fun j => (gateAt C j).qubits.isEmpty)
    (fun j => !(gateAt C j).qubits.isEmpty) (fun _ => rfl) (fun j => qden (gateAt C j))
    (List.range C.gates.length)

theorem cValZ_spec (φ : Polynomial ℤ) (hφ : φ.Monic) (hd : 1 ≤ φ.natDegree) (C : Circ (List ℚ))
    (hC : C.Shape) (hcl : CoordsLen φ.natDegree C) (c : ℕ) (σ : ℕ → Bool) :
    phiHom φ (polyOf (cValZ φ.natDegree (toParsed C) c σ)) =
      (qdenC (toParsed C) c : Kφ φ) * cVal (Kφ φ) (C.map (ofCoords φ)) c σ := by
  unfold toParsed
  simp only [cVal, cValZ, qdenC, Z2_keptG_map, Z2_actQ_map, Z2_tcnt_map, Z2_segBase_map,
    Z2_gateAt_map, Z2_locOut_map, Z2_locIn_map]
  by_cases hc : c < (keptG C).length
  · simp only [hc, ↓reduceIte]
    rw [Z2_entry_map _ (Z2_ofCoords_nil φ)]
    exact Z2_kept φ (gateAt C ((keptG C).getD c 0)) _ _ rfl
  · simp only [hc, ↓reduceIte, Nat.cast_one, one_mul]
    by_cases hc2 : c < (keptG C).length + (actQ C).length
    · simp only [hc2, ↓reduceIte]
      rw [Z2_bnd φ hd] <;> rfl
    · simp only [hc2, ↓reduceIte]
      rw [Z2_bnd φ hd] <;> rfl

theorem cPartZ_natDegree (φ : Polynomial ℤ) (hd : 1 ≤ φ.natDegree) (C : Circ (List ℚ))
    (hC : C.Shape) (hcl : CoordsLen φ.natDegree C) :
    (cPartZ φ.natDegree (toParsed C)).natDegree ≤ Dpar φ.natDegree (toParsed C) := by
  unfold Dpar
  exact le_trans (Z2_cPartZ_natDeg φ.natDegree hd (toParsed C) (Z2_toParsed_L _ C hcl))
    (Nat.mul_le_mul_right _ (Z2_keptG_le (toParsed C)))

theorem cPartZ_coeff_lt (φ : Polynomial ℤ) (hd : 1 ≤ φ.natDegree) (C : Circ (List ℚ))
    (hC : C.Shape) (hcl : CoordsLen φ.natDegree C) (e : ℕ) :
    |(cPartZ φ.natDegree (toParsed C)).coeff e| < 2 ^ (Kpar φ.natDegree (toParsed C) - 2) := by
  have hb := Z2_cPartZ_coeff φ.natDegree hd (toParsed C) (Z2_toParsed_L _ C hcl) e
  have hs : φ.natDegree ≤ 2 ^ Nat.size (φ.natDegree + 1) := by
    have := Nat.lt_size_self (φ.natDegree + 1)
    omega
  have hK : Kpar φ.natDegree (toParsed C) - 2 =
      2 * nSeg (toParsed C) + (toParsed C).gates.length *
        (Apar (toParsed C) + Nat.size (φ.natDegree + 1)) + 2 := by
    unfold Kpar
    omega
  have hA := Z2_arith (nSeg (toParsed C)) (toParsed C).gates.length
    (keptG (toParsed C)).length (Apar (toParsed C)) (Nat.size (φ.natDegree + 1))
    φ.natDegree (Z2_keptG_le (toParsed C)) hs
  have hlt : ((2 ^ nSeg (toParsed C) * (φ.natDegree * 2 ^ Apar (toParsed C)) ^
      (keptG (toParsed C)).length : ℕ) : ℤ) <
      ((2 ^ (2 * nSeg (toParsed C) + (toParsed C).gates.length *
        (Apar (toParsed C) + Nat.size (φ.natDegree + 1)) + 2) : ℕ) : ℤ) := by
    exact_mod_cast hA
  rw [hK]
  calc |(cPartZ φ.natDegree (toParsed C)).coeff e|
      ≤ (2 : ℤ) ^ nSeg (toParsed C) * ((φ.natDegree : ℤ) * 2 ^ Apar (toParsed C)) ^
          (keptG (toParsed C)).length := hb
    _ = ((2 ^ nSeg (toParsed C) * (φ.natDegree * 2 ^ Apar (toParsed C)) ^
          (keptG (toParsed C)).length : ℕ) : ℤ) := by push_cast; ring
    _ < ((2 ^ (2 * nSeg (toParsed C) + (toParsed C).gates.length *
          (Apar (toParsed C) + Nat.size (φ.natDegree + 1)) + 2) : ℕ) : ℤ) := hlt
    _ = 2 ^ (2 * nSeg (toParsed C) + (toParsed C).gates.length *
          (Apar (toParsed C) + Nat.size (φ.natDegree + 1)) + 2) := by push_cast; ring

theorem two_le_Kpar (d : ℕ) (C : Circ (List (ℤ × ℕ))) : 2 ≤ Kpar d C := by
  unfold Kpar
  omega

end RingCSP.Circ
