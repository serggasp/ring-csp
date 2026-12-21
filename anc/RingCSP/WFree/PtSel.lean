module

public import RingCSP.WFree.PtDefs
public import RingCSP.ContSp.EngSegValue

@[expose] public section

namespace RingCSP.WFree

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Unif RingCSP.UnifSeg RingCSP.Cont RingCSP.ContSp
  RingCSP.Value

/-! ### Helpers (private, prefix `P0_`) -/

/-- The instance with the degree bound `k` (only the field `deg` changes). -/
private def P0_wd (b : BCsp) (k : ℕ) : BCsp := (b.1, b.2.1, b.2.2.1, List.replicate k ())

/-- The prepared data of the reduced instance with the given `N` and `deg`. -/
private def P0_prep (b : BCsp) (a N : ℕ) (dg : List Unit) : EPrep :=
  (redSD b, b.dat, b.dom, b.sc, keptC b, KV (redSD b), N, dg, a, freeF b)

private theorem P0_D (b : BCsp) (k : ℕ) : (P0_wd b k).D = k := by
  simp [P0_wd, BCsp.D, BCsp.deg]

private theorem P0_wf (b : BCsp) (k : ℕ) (hb : b.WF) : (P0_wd b k).WF := hb

private theorem P0_a0 (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (k : ℕ) :
    a0 ev (P0_wd b k) = a0 ev b := rfl

private theorem P0_keptC (b : BCsp) (k : ℕ) : keptC (P0_wd b k) = keptC b := rfl

private theorem P0_freeF (b : BCsp) (k : ℕ) : freeF (P0_wd b k) = freeF b := rfl

private theorem P0_gfCoef (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (k e : ℕ) :
    gfCoef ev (P0_wd b k) e = gfCoef ev b e := rfl

private theorem P0_gf_get (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (k : ℕ)
    (hk : k ≤ b.D) : (gf ev b).getD k 0 = gfCoef ev b k := by
  unfold gf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  simp

private theorem P0_key (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (hb : b.WF) (k : ℕ)
    (l : List ℕ) (hl : eSel ev (P0_wd b k) = .inl l) : l.getD k 0 = gfCoef ev b k := by
  have h1 := congrArg (fun l : List ℕ => l.getD k 0)
    (eSel_inl ev (P0_wd b k) (P0_wf b k hb) l hl)
  rw [h1, P0_gf_get ev (P0_wd b k) k (by simp [P0_D]), P0_gfCoef]

private theorem P0_eSel_inr (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (a : ℕ)
    (ha : a0 ev b = some a) (hD : a ≤ b.D) (hk : keptC b ≠ []) :
    eSel ev b = .inr (P0_prep b a (KV (redSD b) * (b.D - a + 1)) b.deg) := by
  unfold eSel
  rw [ha]
  simp only [P0_prep]
  rw [if_neg (show ¬ b.D < a by omega), if_neg hk]

private theorem P0_redCoef_eq (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (a N N' k : ℕ)
    (dg dg' : List Unit) : redCoef ev (P0_prep b a N dg) k = redCoef ev (P0_prep b a N' dg') k :=
  rfl

private theorem P0_redCoef_wd (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (a N k e : ℕ)
    (dg : List Unit) :
    redCoef ev (P0_prep (P0_wd b e) a N dg) k = redCoef ev (P0_prep b a N dg) k := rfl

/-- The shape of the `inr` answers of the selector. -/
private theorem P0_inr_form (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (e : ℕ)
    (z : EPrep × ℕ) (h : ptSel ev (b, e) = .inr z) :
    ∃ a, a0 ev b = some a ∧ a ≤ e ∧ keptC b ≠ [] ∧ z = (P0_prep b a 0 [], e - a) := by
  dsimp only [ptSel] at h
  split at h
  · cases h
  · rename_i a ha
    split at h
    · cases h
    · rename_i hlt
      split at h
      · cases h
      · rename_i hk
        injection h with hz
        exact ⟨a, ha, by omega, hk, hz.symm⟩

/-- **P0.** An immediate answer is the coefficient. -/
theorem ptSel_inl (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (hb : b.WF) (e v : ℕ)
    (h : ptSel ev (b, e) = .inl v) : v = gfCoef ev b e := by
  dsimp only [ptSel] at h
  split at h
  · rename_i ha
    cases h
    have hl : eSel ev (P0_wd b e) = .inl (List.replicate ((P0_wd b e).D + 1) 0) := by
      simp [eSel, P0_a0, ha]
    rw [← P0_key ev b hb e _ hl]
    simp [P0_D]
  · rename_i a ha
    split at h
    · rename_i hlt
      cases h
      have hl : eSel ev (P0_wd b e) = .inl (List.replicate ((P0_wd b e).D + 1) 0) := by
        simp [eSel, P0_a0, ha, P0_D, hlt]
      rw [← P0_key ev b hb e _ hl]
      simp [P0_D]
    · rename_i hlt
      split at h
      · rename_i hk
        cases h
        have hl : eSel ev (P0_wd b e) = .inl
            ((List.range ((P0_wd b e).D + 1)).map fun i => if i = a then freeF b else 0) := by
          simp [eSel, P0_a0, ha, P0_D, hlt, P0_keptC, hk, P0_freeF]
        rw [← P0_key ev b hb e _ hl]
        simp [P0_D]
      · cases h

/-- **P0.** The prepared data: the coefficient from the reduced instance, and the facts the
evaluation needs. -/
theorem ptSel_inr (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (hb : b.WF) (e : ℕ)
    (z : EPrep × ℕ) (h : ptSel ev (b, e) = .inr z) :
    gfCoef ev b e = z.1.F * redCoef ev z.1 z.2 ∧ (redShape z.1).Reduced ∧
      decodeShape (eWord z.1) = sdata (redShape z.1) ∧ z.1.K = KV z.1.sd ∧
      z.1.kc.length = (redShape z.1).m ∧ redCoef ev z.1 z.2 < 2 ^ z.1.K ∧ z.2 ≤ e := by
  obtain ⟨a, ha, hae, hk, rfl⟩ := P0_inr_form ev b e z h
  have hwd := P0_wf b e hb
  have hD : a ≤ (P0_wd b e).D := by rw [P0_D]; omega
  have hp := P0_eSel_inr ev (P0_wd b e) a (by rw [P0_a0]; exact ha) hD
    (by rw [P0_keptC]; exact hk)
  have hac : (P0_prep (P0_wd b e) a (KV (redSD (P0_wd b e)) * ((P0_wd b e).D - a + 1))
      (P0_wd b e).deg).a0 ≤ e := hae
  have hc : gfCoef ev b e = freeF b * redCoef ev (P0_prep b a 0 []) (e - a) := by
    rw [← P0_gfCoef ev b e e, gfCoef_red ev (P0_wd b e) hwd _ hp e, if_pos hac]
    rfl
  have hv := eSel_valid ev (P0_wd b e) hwd _ hp
  have hr := redShape_reduced ev (P0_wd b e) hwd _ hp
  have hw := eWord_decode ev (P0_wd b e) hwd _ hp
  exact ⟨hc, hr.1, hw, min_self _, rfl, redCoef_lt ev (P0_prep b a 0 []) hv (min_self _) (e - a),
    Nat.sub_le e a⟩

private theorem P0_size_mul (x y : ℕ) : Nat.size (x * y) ≤ Nat.size x + Nat.size y := by
  apply Nat.size_le.2
  rw [pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self x) (Nat.lt_size_self y)

private theorem P0_size_prod (l : List ℕ) (C : ℕ) (hC : ∀ k ∈ l, Nat.size k ≤ C) :
    Nat.size l.prod ≤ l.length * C + 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.prod_cons, List.length_cons]
    have h1 := P0_size_mul x l.prod
    have h2 := hC x (by simp)
    have h3 := ih (fun k hk => hC k (by simp [hk]))
    nlinarith

private theorem P0_size_nats (l : List ℕ) (C : ℕ) (hC : ∀ k ∈ l, Nat.size k ≤ C) :
    size l ≤ l.length * (C + 2) + 1 := by
  rw [size_list]
  have h := List.sum_le_length_nsmul (l.map fun x => size x + 1) (C + 2) (by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have := hC x hx
    rw [size_nat]; omega)
  simp only [List.length_map, smul_eq_mul] at h
  omega

private theorem P0_size_lists (l : List (List ℕ)) (C : ℕ) (hl : l.length ≤ C)
    (hs : ∀ s ∈ l, s.length ≤ C ∧ ∀ x ∈ s, Nat.size x ≤ C) :
    size l ≤ C * (C * (C + 2) + 2) + 1 := by
  rw [size_list]
  have h := List.sum_le_length_nsmul (l.map fun s => size s + 1) (C * (C + 2) + 2) (by
    intro y hy
    obtain ⟨s, hsl, rfl⟩ := List.mem_map.1 hy
    obtain ⟨h1, h2⟩ := hs s hsl
    have h4 := P0_size_nats s C h2
    have h3 : s.length * (C + 2) ≤ C * (C + 2) := Nat.mul_le_mul_right _ h1
    show size s + 1 ≤ C * (C + 2) + 2
    omega)
  simp only [List.length_map, smul_eq_mul] at h
  have h4 : l.length * (C * (C + 2) + 2) ≤ C * (C * (C + 2) + 2) :=
    Nat.mul_le_mul_right _ hl
  omega

private theorem P0_size_le_self (n : ℕ) : Nat.size n ≤ n :=
  Nat.size_le.2 (Nat.lt_two_pow_self)

private theorem P0_elem_le (l : List ℕ) (k : ℕ) (hk : k ∈ l) : Nat.size k + 2 ≤ size l := by
  rw [size_list]
  have h := List.le_sum_of_mem (List.mem_map_of_mem (f := fun x => size x + 1) hk)
  rw [size_nat] at h
  omega

private theorem P0_elem_le' (l : List (List ℕ)) (s : List ℕ) (hs : s ∈ l) :
    size s + 1 ≤ size l := by
  rw [size_list l]
  have h : size s + 1 ≤ (l.map fun x => size x + 1).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (f := fun x => size x + 1) hs)
  omega

private theorem P0_len_le_size {α : Type} [HasSize α] (l : List α) : l.length ≤ size l := by
  induction l with
  | nil => simp [size_list]
  | cons x l ih =>
    simp only [size_list, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

private theorem P0_size_sd (sd : SData) :
    size sd = size sd.n + size sd.m + size sd.dom + size sd.sc := by
  show size (sd.n, sd.m, sd.dom, sd.sc) = _
  simp only [size_prod]
  omega

/-! ### Facts on the instance -/

private theorem P0_domAt_size (b : BCsp) (hd : ∀ d ∈ b.dom, Nat.size d ≤ size b)
    (hB : 1 ≤ size b) (x : ℕ) : Nat.size (b.domAt x) ≤ size b := by
  unfold BCsp.domAt
  by_cases h : x < b.dom.length
  · rw [List.getD_eq_getElem _ _ h]
    exact hd _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (by simpa using h)]
    exact (Nat.size_le.2 (by norm_num)).trans hB

private theorem P0_b_facts (b : BCsp) :
    b.dom.length ≤ size b ∧ b.sc.length ≤ size b ∧ b.D ≤ size b ∧
      (∀ d ∈ b.dom, Nat.size d ≤ size b) ∧
      (∀ s ∈ b.sc, s.length ≤ size b ∧ ∀ x ∈ s, Nat.size x ≤ size b) ∧ 1 ≤ size b := by
  have hsz : size b = size b.1 + size b.2.1 + size b.2.2.1 + size b.2.2.2 := by
    show size (b.1, b.2.1, b.2.2.1, b.2.2.2) = _
    simp only [size_prod]
    omega
  have hdl : b.2.1.length ≤ size b.2.1 := P0_len_le_size b.2.1
  have hsl : b.2.2.1.length ≤ size b.2.2.1 := P0_len_le_size b.2.2.1
  have hDl : b.2.2.2.length ≤ size b.2.2.2 := P0_len_le_size b.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show b.2.1.length ≤ size b
    omega
  · show b.2.2.1.length ≤ size b
    omega
  · show b.2.2.2.length ≤ size b
    omega
  · intro d hd
    have hd' : d ∈ b.2.1 := hd
    have := P0_elem_le b.2.1 d hd'
    omega
  · intro s hs
    have hs' : s ∈ b.2.2.1 := hs
    have h1 := P0_elem_le' b.2.2.1 s hs'
    have h2 : s.length ≤ size s := P0_len_le_size s
    refine ⟨by omega, ?_⟩
    intro x hx
    have := P0_elem_le s x hx
    omega
  · have h1 : 1 ≤ size b.2.1 := by rw [size_list]; omega
    omega

/-! ### Size bounds on the reduced data -/

private theorem P0_redSD_facts (b : BCsp) (hB : 1 ≤ size b)
    (hd : ∀ d ∈ b.dom, Nat.size d ≤ size b) (hn : b.dom.length ≤ size b)
    (hm : b.sc.length ≤ size b) :
    (redSD b).n ≤ size b ∧ (redSD b).m ≤ size b ∧ (∀ d ∈ (redSD b).dom, Nat.size d ≤ size b) ∧
      (redSD b).dom.length ≤ size b ∧ (∀ s ∈ (redSD b).sc, s.length ≤ size b ∧
        ∀ x ∈ s, Nat.size x ≤ size b) ∧ (redSD b).sc.length ≤ size b := by
  have hX : (keptV b).length ≤ size b := by
    unfold keptV
    refine (List.length_filter_le _ _).trans ?_
    rw [List.length_range]
    exact hn
  have hC : (keptC b).length ≤ size b := by
    unfold keptC
    refine (List.length_filter_le _ _).trans ?_
    rw [List.length_range]
    exact hm
  refine ⟨hX, hC, ?_, ?_, ?_, ?_⟩
  · intro d hd'
    simp only [redSD, List.mem_map] at hd'
    obtain ⟨x, _, rfl⟩ := hd'
    exact P0_domAt_size b hd hB x
  · simp only [redSD, List.length_map]
    exact hX
  · intro s hs
    have hs' := hs
    simp only [redSD, List.mem_map] at hs'
    obtain ⟨k, _, rfl⟩ := hs'
    refine ⟨?_, ?_⟩
    · refine (List.length_filter_le _ _).trans ?_
      rw [List.length_range]
      exact hX
    · intro x hx
      simp only [List.mem_filter, List.mem_range] at hx
      exact (P0_size_le_self x).trans (by omega)
  · simp only [redSD, List.length_map]
    exact hC

private theorem P0_KV_le (sd : SData) (B : ℕ) (hdl : sd.dom.length ≤ B)
    (hd : ∀ d ∈ sd.dom, Nat.size d ≤ B) : KV sd ≤ B * B + 1 := by
  unfold KV
  have h := List.sum_le_length_nsmul (sd.dom.map Nat.size) B (by
    intro y hy
    obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hy
    exact hd d hd')
  simp only [List.length_map, smul_eq_mul] at h
  have h2 : sd.dom.length * B ≤ B * B := Nat.mul_le_mul_right _ hdl
  omega

private theorem P0_freeF_size (b : BCsp) (hdl : b.dom.length ≤ size b)
    (hd : ∀ d ∈ b.dom, Nat.size d ≤ size b) (hB1 : 1 ≤ size b) :
    Nat.size (freeF b) ≤ size b * size b + 1 := by
  unfold freeF
  have hn : (List.range b.n).length ≤ size b := by
    rw [List.length_range]; exact hdl
  have hL : ((((List.range b.n).filter fun x => !(keptV b).contains x).map b.domAt)).length
      ≤ size b := by
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans hn
  have h := P0_size_prod (((List.range b.n).filter fun x => !(keptV b).contains x).map b.domAt)
    (size b) (by
    intro k hk
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hk
    exact P0_domAt_size b hd hB1 x)
  have h2 : (((List.range b.n).filter fun x => !(keptV b).contains x).map b.domAt).length
      * size b ≤ size b * size b := Nat.mul_le_mul_right _ hL
  omega

private theorem P0_size_nat_le (k B : ℕ) (h : k ≤ B) : size k ≤ B + 1 := by
  rw [size_nat]
  have := P0_size_le_self k
  omega

private theorem P0_pow3_le (B : ℕ) : (B + 2) ^ 3 ≤ 8 * (B + 1) ^ 3 := by
  have h := Nat.pow_le_pow_left (show B + 2 ≤ 2 * (B + 1) by omega) 3
  rw [mul_pow] at h
  norm_num at h
  exact h

private theorem P0_poly0 (B : ℕ) : B + 1 ≤ 2000 * (B + 1) ^ 3 := by
  have := Nat.le_self_pow (by norm_num : 3 ≠ 0) (B + 1)
  omega

private theorem P0_poly1 (B : ℕ) : B * (B * (B + 2) + 2) + B * (B + 2) + 2 * (B + 1) + 2 ≤
    200 * (B + 1) ^ 3 := by
  have e : (B + 1) ^ 3 = B * B * B + 3 * (B * B) + 3 * B + 1 := by ring
  have e2 : B * (B * (B + 2) + 2) + B * (B + 2) + 2 * (B + 1) + 2 = B * B * B + 3 * (B * B) + 6 * B + 4 := by
    ring
  rw [e, e2]
  omega

private theorem P0_poly2 (B : ℕ) : B * (B + 2) + 1 ≤ 200 * (B + 1) ^ 3 := by
  have e : (B + 1) ^ 3 = B * B * B + 3 * (B * B) + 3 * B + 1 := by ring
  have e2 : B * (B + 2) + 1 = B * B + 2 * B + 1 := by ring
  rw [e, e2]
  omega

private theorem P0_poly3 (B : ℕ) : (B * B + 1) * (B + 1) + 1 ≤ 200 * (B + 1) ^ 3 := by
  have e : (B + 1) ^ 3 = B * B * B + 3 * (B * B) + 3 * B + 1 := by ring
  have e2 : (B * B + 1) * (B + 1) + 1 = B * B * B + B * B + B + 2 := by ring
  rw [e, e2]
  omega

private theorem P0_poly4 (B : ℕ) : B * B + 2 ≤ 200 * (B + 1) ^ 3 := by
  have e : (B + 1) ^ 3 = B * B * B + 3 * (B * B) + 3 * B + 1 := by ring
  rw [e]
  omega

/-- The size of the selector's data, in terms of `size b` and `size e`. -/
private theorem P0_prep_size (b : BCsp) (a e : ℕ) (hb : b.WF) (hae : a ≤ e) :
    size (P0_prep b a 0 []) ≤ 2000 * (size b + 1) ^ 3 + size e + 2 ∧
      KV (redSD b) ≤ 200 * (size b + 1) ^ 3 := by
  obtain ⟨hdn, hsn, hDb, hdd, hsc, hB1⟩ := P0_b_facts b
  obtain ⟨hRn, hRm, hRd, hRdl, hRsc, hRscn⟩ := P0_redSD_facts b hB1 hdd hdn hsn
  have hsz : size b = size b.dat + size b.dom + size b.sc + size b.deg := by
    show size (b.dat, b.dom, b.sc, b.deg) = _
    simp only [size_prod]
    omega
  have hsizep : size (P0_prep b a 0 []) = size (redSD b) + size b.dat + size b.dom
      + size b.sc + size (keptC b) + size (KV (redSD b)) + size (0 : ℕ)
      + size ([] : List Unit) + size a + size (freeF b) := by
    unfold P0_prep
    simp only [size_prod]
    omega
  have hkc : ∀ k ∈ keptC b, Nat.size k ≤ size b := by
    intro k hk
    have hk' : k < b.sc.length := List.mem_range.1 (List.mem_filter.1 hk).1
    have := P0_size_le_self k
    omega
  have hkcl : (keptC b).length ≤ size b := hRm
  have hKv := P0_KV_le (redSD b) (size b) hRdl hRd
  have hX1 : size (redSD b) ≤ size b * (size b * (size b + 2) + 2) + size b * (size b + 2)
      + 2 * (size b + 1) + 2 := by
    rw [P0_size_sd]
    have h1 := P0_size_nat_le _ _ hRn
    have h2 := P0_size_nat_le _ _ hRm
    have h3 := P0_size_nats (redSD b).dom (size b) hRd
    have h4 := P0_size_lists (redSD b).sc (size b) hRscn hRsc
    have h3' : (redSD b).dom.length * (size b + 2) ≤ size b * (size b + 2) :=
      Nat.mul_le_mul_right _ hRdl
    omega
  have hX2 : size (keptC b) ≤ size b * (size b + 2) + 1 := by
    have h := P0_size_nats (keptC b) (size b) hkc
    have h' : (keptC b).length * (size b + 2) ≤ size b * (size b + 2) :=
      Nat.mul_le_mul_right _ hkcl
    omega
  have hX5 : size (KV (redSD b)) ≤ size b * size b + 2 := by
    have := P0_size_nat_le _ _ hKv
    omega
  have hX7 : size (freeF b) ≤ size b * size b + 2 := by
    have := P0_freeF_size b hdn hdd hB1
    rw [size_nat]
    omega
  have hXa : size a ≤ size e := by
    rw [size_nat, size_nat]
    have := Nat.size_le_size hae
    omega
  have h0 : size (0 : ℕ) = 1 := by
    rw [size_nat]; simp
  have hnil : size ([] : List Unit) ≤ 1 := by
    rw [size_list]; simp
  have hp0 := P0_poly0 (size b)
  have hp1 := P0_poly1 (size b)
  have hp2 := P0_poly2 (size b)
  have hp3 := P0_poly3 (size b)
  have hp4 := P0_poly4 (size b)
  refine ⟨?_, ?_⟩
  · omega
  · have hKe : KV (redSD b) ≤ size b * size b + 1 := hKv
    omega

/-- **P0.** The prepared data are polynomial in the instance (copy `E4_redSD_facts`). -/
theorem ptSel_size : ∃ a : ℕ, ∀ (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (e : ℕ)
    (z : EPrep × ℕ), b.WF → ptSel ev (b, e) = .inr z →
      size z.1 ≤ a * (size b + size e + 1) ^ a ∧ z.1.K ≤ a * (size b + size e + 1) ^ a := by
  refine ⟨2002, ?_⟩
  intro ev b e z hb h
  obtain ⟨a, ha, hae, hk, rfl⟩ := P0_inr_form ev b e z h
  obtain ⟨h1, h2⟩ := P0_prep_size b a e hb hae
  have hY1 : size b + 1 ≤ size b + size e + 1 := by omega
  have p3 : (size b + 1) ^ 3 ≤ (size b + size e + 1) ^ 3 := Nat.pow_le_pow_left hY1 3
  have p3' : size b + size e + 1 ≤ (size b + size e + 1) ^ 3 :=
    Nat.le_self_pow (by norm_num) _
  have p3'' : (size b + size e + 1) ^ 3 ≤ (size b + size e + 1) ^ 2002 :=
    Nat.pow_le_pow_right (by omega) (by norm_num)
  have hK : (P0_prep b a 0 []).K ≤ KV (redSD b) := min_le_left _ _
  have hA : size (P0_prep b a 0 []) ≤ 2002 * (size b + size e + 1) ^ 3 := by omega
  have hB : (P0_prep b a 0 []).K ≤ 2002 * (size b + size e + 1) ^ 3 := by omega
  exact ⟨le_trans hA (Nat.mul_le_mul_left _ p3''), le_trans hB (Nat.mul_le_mul_left _ p3'')⟩

/-- **P0.** The measure is at most the measure of the Kronecker engine (on `e ≤ D`). -/
theorem ptLam_le (c : ℝ) (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (hb : b.WF) (e : ℕ)
    (he : e ≤ b.D) : ptLam c ev b e ≤ max 1 (engLam c ev b) := by
  unfold ptLam engLam
  rcases hs : ptSel ev (b, e) with v | z
  · simp only [hs]
    exact le_max_left _ _
  · obtain ⟨a, ha, hae, hk, rfl⟩ := P0_inr_form ev b e z hs
    have hD : a ≤ b.D := by omega
    simp only [hs, P0_eSel_inr ev b a ha hD hk]
    exact le_max_of_le_right le_rfl

end RingCSP.WFree
