module

public import RingCSP.ContSp.ESegRuns
public import RingCSP.ContSp.EngSegValue
public import RingCSP.Cont.ERuns

@[expose] public section

namespace RingCSP.ContSp

open RingCSPSpec RingCSPSpecUniform RingCSP.Alg RingCSP.Unif RingCSP.UnifSeg RingCSP.Cont RingCSP.Rcsp RingCSP.Value Groundwork

/-! ### Generic size lemmas -/

private theorem E4_size_mul (x y : ℕ) : Nat.size (x * y) ≤ Nat.size x + Nat.size y := by
  apply Nat.size_le.2
  rw [pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self x) (Nat.lt_size_self y)

private theorem E4_size_prod (l : List ℕ) (C : ℕ) (hC : ∀ k ∈ l, Nat.size k ≤ C) :
    Nat.size l.prod ≤ l.length * C + 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.prod_cons, List.length_cons]
    have h1 := E4_size_mul x l.prod
    have h2 := hC x (by simp)
    have h3 := ih (fun k hk => hC k (by simp [hk]))
    nlinarith

private theorem E4_size_nats (l : List ℕ) (C : ℕ) (hC : ∀ k ∈ l, Nat.size k ≤ C) :
    size l ≤ l.length * (C + 2) + 1 := by
  rw [size_list]
  have h := List.sum_le_length_nsmul (l.map fun x => size x + 1) (C + 2) (by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have := hC x hx
    rw [size_nat]; omega)
  simp only [List.length_map, smul_eq_mul] at h
  omega

private theorem E4_size_lists (l : List (List ℕ)) (C : ℕ) (hl : l.length ≤ C)
    (hs : ∀ s ∈ l, s.length ≤ C ∧ ∀ x ∈ s, Nat.size x ≤ C) :
    size l ≤ C * (C * (C + 2) + 2) + 1 := by
  rw [size_list]
  have h := List.sum_le_length_nsmul (l.map fun s => size s + 1) (C * (C + 2) + 2) (by
    intro y hy
    obtain ⟨s, hsl, rfl⟩ := List.mem_map.1 hy
    obtain ⟨h1, h2⟩ := hs s hsl
    have h4 := E4_size_nats s C h2
    have h3 : s.length * (C + 2) ≤ C * (C + 2) := Nat.mul_le_mul_right _ h1
    show size s + 1 ≤ C * (C + 2) + 2
    omega)
  simp only [List.length_map, smul_eq_mul] at h
  have h4 : l.length * (C * (C + 2) + 2) ≤ C * (C * (C + 2) + 2) :=
    Nat.mul_le_mul_right _ hl
  omega

private theorem E4_size_le_self (n : ℕ) : Nat.size n ≤ n :=
  Nat.size_le.2 (Nat.lt_two_pow_self)

private theorem E4_elem_le (l : List ℕ) (k : ℕ) (hk : k ∈ l) : Nat.size k + 2 ≤ size l := by
  rw [size_list]
  have h := List.le_sum_of_mem (List.mem_map_of_mem (f := fun x => size x + 1) hk)
  rw [size_nat] at h
  omega

private theorem E4_elem_le' (l : List (List ℕ)) (s : List ℕ) (hs : s ∈ l) :
    size s + 1 ≤ size l := by
  rw [size_list l]
  have h : size s + 1 ≤ (l.map fun x => size x + 1).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (f := fun x => size x + 1) hs)
  omega

private theorem E4_len_le_size {α : Type} [HasSize α] (l : List α) : l.length ≤ size l := by
  induction l with
  | nil => simp [size_list]
  | cons x l ih =>
    simp only [size_list, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

private theorem E4_encNats_len (l : List ℕ) : (encNats l).length ≤ 2 * size l := by
  induction l with
  | nil => simp [encNats]
  | cons x l ih =>
    have hx : (encNat x).length = 2 * x.size + 1 := by
      simp [encNat, ← Nat.size_eq_bits_len]
      omega
    have e1 : (encNats (x :: l)).length = (encNat x).length + (encNats l).length := by
      simp [encNats]
    rw [size_list] at ih ⊢
    rw [e1, hx]
    simp only [List.map_cons, List.sum_cons, size_nat] at ih ⊢
    omega

private theorem E4_size_sd (sd : SData) :
    size sd = size sd.n + size sd.m + size sd.dom + size sd.sc := by
  show size (sd.n, sd.m, sd.dom, sd.sc) = _
  simp only [size_prod]
  omega

/-! ### Facts on the instance -/

private theorem E4_domAt_size (b : BCsp) (hd : ∀ d ∈ b.dom, Nat.size d ≤ size b)
    (hB : 1 ≤ size b) (x : ℕ) : Nat.size (b.domAt x) ≤ size b := by
  unfold BCsp.domAt
  by_cases h : x < b.dom.length
  · rw [List.getD_eq_getElem _ _ h]
    exact hd _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (by simpa using h)]
    exact (Nat.size_le.2 (by norm_num)).trans hB

private theorem E4_b_facts (b : BCsp) :
    b.dom.length ≤ size b ∧ b.sc.length ≤ size b ∧ b.D ≤ size b ∧
      (∀ d ∈ b.dom, Nat.size d ≤ size b) ∧
      (∀ s ∈ b.sc, s.length ≤ size b ∧ ∀ x ∈ s, Nat.size x ≤ size b) ∧ 1 ≤ size b := by
  have hsz : size b = size b.1 + size b.2.1 + size b.2.2.1 + size b.2.2.2 := by
    show size (b.1, b.2.1, b.2.2.1, b.2.2.2) = _
    simp only [size_prod]
    omega
  have hdl : b.2.1.length ≤ size b.2.1 := E4_len_le_size b.2.1
  have hsl : b.2.2.1.length ≤ size b.2.2.1 := E4_len_le_size b.2.2.1
  have hDl : b.2.2.2.length ≤ size b.2.2.2 := E4_len_le_size b.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show b.2.1.length ≤ size b
    omega
  · show b.2.2.1.length ≤ size b
    omega
  · show b.2.2.2.length ≤ size b
    omega
  · intro d hd
    have hd' : d ∈ b.2.1 := hd
    have := E4_elem_le b.2.1 d hd'
    omega
  · intro s hs
    have hs' : s ∈ b.2.2.1 := hs
    have h1 := E4_elem_le' b.2.2.1 s hs'
    have h2 : s.length ≤ size s := E4_len_le_size s
    refine ⟨by omega, ?_⟩
    intro x hx
    have := E4_elem_le s x hx
    omega
  · have h1 : 1 ≤ size b.2.1 := by rw [size_list]; omega
    omega

/-! ### Size bounds on the reduced data -/

private theorem E4_redSD_facts (b : BCsp) (hB : 1 ≤ size b)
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
    exact E4_domAt_size b hd hB x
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
      exact (E4_size_le_self x).trans (by omega)
  · simp only [redSD, List.length_map]
    exact hC

private theorem E4_sdNats_elem (sd : SData) (B : ℕ) (hn : sd.n ≤ B) (hm : sd.m ≤ B)
    (hd : ∀ d ∈ sd.dom, Nat.size d ≤ B)
    (hsc : ∀ s ∈ sd.sc, s.length ≤ B ∧ ∀ x ∈ s, Nat.size x ≤ B) :
    ∀ k ∈ sdNats sd, Nat.size k ≤ B := by
  intro k hk
  unfold sdNats at hk
  rcases List.mem_append.1 hk with hk | hk
  · rcases List.mem_append.1 hk with hk | hk
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
      rcases hk with rfl | rfl
      · exact (E4_size_le_self _).trans hn
      · exact (E4_size_le_self _).trans hm
    · exact hd k hk
  · obtain ⟨l, hl, hk⟩ := List.mem_flatten.1 hk
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hl
    rcases List.mem_cons.1 hk with rfl | hk
    · exact (E4_size_le_self _).trans (hsc s hs).1
    · exact (hsc s hs).2 k hk

private theorem E4_sdNats_len (sd : SData) (B : ℕ)
    (hd : sd.dom.length ≤ B) (hscn : sd.sc.length ≤ B) (hsc : ∀ s ∈ sd.sc, s.length ≤ B) :
    (sdNats sd).length ≤ (B + 2) * (B + 2) := by
  have hL : ((sd.sc.map fun s => s.length :: s).flatten).length
      = (sd.sc.map fun s => s.length + 1).sum := by
    simp only [List.length_flatten, List.map_map, Function.comp_def, List.length_cons]
  have hf : ((sd.sc.map fun s => s.length :: s).flatten).length ≤ B * (B + 1) := by
    rw [hL]
    have h := List.sum_le_length_nsmul (sd.sc.map fun s => s.length + 1) (B + 1) (by
      intro y hy
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hy
      have := hsc s hs
      show s.length + 1 ≤ B + 1
      omega)
    simp only [List.length_map, smul_eq_mul] at h
    have h2 : sd.sc.length * (B + 1) ≤ B * (B + 1) := Nat.mul_le_mul_right _ hscn
    omega
  have hl : (sdNats sd).length = 2 + sd.dom.length + ((sd.sc.map fun s => s.length :: s).flatten).length := by
    simp only [sdNats, List.length_append, List.length_cons, List.length_nil]
  rw [hl]
  nlinarith

private theorem E4_sdNats_size (sd : SData) (B : ℕ) (hn : sd.n ≤ B) (hm : sd.m ≤ B)
    (hd : ∀ d ∈ sd.dom, Nat.size d ≤ B) (hdl : sd.dom.length ≤ B)
    (hsc : ∀ s ∈ sd.sc, s.length ≤ B ∧ ∀ x ∈ s, Nat.size x ≤ B) (hscn : sd.sc.length ≤ B) :
    size (sdNats sd) ≤ (B + 2) * (B + 2) * (B + 2) + 1 := by
  have h1 := E4_size_nats (sdNats sd) B (E4_sdNats_elem sd B hn hm hd hsc)
  have h2 := E4_sdNats_len sd B hdl hscn (fun s hs => (hsc s hs).1)
  have h3 : (sdNats sd).length * (B + 2) ≤ (B + 2) * (B + 2) * (B + 2) :=
    (Nat.mul_le_mul_right _ h2).trans (le_of_eq (by ring))
  omega

private theorem E4_KV_le (sd : SData) (B : ℕ) (hdl : sd.dom.length ≤ B)
    (hd : ∀ d ∈ sd.dom, Nat.size d ≤ B) : KV sd ≤ B * B + 1 := by
  unfold KV
  have h := List.sum_le_length_nsmul (sd.dom.map Nat.size) B (by
    intro y hy
    obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hy
    exact hd d hd')
  simp only [List.length_map, smul_eq_mul] at h
  have h2 : sd.dom.length * B ≤ B * B := Nat.mul_le_mul_right _ hdl
  omega

private theorem E4_freeF_size (b : BCsp) (hdl : b.dom.length ≤ size b)
    (hd : ∀ d ∈ b.dom, Nat.size d ≤ size b) (hB1 : 1 ≤ size b) :
    Nat.size (freeF b) ≤ size b * size b + 1 := by
  unfold freeF
  have hn : (List.range b.n).length ≤ size b := by
    rw [List.length_range]; exact hdl
  have hL : ((((List.range b.n).filter fun x => !(keptV b).contains x).map b.domAt)).length
      ≤ size b := by
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans hn
  have h := E4_size_prod (((List.range b.n).filter fun x => !(keptV b).contains x).map b.domAt)
    (size b) (by
    intro k hk
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hk
    exact E4_domAt_size b hd hB1 x)
  have h2 : (((List.range b.n).filter fun x => !(keptV b).contains x).map b.domAt).length
      * size b ≤ size b * size b := Nat.mul_le_mul_right _ hL
  omega

/-- The instance sizes of the prepared data (the reduced shape of the instance). -/
private theorem E4_fields (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (p : EPrep)
    (h : eSel ev b = .inr p) :
    p.sd = redSD b ∧ p.K = KV (redSD b) ∧ p.N = KV (redSD b) * (b.D - p.a0 + 1) ∧
      p.D = b.D ∧ p.F = freeF b ∧ p.a0 ≤ b.D := by
  obtain ⟨-, hDa, -, hpeq⟩ := eSel_inr_data ev b p h
  generalize hA : p.a0 = a at hDa hpeq ⊢
  subst hpeq
  refine ⟨rfl, min_self _, ?_, rfl, rfl, ?_⟩
  · refine min_eq_left (Nat.mul_le_mul_left _ ?_)
    show b.D - a + 1 ≤ b.D + 1
    omega
  · rw [← hA] at hDa
    exact hDa

private theorem E4_size_nat_le (k B : ℕ) (h : k ≤ B) : size k ≤ B + 1 := by
  rw [size_nat]
  have := E4_size_le_self k
  omega

private theorem E4_pow3_le (B : ℕ) : (B + 2) ^ 3 ≤ 8 * (B + 1) ^ 3 := by
  have h := Nat.pow_le_pow_left (show B + 2 ≤ 2 * (B + 1) by omega) 3
  rw [mul_pow] at h
  norm_num at h
  exact h

private theorem E4_poly0 (B : ℕ) : B + 1 ≤ 2000 * (B + 1) ^ 3 := by
  have := Nat.le_self_pow (by norm_num : 3 ≠ 0) (B + 1)
  omega

private theorem E4_poly1 (B : ℕ) : B * (B * (B + 2) + 2) + B * (B + 2) + 2 * (B + 1) + 2 ≤
    200 * (B + 1) ^ 3 := by
  have e : (B + 1) ^ 3 = B * B * B + 3 * (B * B) + 3 * B + 1 := by ring
  have e2 : B * (B * (B + 2) + 2) + B * (B + 2) + 2 * (B + 1) + 2 = B * B * B + 3 * (B * B) + 6 * B + 4 := by
    ring
  rw [e, e2]
  omega

private theorem E4_poly2 (B : ℕ) : B * (B + 2) + 1 ≤ 200 * (B + 1) ^ 3 := by
  have e : (B + 1) ^ 3 = B * B * B + 3 * (B * B) + 3 * B + 1 := by ring
  have e2 : B * (B + 2) + 1 = B * B + 2 * B + 1 := by ring
  rw [e, e2]
  omega

private theorem E4_poly3 (B : ℕ) : (B * B + 1) * (B + 1) + 1 ≤ 200 * (B + 1) ^ 3 := by
  have e : (B + 1) ^ 3 = B * B * B + 3 * (B * B) + 3 * B + 1 := by ring
  have e2 : (B * B + 1) * (B + 1) + 1 = B * B * B + B * B + B + 2 := by ring
  rw [e, e2]
  omega

private theorem E4_poly4 (B : ℕ) : B * B + 2 ≤ 200 * (B + 1) ^ 3 := by
  have e : (B + 1) ^ 3 = B * B * B + 3 * (B * B) + 3 * B + 1 := by ring
  rw [e]
  omega

/-- The prepared data of the `inr` case are polynomial in `size b`. -/
private theorem E4_prep_size (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (hb : b.WF)
    (p : EPrep) (h : eSel ev b = .inr p) :
    size p ≤ 2000 * (size b + 1) ^ 3 ∧ (eWord p).length ≤ 2000 * (size b + 1) ^ 3 ∧
      p.N ≤ 2000 * (size b + 1) ^ 3 := by
  obtain ⟨hsd, hK, hN, hD, hF, hDa⟩ := E4_fields ev b p h
  obtain ⟨hdn, hsn, hDb, hdd, hsc, hB1⟩ := E4_b_facts b
  obtain ⟨hRn, hRm, hRd, hRdl, hRsc, hRscn⟩ :=
    E4_redSD_facts b hB1 hdd hdn hsn
  obtain ⟨-, -, -, hpeq⟩ := eSel_inr_data ev b p h
  have hsz : size b = size b.dat + size b.dom + size b.sc + size b.deg := by
    show size (b.dat, b.dom, b.sc, b.deg) = _
    simp only [size_prod]
    omega
  have hsizep : size p = size (redSD b) + size b.dat + size b.dom + size b.sc +
      size (keptC b) + size (KV (redSD b)) + size (KV (redSD b) * (b.D - p.a0 + 1)) +
      size b.deg + size p.a0 + size (freeF b) := by
    conv_lhs => rw [hpeq]
    simp only [size_prod]
    omega
  have hkc : ∀ k ∈ keptC b, Nat.size k ≤ size b := by
    intro k hk
    have hk' : k < b.sc.length := List.mem_range.1 (List.mem_filter.1 hk).1
    have := E4_size_le_self k
    omega
  have hkcl : (keptC b).length ≤ size b := hRm
  have hKv := E4_KV_le (redSD b) (size b) hRdl hRd
  have hX1 : size (redSD b) ≤ size b * (size b * (size b + 2) + 2) + size b * (size b + 2)
      + 2 * (size b + 1) + 2 := by
    rw [E4_size_sd]
    have h1 := E4_size_nat_le _ _ hRn
    have h2 := E4_size_nat_le _ _ hRm
    have h3 := E4_size_nats (redSD b).dom (size b) hRd
    have h4 := E4_size_lists (redSD b).sc (size b) hRscn hRsc
    have h3' : (redSD b).dom.length * (size b + 2) ≤ size b * (size b + 2) :=
      Nat.mul_le_mul_right _ hRdl
    omega
  have hX2 : size (keptC b) ≤ size b * (size b + 2) + 1 := by
    have h := E4_size_nats (keptC b) (size b) hkc
    have h' : (keptC b).length * (size b + 2) ≤ size b * (size b + 2) :=
      Nat.mul_le_mul_right _ hkcl
    omega
  have hX5 : size (KV (redSD b)) ≤ size b * size b + 2 := by
    have := E4_size_nat_le _ _ hKv
    omega
  have hX6 : size (KV (redSD b) * (b.D - p.a0 + 1)) ≤ (size b * size b + 1) * (size b + 1) + 1 := by
    have := E4_size_nat_le _ _ (Nat.mul_le_mul hKv (show b.D - p.a0 + 1 ≤ size b + 1 by omega))
    omega
  have hX7 : size (freeF b) ≤ size b * size b + 2 := by
    have := E4_freeF_size b hdn hdd hB1
    rw [size_nat]
    omega
  have hX8 : size p.a0 ≤ size b + 1 := E4_size_nat_le _ _ (hDa.trans hDb)
  have hp1 := E4_poly1 (size b)
  have hp2 := E4_poly2 (size b)
  have hp3 := E4_poly3 (size b)
  have hp4 := E4_poly4 (size b)
  have hp0 := E4_poly0 (size b)
  have hA : size p ≤ 2000 * (size b + 1) ^ 3 := by
    omega
  refine ⟨hA, ?_, ?_⟩
  · have hw : eWord p = encNats (sdNats (redSD b)) := by
      unfold eWord
      rw [hsd]
    rw [hw]
    have h1 := E4_encNats_len (sdNats (redSD b))
    have h2 := E4_sdNats_size (redSD b) (size b) hRn hRm hRd hRdl hRsc hRscn
    have h3 := E4_pow3_le (size b)
    have hW : 1 ≤ (size b + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have h4 : (size b + 2) * (size b + 2) * (size b + 2) = (size b + 2) ^ 3 := by ring
    omega
  · rw [hN]
    have := Nat.mul_le_mul hKv (show b.D - p.a0 + 1 ≤ size b + 1 by omega)
    omega

private theorem E4_pow_const (Y c : ℕ) (hY : 2 ≤ Y) : c ≤ Y ^ c :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hY c)

private theorem E4_getD_size (L : List ℕ) (C j : ℕ) (hL : ∀ x ∈ L, Nat.size x ≤ C) :
    Nat.size (L.getD j 0) ≤ C := by
  by_cases hj : j < L.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact hL _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ (by simpa using hj)]
    simp

/-- Facts on the immediate answers. -/
private theorem E4_inl_facts (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (hb : b.WF)
    (l : List ℕ) (h : eSel ev b = .inl l) :
    l.length ≤ size b + 1 ∧ ∀ k ∈ l, Nat.size k ≤ size b * size b + 1 := by
  obtain ⟨hdn, hsn, hDb, hdd, hsc, hB1⟩ := E4_b_facts b
  have hfree := E4_freeF_size b hdn hdd hB1
  unfold eSel at h
  split at h
  · cases h
    refine ⟨?_, ?_⟩
    · simp only [List.length_replicate]
      omega
    · intro k hk
      rw [List.eq_of_mem_replicate hk]
      simp
  · split at h
    · cases h
      refine ⟨?_, ?_⟩
      · simp only [List.length_replicate]
        omega
      · intro k hk
        rw [List.eq_of_mem_replicate hk]
        simp
    · split at h
      · cases h
        refine ⟨?_, ?_⟩
        · simp only [List.length_map, List.length_range]
          omega
        · intro k hk
          obtain ⟨e, _, rfl⟩ := List.mem_map.1 hk
          split_ifs
          · exact hfree
          · simp
      · cases h

/-- The size of the output of the engine on the `inr` case. -/
private theorem E4_ePost_size (b : BCsp) (hb : b.WF) (p : EPrep) (hK : p.K = KV (redSD b))
    (hF : p.F = freeF b) (hD : p.D = b.D) (hDb : b.D ≤ size b) (hdn : b.dom.length ≤ size b)
    (hdd : ∀ d ∈ b.dom, Nat.size d ≤ size b) (hB1 : 1 ≤ size b) (hsd : p.sd = redSD b)
    (hRdl : (redSD b).dom.length ≤ size b) (hRd : ∀ d ∈ (redSD b).dom, Nat.size d ≤ size b)
    (Z : ℕ) :
    size (ePost (p, Z)) ≤ 2000 * (size b + 1) ^ 3 := by
  have hKle : p.K ≤ size b * size b + 1 := by
    have := E4_KV_le (redSD b) (size b) hRdl hRd
    rw [hK]
    exact this
  have hFle : Nat.size p.F ≤ size b * size b + 1 := by
    rw [hF]; exact E4_freeF_size b hdn hdd hB1
  have hent : ∀ x ∈ ePost (p, Z), Nat.size x ≤ 2 * (size b * size b + 1) := by
    intro x hx
    unfold ePost at hx
    obtain ⟨e, _, rfl⟩ := List.mem_map.1 hx
    dsimp only
    split_ifs
    · have hd : Nat.size ((digitsK p.K (p.D - p.a0) Z).getD (e - p.a0) 0) ≤ p.K := by
        apply E4_getD_size
        intro y hy
        unfold digitsK at hy
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 hy
        exact Nat.size_le.2 (Nat.mod_lt _ (by positivity))
      have hm := E4_size_mul p.F ((digitsK p.K (p.D - p.a0) Z).getD (e - p.a0) 0)
      omega
    · simp
  have hlen : (ePost (p, Z)).length ≤ size b + 1 := by
    unfold ePost
    rw [List.length_map, List.length_range, hD]
    omega
  have h := E4_size_nats (ePost (p, Z)) (2 * (size b * size b + 1)) hent
  have h2 : (ePost (p, Z)).length * (2 * (size b * size b + 1) + 2) ≤
      (size b + 1) * (2 * (size b * size b + 1) + 2) := Nat.mul_le_mul_right _ hlen
  have h3 : (size b + 1) * (2 * (size b * size b + 1) + 2) + 1 ≤ 2000 * (size b + 1) ^ 3 := by
    have e : (size b + 1) ^ 3 = size b * size b * size b + 3 * (size b * size b) + 3 * size b + 1 := by
      ring
    have e2 : (size b + 1) * (2 * (size b * size b + 1) + 2) + 1 =
        2 * (size b * size b * size b) + 2 * (size b * size b) + 4 * size b + 5 := by ring
    rw [e, e2]
    omega
  omega

private theorem E4_poly5 (B : ℕ) : (B + 1) * (B * B + 1 + 2) + 1 ≤ 2002 * (B + 1) ^ 3 := by
  have e : (B + 1) ^ 3 = B * B * B + 3 * (B * B) + 3 * B + 1 := by ring
  have e2 : (B + 1) * (B * B + 1 + 2) + 1 = B * B * B + B * B + 3 * B + 4 := by ring
  rw [e, e2]
  omega

/-- A polynomial bound in `size b + 1` becomes a power of `Y ≥ size b + 1`. -/
private theorem E4_poly_bound (Y B c x : ℕ) (hY : B + 1 ≤ Y) (hY2 : 2 ≤ Y)
    (hx : x ≤ c * (B + 1) ^ 3) : x ≤ Y ^ (c + 3) := by
  have h1 : (B + 1) ^ 3 ≤ Y ^ 3 := Nat.pow_le_pow_left hY 3
  calc x ≤ c * (B + 1) ^ 3 := hx
    _ ≤ c * Y ^ 3 := Nat.mul_le_mul_left _ h1
    _ ≤ Y ^ c * Y ^ 3 := Nat.mul_le_mul_right _ (E4_pow_const Y c hY2)
    _ = Y ^ (c + 3) := (pow_add _ _ _).symm

private theorem E4_big (Y K : ℕ) (hY : 2 ≤ Y) : 40 * Y ^ K ≤ Y ^ (K + 6) := by
  have h64 : 2 ^ 6 ≤ Y ^ 6 := Nat.pow_le_pow_left hY 6
  rw [pow_add]
  calc 40 * Y ^ K ≤ Y ^ K * 64 := by omega
    _ ≤ Y ^ K * Y ^ 6 := Nat.mul_le_mul_left _ (by norm_num at h64; exact h64)

private theorem E4_size_lt {n k : ℕ} (h : n < 2 ^ k) : size n ≤ k + 1 := by
  rw [size_nat]
  have := Nat.size_le.2 h
  omega

/-- **E4.** `engM_runs` for the streaming engine, with polynomial space. -/
theorem engSegM_runs (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ c : ℝ, 0 < c ∧ ∃ e' : ℕ,
      ∀ (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp), b.WF →
        ∃ t Sz : ℕ, t ≤ (engLam c ev b * (size b + 1)) ^ e' ∧ Sz ≤ (size b + 1) ^ e' ∧
          (engSegM c1 cp x0 ev).Runs b t Sz (gf ev b) := by
  obtain ⟨x0, hx0, c, hc, hE5⟩ := segEvalM_runs c1 hc1
  obtain ⟨a, d, hseg⟩ := hE5 cp
  obtain ⟨K, hK⟩ : ∃ K, K = a + 8003 * d + 2010 := ⟨_, rfl⟩
  refine ⟨x0, hx0, c, hc, K + 6, fun ev b hb => ?_⟩
  obtain ⟨hdn, hsn, hDb, hdd, hsc, hB1⟩ := E4_b_facts b
  obtain ⟨hRn, hRm, hRd, hRdl, hRsc, hRscn⟩ := E4_redSD_facts b hB1 hdd hdn hsn
  have hY : 2 ≤ size b + 1 := by omega
  have hW : 1 ≤ (size b + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hbig : 40 * (size b + 1) ^ K ≤ (size b + 1) ^ (K + 6) := E4_big _ K hY
  have hK1 : 1 ≤ (size b + 1) ^ K := Nat.one_le_pow _ _ (by omega)
  have hP2003 : (size b + 1) ^ 2003 ≤ (size b + 1) ^ K :=
    Nat.pow_le_pow_right (by omega) (by rw [hK]; omega)
  cases hs : eSel ev b with
  | inl l =>
    obtain ⟨hlen, hent⟩ := E4_inl_facts ev b hb l hs
    have hl : l = gf ev b := eSel_inl ev b hb l hs
    have hlam : engLam c ev b = 1 := by simp only [engLam, hs]
    rw [hlam, one_mul]
    have hsl : size l ≤ 2002 * (size b + 1) ^ 3 := by
      have h := E4_size_nats l (size b * size b + 1) hent
      have h2 : l.length * (size b * size b + 1 + 2) ≤
          (size b + 1) * (size b * size b + 1 + 2) := Nat.mul_le_mul_right _ hlen
      have h3 := E4_poly5 (size b)
      omega
    have hrun : (engSegM c1 cp x0 ev).Runs b 1 (max (size l) (size l) + 1 + 1) (gf ev b) := by
      rw [← hl]
      unfold engSegM
      exact Stepped.branch_runs_inl
        (M₂ := Stepped.bind (engSegCore c1 cp x0 ev) (Stepped.ofFun ePost))
        (M₁ := Stepped.ofFun (id : List ℕ → List ℕ)) hs (Stepped.ofFun_runs (id : List ℕ → List ℕ) l)
    refine ⟨1, max (size l) (size l) + 1 + 1, Nat.one_le_pow _ _ (by omega), ?_, hrun⟩
    have hx : max (size l) (size l) + 1 + 1 ≤ 2004 * (size b + 1) ^ 3 := by omega
    exact (E4_poly_bound (size b + 1) (size b) 2004 _ le_rfl hY hx).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  | inr p =>
    obtain ⟨hsp, hwl, hNb⟩ := E4_prep_size ev b hb p hs
    obtain ⟨hredS, -⟩ := redShape_reduced ev b hb p hs
    obtain ⟨hsdF, hKf, hNf, hDf, hFf, hDa⟩ := E4_fields ev b p hs
    have hmd : 0 < eMod p := by unfold eMod; positivity
    obtain ⟨t, Sz, hrun, ht, hSz⟩ := hseg (E := EPrep) eWord eMod (eLf ev) p (redShape p) hredS
      (eWord_decode ev b hb p hs) hmd
    have hval := engSegCore_value c1 hc1 cp x0 ev b hb p hs
    have hB2 := Stepped.bind_runs (M := engSegCore c1 cp x0 ev) hrun (Stepped.ofFun_runs ePost _)
    have hB3 := Stepped.branch_runs_inr (M₁ := Stepped.ofFun (id : List ℕ → List ℕ)) hs hB2
    rw [hval] at hB3
    -- the value is below the modulus
    have : NeZero (eMod p) := ⟨hmd.ne'⟩
    have hlt : (((toTS (uTreeS c1 cp) (eLf ev)).valF
        ((toTS (uTreeS c1 cp) (eLf ev)).height (p, segRoot x0 cp (eWord p)))
        (p, segRoot x0 cp (eWord p)) : ZMod (eMod p)).val) < 2 ^ p.N := ZMod.val_lt _
    have hVsz := E4_size_lt hlt
    have hmdsz : size (eMod p) ≤ p.N + 2 := by
      have : eMod p < 2 ^ (p.N + 1) := by unfold eMod; rw [pow_succ]; omega
      have := E4_size_lt this
      omega
    have hdesc : descLen (redShape p) ≤ 2000 * (size b + 1) ^ 3 := by
      have : descLen (redShape p) = (eWord p).length := by
        obtain ⟨-, hsdata⟩ := redShape_reduced ev b hb p hs
        have hw : eWord p = encNats (shapeNats (redShape p)) := by
          rw [shapeNats_sdNats, hsdata]
          rfl
        rw [hw]
        rfl
      omega
    have hin : size p + size (eMod p) + descLen (redShape p) + 1 ≤ 8000 * (size b + 1) ^ 3 := by
      omega
    have hin' := E4_poly_bound (size b + 1) (size b) 8000 _ le_rfl hY hin
    have hSz' : Sz ≤ (size b + 1) ^ (a + 8003 * d) := by
      calc Sz ≤ a * (size p + size (eMod p) + descLen (redShape p) + 1) ^ d := hSz
        _ ≤ (size b + 1) ^ a * ((size b + 1) ^ (8000 + 3)) ^ d :=
            Nat.mul_le_mul (E4_pow_const _ a hY) (Nat.pow_le_pow_left hin' d)
        _ = (size b + 1) ^ (a + 8003 * d) := by rw [← pow_mul, ← pow_add]
    have hSzK : Sz ≤ (size b + 1) ^ K := hSz'.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hpK : size p ≤ (size b + 1) ^ K :=
      (E4_poly_bound (size b + 1) (size b) 2000 _ le_rfl hY hsp).trans hP2003
    have hNK : p.N ≤ (size b + 1) ^ K :=
      (E4_poly_bound (size b + 1) (size b) 2000 _ le_rfl hY hNb).trans hP2003
    have hgf : size (gf ev b) ≤ (size b + 1) ^ K := by
      rw [← hval]
      exact (E4_poly_bound (size b + 1) (size b) 2000 _ le_rfl hY
        (E4_ePost_size b hb p hKf hFf hDf hDb hdn hdd hB1 hsdF hRdl hRd _)).trans hP2003
    -- time
    obtain ⟨T, hT⟩ : ∃ T, T = ⌈TsqU c (redShape p)⌉₊ := ⟨_, rfl⟩
    have hlam : engLam c ev b = T := by simp only [engLam, hs, hT]
    rw [hlam]
    have htT : t ≤ 2 * T := by
      have h1 : TsqU c (redShape p) ≤ (T : ℝ) := by rw [hT]; exact Nat.le_ceil _
      have h2 : (t : ℝ) ≤ 2 * T := ht.trans (by linarith)
      exact_mod_cast h2
    have hTpos : 0 < TsqU c (redShape p) := by
      unfold TsqU
      exact Real.rpow_pos_of_pos (by norm_num) _
    have hT1 : 1 ≤ T := by
      rw [hT]
      exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hTpos).ne'
    obtain ⟨Y, hYd⟩ : ∃ Y, Y = T * (size b + 1) := ⟨_, rfl⟩
    rw [← hYd]
    have hYB : 2 * T ≤ Y := by
      rw [hYd, mul_comm 2 T]
      exact Nat.mul_le_mul_left _ hY
    have hY2 : 2 ≤ Y := by omega
    have htime : t + 1 + 1 ≤ Y ^ (K + 6) := by
      have h1 : Y * 2 ≤ Y ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ hY2
      have h2 : Y ^ 2 ≤ Y ^ (K + 6) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    refine ⟨t + 1 + 1, _, htime, ?_, hB3⟩
    have hpv : size (p, (((toTS (uTreeS c1 cp) (eLf ev)).valF
        ((toTS (uTreeS c1 cp) (eLf ev)).height (p, segRoot x0 cp (eWord p)))
        (p, segRoot x0 cp (eWord p)) : ZMod (eMod p)).val)) = size p + size
        (((toTS (uTreeS c1 cp) (eLf ev)).valF
        ((toTS (uTreeS c1 cp) (eLf ev)).height (p, segRoot x0 cp (eWord p)))
        (p, segRoot x0 cp (eWord p)) : ZMod (eMod p)).val) := rfl
    rw [hpv]
    omega

end RingCSP.ContSp
