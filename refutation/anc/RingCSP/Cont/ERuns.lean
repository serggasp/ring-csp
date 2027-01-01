module

public import RingCSP.Cont.EKron
public import RingCSP.Cont.EGen
public import RingCSP.Cont.EShape
public import RingCSP.Cont.EReduce
public import RingCSP.Cont.EInterp
public import RingCSP.Value.CoreRuns

@[expose] public section

namespace RingCSP.Cont

open RingCSPSpec RingCSPSpecUniform RingCSP.Unif RingCSP.Rcsp RingCSP.Value Groundwork

/-! ### Generic size lemmas -/

private theorem ERuns_size_mul (x y : ℕ) : Nat.size (x * y) ≤ Nat.size x + Nat.size y := by
  apply Nat.size_le.2
  rw [pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self x) (Nat.lt_size_self y)

private theorem ERuns_size_prod (l : List ℕ) (C : ℕ) (hC : ∀ k ∈ l, Nat.size k ≤ C) :
    Nat.size l.prod ≤ l.length * C + 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.prod_cons, List.length_cons]
    have h1 := ERuns_size_mul x l.prod
    have h2 := hC x (by simp)
    have h3 := ih (fun k hk => hC k (by simp [hk]))
    nlinarith

private theorem ERuns_size_nats (l : List ℕ) (C : ℕ) (hC : ∀ k ∈ l, Nat.size k ≤ C) :
    size l ≤ l.length * (C + 2) + 1 := by
  rw [size_list]
  have h := List.sum_le_length_nsmul (l.map fun x => size x + 1) (C + 2) (by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have := hC x hx
    rw [size_nat]; omega)
  simp only [List.length_map, smul_eq_mul] at h
  omega

private theorem ERuns_size_lists (l : List (List ℕ)) (C : ℕ) (hl : l.length ≤ C)
    (hs : ∀ s ∈ l, s.length ≤ C ∧ ∀ x ∈ s, Nat.size x ≤ C) :
    size l ≤ C * (C * (C + 2) + 2) + 1 := by
  rw [size_list]
  have h := List.sum_le_length_nsmul (l.map fun s => size s + 1) (C * (C + 2) + 2) (by
    intro y hy
    obtain ⟨s, hsl, rfl⟩ := List.mem_map.1 hy
    obtain ⟨h1, h2⟩ := hs s hsl
    have h4 := ERuns_size_nats s C h2
    have h3 : s.length * (C + 2) ≤ C * (C + 2) := Nat.mul_le_mul_right _ h1
    show size s + 1 ≤ C * (C + 2) + 2
    omega)
  simp only [List.length_map, smul_eq_mul] at h
  have h4 : l.length * (C * (C + 2) + 2) ≤ C * (C * (C + 2) + 2) :=
    Nat.mul_le_mul_right _ hl
  omega

private theorem ERuns_size_le_self (n : ℕ) : Nat.size n ≤ n :=
  Nat.size_le.2 (Nat.lt_two_pow_self)

private theorem ERuns_elem_le (l : List ℕ) (k : ℕ) (hk : k ∈ l) : Nat.size k + 2 ≤ size l := by
  rw [size_list]
  have h := List.le_sum_of_mem (List.mem_map_of_mem (f := fun x => size x + 1) hk)
  rw [size_nat] at h
  omega

private theorem ERuns_elem_le' (l : List (List ℕ)) (s : List ℕ) (hs : s ∈ l) :
    size s + 1 ≤ size l := by
  rw [size_list l]
  have h : size s + 1 ≤ (l.map fun x => size x + 1).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (f := fun x => size x + 1) hs)
  omega

private theorem ERuns_len_le_size {α : Type} [HasSize α] (l : List α) : l.length ≤ size l := by
  induction l with
  | nil => simp [size_list]
  | cons x l ih =>
    simp only [size_list, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

private theorem ERuns_encNats_len (l : List ℕ) : (encNats l).length ≤ 2 * size l := by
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

private theorem ERuns_size_sd (sd : SData) :
    size sd = size sd.n + size sd.m + size sd.dom + size sd.sc := by
  show size (sd.n, sd.m, sd.dom, sd.sc) = _
  simp only [size_prod]
  omega

/-! ### Facts on the instance -/

private theorem ERuns_domAt_size (b : BCsp) (hd : ∀ d ∈ b.dom, Nat.size d ≤ size b)
    (hB : 1 ≤ size b) (x : ℕ) : Nat.size (b.domAt x) ≤ size b := by
  unfold BCsp.domAt
  by_cases h : x < b.dom.length
  · rw [List.getD_eq_getElem _ _ h]
    exact hd _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (by simpa using h)]
    exact (Nat.size_le.2 (by norm_num)).trans hB

private theorem ERuns_b_facts (b : BCsp) :
    b.dom.length ≤ size b ∧ b.sc.length ≤ size b ∧ b.D ≤ size b ∧
      (∀ d ∈ b.dom, Nat.size d ≤ size b) ∧
      (∀ s ∈ b.sc, s.length ≤ size b ∧ ∀ x ∈ s, Nat.size x ≤ size b) ∧ 1 ≤ size b := by
  have hsz : size b = size b.1 + size b.2.1 + size b.2.2.1 + size b.2.2.2 := by
    show size (b.1, b.2.1, b.2.2.1, b.2.2.2) = _
    simp only [size_prod]
    omega
  have hdl : b.2.1.length ≤ size b.2.1 := ERuns_len_le_size b.2.1
  have hsl : b.2.2.1.length ≤ size b.2.2.1 := ERuns_len_le_size b.2.2.1
  have hDl : b.2.2.2.length ≤ size b.2.2.2 := ERuns_len_le_size b.2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · show b.2.1.length ≤ size b
    omega
  · show b.2.2.1.length ≤ size b
    omega
  · show b.2.2.2.length ≤ size b
    omega
  · intro d hd
    have hd' : d ∈ b.2.1 := hd
    have := ERuns_elem_le b.2.1 d hd'
    omega
  · intro s hs
    have hs' : s ∈ b.2.2.1 := hs
    have h1 := ERuns_elem_le' b.2.2.1 s hs'
    have h2 : s.length ≤ size s := ERuns_len_le_size s
    refine ⟨by omega, ?_⟩
    intro x hx
    have := ERuns_elem_le s x hx
    omega
  · have h1 : 1 ≤ size b.2.1 := by rw [size_list]; omega
    omega

/-! ### Size bounds on the reduced data -/

private theorem ERuns_redSD_facts (b : BCsp) (hB : 1 ≤ size b)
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
    exact ERuns_domAt_size b hd hB x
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
      exact (ERuns_size_le_self x).trans (by omega)
  · simp only [redSD, List.length_map]
    exact hC

private theorem ERuns_sdNats_elem (sd : SData) (B : ℕ) (hn : sd.n ≤ B) (hm : sd.m ≤ B)
    (hd : ∀ d ∈ sd.dom, Nat.size d ≤ B)
    (hsc : ∀ s ∈ sd.sc, s.length ≤ B ∧ ∀ x ∈ s, Nat.size x ≤ B) :
    ∀ k ∈ sdNats sd, Nat.size k ≤ B := by
  intro k hk
  unfold sdNats at hk
  rcases List.mem_append.1 hk with hk | hk
  · rcases List.mem_append.1 hk with hk | hk
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk
      rcases hk with rfl | rfl
      · exact (ERuns_size_le_self _).trans hn
      · exact (ERuns_size_le_self _).trans hm
    · exact hd k hk
  · obtain ⟨l, hl, hk⟩ := List.mem_flatten.1 hk
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hl
    rcases List.mem_cons.1 hk with rfl | hk
    · exact (ERuns_size_le_self _).trans (hsc s hs).1
    · exact (hsc s hs).2 k hk

private theorem ERuns_sdNats_len (sd : SData) (B : ℕ)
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

private theorem ERuns_sdNats_size (sd : SData) (B : ℕ) (hn : sd.n ≤ B) (hm : sd.m ≤ B)
    (hd : ∀ d ∈ sd.dom, Nat.size d ≤ B) (hdl : sd.dom.length ≤ B)
    (hsc : ∀ s ∈ sd.sc, s.length ≤ B ∧ ∀ x ∈ s, Nat.size x ≤ B) (hscn : sd.sc.length ≤ B) :
    size (sdNats sd) ≤ (B + 2) * (B + 2) * (B + 2) + 1 := by
  have h1 := ERuns_size_nats (sdNats sd) B (ERuns_sdNats_elem sd B hn hm hd hsc)
  have h2 := ERuns_sdNats_len sd B hdl hscn (fun s hs => (hsc s hs).1)
  have h3 : (sdNats sd).length * (B + 2) ≤ (B + 2) * (B + 2) * (B + 2) :=
    (Nat.mul_le_mul_right _ h2).trans (le_of_eq (by ring))
  omega

private theorem ERuns_KV_le (sd : SData) (B : ℕ) (hdl : sd.dom.length ≤ B)
    (hd : ∀ d ∈ sd.dom, Nat.size d ≤ B) : KV sd ≤ B * B + 1 := by
  unfold KV
  have h := List.sum_le_length_nsmul (sd.dom.map Nat.size) B (by
    intro y hy
    obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hy
    exact hd d hd')
  simp only [List.length_map, smul_eq_mul] at h
  have h2 : sd.dom.length * B ≤ B * B := Nat.mul_le_mul_right _ hdl
  omega

private theorem ERuns_freeF_size (b : BCsp) (hdl : b.dom.length ≤ size b)
    (hd : ∀ d ∈ b.dom, Nat.size d ≤ size b) (hB1 : 1 ≤ size b) :
    Nat.size (freeF b) ≤ size b * size b + 1 := by
  unfold freeF
  have hn : (List.range b.n).length ≤ size b := by
    rw [List.length_range]; exact hdl
  have hL : ((((List.range b.n).filter fun x => !(keptV b).contains x).map b.domAt)).length
      ≤ size b := by
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans hn
  have h := ERuns_size_prod (((List.range b.n).filter fun x => !(keptV b).contains x).map b.domAt)
    (size b) (by
    intro k hk
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hk
    exact ERuns_domAt_size b hd hB1 x)
  have h2 : (((List.range b.n).filter fun x => !(keptV b).contains x).map b.domAt).length
      * size b ≤ size b * size b := Nat.mul_le_mul_right _ hL
  omega

/-- The instance sizes of the prepared data (the reduced shape of the instance). -/
private theorem ERuns_fields (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (p : EPrep)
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

private theorem ERuns_size_nat_le (k B : ℕ) (h : k ≤ B) : size k ≤ B + 1 := by
  rw [size_nat]
  have := ERuns_size_le_self k
  omega

private theorem ERuns_pow3_le (B : ℕ) : (B + 2) ^ 3 ≤ 8 * (B + 1) ^ 3 := by
  have h := Nat.pow_le_pow_left (show B + 2 ≤ 2 * (B + 1) by omega) 3
  rw [mul_pow] at h
  norm_num at h
  exact h

private theorem ERuns_poly0 (B : ℕ) : B + 1 ≤ 2000 * (B + 1) ^ 3 := by
  have := Nat.le_self_pow (by norm_num : 3 ≠ 0) (B + 1)
  omega

private theorem ERuns_poly1 (B : ℕ) : B * (B * (B + 2) + 2) + B * (B + 2) + 2 * (B + 1) + 2 ≤
    200 * (B + 1) ^ 3 := by
  have e : (B + 1) ^ 3 = B * B * B + 3 * (B * B) + 3 * B + 1 := by ring
  have e2 : B * (B * (B + 2) + 2) + B * (B + 2) + 2 * (B + 1) + 2 = B * B * B + 3 * (B * B) + 6 * B + 4 := by
    ring
  rw [e, e2]
  omega

private theorem ERuns_poly2 (B : ℕ) : B * (B + 2) + 1 ≤ 200 * (B + 1) ^ 3 := by
  have e : (B + 1) ^ 3 = B * B * B + 3 * (B * B) + 3 * B + 1 := by ring
  have e2 : B * (B + 2) + 1 = B * B + 2 * B + 1 := by ring
  rw [e, e2]
  omega

private theorem ERuns_poly3 (B : ℕ) : (B * B + 1) * (B + 1) + 1 ≤ 200 * (B + 1) ^ 3 := by
  have e : (B + 1) ^ 3 = B * B * B + 3 * (B * B) + 3 * B + 1 := by ring
  have e2 : (B * B + 1) * (B + 1) + 1 = B * B * B + B * B + B + 2 := by ring
  rw [e, e2]
  omega

private theorem ERuns_poly4 (B : ℕ) : B * B + 2 ≤ 200 * (B + 1) ^ 3 := by
  have e : (B + 1) ^ 3 = B * B * B + 3 * (B * B) + 3 * B + 1 := by ring
  rw [e]
  omega

/-- The prepared data of the `inr` case are polynomial in `size b`. -/
private theorem ERuns_prep_size (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (hb : b.WF)
    (p : EPrep) (h : eSel ev b = .inr p) :
    size p ≤ 2000 * (size b + 1) ^ 3 ∧ (eWord p).length ≤ 2000 * (size b + 1) ^ 3 ∧
      p.N ≤ 2000 * (size b + 1) ^ 3 := by
  obtain ⟨hsd, hK, hN, hD, hF, hDa⟩ := ERuns_fields ev b p h
  obtain ⟨hdn, hsn, hDb, hdd, hsc, hB1⟩ := ERuns_b_facts b
  obtain ⟨hRn, hRm, hRd, hRdl, hRsc, hRscn⟩ :=
    ERuns_redSD_facts b hB1 hdd hdn hsn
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
    have := ERuns_size_le_self k
    omega
  have hkcl : (keptC b).length ≤ size b := hRm
  have hKv := ERuns_KV_le (redSD b) (size b) hRdl hRd
  have hX1 : size (redSD b) ≤ size b * (size b * (size b + 2) + 2) + size b * (size b + 2)
      + 2 * (size b + 1) + 2 := by
    rw [ERuns_size_sd]
    have h1 := ERuns_size_nat_le _ _ hRn
    have h2 := ERuns_size_nat_le _ _ hRm
    have h3 := ERuns_size_nats (redSD b).dom (size b) hRd
    have h4 := ERuns_size_lists (redSD b).sc (size b) hRscn hRsc
    have h3' : (redSD b).dom.length * (size b + 2) ≤ size b * (size b + 2) :=
      Nat.mul_le_mul_right _ hRdl
    omega
  have hX2 : size (keptC b) ≤ size b * (size b + 2) + 1 := by
    have h := ERuns_size_nats (keptC b) (size b) hkc
    have h' : (keptC b).length * (size b + 2) ≤ size b * (size b + 2) :=
      Nat.mul_le_mul_right _ hkcl
    omega
  have hX5 : size (KV (redSD b)) ≤ size b * size b + 2 := by
    have := ERuns_size_nat_le _ _ hKv
    omega
  have hX6 : size (KV (redSD b) * (b.D - p.a0 + 1)) ≤ (size b * size b + 1) * (size b + 1) + 1 := by
    have := ERuns_size_nat_le _ _ (Nat.mul_le_mul hKv (show b.D - p.a0 + 1 ≤ size b + 1 by omega))
    omega
  have hX7 : size (freeF b) ≤ size b * size b + 2 := by
    have := ERuns_freeF_size b hdn hdd hB1
    rw [size_nat]
    omega
  have hX8 : size p.a0 ≤ size b + 1 := ERuns_size_nat_le _ _ (hDa.trans hDb)
  have hp1 := ERuns_poly1 (size b)
  have hp2 := ERuns_poly2 (size b)
  have hp3 := ERuns_poly3 (size b)
  have hp4 := ERuns_poly4 (size b)
  have hp0 := ERuns_poly0 (size b)
  have hA : size p ≤ 2000 * (size b + 1) ^ 3 := by
    omega
  refine ⟨hA, ?_, ?_⟩
  · have hw : eWord p = encNats (sdNats (redSD b)) := by
      unfold eWord
      rw [hsd]
    rw [hw]
    have h1 := ERuns_encNats_len (sdNats (redSD b))
    have h2 := ERuns_sdNats_size (redSD b) (size b) hRn hRm hRd hRdl hRsc hRscn
    have h3 := ERuns_pow3_le (size b)
    have hW : 1 ≤ (size b + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have h4 : (size b + 2) * (size b + 2) * (size b + 2) = (size b + 2) ^ 3 := by ring
    omega
  · rw [hN]
    have := Nat.mul_le_mul hKv (show b.D - p.a0 + 1 ≤ size b + 1 by omega)
    omega

private theorem ERuns_pow_const (Y c : ℕ) (hY : 2 ≤ Y) : c ≤ Y ^ c :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hY c)

private theorem ERuns_getD_size (L : List ℕ) (C j : ℕ) (hL : ∀ x ∈ L, Nat.size x ≤ C) :
    Nat.size (L.getD j 0) ≤ C := by
  by_cases hj : j < L.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact hL _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ (by simpa using hj)]
    simp

/-- Facts on the immediate answers. -/
private theorem ERuns_inl_facts (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (hb : b.WF)
    (l : List ℕ) (h : eSel ev b = .inl l) :
    l.length ≤ size b + 1 ∧ ∀ k ∈ l, Nat.size k ≤ size b * size b + 1 := by
  obtain ⟨hdn, hsn, hDb, hdd, hsc, hB1⟩ := ERuns_b_facts b
  have hfree := ERuns_freeF_size b hdn hdd hB1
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

/-- The oracle congruence (as in `CoreValue`). -/
private theorem ERuns_foldl_congr {O R : Type} [CommRing R] (e1 e2 : O → R)
    (P : List (OInstr O)) (hP : ∀ q, OInstr.eval q ∈ P → e1 q = e2 q) (regs : List R) :
    P.foldl (fun regs ins => regs ++ [ostep e1 regs ins]) regs =
      P.foldl (fun regs ins => regs ++ [ostep e2 regs ins]) regs := by
  induction P generalizing regs with
  | nil => rfl
  | cons i P ih =>
    simp only [List.foldl_cons]
    have hi : ostep e1 regs i = ostep e2 regs i := by
      cases i with
      | eval q => exact hP q List.mem_cons_self
      | _ => rfl
    rw [hi]
    exact ih (fun q hq => hP q (List.mem_cons_of_mem _ hq)) _

private theorem ERuns_orun_congr {O R : Type} [CommRing R] (e1 e2 : O → R)
    (P : List (OInstr O)) (hP : ∀ q, OInstr.eval q ∈ P → e1 q = e2 q) :
    orun e1 P = orun e2 P :=
  ERuns_foldl_congr e1 e2 P hP []

/-- The register value of the engine run is the Kronecker sum, mod `2^N`. -/
private theorem ERuns_value (c1 : ℕ) (hc1 : C1OK c1) (x0 : ℕ) (ev : List ℕ → ℕ → List ℕ → Option ℕ)
    (p : EPrep) (hred : (redShape p).Reduced) (hsd : sdata (redShape p) = p.sd) :
    ∃ E : ℕ, (∀ e, E ≤ e → redCoef ev p e = 0) ∧
      ((orun (eEnv ev p) (progU c1 x0 (sdata (redShape p)))).getLastD 0).val =
        (∑ e ∈ Finset.range E, redCoef ev p e * 2 ^ (p.K * e)) % 2 ^ p.N := by
  obtain ⟨E, hE, hsum⟩ := redCoef_sum ev p
  refine ⟨E, hE, ?_⟩
  obtain ⟨hcorr, hleaf⟩ := progU_correct c1 hc1 x0 (redShape p) hred
  have hrun := hcorr (ZMod (2 ^ p.N))
    (fun c y => optPow (R := ZMod (2 ^ p.N)) p.K (redF ev p c y))
  rw [runSLP_map_toInstr, hsum (ZMod (2 ^ p.N)) p.K] at hrun
  have hcong : orun (eEnv ev p) (progU c1 x0 (sdata (redShape p))) =
      orun (envS (redShape p) (fun c y => optPow (R := ZMod (2 ^ p.N)) p.K (redF ev p c y)))
        (progU c1 x0 (sdata (redShape p))) := by
    apply ERuns_orun_congr
    intro q hq
    exact eEnv_envS ev p q (hleaf _ hq)
  rw [hcong, List.getLastD_eq_getLast?, hrun, Option.getD_some, ZMod.val_natCast]

/-- The extraction gives the generating polynomial. -/
private theorem ERuns_post (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (hb : b.WF)
    (p : EPrep) (h : eSel ev b = .inr p) (E : ℕ) (hE : ∀ e, E ≤ e → redCoef ev p e = 0)
    (Z : ℕ) (hZ : Z % 2 ^ p.N = (∑ e ∈ Finset.range E, redCoef ev p e * 2 ^ (p.K * e)) % 2 ^ p.N) :
    ePost (p, Z) = gf ev b := by
  obtain ⟨hsd, hK, hN, hD, hF, hDa⟩ := ERuns_fields ev b p h
  have hv := eSel_valid ev b hb p h
  have hKv : p.K = KV p.sd := by rw [hsd]; exact hK
  have hNv : p.N = p.K * (b.D - p.a0 + 1) := by rw [hN, hK]
  have hZ' : Z % 2 ^ (p.K * (b.D - p.a0 + 1)) =
      (∑ e ∈ Finset.range E, redCoef ev p e * 2 ^ (p.K * e)) % 2 ^ (p.K * (b.D - p.a0 + 1)) := by
    rw [← hNv]; exact hZ
  have hdig := digitsK_eq p.K (b.D - p.a0) E (redCoef ev p)
    (fun e _ => redCoef_lt ev p hv hKv e) hE Z hZ'
  unfold ePost
  rw [hD, hdig]
  unfold gf
  apply List.map_congr_left
  intro e he
  rw [List.mem_range] at he
  rw [gfCoef_red ev b hb p h e]
  dsimp only
  split_ifs with hle
  · rw [hF]
    congr 1
    have hlt : e - p.a0 < b.D - p.a0 + 1 := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
    simp
  · rfl

/-- The size of the output of the engine on the `inr` case. -/
private theorem ERuns_ePost_size (b : BCsp) (hb : b.WF) (p : EPrep) (hK : p.K = KV (redSD b))
    (hF : p.F = freeF b) (hD : p.D = b.D) (hDb : b.D ≤ size b) (hdn : b.dom.length ≤ size b)
    (hdd : ∀ d ∈ b.dom, Nat.size d ≤ size b) (hB1 : 1 ≤ size b) (hsd : p.sd = redSD b)
    (hRdl : (redSD b).dom.length ≤ size b) (hRd : ∀ d ∈ (redSD b).dom, Nat.size d ≤ size b)
    (Z : ℕ) :
    size (ePost (p, Z)) ≤ 2000 * (size b + 1) ^ 3 := by
  have hKle : p.K ≤ size b * size b + 1 := by
    have := ERuns_KV_le (redSD b) (size b) hRdl hRd
    rw [hK]
    exact this
  have hFle : Nat.size p.F ≤ size b * size b + 1 := by
    rw [hF]; exact ERuns_freeF_size b hdn hdd hB1
  have hent : ∀ x ∈ ePost (p, Z), Nat.size x ≤ 2 * (size b * size b + 1) := by
    intro x hx
    unfold ePost at hx
    obtain ⟨e, _, rfl⟩ := List.mem_map.1 hx
    dsimp only
    split_ifs
    · have hd : Nat.size ((digitsK p.K (p.D - p.a0) Z).getD (e - p.a0) 0) ≤ p.K := by
        apply ERuns_getD_size
        intro y hy
        unfold digitsK at hy
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 hy
        exact Nat.size_le.2 (Nat.mod_lt _ (by positivity))
      have hm := ERuns_size_mul p.F ((digitsK p.K (p.D - p.a0) Z).getD (e - p.a0) 0)
      omega
    · simp
  have hlen : (ePost (p, Z)).length ≤ size b + 1 := by
    unfold ePost
    rw [List.length_map, List.length_range, hD]
    omega
  have h := ERuns_size_nats (ePost (p, Z)) (2 * (size b * size b + 1)) hent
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

private theorem ERuns_poly5 (B : ℕ) : (B + 1) * (B * B + 1 + 2) + 1 ≤ 2002 * (B + 1) ^ 3 := by
  have e : (B + 1) ^ 3 = B * B * B + 3 * (B * B) + 3 * B + 1 := by ring
  have e2 : (B + 1) * (B * B + 1 + 2) + 1 = B * B * B + B * B + 3 * B + 4 := by ring
  rw [e, e2]
  omega

/-- A polynomial bound in `size b + 1` becomes a power of `Y ≥ size b + 1`. -/
private theorem ERuns_poly_bound (Y B c x : ℕ) (hY : B + 1 ≤ Y) (hY2 : 2 ≤ Y)
    (hx : x ≤ c * (B + 1) ^ 3) : x ≤ Y ^ (c + 3) := by
  have h1 : (B + 1) ^ 3 ≤ Y ^ 3 := Nat.pow_le_pow_left hY 3
  calc x ≤ c * (B + 1) ^ 3 := hx
    _ ≤ c * Y ^ 3 := Nat.mul_le_mul_left _ h1
    _ ≤ Y ^ c * Y ^ 3 := Nat.mul_le_mul_right _ (ERuns_pow_const Y c hY2)
    _ = Y ^ (c + 3) := (pow_add _ _ _).symm

/-- The time and size of the slp interpreter, with a polynomial bound of `K2`. -/
private theorem ERuns_ssl_bound (Y a K2 sp lo lP N : ℕ) (hY : 2 ≤ Y)
    (hsp : sp ≤ Y ^ K2) (hlo : lo ≤ Y ^ K2) (hlP : lP ≤ Y ^ K2) (hN : N ≤ Y ^ K2) :
    a * (sp + lo + lP + N + 1) ^ 2 ≤ Y ^ (a + 2 * (K2 + 5)) := by
  have h1 : 1 ≤ Y ^ K2 := Nat.one_le_pow _ _ (by omega)
  have h5 : 5 ≤ Y ^ 5 := ERuns_pow_const Y 5 hY
  have hI : sp + lo + lP + N + 1 ≤ Y ^ (K2 + 5) := by
    calc sp + lo + lP + N + 1 ≤ 5 * Y ^ K2 := by omega
      _ ≤ Y ^ 5 * Y ^ K2 := Nat.mul_le_mul_right _ h5
      _ = Y ^ (K2 + 5) := by rw [← pow_add, add_comm]
  have hI2 : (sp + lo + lP + N + 1) ^ 2 ≤ Y ^ (2 * (K2 + 5)) := by
    calc (sp + lo + lP + N + 1) ^ 2 ≤ (Y ^ (K2 + 5)) ^ 2 := Nat.pow_le_pow_left hI 2
      _ = Y ^ (2 * (K2 + 5)) := by rw [← pow_mul, mul_comm]
  calc a * (sp + lo + lP + N + 1) ^ 2 ≤ Y ^ a * Y ^ (2 * (K2 + 5)) :=
        Nat.mul_le_mul (ERuns_pow_const Y a hY) hI2
    _ = Y ^ (a + 2 * (K2 + 5)) := (pow_add _ _ _).symm

/-- The output length of the emitter run is bounded through the halting state. -/
private theorem ERuns_reaches_out {α β : Type} {M : Stepped α β} {S t : ℕ} {b : β} {s : M.σ}
    (h : M.Reaches S b s t) : ∃ s' : M.σ, M.out s' = some b ∧ size s' ≤ S := by
  induction h with
  | halt ho hs => exact ⟨_, ho, hs⟩
  | step _ _ _ ih => exact ih

/-- **E06.** -/
theorem engM_runs (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ e' : ℕ, ∀ (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp),
      b.WF → ∃ t Sz : ℕ, t ≤ (engLam c ev b * (size b + 1)) ^ e' ∧
        Sz ≤ (engLam c ev b * (size b + 1)) ^ e' ∧
        (engM c1 cp x0 ev).Runs b t Sz (gf ev b) := by
  obtain ⟨x0, c, hc, e', hmain⟩ := emitter_main c1 hc1 cp
  obtain ⟨a, hslp⟩ := slpEM_runs
  obtain ⟨J, hJ⟩ : ∃ J, J = a + 2 * (2005 * e' + 2010 + 5) := ⟨_, rfl⟩
  refine ⟨x0, c, hc, J + 6, fun ev b hb => ?_⟩
  obtain ⟨hdn, hsn, hDb, hdd, hsc, hB1⟩ := ERuns_b_facts b
  obtain ⟨hRn, hRm, hRd, hRdl, hRsc, hRscn⟩ := ERuns_redSD_facts b hB1 hdd hdn hsn
  have hJ6 : 2010 ≤ J := by omega
  cases hs : eSel ev b with
  | inl l =>
    obtain ⟨hlen, hent⟩ := ERuns_inl_facts ev b hb l hs
    have hl : l = gf ev b := eSel_inl ev b hb l hs
    have hlam : engLam c ev b = 1 := by simp only [engLam, hs]
    rw [hlam, one_mul]
    have hY : 2 ≤ size b + 1 := by omega
    have hW : 1 ≤ (size b + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have hsl : size l ≤ 2002 * (size b + 1) ^ 3 := by
      have h := ERuns_size_nats l (size b * size b + 1) hent
      have h2 : l.length * (size b * size b + 1 + 2) ≤
          (size b + 1) * (size b * size b + 1 + 2) := Nat.mul_le_mul_right _ hlen
      have h3 := ERuns_poly5 (size b)
      omega
    have hrun : (engM c1 cp x0 ev).Runs b 1 (max (size l) (size l) + 1 + 1) (gf ev b) := by
      rw [← hl]
      unfold engM
      exact Stepped.branch_runs_inl (M₂ := Stepped.bind (engCore c1 cp x0 ev) (Stepped.ofFun ePost))
        (M₁ := Stepped.ofFun (id : List ℕ → List ℕ)) hs (Stepped.ofFun_runs (id : List ℕ → List ℕ) l)
    refine ⟨1, max (size l) (size l) + 1 + 1, Nat.one_le_pow _ _ (by omega), ?_, hrun⟩
    have hx : max (size l) (size l) + 1 + 1 ≤ 2004 * (size b + 1) ^ 3 := by omega
    exact (ERuns_poly_bound (size b + 1) (size b) 2004 _ le_rfl hY hx).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  | inr p =>
    obtain ⟨hsp, hwl, hNb⟩ := ERuns_prep_size ev b hb p hs
    obtain ⟨hredS, hsdata⟩ := redShape_reduced ev b hb p hs
    obtain ⟨hsdF, hKf, hNf, hDf, hFf, hDa⟩ := ERuns_fields ev b p hs
    obtain ⟨T, hT⟩ : ∃ T, T = ⌈TsqU c (redShape p)⌉₊ := ⟨_, rfl⟩
    have hTpos : 0 < TsqU c (redShape p) := by
      unfold TsqU
      exact Real.rpow_pos_of_pos (by norm_num) _
    have hT1 : 1 ≤ T := by
      rw [hT]
      exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hTpos).ne'
    have hlam : engLam c ev b = T := by simp only [engLam, hs, hT]
    rw [hlam]
    obtain ⟨Y, hY⟩ : ∃ Y, Y = T * (size b + 1) := ⟨_, rfl⟩
    rw [← hY]
    have hYB : size b + 1 ≤ Y := by rw [hY]; nlinarith
    have hY2 : 2 ≤ Y := by omega
    have hTY : T ≤ Y := by rw [hY]; nlinarith
    have hW : 1 ≤ (size b + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have hLenY : (eWord p).length + 1 ≤ Y ^ 2004 :=
      ERuns_poly_bound Y (size b) 2001 _ hYB hY2 (by omega)
    have hsp' : size p ≤ Y ^ 2003 := ERuns_poly_bound Y (size b) 2000 _ hYB hY2 hsp
    have hNb' : p.N ≤ Y ^ 2003 := ERuns_poly_bound Y (size b) 2000 _ hYB hY2 hNb
    have hw : eWord p = encNats (shapeNats (redShape p)) := by
      rw [shapeNats_sdNats, hsdata]
      rfl
    have hdesc : descLen (redShape p) = (eWord p).length := by
      rw [hw]
      rfl
    obtain ⟨hlen, t₁, Sz₁, ht₁, hSz₁, hrun⟩ := hmain (redShape p) hredS
    rw [hdesc, ← hT] at ht₁ hSz₁
    have hTD : T * ((eWord p).length + 1) ≤ Y ^ 2005 := by
      calc T * ((eWord p).length + 1) ≤ Y * Y ^ 2004 := Nat.mul_le_mul hTY hLenY
        _ = Y ^ 2005 := by ring
    have ht1 : t₁ ≤ Y ^ (2005 * e') := by
      calc t₁ ≤ (T * ((eWord p).length + 1)) ^ e' := ht₁
        _ ≤ (Y ^ 2005) ^ e' := Nat.pow_le_pow_left hTD e'
        _ = Y ^ (2005 * e') := by rw [← pow_mul]
    have hS1 : Sz₁ ≤ Y ^ (2005 * e') := by
      calc Sz₁ ≤ (T * ((eWord p).length + 1)) ^ e' := hSz₁
        _ ≤ (Y ^ 2005) ^ e' := Nat.pow_le_pow_left hTD e'
        _ = Y ^ (2005 * e') := by rw [← pow_mul]
    obtain ⟨s', hs'o, hs'S⟩ := ERuns_reaches_out hrun
    have hout : encNats ((progU c1 x0 (sdata (redShape p))).flatMap onats) =
        encNats s'.2.1 := by
      change (if s'.2.2.2.2 then some (encNats s'.2.1) else none) = some _ at hs'o
      split at hs'o
      · exact (Option.some.inj hs'o).symm
      · exact absurd hs'o (by simp)
    have hsz2 : size s'.2.1 ≤ size s' := by
      change size s'.2.1 ≤ size s'.1 + (size s'.2.1 + size s'.2.2)
      omega
    have hlo : (encNats ((progU c1 x0 (sdata (redShape p))).flatMap onats)).length ≤ 2 * Sz₁ := by
      rw [hout]
      have := ERuns_encNats_len s'.2.1
      omega
    have hlP : (progU c1 x0 (sdata (redShape p))).length ≤ T := by
      rw [hT]
      exact_mod_cast hlen.trans (Nat.le_ceil _)
    obtain ⟨-, hleaf⟩ := progU_correct c1 hc1 x0 (redShape p) hredS
    have hM : (Stepped.mapIn eWord (UM c1 cp x0)).Runs p t₁ Sz₁
        (encNats ((progU c1 x0 (sdata (redShape p))).flatMap onats)) := by
      apply Stepped.mapIn_runs
      unfold UM
      apply Stepped.mapIn_runs
      rw [hw, decodeShape_enc]
      exact hrun
    have hN := hslp ev p (redShape p) (progU c1 x0 (sdata (redShape p))) hsdata hleaf
    have hB1' := Stepped.bind_runs hM hN
    obtain ⟨E, hE, hZval⟩ := ERuns_value c1 hc1 x0 ev p hredS hsdata
    have hPost := ERuns_post ev b hb p hs E hE
      ((orun (eEnv ev p) (progU c1 x0 (sdata (redShape p)))).getLastD 0).val
      (by rw [hZval, Nat.mod_mod])
    have hB2 := Stepped.bind_runs hB1' (Stepped.ofFun_runs ePost _)
    have hB3 := Stepped.branch_runs_inr (M₁ := Stepped.ofFun (id : List ℕ → List ℕ)) hs hB2
    rw [hPost] at hB3
    have hPZ := ERuns_ePost_size b hb p hKf hFf hDf hDb hdn hdd hB1 hsdF hRdl hRd
      ((orun (eEnv ev p) (progU c1 x0 (sdata (redShape p)))).getLastD 0).val
    have hlt : ((orun (eEnv ev p) (progU c1 x0 (sdata (redShape p)))).getLastD 0).val < 2 ^ p.N := by
      rw [hZval]
      exact Nat.mod_lt _ (by positivity)
    have hZsz : size ((orun (eEnv ev p) (progU c1 x0 (sdata (redShape p)))).getLastD 0).val
        ≤ Y ^ 2003 + 1 := by
      have h1 := Nat.size_le.2 hlt
      rw [size_nat]
      have h2 : p.N ≤ Y ^ 2003 := hNb'
      omega
    have hSzZ : size (ePost (p, ((orun (eEnv ev p) (progU c1 x0 (sdata (redShape p)))).getLastD 0).val))
        ≤ Y ^ 2003 := ERuns_poly_bound Y (size b) 2000 _ hYB hY2 hPZ
    have hpz : size (p, ((orun (eEnv ev p) (progU c1 x0 (sdata (redShape p)))).getLastD 0).val)
        = size p + size ((orun (eEnv ev p) (progU c1 x0 (sdata (redShape p)))).getLastD 0).val :=
      rfl
    have hsp'' : size p ≤ Y ^ (2005 * e' + 2010) :=
      hsp'.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hNb'' : p.N ≤ Y ^ (2005 * e' + 2010) :=
      hNb'.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hlo' : (encNats ((progU c1 x0 (sdata (redShape p))).flatMap onats)).length
        ≤ Y ^ (2005 * e' + 2010) := by
      calc (encNats ((progU c1 x0 (sdata (redShape p))).flatMap onats)).length ≤ 2 * Sz₁ := hlo
        _ ≤ Y * Sz₁ := Nat.mul_le_mul_right _ hY2
        _ ≤ Y * Y ^ (2005 * e') := Nat.mul_le_mul_left _ hS1
        _ = Y ^ (2005 * e' + 1) := by rw [pow_succ']
        _ ≤ Y ^ (2005 * e' + 2010) := Nat.pow_le_pow_right (by omega) (by omega)
    have hlP' : (progU c1 x0 (sdata (redShape p))).length ≤ Y ^ (2005 * e' + 2010) :=
      (hlP.trans hTY).trans (Nat.le_self_pow (by omega) Y)
    have hpZ := ERuns_ssl_bound Y a (2005 * e' + 2010) (size p)
      (encNats ((progU c1 x0 (sdata (redShape p))).flatMap onats)).length
      (progU c1 x0 (sdata (redShape p))).length p.N hY2 hsp'' hlo' hlP' hNb''
    rw [← hJ] at hpZ
    -- monotonicity into `Y ^ J`
    have hYJ1 : Y ≤ Y ^ J := Nat.le_self_pow (by omega) Y
    have hYJ2 : Y ^ (2005 * e') ≤ Y ^ J := Nat.pow_le_pow_right (by omega) (by omega)
    have hYJ3 : Y ^ 2003 ≤ Y ^ J := Nat.pow_le_pow_right (by omega) (by omega)
    have hbig : 40 * Y ^ J ≤ Y ^ (J + 6) := by
      have h64 : 2 ^ 6 ≤ Y ^ 6 := Nat.pow_le_pow_left hY2 6
      rw [pow_add]
      calc 40 * Y ^ J ≤ Y ^ J * 64 := by omega
        _ ≤ Y ^ J * Y ^ 6 := Nat.mul_le_mul_left _ (by norm_num at h64; exact h64)
    have hJ1 : 1 ≤ Y ^ J := Nat.one_le_pow _ _ (by omega)
    have hlPJ : (progU c1 x0 (sdata (redShape p))).length ≤ Y ^ J := (hlP.trans hTY).trans hYJ1
    have hspJ : size p ≤ Y ^ J := hsp'.trans hYJ3
    have hS1J : Sz₁ ≤ Y ^ J := hS1.trans hYJ2
    have hSzZJ : size (ePost (p, ((orun (eEnv ev p) (progU c1 x0 (sdata (redShape p)))).getLastD 0).val))
        ≤ Y ^ J := hSzZ.trans hYJ3
    have hZszJ : size ((orun (eEnv ev p) (progU c1 x0 (sdata (redShape p)))).getLastD 0).val
        ≤ Y ^ J + 1 := by
      have := hZsz
      omega
    have ht1J : t₁ ≤ Y ^ J := ht1.trans hYJ2
    have hgfsz : size (gf ev b) ≤ Y ^ J := by
      rw [← hPost]
      exact hSzZJ
    refine ⟨Y ^ (J + 6), Y ^ (J + 6), le_rfl, le_rfl, ?_⟩
    unfold engM
    refine Stepped.Runs.mono hB3 ?_ ?_
    · omega
    · omega

end RingCSP.Cont
