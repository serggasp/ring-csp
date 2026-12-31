module

public import RingCSP.Sparse2.TPDefs

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecCont RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree RingCSP.Cont RingCSP.Cont.Pack

/-! Helpers. Sizes: `size n = n.size + 1`, lists `(∑ (size x + 1)) + 1`. -/

theorem TFamSize_lt_size (x : ℕ) : x < 2 ^ size x := by
  rw [size_nat]
  exact lt_of_lt_of_le (Nat.lt_size_self x) (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem TFamSize_size_le_of_lt (x k : ℕ) (h : x < 2 ^ k) : size x ≤ k + 1 := by
  rw [size_nat]
  have := Nat.size_le.2 h
  omega

theorem TFamSize_nat_le (n : ℕ) : size n ≤ n + 1 :=
  TFamSize_size_le_of_lt n n Nat.lt_two_pow_self

theorem TFamSize_list_le {α : Type} [HasSize α] (l : List α) (s : ℕ)
    (h : ∀ x ∈ l, size x ≤ s) : size l ≤ l.length * (s + 1) + 1 := by
  rw [size_list]
  have h1 := List.sum_le_length_nsmul (l.map fun x => size x + 1) (s + 1) (by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    have := h x hx
    omega)
  simp only [List.length_map, smul_eq_mul] at h1
  omega

theorem TFamSize_len_le {α : Type} [HasSize α] (l : List α) (h : ∀ x ∈ l, 1 ≤ size x) :
    l.length + 1 ≤ size l := by
  induction l with
  | nil => simp [size_list]
  | cons x xs ih =>
    have hx := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    simp only [size_list, List.map_cons, List.sum_cons, List.length_cons] at this ⊢
    omega

theorem TFamSize_mem_le {α : Type} [HasSize α] (l : List α) (x : α) (hx : x ∈ l) :
    size x ≤ size l := by
  rw [size_list]
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun y => size y + 1) hx)
  omega

theorem TFamSize_zip {α : Type} : ∀ (l : List α) (k : ℕ) (p : α × ℕ),
    p ∈ l.zipIdx k → p.1 ∈ l ∧ k ≤ p.2 ∧ p.2 < k + l.length
  | [], _, p, h => by simp at h
  | a :: l, k, p, h => by
    rw [List.zipIdx_cons, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · obtain ⟨h1, h2, h3⟩ := TFamSize_zip l (k + 1) p h
      refine ⟨List.mem_cons_of_mem _ h1, by omega, ?_⟩
      simp only [List.length_cons]
      omega

/-! The chains of one element. -/

theorem TFamSize_chain {b : ℕ} : ∀ os : List ℕ, (∀ o ∈ os, o ≤ b) →
    (chainCons b os).length = os.length ∧
    ∀ c ∈ chainCons b os, c.1.length ≤ 3 ∧ (c.2 = PKind.first ∨ c.2 = PKind.chain) ∧
      ∀ x ∈ c.1, x ≤ b + os.length
  | [], _ => by simp [chainCons]
  | o :: os, h => by
    have ho : o ≤ b := h o (by simp)
    have hos : ∀ o' ∈ os, o' ≤ b := fun o' hm => h o' (by simp [hm])
    refine ⟨?_, ?_⟩
    · simp [chainCons, List.length_zipIdx]
    · intro c hc
      simp only [chainCons, List.mem_cons, List.mem_map] at hc
      rcases hc with rfl | ⟨p, hp, rfl⟩
      · refine ⟨by simp, Or.inl rfl, ?_⟩
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · simp only [List.length_cons]; omega
        · simp only [List.length_cons]; omega
      · obtain ⟨h1, h2, h3⟩ := TFamSize_zip os 1 p hp
        refine ⟨by simp, Or.inr rfl, ?_⟩
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        simp only [List.length_cons]
        rcases hx with rfl | rfl | rfl
        · omega
        · have := hos _ h1; omega
        · omega

/-! The element chains of a list of elements. -/

theorem TFamSize_occ_lt (sets : List (List ℕ)) (F : List ℕ) (v o : ℕ)
    (h : o ∈ occOfL sets F v) : o < F.length := by
  unfold occOfL at h
  simp only [List.mem_filter, List.mem_range] at h
  exact h.1

theorem TFamSize_occ_len_le (sets : List (List ℕ)) (F : List ℕ) (v : ℕ) :
    (occOfL sets F v).length ≤ F.length := by
  unfold occOfL
  exact le_trans (List.length_filter_le _ _) (by simp)

theorem TFamSize_elem (sets : List (List ℕ)) (F : List ℕ) : ∀ (vs : List ℕ) (base : ℕ),
    F.length ≤ base →
    (elemConsL sets F base vs).length = (vs.map fun v => (occOfL sets F v).length).sum ∧
    ∀ c ∈ elemConsL sets F base vs, c.1.length ≤ 3 ∧ (c.2 = PKind.first ∨ c.2 = PKind.chain) ∧
      ∀ x ∈ c.1, x ≤ base + (vs.map fun v => (occOfL sets F v).length).sum
  | [], base, _ => by simp [elemConsL]
  | v :: vs, base, hb => by
    have hocc : ∀ o ∈ occOfL sets F v, o ≤ base := fun o ho =>
      le_trans (le_of_lt (TFamSize_occ_lt sets F v o ho)) hb
    have hch := TFamSize_chain (occOfL sets F v) hocc
    have hrest := TFamSize_elem sets F vs (base + (occOfL sets F v).length) (by omega)
    constructor
    · simp only [elemConsL, List.length_append, List.map_cons, List.sum_cons]
      rw [hch.1, hrest.1]
    · intro c hc
      simp only [elemConsL, List.mem_append] at hc
      rcases hc with hc | hc
      · obtain ⟨h1, h2, h3⟩ := hch.2 c hc
        refine ⟨h1, h2, ?_⟩
        intro x hx
        have := h3 x hx
        simp only [List.map_cons, List.sum_cons]
        omega
      · obtain ⟨h1, h2, h3⟩ := hrest.2 c hc
        refine ⟨h1, h2, ?_⟩
        intro x hx
        have := h3 x hx
        simp only [List.map_cons, List.sum_cons]
        omega

/-- The constraint list of the packing CSP of a family. -/
theorem TFamSize_cons (sets : List (List ℕ)) (w : List ℕ) (B : ℕ) (F : List ℕ) :
    (pkCspL sets w B F).cons.length = (pkCspL sets w B F).nv ∧
    ∀ c ∈ (pkCspL sets w B F).cons, c.1.length ≤ 3 ∧ (∀ x ∈ c.1, x ≤ (pkCspL sets w B F).nv) ∧
      (∀ a, c.2 = PKind.wt a → ∃ j, a = w.getD j 0 + B) := by
  have he := TFamSize_elem sets F (elemsOfL sets F) F.length le_rfl
  have hnv : (pkCspL sets w B F).nv = F.length +
      ((elemsOfL sets F).map fun v => (occOfL sets F v).length).sum := rfl
  have hcons : (pkCspL sets w B F).cons = ((List.range F.length).map fun i =>
      ([i], PKind.wt (w.getD (F.getD i 0) 0 + B))) ++ elemConsL sets F F.length (elemsOfL sets F) :=
    rfl
  rw [hnv, hcons]
  refine ⟨?_, ?_⟩
  · rw [List.length_append, he.1]
    simp
  · intro c hc
    rw [List.mem_append] at hc
    rcases hc with hc | hc
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
      have hi' := List.mem_range.1 hi
      refine ⟨by simp, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_singleton] at hx
        subst hx
        omega
      · intro a ha
        simp only [PKind.wt.injEq] at ha
        exact ⟨F.getD i 0, ha.symm⟩
    · obtain ⟨h1, h2, h3⟩ := he.2 c hc
      refine ⟨h1, fun x hx => h3 x hx, ?_⟩
      intro a ha
      rcases h2 with h2 | h2 <;> rw [h2] at ha <;> cases ha

theorem TFamSize_elems_len (sets : List (List ℕ)) (F : List ℕ) (d : ℕ)
    (hd : ∀ A ∈ sets, A.length ≤ d) : (elemsOfL sets F).length ≤ F.length * d := by
  have hg : ∀ i, (sets.getD i []).length ≤ d := by
    intro i
    rcases lt_or_ge i sets.length with hi | hi
    · rw [List.getD_eq_getElem _ _ hi]
      exact hd _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ hi]
      simp
  unfold elemsOfL sortN
  rw [List.length_mergeSort]
  refine le_trans ((List.dedup_sublist _).length_le) ?_
  rw [List.length_flatMap]
  have := List.sum_le_length_nsmul (F.map fun i => (sets.getD i []).length) d (by
    intro y hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    exact hg i)
  simp only [List.length_map, smul_eq_mul] at this ⊢
  exact this

theorem TFamSize_nv_le (sets : List (List ℕ)) (w : List ℕ) (B : ℕ) (F : List ℕ) (d : ℕ)
    (hd : ∀ A ∈ sets, A.length ≤ d) :
    (pkCspL sets w B F).nv ≤ F.length + F.length * d * F.length := by
  have h1 := List.sum_le_length_nsmul ((elemsOfL sets F).map fun v => (occOfL sets F v).length)
    F.length (by
      intro y hy
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hy
      exact TFamSize_occ_len_le sets F v)
  simp only [List.length_map, smul_eq_mul] at h1
  have h2 := TFamSize_elems_len sets F d hd
  have h3 : (elemsOfL sets F).length * F.length ≤ F.length * d * F.length :=
    Nat.mul_le_mul_right _ h2
  have h4 : (pkCspL sets w B F).nv = F.length + ((elemsOfL sets F).map fun v =>
      (occOfL sets F v).length).sum := rfl
  rw [h4]
  have := le_trans h1 h3
  omega

theorem TFamSize_kind_nonwt (κ : PKind) (bs : List ℕ) (hκ : ∀ a, κ ≠ PKind.wt a) :
    optCode (kindEv κ bs) ≤ 1 := by
  cases κ with
  | wt a => exact absurd rfl (hκ a)
  | first =>
    rcases bs with _ | ⟨y, _ | ⟨z, _ | ⟨u, bs⟩⟩⟩ <;> simp only [kindEv, optCode] <;>
      (try split_ifs) <;> (try split) <;> simp_all
  | chain =>
    rcases bs with _ | ⟨y, _ | ⟨z, _ | ⟨u, _ | ⟨t, bs⟩⟩⟩⟩ <;> simp only [kindEv, optCode] <;>
      (try split_ifs) <;> (try split) <;> simp_all

theorem TFamSize_kind_lt (κ : PKind) (r K : ℕ) (hκ : ∀ a, κ = PKind.wt a → a < 2 ^ (K + 1)) :
    ∀ x ∈ kindTab κ r, x < 2 ^ (K + 2) := by
  intro x hx
  unfold kindTab at hx
  obtain ⟨idx, -, rfl⟩ := List.mem_map.1 hx
  have hbits : ∀ y ∈ bitsOf r idx, y ≤ 1 := by
    intro y hy
    unfold bitsOf at hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    have := Nat.mod_lt (idx / 2 ^ i) (by norm_num : 2 > 0)
    omega
  have h2K : 2 ^ (K + 2) = 2 * 2 ^ (K + 1) := by ring
  generalize bitsOf r idx = bs at hbits ⊢
  by_cases hw : ∃ a, κ = PKind.wt a
  · obtain ⟨a, rfl⟩ := hw
    have ha := hκ a rfl
    rcases bs with _ | ⟨y, _ | ⟨z, bs⟩⟩
    · simp [kindEv, optCode]
    · have hy : y ≤ 1 := hbits y (by simp)
      have hya : y * a ≤ a := by
        calc y * a ≤ 1 * a := Nat.mul_le_mul_right _ hy
          _ = a := one_mul a
      simp only [kindEv, optCode]
      omega
    · simp [kindEv, optCode]
  · push Not at hw
    have h1 := TFamSize_kind_nonwt κ bs hw
    have h2 : 2 ≤ 2 ^ (K + 2) := by
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 1 ≤ K + 2 by omega)
      simpa using this
    omega

theorem TFamSize_T_len (C : PCsp) (hr : ∀ c ∈ C.cons, c.1.length ≤ 3) :
    ((C.cons.map fun c => (kindTab c.2 c.1.length).length :: kindTab c.2 c.1.length).flatten).length
      ≤ 9 * C.cons.length := by
  rw [List.length_flatten]
  have := List.sum_le_length_nsmul
    (((C.cons.map fun c => (kindTab c.2 c.1.length).length :: kindTab c.2 c.1.length)).map
      List.length) 9 (by
      intro y hy
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hy
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hl
      have h3 := hr c hc
      have h8 : 2 ^ c.1.length ≤ 8 := by
        calc 2 ^ c.1.length ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) h3
          _ = 8 := by norm_num
      simp only [List.length_cons, kindTab, List.length_map, List.length_range]
      omega)
  simp only [List.length_map, smul_eq_mul] at this
  exact le_trans this (le_of_eq (mul_comm _ _))

theorem TFamSize_T_lt (C : PCsp) (K : ℕ) (hK2 : 2 ≤ K)
    (hK : ∀ c ∈ C.cons, c.1.length ≤ 3 ∧ ∀ a, c.2 = PKind.wt a → a < 2 ^ (K + 1)) :
    ∀ x ∈ (C.cons.map fun c => (kindTab c.2 c.1.length).length :: kindTab c.2 c.1.length).flatten,
      x < 2 ^ (K + 2) := by
  intro x hx
  obtain ⟨l, hl, hxl⟩ := List.mem_flatten.1 hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hl
  obtain ⟨hr, hwc⟩ := hK c hc
  rcases List.mem_cons.1 hxl with rfl | hxl
  · simp only [kindTab, List.length_map, List.length_range]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  · exact TFamSize_kind_lt c.2 c.1.length K hwc x hxl

theorem TFamSize_le (d : ℕ) : ∃ C : ℕ, ∀ (I : PI) (j : ℕ) (F : List ℕ),
    (∀ A ∈ piSets I, A.length ≤ d) →
    size (tpFamB I j F) ≤ C * (size I + size F + size j + 2) ^ C := by
  refine ⟨3 * (d + 1) ^ 2 + 57 * (d + 1) + 4, fun I j F hd => ?_⟩
  have hI : size (piWt I) ≤ size I := by
    unfold piWt
    simp only [size_prod]
    omega
  have hsz_w : ∀ x ∈ piWt I, size x ≤ size I := fun x hx =>
    le_trans (TFamSize_mem_le _ x hx) hI
  have hw : ∀ i, (piWt I).getD i 0 < 2 ^ size I := by
    intro i
    rcases lt_or_ge i (piWt I).length with hi | hi
    · have hm : (piWt I).getD i 0 ∈ piWt I := by
        rw [List.getD_eq_getElem _ _ hi]
        exact List.getElem_mem hi
      exact lt_of_lt_of_le (TFamSize_lt_size _) (Nat.pow_le_pow_right (by norm_num) (hsz_w _ hm))
    · rw [List.getD_eq_default _ _ hi]
      positivity
  have hL : F.length + 1 ≤ size F :=
    TFamSize_len_le F (fun x _ => by simp [size_nat])
  have hLpow : F.length + 1 ≤ 2 ^ size F := le_trans hL (le_of_lt Nat.lt_two_pow_self)
  have hwt : wtL (piWt I) F ≤ F.length * 2 ^ size I := by
    have := List.sum_le_length_nsmul (F.map fun i => (piWt I).getD i 0) (2 ^ size I) (by
      intro y hy
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
      exact le_of_lt (hw i))
    simp only [List.length_map, smul_eq_mul] at this
    unfold wtL
    exact this
  have hB : bigBL (piWt I) F < 2 ^ (size F + size I + 1) := by
    unfold bigBL
    have h1 : (F.length + 1) * 2 ^ size I ≤ 2 ^ size F * 2 ^ size I :=
      Nat.mul_le_mul_right _ hLpow
    have h2 : 1 ≤ 2 ^ size I := Nat.one_le_two_pow
    have h3 : 2 ^ (size F + size I + 1) = 2 * (2 ^ size F * 2 ^ size I) := by ring
    have h4 : 0 < 2 ^ size F * 2 ^ size I := by positivity
    rw [h3]
    nlinarith [hwt, h1, h2, h4]
  obtain ⟨K, hKdef⟩ : ∃ K, K = size I + size F + 2 := ⟨_, rfl⟩
  have hK2 : 2 ≤ K := by omega
  have hKle : K ≤ size I + size F + size j + 2 := by omega
  have hLK : F.length ≤ K := by omega
  have hwK : ∀ i, (piWt I).getD i 0 < 2 ^ K := fun i =>
    lt_of_lt_of_le (hw i) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hBK : bigBL (piWt I) F < 2 ^ K :=
    lt_of_lt_of_le hB (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hwa : ∀ i, (piWt I).getD i 0 + bigBL (piWt I) F < 2 ^ (K + 1) := by
    intro i
    have e : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
    have := hwK i
    omega
  obtain ⟨hlen, hcons⟩ := TFamSize_cons (piSets I) (piWt I) (bigBL (piWt I) F) F
  have hnv := TFamSize_nv_le (piSets I) (piWt I) (bigBL (piWt I) F) F d hd
  rw [show tpFamB I j F = toBCspU (pkCspL (piSets I) (piWt I) (bigBL (piWt I) F) F) [] from by
    simp [tpFamB, famBCsp]]
  unfold toBCspU
  rw [size_prod, size_prod, size_prod]
  dsimp only
  have hnil : size (([] : List Unit)) = 1 := by simp [size_list]
  rw [hnil]
  set C := pkCspL (piSets I) (piWt I) (bigBL (piWt I) F) F with hC
  have hnvK : C.nv ≤ (d + 1) * K ^ 2 := by
    have h1 : F.length * d * F.length ≤ d * K * K := by
      have := Nat.mul_le_mul (Nat.mul_le_mul_right d hLK) hLK
      nlinarith
    nlinarith
  have hTlt := TFamSize_T_lt C K hK2 (fun c hc => ⟨(hcons c hc).1, fun a ha => by
    obtain ⟨i, hi⟩ := (hcons c hc).2.2 a ha
    rw [hi]
    exact hwa i⟩)
  have hTlen := TFamSize_T_len C (fun c hc => (hcons c hc).1)
  rw [hlen] at hTlen
  have hTsz := TFamSize_list_le
    ((C.cons.map fun c => (kindTab c.2 c.1.length).length :: kindTab c.2 c.1.length).flatten)
    (K + 2 + 1) (fun x hx => TFamSize_size_le_of_lt x (K + 2) (hTlt x hx))
  have hRsz := TFamSize_list_le (List.replicate C.nv 2) 3 (fun x hx => by
    rw [List.mem_replicate] at hx
    rw [hx.2]
    exact (TFamSize_nat_le 2).trans (by norm_num))
  rw [List.length_replicate] at hRsz
  have hSsz : size (C.cons.map Prod.fst) ≤ C.nv * (3 * (C.nv + 2) + 1 + 1) + 1 := by
    have h := TFamSize_list_le (C.cons.map Prod.fst) (3 * (C.nv + 2) + 1) (by
      intro y hy
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
      have h1 := TFamSize_list_le c.1 (C.nv + 1) (fun x hx =>
        (TFamSize_nat_le x).trans (by have := (hcons c hc).2.1 x hx; omega))
      have h2 : c.1.length * (C.nv + 1 + 1) ≤ 3 * (C.nv + 2) := by
        calc c.1.length * (C.nv + 1 + 1) ≤ 3 * (C.nv + 1 + 1) :=
              Nat.mul_le_mul_right _ (hcons c hc).1
          _ = 3 * (C.nv + 2) := by ring
      omega)
    rw [List.length_map, hlen] at h
    exact h
  have hT' : (C.cons.map fun c => (kindTab c.2 c.1.length).length :: kindTab c.2 c.1.length).flatten.length * (K + 2 + 1 + 1) ≤ 9 * C.nv * (K + 2 + 1 + 1) :=
    Nat.mul_le_mul_right _ hTlen
  have hfin : size ((C.cons.map fun c => (kindTab c.2 c.1.length).length :: kindTab c.2 c.1.length).flatten)
      + (size (List.replicate C.nv 2) + (size (C.cons.map Prod.fst) + 1))
      ≤ (3 * (d + 1) ^ 2 + 57 * (d + 1) + 4) * K ^ 4 := by
    have hnK : C.nv * K ≤ (d + 1) * K ^ 2 * K := Nat.mul_le_mul_right K hnvK
    have hnn : C.nv * C.nv ≤ (d + 1) * K ^ 2 * ((d + 1) * K ^ 2) := Nat.mul_le_mul hnvK hnvK
    have hK3 : K ^ 3 ≤ K ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hK2' : K ^ 2 ≤ K ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hK1 : 1 ≤ K ^ 4 := Nat.one_le_pow _ _ (by omega)
    have hm1 : (d + 1) * K ^ 3 ≤ (d + 1) * K ^ 4 := Nat.mul_le_mul_left _ hK3
    have hm2 : (d + 1) * K ^ 2 ≤ (d + 1) * K ^ 4 := Nat.mul_le_mul_left _ hK2'
    nlinarith
  have hpow : K ^ 4 ≤ (size I + size F + size j + 2) ^ (3 * (d + 1) ^ 2 + 57 * (d + 1) + 4) :=
    le_trans (Nat.pow_le_pow_left hKle 4)
      (Nat.pow_le_pow_right (by omega) (by nlinarith))
  exact le_trans hfin (Nat.mul_le_mul_left _ hpow)

end RingCSP.Sparse2
