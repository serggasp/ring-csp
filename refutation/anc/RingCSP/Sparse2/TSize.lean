module

public import RingCSP.Sparse2.TPDefs
public import RingCSP.Cont.PCover

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecCont RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree RingCSP.Cont RingCSP.Cont.Pack

/-! ### Decoding: the numbers of a word -/

theorem TSize_bits_lt : ∀ bs : List Bool, bs.foldr Nat.bit 0 < 2 ^ bs.length
  | [] => by simp
  | b :: bs => by
    have ih := TSize_bits_lt bs
    cases b <;> simp [Nat.bit, pow_succ] <;> omega

theorem TSize_dec_inv (w : List Bool) : ∀ (st : List (List Bool) × List Bool × Bool) (M : ℕ),
    (∀ bs ∈ st.1, bs.length ≤ M) → st.2.1.length ≤ M →
    (∀ bs ∈ (w.foldl RingCSP.Group3.decStep st).1, bs.length ≤ M + w.length) ∧
      (w.foldl RingCSP.Group3.decStep st).1.length ≤ st.1.length + w.length := by
  induction w with
  | nil =>
    intro st M h1 _
    exact ⟨fun bs hb => by simpa using h1 bs hb, by simp⟩
  | cons b w ih =>
    intro st M h1 h2
    rw [List.foldl_cons]
    have hstep : (∀ bs ∈ (RingCSP.Group3.decStep st b).1, bs.length ≤ M + 1) ∧
        (RingCSP.Group3.decStep st b).2.1.length ≤ M + 1 ∧
        (RingCSP.Group3.decStep st b).1.length ≤ st.1.length + 1 := by
      unfold RingCSP.Group3.decStep
      split_ifs with hA hB
      · exact ⟨fun bs hb => by have := h1 bs hb; omega,
          by simp only [List.length_append, List.length_singleton]; omega, by simp⟩
      · exact ⟨fun bs hb => by have := h1 bs hb; omega, by simp only; omega, by simp⟩
      · refine ⟨fun bs hb => ?_, by simp, by simp⟩
        rcases List.mem_append.1 hb with hb | hb
        · have := h1 bs hb; omega
        · rw [List.mem_singleton] at hb
          subst hb
          omega
    obtain ⟨hs1, hs2, hs3⟩ := hstep
    obtain ⟨A, B⟩ := ih _ (M + 1) hs1 hs2
    refine ⟨fun bs hb => ?_, ?_⟩
    · have := A bs hb
      simp only [List.length_cons] at this ⊢
      omega
    · have := B
      simp only [List.length_cons] at this ⊢
      omega

theorem TSize_dec_len (w : List Bool) : (RingCSP.Group3.decNats w).length ≤ w.length := by
  have h := (TSize_dec_inv w ([], [], false) 0 (by simp) (by simp)).2
  simpa [RingCSP.Group3.decNats] using h

theorem TSize_dec_lt (w : List Bool) (e : ℕ) (he : e ∈ RingCSP.Group3.decNats w) :
    e < 2 ^ w.length := by
  unfold RingCSP.Group3.decNats at he
  obtain ⟨bs, hbs, rfl⟩ := List.mem_map.1 he
  have h := (TSize_dec_inv w ([], [], false) 0 (by simp) (by simp)).1 bs hbs
  exact lt_of_lt_of_le (TSize_bits_lt bs)
    (Nat.pow_le_pow_right (by norm_num) (by simpa using h))

/-! ### Size of values and lists -/

theorem TSize_size_lt (n K : ℕ) (h : n < 2 ^ K) : size n ≤ K + 1 := by
  show n.size + 1 ≤ K + 1
  have := Nat.size_le.2 h
  omega

theorem TSize_size_le (n B : ℕ) (h : n ≤ B) : size n ≤ B + 1 := by
  show n.size + 1 ≤ B + 1
  have := Nat.size_le.2 (Nat.lt_two_pow_self (n := n))
  omega

theorem TSize_sum_le {α : Type} [HasSize α] (s : ℕ) : ∀ l : List α,
    (∀ x ∈ l, size x ≤ s) → (l.map fun x => size x + 1).sum ≤ l.length * (s + 1)
  | [], _ => by simp
  | a :: l, h => by
    have ha := h a (by simp)
    have hl := TSize_sum_le s l (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have e : (l.length + 1) * (s + 1) = l.length * (s + 1) + (s + 1) := by ring
    linarith

theorem TSize_list_size {α : Type} [HasSize α] (l : List α) (K s : ℕ) (hl : l.length ≤ K)
    (h : ∀ x ∈ l, size x ≤ s) : size l ≤ K * (s + 1) + 1 := by
  rw [Groundwork.size_list]
  have h1 := TSize_sum_le s l h
  have h2 : l.length * (s + 1) ≤ K * (s + 1) := Nat.mul_le_mul_right _ hl
  linarith

theorem TSize_foldr_max (l : List ℕ) (B : ℕ) (h : ∀ x ∈ l, x ≤ B) : l.foldr max 0 ≤ B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons]
    exact max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

/-! ### Parsing: groups and the remainder -/

theorem TSize_parseGroup (r : List ℕ) :
    (RingCSP.Cont.parseGroup r).1.length ≤ r.length ∧
    (∀ e ∈ (RingCSP.Cont.parseGroup r).1, e ∈ r) ∧
    (RingCSP.Cont.parseGroup r).2.length ≤ r.length ∧
    (∀ e ∈ (RingCSP.Cont.parseGroup r).2, e ∈ r) := by
  unfold RingCSP.Cont.parseGroup
  refine ⟨?_, fun e he => ?_, ?_, fun e he => ?_⟩
  · simp only [List.length_take, List.length_drop]; omega
  · exact List.mem_of_mem_drop (List.mem_of_mem_take he)
  · simp only [List.length_drop]; omega
  · exact List.mem_of_mem_drop (List.mem_of_mem_drop he)

/-- A state of the group parser: the groups so far and the remainder, with bounded length and
all entries in `L`. -/
def TSize_good (L : List ℕ) (K : ℕ) (st : List (List ℕ) × List ℕ) : Prop :=
  st.1.length ≤ K ∧ (∀ G ∈ st.1, G.length ≤ K ∧ ∀ e ∈ G, e ∈ L) ∧
    st.2.length ≤ K ∧ ∀ e ∈ st.2, e ∈ L

/-- One step of `loopIO parseGroup`. -/
def TSize_lstep (st : List (List ℕ) × List ℕ) (_ : Unit) : List (List ℕ) × List ℕ :=
  (st.1 ++ [(RingCSP.Cont.parseGroup st.2).1], (RingCSP.Cont.parseGroup st.2).2)

theorem TSize_loopIO_eq (m : ℕ) (r : List ℕ) :
    RingCSP.Cont.loopIO RingCSP.Cont.parseGroup m r =
      (List.replicate (min m r.length) ()).foldl TSize_lstep ([], r) := rfl

theorem TSize_loop_good (L : List ℕ) (K : ℕ) : ∀ (c : ℕ) (st : List (List ℕ) × List ℕ),
    TSize_good L K st → st.1.length + c ≤ K →
    TSize_good L K ((List.replicate c ()).foldl TSize_lstep st)
  | 0, st, h, _ => by simpa using h
  | c + 1, st, h, hc => by
    rw [List.replicate_succ, List.foldl_cons]
    apply TSize_loop_good L K c
    · obtain ⟨h1, h2, h3, h4⟩ := h
      have hp := TSize_parseGroup st.2
      obtain ⟨p1, p2, p3, p4⟩ := hp
      unfold TSize_lstep
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]; omega
      · intro G hG
        rcases List.mem_append.1 hG with hG | hG
        · exact h2 G hG
        · rw [List.mem_singleton] at hG
          subst hG
          exact ⟨le_trans p1 h3, fun e he => h4 e (p2 e he)⟩
      · exact p3.trans h3
      · exact fun e he => h4 e (p4 e he)
    · unfold TSize_lstep
      simp only [List.length_append, List.length_singleton]; omega

theorem TSize_loopIO_good (L : List ℕ) (K m : ℕ) (r : List ℕ) (hr : r.length ≤ K)
    (hL : ∀ e ∈ r, e ∈ L) : TSize_good L K (RingCSP.Cont.loopIO RingCSP.Cont.parseGroup m r) := by
  rw [TSize_loopIO_eq]
  apply TSize_loop_good L K _ ([], r)
  · exact ⟨by simp, by simp, hr, hL⟩
  · simp only [List.length_nil, zero_add]
    exact le_trans (Nat.min_le_right _ _) hr

theorem TSize_headD (M : List ℕ) (s : ℕ) (hs : 1 ≤ s) (h : ∀ e ∈ M, size e ≤ s) :
    size (M.headD 0) ≤ s := by
  cases M with
  | nil => exact le_trans (TSize_size_le 0 0 le_rfl) (by simpa using hs)
  | cons a M => exact h a (by simp)

theorem TSize_headD_lt (M : List ℕ) (B : ℕ) (hB : 0 < B) (h : ∀ e ∈ M, e < B) :
    M.headD 0 < B := by
  cases M with
  | nil => exact hB
  | cons a M => exact h a (by simp)

theorem TSize_getD_lt (l : List ℕ) (i B : ℕ) (hB : 0 < B) (h : ∀ e ∈ l, e < B) :
    l.getD i 0 < B := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => simpa using hB
  | some a =>
    simp only [Option.getD_some]
    exact h a (List.mem_of_getElem? hi)

/-! ### Compression, padding, and the instance -/

theorem TSize_compress_len (S : List (List ℕ)) : (RingCSP.Cont.Pack.compressSets S).length = S.length := by
  unfold RingCSP.Cont.Pack.compressSets
  simp

theorem TSize_compress_set_len (S : List (List ℕ)) (c2 : ℕ) (hA : ∀ A ∈ S, A.length ≤ c2) :
    ∀ A' ∈ RingCSP.Cont.Pack.compressSets S, A'.length ≤ c2 := by
  intro A' hA'
  unfold RingCSP.Cont.Pack.compressSets at hA'
  obtain ⟨A, hAS, rfl⟩ := List.mem_map.1 hA'
  have h1 := (List.dedup_sublist A).length_le
  unfold RingCSP.Cont.Pack.sortN
  rw [List.length_mergeSort, List.length_map]
  exact le_trans h1 (hA A hAS)

theorem TSize_elemsAll_len (S : List (List ℕ)) (c1 c2 : ℕ) (hS : S.length ≤ c1)
    (hA : ∀ A ∈ S, A.length ≤ c2) : (RingCSP.Cont.Pack.elemsAll S).length ≤ c1 * c2 := by
  unfold RingCSP.Cont.Pack.elemsAll RingCSP.Cont.Pack.sortN
  rw [List.length_mergeSort]
  have h1 : S.flatten.dedup.length ≤ S.flatten.length := (List.dedup_sublist _).length_le
  rw [List.length_flatten] at h1
  have h2 : (S.map List.length).sum ≤ (S.map List.length).length • c2 :=
    List.sum_le_length_nsmul _ _ (by
      intro x hx
      obtain ⟨A, hAS, rfl⟩ := List.mem_map.1 hx
      exact hA A hAS)
  rw [List.length_map, smul_eq_mul] at h2
  have h3 : S.length * c2 ≤ c1 * c2 := Nat.mul_le_mul_right _ hS
  linarith

theorem TSize_compress_val (S : List (List ℕ)) (c1 c2 : ℕ) (hS : S.length ≤ c1)
    (hA : ∀ A ∈ S, A.length ≤ c2) : ∀ A' ∈ RingCSP.Cont.Pack.compressSets S, ∀ e ∈ A', e ≤ c1 * c2 := by
  intro A' hA' e he
  unfold RingCSP.Cont.Pack.compressSets at hA'
  obtain ⟨A, _, rfl⟩ := List.mem_map.1 hA'
  unfold RingCSP.Cont.Pack.sortN at he
  rw [List.mem_mergeSort] at he
  obtain ⟨v, _, rfl⟩ := List.mem_map.1 he
  exact le_trans List.idxOf_le_length (TSize_elemsAll_len S c1 c2 hS hA)

theorem TSize_freshL_le (S : List (List ℕ)) (B : ℕ) (h : ∀ A ∈ S, ∀ e ∈ A, e ≤ B) :
    RingCSP.Cont.Pack.freshL S ≤ B + 1 := by
  unfold RingCSP.Cont.Pack.freshL
  have := TSize_foldr_max S.flatten B (fun x hx => by
    obtain ⟨A, hA, hx'⟩ := List.mem_flatten.1 hx
    exact h A hA x hx')
  omega

theorem TSize_getD_len (S : List (List ℕ)) (c2 : ℕ) (hA : ∀ A ∈ S, A.length ≤ c2) (i : ℕ) :
    (S.getD i []).length ≤ c2 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : S[i]? with
  | none => simp
  | some A => simpa using hA A (List.mem_of_getElem? h)

theorem TSize_getD_bd (S : List (List ℕ)) (B i : ℕ) (hA : ∀ A ∈ S, ∀ e ∈ A, e ≤ B) :
    ∀ e ∈ S.getD i [], e ≤ B := by
  intro e he
  rw [List.getD_eq_getElem?_getD] at he
  cases h : S[i]? with
  | none => simp [h] at he
  | some A =>
    simp only [h, Option.getD_some] at he
    exact hA A (List.mem_of_getElem? h) e he

theorem TSize_padL_bd (d c1 c2 : ℕ) (S : List (List ℕ)) (hS : S.length ≤ c1)
    (hA : ∀ A ∈ S, A.length ≤ c2) (hv : ∀ A ∈ S, ∀ e ∈ A, e ≤ c1 * c2) (i : ℕ)
    (hi : i < S.length) :
    (RingCSP.Cont.Pack.padL d S i).length ≤ c2 + d ∧
      ∀ e ∈ RingCSP.Cont.Pack.padL d S i, e ≤ c1 * c2 + 1 + d * c1 + d := by
  unfold RingCSP.Cont.Pack.padL
  refine ⟨?_, ?_⟩
  · simp only [List.length_append, List.length_map, List.length_range]
    have := TSize_getD_len S c2 hA i
    omega
  · intro e he
    rcases List.mem_append.1 he with he | he
    · have := TSize_getD_bd S (c1 * c2) i hv e he
      omega
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
      rw [List.mem_range] at ht
      have hf := TSize_freshL_le S (c1 * c2) hv
      have h1 : d * i ≤ d * c1 := Nat.mul_le_mul_left d (le_trans hi.le hS)
      omega

theorem TSize_inst (d : ℕ) (t : SCT) (c1 c2 : ℕ) (hS : t.2.2.1.length ≤ c1)
    (hA : ∀ A ∈ t.2.2.1, A.length ≤ c2) :
    size (tpInst d t) ≤ (c1 * c2 + d * c1 + d + 2 + 1) + (size t.2.1 +
      (c1 * ((c2 + d) * (c1 * c2 + d * c1 + d + 2 + 1 + 1) + 1 + 1) + 1 + size t.2.2.2)) := by
  have hcs := TSize_compress_len t.2.2.1
  have hN : RingCSP.Cont.Pack.pbound d (RingCSP.Cont.Pack.compressSets t.2.2.1) ≤
      c1 * c2 + d * c1 + d + 2 := by
    unfold RingCSP.Cont.Pack.pbound
    have h1 := TSize_freshL_le _ (c1 * c2) (TSize_compress_val t.2.2.1 c1 c2 hS hA)
    have h2 : (RingCSP.Cont.Pack.compressSets t.2.2.1).length ≤ c1 := by rw [hcs]; exact hS
    have h3 : d * (RingCSP.Cont.Pack.compressSets t.2.2.1).length ≤ d * c1 :=
      Nat.mul_le_mul_left d h2
    omega
  have hPlen : ((RingCSP.Cont.Pack.psetsL d (RingCSP.Cont.Pack.compressSets t.2.2.1)).map
      fun A => A.map (· + 1)).length ≤ c1 := by
    simp only [List.length_map, RingCSP.Cont.Pack.psetsL, List.length_range]
    rw [hcs]; exact hS
  have hP : size ((RingCSP.Cont.Pack.psetsL d (RingCSP.Cont.Pack.compressSets t.2.2.1)).map
      fun A => A.map (· + 1)) ≤ c1 * ((c2 + d) * (c1 * c2 + d * c1 + d + 2 + 1 + 1) + 1 + 1) + 1 := by
    apply TSize_list_size _ c1 _ hPlen
    intro A' hA'
    obtain ⟨A, hAP, rfl⟩ := List.mem_map.1 hA'
    unfold RingCSP.Cont.Pack.psetsL at hAP
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hAP
    rw [List.mem_range] at hi
    have hS1 : (RingCSP.Cont.Pack.compressSets t.2.2.1).length ≤ c1 := by rw [hcs]; exact hS
    obtain ⟨hl, hv⟩ := TSize_padL_bd d c1 c2 (RingCSP.Cont.Pack.compressSets t.2.2.1) hS1
      (TSize_compress_set_len t.2.2.1 c2 hA) (TSize_compress_val t.2.2.1 c1 c2 hS hA) i hi
    apply TSize_list_size _ (c2 + d) _ (by simpa using hl)
    intro e he
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
    exact TSize_size_le _ _ (by have := hv e0 he0; omega)
  have hNs := TSize_size_le _ _ hN
  unfold tpInst
  simp only [Groundwork.size_prod]
  linarith

theorem TSize_padLen (d m c1 : ℕ) (hm : m ≤ c1) :
    tpPadLen d m ≤ 5 * (d * c1) ^ 2 + 4 * (d * c1) + 1 := by
  unfold tpPadLen psPadLen psN
  have h1 : Nat.clog 2 ((d * m) ^ 2) ≤ (d * m) ^ 2 :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := (d * m) ^ 2)).le
  have h2 : d * m ≤ d * c1 := Nat.mul_le_mul_left d hm
  have h3 : (d * m) ^ 2 ≤ (d * c1) ^ 2 := Nat.pow_le_pow_left h2 2
  linarith

theorem TSize_N_le (d c1 c2 : ℕ) (t : SCT) (hS : t.2.2.1.length ≤ c1)
    (hA : ∀ A ∈ t.2.2.1, A.length ≤ c2) :
    RingCSP.Cont.Pack.pbound d (RingCSP.Cont.Pack.compressSets t.2.2.1) ≤
      c1 * c2 + d * c1 + d + 2 := by
  have hcs := TSize_compress_len t.2.2.1
  unfold RingCSP.Cont.Pack.pbound
  have h1 := TSize_freshL_le _ (c1 * c2) (TSize_compress_val t.2.2.1 c1 c2 hS hA)
  have h2 : (RingCSP.Cont.Pack.compressSets t.2.2.1).length ≤ c1 := by rw [hcs]; exact hS
  have h3 : d * (RingCSP.Cont.Pack.compressSets t.2.2.1).length ≤ d * c1 :=
    Nat.mul_le_mul_left d h2
  omega

theorem TSize_total (d : ℕ) (t : SCT) (c1 c2 : ℕ) (hS : t.2.2.1.length ≤ c1)
    (hA : ∀ A ∈ t.2.2.1, A.length ≤ c2) :
    size (t.1, tpInst d t) + piN (tpInst d t) + tpPadLen d (piSets (tpInst d t)).length ≤
      size t.1 + ((c1 * c2 + d * c1 + d + 2 + 1) + (size t.2.1 +
        (c1 * ((c2 + d) * (c1 * c2 + d * c1 + d + 2 + 1 + 1) + 1 + 1) + 1 + size t.2.2.2))) +
      (c1 * c2 + d * c1 + d + 2) + (5 * (d * c1) ^ 2 + 4 * (d * c1) + 1) := by
  have hi := TSize_inst d t c1 c2 hS hA
  have hN := TSize_N_le d c1 c2 t hS hA
  have hlen : (piSets (tpInst d t)).length = t.2.2.1.length := by
    unfold piSets tpInst
    simp [RingCSP.Cont.Pack.psetsL, TSize_compress_len]
  have hpl := TSize_padLen d (piSets (tpInst d t)).length c1 (by rw [hlen]; exact hS)
  have hpi : piN (tpInst d t) = RingCSP.Cont.Pack.pbound d (RingCSP.Cont.Pack.compressSets t.2.2.1) := rfl
  have hsz : size (t.1, tpInst d t) = size t.1 + size (tpInst d t) := Groundwork.size_prod _
  rw [hsz, hpi]
  linarith

theorem TSize_alg (R k' W' wsz c1 c2 d : ℕ) (hR : 1 ≤ R) (hk : k' ≤ R) (hW : W' ≤ R)
    (hws : wsz ≤ 3 * R ^ 2) (h1 : c1 ≤ R) (h2 : c2 ≤ R) (hd : d ≤ R)
    (hV : c1 * c2 + d * c1 + d + 2 ≤ 3 * R ^ 2) :
    k' + ((c1 * c2 + d * c1 + d + 2 + 1) + (W' + (c1 * ((c2 + d) * (c1 * c2 + d * c1 + d + 2 + 1 + 1) + 1 + 1) + 1 + wsz))) +
      (c1 * c2 + d * c1 + d + 2) + (5 * (d * c1) ^ 2 + 4 * (d * c1) + 1) ≤ 40 * R ^ 4 := by
  have hA1 : c2 + d ≤ 2 * R := by omega
  have hA2 : c1 * c2 + d * c1 + d + 2 + 1 + 1 ≤ 5 * R ^ 2 := by
    have : 1 ≤ R ^ 2 := Nat.one_le_pow _ _ hR
    omega
  have hA3 : (c2 + d) * (c1 * c2 + d * c1 + d + 2 + 1 + 1) ≤ 2 * R * (5 * R ^ 2) :=
    Nat.mul_le_mul hA1 hA2
  have hA4 : (c2 + d) * (c1 * c2 + d * c1 + d + 2 + 1 + 1) + 1 + 1 ≤ 12 * R ^ 3 := by
    have : 1 ≤ R ^ 3 := Nat.one_le_pow _ _ hR
    nlinarith
  have hA5 : c1 * ((c2 + d) * (c1 * c2 + d * c1 + d + 2 + 1 + 1) + 1 + 1) + 1 ≤ 13 * R ^ 4 := by
    have h := Nat.mul_le_mul h1 hA4
    have : 1 ≤ R ^ 4 := Nat.one_le_pow _ _ hR
    nlinarith
  have hdc : d * c1 ≤ R * R := Nat.mul_le_mul hd h1
  have hdc2 : (d * c1) ^ 2 ≤ R ^ 4 := by
    calc (d * c1) ^ 2 ≤ (R * R) ^ 2 := Nat.pow_le_pow_left hdc 2
      _ = R ^ 4 := by ring
  have hR2 : R ^ 2 ≤ R ^ 4 := Nat.pow_le_pow_right hR (by norm_num)
  have hR1 : R ≤ R ^ 4 := by
    calc R = R ^ 1 := (pow_one R).symm
      _ ≤ R ^ 4 := Nat.pow_le_pow_right hR (by norm_num)
  have hR0 : 1 ≤ R ^ 4 := Nat.one_le_pow _ _ hR
  have hRR : R * R = R ^ 2 := by ring
  nlinarith

theorem TSize_sc_facts (K : ℕ) (L : List ℕ) (hL : L.length ≤ K)
    (hLs : ∀ e ∈ L, size e ≤ K + 1) :
    size (RingCSP.Cont.parseSC L).1 ≤ K + 1 ∧ size (RingCSP.Cont.parseSC L).2.1 ≤ K + 1 ∧
      (RingCSP.Cont.parseSC L).2.2.1.length ≤ K ∧
      (∀ A ∈ (RingCSP.Cont.parseSC L).2.2.1, A.length ≤ K) ∧
      size (RingCSP.Cont.parseSC L).2.2.2 ≤ K * (K + 1 + 1) + 1 := by
  have hr : ((L.drop 3)).length ≤ K := by simp only [List.length_drop]; omega
  have hrm : ∀ e ∈ L.drop 3, e ∈ L := fun e he => List.mem_of_mem_drop he
  obtain ⟨g1, g2, g3, g4⟩ := TSize_loopIO_good L K ((L.drop 2).headD 0) (L.drop 3) hr hrm
  have e1 : RingCSP.Cont.parseSC L = (L.headD 0, (L.drop 1).headD 0,
      (RingCSP.Cont.loopIO RingCSP.Cont.parseGroup ((L.drop 2).headD 0) (L.drop 3)).1,
      (RingCSP.Cont.loopIO RingCSP.Cont.parseGroup ((L.drop 2).headD 0) (L.drop 3)).2) := rfl
  rw [e1]
  refine ⟨TSize_headD L (K + 1) (by omega) hLs, TSize_headD (L.drop 1) (K + 1) (by omega)
    (fun e he => hLs e (List.mem_of_mem_drop he)), g1, fun A hA => (g2 A hA).1, ?_⟩
  exact TSize_list_size _ K (K + 1) g3 (fun e he => hLs e (g4 e he))

theorem TSize_cov_facts (K : ℕ) (L : List ℕ) (hL : L.length ≤ K)
    (hLs : ∀ e ∈ L, size e ≤ K + 1) (hLv : ∀ e ∈ L, e < 2 ^ K) :
    size (RingCSP.Cont.parseCov L).1 ≤ K + 1 ∧ (RingCSP.Cont.parseCov L).2.1 < 2 ^ K ∧
      (∀ e ∈ (RingCSP.Cont.parseCov L).2.2.1, e < 2 ^ K) ∧
      (RingCSP.Cont.parseCov L).2.2.2.length ≤ K ∧
      (∀ A ∈ (RingCSP.Cont.parseCov L).2.2.2, A.length ≤ K) := by
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  have hrL : ∀ e ∈ (L.drop 3).drop ((L.drop 2).headD 0), e ∈ L :=
    fun e he => List.mem_of_mem_drop (List.mem_of_mem_drop he)
  have hrlen : ((L.drop 3).drop ((L.drop 2).headD 0)).length ≤ K := by
    simp only [List.length_drop]; omega
  have hr1 : (((L.drop 3).drop ((L.drop 2).headD 0)).drop 1).length ≤ K := by
    simp only [List.length_drop]; omega
  have hr1L : ∀ e ∈ ((L.drop 3).drop ((L.drop 2).headD 0)).drop 1, e ∈ L :=
    fun e he => hrL e (List.mem_of_mem_drop he)
  obtain ⟨g1, g2, g3, g4⟩ := TSize_loopIO_good L K
    ((((L.drop 3).drop ((L.drop 2).headD 0)).headD 0)) _ hr1 hr1L
  have e1 : RingCSP.Cont.parseCov L = (L.headD 0, (L.drop 1).headD 0,
      (L.drop 3).take ((L.drop 2).headD 0),
      (RingCSP.Cont.loopIO RingCSP.Cont.parseGroup
        (((L.drop 3).drop ((L.drop 2).headD 0)).headD 0)
        (((L.drop 3).drop ((L.drop 2).headD 0)).drop 1)).1) := rfl
  rw [e1]
  refine ⟨TSize_headD L (K + 1) (by omega) hLs, ?_, ?_, ?_, ?_⟩
  · exact TSize_headD_lt _ _ hpos (by
      intro e he
      exact hLv e (List.mem_of_mem_drop he))
  · intro e he
    exact hLv e (List.mem_of_mem_drop (List.mem_of_mem_take he))
  · exact g1
  · exact fun A hA => (g2 A hA).1

theorem TSize_trunc_mem (d K : ℕ) (C : CovInst) (hC : ∀ A ∈ C.sets, A.length ≤ K) :
    ∀ A ∈ (RingCSP.Cont.Pack.covTrunc d C).sets, A.dedup.length ≤ d ∧ A.length ≤ K + d := by
  intro A hA
  simp only [RingCSP.Cont.Pack.covTrunc] at hA
  obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hA
  have hBK := hC B hB
  split_ifs with h
  · exact ⟨h, by omega⟩
  · exact ⟨le_trans (List.dedup_sublist _).length_le (List.length_take_le _ _),
      le_trans (List.length_take_le _ _) (by omega)⟩

theorem TSize_covP (d K : ℕ) (C : CovInst) (hC : C.sets.length ≤ K)
    (hCs : ∀ A ∈ C.sets, A.length ≤ K) (hCw : C.W < 2 ^ K) (hCu : ∀ e ∈ C.u, e < 2 ^ K) :
    (RingCSP.Cont.Pack.covToPack (RingCSP.Cont.Pack.covTrunc d C)).sets.length ≤ K * 2 ^ d ∧
    (∀ s ∈ (RingCSP.Cont.Pack.covToPack (RingCSP.Cont.Pack.covTrunc d C)).sets, s.length ≤ d) ∧
    (RingCSP.Cont.Pack.covToPack (RingCSP.Cont.Pack.covTrunc d C)).wt.length =
      (RingCSP.Cont.Pack.covToPack (RingCSP.Cont.Pack.covTrunc d C)).sets.length ∧
    (∀ w ∈ (RingCSP.Cont.Pack.covToPack (RingCSP.Cont.Pack.covTrunc d C)).wt, size w ≤ K + d + 2) ∧
    size (RingCSP.Cont.Pack.covToPack (RingCSP.Cont.Pack.covTrunc d C)).W ≤ 2 * K + d + 2 := by
  have hTlen : (RingCSP.Cont.Pack.covTrunc d C).sets.length = C.sets.length := by
    simp [RingCSP.Cont.Pack.covTrunc]
  have hTd := TSize_trunc_mem d K C hCs
  have hS : (RingCSP.Cont.Pack.covToPack (RingCSP.Cont.Pack.covTrunc d C)).sets =
      (RingCSP.Cont.Pack.covTrunc d C).sets.flatMap
        (fun A => A.dedup.sublists.filter fun s => decide (s ≠ [])) := rfl
  have hWt : (RingCSP.Cont.Pack.covToPack (RingCSP.Cont.Pack.covTrunc d C)).wt =
      ((RingCSP.Cont.Pack.covTrunc d C).sets.flatMap
        (fun A => A.dedup.sublists.filter fun s => decide (s ≠ []))).map
        (fun s => (s.map fun v => (RingCSP.Cont.Pack.covTrunc d C).u.getD v 0).sum) := rfl
  have hW : (RingCSP.Cont.Pack.covToPack (RingCSP.Cont.Pack.covTrunc d C)).W =
      (RingCSP.Cont.Pack.covTrunc d C).W *
        ((RingCSP.Cont.Pack.covTrunc d C).sets.map List.length).foldr max 0 := rfl
  have hlen : ∀ s ∈ (RingCSP.Cont.Pack.covToPack (RingCSP.Cont.Pack.covTrunc d C)).sets,
      s.length ≤ d := by
    intro s hs
    rw [hS] at hs
    obtain ⟨A, hA, hs'⟩ := List.mem_flatMap.1 hs
    obtain ⟨hs1, _⟩ := List.mem_filter.1 hs'
    exact le_trans (List.mem_sublists.1 hs1).length_le (hTd A hA).1
  refine ⟨?_, hlen, ?_, ?_, ?_⟩
  · rw [hS, List.length_flatMap]
    have h1 := List.sum_le_length_nsmul
      ((RingCSP.Cont.Pack.covTrunc d C).sets.map
        (fun A => (A.dedup.sublists.filter fun s => decide (s ≠ [])).length)) (2 ^ d) (by
      intro x hx
      obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hx
      refine le_trans (List.length_filter_le _ _) ?_
      rw [List.length_sublists]
      exact Nat.pow_le_pow_right (by norm_num) (hTd A hA).1)
    rw [List.length_map, smul_eq_mul, hTlen] at h1
    exact le_trans h1 (Nat.mul_le_mul_right _ hC)
  · rw [hWt, hS, List.length_map]
  · intro w hw
    rw [hWt] at hw
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hw
    have hs' : s ∈ (RingCSP.Cont.Pack.covToPack (RingCSP.Cont.Pack.covTrunc d C)).sets := by
      rw [hS]; exact hs
    have hsd := hlen s hs'
    have hval : (s.map fun v => (RingCSP.Cont.Pack.covTrunc d C).u.getD v 0).sum ≤ d * 2 ^ K := by
      have h1 := List.sum_le_length_nsmul
        (s.map fun v => (RingCSP.Cont.Pack.covTrunc d C).u.getD v 0) (2 ^ K) (by
          intro x hx
          obtain ⟨v, _, rfl⟩ := List.mem_map.1 hx
          exact le_of_lt (TSize_getD_lt C.u v (2 ^ K) (Nat.two_pow_pos K) hCu))
      rw [List.length_map, smul_eq_mul] at h1
      exact le_trans h1 (Nat.mul_le_mul_right _ hsd)
    have hlt : (s.map fun v => (RingCSP.Cont.Pack.covTrunc d C).u.getD v 0).sum < 2 ^ (K + d + 1) := by
      calc _ ≤ d * 2 ^ K := hval
        _ ≤ 2 ^ d * 2 ^ K := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := d)).le
        _ = 2 ^ (K + d) := by rw [← pow_add]; congr 1; omega
        _ < 2 ^ (K + d + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    exact TSize_size_lt _ _ hlt
  · rw [hW]
    have hm : ((RingCSP.Cont.Pack.covTrunc d C).sets.map List.length).foldr max 0 ≤ K + d :=
      TSize_foldr_max _ _ (by
        intro x hx
        obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hx
        exact (hTd A hA).2)
    have hWlt : C.W * ((RingCSP.Cont.Pack.covTrunc d C).sets.map List.length).foldr max 0 <
        2 ^ (2 * K + d) := by
      calc _ < 2 ^ K * 2 ^ (K + d) :=
            Nat.mul_lt_mul'' hCw (lt_of_le_of_lt hm (Nat.lt_two_pow_self (n := K + d)))
        _ = 2 ^ (2 * K + d) := by rw [← pow_add]; congr 1; omega
    exact le_trans (TSize_size_lt _ _ hWlt) (by omega)

theorem TSize_nums_pack (K d R : ℕ) (hR : R = (2 ^ d + d + 4) * (K + 1)) :
    1 ≤ R ∧ K + 1 ≤ R ∧ d ≤ R ∧ K * K + d * K + d + 2 ≤ 3 * R ^ 2 ∧
      K * (K + 1 + 1) + 1 ≤ 3 * R ^ 2 := by
  have h2d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 2 ^ d + d + 4 := ⟨_, rfl⟩
  rw [← hZ] at hR
  have hZ4 : 4 ≤ Z := by omega
  have hZd : d ≤ Z := by omega
  have hRZ : Z ≤ R := by rw [hR]; nlinarith
  have hRK : K + 1 ≤ R := by rw [hR]; nlinarith
  have h1 : K * K ≤ R * R := Nat.mul_le_mul (by omega) (by omega)
  have h2 : d * K ≤ R * R := Nat.mul_le_mul (by omega) (by omega)
  have h3 : d + 2 ≤ R * R := by nlinarith
  have h4 : (K + 1) * (K + 1) ≤ R * R := Nat.mul_le_mul hRK hRK
  have h5 : R * R ≤ 3 * (R * R) := by omega
  refine ⟨by omega, hRK, by omega, ?_, ?_⟩
  · rw [pow_two]; nlinarith
  · rw [pow_two]; nlinarith

theorem TSize_nums_cov (K d R : ℕ) (hR : R = (2 ^ d + d + 4) * (K + 1)) :
    1 ≤ R ∧ K * 2 ^ d ≤ R ∧ d ≤ R ∧ K + 1 ≤ R ∧ 2 * K + d + 2 ≤ R ∧
      K * 2 ^ d * (K + d + 2 + 1) + 1 ≤ 3 * R ^ 2 ∧
      K * 2 ^ d * d + d * (K * 2 ^ d) + d + 2 ≤ 3 * R ^ 2 := by
  obtain ⟨g, hg⟩ : ∃ g, g = 2 ^ d := ⟨_, rfl⟩
  rw [← hg] at hR ⊢
  have hg1 : 1 ≤ g := by rw [hg]; exact Nat.one_le_two_pow
  have hgd : d < g := by rw [hg]; exact Nat.lt_two_pow_self
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = g + d + 4 := ⟨_, rfl⟩
  have hR' : R = Z * (K + 1) := by rw [hR, hZ]
  have hZ4 : d + 4 ≤ Z := by omega
  have hZg : g ≤ Z := by omega
  have hRZ : Z ≤ R := by rw [hR']; nlinarith
  have hRK : K + 1 ≤ R := by rw [hR']; nlinarith
  have hRg : g * (K + 1) ≤ R := by rw [hR']; nlinarith
  have hRd : (d + 4) * (K + 1) ≤ R := by rw [hR']; nlinarith
  have hKg : K * g ≤ R := by nlinarith
  have hdR : d ≤ R := by omega
  have hW : 2 * K + d + 2 ≤ R := by nlinarith
  have hc1' : K + d + 2 + 1 ≤ R := by nlinarith
  have hKgR : K * g * (K + d + 2 + 1) ≤ R * R := Nat.mul_le_mul hKg hc1'
  have hV1 : K * g * d ≤ R * R := Nat.mul_le_mul hKg hdR
  have hV2 : d * (K * g) ≤ R * R := by
    rw [Nat.mul_comm d (K * g)]; exact hV1
  have hV3 : d + 2 ≤ R * R := by nlinarith
  have hRR : R ≤ R * R := Nat.le_mul_self R
  refine ⟨by omega, hKg, hdR, hRK, hW, ?_, ?_⟩
  · rw [pow_two]; nlinarith
  · rw [pow_two]; nlinarith

theorem TSize_pack_bound (d : ℕ) (x : List Bool) :
    size (tpPackIn d x) + piN (tpPackIn d x).2 + tpPadLen d (piSets (tpPackIn d x).2).length ≤
      40 * ((2 ^ d + d + 4) * (x.length + 1)) ^ 4 := by
  have hL : (RingCSP.Group3.decNats x).length ≤ x.length := TSize_dec_len x
  have hLs : ∀ e ∈ RingCSP.Group3.decNats x, size e ≤ x.length + 1 :=
    fun e he => TSize_size_lt e x.length (TSize_dec_lt x e he)
  obtain ⟨s1, s2, s3, s4, s5⟩ := TSize_sc_facts x.length (RingCSP.Group3.decNats x) hL hLs
  have hTot := TSize_total d (decSC x) x.length x.length s3 s4
  obtain ⟨R, hR⟩ : ∃ R, R = (2 ^ d + d + 4) * (x.length + 1) := ⟨_, rfl⟩
  obtain ⟨n1, n2, n3, n4, n5⟩ := TSize_nums_pack x.length d R hR
  have hk : size (decSC x).1 ≤ R := le_trans (s1 : size (decSC x).1 ≤ x.length + 1) n2
  have hW : size (decSC x).2.1 ≤ R := le_trans (s2 : size (decSC x).2.1 ≤ x.length + 1) n2
  have hwt : size (decSC x).2.2.2 ≤ 3 * R ^ 2 :=
    le_trans (s5 : size (decSC x).2.2.2 ≤ x.length * (x.length + 1 + 1) + 1) n5
  have key := TSize_alg R (size (decSC x).1) (size (decSC x).2.1) (size (decSC x).2.2.2)
    x.length x.length d n1 hk hW hwt (by omega) (by omega) n3 n4
  rw [← hR]
  exact le_trans hTot key

theorem TSize_cov_bound (d : ℕ) (x : List Bool) :
    size (tpCovIn d x) + piN (tpCovIn d x).2 + tpPadLen d (piSets (tpCovIn d x).2).length ≤
      40 * ((2 ^ d + d + 4) * (x.length + 1)) ^ 4 := by
  have hL : (RingCSP.Group3.decNats x).length ≤ x.length := TSize_dec_len x
  have hLs : ∀ e ∈ RingCSP.Group3.decNats x, size e ≤ x.length + 1 :=
    fun e he => TSize_size_lt e x.length (TSize_dec_lt x e he)
  have hLv : ∀ e ∈ RingCSP.Group3.decNats x, e < 2 ^ x.length := fun e he => TSize_dec_lt x e he
  obtain ⟨c1, c2, c3, c4, c5⟩ := TSize_cov_facts x.length (RingCSP.Group3.decNats x) hL hLs hLv
  obtain ⟨p1, p2, p3, p4, p5⟩ := TSize_covP d x.length (RingCSP.Cont.toCov (RingCSP.Cont.decCov x))
    c4 c5 c2 c3
  have hTot := TSize_total d (RingCSP.Cont.Pack.packT (RingCSP.Cont.Pack.covToPack
    (RingCSP.Cont.Pack.covTrunc d (RingCSP.Cont.toCov (RingCSP.Cont.decCov x))))) (x.length * 2 ^ d) d p1 p2
  have hwt := TSize_list_size (RingCSP.Cont.Pack.covToPack
    (RingCSP.Cont.Pack.covTrunc d (RingCSP.Cont.toCov (RingCSP.Cont.decCov x)))).wt (x.length * 2 ^ d)
    (x.length + d + 2) (by rw [p3]; exact p1) p4
  obtain ⟨R, hR⟩ : ∃ R, R = (2 ^ d + d + 4) * (x.length + 1) := ⟨_, rfl⟩
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := TSize_nums_cov x.length d R hR
  have hk : size (RingCSP.Cont.Pack.packT (RingCSP.Cont.Pack.covToPack
      (RingCSP.Cont.Pack.covTrunc d (RingCSP.Cont.toCov (RingCSP.Cont.decCov x))))).1 ≤ R :=
    le_trans (c1 : size (RingCSP.Cont.Pack.packT (RingCSP.Cont.Pack.covToPack
      (RingCSP.Cont.Pack.covTrunc d (RingCSP.Cont.toCov (RingCSP.Cont.decCov x))))).1 ≤ x.length + 1) n4
  have hW : size (RingCSP.Cont.Pack.packT (RingCSP.Cont.Pack.covToPack
      (RingCSP.Cont.Pack.covTrunc d (RingCSP.Cont.toCov (RingCSP.Cont.decCov x))))).2.1 ≤ R :=
    le_trans (p5 : size (RingCSP.Cont.Pack.packT (RingCSP.Cont.Pack.covToPack
      (RingCSP.Cont.Pack.covTrunc d (RingCSP.Cont.toCov (RingCSP.Cont.decCov x))))).2.1 ≤
        2 * x.length + d + 2) n5
  have hws : size (RingCSP.Cont.Pack.packT (RingCSP.Cont.Pack.covToPack
      (RingCSP.Cont.Pack.covTrunc d (RingCSP.Cont.toCov (RingCSP.Cont.decCov x))))).2.2.2 ≤ 3 * R ^ 2 :=
    le_trans hwt n6
  have key := TSize_alg R _ _ _ (x.length * 2 ^ d) d d n1 hk hW hws n2 n3 n3 n7
  rw [← hR]
  exact le_trans hTot key

theorem TSize_exists (f : List Bool → ℕ) (Z : ℕ)
    (hf : ∀ x : List Bool, f x ≤ 40 * (Z * (x.length + 1)) ^ 4) :
    ∃ C : ℕ, ∀ x : List Bool, f x ≤ C * (x.length + 1) ^ C := by
  refine ⟨40 * Z ^ 4 + 4, fun x => ?_⟩
  calc f x ≤ 40 * (Z * (x.length + 1)) ^ 4 := hf x
    _ = (40 * Z ^ 4) * (x.length + 1) ^ 4 := by ring
    _ ≤ (40 * Z ^ 4 + 4) * (x.length + 1) ^ 4 :=
        Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    _ ≤ (40 * Z ^ 4 + 4) * (x.length + 1) ^ (40 * Z ^ 4 + 4) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_add_left 4 _))

theorem TSize_pack (d : ℕ) : ∃ C : ℕ, ∀ x : List Bool,
    size (tpPackIn d x) + piN (tpPackIn d x).2 +
      tpPadLen d (piSets (tpPackIn d x).2).length ≤ C * (x.length + 1) ^ C :=
  TSize_exists _ _ (fun x => TSize_pack_bound d x)

theorem TSize_cov (d : ℕ) : ∃ C : ℕ, ∀ x : List Bool,
    size (tpCovIn d x) + piN (tpCovIn d x).2 +
      tpPadLen d (piSets (tpCovIn d x).2).length ≤ C * (x.length + 1) ^ C :=
  TSize_exists _ _ (fun x => TSize_cov_bound d x)

end RingCSP.Sparse2
