module

public import RingCSP.Unif.UKDefs
public import RingCSP.Unif.UPEmPolyT
public import RingCSP.Unif.UPNodePolyT
public import RingCSP.Unif.UPChildPolyT
public import RingCSP.Unif.UPTopPolyT
public import ToTuring.Poly.Basic
public import RingCSP.Alg.PolyTProto
public import RingCSP.Group3.Decode
public import ToTuring.Lib.Unary
public import ToTuring.Lib.List3

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup2 RingCSP.Rcsp Groundwork

open RingCSP.Alg

namespace UKStructPolyT

open Groundwork.PolyT RingCSP.Alg.PolyTProto

/-! ### Accessors of shape data -/

private theorem UKStructPolyT_rep : PolyT fun sd : SData => sd.rep :=
  PolyT.of_wd (f := fun r : SDataRep => r) (by fun_prop) SData.rep (fun _ => rfl) (fun _ => rfl)

variable {α : Type} [Enc α]

private theorem UKStructPolyT_sc {sd : α → SData} (h : PolyT sd) : PolyT fun x => (sd x).sc :=
  (snd (snd (snd (UKStructPolyT_rep.comp h)))).congr fun _ => rfl

private theorem UKStructPolyT_dom {sd : α → SData} (h : PolyT sd) : PolyT fun x => (sd x).dom :=
  (fst (snd (snd (UKStructPolyT_rep.comp h)))).congr fun _ => rfl

private theorem UKStructPolyT_m {sd : α → SData} (h : PolyT sd) : PolyT fun x => (sd x).m :=
  (fst (snd (UKStructPolyT_rep.comp h))).congr fun _ => rfl

private theorem UKStructPolyT_d {sd : α → SData} {x : α → ℕ} (h : PolyT sd) (hx : PolyT x) :
    PolyT fun a => (sd a).d (x a) := by
  unfold SData.d; exact getD (UKStructPolyT_dom h) hx (const 1)

private theorem UKStructPolyT_scope {sd : α → SData} {c : α → ℕ} (h : PolyT sd) (hc : PolyT c) :
    PolyT fun a => (sd a).scope (c a) := by
  unfold SData.scope; exact getD (UKStructPolyT_sc h) hc (const [])

private theorem UKStructPolyT_cProd {sd : α → SData} {c : α → ℕ} (h : PolyT sd) (hc : PolyT c) :
    PolyT fun x => cProd (sd x) (c x) := by
  unfold cProd
  exact prodN (map (f := fun a x => (sd a).d x)
    (UKStructPolyT_d (h.comp (by fun_prop)) (by fun_prop)) (UKStructPolyT_scope h hc))

private theorem UKStructPolyT_split (sd : SData) (c : ℕ) :
    (List.range c).map (cProd sd) = (List.range (min c sd.sc.length)).map (cProd sd) ++
      List.replicate (c - min c sd.sc.length) 1 := by
  have hc : c = min c sd.sc.length + (c - min c sd.sc.length) := by omega
  conv_lhs => rw [hc]
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  rw [List.eq_replicate_iff]
  refine ⟨by simp, fun b hb => ?_⟩
  simp only [List.mem_map, List.mem_range, Function.comp] at hb
  obtain ⟨i, hi, rfl⟩ := hb
  have : sd.sc.length ≤ min c sd.sc.length + i := by omega
  simp [cProd, SData.scope, List.getD_eq_getElem?_getD, List.getElem?_eq_none this]

private theorem UKStructPolyT_Dtot_eq (sd : SData) :
    Dtot sd = ((List.range (min sd.m sd.sc.length)).map (cProd sd)).prod := by
  rw [Dtot, UKStructPolyT_split, List.prod_append, List.prod_replicate, one_pow, mul_one]

private theorem UKStructPolyT_foldr_max_one : ∀ n : ℕ, (List.replicate n 1).foldr max 1 = 1
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, List.foldr_cons, UKStructPolyT_foldr_max_one n]; rfl

private theorem UKStructPolyT_Dmax_eq (sd : SData) :
    Dmax sd = ((List.range (min sd.m sd.sc.length)).map (cProd sd)).foldr max 1 := by
  rw [Dmax, UKStructPolyT_split, List.foldr_append, UKStructPolyT_foldr_max_one]

private theorem UKStructPolyT_mapRange {sd : α → SData} (h : PolyT sd) :
    PolyT fun x => (List.range (min (sd x).m (sd x).sc.length)).map (cProd (sd x)) := by
  have hm : Unary fun x => min (sd x).m (sd x).sc.length :=
    Unary.of_le (Unary.of_length (UKStructPolyT_sc h)) (min' (UKStructPolyT_m h) (length (UKStructPolyT_sc h)))
      fun _ => min_le_right _ _
  exact map (f := fun x c' => cProd (sd x) c')
    (UKStructPolyT_cProd (h.comp (by fun_prop)) (by fun_prop)) (range hm)

private theorem UKStructPolyT_maxN {l : α → List ℕ} (hl : PolyT l) :
    PolyT fun x => (l x).foldr max 1 := by
  obtain ⟨b, hb, hfb⟩ := len_bound_mem (f := fun _ (e : ℕ) => e) (by fun_prop) hl
  exact foldr_add (g := fun _ e c => max e c) hl (by fun_prop) (by fun_prop)
    ⟨b, hb, fun x c e he => by
      have := hfb x e he
      rcases le_total e c with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; have := len_nat_mono h; omega⟩

private theorem UKStructPolyT_Dtot {sd : α → SData} (h : PolyT sd) : PolyT fun x => Dtot (sd x) :=
  (prodN (UKStructPolyT_mapRange h)).congr fun _ => (UKStructPolyT_Dtot_eq _).symm

private theorem UKStructPolyT_Dmax {sd : α → SData} (h : PolyT sd) : PolyT fun x => Dmax (sd x) :=
  (UKStructPolyT_maxN (UKStructPolyT_mapRange h)).congr fun _ => (UKStructPolyT_Dmax_eq _).symm

private theorem UKStructPolyT_log_le (n : ℕ) : Nat.log 2 n ≤ Nat.size n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · exact (Nat.lt_size.2 (Nat.pow_log_le_self 2 (by omega))).le

private theorem UKStructPolyT_unarySize {f : α → ℕ} (hf : PolyT f) : Unary fun x => Nat.size (f x) :=
  PolyT.congr (Unary.of_length (bits hf)) fun x => by
    show List.replicate (Nat.bits (f x)).length () = _
    rw [Nat.size_eq_bits_len]

private theorem UKStructPolyT_levLt {sd : α → SData} {K : α → ℕ} (h : PolyT sd) (hK : PolyT K) :
    PolyT fun x => levLt (sd x) (K x) := by
  unfold levLt
  have hs : Unary fun x => Nat.size (Dtot (sd x)) + 1 :=
    Unary.add (UKStructPolyT_unarySize (UKStructPolyT_Dtot h)) (Unary.const 1)
  have hlog : PolyT fun x => Nat.log 2 (Dtot (sd x)) + 1 :=
    add ((log2' (UKStructPolyT_Dtot h)).congr fun x => Nat.log2_eq_log_two) (const 1)
  have he : Unary fun x => min (K x ^ 30) (Nat.log 2 (Dtot (sd x)) + 1) :=
    Unary.of_le hs (min' (pow_const hK 30) hlog) fun x =>
      (min_le_right _ _).trans (by have := UKStructPolyT_log_le (Dtot (sd x)); omega)
  exact decide_lt (UKStructPolyT_Dtot h) (pow_unary (UKStructPolyT_Dmax h) he)

/-! ### Decoding -/

private theorem UKStructPolyT_scStep_eq (st : List (List ℕ) × Option (List ℕ × ℕ)) (x : ℕ) :
    scStep st x = st.2.elim (if x = 0 then (st.1 ++ [[]], none) else (st.1, some ([], x)))
      (fun q => if q.2 ≤ 1 then (st.1 ++ [q.1 ++ [x]], none) else (st.1, some (q.1 ++ [x], q.2 - 1))) := by
  obtain ⟨a, _ | ⟨vs, k⟩⟩ := st <;> rfl

private theorem UKStructPolyT_scStep_len (st : List (List ℕ) × Option (List ℕ × ℕ)) (x : ℕ) :
    len (scStep st x) ≤ len st + len x + 10 := by
  rw [UKStructPolyT_scStep_eq]
  obtain ⟨a, _ | ⟨vs, k⟩⟩ := st
  · simp only [Option.elim]
    split_ifs
    · have := len_append a [[]]
      simp only [len_pair, len_none, len_cons, len_nil] at *
      omega
    · simp only [len_pair, len_none, len_some, len_nil]
      omega
  · simp only [Option.elim]
    split_ifs
    · have h1 := len_append a [vs ++ [x]]
      have h2 := len_append vs [x]
      simp only [len_pair, len_none, len_some, len_cons, len_nil] at *
      omega
    · have h2 := len_append vs [x]
      have h3 := len_nat_mono (Nat.sub_le k 1)
      simp only [len_pair, len_some, len_cons, len_nil] at *
      omega

private theorem UKStructPolyT_parseScopes : PolyT parseScopes := by
  have hg : PolyT fun p : List ℕ × (List (List ℕ) × Option (List ℕ × ℕ)) × ℕ =>
      scStep p.2.1 p.2.2 := by
    refine PolyT.congr (f := fun p : List ℕ × (List (List ℕ) × Option (List ℕ × ℕ)) × ℕ =>
      p.2.1.2.elim (if p.2.2 = 0 then (p.2.1.1 ++ [[]], none) else (p.2.1.1, some ([], p.2.2)))
      (fun q => if q.2 ≤ 1 then (p.2.1.1 ++ [q.1 ++ [p.2.2]], none)
        else (p.2.1.1, some (q.1 ++ [p.2.2], q.2 - 1)))) ?_ fun p => (UKStructPolyT_scStep_eq _ _).symm
    fun_prop
  have h := foldl_add (l := fun l : List ℕ => l) (a := fun _ => (([] : List (List ℕ)),
      (none : Option (List ℕ × ℕ)))) (g := fun _ st x => scStep st x) (by fun_prop) (by fun_prop) hg
    ⟨fun n => n + 10, PB.id'.add (PB.const 10), fun l c e he => by
      show len (scStep c e) ≤ len c + (len l + 10)
      have := UKStructPolyT_scStep_len c e
      have := len_le_of_mem he
      omega⟩
  exact (fst h).congr fun l => rfl

private theorem UKStructPolyT_decode : PolyT decodeShape := by
  have h : PolyT fun l : List ℕ => (parseShape l).rep := by
    unfold parseShape SData.rep
    have := UKStructPolyT_parseScopes
    fun_prop
  have hp : PolyT parseShape := PolyT.of_wd h id (fun _ => rfl) (fun _ => rfl)
  exact hp.comp RingCSP.Group3.decNats_polyT

/-! ### Arithmetic of the levels -/

private theorem UKStructPolyT_Khat_le_ghat (x0 j : ℕ) : Khat x0 j ≤ ghat x0 j :=
  Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) _)

private theorem UKStructPolyT_ghat_mono (x0 : ℕ) : Monotone (ghat x0) := by
  refine monotone_nat_of_le_succ fun i => ?_
  have h1 : Khat x0 (i + 1) = ghat x0 i ^ 2 := rfl
  have h2 : ghat x0 i ≤ ghat x0 i ^ 2 := Nat.le_self_pow (by norm_num) _
  calc ghat x0 i ≤ Khat x0 (i + 1) := h1 ▸ h2
    _ ≤ ghat x0 (i + 1) := UKStructPolyT_Khat_le_ghat x0 (i + 1)

private theorem UKStructPolyT_min_aux (P K G : ℕ) (hP : 1 ≤ P) :
    min ((P * min K G) ^ 2) G = min ((P * K) ^ 2) G := by
  rcases le_total K G with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    have h1 : G ≤ (P * G) ^ 2 :=
      (Nat.le_mul_of_pos_left G hP).trans (Nat.le_self_pow (by norm_num) _)
    have h2 : G ≤ (P * K) ^ 2 :=
      h.trans ((Nat.le_mul_of_pos_left K hP).trans (Nat.le_self_pow (by norm_num) _))
    rw [min_eq_right h1, min_eq_right h2]

/-- Capped `K̂`: after `i` rounds, `(2^{3i+x0}, min K̂_i G)`. -/
private def UKStructPolyT_capK (x0 G i : ℕ) : ℕ × ℕ :=
  (List.range i).foldl (fun st _ => (8 * st.1, min ((st.1 * st.2) ^ 2) G)) (2 ^ x0, min (2 ^ x0) G)

private theorem UKStructPolyT_capK_eq (x0 G : ℕ) :
    ∀ i, UKStructPolyT_capK x0 G i = (2 ^ (3 * i + x0), min (Khat x0 i) G)
  | 0 => by simp [UKStructPolyT_capK, Khat]
  | i + 1 => by
    have ih := UKStructPolyT_capK_eq x0 G i
    unfold UKStructPolyT_capK at ih ⊢
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    congr 1
    · rw [show 3 * (i + 1) + x0 = (3 * i + x0) + 3 by ring, pow_add]; ring
    · rw [show Khat x0 (i + 1) = (2 ^ (3 * i + x0) * Khat x0 i) ^ 2 from rfl]
      exact UKStructPolyT_min_aux _ _ _ (Nat.one_le_two_pow)

/-! ### The search bound and the cap -/

/-- The search bound `size (size Dtot) + 1`. -/
private def UKStructPolyT_N (sd : SData) : ℕ := Nat.size (Nat.size (Dtot sd)) + 1

/-- The cap: a bound on every `K̂_i, ĝ_i` (`i ≤ j`) and on `log₂ Dtot + 1`. -/
private def UKStructPolyT_G (x0 : ℕ) (sd : SData) : ℕ :=
  2 ^ x0 * 8 * (2 * Nat.size (Dtot sd) + 1) ^ 3 * (Nat.size (Dtot sd) + 1) + ghat x0 2

private theorem UKStructPolyT_G_ge (x0 : ℕ) (sd : SData) :
    Nat.log 2 (Dtot sd) + 1 ≤ UKStructPolyT_G x0 sd := by
  have h1 := UKStructPolyT_log_le (Dtot sd)
  have h2 : 1 ≤ 2 ^ x0 * 8 * (2 * Nat.size (Dtot sd) + 1) ^ 3 :=
    Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) _) (by norm_num))
      (pow_pos (by omega) _)
  have h3 := Nat.le_mul_of_pos_left (Nat.size (Dtot sd) + 1) h2
  unfold UKStructPolyT_G
  omega

private theorem UKStructPolyT_levLt_min (sd : SData) (K G : ℕ) (hG : Nat.log 2 (Dtot sd) + 1 ≤ G) :
    levLt sd (min K G) = levLt sd K := by
  unfold levLt
  congr 3
  rcases le_total K G with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    have h1 : G ≤ G ^ 30 := Nat.le_self_pow (by norm_num) _
    have h2 : K ≤ K ^ 30 := Nat.le_self_pow (by norm_num) _
    rw [min_eq_right (by omega), min_eq_right (by omega)]

private theorem UKStructPolyT_firstTrue (p : ℕ → Bool) (N : ℕ) :
    firstTrue p N ≤ N ∧ ∀ i < firstTrue p N, p i = false := by
  unfold firstTrue
  cases h : (List.range N).find? p with
  | none =>
    rw [List.find?_eq_none] at h
    refine ⟨le_refl _, fun i hi => ?_⟩
    simpa using h i (List.mem_range.2 hi)
  | some a =>
    rw [List.find?_range_eq_some] at h
    obtain ⟨-, ha, hlt⟩ := h
    refine ⟨(List.mem_range.1 ha).le, fun i hi => ?_⟩
    simpa using hlt i hi

private theorem UKStructPolyT_jSel_some (x0 : ℕ) (sd : SData) (j : ℕ) (h : jSel x0 sd = some j) :
    levLt sd (Khat x0 j) = false ∧ j ≤ UKStructPolyT_N sd := by
  unfold jSel at h
  split_ifs at h with h0
  obtain rfl := Option.some.inj h
  obtain ⟨hle, hlt⟩ := UKStructPolyT_firstTrue (fun i => levLt sd (Khat x0 (i + 1)))
    (Nat.size (Nat.size (Dtot sd)) + 1)
  refine ⟨?_, hle⟩
  generalize firstTrue (fun i => levLt sd (Khat x0 (i + 1))) (Nat.size (Nat.size (Dtot sd)) + 1) = j
    at hle hlt
  cases j with
  | zero => simpa using h0
  | succ i => exact hlt i (by omega)

private theorem UKStructPolyT_K_le (sd : SData) (K : ℕ) (hK : levLt sd K = false) (hM : 2 ≤ Dmax sd) :
    K ≤ Nat.size (Dtot sd) := by
  unfold levLt at hK
  simp only [decide_eq_false_iff_not, not_lt] at hK
  have hL := UKStructPolyT_log_le (Dtot sd)
  by_contra hc
  have h2 : K ≤ K ^ 30 := Nat.le_self_pow (by norm_num) _
  rw [min_eq_right (by omega)] at hK
  have h3 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (Dtot sd)
  have h4 : 2 ^ (Nat.log 2 (Dtot sd)).succ ≤ Dmax sd ^ (Nat.log 2 (Dtot sd) + 1) :=
    Nat.pow_le_pow_left hM _
  omega

private theorem UKStructPolyT_le_foldr_max : ∀ (l : List ℕ), ∀ a ∈ l, a ≤ l.foldr max 1
  | [], _, h => by simp at h
  | b :: l, a, h => by
    rw [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (UKStructPolyT_le_foldr_max l a h).trans (le_max_right _ _)

private theorem UKStructPolyT_prod_le_one : ∀ (l : List ℕ), (∀ a ∈ l, a ≤ 1) → l.prod ≤ 1
  | [], _ => by simp
  | b :: l, h => by
    rw [List.prod_cons]
    have h1 := h b List.mem_cons_self
    have h2 := UKStructPolyT_prod_le_one l fun a ha => h a (List.mem_cons_of_mem _ ha)
    calc b * l.prod ≤ 1 * 1 := Nat.mul_le_mul h1 h2
      _ = 1 := rfl

private theorem UKStructPolyT_Dtot_le_one (sd : SData) (hM : Dmax sd < 2) : Dtot sd ≤ 1 := by
  unfold Dtot
  refine UKStructPolyT_prod_le_one _ fun a ha => ?_
  have := UKStructPolyT_le_foldr_max _ a ha
  unfold Dmax at hM
  omega

private theorem UKStructPolyT_two_pow_size (s : ℕ) : 2 ^ Nat.size s ≤ 2 * s + 1 := by
  rcases Nat.eq_zero_or_pos s with h | h
  · simp [h]
  · have h1 : Nat.size s - 1 < Nat.size s := by
      have : 0 < Nat.size s := Nat.size_pos.2 h
      omega
    have h2 := Nat.lt_size.1 h1
    have h3 : 2 ^ Nat.size s = 2 * 2 ^ (Nat.size s - 1) := by
      rw [← pow_succ']; congr 1; have : 0 < Nat.size s := Nat.size_pos.2 h; omega
    omega

private theorem UKStructPolyT_ghat_le (x0 : ℕ) (sd : SData) (j : ℕ) (h : jSel x0 sd = some j) :
    ghat x0 j ≤ UKStructPolyT_G x0 sd := by
  obtain ⟨hK, hj⟩ := UKStructPolyT_jSel_some x0 sd j h
  unfold UKStructPolyT_G
  rcases Nat.lt_or_ge (Dmax sd) 2 with hM | hM
  · have h1 := UKStructPolyT_Dtot_le_one sd hM
    have h2 : Nat.size (Dtot sd) ≤ 1 := Nat.size_le.2 (by omega)
    have h3 : Nat.size (Nat.size (Dtot sd)) ≤ 1 := Nat.size_le.2 (by omega)
    have h4 : j ≤ 2 := by unfold UKStructPolyT_N at hj; omega
    have := UKStructPolyT_ghat_mono x0 h4
    omega
  · set s := Nat.size (Dtot sd)
    have h1 := UKStructPolyT_K_le sd _ hK hM
    have h2 : 2 ^ (3 * j + x0) ≤ 2 ^ x0 * 8 * (2 * s + 1) ^ 3 := by
      have hj' : j ≤ Nat.size s + 1 := hj
      calc 2 ^ (3 * j + x0) = 2 ^ x0 * 8 ^ j := by rw [pow_add, pow_mul]; norm_num; ring
        _ ≤ 2 ^ x0 * 8 ^ (Nat.size s + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hj')
        _ = 2 ^ x0 * 8 * (2 ^ Nat.size s) ^ 3 := by
          rw [pow_succ, ← pow_mul, mul_comm (Nat.size s) 3, pow_mul]; norm_num; ring
        _ ≤ 2 ^ x0 * 8 * (2 * s + 1) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (UKStructPolyT_two_pow_size s) _)
    have h3 : ghat x0 j ≤ 2 ^ x0 * 8 * (2 * s + 1) ^ 3 * (s + 1) :=
      Nat.mul_le_mul h2 (by omega)
    omega

private theorem UKStructPolyT_le_G (x0 : ℕ) (sd : SData) (j : ℕ) (h : jSel x0 sd = some j) (i : ℕ)
    (hi : i ≤ j) : Khat x0 i ≤ UKStructPolyT_G x0 sd ∧ ghat x0 i ≤ UKStructPolyT_G x0 sd := by
  have h1 := UKStructPolyT_ghat_le x0 sd j h
  have h2 := UKStructPolyT_ghat_mono x0 hi
  have h3 := UKStructPolyT_Khat_le_ghat x0 i
  omega

/-! ### A computable form of the root -/

/-- The capped levels at index `min i (N + 1)`. -/
private def UKStructPolyT_cap (x0 : ℕ) (sd : SData) (i : ℕ) : ℕ × ℕ :=
  UKStructPolyT_capK x0 (UKStructPolyT_G x0 sd) (min i (UKStructPolyT_N sd + 1))

private def UKStructPolyT_jSel' (x0 : ℕ) (sd : SData) : Option ℕ :=
  if levLt sd (2 ^ x0) then none
  else some (((List.range (UKStructPolyT_N sd)).find?
    fun i => levLt sd (UKStructPolyT_cap x0 sd (i + 1)).2).getD (UKStructPolyT_N sd))

private theorem UKStructPolyT_jSel_eq (x0 : ℕ) (sd : SData) : UKStructPolyT_jSel' x0 sd = jSel x0 sd := by
  unfold UKStructPolyT_jSel' jSel firstTrue
  rw [show Khat x0 0 = 2 ^ x0 from rfl]
  congr 3
  refine List.find?_congr fun i hi => ?_
  have hi' := List.mem_range.1 hi
  unfold UKStructPolyT_cap
  rw [min_eq_left (by omega), UKStructPolyT_capK_eq]
  exact UKStructPolyT_levLt_min sd _ _ (UKStructPolyT_G_ge x0 sd)

private def UKStructPolyT_KS (x0 : ℕ) (sd : SData) (j : ℕ) : KsRep :=
  (List.range (min j (UKStructPolyT_N sd) + 1)).reverse.map fun i =>
    (List.replicate (UKStructPolyT_cap x0 sd i).2 (),
      List.replicate (min ((UKStructPolyT_cap x0 sd i).1 * (UKStructPolyT_cap x0 sd i).2)
        (UKStructPolyT_G x0 sd)) ())

set_option synthInstance.maxSize 4000 in
private def UKStructPolyT_topRep (x0 : ℕ) (sd : SData) : UNodeRep :=
  (UKStructPolyT_jSel' x0 sd).elim (.inr (.inr (.inl sd.rep)))
    fun j => .inr (.inr (.inr (.inr (.inl (UKStructPolyT_KS x0 sd j, sd.rep)))))

private theorem UKStructPolyT_KS_eq (x0 : ℕ) (sd : SData) (j : ℕ) (h : jSel x0 sd = some j) :
    UKStructPolyT_KS x0 sd j = ksRep (ksU x0 j) := by
  have hj := (UKStructPolyT_jSel_some x0 sd j h).2
  unfold UKStructPolyT_KS ksRep ksU
  rw [List.map_map, min_eq_left hj]
  refine List.map_congr_left fun i hi => ?_
  have hi' : i ≤ j := by simpa [Nat.lt_succ_iff] using hi
  obtain ⟨hK, hg⟩ := UKStructPolyT_le_G x0 sd j h i hi'
  unfold UKStructPolyT_cap
  rw [min_eq_left (by omega), UKStructPolyT_capK_eq, min_eq_left hK]
  simp only [Function.comp, unaryU]
  rw [show 2 ^ (3 * i + x0) * Khat x0 i = ghat x0 i from rfl, min_eq_left hg]

set_option synthInstance.maxSize 4000 in
private theorem UKStructPolyT_top_eq (x0 : ℕ) (sd : SData) :
    (top x0 sd).rep = UKStructPolyT_topRep x0 sd := by
  unfold top UKStructPolyT_topRep
  rw [UKStructPolyT_jSel_eq]
  cases h : jSel x0 sd with
  | none => rfl
  | some j => simp only [Option.elim, UNode.rep, UKStructPolyT_KS_eq x0 sd j h]

/-! ### Polynomial time of the computable form -/

private theorem UKStructPolyT_unaryN : Unary UKStructPolyT_N :=
  Unary.add (UKStructPolyT_unarySize (size' (UKStructPolyT_Dtot PolyT.id'))) (Unary.const 1)

private theorem UKStructPolyT_unaryG (x0 : ℕ) : Unary (UKStructPolyT_G x0) := by
  have hs : Unary fun sd : SData => Nat.size (Dtot sd) := UKStructPolyT_unarySize (UKStructPolyT_Dtot PolyT.id')
  have h2 : Unary fun sd : SData => 2 * Nat.size (Dtot sd) + 1 :=
    Unary.add (Unary.mul (Unary.const 2) hs) (Unary.const 1)
  exact Unary.add (Unary.mul (Unary.mul (Unary.mul (Unary.const _) (Unary.const 8))
    (Unary.mul (Unary.mul h2 h2) h2 |> fun h => PolyT.congr h fun sd => by dsimp only; rw [pow_three, mul_assoc]))
    (Unary.add hs (Unary.const 1))) (Unary.const _)

private theorem UKStructPolyT_capP (x0 : ℕ) : PolyT fun q : SData × ℕ => UKStructPolyT_cap x0 q.1 q.2 := by
  have hG : PolyT fun q : SData × ℕ => UKStructPolyT_G x0 q.1 :=
    (Unary.poly (UKStructPolyT_unaryG x0)).comp (by fun_prop)
  obtain ⟨t, ht, htm, hlt⟩ := len_bound hG
  have hGp : PolyT fun p : (SData × ℕ) × (ℕ × ℕ) × ℕ => UKStructPolyT_G x0 p.1.1 :=
    (Unary.poly (UKStructPolyT_unaryG x0)).comp (by fun_prop)
  have hl : Unary fun q : SData × ℕ => min q.2 (UKStructPolyT_N q.1 + 1) :=
    Unary.of_le (Unary.add (UKStructPolyT_unaryN.comp (by fun_prop)) (Unary.const 1))
      (min' (by fun_prop) (add ((Unary.poly UKStructPolyT_unaryN).comp (by fun_prop)) (const 1)))
      fun _ => min_le_right _ _
  have h := foldl_add (l := fun q : SData × ℕ => List.range (min q.2 (UKStructPolyT_N q.1 + 1)))
    (a := fun q => (2 ^ x0, min (2 ^ x0) (UKStructPolyT_G x0 q.1)))
    (g := fun q st _ => (8 * st.1, min ((st.1 * st.2) ^ 2) (UKStructPolyT_G x0 q.1)))
    (range hl) (prodMk (const _) (min' (const _) hG))
    (prodMk (mul (const 8) (by fun_prop)) (min' (pow_const (by fun_prop) 2) hGp))
    ⟨fun n => t n + len (8 : ℕ), ht.add (PB.const _), fun q c e _ => by
      obtain ⟨c1, c2⟩ := c
      show len (8 * c1, min ((c1 * c2) ^ 2) (UKStructPolyT_G x0 q.1)) ≤ len (c1, c2) + (t (len q) + len (8 : ℕ))
      have h1 := len_mul_le 8 c1
      have h2 := len_nat_mono (min_le_right ((c1 * c2) ^ 2) (UKStructPolyT_G x0 q.1))
      have h3 := hlt q
      rw [len_pair, len_pair]
      omega⟩
  exact h.congr fun q => rfl

private theorem UKStructPolyT_jSelP (x0 : ℕ) : PolyT (UKStructPolyT_jSel' x0) := by
  have hc := UKStructPolyT_capP x0
  have hp : PolyT fun q : SData × ℕ => levLt q.1 (UKStructPolyT_cap x0 q.1 (q.2 + 1)).2 :=
    UKStructPolyT_levLt (by fun_prop) (snd (hc.comp (g := fun q : SData × ℕ => (q.1, q.2 + 1)) (by fun_prop)))
  have hN : PolyT UKStructPolyT_N := Unary.poly UKStructPolyT_unaryN
  have hf : PolyT fun sd : SData => ((List.range (UKStructPolyT_N sd)).find?
      fun i => levLt sd (UKStructPolyT_cap x0 sd (i + 1)).2).getD (UKStructPolyT_N sd) :=
    optionGetD (find? (f := fun sd i => levLt sd (UKStructPolyT_cap x0 sd (i + 1)).2) hp
      (range UKStructPolyT_unaryN)) hN
  unfold UKStructPolyT_jSel'
  exact ite' (decide_eq_true (UKStructPolyT_levLt PolyT.id' (const _))) (const none) (some' hf)

private theorem UKStructPolyT_KSP (x0 : ℕ) : PolyT fun p : SData × ℕ => UKStructPolyT_KS x0 p.1 p.2 := by
  have hc := UKStructPolyT_capP x0
  have hG : Unary fun q : (SData × ℕ) × ℕ => UKStructPolyT_G x0 q.1.1 :=
    (UKStructPolyT_unaryG x0).comp (by fun_prop)
  have hc' : PolyT fun q : (SData × ℕ) × ℕ => UKStructPolyT_cap x0 q.1.1 q.2 :=
    hc.comp (g := fun q : (SData × ℕ) × ℕ => (q.1.1, q.2)) (by fun_prop)
  have h1 : Unary fun q : (SData × ℕ) × ℕ => (UKStructPolyT_cap x0 q.1.1 q.2).2 :=
    Unary.of_le hG (snd hc') fun q => by
      unfold UKStructPolyT_cap; rw [UKStructPolyT_capK_eq]; exact min_le_right _ _
  have h2 : Unary fun q : (SData × ℕ) × ℕ =>
      min ((UKStructPolyT_cap x0 q.1.1 q.2).1 * (UKStructPolyT_cap x0 q.1.1 q.2).2) (UKStructPolyT_G x0 q.1.1) :=
    Unary.of_le hG (min' (mul (fst hc') (snd hc')) (Unary.poly hG)) fun _ => min_le_right _ _
  have hl : Unary fun p : SData × ℕ => min p.2 (UKStructPolyT_N p.1) + 1 :=
    Unary.add (Unary.of_le (UKStructPolyT_unaryN.comp (by fun_prop))
      (min' (by fun_prop) ((Unary.poly UKStructPolyT_unaryN).comp (by fun_prop)))
      fun _ => min_le_right _ _) (Unary.const 1)
  unfold UKStructPolyT_KS
  exact map (f := fun (p : SData × ℕ) i =>
    (List.replicate (UKStructPolyT_cap x0 p.1 i).2 (),
      List.replicate (min ((UKStructPolyT_cap x0 p.1 i).1 * (UKStructPolyT_cap x0 p.1 i).2)
        (UKStructPolyT_G x0 p.1)) ())) (prodMk h1 h2) (reverse (range hl))

set_option synthInstance.maxSize 4000 in
private theorem UKStructPolyT_topRepP (x0 : ℕ) : PolyT (UKStructPolyT_topRep x0) := by
  have hK := UKStructPolyT_KSP x0
  have hr : PolyT fun p : SData × ℕ => p.1.rep := UKStructPolyT_rep.comp (by fun_prop)
  unfold UKStructPolyT_topRep
  exact optionElim (UKStructPolyT_jSelP x0) (inr' (inr' (inl' UKStructPolyT_rep)))
    (inr' (inr' (inr' (inr' (inl' (prodMk hK hr))))))

set_option synthInstance.maxSize 4000 in
private theorem UKStructPolyT_topP (x0 : ℕ) : PolyT (top x0) :=
  PolyT.of_wd (UKStructPolyT_topRepP x0) id (fun _ => rfl)
    (fun sd => by show wd (top x0 sd).rep = _; rw [UKStructPolyT_top_eq]; rfl)

end UKStructPolyT

namespace UKStructPolyT

open Groundwork.PolyT RingCSP.Alg.PolyTProto

/-! ### Truncated sums over ranges -/

private theorem UKStructPolyT_range_split (L j : ℕ) :
    List.range (L + j) = List.range L ++ (List.range j).map (L + ·) := List.range_add

private theorem UKStructPolyT_sum_trunc {f : ℕ → ℕ} {L : ℕ} (h : ∀ c, L ≤ c → f c = 0) (c : ℕ) :
    ((List.range c).map f).sum = ((List.range (min c L)).map f).sum := by
  rcases Nat.le_total c L with hc | hc
  · rw [Nat.min_eq_left hc]
  · rw [Nat.min_eq_right hc]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hc
    rw [UKStructPolyT_range_split, List.map_append, List.sum_append, List.map_map]
    have : ((List.range j).map (f ∘ (L + ·))).sum = 0 := by
      rw [List.sum_eq_zero_iff]
      intro x hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact h _ (Nat.le_add_right _ _)
    omega

private theorem UKStructPolyT_flatMap_trunc {β : Type} {g : ℕ → List β} {L m : ℕ}
    (h : ∀ c, L ≤ c → g c = []) (hm : L ≤ m) :
    (List.range m).flatMap g = (List.range L).flatMap g := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [UKStructPolyT_range_split, List.flatMap_append]
  have : ((List.range j).map (L + ·)).flatMap g = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact h _ (Nat.le_add_right _ _)
  rw [this, List.append_nil]

/-! ### Padded orders -/

private theorem UKStructPolyT_getD_pad (A : List (List ℕ)) (j c : ℕ) :
    (A ++ List.replicate j []).getD c [] = A.getD c [] := by
  rcases Nat.lt_or_ge c A.length with h | h
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h, List.getElem?_eq_none h,
      List.getElem?_replicate]
    split_ifs <;> rfl

private theorem UKStructPolyT_arOf_pad (A : List (List ℕ)) (j : ℕ) :
    arOf (A ++ List.replicate j []) = arOf A := by
  funext c; unfold arOf; rw [UKStructPolyT_getD_pad]

private theorem UKStructPolyT_arOf_out (A : List (List ℕ)) (c : ℕ) (h : A.length ≤ c) :
    arOf A c = 0 := by
  unfold arOf; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

/-- The truncated `conBase`. -/
private def UKStructPolyT_cb (A : List (List ℕ)) (c : ℕ) : ℕ :=
  ((List.range (min c A.length)).map (arOf A)).sum

private theorem UKStructPolyT_conBase (A : List (List ℕ)) (c : ℕ) :
    conBase A c = UKStructPolyT_cb A c :=
  UKStructPolyT_sum_trunc (fun c h => UKStructPolyT_arOf_out A c h) c

/-- The truncated `bondBase`. -/
private def UKStructPolyT_bb (n : ℕ) (A : List (List ℕ)) (c : ℕ) : ℕ :=
  n + ((List.range (min c A.length)).map fun c' => arOf A c' - 1).sum

private theorem UKStructPolyT_bondBase (n : ℕ) (A : List (List ℕ)) (c : ℕ) :
    bondBase n A c = UKStructPolyT_bb n A c := by
  unfold bondBase UKStructPolyT_bb
  rw [UKStructPolyT_sum_trunc (L := A.length) (fun c h => by rw [UKStructPolyT_arOf_out A c h]) c]

/-! ### The shape data of `S⁺` without the padding -/

/-- `plusSData` over the unpadded orders. -/
private def UKStructPolyT_plus (sd : SData) (p : ℕ) (A : List (List ℕ)) : SData :=
  ⟨sd.n + ((List.range A.length).map fun c => arOf A c - 1).sum,
    ((List.range A.length).map (arOf A)).sum,
    sd.dom ++ List.replicate ((List.range A.length).map fun c => arOf A c - 1).sum p,
    (List.range A.length).flatMap fun c => (List.range (arOf A c)).map fun i =>
      [(A.getD c []).getD i 0] ++
        (if 1 ≤ i ∧ i < arOf A c then [UKStructPolyT_bb sd.n A c + i - 1] else []) ++
        (if i + 1 < arOf A c then [UKStructPolyT_bb sd.n A c + i] else [])⟩

private theorem UKStructPolyT_plus_eq (sd : SData) (p : ℕ) (A : List (List ℕ)) (j : ℕ)
    (h : A.length ≤ sd.m) :
    plusSData sd p (A ++ List.replicate j []) = UKStructPolyT_plus sd p A := by
  have hb : ∀ c, bondBase sd.n (A ++ List.replicate j []) c = UKStructPolyT_bb sd.n A c := by
    intro c; rw [← UKStructPolyT_bondBase]; unfold bondBase; rw [UKStructPolyT_arOf_pad]
  have h1 : ((List.range sd.m).map fun c => arOf A c - 1).sum =
      ((List.range A.length).map fun c => arOf A c - 1).sum := by
    rw [UKStructPolyT_sum_trunc (L := A.length)
      (fun c hc => by rw [UKStructPolyT_arOf_out A c hc]) sd.m, Nat.min_eq_right h]
  have h2 : ((List.range sd.m).map (arOf A)).sum = ((List.range A.length).map (arOf A)).sum := by
    rw [UKStructPolyT_sum_trunc (L := A.length)
      (fun c hc => by rw [UKStructPolyT_arOf_out A c hc]) sd.m, Nat.min_eq_right h]
  unfold plusSData UKStructPolyT_plus
  simp only [UKStructPolyT_arOf_pad, UKStructPolyT_getD_pad, hb, h1, h2]
  rw [UKStructPolyT_flatMap_trunc (L := A.length) (fun c hc => by
    rw [UKStructPolyT_arOf_out A c hc]; rfl) h]

/-! ### Splitting -/

private theorem UKStructPolyT_splitLens_pad (ks l : List ℕ) (j : ℕ) :
    splitLens (ks ++ List.replicate j 0) l = splitLens ks l ++ List.replicate j [] := by
  induction ks generalizing l with
  | nil =>
    simp only [List.nil_append, splitLens]
    induction j generalizing l with
    | zero => rfl
    | succ j ih => simp [List.replicate_succ, splitLens, ih]
  | cons k ks ih => simp [splitLens, ih]

private theorem UKStructPolyT_range_scope (sd : SData) (h : sd.sc.length ≤ sd.m) :
    (List.range sd.m).map (fun c => (sd.scope c).length) =
      sd.sc.map List.length ++ List.replicate (sd.m - sd.sc.length) 0 := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, SData.scope]
    rcases Nat.lt_or_ge i sd.sc.length with hi | hi
    · rw [List.getElem_append_left (by simpa using hi)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    · rw [List.getElem_append_right (by simpa using hi)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

/-- The position of `p` in a description. -/
private def UKStructPolyT_k0 (sd : SData) : ℕ := 2 + sd.n + (sd.m + (sd.sc.map List.length).sum)

/-- The unpadded orders of a description. -/
private def UKStructPolyT_ordsT (l : List ℕ) : List (List ℕ) :=
  splitLens ((parseShape l).sc.map List.length) (l.drop (UKStructPolyT_k0 (parseShape l) + 1))

private theorem UKStructPolyT_sc_le (l : List ℕ) : (parseShape l).sc.length ≤ (parseShape l).m := by
  unfold parseShape; exact List.length_take_le _ _

private theorem UKStructPolyT_mpsParse (l : List ℕ) :
    mpsParse l = (parseShape l, l.getD (UKStructPolyT_k0 (parseShape l)) 0,
      UKStructPolyT_ordsT l ++ List.replicate ((parseShape l).m - (parseShape l).sc.length) []) := by
  have hr := UKStructPolyT_range_scope (parseShape l) (UKStructPolyT_sc_le l)
  have hs : ((List.range (parseShape l).m).map fun c => ((parseShape l).scope c).length + 1).sum =
      (parseShape l).m + ((parseShape l).sc.map List.length).sum := by
    have e : ((List.range (parseShape l).m).map fun c => ((parseShape l).scope c).length + 1) =
        ((List.range (parseShape l).m).map fun c => ((parseShape l).scope c).length).map (· + 1) := by
      simp [List.map_map, Function.comp_def]
    have hsum : ∀ L : List (List ℕ),
        (L.map ((fun x => x + 1) ∘ List.length)).sum = (L.map List.length).sum + L.length := by
      intro L; induction L with
      | nil => rfl
      | cons a L ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih,
          Function.comp_apply]; omega
    have := UKStructPolyT_sc_le l
    rw [e, hr]
    simp [hsum]
    omega
  unfold mpsParse UKStructPolyT_ordsT UKStructPolyT_k0
  simp only [hs, hr, UKStructPolyT_splitLens_pad]

/-! ### Constraint numbers -/

private theorem UKStructPolyT_cb_out (A : List (List ℕ)) (c : ℕ) (h : A.length ≤ c) :
    UKStructPolyT_cb A c = UKStructPolyT_cb A A.length := by
  unfold UKStructPolyT_cb; rw [Nat.min_eq_right h, Nat.min_self]

/-- The number of constraints `c` with `conBase ≤ k`. -/
private def UKStructPolyT_cnt (A : List (List ℕ)) (j k : ℕ) : ℕ :=
  ((List.range A.length).filter fun c => decide (UKStructPolyT_cb A c ≤ k)).length +
    (if UKStructPolyT_cb A A.length ≤ k then j else 0)

/-- `translQ` over the unpadded orders. -/
private def UKStructPolyT_tq (A : List (List ℕ)) (j : ℕ) (q : UO) : List ℕ :=
  [5, UKStructPolyT_cnt A j q.1 - 1, q.1 - UKStructPolyT_cb A (UKStructPolyT_cnt A j q.1 - 1),
    if (1 ≤ q.1 - UKStructPolyT_cb A (UKStructPolyT_cnt A j q.1 - 1) ∧
        q.1 - UKStructPolyT_cb A (UKStructPolyT_cnt A j q.1 - 1) < arOf A (UKStructPolyT_cnt A j q.1 - 1))
      then q.2.getD 1 0 else 0,
    q.2.getD 0 0,
    if q.1 - UKStructPolyT_cb A (UKStructPolyT_cnt A j q.1 - 1) + 1 < arOf A (UKStructPolyT_cnt A j q.1 - 1)
      then q.2.getD (if (1 ≤ q.1 - UKStructPolyT_cb A (UKStructPolyT_cnt A j q.1 - 1) ∧
        q.1 - UKStructPolyT_cb A (UKStructPolyT_cnt A j q.1 - 1) < arOf A (UKStructPolyT_cnt A j q.1 - 1))
          then 2 else 1) 0 else 0]

private theorem UKStructPolyT_conOf (A : List (List ℕ)) (j k : ℕ) :
    conOf (A ++ List.replicate j []) k = (UKStructPolyT_cnt A j k - 1,
      k - UKStructPolyT_cb A (UKStructPolyT_cnt A j k - 1)) := by
  have hc : ∀ c, conBase (A ++ List.replicate j []) c = UKStructPolyT_cb A c := by
    intro c; rw [← UKStructPolyT_conBase]; unfold conBase; rw [UKStructPolyT_arOf_pad]
  have hcnt : ((List.range (A ++ List.replicate j []).length).filter
      fun c => decide (UKStructPolyT_cb A c ≤ k)).length = UKStructPolyT_cnt A j k := by
    simp only [List.length_append, List.length_replicate]
    rw [UKStructPolyT_range_split, List.filter_append, List.length_append]
    unfold UKStructPolyT_cnt
    congr 1
    have e : ∀ x ∈ (List.range j).map (A.length + ·),
        UKStructPolyT_cb A x = UKStructPolyT_cb A A.length := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact UKStructPolyT_cb_out A _ (Nat.le_add_right _ _)
    split_ifs with hk
    · rw [List.filter_eq_self.2 (fun x hx => by simp [e x hx, hk])]; simp
    · rw [List.filter_eq_nil_iff.2 (fun x hx => by simp [e x hx, hk])]; rfl
  unfold conOf
  simp only [hc, hcnt]

private theorem UKStructPolyT_translQ (A : List (List ℕ)) (j : ℕ) (q : UO) :
    translQ (A ++ List.replicate j []) q = UKStructPolyT_tq A j q := by
  unfold translQ UKStructPolyT_tq
  simp only [UKStructPolyT_conOf, UKStructPolyT_arOf_pad, decide_eq_true_eq]

/-! ### Reading the instructions as chunks -/

/-- The number of arguments read after the opcode `a`. -/
private def UKStructPolyT_need (sd : SData) (a : ℕ) (l : List ℕ) : ℕ :=
  if a ≤ 1 then 0 else if a = 2 then 1 else if a ≤ 4 then 2 else (sd.scope (l.headD 0)).length + 1

/-- Whether the opcode `a` starts an instruction. -/
private def UKStructPolyT_ok (a : ℕ) (l : List ℕ) : Bool :=
  decide (a ≤ 5) && decide ((if a ≤ 1 then 0 else if a = 2 then 1 else if a ≤ 4 then 2 else 1) ≤ l.length)

/-- One step: cut the next instruction off. -/
private def UKStructPolyT_cstep (sd : SData) :
    List (List ℕ) × List ℕ → List (List ℕ) × List ℕ
  | (acc, []) => (acc, [])
  | (acc, a :: l) =>
    if UKStructPolyT_ok a l then
      (acc ++ [(a :: l).take (UKStructPolyT_need sd a l + 1)], (a :: l).drop (UKStructPolyT_need sd a l + 1))
    else (acc, l)

/-- The translation of a chunk. -/
private def UKStructPolyT_tchunk (A : List (List ℕ)) (j : ℕ) (ch : List ℕ) : List ℕ :=
  if ch.headD 0 = 5 then UKStructPolyT_tq A j (ch.getD 1 0, ch.drop 2) else ch

private theorem UKStructPolyT_parse_nil (sd : SData) (f : ℕ) : parseInstrs sd f [] = [] := by
  cases f <;> rfl

private theorem UKStructPolyT_iter (sd : SData) (A : List (List ℕ)) (j : ℕ) :
    ∀ (f : ℕ) (acc : List (List ℕ)) (l : List ℕ),
    ((UKStructPolyT_cstep sd)^[f] (acc, l)).1.flatMap (UKStructPolyT_tchunk A j) =
      acc.flatMap (UKStructPolyT_tchunk A j) ++
        (parseInstrs sd f l).flatMap (translWr (A ++ List.replicate j []))
  | 0, acc, l => by simp [parseInstrs]
  | f + 1, acc, [] => by
    rw [Function.iterate_succ_apply]
    simp only [UKStructPolyT_cstep]
    rw [UKStructPolyT_iter sd A j f acc [], UKStructPolyT_parse_nil, UKStructPolyT_parse_nil]
  | f + 1, acc, a :: l => by
    rw [Function.iterate_succ_apply]
    rcases a with _ | _ | _ | _ | _ | _ | a
    · simp [UKStructPolyT_cstep, UKStructPolyT_ok, UKStructPolyT_need, parseInstrs,
        UKStructPolyT_iter sd A j f, UKStructPolyT_tchunk, translWr, onats]
    · simp [UKStructPolyT_cstep, UKStructPolyT_ok, UKStructPolyT_need, parseInstrs,
        UKStructPolyT_iter sd A j f, UKStructPolyT_tchunk, translWr, onats]
    · rcases l with _ | ⟨i, l⟩
      · simp [UKStructPolyT_cstep, UKStructPolyT_ok, UKStructPolyT_need, parseInstrs,
          UKStructPolyT_iter sd A j f, UKStructPolyT_parse_nil]
      · simp [UKStructPolyT_cstep, UKStructPolyT_ok, UKStructPolyT_need, parseInstrs,
          UKStructPolyT_iter sd A j f, UKStructPolyT_tchunk, translWr, onats]
    · rcases l with _ | ⟨i, _ | ⟨i', l⟩⟩
      · simp [UKStructPolyT_cstep, UKStructPolyT_ok, UKStructPolyT_need, parseInstrs,
          UKStructPolyT_iter sd A j f, UKStructPolyT_parse_nil]
      · simp [UKStructPolyT_cstep, UKStructPolyT_ok, UKStructPolyT_need, parseInstrs,
          UKStructPolyT_iter sd A j f, UKStructPolyT_parse_nil]
      · simp [UKStructPolyT_cstep, UKStructPolyT_ok, UKStructPolyT_need, parseInstrs,
          UKStructPolyT_iter sd A j f, UKStructPolyT_tchunk, translWr, onats]
    · rcases l with _ | ⟨i, _ | ⟨i', l⟩⟩
      · simp [UKStructPolyT_cstep, UKStructPolyT_ok, UKStructPolyT_need, parseInstrs,
          UKStructPolyT_iter sd A j f, UKStructPolyT_parse_nil]
      · simp [UKStructPolyT_cstep, UKStructPolyT_ok, UKStructPolyT_need, parseInstrs,
          UKStructPolyT_iter sd A j f, UKStructPolyT_parse_nil]
      · simp [UKStructPolyT_cstep, UKStructPolyT_ok, UKStructPolyT_need, parseInstrs,
          UKStructPolyT_iter sd A j f, UKStructPolyT_tchunk, translWr, onats]
    · rcases l with _ | ⟨k, l⟩
      · simp [UKStructPolyT_cstep, UKStructPolyT_ok, UKStructPolyT_need, parseInstrs,
          UKStructPolyT_iter sd A j f, UKStructPolyT_parse_nil]
      · simp [UKStructPolyT_cstep, UKStructPolyT_ok, UKStructPolyT_need, parseInstrs,
          UKStructPolyT_iter sd A j f, UKStructPolyT_tchunk, translWr, UKStructPolyT_translQ]
    · have h6 : UKStructPolyT_ok (a + 1 + 1 + 1 + 1 + 1 + 1) l = false := by
        simp [UKStructPolyT_ok]
      simp only [UKStructPolyT_cstep, h6, Bool.false_eq_true, ite_false]
      rw [UKStructPolyT_iter sd A j f]
      rfl

private theorem UKStructPolyT_foldl_iter {β γ : Type} (h : γ → γ) :
    ∀ (L : List β) (s : γ), L.foldl (fun s _ => h s) s = h^[L.length] s
  | [], _ => rfl
  | _ :: L, s => by
    rw [List.foldl_cons, UKStructPolyT_foldl_iter h L, List.length_cons, Function.iterate_succ_apply]

/-! ### Polynomial time: shape data and orders -/

private theorem UKStructPolyT_ofRep {α : Type} [Enc α] {sd : α → SData}
    (h : PolyT fun x => (sd x).rep) : PolyT sd :=
  PolyT.of_wd h id (fun _ => rfl) (fun _ => rfl)

private theorem UKStructPolyT_parseShapeP : PolyT parseShape := by
  have h : PolyT fun l : List ℕ => (parseShape l).rep := by
    unfold parseShape SData.rep
    have := UKStructPolyT_parseScopes
    fun_prop
  exact UKStructPolyT_ofRep h

private theorem UKStructPolyT_sum_map_le (l : List ℕ) (f g : ℕ → ℕ) (h : ∀ x, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (h a) ih

private theorem UKStructPolyT_arOf_range (A : List (List ℕ)) :
    (List.range A.length).map (arOf A) = A.map List.length := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map] at h2
    simp [arOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

private theorem UKStructPolyT_nb_le (A : List (List ℕ)) :
    ((List.range A.length).map fun c => arOf A c - 1).sum ≤ A.flatten.length := by
  calc _ ≤ ((List.range A.length).map (arOf A)).sum :=
        UKStructPolyT_sum_map_le _ _ _ fun _ => Nat.sub_le _ _
    _ = A.flatten.length := by rw [UKStructPolyT_arOf_range, List.length_flatten]

private theorem UKStructPolyT_arOfP : PolyT fun p : List (List ℕ) × ℕ => arOf p.1 p.2 := by
  unfold arOf; fun_prop

private theorem UKStructPolyT_arOfU : Unary fun p : List (List ℕ) × ℕ => arOf p.1 p.2 := by
  unfold arOf; exact Unary.of_length (by fun_prop)

private theorem UKStructPolyT_minU : Unary fun p : List (List ℕ) × ℕ => min p.2 p.1.length :=
  Unary.of_le (Unary.of_length (by fun_prop)) (by fun_prop) fun _ => min_le_right _ _

private theorem UKStructPolyT_cbP : PolyT fun p : List (List ℕ) × ℕ => UKStructPolyT_cb p.1 p.2 := by
  unfold UKStructPolyT_cb
  exact sum (map (f := fun (p : List (List ℕ) × ℕ) c => arOf p.1 c)
    (UKStructPolyT_arOfP.comp (g := fun p : (List (List ℕ) × ℕ) × ℕ => (p.1.1, p.2)) (by fun_prop))
    (range UKStructPolyT_minU))

private theorem UKStructPolyT_bbP :
    PolyT fun p : ℕ × List (List ℕ) × ℕ => UKStructPolyT_bb p.1 p.2.1 p.2.2 := by
  unfold UKStructPolyT_bb
  have h := sum (map (f := fun (p : ℕ × List (List ℕ) × ℕ) c => arOf p.2.1 c - 1)
    (sub (UKStructPolyT_arOfP.comp (g := fun p : (ℕ × List (List ℕ) × ℕ) × ℕ => (p.1.2.1, p.2))
      (by fun_prop)) (const 1))
    (range (UKStructPolyT_minU.comp (h := fun p : ℕ × List (List ℕ) × ℕ => (p.2.1, p.2.2)) (by fun_prop))))
  exact add (by fun_prop) h

private theorem UKStructPolyT_plusP :
    PolyT fun q : SData × ℕ × List (List ℕ) => UKStructPolyT_plus q.1 q.2.1 q.2.2 := by
  have hR : PolyT fun q : SData × ℕ × List (List ℕ) => List.range q.2.2.length :=
    range (Unary.of_length (by fun_prop))
  have hnb : PolyT fun q : SData × ℕ × List (List ℕ) =>
      ((List.range q.2.2.length).map fun c => arOf q.2.2 c - 1).sum :=
    sum (map (f := fun (q : SData × ℕ × List (List ℕ)) c => arOf q.2.2 c - 1)
      (sub (UKStructPolyT_arOfP.comp (g := fun p : (SData × ℕ × List (List ℕ)) × ℕ => (p.1.2.2, p.2))
        (by fun_prop)) (const 1)) hR)
  have hm : PolyT fun q : SData × ℕ × List (List ℕ) => ((List.range q.2.2.length).map (arOf q.2.2)).sum :=
    sum (map (f := fun (q : SData × ℕ × List (List ℕ)) c => arOf q.2.2 c)
      (UKStructPolyT_arOfP.comp (g := fun p : (SData × ℕ × List (List ℕ)) × ℕ => (p.1.2.2, p.2))
        (by fun_prop)) hR)
  have hnbU : Unary fun q : SData × ℕ × List (List ℕ) =>
      ((List.range q.2.2.length).map fun c => arOf q.2.2 c - 1).sum :=
    Unary.of_le (Unary.of_length (w := fun q : SData × ℕ × List (List ℕ) => q.2.2.flatten) (by fun_prop))
      hnb fun q => UKStructPolyT_nb_le q.2.2
  have hrep : PolyT fun q : SData × ℕ × List (List ℕ) =>
      List.replicate (((List.range q.2.2.length).map fun c => arOf q.2.2 c - 1).sum) q.2.1 := by
    have := map (f := fun (q : SData × ℕ × List (List ℕ)) (_ : Unit) => q.2.1) (by fun_prop) hnbU
    exact this.congr fun q => by simp
  have hn : PolyT fun q : SData × ℕ × List (List ℕ) => q.1.n :=
    (fst (UKStructPolyT_rep.comp (fst id'))).congr fun _ => rfl
  have hdom : PolyT fun q : SData × ℕ × List (List ℕ) => q.1.dom := UKStructPolyT_dom (fst id')
  have hA : PolyT fun r : ((SData × ℕ × List (List ℕ)) × ℕ) × ℕ => arOf r.1.1.2.2 r.1.2 :=
    UKStructPolyT_arOfP.comp (g := fun r : ((SData × ℕ × List (List ℕ)) × ℕ) × ℕ => (r.1.1.2.2, r.1.2))
      (by fun_prop)
  have hB : PolyT fun r : ((SData × ℕ × List (List ℕ)) × ℕ) × ℕ =>
      UKStructPolyT_bb r.1.1.1.n r.1.1.2.2 r.1.2 :=
    UKStructPolyT_bbP.comp (g := fun r : ((SData × ℕ × List (List ℕ)) × ℕ) × ℕ =>
      (r.1.1.1.n, r.1.1.2.2, r.1.2)) (prodMk (hn.comp (by fun_prop)) (by fun_prop))
  have hbody : PolyT fun r : ((SData × ℕ × List (List ℕ)) × ℕ) × ℕ =>
      [(r.1.1.2.2.getD r.1.2 []).getD r.2 0] ++
        (if 1 ≤ r.2 ∧ r.2 < arOf r.1.1.2.2 r.1.2 then [UKStructPolyT_bb r.1.1.1.n r.1.1.2.2 r.1.2 + r.2 - 1]
          else []) ++
        (if r.2 + 1 < arOf r.1.1.2.2 r.1.2 then [UKStructPolyT_bb r.1.1.1.n r.1.1.2.2 r.1.2 + r.2] else []) := by
    fun_prop
  have hin : PolyT fun p : (SData × ℕ × List (List ℕ)) × ℕ =>
      (List.range (arOf p.1.2.2 p.2)).map fun i =>
        [(p.1.2.2.getD p.2 []).getD i 0] ++
          (if 1 ≤ i ∧ i < arOf p.1.2.2 p.2 then [UKStructPolyT_bb p.1.1.n p.1.2.2 p.2 + i - 1] else []) ++
          (if i + 1 < arOf p.1.2.2 p.2 then [UKStructPolyT_bb p.1.1.n p.1.2.2 p.2 + i] else []) :=
    map (f := fun (p : (SData × ℕ × List (List ℕ)) × ℕ) i =>
        [(p.1.2.2.getD p.2 []).getD i 0] ++
          (if 1 ≤ i ∧ i < arOf p.1.2.2 p.2 then [UKStructPolyT_bb p.1.1.n p.1.2.2 p.2 + i - 1] else []) ++
          (if i + 1 < arOf p.1.2.2 p.2 then [UKStructPolyT_bb p.1.1.n p.1.2.2 p.2 + i] else []))
      hbody (range (UKStructPolyT_arOfU.comp (h := fun p : (SData × ℕ × List (List ℕ)) × ℕ => (p.1.2.2, p.2))
        (by fun_prop)))
  have hsc := flatMap (f := fun (q : SData × ℕ × List (List ℕ)) c =>
      (List.range (arOf q.2.2 c)).map fun i =>
        [(q.2.2.getD c []).getD i 0] ++
          (if 1 ≤ i ∧ i < arOf q.2.2 c then [UKStructPolyT_bb q.1.n q.2.2 c + i - 1] else []) ++
          (if i + 1 < arOf q.2.2 c then [UKStructPolyT_bb q.1.n q.2.2 c + i] else [])) hin hR
  refine UKStructPolyT_ofRep ((prodMk (add hn hnb) (prodMk hm (prodMk (append hdom hrep) hsc))).congr
    fun q => rfl)

/-! ### Polynomial time: splitting and the word -/

private theorem UKStructPolyT_len_cut {β : Type} [Enc β] (acc : List (List β)) (l : List β) (r : ℕ) :
    len (acc ++ [l.take r], l.drop r) ≤ len (acc, l) + 4 := by
  have h1 := len_append acc [l.take r]
  have h2 := len_append (l.take r) (l.drop r)
  rw [List.take_append_drop] at h2
  simp only [len_pair, len_cons, len_nil] at *
  omega

private theorem UKStructPolyT_split_foldl (ks : List ℕ) :
    ∀ (acc : List (List ℕ)) (l : List ℕ),
    (ks.foldl (fun st k => (st.1 ++ [st.2.take k], st.2.drop k)) (acc, l)).1 = acc ++ splitLens ks l := by
  induction ks with
  | nil => intro acc l; simp [splitLens]
  | cons k ks ih => intro acc l; simp [splitLens, ih]

private theorem UKStructPolyT_splitLens_length (ks l : List ℕ) : (splitLens ks l).length = ks.length := by
  induction ks generalizing l with
  | nil => rfl
  | cons k ks ih => simp [splitLens, ih]

private theorem UKStructPolyT_splitLensP : PolyT fun p : List ℕ × List ℕ => splitLens p.1 p.2 := by
  have h := foldl_add (l := fun p : List ℕ × List ℕ => p.1) (a := fun p => (([] : List (List ℕ)), p.2))
    (g := fun _ st k => (st.1 ++ [st.2.take k], st.2.drop k)) (by fun_prop) (by fun_prop) (by fun_prop)
    ⟨fun _ => 4, PB.const 4, fun x c e _ => UKStructPolyT_len_cut c.1 c.2 e⟩
  exact (fst h).congr fun p => by rw [UKStructPolyT_split_foldl]; rfl

private theorem UKStructPolyT_k0P : PolyT UKStructPolyT_k0 := by
  have hn : PolyT fun sd : SData => sd.n := (fst UKStructPolyT_rep).congr fun _ => rfl
  have hm := UKStructPolyT_m (PolyT.id' (α := SData))
  have hs := UKStructPolyT_sc (PolyT.id' (α := SData))
  unfold UKStructPolyT_k0
  fun_prop

private theorem UKStructPolyT_ordsTP : PolyT UKStructPolyT_ordsT := by
  have hp := UKStructPolyT_parseShapeP
  have hs := UKStructPolyT_sc hp
  have hk := UKStructPolyT_k0P.comp hp
  unfold UKStructPolyT_ordsT
  exact UKStructPolyT_splitLensP.comp (g := fun l : List ℕ => ((parseShape l).sc.map List.length,
    l.drop (UKStructPolyT_k0 (parseShape l) + 1))) (by fun_prop)

private theorem UKStructPolyT_ordsT_le (l : List ℕ) :
    (UKStructPolyT_ordsT l).length ≤ (parseShape l).m := by
  unfold UKStructPolyT_ordsT
  rw [UKStructPolyT_splitLens_length, List.length_map]
  exact UKStructPolyT_sc_le l

private theorem UKStructPolyT_word1 (w : List Bool) :
    (plusOfWord w).1 = UKStructPolyT_plus (parseShape (RingCSP.Group3.decNats w))
      ((RingCSP.Group3.decNats w).getD (UKStructPolyT_k0 (parseShape (RingCSP.Group3.decNats w))) 0)
      (UKStructPolyT_ordsT (RingCSP.Group3.decNats w)) := by
  unfold plusOfWord
  simp only [UKStructPolyT_mpsParse]
  exact UKStructPolyT_plus_eq _ _ _ _ (UKStructPolyT_ordsT_le _)

private theorem UKStructPolyT_word2 (w : List Bool) :
    (plusOfWord w).2 = UKStructPolyT_ordsT (RingCSP.Group3.decNats w) ++
      List.replicate ((parseShape (RingCSP.Group3.decNats w)).m -
        (parseShape (RingCSP.Group3.decNats w)).sc.length) [] := by
  unfold plusOfWord
  simp only [UKStructPolyT_mpsParse]

private theorem UKStructPolyT_word1P : PolyT fun w : List Bool => (plusOfWord w).1 := by
  have hl := RingCSP.Group3.decNats_polyT
  have hp := UKStructPolyT_parseShapeP.comp hl
  have hk := UKStructPolyT_k0P.comp hp
  have ho := UKStructPolyT_ordsTP.comp hl
  refine (UKStructPolyT_plusP.comp (g := fun w : List Bool => (parseShape (RingCSP.Group3.decNats w),
      (RingCSP.Group3.decNats w).getD (UKStructPolyT_k0 (parseShape (RingCSP.Group3.decNats w))) 0,
      UKStructPolyT_ordsT (RingCSP.Group3.decNats w))) (by fun_prop)).congr fun w => ?_
  exact (UKStructPolyT_word1 w).symm

/-! ### Polynomial time: the translation -/

private theorem UKStructPolyT_cntP :
    PolyT fun r : List (List ℕ) × ℕ × ℕ => UKStructPolyT_cnt r.1 r.2.1 r.2.2 := by
  have hR : PolyT fun r : List (List ℕ) × ℕ × ℕ => List.range r.1.length :=
    range (Unary.of_length (by fun_prop))
  have hf : PolyT fun p : (List (List ℕ) × ℕ × ℕ) × ℕ => decide (UKStructPolyT_cb p.1.1 p.2 ≤ p.1.2.2) :=
    decide_le (UKStructPolyT_cbP.comp (g := fun p : (List (List ℕ) × ℕ × ℕ) × ℕ => (p.1.1, p.2))
      (by fun_prop)) (by fun_prop)
  have hF := length (filter (f := fun (r : List (List ℕ) × ℕ × ℕ) c => decide (UKStructPolyT_cb r.1 c ≤ r.2.2))
    hf hR)
  have hc : PolyT fun r : List (List ℕ) × ℕ × ℕ => decide (UKStructPolyT_cb r.1 r.1.length ≤ r.2.2) :=
    decide_le (UKStructPolyT_cbP.comp (g := fun r : List (List ℕ) × ℕ × ℕ => (r.1, r.1.length))
      (by fun_prop)) (by fun_prop)
  unfold UKStructPolyT_cnt
  exact add hF (ite' hc (by fun_prop) (const 0))

private theorem UKStructPolyT_tqP :
    PolyT fun r : List (List ℕ) × ℕ × UO => UKStructPolyT_tq r.1 r.2.1 r.2.2 := by
  have hc : PolyT fun r : List (List ℕ) × ℕ × UO => UKStructPolyT_cnt r.1 r.2.1 r.2.2.1 - 1 :=
    sub (UKStructPolyT_cntP.comp (g := fun r : List (List ℕ) × ℕ × UO => (r.1, r.2.1, r.2.2.1))
      (by fun_prop)) (const 1)
  have hcb : PolyT fun r : List (List ℕ) × ℕ × UO =>
      UKStructPolyT_cb r.1 (UKStructPolyT_cnt r.1 r.2.1 r.2.2.1 - 1) :=
    UKStructPolyT_cbP.comp (g := fun r : List (List ℕ) × ℕ × UO =>
      (r.1, UKStructPolyT_cnt r.1 r.2.1 r.2.2.1 - 1)) (prodMk (fst id') hc)
  have har : PolyT fun r : List (List ℕ) × ℕ × UO =>
      arOf r.1 (UKStructPolyT_cnt r.1 r.2.1 r.2.2.1 - 1) :=
    UKStructPolyT_arOfP.comp (g := fun r : List (List ℕ) × ℕ × UO =>
      (r.1, UKStructPolyT_cnt r.1 r.2.1 r.2.2.1 - 1)) (prodMk (fst id') hc)
  have hi : PolyT fun r : List (List ℕ) × ℕ × UO =>
      r.2.2.1 - UKStructPolyT_cb r.1 (UKStructPolyT_cnt r.1 r.2.1 r.2.2.1 - 1) := sub (by fun_prop) hcb
  have hA : PolyT fun r : List (List ℕ) × ℕ × UO =>
      decide (1 ≤ r.2.2.1 - UKStructPolyT_cb r.1 (UKStructPolyT_cnt r.1 r.2.1 r.2.2.1 - 1) ∧
        r.2.2.1 - UKStructPolyT_cb r.1 (UKStructPolyT_cnt r.1 r.2.1 r.2.2.1 - 1) <
          arOf r.1 (UKStructPolyT_cnt r.1 r.2.1 r.2.2.1 - 1)) :=
    decide_and (decide_le (const 1) hi) (decide_lt hi har)
  have hys : PolyT fun r : List (List ℕ) × ℕ × UO => r.2.2.2 := by fun_prop
  have hX := ite' hA (getD hys (const 1) (const 0)) (const 0)
  have hY := getD hys (const 0) (const 0)
  have hZ := ite' (decide_lt (add hi (const 1)) har) (getD hys (ite' hA (const 2) (const 1)) (const 0))
    (const 0)
  unfold UKStructPolyT_tq
  exact cons' (const 5) (cons' hc (cons' hi (cons' hX (cons' hY (cons' hZ (const []))))))

private theorem UKStructPolyT_cstep_eq (sd : SData) (st : List (List ℕ) × List ℕ) :
    UKStructPolyT_cstep sd st =
      if st.2 = [] then st else
      if UKStructPolyT_ok (st.2.headD 0) st.2.tail then
        (st.1 ++ [st.2.take (UKStructPolyT_need sd (st.2.headD 0) st.2.tail + 1)],
          st.2.drop (UKStructPolyT_need sd (st.2.headD 0) st.2.tail + 1))
      else (st.1, st.2.tail) := by
  obtain ⟨acc, _ | ⟨a, l⟩⟩ := st <;> rfl

private theorem UKStructPolyT_cstep_len (sd : SData) (st : List (List ℕ) × List ℕ) :
    len (UKStructPolyT_cstep sd st) ≤ len st + 4 := by
  rw [UKStructPolyT_cstep_eq]
  split_ifs
  · omega
  · exact UKStructPolyT_len_cut _ _ _
  · have := len_drop_le st.2 1
    rw [List.drop_one] at this
    obtain ⟨a, b⟩ := st
    simp only [len_pair] at *
    omega

private theorem UKStructPolyT_cstepP :
    PolyT fun q : SData × List (List ℕ) × List ℕ => UKStructPolyT_cstep q.1 q.2 := by
  have hs : PolyT fun q : SData × List (List ℕ) × List ℕ => q.1.scope (q.2.2.tail.headD 0) :=
    UKStructPolyT_scope (fst id') (by fun_prop)
  have hn : PolyT fun q : SData × List (List ℕ) × List ℕ =>
      UKStructPolyT_need q.1 (q.2.2.headD 0) q.2.2.tail := by
    unfold UKStructPolyT_need; fun_prop
  have ho : PolyT fun q : SData × List (List ℕ) × List ℕ => UKStructPolyT_ok (q.2.2.headD 0) q.2.2.tail := by
    unfold UKStructPolyT_ok; fun_prop
  refine PolyT.congr (f := fun q : SData × List (List ℕ) × List ℕ =>
      if q.2.2 = [] then q.2 else
      if UKStructPolyT_ok (q.2.2.headD 0) q.2.2.tail = true then
        (q.2.1 ++ [q.2.2.take (UKStructPolyT_need q.1 (q.2.2.headD 0) q.2.2.tail + 1)],
          q.2.2.drop (UKStructPolyT_need q.1 (q.2.2.headD 0) q.2.2.tail + 1))
      else (q.2.1, q.2.2.tail)) ?_ fun q => (UKStructPolyT_cstep_eq q.1 q.2).symm
  have he : PolyT fun q : SData × List (List ℕ) × List ℕ => decide (q.2.2 = []) :=
    (isEmpty (snd (snd id'))).congr fun q => by cases q.2.2 <;> rfl
  exact ite' he (by fun_prop) (ite' (by simpa using ho) (by fun_prop) (by fun_prop))

private theorem UKStructPolyT_encNats : PolyT encNats := by
  have h1 : PolyT encNat := by
    unfold encNat
    exact append (flatMap (f := fun _ (b : Bool) => [true, b]) (by fun_prop) (bits id'))
      (by fun_prop)
  unfold encNats
  exact flatMap (f := fun _ (k : ℕ) => encNat k) (h1.comp (by fun_prop)) (by fun_prop)

private theorem UKStructPolyT_translOut (p : List Bool × List Bool) :
    translOut p = encNats ((((RingCSP.Group3.decNats p.2).foldl
      (fun s _ => UKStructPolyT_cstep (plusOfWord p.1).1 s) ([], RingCSP.Group3.decNats p.2)).1).flatMap
        (UKStructPolyT_tchunk (UKStructPolyT_ordsT (RingCSP.Group3.decNats p.1))
          ((parseShape (RingCSP.Group3.decNats p.1)).m - (parseShape (RingCSP.Group3.decNats p.1)).sc.length))) := by
  rw [UKStructPolyT_foldl_iter, UKStructPolyT_iter]
  unfold translOut
  rw [UKStructPolyT_word2]
  rfl

private theorem UKStructPolyT_translOutP : PolyT translOut := by
  have hl : PolyT fun p : List Bool × List Bool => RingCSP.Group3.decNats p.2 :=
    RingCSP.Group3.decNats_polyT.comp (by fun_prop)
  have hsd : PolyT fun p : List Bool × List Bool => (plusOfWord p.1).1 :=
    UKStructPolyT_word1P.comp (by fun_prop)
  have hF := foldl_add (l := fun p : List Bool × List Bool => RingCSP.Group3.decNats p.2)
    (a := fun p => (([] : List (List ℕ)), RingCSP.Group3.decNats p.2))
    (g := fun p s _ => UKStructPolyT_cstep (plusOfWord p.1).1 s) hl (by fun_prop)
    (UKStructPolyT_cstepP.comp (g := fun q : (List Bool × List Bool) × (List (List ℕ) × List ℕ) × ℕ =>
      ((plusOfWord q.1.1).1, q.2.1)) (prodMk (hsd.comp (by fun_prop)) (by fun_prop)))
    ⟨fun _ => 4, PB.const 4, fun x c e _ => UKStructPolyT_cstep_len _ c⟩
  have hA : PolyT fun p : List Bool × List Bool => UKStructPolyT_ordsT (RingCSP.Group3.decNats p.1) :=
    UKStructPolyT_ordsTP.comp (RingCSP.Group3.decNats_polyT.comp (by fun_prop))
  have hps : PolyT fun p : List Bool × List Bool => parseShape (RingCSP.Group3.decNats p.1) :=
    UKStructPolyT_parseShapeP.comp (RingCSP.Group3.decNats_polyT.comp (by fun_prop))
  have hj : PolyT fun p : List Bool × List Bool =>
      (parseShape (RingCSP.Group3.decNats p.1)).m - (parseShape (RingCSP.Group3.decNats p.1)).sc.length :=
    sub (UKStructPolyT_m hps) (length (UKStructPolyT_sc hps))
  have hq := UKStructPolyT_tqP.comp (g := fun r : (List Bool × List Bool) × List ℕ =>
    (UKStructPolyT_ordsT (RingCSP.Group3.decNats r.1.1),
      (parseShape (RingCSP.Group3.decNats r.1.1)).m - (parseShape (RingCSP.Group3.decNats r.1.1)).sc.length,
      (r.2.getD 1 0, r.2.drop 2))) (prodMk (hA.comp (by fun_prop)) (prodMk (hj.comp (by fun_prop))
        (by fun_prop)))
  have hch : PolyT fun r : (List Bool × List Bool) × List ℕ =>
      UKStructPolyT_tchunk (UKStructPolyT_ordsT (RingCSP.Group3.decNats r.1.1))
        ((parseShape (RingCSP.Group3.decNats r.1.1)).m - (parseShape (RingCSP.Group3.decNats r.1.1)).sc.length) r.2 := by
    unfold UKStructPolyT_tchunk
    exact ite' (by fun_prop) hq (by fun_prop)
  refine (UKStructPolyT_encNats.comp (flatMap (f := fun (p : List Bool × List Bool) ch =>
      UKStructPolyT_tchunk (UKStructPolyT_ordsT (RingCSP.Group3.decNats p.1))
        ((parseShape (RingCSP.Group3.decNats p.1)).m - (parseShape (RingCSP.Group3.decNats p.1)).sc.length) ch)
      hch (fst hF))).congr fun p => ?_
  exact (UKStructPolyT_translOut p).symm

end UKStructPolyT

/-- **K12.** -/
theorem UMs_isPolyT (c1 cp x0 : ℕ)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (UMs c1 cp x0)) := by
  have hneg : PolyT fun i : ℕ => onats (.neg i) :=
    PolyT.congr (f := fun i : ℕ => [2, i]) (by fun_prop) (fun i => rfl)
  have hadd : PolyT fun p : ℕ × ℕ => onats (.add p.1 p.2) :=
    PolyT.congr (f := fun p : ℕ × ℕ => [3, p.1, p.2]) (by fun_prop) (fun p => rfl)
  have hmul : PolyT fun p : ℕ × ℕ => onats (.mul p.1 p.2) :=
    PolyT.congr (f := fun p : ℕ × ℕ => [4, p.1, p.2]) (by fun_prop) (fun p => rfl)
  obtain ⟨hE⟩ := emitM_isPolyT (uTree c1) (needU cp) onats
    (polyT_kindU c1) (polyT_arityU c1) (polyT_childU c1 cp htab) (polyT_cvalU c1)
    (polyT_evU c1) (polyT_scoreU c1) (polyT_needU cp) hneg hadd hmul
  have hT : PolyT fun w : List Bool => top x0 (plusOfWord w).1 :=
    (UKStructPolyT.UKStructPolyT_topP x0).comp UKStructPolyT.UKStructPolyT_word1P
  have hO : PolyT translOut := UKStructPolyT.UKStructPolyT_translOutP
  let hM := IsPolyT.mapIn (M := (uTree c1).emitM (needU cp) onats) hT
  let hN := IsPolyT.ofFun hO
  exact ⟨by unfold UMs; exact IsPolyT.bind⟩

end RingCSP.Unif
