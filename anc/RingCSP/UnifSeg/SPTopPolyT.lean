module

public import RingCSP.UnifSeg.SPDefs
public import RingCSP.UnifSeg.SPPadBound
public import RingCSP.Unif.UPTopPolyT

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg RingCSP.Unif RingCSPSpecUniform Groundwork Groundwork.PolyT

namespace SPTopPolyT

open RingCSP.Alg.PolyTProto

/-! ### Accessors of shape data -/

private theorem SPTopPolyT_rep : PolyT fun sd : SData => sd.rep :=
  PolyT.of_wd (f := fun r : SDataRep => r) (by fun_prop) SData.rep (fun _ => rfl) (fun _ => rfl)

variable {α : Type} [Enc α]

private theorem SPTopPolyT_sc {sd : α → SData} (h : PolyT sd) : PolyT fun x => (sd x).sc :=
  (snd (snd (snd (SPTopPolyT_rep.comp h)))).congr fun _ => rfl

private theorem SPTopPolyT_dom {sd : α → SData} (h : PolyT sd) : PolyT fun x => (sd x).dom :=
  (fst (snd (snd (SPTopPolyT_rep.comp h)))).congr fun _ => rfl

private theorem SPTopPolyT_m {sd : α → SData} (h : PolyT sd) : PolyT fun x => (sd x).m :=
  (fst (snd (SPTopPolyT_rep.comp h))).congr fun _ => rfl

private theorem SPTopPolyT_d {sd : α → SData} {x : α → ℕ} (h : PolyT sd) (hx : PolyT x) :
    PolyT fun a => (sd a).d (x a) := by
  unfold SData.d; exact getD (SPTopPolyT_dom h) hx (const 1)

private theorem SPTopPolyT_scope {sd : α → SData} {c : α → ℕ} (h : PolyT sd) (hc : PolyT c) :
    PolyT fun a => (sd a).scope (c a) := by
  unfold SData.scope; exact getD (SPTopPolyT_sc h) hc (const [])

private theorem SPTopPolyT_cProd {sd : α → SData} {c : α → ℕ} (h : PolyT sd) (hc : PolyT c) :
    PolyT fun x => cProd (sd x) (c x) := by
  unfold cProd
  exact prodN (map (f := fun a x => (sd a).d x)
    (SPTopPolyT_d (h.comp (by fun_prop)) (by fun_prop)) (SPTopPolyT_scope h hc))

private theorem SPTopPolyT_split (sd : SData) (c : ℕ) :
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

private theorem SPTopPolyT_Dtot_eq (sd : SData) :
    Dtot sd = ((List.range (min sd.m sd.sc.length)).map (cProd sd)).prod := by
  rw [Dtot, SPTopPolyT_split, List.prod_append, List.prod_replicate, one_pow, mul_one]

private theorem SPTopPolyT_foldr_max_one : ∀ n : ℕ, (List.replicate n 1).foldr max 1 = 1
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, List.foldr_cons, SPTopPolyT_foldr_max_one n]; rfl

private theorem SPTopPolyT_Dmax_eq (sd : SData) :
    Dmax sd = ((List.range (min sd.m sd.sc.length)).map (cProd sd)).foldr max 1 := by
  rw [Dmax, SPTopPolyT_split, List.foldr_append, SPTopPolyT_foldr_max_one]

private theorem SPTopPolyT_mapRange {sd : α → SData} (h : PolyT sd) :
    PolyT fun x => (List.range (min (sd x).m (sd x).sc.length)).map (cProd (sd x)) := by
  have hm : Unary fun x => min (sd x).m (sd x).sc.length :=
    Unary.of_le (Unary.of_length (SPTopPolyT_sc h)) (min' (SPTopPolyT_m h) (length (SPTopPolyT_sc h)))
      fun _ => min_le_right _ _
  exact map (f := fun x c' => cProd (sd x) c')
    (SPTopPolyT_cProd (h.comp (by fun_prop)) (by fun_prop)) (range hm)

private theorem SPTopPolyT_maxN {l : α → List ℕ} (hl : PolyT l) :
    PolyT fun x => (l x).foldr max 1 := by
  obtain ⟨b, hb, hfb⟩ := len_bound_mem (f := fun _ (e : ℕ) => e) (by fun_prop) hl
  exact foldr_add (g := fun _ e c => max e c) hl (by fun_prop) (by fun_prop)
    ⟨b, hb, fun x c e he => by
      have := hfb x e he
      rcases le_total e c with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; have := len_nat_mono h; omega⟩

private theorem SPTopPolyT_Dtot {sd : α → SData} (h : PolyT sd) : PolyT fun x => Dtot (sd x) :=
  (prodN (SPTopPolyT_mapRange h)).congr fun _ => (SPTopPolyT_Dtot_eq _).symm

private theorem SPTopPolyT_Dmax {sd : α → SData} (h : PolyT sd) : PolyT fun x => Dmax (sd x) :=
  (SPTopPolyT_maxN (SPTopPolyT_mapRange h)).congr fun _ => (SPTopPolyT_Dmax_eq _).symm

private theorem SPTopPolyT_log_le (n : ℕ) : Nat.log 2 n ≤ Nat.size n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · exact (Nat.lt_size.2 (Nat.pow_log_le_self 2 (by omega))).le

private theorem SPTopPolyT_unarySize {f : α → ℕ} (hf : PolyT f) : Unary fun x => Nat.size (f x) :=
  PolyT.congr (Unary.of_length (bits hf)) fun x => by
    show List.replicate (Nat.bits (f x)).length () = _
    rw [Nat.size_eq_bits_len]

private theorem SPTopPolyT_levLt {sd : α → SData} {K : α → ℕ} (h : PolyT sd) (hK : PolyT K) :
    PolyT fun x => levLt (sd x) (K x) := by
  unfold levLt
  have hs : Unary fun x => Nat.size (Dtot (sd x)) + 1 :=
    Unary.add (SPTopPolyT_unarySize (SPTopPolyT_Dtot h)) (Unary.const 1)
  have hlog : PolyT fun x => Nat.log 2 (Dtot (sd x)) + 1 :=
    add ((log2' (SPTopPolyT_Dtot h)).congr fun x => Nat.log2_eq_log_two) (const 1)
  have he : Unary fun x => min (K x ^ 30) (Nat.log 2 (Dtot (sd x)) + 1) :=
    Unary.of_le hs (min' (pow_const hK 30) hlog) fun x =>
      (min_le_right _ _).trans (by have := SPTopPolyT_log_le (Dtot (sd x)); omega)
  exact decide_lt (SPTopPolyT_Dtot h) (pow_unary (SPTopPolyT_Dmax h) he)

/-! ### Decoding -/

private theorem SPTopPolyT_scStep_eq (st : List (List ℕ) × Option (List ℕ × ℕ)) (x : ℕ) :
    scStep st x = st.2.elim (if x = 0 then (st.1 ++ [[]], none) else (st.1, some ([], x)))
      (fun q => if q.2 ≤ 1 then (st.1 ++ [q.1 ++ [x]], none) else (st.1, some (q.1 ++ [x], q.2 - 1))) := by
  obtain ⟨a, _ | ⟨vs, k⟩⟩ := st <;> rfl

private theorem SPTopPolyT_scStep_len (st : List (List ℕ) × Option (List ℕ × ℕ)) (x : ℕ) :
    len (scStep st x) ≤ len st + len x + 10 := by
  rw [SPTopPolyT_scStep_eq]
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

private theorem SPTopPolyT_parseScopes : PolyT parseScopes := by
  have hg : PolyT fun p : List ℕ × (List (List ℕ) × Option (List ℕ × ℕ)) × ℕ =>
      scStep p.2.1 p.2.2 := by
    refine PolyT.congr (f := fun p : List ℕ × (List (List ℕ) × Option (List ℕ × ℕ)) × ℕ =>
      p.2.1.2.elim (if p.2.2 = 0 then (p.2.1.1 ++ [[]], none) else (p.2.1.1, some ([], p.2.2)))
      (fun q => if q.2 ≤ 1 then (p.2.1.1 ++ [q.1 ++ [p.2.2]], none)
        else (p.2.1.1, some (q.1 ++ [p.2.2], q.2 - 1)))) ?_ fun p => (SPTopPolyT_scStep_eq _ _).symm
    fun_prop
  have h := foldl_add (l := fun l : List ℕ => l) (a := fun _ => (([] : List (List ℕ)),
      (none : Option (List ℕ × ℕ)))) (g := fun _ st x => scStep st x) (by fun_prop) (by fun_prop) hg
    ⟨fun n => n + 10, PB.id'.add (PB.const 10), fun l c e he => by
      show len (scStep c e) ≤ len c + (len l + 10)
      have := SPTopPolyT_scStep_len c e
      have := len_le_of_mem he
      omega⟩
  exact (fst h).congr fun l => rfl

private theorem SPTopPolyT_decode : PolyT decodeShape := by
  have h : PolyT fun l : List ℕ => (parseShape l).rep := by
    unfold parseShape SData.rep
    have := SPTopPolyT_parseScopes
    fun_prop
  have hp : PolyT parseShape := PolyT.of_wd h id (fun _ => rfl) (fun _ => rfl)
  exact hp.comp RingCSP.Group3.decNats_polyT

/-! ### Arithmetic of the levels -/

private theorem SPTopPolyT_Khat_le_ghat (x0 j : ℕ) : Khat x0 j ≤ ghat x0 j :=
  Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) _)

private theorem SPTopPolyT_ghat_mono (x0 : ℕ) : Monotone (ghat x0) := by
  refine monotone_nat_of_le_succ fun i => ?_
  have h1 : Khat x0 (i + 1) = ghat x0 i ^ 2 := rfl
  have h2 : ghat x0 i ≤ ghat x0 i ^ 2 := Nat.le_self_pow (by norm_num) _
  calc ghat x0 i ≤ Khat x0 (i + 1) := h1 ▸ h2
    _ ≤ ghat x0 (i + 1) := SPTopPolyT_Khat_le_ghat x0 (i + 1)

private theorem SPTopPolyT_min_aux (P K G : ℕ) (hP : 1 ≤ P) :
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
private def SPTopPolyT_capK (x0 G i : ℕ) : ℕ × ℕ :=
  (List.range i).foldl (fun st _ => (8 * st.1, min ((st.1 * st.2) ^ 2) G)) (2 ^ x0, min (2 ^ x0) G)

private theorem SPTopPolyT_capK_eq (x0 G : ℕ) :
    ∀ i, SPTopPolyT_capK x0 G i = (2 ^ (3 * i + x0), min (Khat x0 i) G)
  | 0 => by simp [SPTopPolyT_capK, Khat]
  | i + 1 => by
    have ih := SPTopPolyT_capK_eq x0 G i
    unfold SPTopPolyT_capK at ih ⊢
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    congr 1
    · rw [show 3 * (i + 1) + x0 = (3 * i + x0) + 3 by ring, pow_add]; ring
    · rw [show Khat x0 (i + 1) = (2 ^ (3 * i + x0) * Khat x0 i) ^ 2 from rfl]
      exact SPTopPolyT_min_aux _ _ _ (Nat.one_le_two_pow)

/-! ### The search bound and the cap -/

/-- The search bound `size (size Dtot) + 1`. -/
private def SPTopPolyT_N (sd : SData) : ℕ := Nat.size (Nat.size (Dtot sd)) + 1

/-- The cap: a bound on every `K̂_i, ĝ_i` (`i ≤ j`) and on `log₂ Dtot + 1`. -/
private def SPTopPolyT_G (x0 : ℕ) (sd : SData) : ℕ :=
  2 ^ x0 * 8 * (2 * Nat.size (Dtot sd) + 1) ^ 3 * (Nat.size (Dtot sd) + 1) + ghat x0 2

private theorem SPTopPolyT_G_ge (x0 : ℕ) (sd : SData) :
    Nat.log 2 (Dtot sd) + 1 ≤ SPTopPolyT_G x0 sd := by
  have h1 := SPTopPolyT_log_le (Dtot sd)
  have h2 : 1 ≤ 2 ^ x0 * 8 * (2 * Nat.size (Dtot sd) + 1) ^ 3 :=
    Nat.mul_pos (Nat.mul_pos (pow_pos (by norm_num) _) (by norm_num))
      (pow_pos (by omega) _)
  have h3 := Nat.le_mul_of_pos_left (Nat.size (Dtot sd) + 1) h2
  unfold SPTopPolyT_G
  omega

private theorem SPTopPolyT_levLt_min (sd : SData) (K G : ℕ) (hG : Nat.log 2 (Dtot sd) + 1 ≤ G) :
    levLt sd (min K G) = levLt sd K := by
  unfold levLt
  congr 3
  rcases le_total K G with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    have h1 : G ≤ G ^ 30 := Nat.le_self_pow (by norm_num) _
    have h2 : K ≤ K ^ 30 := Nat.le_self_pow (by norm_num) _
    rw [min_eq_right (by omega), min_eq_right (by omega)]

private theorem SPTopPolyT_firstTrue (p : ℕ → Bool) (N : ℕ) :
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

private theorem SPTopPolyT_jSel_some (x0 : ℕ) (sd : SData) (j : ℕ) (h : jSel x0 sd = some j) :
    levLt sd (Khat x0 j) = false ∧ j ≤ SPTopPolyT_N sd := by
  unfold jSel at h
  split_ifs at h with h0
  obtain rfl := Option.some.inj h
  obtain ⟨hle, hlt⟩ := SPTopPolyT_firstTrue (fun i => levLt sd (Khat x0 (i + 1)))
    (Nat.size (Nat.size (Dtot sd)) + 1)
  refine ⟨?_, hle⟩
  generalize firstTrue (fun i => levLt sd (Khat x0 (i + 1))) (Nat.size (Nat.size (Dtot sd)) + 1) = j
    at hle hlt
  cases j with
  | zero => simpa using h0
  | succ i => exact hlt i (by omega)

private theorem SPTopPolyT_K_le (sd : SData) (K : ℕ) (hK : levLt sd K = false) (hM : 2 ≤ Dmax sd) :
    K ≤ Nat.size (Dtot sd) := by
  unfold levLt at hK
  simp only [decide_eq_false_iff_not, not_lt] at hK
  have hL := SPTopPolyT_log_le (Dtot sd)
  by_contra hc
  have h2 : K ≤ K ^ 30 := Nat.le_self_pow (by norm_num) _
  rw [min_eq_right (by omega)] at hK
  have h3 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (Dtot sd)
  have h4 : 2 ^ (Nat.log 2 (Dtot sd)).succ ≤ Dmax sd ^ (Nat.log 2 (Dtot sd) + 1) :=
    Nat.pow_le_pow_left hM _
  omega

private theorem SPTopPolyT_le_foldr_max : ∀ (l : List ℕ), ∀ a ∈ l, a ≤ l.foldr max 1
  | [], _, h => by simp at h
  | b :: l, a, h => by
    rw [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (SPTopPolyT_le_foldr_max l a h).trans (le_max_right _ _)

private theorem SPTopPolyT_prod_le_one : ∀ (l : List ℕ), (∀ a ∈ l, a ≤ 1) → l.prod ≤ 1
  | [], _ => by simp
  | b :: l, h => by
    rw [List.prod_cons]
    have h1 := h b List.mem_cons_self
    have h2 := SPTopPolyT_prod_le_one l fun a ha => h a (List.mem_cons_of_mem _ ha)
    calc b * l.prod ≤ 1 * 1 := Nat.mul_le_mul h1 h2
      _ = 1 := rfl

private theorem SPTopPolyT_Dtot_le_one (sd : SData) (hM : Dmax sd < 2) : Dtot sd ≤ 1 := by
  unfold Dtot
  refine SPTopPolyT_prod_le_one _ fun a ha => ?_
  have := SPTopPolyT_le_foldr_max _ a ha
  unfold Dmax at hM
  omega

private theorem SPTopPolyT_two_pow_size (s : ℕ) : 2 ^ Nat.size s ≤ 2 * s + 1 := by
  rcases Nat.eq_zero_or_pos s with h | h
  · simp [h]
  · have h1 : Nat.size s - 1 < Nat.size s := by
      have : 0 < Nat.size s := Nat.size_pos.2 h
      omega
    have h2 := Nat.lt_size.1 h1
    have h3 : 2 ^ Nat.size s = 2 * 2 ^ (Nat.size s - 1) := by
      rw [← pow_succ']; congr 1; have : 0 < Nat.size s := Nat.size_pos.2 h; omega
    omega

private theorem SPTopPolyT_ghat_le (x0 : ℕ) (sd : SData) (j : ℕ) (h : jSel x0 sd = some j) :
    ghat x0 j ≤ SPTopPolyT_G x0 sd := by
  obtain ⟨hK, hj⟩ := SPTopPolyT_jSel_some x0 sd j h
  unfold SPTopPolyT_G
  rcases Nat.lt_or_ge (Dmax sd) 2 with hM | hM
  · have h1 := SPTopPolyT_Dtot_le_one sd hM
    have h2 : Nat.size (Dtot sd) ≤ 1 := Nat.size_le.2 (by omega)
    have h3 : Nat.size (Nat.size (Dtot sd)) ≤ 1 := Nat.size_le.2 (by omega)
    have h4 : j ≤ 2 := by unfold SPTopPolyT_N at hj; omega
    have := SPTopPolyT_ghat_mono x0 h4
    omega
  · set s := Nat.size (Dtot sd)
    have h1 := SPTopPolyT_K_le sd _ hK hM
    have h2 : 2 ^ (3 * j + x0) ≤ 2 ^ x0 * 8 * (2 * s + 1) ^ 3 := by
      have hj' : j ≤ Nat.size s + 1 := hj
      calc 2 ^ (3 * j + x0) = 2 ^ x0 * 8 ^ j := by rw [pow_add, pow_mul]; norm_num; ring
        _ ≤ 2 ^ x0 * 8 ^ (Nat.size s + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hj')
        _ = 2 ^ x0 * 8 * (2 ^ Nat.size s) ^ 3 := by
          rw [pow_succ, ← pow_mul, mul_comm (Nat.size s) 3, pow_mul]; norm_num; ring
        _ ≤ 2 ^ x0 * 8 * (2 * s + 1) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (SPTopPolyT_two_pow_size s) _)
    have h3 : ghat x0 j ≤ 2 ^ x0 * 8 * (2 * s + 1) ^ 3 * (s + 1) :=
      Nat.mul_le_mul h2 (by omega)
    omega

private theorem SPTopPolyT_le_G (x0 : ℕ) (sd : SData) (j : ℕ) (h : jSel x0 sd = some j) (i : ℕ)
    (hi : i ≤ j) : Khat x0 i ≤ SPTopPolyT_G x0 sd ∧ ghat x0 i ≤ SPTopPolyT_G x0 sd := by
  have h1 := SPTopPolyT_ghat_le x0 sd j h
  have h2 := SPTopPolyT_ghat_mono x0 hi
  have h3 := SPTopPolyT_Khat_le_ghat x0 i
  omega

/-! ### A computable form of the root -/

/-- The capped levels at index `min i (N + 1)`. -/
private def SPTopPolyT_cap (x0 : ℕ) (sd : SData) (i : ℕ) : ℕ × ℕ :=
  SPTopPolyT_capK x0 (SPTopPolyT_G x0 sd) (min i (SPTopPolyT_N sd + 1))

private def SPTopPolyT_jSel' (x0 : ℕ) (sd : SData) : Option ℕ :=
  if levLt sd (2 ^ x0) then none
  else some (((List.range (SPTopPolyT_N sd)).find?
    fun i => levLt sd (SPTopPolyT_cap x0 sd (i + 1)).2).getD (SPTopPolyT_N sd))

private theorem SPTopPolyT_jSel_eq (x0 : ℕ) (sd : SData) : SPTopPolyT_jSel' x0 sd = jSel x0 sd := by
  unfold SPTopPolyT_jSel' jSel firstTrue
  rw [show Khat x0 0 = 2 ^ x0 from rfl]
  congr 3
  refine List.find?_congr fun i hi => ?_
  have hi' := List.mem_range.1 hi
  unfold SPTopPolyT_cap
  rw [min_eq_left (by omega), SPTopPolyT_capK_eq]
  exact SPTopPolyT_levLt_min sd _ _ (SPTopPolyT_G_ge x0 sd)

private theorem SPTopPolyT_Khat_ge (x0 : ℕ) : ∀ i, 2 ^ x0 ≤ Khat x0 i
  | 0 => le_of_eq rfl
  | i + 1 => by
    have ih := SPTopPolyT_Khat_ge x0 i
    rw [show Khat x0 (i + 1) = (2 ^ (3 * i + x0) * Khat x0 i) ^ 2 from rfl]
    have h1 : Khat x0 i ≤ 2 ^ (3 * i + x0) * Khat x0 i :=
      Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) _)
    have h2 := Nat.le_self_pow (n := 2) (by norm_num) (2 ^ (3 * i + x0) * Khat x0 i)
    omega

private theorem SPTopPolyT_lam0_le (x0 i : ℕ) : lam0 x0 i ≤ ghat x0 i := by
  unfold lam0 ghat
  calc 2 ^ (2 * x0 + i) ≤ 2 ^ (3 * i + x0) * 2 ^ x0 := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ _ := Nat.mul_le_mul_left _ (SPTopPolyT_Khat_ge x0 i)

private def SPTopPolyT_KS (x0 : ℕ) (sd : SData) (j : ℕ) : KsSRep :=
  (List.range (min j (SPTopPolyT_N sd) + 1)).reverse.map fun i =>
    (List.replicate (SPTopPolyT_cap x0 sd i).2 (),
      List.replicate (min ((SPTopPolyT_cap x0 sd i).1 * (SPTopPolyT_cap x0 sd i).2)
        (SPTopPolyT_G x0 sd)) (),
      List.replicate (min (2 ^ (2 * x0 + i)) (SPTopPolyT_G x0 sd)) ())

/-- The pad cap `a (size Dtot + 2)^d`. -/
private def SPTopPolyT_B (a d : ℕ) (sd : SData) : ℕ := a * (Nat.size (Dtot sd) + 2) ^ d

private def SPTopPolyT_pad (x0 cp a d : ℕ) (sd : SData) (j : ℕ) : List Unit :=
  List.replicate (min (2 ^ (cp * min (2 ^ (2 * x0 + (j - 1))) (Nat.size (SPTopPolyT_B a d sd))))
    (SPTopPolyT_B a d sd)) ()

set_option synthInstance.maxSize 4000 in
private def SPTopPolyT_topRep (x0 cp a d : ℕ) (sd : SData) : SNodeRep :=
  (SPTopPolyT_jSel' x0 sd).elim (.inr (.inr (.inl sd.rep)))
    fun j => .inr (.inr (.inr (.inr (.inl (SPTopPolyT_KS x0 sd j, SPTopPolyT_pad x0 cp a d sd j,
      sd.rep)))))

private theorem SPTopPolyT_KS_eq (x0 : ℕ) (sd : SData) (j : ℕ) (h : jSel x0 sd = some j) :
    SPTopPolyT_KS x0 sd j = ksSRep (ksS x0 j) := by
  have hj := (SPTopPolyT_jSel_some x0 sd j h).2
  unfold SPTopPolyT_KS ksSRep ksS
  rw [List.map_map, min_eq_left hj]
  refine List.map_congr_left fun i hi => ?_
  have hi' : i ≤ j := by simpa [Nat.lt_succ_iff] using hi
  obtain ⟨hK, hg⟩ := SPTopPolyT_le_G x0 sd j h i hi'
  have hl := (SPTopPolyT_lam0_le x0 i).trans hg
  unfold SPTopPolyT_cap
  rw [min_eq_left (by omega), SPTopPolyT_capK_eq, min_eq_left hK]
  simp only [Function.comp, unaryU]
  rw [show 2 ^ (3 * i + x0) * Khat x0 i = ghat x0 i from rfl, min_eq_left hg]
  unfold lam0 at hl ⊢
  rw [min_eq_left hl]

private theorem SPTopPolyT_pad_eq (x0 cp a d : ℕ) (sd : SData) (j : ℕ)
    (hle : 2 ^ (cp * lam0 x0 (j - 1)) ≤ a * (Nat.log 2 (Dtot sd) + 2) ^ d) :
    SPTopPolyT_pad x0 cp a d sd j = padTop x0 cp j := by
  have hB : 2 ^ (cp * lam0 x0 (j - 1)) ≤ SPTopPolyT_B a d sd := by
    refine hle.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    have := SPTopPolyT_log_le (Dtot sd)
    omega
  unfold SPTopPolyT_pad padTop
  unfold lam0 at hB
  congr 1
  set X := 2 ^ (2 * x0 + (j - 1))
  set B := SPTopPolyT_B a d sd
  rcases le_total X (Nat.size B) with h | h
  · rw [min_eq_left h, min_eq_left hB]; rfl
  · rcases Nat.eq_zero_or_pos cp with hc | hc
    · subst hc; simp only [zero_mul, pow_zero] at hB ⊢; exact min_eq_left hB
    · exfalso
      have h1 : B < 2 ^ Nat.size B := Nat.lt_size_self B
      have h2 : 2 ^ Nat.size B ≤ 2 ^ (cp * X) :=
        Nat.pow_le_pow_right (by norm_num) (h.trans (Nat.le_mul_of_pos_left _ hc))
      omega

set_option synthInstance.maxSize 4000 in
private theorem SPTopPolyT_top_eq (x0 cp a d : ℕ)
    (hpad : ∀ (sd : SData) (j : ℕ), jSel x0 sd = some j →
      2 ^ (cp * lam0 x0 (j - 1)) ≤ a * (Nat.log 2 (Dtot sd) + 2) ^ d) (sd : SData) :
    (topS x0 cp sd).rep = SPTopPolyT_topRep x0 cp a d sd := by
  unfold topS SPTopPolyT_topRep
  rw [SPTopPolyT_jSel_eq]
  cases h : jSel x0 sd with
  | none => rfl
  | some j =>
    simp only [Option.elim, SNode.rep, SPTopPolyT_KS_eq x0 sd j h,
      SPTopPolyT_pad_eq x0 cp a d sd j (hpad sd j h)]

/-! ### Polynomial time of the computable form -/

private theorem SPTopPolyT_unaryN : Unary SPTopPolyT_N :=
  Unary.add (SPTopPolyT_unarySize (size' (SPTopPolyT_Dtot PolyT.id'))) (Unary.const 1)

private theorem SPTopPolyT_unaryG (x0 : ℕ) : Unary (SPTopPolyT_G x0) := by
  have hs : Unary fun sd : SData => Nat.size (Dtot sd) := SPTopPolyT_unarySize (SPTopPolyT_Dtot PolyT.id')
  have h2 : Unary fun sd : SData => 2 * Nat.size (Dtot sd) + 1 :=
    Unary.add (Unary.mul (Unary.const 2) hs) (Unary.const 1)
  exact Unary.add (Unary.mul (Unary.mul (Unary.mul (Unary.const _) (Unary.const 8))
    (Unary.mul (Unary.mul h2 h2) h2 |> fun h => PolyT.congr h fun sd => by dsimp only; rw [pow_three, mul_assoc]))
    (Unary.add hs (Unary.const 1))) (Unary.const _)

private theorem SPTopPolyT_capP (x0 : ℕ) : PolyT fun q : SData × ℕ => SPTopPolyT_cap x0 q.1 q.2 := by
  have hG : PolyT fun q : SData × ℕ => SPTopPolyT_G x0 q.1 :=
    (Unary.poly (SPTopPolyT_unaryG x0)).comp (by fun_prop)
  obtain ⟨t, ht, htm, hlt⟩ := len_bound hG
  have hGp : PolyT fun p : (SData × ℕ) × (ℕ × ℕ) × ℕ => SPTopPolyT_G x0 p.1.1 :=
    (Unary.poly (SPTopPolyT_unaryG x0)).comp (by fun_prop)
  have hl : Unary fun q : SData × ℕ => min q.2 (SPTopPolyT_N q.1 + 1) :=
    Unary.of_le (Unary.add (SPTopPolyT_unaryN.comp (by fun_prop)) (Unary.const 1))
      (min' (by fun_prop) (add ((Unary.poly SPTopPolyT_unaryN).comp (by fun_prop)) (const 1)))
      fun _ => min_le_right _ _
  have h := foldl_add (l := fun q : SData × ℕ => List.range (min q.2 (SPTopPolyT_N q.1 + 1)))
    (a := fun q => (2 ^ x0, min (2 ^ x0) (SPTopPolyT_G x0 q.1)))
    (g := fun q st _ => (8 * st.1, min ((st.1 * st.2) ^ 2) (SPTopPolyT_G x0 q.1)))
    (range hl) (prodMk (const _) (min' (const _) hG))
    (prodMk (mul (const 8) (by fun_prop)) (min' (pow_const (by fun_prop) 2) hGp))
    ⟨fun n => t n + len (8 : ℕ), ht.add (PB.const _), fun q c e _ => by
      obtain ⟨c1, c2⟩ := c
      show len (8 * c1, min ((c1 * c2) ^ 2) (SPTopPolyT_G x0 q.1)) ≤ len (c1, c2) + (t (len q) + len (8 : ℕ))
      have h1 := len_mul_le 8 c1
      have h2 := len_nat_mono (min_le_right ((c1 * c2) ^ 2) (SPTopPolyT_G x0 q.1))
      have h3 := hlt q
      rw [len_pair, len_pair]
      omega⟩
  exact h.congr fun q => rfl

private theorem SPTopPolyT_jSelP (x0 : ℕ) : PolyT (SPTopPolyT_jSel' x0) := by
  have hc := SPTopPolyT_capP x0
  have hp : PolyT fun q : SData × ℕ => levLt q.1 (SPTopPolyT_cap x0 q.1 (q.2 + 1)).2 :=
    SPTopPolyT_levLt (by fun_prop) (snd (hc.comp (g := fun q : SData × ℕ => (q.1, q.2 + 1)) (by fun_prop)))
  have hN : PolyT SPTopPolyT_N := Unary.poly SPTopPolyT_unaryN
  have hf : PolyT fun sd : SData => ((List.range (SPTopPolyT_N sd)).find?
      fun i => levLt sd (SPTopPolyT_cap x0 sd (i + 1)).2).getD (SPTopPolyT_N sd) :=
    optionGetD (find? (f := fun sd i => levLt sd (SPTopPolyT_cap x0 sd (i + 1)).2) hp
      (range SPTopPolyT_unaryN)) hN
  unfold SPTopPolyT_jSel'
  exact ite' (decide_eq_true (SPTopPolyT_levLt PolyT.id' (const _))) (const none) (some' hf)

/-- Unary powers. -/
private theorem SPTopPolyT_upow {f : α → ℕ} (hf : Unary f) : ∀ d : ℕ, Unary fun x => f x ^ d
  | 0 => (Unary.const 1).congr fun _ => by simp
  | d + 1 => (Unary.mul (SPTopPolyT_upow hf d) hf).congr fun _ => by simp only [pow_succ]

private theorem SPTopPolyT_minPow_eq (e G : ℕ) :
    min (2 ^ min e (Nat.size G)) G = min (2 ^ e) G := by
  rcases le_total e (Nat.size G) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    have h1 : G < 2 ^ Nat.size G := Nat.lt_size_self G
    have h2 : 2 ^ Nat.size G ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) h
    rw [min_eq_right h1.le, min_eq_right (by omega)]

/-- A capped power of two. -/
private theorem SPTopPolyT_minPow {e G : α → ℕ} (he : PolyT e) (hG : Unary G) :
    Unary fun x => min (2 ^ e x) (G x) := by
  have hs : Unary fun x => min (e x) (Nat.size (G x)) :=
    Unary.of_le (SPTopPolyT_unarySize (Unary.poly hG)) (min' he (size' (Unary.poly hG)))
      fun _ => min_le_right _ _
  exact Unary.of_le hG ((min' (pow_unary (const 2) hs) (Unary.poly hG)).congr
    fun x => SPTopPolyT_minPow_eq _ _) fun _ => min_le_right _ _

private theorem SPTopPolyT_unaryB (a d : ℕ) : Unary (SPTopPolyT_B a d) :=
  Unary.mul (Unary.const a)
    (SPTopPolyT_upow (Unary.add (SPTopPolyT_unarySize (SPTopPolyT_Dtot PolyT.id')) (Unary.const 2)) d)

private theorem SPTopPolyT_padP (x0 cp a d : ℕ) :
    PolyT fun p : SData × ℕ => SPTopPolyT_pad x0 cp a d p.1 p.2 := by
  have hB : Unary fun p : SData × ℕ => SPTopPolyT_B a d p.1 :=
    (SPTopPolyT_unaryB a d).comp (by fun_prop)
  have hS : Unary fun p : SData × ℕ => Nat.size (SPTopPolyT_B a d p.1) :=
    SPTopPolyT_unarySize (Unary.poly hB)
  have h1 := SPTopPolyT_minPow (e := fun p : SData × ℕ => 2 * x0 + (p.2 - 1)) (by fun_prop) hS
  exact SPTopPolyT_minPow (mul (const cp) (Unary.poly h1)) hB

private theorem SPTopPolyT_KSP (x0 : ℕ) : PolyT fun p : SData × ℕ => SPTopPolyT_KS x0 p.1 p.2 := by
  have hc := SPTopPolyT_capP x0
  have hG : Unary fun q : (SData × ℕ) × ℕ => SPTopPolyT_G x0 q.1.1 :=
    (SPTopPolyT_unaryG x0).comp (by fun_prop)
  have hc' : PolyT fun q : (SData × ℕ) × ℕ => SPTopPolyT_cap x0 q.1.1 q.2 :=
    hc.comp (g := fun q : (SData × ℕ) × ℕ => (q.1.1, q.2)) (by fun_prop)
  have h1 : Unary fun q : (SData × ℕ) × ℕ => (SPTopPolyT_cap x0 q.1.1 q.2).2 :=
    Unary.of_le hG (snd hc') fun q => by
      unfold SPTopPolyT_cap; rw [SPTopPolyT_capK_eq]; exact min_le_right _ _
  have h2 : Unary fun q : (SData × ℕ) × ℕ =>
      min ((SPTopPolyT_cap x0 q.1.1 q.2).1 * (SPTopPolyT_cap x0 q.1.1 q.2).2) (SPTopPolyT_G x0 q.1.1) :=
    Unary.of_le hG (min' (mul (fst hc') (snd hc')) (Unary.poly hG)) fun _ => min_le_right _ _
  have h3 : Unary fun q : (SData × ℕ) × ℕ => min (2 ^ (2 * x0 + q.2)) (SPTopPolyT_G x0 q.1.1) :=
    SPTopPolyT_minPow (by fun_prop) hG
  have hl : Unary fun p : SData × ℕ => min p.2 (SPTopPolyT_N p.1) + 1 :=
    Unary.add (Unary.of_le (SPTopPolyT_unaryN.comp (by fun_prop))
      (min' (by fun_prop) ((Unary.poly SPTopPolyT_unaryN).comp (by fun_prop)))
      fun _ => min_le_right _ _) (Unary.const 1)
  unfold SPTopPolyT_KS
  exact map (f := fun (p : SData × ℕ) i =>
    (List.replicate (SPTopPolyT_cap x0 p.1 i).2 (),
      List.replicate (min ((SPTopPolyT_cap x0 p.1 i).1 * (SPTopPolyT_cap x0 p.1 i).2)
        (SPTopPolyT_G x0 p.1)) (),
      List.replicate (min (2 ^ (2 * x0 + i)) (SPTopPolyT_G x0 p.1)) ()))
    (prodMk h1 (prodMk h2 h3)) (reverse (range hl))

set_option synthInstance.maxSize 4000 in
private theorem SPTopPolyT_topRepP (x0 cp a d : ℕ) : PolyT (SPTopPolyT_topRep x0 cp a d) := by
  have hK := SPTopPolyT_KSP x0
  have hP := SPTopPolyT_padP x0 cp a d
  have hr : PolyT fun p : SData × ℕ => p.1.rep := SPTopPolyT_rep.comp (by fun_prop)
  unfold SPTopPolyT_topRep
  exact optionElim (SPTopPolyT_jSelP x0) (inr' (inr' (inl' SPTopPolyT_rep)))
    (inr' (inr' (inr' (inr' (inl' (prodMk hK (prodMk hP hr)))))))

set_option synthInstance.maxSize 4000 in
private theorem SPTopPolyT_topP (x0 cp : ℕ) (hx : 1 ≤ x0) : PolyT (topS x0 cp) := by
  obtain ⟨a, d, hpad⟩ := padTop_le x0 cp hx
  exact PolyT.of_wd (SPTopPolyT_topRepP x0 cp a d) id (fun _ => rfl)
    (fun sd => by show wd (topS x0 cp sd).rep = _; rw [SPTopPolyT_top_eq x0 cp a d hpad]; rfl)

end SPTopPolyT

/-- **P07.** -/
theorem polyT_topS (x0 cp : ℕ) (hx : 1 ≤ x0) : PolyT fun w : List Bool => topS x0 cp (decodeShape w) :=
  (SPTopPolyT.SPTopPolyT_topP x0 cp hx).comp SPTopPolyT.SPTopPolyT_decode

end RingCSP.UnifSeg
