import PaperII.Proofs.Enc7RedBoundsBase

/-! Bounds half of `RedF.EncReductionFixedExplicit`: lengths of the description words
(`codeD`), polynomial in the input. -/

namespace PaperII.Batch7.Proofs.RedBounds

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.RedF PaperII.Batch7.Proofs

open Classical

noncomputable section

/-! ### Gamma codes and list codes -/

/-- The length of the gamma code of `q`. -/
abbrev gl (q : ℕ) : ℕ := (RedF.gamma q).length

lemma size_succ_le (q : ℕ) : Nat.size (q + 1) ≤ Nat.size q + 1 := by
  rw [Nat.size_le, pow_succ]
  have := Nat.lt_size_self q
  omega

lemma gl_le_size (q : ℕ) : gl q ≤ 2 * Nat.size q + 2 := by
  unfold gl RedF.gamma natBits
  simp only [List.length_append, List.length_replicate, List.length_ofFn]
  have := size_succ_le q
  omega

lemma gl_le (q : ℕ) : gl q ≤ 2 * q + 2 := by
  have := gl_le_size q
  have : Nat.size q ≤ q := by rw [Nat.size_le]; exact Nat.lt_two_pow_self
  omega

lemma listCode_length (l : List ℕ) : (listCode l).length = gl l.length + (l.map gl).sum := by
  unfold listCode
  rw [List.length_append, List.length_flatMap]

lemma sum_map_mono {α : Type*} (l : List α) (f g : α → ℕ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..)) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

lemma sum_map_le_length_mul {α : Type*} (l : List α) (f : α → ℕ) (M : ℕ) (h : ∀ a ∈ l, f a ≤ M) :
    (l.map f).sum ≤ l.length * M := by
  have := sum_map_mono l f (fun _ => M) h
  simpa using this

lemma gsum_le (l : List ℕ) (M : ℕ) (h : ∀ q ∈ l, q ≤ M) :
    (l.map gl).sum ≤ l.length * (2 * M + 2) :=
  sum_map_le_length_mul l gl _ fun q hq => (gl_le q).trans (by have := h q hq; omega)

lemma gsum_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    ((l.flatMap f).map gl).sum = (l.map fun a => ((f a).map gl).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih]; rfl

lemma listCode_le (l : List ℕ) (M : ℕ) (h : ∀ q ∈ l, q ≤ M) :
    (listCode l).length ≤ (l.length + 1) * (2 * M + 4) := by
  rw [listCode_length]
  have h1 := gl_le l.length
  have h2 := gsum_le l M h
  nlinarith

/-! ### The input -/

variable (x : RedInput)

lemma serQ_gsum (q : ℚ) (hq : q = 0 ∨ q = 1) : ((serQ q).map gl).sum ≤ 10 := by
  unfold serQ
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have h1 := gl_le (zig q.num)
  have h2 := gl_le q.den
  have : zig q.num ≤ 2 ∧ q.den = 1 := by
    rcases hq with rfl | rfl <;> simp [zig]
  omega

/-- The cost of a further constraint in the encoding length. -/
abbrev gC (c : OrderConstraint x.I0.n0 ℚ) : ℕ :=
  c.scope.card * (Nat.size x.I0.n0 + 1) +
    ∑ a ∈ Fintype.piFinset (fun y : ↥c.scope => Finset.Icc (x.I0.lo y : ℤ) (x.I0.hi y)),
      ratBits (c.f a)

lemma card_box_le (c : OrderConstraint x.I0.n0 ℚ) :
    c.scope.card + (scopeBox c.scope x.I0.lo x.I0.hi).card ≤ gC x c := by
  have h1 : (scopeBox c.scope x.I0.lo x.I0.hi).card ≤
      ∑ a ∈ scopeBox c.scope x.I0.lo x.I0.hi, ratBits (c.f a) := by
    have := Finset.card_nsmul_le_sum (scopeBox c.scope x.I0.lo x.I0.hi) (fun a => ratBits (c.f a)) 1
      (fun a _ => by unfold ratBits intBits; omega)
    simpa using this
  have h2 : c.scope.card ≤ c.scope.card * (Nat.size x.I0.n0 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  exact Nat.add_le_add h2 h1

lemma encLen_split : x.I0.n0 + (∑ v, (Nat.size (x.I0.lo v) + Nat.size (x.I0.hi v))) + x.I0.m0 +
    (x.I0.further.map (gC x)).sum ≤ x.I0.encLen := by
  have : x.I0.m0 ≤ x.I0.m0 * (Nat.size x.I0.n0 + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have e : x.I0.encLen = x.I0.n0 + (∑ v, (Nat.size (x.I0.lo v) + Nat.size (x.I0.hi v))) +
    x.I0.m0 * (Nat.size x.I0.n0 + 2) + (x.I0.further.map (gC x)).sum := rfl
  omega

/-- The serialisation of the further constraints. -/
def furL : List ℕ :=
  x.I0.further.flatMap (fun c => [c.scope.card] ++ (c.scope.sort (· ≤ ·)).map Fin.val ++
    (scopeBox c.scope x.I0.lo x.I0.hi).toList.flatMap fun a => serQ (c.f a))

lemma furL_length : (furL x).length ≤ x.I0.r + 2 * (x.I0.further.map (gC x)).sum := by
  unfold furL
  rw [List.length_flatMap]
  have : ∀ c ∈ x.I0.further, ([c.scope.card] ++ (c.scope.sort (· ≤ ·)).map Fin.val ++
      (scopeBox c.scope x.I0.lo x.I0.hi).toList.flatMap fun a => serQ (c.f a)).length ≤
      1 + 2 * gC x c := by
    intro c _
    have := card_box_le x c
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      Finset.length_sort, List.length_flatMap]
    have h3 : ((scopeBox c.scope x.I0.lo x.I0.hi).toList.map fun a => (serQ (c.f a)).length).sum =
        2 * (scopeBox c.scope x.I0.lo x.I0.hi).card := by
      simp [serQ, List.sum_replicate, mul_comm]
    omega
  have h := sum_map_mono _ _ _ this
  rw [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul, mul_one,
    List.sum_map_mul_left] at h
  unfold OrderInst.r
  omega

lemma furL_gsum {B C : ℕ} (h : x.Hyp B C) :
    ((furL x).map gl).sum ≤ 2 * x.I0.r + (2 * x.I0.n0 + 14) * (x.I0.further.map (gC x)).sum := by
  unfold furL
  rw [gsum_flatMap]
  have : ∀ c ∈ x.I0.further, (([c.scope.card] ++ (c.scope.sort (· ≤ ·)).map Fin.val ++
      (scopeBox c.scope x.I0.lo x.I0.hi).toList.flatMap fun a => serQ (c.f a)).map gl).sum ≤
      2 + (2 * x.I0.n0 + 14) * gC x c := by
    intro c hc
    have hb := card_box_le x c
    rw [List.map_append, List.map_append, List.sum_append, List.sum_append, gsum_flatMap]
    have h1 : ([c.scope.card].map gl).sum ≤ 2 * c.scope.card + 2 := by
      simpa using gl_le c.scope.card
    have h2 : (((c.scope.sort (· ≤ ·)).map Fin.val).map gl).sum ≤ c.scope.card * (2 * x.I0.n0 + 2) := by
      have := gsum_le ((c.scope.sort (· ≤ ·)).map Fin.val) x.I0.n0 (fun q hq => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 hq; exact y.2.le)
      simpa using this
    have h3 : ((scopeBox c.scope x.I0.lo x.I0.hi).toList.map fun a => ((serQ (c.f a)).map gl).sum).sum
        ≤ (scopeBox c.scope x.I0.lo x.I0.hi).card * 10 := by
      have := sum_map_le_length_mul (scopeBox c.scope x.I0.lo x.I0.hi).toList
        (fun a => ((serQ (c.f a)).map gl).sum) 10 (fun a ha =>
          serQ_gsum _ (h.2.2.1 c hc a (Finset.mem_toList.1 ha)))
      simpa using this
    nlinarith
  have h := sum_map_mono _ _ _ this
  rw [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul,
    List.sum_map_mul_left] at h
  unfold OrderInst.r
  omega

lemma serX_eq : serX x = [x.I0.n0] ++ List.ofFn x.I0.lo ++ List.ofFn x.I0.hi ++ [x.I0.m0] ++
    x.I0.cmp.flatMap (fun c => [(c.x : ℕ), (c.x' : ℕ), if c.strict then 1 else 0]) ++ [x.I0.r] ++
    furL x ++ [x.U.card] ++ (x.U.sort (· ≤ ·)).map Fin.val ++ [x.μ'] := rfl

lemma serX_length :
    (serX x).length ≤ 15 * (x.I0.encLen + x.μ' + 1) := by
  have hE := encLen_split x
  have hF := furL_length x
  have hr := r_le_encLen x
  have hU := k_le x
  rw [serX_eq]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_ofFn,
    List.length_map, Finset.length_sort, List.length_flatMap]
  simp only [List.map_const', List.sum_replicate, smul_eq_mul]
  unfold OrderInst.m0 at hE
  unfold k at hU
  omega

lemma serX_gsum {B C : ℕ} (h : x.Hyp B C) :
    ((serX x).map gl).sum ≤ 80 * (x.I0.encLen + x.μ' + 1) ^ 2 := by
  have hE := encLen_split x
  have hF := furL_gsum x h
  have hr := r_le_encLen x
  have hU := k_le x
  have hS := sum_map_le_length_mul ((x.U.sort (· ≤ ·)).map Fin.val) gl (2 * x.I0.n0 + 2)
    (fun q hq => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hq; have := y.2; have := gl_le y; omega)
  have hlo : ((List.ofFn x.I0.lo).map gl).sum ≤ ∑ v, (2 * Nat.size (x.I0.lo v) + 2) := by
    rw [List.map_ofFn, List.sum_ofFn]; exact Finset.sum_le_sum fun v _ => gl_le_size _
  have hhi : ((List.ofFn x.I0.hi).map gl).sum ≤ ∑ v, (2 * Nat.size (x.I0.hi v) + 2) := by
    rw [List.map_ofFn, List.sum_ofFn]; exact Finset.sum_le_sum fun v _ => gl_le_size _
  have hlohi : ∑ v, (2 * Nat.size (x.I0.lo v) + 2) + ∑ v, (2 * Nat.size (x.I0.hi v) + 2) =
      2 * (∑ v, (Nat.size (x.I0.lo v) + Nat.size (x.I0.hi v))) + 4 * x.I0.n0 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    rw [show 4 * x.I0.n0 = ∑ _v : Fin x.I0.n0, 4 by simp [mul_comm], ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hcmp : ((x.I0.cmp.flatMap (fun c => [(c.x : ℕ), (c.x' : ℕ), if c.strict then 1 else 0])).map
      gl).sum ≤ x.I0.m0 * (6 * x.I0.n0 + 12) := by
    rw [gsum_flatMap]
    have := sum_map_le_length_mul x.I0.cmp (fun c => ([(c.x : ℕ), (c.x' : ℕ),
      if c.strict then 1 else 0].map gl).sum) (6 * x.I0.n0 + 12) (fun c _ => by
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        have h1 := gl_le c.x; have h2 := gl_le c.x'; have h3 := gl_le (if c.strict then 1 else 0)
        have : (if c.strict then 1 else 0) ≤ 1 := by split <;> omega
        have := c.x.2; have := c.x'.2
        omega)
    unfold OrderInst.m0; exact this
  rw [serX_eq]
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  have g1 := gl_le x.I0.n0; have g2 := gl_le x.I0.m0; have g3 := gl_le x.I0.r
  have g4 := gl_le x.U.card; have g5 := gl_le x.μ'
  have hS' : ((x.U.sort (· ≤ ·)).map Fin.val).length = x.U.card := by simp
  rw [hS'] at hS
  unfold k at hU
  have hq1 : x.I0.n0 * x.I0.n0 ≤ x.I0.encLen * x.I0.encLen := Nat.mul_le_mul (by omega) (by omega)
  have hq2 : x.I0.n0 * x.I0.m0 ≤ x.I0.encLen * x.I0.encLen := Nat.mul_le_mul (by omega) (by omega)
  have hq3 : x.I0.n0 * (x.I0.further.map (gC x)).sum ≤ x.I0.encLen * x.I0.encLen :=
    Nat.mul_le_mul (by omega) (by omega)
  have hq4 : x.U.card * x.I0.n0 ≤ x.I0.encLen * x.I0.encLen := Nat.mul_le_mul (by omega) (by omega)
  have hsq : x.I0.encLen * x.I0.encLen + 2 * x.I0.encLen + 2 * x.μ' + 1 ≤
      (x.I0.encLen + x.μ' + 1) ^ 2 := by nlinarith
  have hF' : ((furL x).map gl).sum ≤ 2 * x.I0.r + 2 * (x.I0.n0 * (x.I0.further.map (gC x)).sum) +
      14 * (x.I0.further.map (gC x)).sum := by linarith
  have hcmp' : ((x.I0.cmp.flatMap (fun c => [(c.x : ℕ), (c.x' : ℕ), if c.strict then 1 else 0])).map
      gl).sum ≤ 6 * (x.I0.n0 * x.I0.m0) + 12 * x.I0.m0 := by linarith
  have hS2 : (((x.U.sort (· ≤ ·)).map Fin.val).map gl).sum ≤ 2 * (x.U.card * x.I0.n0) + 2 * x.U.card := by
    linarith
  clear hF hcmp hS
  generalize x.I0.n0 * x.I0.m0 = p1 at *
  generalize x.I0.n0 * (x.I0.further.map (gC x)).sum = p2 at *
  generalize x.U.card * x.I0.n0 = p3 at *
  generalize x.I0.n0 * x.I0.n0 = p4 at *
  generalize x.I0.encLen * x.I0.encLen = p5 at *
  generalize (x.I0.encLen + x.μ' + 1) ^ 2 = p6 at *
  omega

/-! ### Candidates -/

lemma codeD_empty_len {C : ℕ} (k' : ℕ) : (codeD (C := C) (Desc.empty k')).length ≤ 2 * k' + 6 := by
  unfold codeD
  simp only [List.length_append]
  have h1 : (RedF.gamma 1).length ≤ 4 := gl_le 1
  have h2 : (RedF.gamma k').length ≤ 2 * k' + 2 := gl_le k'
  omega

section Cand

variable {x} {C : ℕ}

lemma cand_fields {X : Expo.Cand (nV x)} (hX : X ∈ candSet x C) :
    (∀ h, X.hmass h ≤ nV x) ∧
    (∀ e ∈ X.cuts, (ofLex e.prio).1 < D x C + 2 ∧ (ofLex e.prio).2 < M1 x) ∧
    (∀ e ∈ X.comps, (ofLex e.label).1 < D x C + 2 ∧ (ofLex e.label).2 < M1 x) := by
  obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 hX).1
  refine ⟨fun h => ?_, fun e he => ?_, fun e he => ?_⟩
  · simp only [toCand]
    split_ifs
    · exact Nat.lt_succ_iff.1 (r.2.1 h).2
    · exact Nat.zero_le _
  · simp only [toCand, Finset.mem_image] at he
    obtain ⟨c, -, rfl⟩ := he
    exact ⟨c.1.2, c.2.1.2⟩
  · simp only [toCand, Finset.mem_image] at he
    obtain ⟨c, -, rfl⟩ := he
    exact ⟨c.2.2.2.1.2, c.2.2.2.2.2⟩

lemma stNum_le (s : Expo.Status) : stNum s ≤ 3 := by
  cases s with
  | bit b => cases b <;> simp [stNum]
  | _ => simp [stNum]

lemma serCand_entries {X : Expo.Cand (nV x)} (hX : X ∈ candSet x C) :
    ∀ q ∈ serCand (D x C) X, q ≤ 4 * nV x + D x C + M1 x + 3 := by
  obtain ⟨h1, h2, h3⟩ := cand_fields hX
  have hB := (Finset.mem_filter.1 hX).2
  have hh : X.hosts.card ≤ nV x := (Finset.card_le_univ _).trans (by simp)
  have hc : X.cuts.card ≤ nV x := by have := hB.2.1; omega
  have hcc : X.comps.card ≤ 4 * nV x := (comps_card X hB).trans (by omega)
  intro q hq
  simp only [serCand, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map,
    Finset.mem_sort, Finset.mem_toList, List.not_mem_nil, or_false] at hq
  rcases hq with (((((hq | ⟨a, -, hq | hq | hq⟩) | hq) | ⟨a, ha, hq | hq | hq | hq | hq | hq⟩) | hq) |
      ⟨a, ha, hq | hq | hq | hq | hq⟩) | ⟨a, -, b, -, hq⟩ <;> subst hq
  all_goals first
    | omega
    | (have := a.2; omega)
    | (have := h1 a; omega)
    | (split <;> omega)
    | (have := h2 a ha; omega)
    | (have := a.u.2; omega)
    | (have := a.v.2; omega)
    | (have := a.host.2; omega)
    | (have := h3 a ha; omega)
    | (have := stNum_le (X.status a b); omega)

lemma serCand_length {X : Expo.Cand (nV x)} (hX : X ∈ candSet x C) :
    (serCand (D x C) X).length ≤ nV x * (D x C + 30) + 3 := by
  have hB := (Finset.mem_filter.1 hX).2
  have hh : X.hosts.card ≤ nV x := (Finset.card_le_univ _).trans (by simp)
  have hc : X.cuts.card ≤ nV x := by have := hB.2.1; omega
  have hcc : X.comps.card ≤ 4 * nV x := (comps_card X hB).trans (by omega)
  have ht : X.terms.card ≤ nV x := (Finset.card_le_univ _).trans (by simp)
  simp only [serCand, List.length_append, List.length_cons, List.length_nil, List.length_flatMap,
    List.map_const', List.sum_replicate, smul_eq_mul, Finset.length_sort, Finset.length_toList,
    List.length_map, List.length_range']
  have := Nat.mul_le_mul_right (D x C) ht
  nlinarith

lemma serCand_code {X : Expo.Cand (nV x)} (hX : X ∈ candSet x C) :
    (listCode (serCand (D x C) X)).length ≤
      (nV x * (D x C + 30) + 4) * (2 * (4 * nV x + D x C + M1 x + 3) + 4) :=
  (listCode_le _ _ (serCand_entries hX)).trans
    (Nat.mul_le_mul_right _ (by have := serCand_length hX; omega))

lemma serOuter_entries {B : ℕ} {X : Expo.Cand (nV x)} {o : (Lsys x C X).OuterData}
    (ho : o ∈ admSet x C B X) :
    ∀ q ∈ serOuter x C X o, q ≤ 2 * subB x C + (cntMax x 0 + cntMax x 1 + cntMax x 2) +
      (lenMax x C 0 + lenMax x C 1 + lenMax x C 2) := by
  have hsub := (Finset.mem_filter.1 ho).2.1
  have hcl : ∀ γ, o.cnt γ ≤ cntMax x 0 + cntMax x 1 + cntMax x 2 ∧
      o.len γ ≤ lenMax x C 0 + lenMax x C 1 + lenMax x C 2 := by
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 ho).1
    exact fun γ => ⟨Nat.lt_succ_iff.1 (t.2.1 γ).2, Nat.lt_succ_iff.1 (t.2.2 γ).2⟩
  intro q hq
  unfold serOuter at hq
  rw [List.mem_append] at hq
  rcases hq with hq | hq
  · obtain ⟨g, -, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hq
    obtain ⟨h0, h1⟩ := hsub g i
    simp only [zig]
    rw [if_pos h0]
    omega
  · obtain ⟨γ, -, hq⟩ := List.mem_flatMap.1 hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    have := hcl γ
    rcases hq with rfl | rfl <;> omega

lemma flatMap_len_const {α β : Type*} (l : List α) (f : α → List β) (m : ℕ)
    (hf : ∀ a, (f a).length = m) : (l.flatMap f).length = l.length * m := by
  rw [List.length_flatMap]
  simp [hf, List.sum_replicate, mul_comm]

lemma serOuter_length (X : Expo.Cand (nV x)) (o : (Lsys x C X).OuterData) :
    (serOuter x C X o).length ≤ 4 * J x + 2 * CH x := by
  have := chan_card (C := C) X
  unfold serOuter
  rw [List.length_append]
  refine le_trans (Nat.add_le_add (le_of_eq (flatMap_len_const _ _ 4 fun _ => by simp))
    (le_of_eq (flatMap_len_const _ _ 2 fun _ => by simp))) ?_
  simp only [Finset.length_toList, Finset.card_univ]
  erw [List.length_finRange]
  omega

end Cand

/-! ### Polynomial bounds in `Q = N + μ' + 2` -/

section Poly

variable {Q u v K1 K2 a b : ℕ}

lemma cmb_add (h1 : u ≤ K1 * Q ^ a) (h2 : v ≤ K2 * Q ^ a) : u + v ≤ (K1 + K2) * Q ^ a := by
  rw [add_mul]; omega

lemma cmb_mul (h1 : u ≤ K1 * Q ^ a) (h2 : v ≤ K2 * Q ^ b) : u * v ≤ (K1 * K2) * Q ^ (a + b) := by
  calc u * v ≤ (K1 * Q ^ a) * (K2 * Q ^ b) := Nat.mul_le_mul h1 h2
    _ = _ := by rw [pow_add]; ring

lemma cmb_up (hQ : 1 ≤ Q) (h : u ≤ K1 * Q ^ a) (hab : a ≤ b) : u ≤ K1 * Q ^ b :=
  h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hQ hab))

lemma cmb_const (hQ : 1 ≤ Q) (c : ℕ) : c ≤ c * Q ^ a :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos hQ)

lemma cmb_one (h : u ≤ K1 * Q) : u ≤ K1 * Q ^ 1 := by rwa [pow_one]

end Poly

section Q

set_option linter.unusedSectionVars false

variable {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C)
include hC h

lemma Q_two : 2 ≤ Qp x := by unfold Qp; omega

lemma nV_Q : nV x ≤ (10 * (max B 2) ^ 2) * Qp x ^ 1 := by
  have := nV_le x h; rw [pow_one]; unfold Qp; nlinarith

lemma D_Q : D x C ≤ (C + 2) * Qp x ^ 1 := by
  have := D_le x hC; have := LL_le_N (x := x); rw [pow_one]; unfold Qp; nlinarith

lemma M1_Q : M1 x ≤ (14 * (max B 2) ^ 2) * Qp x ^ 1 := by
  have := M1_le x h; rw [pow_one]; unfold Qp; nlinarith

lemma J_Q : J x ≤ 3 * Qp x ^ 1 := by
  have := J_sq_le (x := x)
  have : J x ≤ J x * J x := Nat.le_mul_self _
  rw [pow_one]; unfold Qp; omega

lemma lam_Q : x.lamR ≤ 1 * Qp x ^ 1 := by
  have := lam_le_LL (x := x); have := LL_le_N (x := x); rw [pow_one]; unfold Qp; omega

lemma CH_Q : CH x ≤ 15 * Qp x ^ 2 := by
  have hJ := J_sq_le (x := x)
  have hK := Kmax_le (x := x)
  have hl := lam_Q x hC h
  unfold CH
  split_ifs
  · exact Nat.zero_le _
  · have hQ := Q_two x hC h
    rw [pow_one] at hl
    calc J x * J x * (Kmax x + 3) ≤ (3 * Qp x) * (2 * Qp x + 3) :=
          Nat.mul_le_mul (by unfold Qp; omega) (by omega)
      _ ≤ 15 * Qp x ^ 2 := by nlinarith

lemma subB_Q : subB x C ≤ (10 * (max B 2) ^ 2 * (2 * c0 B + 3 * C + 4)) * Qp x ^ 4 := by
  have hQ := Q_two x hC h
  have hw := wν_le x hC h
  have hl := lν_le x hC h
  have hD := D_le x hC
  have hLN := LL_le_N (x := x)
  have hlam := lam_Q x hC h
  rw [pow_one] at hlam
  have hL : LL x ≤ Qp x := by unfold Qp; omega
  have hBe : Be x = LL x ^ 2 := by unfold Be; rw [ellR_eq]
  have h1 : wν x + lν x + D x C * Be x + 1 ≤ (2 * c0 B + 3 * C + 4) * Qp x ^ 3 := by
    have e1 : wν x ≤ (c0 B + C) * Qp x ^ 3 := by
      have : Qp x ≤ Qp x ^ 3 := Nat.le_self_pow (by norm_num) _
      have : C * LL x ≤ C * Qp x := Nat.mul_le_mul_left _ hL
      nlinarith
    have e2 : lν x ≤ (c0 B + C + 1) * Qp x ^ 3 := by
      have : 1 ≤ Qp x ^ 3 := Nat.one_le_pow _ _ (by omega)
      have : Qp x ≤ Qp x ^ 3 := Nat.le_self_pow (by norm_num) _
      nlinarith
    have e3 : D x C * Be x ≤ (C + 2) * Qp x ^ 3 := by
      rw [hBe]
      calc D x C * LL x ^ 2 ≤ ((C + 2) * Qp x) * Qp x ^ 2 :=
            Nat.mul_le_mul (hD.trans (Nat.mul_le_mul_left _ hL)) (Nat.pow_le_pow_left hL 2)
        _ = _ := by ring
    have e4 : 1 ≤ Qp x ^ 3 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have h2 := nV_Q x hC h
  rw [pow_one] at h2
  unfold subB
  calc nV x * (wν x + lν x + D x C * Be x + 1)
      ≤ (10 * (max B 2) ^ 2 * Qp x) * ((2 * c0 B + 3 * C + 4) * Qp x ^ 3) := Nat.mul_le_mul h2 h1
    _ = _ := by ring

lemma cl_Q : cntMax x 0 + cntMax x 1 + cntMax x 2 + (lenMax x C 0 + lenMax x C 1 + lenMax x C 2) ≤
    2 * Qp x ^ K7 B C := by
  have := cntlen_le hC h
  set a := cntMax x 0 + cntMax x 1 + cntMax x 2
  set b := lenMax x C 0 + lenMax x C 1 + lenMax x C 2
  have : a + 1 ≤ (a + 1) * (b + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have : b + 1 ≤ (a + 1) * (b + 1) := Nat.le_mul_of_pos_left _ (by omega)
  omega

lemma encLen_T : x.I0.encLen + x.μ' + 1 ≤ 2 * Qp x ^ C := by
  have hE := h.2.1
  have hn : x.I0.n0 ≤ x.Nfix := by unfold RedInput.Nfix; omega
  have h1 : x.I0.n0 ^ C ≤ Qp x ^ C := Nat.pow_le_pow_left (by unfold Qp; omega) _
  have h2 : Qp x ≤ Qp x ^ C := Nat.le_self_pow (by omega) _
  unfold Qp at *; omega

lemma serX_code_Q : (listCode (serX x)).length ≤ 448 * Qp x ^ (2 * C) := by
  have h1 := serX_length x
  have h2 := serX_gsum x h
  have h3 := gl_le (serX x).length
  have hT := encLen_T x hC h
  rw [listCode_length]
  set T := x.I0.encLen + x.μ' + 1
  have hT1 : 1 ≤ T := by omega
  have : T ^ 2 ≤ (2 * Qp x ^ C) ^ 2 := Nat.pow_le_pow_left hT 2
  have e : (2 * Qp x ^ C) ^ 2 = 4 * Qp x ^ (2 * C) := by rw [mul_pow, ← pow_mul, mul_comm C 2]; norm_num
  nlinarith

lemma serCand_code_Q {X : Expo.Cand (nV x)} (hX : X ∈ candSet x C) :
    (listCode (serCand (D x C) X)).length ≤
      ((10 * (max B 2) ^ 2 * (C + 32) + 4) *
        (8 * (10 * (max B 2) ^ 2) + 2 * (C + 2) + 2 * (14 * (max B 2) ^ 2) + 10)) * Qp x ^ (2 + 1) := by
  have hQ : 1 ≤ Qp x := by have := Q_two x hC h; omega
  have h0 := serCand_code hX
  have hV := nV_Q x hC h
  have hD := D_Q x hC h
  have hM := M1_Q x hC h
  refine h0.trans (cmb_mul ?_ ?_)
  · have hD30 : D x C + 30 ≤ (C + 32) * Qp x ^ 1 := by
      have := cmb_const (a := 1) hQ 30; rw [show C + 32 = (C + 2) + 30 by ring, add_mul]; omega
    have := cmb_mul hV hD30
    have h4 := cmb_const (a := 2) hQ 4
    exact cmb_add this h4
  · have h3 := cmb_const (a := 1) hQ 10
    rw [show 8 * (10 * (max B 2) ^ 2) + 2 * (C + 2) + 2 * (14 * (max B 2) ^ 2) + 10 =
      8 * (10 * (max B 2) ^ 2) + 2 * (C + 2) + 2 * (14 * (max B 2) ^ 2) + 10 from rfl]
    simp only [add_mul, mul_assoc] at hV hD hM h3 ⊢
    omega

lemma serOuter_code_Q {X : Expo.Cand (nV x)} {o : (Lsys x C X).OuterData}
    (ho : o ∈ admSet x C B X) :
    (listCode (serOuter x C X o)).length ≤
      (43 * (4 * (10 * (max B 2) ^ 2 * (2 * c0 B + 3 * C + 4)) + 8 + 4)) * Qp x ^ (2 + (K7 B C + 4)) := by
  have hQ : 1 ≤ Qp x := by have := Q_two x hC h; omega
  have h0 := listCode_le _ _ (serOuter_entries ho)
  have hl := serOuter_length (C := C) X o
  have hJ := J_Q x hC h
  have hCH := CH_Q x hC h
  have hS := subB_Q x hC h
  have hcl := cl_Q x hC h
  refine h0.trans (cmb_mul ?_ ?_)
  · have : Qp x ^ 1 ≤ Qp x ^ 2 := Nat.pow_le_pow_right hQ (by norm_num)
    have : 1 ≤ Qp x ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  · set K2 := 10 * (max B 2) ^ 2 * (2 * c0 B + 3 * C + 4)
    have e1 : Qp x ^ 4 ≤ Qp x ^ (K7 B C + 4) := Nat.pow_le_pow_right hQ (by omega)
    have e2 : Qp x ^ K7 B C ≤ Qp x ^ (K7 B C + 4) := Nat.pow_le_pow_right hQ (by omega)
    have e3 : 1 ≤ Qp x ^ (K7 B C + 4) := Nat.one_le_pow _ _ (by omega)
    have : K2 * Qp x ^ 4 ≤ K2 * Qp x ^ (K7 B C + 4) := Nat.mul_le_mul_left _ e1
    rw [add_mul, add_mul, mul_assoc 4 K2]
    omega

/-- The exponent of the length of `codeD (inst x o)`. -/
abbrev aI (C : ℕ) (B : ℕ) : ℕ := 2 * C + K7 B C + 6

/-- The constant of the length of `codeD (inst x o)`. -/
abbrev KI (B C : ℕ) : ℕ := 6 + 448 + ((10 * (max B 2) ^ 2 * (C + 32) + 4) *
    (8 * (10 * (max B 2) ^ 2) + 2 * (C + 2) + 2 * (14 * (max B 2) ^ 2) + 10)) +
  (43 * (4 * (10 * (max B 2) ^ 2 * (2 * c0 B + 3 * C + 4)) + 8 + 4))

lemma codeD_inst_len {o : OuterIdx x C} (ho : o ∈ outerSet x C B) :
    (codeD (C := C) (Desc.inst x o)).length ≤ KI B C * Qp x ^ aI C B := by
  have hQ : 1 ≤ Qp x := by have := Q_two x hC h; omega
  obtain ⟨hX, ho'⟩ := Finset.mem_sigma.1 ho
  have h1 := cmb_up hQ (serX_code_Q x hC h) (show 2 * C ≤ aI C B by unfold aI; omega)
  have h2 := cmb_up hQ (serCand_code_Q x hC h hX) (show 2 + 1 ≤ aI C B by unfold aI; omega)
  have h3 := cmb_up hQ (serOuter_code_Q x hC h ho') (show 2 + (K7 B C + 4) ≤ aI C B by unfold aI; omega)
  have h0 : (RedF.gamma 2).length ≤ 6 * Qp x ^ aI C B := (gl_le 2).trans (cmb_const hQ 6)
  unfold codeD
  simp only [List.length_append]
  unfold KI
  simp only [add_mul] at h1 h2 h3 h0 ⊢
  omega

lemma codeD_small_len : (codeD (C := C) (Desc.small x)).length ≤ 454 * Qp x ^ (2 * C) := by
  have hQ : 1 ≤ Qp x := by have := Q_two x hC h; omega
  have h1 := serX_code_Q x hC h
  have h0 : (RedF.gamma 0).length ≤ 6 * Qp x ^ (2 * C) := (gl_le 0).trans (le_trans (by norm_num) (cmb_const hQ 6))
  unfold codeD
  simp only [List.length_append]
  omega

end Q

end

end PaperII.Batch7.Proofs.RedBounds

#print axioms PaperII.Batch7.Proofs.RedBounds.codeD_inst_len
#print axioms PaperII.Batch7.Proofs.RedBounds.codeD_small_len
