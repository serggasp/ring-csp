module

public import RingCSP.Cont.PMDefs
public import RingCSP.Cont.ERuns
public import RingCSP.Cont.PMTab
public import RingCSP.Cont.PGen
public import RingCSP.Cont.PMGauss
public import RingCSP.Cont.PMPhi
public import RingCSP.Cont.PMLists

@[expose] public section

namespace RingCSP.Cont.Pack

open RingCSPSpec RingCSPSpecUniform RingCSP.Unif RingCSP.Cont Groundwork

/-! ### Sizes -/

theorem R_size_nat_le (n : ℕ) : size n ≤ n + 1 := by
  have : n.size ≤ n := Nat.size_le.2 n.lt_two_pow_self
  simp only [size_nat]; omega

theorem R_size_list_le {α : Type} [HasSize α] (l : List α) (B : ℕ)
    (h : ∀ x ∈ l, size x ≤ B) : size l ≤ l.length * (B + 1) + 1 := by
  rw [size_list]
  have := List.sum_le_length_nsmul (l.map fun x => size x + 1) (B + 1) (by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    have := h x hx; omega)
  rw [List.length_map, smul_eq_mul] at this
  omega

theorem R_length_le_size {α : Type} [HasSize α] (l : List α) : l.length ≤ size l := by
  rw [size_list]
  have := List.length_le_sum_of_one_le (l.map fun x => size x + 1) (by
    intro b hb
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hb
    omega)
  rw [List.length_map] at this
  omega

theorem R_size_mem_le {α : Type} [HasSize α] (l : List α) (x : α) (hx : x ∈ l) :
    size x < size l := by
  rw [size_list]
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun x => size x + 1) hx)
  omega

private theorem R_size_replicate (n : ℕ) : size (List.replicate n ()) = 2 * n + 1 := by
  rw [size_list]
  simp [List.map_replicate, List.sum_replicate]
  ring

/-! ### Folds over ranges -/

private theorem R_map_getD_range {β : Type} (l : List β) (d : β) :
    (List.range l.length).map (fun f => l.getD f d) = l := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp [List.getElem?_eq_getElem h2]

private theorem R_foldl_getD {β γ δ : Type} (l : List β) (d : β) (h : β → δ) (g : γ → δ → γ)
    (c0 : γ) : (List.range l.length).foldl (fun c f => g c (h (l.getD f d))) c0 =
      (l.map h).foldl g c0 := by
  conv_rhs => rw [← R_map_getD_range l d]
  rw [List.map_map, List.foldl_map]
  rfl

theorem R_sum_range (f : ℕ → ℕ) (n : ℕ) :
    ∑ y ∈ Finset.range n, f y = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, List.range_succ]; simp

/-! ### The unary pad -/

private theorem R_unary_fold (k : ℕ) :
    (List.range k).foldl (fun c (_ : ℕ) => () :: c) ([] : List Unit) = List.replicate k () := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Stepped.foldl_range_succ, ih]; rfl

private theorem R_unaryM_runs {α : Type} [HasSize α] (N : α → ℕ) (a : α) :
    (unaryM N).Runs a (2 * N a) (2 * size a + 4 * N a + 6) (List.replicate (N a) ()) := by
  have h := Stepped.foldRange_runs (N := N) (M := Stepped.ofFun fun _ : α × ℕ => ())
    (g := fun acc _ _ => () :: acc) (c₀ := fun _ => ([] : List Unit)) (a := a)
    (fun _ => 1) (fun _ => ()) (2 * N a + 1) (size a + size (N a) + 2)
    (fun y hy => (Stepped.ofFun_runs _ (a, y)).mono le_rfl (by
      have := Nat.size_le_size hy.le
      simp only [size_prod, size_nat, size_unit]; omega))
    (fun k hk => by rw [R_unary_fold, R_size_replicate]; omega)
  rw [R_unary_fold] at h
  refine h.mono ?_ ?_
  · simp; omega
  · have := R_size_nat_le (N a); omega

/-! ### Levels -/

theorem R_primeTD_pos (pad : List Unit) (N : ℕ) : 1 ≤ primeTD pad N := by
  unfold primeTD
  split_ifs
  · cases h : (List.range' (N + 1) (N + 2)).find? trialPrime with
    | none => simp
    | some p =>
      have hp := List.find?_some h
      simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq] at hp
      simp only [Option.getD_some]; omega
  · omega

theorem R_mem_fpu_fold (PS : List (List ℕ)) (x : List ℕ) : ∀ (L K : List (List ℕ)),
    x ∈ L.foldl (fun kept Q => if kept.any (fun R => uniL PS R == uniL PS Q) then kept
      else kept ++ [Q]) K → x ∈ K ∨ x ∈ L
  | [], K, h => Or.inl h
  | Q :: L, K, h => by
    rw [List.foldl_cons] at h
    rcases R_mem_fpu_fold PS x L _ h with h | h
    · split_ifs at h
      · exact Or.inl h
      · rcases List.mem_append.1 h with h | h
        · exact Or.inl h
        · right; rw [List.mem_singleton.1 h]; exact List.mem_cons_self
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem R_mem_levelStepL {P q m : ℕ} {PS : List (List ℕ)} {w : List ℕ} {lpad : List Unit}
    {L : List (List ℕ)} {Q : List ℕ} (h : Q ∈ levelStepL P q m PS w lpad L) :
    ∃ R ∈ L, ∃ a < m, Q = R.orderedInsert (· ≤ ·) a := by
  unfold levelStepL at h
  have h1 := (gaussSel_sublist P _ _).subset h
  rcases R_mem_fpu_fold PS Q _ [] h1 with h2 | h2
  · simp at h2
  · have h3 : Q ∈ extendL m PS L := (List.mergeSort_perm _ _).mem_iff.1 h2
    simp only [extendL, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range] at h3
    obtain ⟨R, hR, a, ⟨ha, -⟩, rfl⟩ := h3
    exact ⟨R, hR, a, ha, rfl⟩

theorem R_levels_props (P d j m : ℕ) (hP : 1 ≤ P) (PS : List (List ℕ)) (w : List ℕ)
    (lpad : List Unit) : ∀ i, (levelsL P d j m PS w lpad i).length ≤ lpad.length + 1 ∧
      ∀ Q ∈ levelsL P d j m PS w lpad i, Q.length ≤ i ∧ ∀ a ∈ Q, a < m
  | 0 => by simp [levelsL]
  | i + 1 => by
    obtain ⟨-, ih⟩ := R_levels_props P d j m hP PS w lpad i
    refine ⟨?_, fun Q hQ => ?_⟩
    · show (levelStepL _ _ _ _ _ _ _).length ≤ _
      unfold levelStepL
      refine (gaussSel_length_le P hP _ lpad.length _ fun x _ => ?_).trans (Nat.le_succ _)
      unfold vecG
      split_ifs with hv
      · simp only [vdimOK, Bool.and_eq_true, decide_eq_true_eq] at hv
        rw [phiVec_length]; exact hv.2
      · simp
    · obtain ⟨R, hR, a, ha, rfl⟩ := R_mem_levelStepL hQ
      obtain ⟨hR1, hR2⟩ := ih R hR
      refine ⟨by rw [List.orderedInsert_length]; omega, fun b hb => ?_⟩
      rcases (List.mem_orderedInsert (· ≤ ·)).1 hb with rfl | hb
      · exact ha
      · exact hR2 b hb

private theorem R_size_idx (m i : ℕ) (Q : List ℕ) (h1 : Q.length ≤ i) (h2 : ∀ a ∈ Q, a < m) :
    size Q ≤ i * (m + 1) + 1 := by
  have := R_size_list_le Q m (fun a ha => by have := R_size_nat_le a; have := h2 a ha; omega)
  have := Nat.mul_le_mul_right (m + 1) h1
  omega

private theorem R_levels_size (P d j m : ℕ) (hP : 1 ≤ P) (PS : List (List ℕ)) (w : List ℕ)
    (lpad : List Unit) (i r : ℕ) (hi : i ≤ r) :
    size (levelsL P d j m PS w lpad i) ≤ (lpad.length + 1) * (r * (m + 1) + 2) + 1 := by
  obtain ⟨h1, h2⟩ := R_levels_props P d j m hP PS w lpad i
  have := R_size_list_le _ (r * (m + 1) + 1) (fun Q hQ => by
    have := R_size_idx m i Q (h2 Q hQ).1 (h2 Q hQ).2
    have := Nat.mul_le_mul_right (m + 1) hi
    omega)
  have h3 := Nat.mul_le_mul_right (r * (m + 1) + 1 + 1) h1
  rw [show r * (m + 1) + 2 = r * (m + 1) + 1 + 1 by ring]
  omega

private theorem R_levG_fold (d : ℕ) (y : (PkC × ℕ) × List Unit) (k : ℕ) :
    (List.range k).foldl (fun L i => levG d L i y) [[]] =
      levelsL (primeTD y.1.1.2 (pbound d y.1.1.1.2.2.1)) d y.1.2 y.1.1.1.2.2.1.length
        (psetsL d y.1.1.1.2.2.1) y.1.1.1.2.2.2 y.2 k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Stepped.foldl_range_succ, ih]; rfl

private theorem R_levM_runs (d : ℕ) (y : (PkC × ℕ) × List Unit) :
    (levM d).Runs y (2 * rOf d y.1.1.1 y.1.2)
      (3 * size y + 2 * size (rOf d y.1.1.1 y.1.2) +
        (y.2.length + 1) * (rOf d y.1.1.1 y.1.2 * (y.1.1.1.2.2.1.length + 1) + 2) + 4)
      (levelsL (primeTD y.1.1.2 (pbound d y.1.1.1.2.2.1)) d y.1.2 y.1.1.1.2.2.1.length
        (psetsL d y.1.1.1.2.2.1) y.1.1.1.2.2.2 y.2 (rOf d y.1.1.1 y.1.2)) := by
  have hP := R_primeTD_pos y.1.1.2 (pbound d y.1.1.1.2.2.1)
  have h := Stepped.foldRange_runs (N := fun y => rOf d y.1.1.1 y.1.2)
    (M := Stepped.ofFun fun p : ((PkC × ℕ) × List Unit) × ℕ => p.1)
    (g := fun L i y => levG d L i y) (c₀ := fun _ => [[]]) (a := y)
    (fun _ => 1) (fun _ => y)
    ((y.2.length + 1) * (rOf d y.1.1.1 y.1.2 * (y.1.1.1.2.2.1.length + 1) + 2) + 1)
    (size y + size (rOf d y.1.1.1 y.1.2) + 1)
    (fun i hi => (Stepped.ofFun_runs _ (y, i)).mono le_rfl (by
      have := Nat.size_le_size hi.le
      simp only [size_prod, size_nat] at this ⊢; omega))
    (fun k hk => by
      rw [R_levG_fold]
      exact R_levels_size _ d _ _ hP _ _ _ k _ hk)
  rw [R_levG_fold] at h
  refine h.mono ?_ ?_
  · simp; omega
  · omega

/-! ### The engine instances -/

theorem R_occOfL_eq (S : List (List ℕ)) (F : List ℕ) : occOfL S F = occOf (setsF S) F := by
  funext v
  unfold occOfL occOf
  apply List.filter_congr
  intro i _
  simp

theorem R_elemsOfL_eq (S : List (List ℕ)) (F : List ℕ) :
    elemsOfL S F = elemsOf (setsF S) F := by
  apply (sortN_sorted _ (List.nodup_dedup _)).eq_of_mem_iff (Finset.sortedLT_sort _).pairwise
  intro a
  simp [mem_sortN]

theorem R_elemConsL_eq (S : List (List ℕ)) (F : List ℕ) : ∀ (base : ℕ) (vs : List ℕ),
    elemConsL S F base vs = elemCons (setsF S) F base vs
  | _, [] => by simp [elemConsL, elemCons]
  | base, v :: vs => by
    simp only [elemConsL, elemCons, R_occOfL_eq]
    rw [← R_occOfL_eq, R_elemConsL_eq S F _ vs, R_occOfL_eq]

theorem R_pkCspL_eq (S : List (List ℕ)) (w : List ℕ) (B : ℕ) (F : List ℕ) :
    pkCspL S w B F = pkCsp (setsF S) (wtF w) B F := by
  unfold pkCspL pkCsp
  rw [R_elemConsL_eq, R_elemsOfL_eq, R_occOfL_eq]

theorem R_chainCons_len (base : ℕ) (l : List ℕ) : (chainCons base l).length = l.length := by
  cases l with
  | nil => rfl
  | cons o os => simp [chainCons]

private theorem R_chainCons_kind (base : ℕ) (l : List ℕ) :
    ∀ c ∈ chainCons base l, c.2 = .first ∨ c.2 = .chain := by
  cases l with
  | nil => simp [chainCons]
  | cons o os =>
    intro c hc
    simp only [chainCons, List.mem_cons, List.mem_map] at hc
    rcases hc with rfl | ⟨p, -, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem R_elemConsL_len (S : List (List ℕ)) (F : List ℕ) : ∀ (base : ℕ) (vs : List ℕ),
    (elemConsL S F base vs).length = (vs.map fun v => (occOfL S F v).length).sum
  | _, [] => rfl
  | base, v :: vs => by
    simp only [elemConsL, List.length_append, R_chainCons_len, R_elemConsL_len S F _ vs,
      List.map_cons, List.sum_cons]

private theorem R_elemConsL_kind (S : List (List ℕ)) (F : List ℕ) : ∀ (base : ℕ) (vs : List ℕ),
    ∀ c ∈ elemConsL S F base vs, c.2 = .first ∨ c.2 = .chain
  | _, [] => by simp [elemConsL]
  | base, v :: vs => by
    intro c hc
    simp only [elemConsL, List.mem_append] at hc
    rcases hc with hc | hc
    · exact R_chainCons_kind _ _ c hc
    · exact R_elemConsL_kind S F _ vs c hc

theorem R_pkCspL_len (S : List (List ℕ)) (w : List ℕ) (B : ℕ) (F : List ℕ) :
    (pkCspL S w B F).cons.length = (pkCspL S w B F).nv := by
  simp only [pkCspL, List.length_append, List.length_map, List.length_range, R_elemConsL_len]

private theorem R_bitsOf_le (r idx : ℕ) : ∀ x ∈ bitsOf r idx, x ≤ 1 := by
  intro x hx
  simp only [bitsOf, List.mem_map] at hx
  obtain ⟨i, -, rfl⟩ := hx
  have := Nat.mod_lt (idx / 2 ^ i) (by norm_num : 0 < 2)
  omega

private theorem R_kindTab_le (κ : PKind) (r a : ℕ) (hκ : κ = .wt a ∨ κ = .first ∨ κ = .chain) :
    ∀ x ∈ kindTab κ r, x ≤ a + 1 := by
  intro x hx
  simp only [kindTab, List.mem_map, List.mem_range] at hx
  obtain ⟨idx, -, rfl⟩ := hx
  have hb := R_bitsOf_le r idx
  generalize bitsOf r idx = l at hb
  rcases hκ with rfl | rfl | rfl
  · match l, hb with
    | [y], hb =>
      have := hb y (by simp)
      simp only [kindEv, optCode]
      have : y * a ≤ a := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with rfl | rfl <;> simp
      omega
    | [], _ => simp [kindEv, optCode]
    | _ :: _ :: _, _ => simp [kindEv, optCode]
  · rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩ <;> simp [kindEv, optCode] <;> split_ifs <;> simp
  · rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, l⟩⟩⟩⟩ <;> simp [kindEv, optCode] <;>
      split_ifs <;> simp

private theorem R_size_toBCspU (C : PCsp) (deg : List Unit) (N E : ℕ) (hE : 8 ≤ E)
    (hlen : C.cons.length ≤ N) (hnv : C.nv ≤ N)
    (hsc : ∀ c ∈ C.cons, c.1.length ≤ 3 ∧ ∀ x ∈ c.1, x < N)
    (htab : ∀ c ∈ C.cons, ∀ x ∈ kindTab c.2 c.1.length, x ≤ E) :
    size (toBCspU C deg) ≤ 9 * N * (E + 2) + N * (3 * N + 5) + 4 * N + 2 * deg.length + 4 := by
  simp only [toBCspU, size_prod]
  -- data
  have h8 : ∀ c ∈ C.cons, (kindTab c.2 c.1.length).length ≤ 8 := by
    intro c hc
    simp only [kindTab, List.length_map, List.length_range]
    calc 2 ^ c.1.length ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (hsc c hc).1
      _ = 8 := by norm_num
  have hdat := R_size_list_le ((C.cons.map fun c => (kindTab c.2 c.1.length).length ::
      kindTab c.2 c.1.length).flatten) (E + 1) (by
    intro x hx
    simp only [List.mem_flatten, List.mem_map] at hx
    obtain ⟨l, ⟨c, hc, rfl⟩, hx⟩ := hx
    have := R_size_nat_le x
    rcases List.mem_cons.1 hx with rfl | hx
    · have := h8 c hc; omega
    · have := htab c hc x hx; omega)
  have hflen : ((C.cons.map fun c => (kindTab c.2 c.1.length).length ::
      kindTab c.2 c.1.length).flatten).length ≤ N * 9 := by
    rw [List.length_flatten, List.map_map]
    have := List.sum_le_length_nsmul ((C.cons.map (List.length ∘
      fun c => (kindTab c.2 c.1.length).length :: kindTab c.2 c.1.length))) 9 (by
        intro b hb
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
        have := h8 c hc
        simp only [Function.comp_apply, List.length_cons]; omega)
    rw [List.length_map, smul_eq_mul] at this
    have := Nat.mul_le_mul_right 9 hlen
    omega
  -- domains
  have hdom := R_size_list_le (List.replicate C.nv 2) 3 (by
    intro x hx; rw [List.eq_of_mem_replicate hx]; exact R_size_nat_le 2)
  rw [List.length_replicate] at hdom
  -- scopes
  have hsc' := R_size_list_le (C.cons.map Prod.fst) (3 * N + 4) (by
    intro s hs
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hs
    have := R_size_list_le c.1 N (fun x hx => by
      have := R_size_nat_le x; have := (hsc c hc).2 x hx; omega)
    have := Nat.mul_le_mul_right (N + 1) (hsc c hc).1
    omega)
  rw [List.length_map] at hsc'
  have hdeg := R_size_list_le deg 1 (fun x _ => by simp)
  have e1 := Nat.mul_le_mul_right (E + 1) hflen
  have e2 := Nat.mul_le_mul_right 4 hnv
  have e3 := Nat.mul_le_mul_right (3 * N + 4 + 1) hlen
  nlinarith

/-! ### Bounds on a tuple -/

theorem R_len_le_size (t : SCT) (i : ℕ) : (t.2.2.1.getD i []).length ≤ size t := by
  rcases getD_mem_or t.2.2.1 i with h | h
  · have h1 := R_length_le_size (t.2.2.1.getD i [])
    have h2 := R_size_mem_le _ _ h
    simp only [size_prod]; omega
  · rw [h]; simp

theorem R_m_le_size (t : SCT) : t.2.2.1.length ≤ size t := by
  have := R_length_le_size t.2.2.1
  simp only [size_prod]; omega

theorem R_w_le_wmax (t : SCT) (i : ℕ) (hi : i < t.2.2.1.length) :
    t.2.2.2.getD i 0 ≤ wmax t := by
  unfold wmax
  apply le_foldr_max
  simp only [List.mem_map, List.mem_range]
  exact ⟨i, hi, rfl⟩

theorem R_wtL_le (t : SCT) (F : List ℕ) (hF : ∀ i ∈ F, i < t.2.2.1.length)
    (hlen : F.length ≤ t.2.2.1.length) : wtL t.2.2.2 F ≤ t.2.2.1.length * wmax t := by
  unfold wtL
  have h : ∀ x ∈ F.map (fun i => t.2.2.2.getD i 0), x ≤ wmax t := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact R_w_le_wmax t i (hF i hi)
  have := List.sum_le_length_nsmul _ _ h
  rw [List.length_map, smul_eq_mul] at this
  exact this.trans (Nat.mul_le_mul_right _ hlen)

private theorem R_gLen_ge (d : ℕ) (t : SCT) : t.2.2.1.length * wmax t + 1 + 4 ≤ gLen d t := by
  unfold gLen pbound freshL
  have : t.2.2.1.length * wmax t + 1 ≤ (min t.1 t.2.2.1.length + 1) * (t.2.2.1.length * wmax t + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- The bound `G = size t + gLen + 1`. -/
private abbrev Gb (d : ℕ) (t : SCT) : ℕ := size t + gLen d t + 1

theorem R_famB_WF (t : SCT) (j : ℕ) (pad : List Unit) (F : List ℕ) :
    (famBCsp t.2.2.1 t.2.2.2 j pad F).WF := by
  unfold famBCsp
  apply toBCspU_WF
  intro c hc
  rw [R_pkCspL_eq] at hc ⊢
  exact (pkCsp_scopes _ _ _ _ c hc).2

private theorem R_nv_le (d : ℕ) (t : SCT) (B : ℕ) (F : List ℕ) (hlen : F.length ≤ t.2.2.1.length) :
    (pkCspL t.2.2.1 t.2.2.2 B F).nv ≤ Gb d t * Gb d t := by
  rw [R_pkCspL_eq]
  have := pkCsp_nv_le (setsF t.2.2.1) (wtF t.2.2.2) B (size t) F (fun i _ =>
    (List.toFinset_card_le _).trans (R_len_le_size t i))
  have h2 := R_m_le_size t
  have h3 : (size t + 1) * F.length ≤ Gb d t * Gb d t :=
    Nat.mul_le_mul (by unfold Gb; omega) (by unfold Gb; omega)
  omega

private theorem R_famB_size (d : ℕ) (t : SCT) (j : ℕ) (F : List ℕ)
    (hF : ∀ i ∈ F, i < t.2.2.1.length) (hlen : F.length ≤ t.2.2.1.length) :
    size (famBCsp t.2.2.1 t.2.2.2 j (List.replicate (gLen d t) ()) F) ≤ 120 * Gb d t ^ 4 := by
  set G := Gb d t with hG
  have hG1 : 1 ≤ G := by rw [hG]; unfold Gb; omega
  have hgl : gLen d t + 1 ≤ G := by rw [hG]; unfold Gb; omega
  have hge := R_gLen_ge d t
  have hB : bigBL t.2.2.2 F ≤ t.2.2.1.length * wmax t + 1 := by
    unfold bigBL; have := R_wtL_le t F hF hlen; omega
  unfold famBCsp
  set C := pkCspL t.2.2.1 t.2.2.2 (bigBL t.2.2.2 F) F with hC
  have hnv := R_nv_le d t (bigBL t.2.2.2 F) F hlen
  have hsize := R_size_toBCspU C ((List.replicate (gLen d t) ()).take ((j + 1) * bigBL t.2.2.2 F))
    (G * G) (2 * gLen d t + 9) (by omega) (by rw [hC, R_pkCspL_len]; exact hnv) hnv
    (by
      intro c hc
      have := pkCsp_scopes _ _ _ _ c (by rw [hC, R_pkCspL_eq] at hc; exact hc)
      rw [← R_pkCspL_eq, ← hC] at this
      exact ⟨this.1, fun x hx => lt_of_lt_of_le (this.2.2 x hx) hnv⟩)
    (by
      intro c hc
      have hc' := hc
      simp only [hC, pkCspL, List.mem_append, List.mem_map, List.mem_range] at hc'
      rcases hc' with ⟨i, hi, rfl⟩ | hc'
      · have hFi : F.getD i 0 ∈ F := by
          rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
        have h1 := R_w_le_wmax t _ (hF _ hFi)
        have hm : 1 ≤ t.2.2.1.length := by have := hF _ hFi; omega
        have h2 : wmax t ≤ t.2.2.1.length * wmax t := Nat.le_mul_of_pos_left _ hm
        intro x hx
        have := R_kindTab_le _ _ _ (Or.inl rfl) x hx
        omega
      · intro x hx
        have := R_kindTab_le c.2 c.1.length 0 (Or.inr (R_elemConsL_kind _ _ _ _ c hc')) x hx
        omega)
  simp only [List.length_take, List.length_replicate] at hsize
  have h1 : min ((j + 1) * bigBL t.2.2.2 F) (gLen d t) ≤ G := by omega
  have h2 : 2 * gLen d t + 9 + 2 ≤ 11 * G := by omega
  have h3 : G * G * (2 * gLen d t + 9 + 2) ≤ G * G * (11 * G) := Nat.mul_le_mul_left _ h2
  have h4 : G ≤ G ^ 4 := by
    calc G = G ^ 1 := (pow_one G).symm
      _ ≤ G ^ 4 := Nat.pow_le_pow_right hG1 (by norm_num)
  have h5 : G * G ≤ G ^ 4 := by
    calc G * G = G ^ 2 := (sq G).symm
      _ ≤ G ^ 4 := Nat.pow_le_pow_right hG1 (by norm_num)
  have h6 : G * G * G ≤ G ^ 4 := by
    calc G * G * G = G ^ 3 := by ring
      _ ≤ G ^ 4 := Nat.pow_le_pow_right hG1 (by norm_num)
  have h7 : G * G * (3 * (G * G) + 5) ≤ 8 * G ^ 4 := by nlinarith
  nlinarith

private theorem R_pcCount_le (C : PCsp) (e : ℕ) : pcCount C e ≤ 2 ^ C.nv := by
  unfold pcCount
  refine (Finset.card_filter_le _ _).trans ?_
  simp

private theorem R_gf_size (d : ℕ) (t : SCT) (j : ℕ) (F : List ℕ)
    (hlen : F.length ≤ t.2.2.1.length) :
    size (gf tabEv (famBCsp t.2.2.1 t.2.2.2 j (List.replicate (gLen d t) ()) F)) ≤
      7 * Gb d t ^ 3 := by
  set G := Gb d t with hG
  have hG1 : 1 ≤ G := by rw [hG]; unfold Gb; omega
  have hgl : gLen d t + 1 ≤ G := by rw [hG]; unfold Gb; omega
  have hnv := R_nv_le d t (bigBL t.2.2.2 F) F hlen
  rw [← hG] at hnv
  have := R_size_list_le (gf tabEv (famBCsp t.2.2.1 t.2.2.2 j (List.replicate (gLen d t) ()) F))
    (G * G + 2) (by
      intro x hx
      simp only [gf, List.mem_map, List.mem_range] at hx
      obtain ⟨e, -, rfl⟩ := hx
      unfold famBCsp
      rw [gfCoef_toBCspU]
      have h1 := R_pcCount_le (pkCspL t.2.2.1 t.2.2.2 (bigBL t.2.2.2 F) F) e
      have h2 : (pcCount (pkCspL t.2.2.1 t.2.2.2 (bigBL t.2.2.2 F) F) e).size ≤
          (pkCspL t.2.2.1 t.2.2.2 (bigBL t.2.2.2 F) F).nv + 1 :=
        Nat.size_le.2 (lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by norm_num) (by omega)))
      simp only [size_nat]; omega)
  have hD : (gf tabEv (famBCsp t.2.2.1 t.2.2.2 j (List.replicate (gLen d t) ()) F)).length ≤ G := by
    simp only [gf, List.length_map, List.length_range, BCsp.D, BCsp.deg, famBCsp, toBCspU,
      List.length_take, List.length_replicate]
    omega
  have h3 := Nat.mul_le_mul_right (G * G + 2 + 1) hD
  have h4 : G * (G * G + 2 + 1) + 1 ≤ 7 * G ^ 3 := by nlinarith
  omega

private theorem R_famBestOf_lt (B j : ℕ) (g : List ℕ) (a : ℕ) (h : famBestOf B j g = some a) :
    a < B := by
  unfold famBestOf at h
  have := List.mem_of_getLast? h
  simp only [List.mem_filter, List.mem_range] at this
  omega

/-! ### The family loop -/

private theorem R_optMax_le {B : ℕ} {a b : Option ℕ} (ha : ∀ v, a = some v → v ≤ B)
    (hb : ∀ v, b = some v → v ≤ B) : ∀ v, optMax a b = some v → v ≤ B := by
  intro v h
  cases a with
  | none => exact hb v (by simpa [optMax] using h)
  | some a =>
    cases b with
    | none => exact ha v (by simpa [optMax] using h)
    | some b =>
      simp only [optMax, Option.some.injEq] at h
      subst h
      exact max_le (ha a rfl) (hb b rfl)

private theorem R_optMax_fold_le {α : Type} {B : ℕ} (f : α → Option ℕ) :
    ∀ (L : List α), (∀ y ∈ L, ∀ v, f y = some v → v ≤ B) → ∀ (acc : Option ℕ),
      (∀ v, acc = some v → v ≤ B) →
      ∀ v, L.foldl (fun acc y => optMax acc (f y)) acc = some v → v ≤ B
  | [], _, _, hacc => hacc
  | y :: L, hf, _, hacc => fun v h =>
    R_optMax_fold_le f L (fun z hz => hf z (List.mem_cons_of_mem _ hz)) _
      (R_optMax_le hacc (hf y List.mem_cons_self)) v h

private theorem R_size_opt_le (o : Option ℕ) (B : ℕ) (h : ∀ v, o = some v → v ≤ B) :
    size o ≤ B + 2 := by
  cases o with
  | none => simp
  | some v => have := h v rfl; have := R_size_nat_le v; simp only [size_some]; omega

private theorem R_famBestL_le (d : ℕ) (t : SCT) (j : ℕ) (F : List ℕ)
    (hF : ∀ i ∈ F, i < t.2.2.1.length) (hlen : F.length ≤ t.2.2.1.length) :
    ∀ v, famBestL t.2.2.1 t.2.2.2 j (List.replicate (gLen d t) ()) F = some v → v ≤ gLen d t := by
  intro v hv
  have h1 := R_famBestOf_lt _ _ _ _ hv
  have h2 := R_wtL_le t F hF hlen
  have h3 := R_gLen_ge d t
  unfold bigBL at h1
  omega

private theorem R_famLoop_runs (c1 cp x0 : ℕ) (c : ℝ) (e' : ℕ)
    (heng : ∀ b : BCsp, b.WF → ∃ T Sz : ℕ, T ≤ (engLam c tabEv b * (size b + 1)) ^ e' ∧
      Sz ≤ (engLam c tabEv b * (size b + 1)) ^ e' ∧ (engM c1 cp x0 tabEv).Runs b T Sz (gf tabEv b))
    (d : ℕ) (t : SCT) (j : ℕ) (fams : List (List ℕ))
    (hfams : ∀ F ∈ fams, (∀ i ∈ F, i < t.2.2.1.length) ∧ F.length ≤ t.2.2.1.length) (Λf : ℕ)
    (hΛ : ∀ F ∈ fams, engLam c tabEv (famBCsp t.2.2.1 t.2.2.2 j (List.replicate (gLen d t) ()) F)
      ≤ Λf) :
    ∃ T S : ℕ, T ≤ (fams.map fun F => engLam c tabEv
        (famBCsp t.2.2.1 t.2.2.2 j (List.replicate (gLen d t) ()) F) + 1).sum *
        ((Λf * (120 * Gb d t ^ 4 + 1)) ^ e' + 3) ∧
      S ≤ 2 * size ((((t, List.replicate (gLen d t) ()), j), fams) : PkF) + 2 * fams.length +
        (Λf * (120 * Gb d t ^ 4 + 1)) ^ e' + 7 * Gb d t ^ 3 + 2 * Gb d t + 20 ∧
      (famLoopM c1 cp x0).Runs ((((t, List.replicate (gLen d t) ()), j), fams) : PkF) T S
        ((fams.map (famBestL t.2.2.1 t.2.2.2 j (List.replicate (gLen d t) ()))).foldl optMax none) := by
  set zf : PkF := (((t, List.replicate (gLen d t) ()), j), fams) with hzf
  set G := Gb d t with hG
  set Z0 := (Λf * (120 * G ^ 4 + 1)) ^ e' with hZ0
  have hgl : gLen d t + 1 ≤ G := by rw [hG]; unfold Gb; omega
  have hfam : ∀ f, f < fams.length → fams.getD f [] ∈ fams := fun f hf => by
    rw [List.getD_eq_getElem _ _ hf]; exact List.getElem_mem _
  -- the engine on each family
  have hE : ∀ f : ℕ, ∃ T Sz : ℕ, T ≤ (engLam c tabEv (famB (zf, f)) * (size (famB (zf, f)) + 1)) ^ e' ∧
      Sz ≤ (engLam c tabEv (famB (zf, f)) * (size (famB (zf, f)) + 1)) ^ e' ∧
      (engM c1 cp x0 tabEv).Runs (famB (zf, f)) T Sz (gf tabEv (famB (zf, f))) :=
    fun f => heng _ (R_famB_WF _ _ _ _)
  choose Te Se hTe hSe hRe using hE
  have hEb : ∀ f, f < fams.length →
      (engLam c tabEv (famB (zf, f)) * (size (famB (zf, f)) + 1)) ^ e' ≤ Z0 := by
    intro f hf
    obtain ⟨h1, h2⟩ := hfams _ (hfam f hf)
    have hs : size (famB (zf, f)) ≤ 120 * G ^ 4 := R_famB_size d t j _ h1 h2
    have hl : engLam c tabEv (famB (zf, f)) ≤ Λf := hΛ _ (hfam f hf)
    exact Nat.pow_le_pow_left (Nat.mul_le_mul hl (by omega)) _
  have hbody : ∀ f < fams.length, (famBodyM c1 cp x0).Runs (zf, f) (Te f + 1 + 1)
      (size zf + fams.length + 1 + Z0 + 7 * G ^ 3 + G + 10)
      (famBestL t.2.2.1 t.2.2.2 j (List.replicate (gLen d t) ()) (fams.getD f [])) := by
    intro f hf
    obtain ⟨h1, h2⟩ := hfams _ (hfam f hf)
    have hr := Stepped.bind_runs (Stepped.mapIn_runs (f := famB) (hRe f))
      (Stepped.ofFun_runs famPost ((zf, f), gf tabEv (famB (zf, f))))
    refine hr.mono le_rfl ?_
    have hg : size (gf tabEv (famB (zf, f))) ≤ 7 * G ^ 3 := R_gf_size d t j _ h2
    have hv := R_size_opt_le (famPost ((zf, f), gf tabEv (famB (zf, f)))) (gLen d t)
      (R_famBestL_le d t j _ h1 h2)
    have hsf := R_size_nat_le f
    have := hSe f
    have := hEb f hf
    simp only [size_prod] at hv ⊢
    omega
  have h := Stepped.foldRange_runs (N := fun z : PkF => z.2.length) (M := famBodyM c1 cp x0)
    (g := fun acc _ o => optMax acc o) (c₀ := fun _ => none) (a := zf)
    (fun f => Te f + 1 + 1) (fun f => famBestL t.2.2.1 t.2.2.2 j (List.replicate (gLen d t) ()) (fams.getD f []))
    (G + 2) _ hbody
    (fun k _ => R_size_opt_le _ _ (fun v hv => by
      have := R_optMax_fold_le (B := gLen d t)
        (fun f => famBestL t.2.2.1 t.2.2.2 j (List.replicate (gLen d t) ()) (fams.getD f []))
        (List.range k) (fun f _ v hv => by
          rcases getD_mem_or fams f with hm | hm
          · exact R_famBestL_le d t j _ (hfams _ hm).1 (hfams _ hm).2 v hv
          · rw [hm] at hv
            exact R_famBestL_le d t j [] (by simp) (by simp) v hv)
        none (by simp) v hv
      omega))
  refine ⟨∑ y ∈ Finset.range fams.length, (Te y + 1 + 1 + 1),
    size zf + size fams.length + (G + 2 + (size zf + fams.length + 1 + Z0 + 7 * G ^ 3 + G + 10)) + 1,
    ?_, ?_, ?_⟩
  rotate_left 2
  · change (famLoopM c1 cp x0).Runs zf _ _ _
    have e1 := R_foldl_getD fams [] (famBestL t.2.2.1 t.2.2.2 j (List.replicate (gLen d t) ())) (fun acc o => optMax acc o) none
    change (Stepped.foldRange (fun z : PkF => z.2.length) (famBodyM c1 cp x0)
      (fun acc _ o => optMax acc o) (fun _ => none)).Runs zf _ _ _
    rw [← e1]
    exact h
  · rw [R_sum_range]
    conv_rhs => rw [← R_map_getD_range fams [], List.map_map]
    rw [← List.sum_map_mul_right]
    apply List.sum_le_sum
    intro f hf
    have hf' := List.mem_range.1 hf
    have := hTe f
    have := hEb f hf'
    change Te f + 1 + 1 + 1 ≤ (engLam c tabEv (famB (zf, f)) + 1) * (Z0 + 3)
    nlinarith
  · have := R_size_nat_le fams.length
    simp only [size_prod] at this ⊢
    omega

/-! ### One target -/

theorem R_mem_freqOutL {m D : ℕ} {L : List (List ℕ)} {F : List ℕ} (hF : F ∈ freqOutL m D L) :
    (∀ i ∈ F, i < m) ∧ F.length ≤ m := by
  simp only [freqOutL, List.mem_flatMap, List.mem_map] at hF
  obtain ⟨_, _, s, _, rfl⟩ := hF
  refine ⟨fun i hi => ?_, ?_⟩
  · simp only [freqSetL, List.mem_filter, List.mem_range] at hi
    exact hi.1
  · exact (List.length_filter_le _ _).trans (by simp)

theorem R_rOf_le (d : ℕ) (t : SCT) (j : ℕ) : rOf d t j ≤ j := by
  unfold rOf; split_ifs
  · exact le_rfl
  · exact Nat.div_le_self _ _

private theorem R_cube (V : ℕ) (hV : 1 ≤ V) : (V + 1) * (V * V + 2) ≤ 6 * V ^ 3 := by
  nlinarith

private theorem R_max?_le (l : List ℕ) (B : ℕ) (h : ∀ x ∈ l, x ≤ B) :
    ∀ v, l.max? = some v → v ≤ B := by
  intro v hv
  exact h v (List.max?_mem hv)

private theorem R_pkJM_runs (c1 cp x0 : ℕ) (c : ℝ) (e' : ℕ)
    (heng : ∀ b : BCsp, b.WF → ∃ T Sz : ℕ, T ≤ (engLam c tabEv b * (size b + 1)) ^ e' ∧
      Sz ≤ (engLam c tabEv b * (size b + 1)) ^ e' ∧ (engM c1 cp x0 tabEv).Runs b T Sz (gf tabEv b))
    (d : ℕ) (t : SCT) (j : ℕ) (hj : j ≤ t.2.2.1.length) (Λ : ℕ)
    (hterm : lpadN d ((t, List.replicate (gLen d t) ()), j) + rOf d t j + 1 +
      (if j < bParL d t.1 then 0
       else ((famsL d t (List.replicate (gLen d t) ()) j).map fun F =>
         engLam c tabEv (famBCsp t.2.2.1 t.2.2.2 j (List.replicate (gLen d t) ()) F) + 1).sum) ≤ Λ) :
    (∀ v, pkBestL d t (List.replicate (gLen d t) ()) j = some v → v ≤ gLen d t) ∧
    ∃ T S : ℕ, T + 1 ≤ (lpadN d ((t, List.replicate (gLen d t) ()), j) + rOf d t j + 1 +
      (if j < bParL d t.1 then 0
       else ((famsL d t (List.replicate (gLen d t) ()) j).map fun F =>
         engLam c tabEv (famBCsp t.2.2.1 t.2.2.2 j (List.replicate (gLen d t) ()) F) + 1).sum)) *
        ((Λ * (120 * Gb d t ^ 4 + 1)) ^ e' + 7) ∧
      S ≤ 300 * (Gb d t + Λ) ^ 3 + (Λ * (120 * Gb d t ^ 4 + 1)) ^ e' ∧
      (pkJM d c1 cp x0).Runs ((t, List.replicate (gLen d t) ()), j) T S
        (pkBestL d t (List.replicate (gLen d t) ()) j) := by
  set pad := List.replicate (gLen d t) () with hpad
  set m := t.2.2.1.length with hm
  set G := Gb d t with hG
  set Z0 := (Λ * (120 * G ^ 4 + 1)) ^ e' with hZ0
  set x : PkC × ℕ := ((t, pad), j) with hx
  set lp := lpadN d x with hlp
  set r := rOf d t j with hr
  set V := G + Λ with hV
  have hgl : gLen d t + 1 ≤ G := by rw [hG]; unfold Gb; omega
  have hmG : m + 1 ≤ G := by have := R_m_le_size t; rw [hG]; unfold Gb; omega
  have hst : size t + 1 ≤ G := by rw [hG]; unfold Gb; omega
  have hlpΛ : lp ≤ Λ := by omega
  have hrj : r ≤ j := R_rOf_le d t j
  have hV1 : 1 ≤ V := by omega
  have hV2 : V ≤ V ^ 2 := by nlinarith
  have hV3 : V ^ 2 ≤ V ^ 3 := by nlinarith
  have hV0 : 1 ≤ V ^ 3 := Nat.one_le_pow _ _ hV1
  have hlpe : lp = lpadLen d j r := by
    rw [hlp, hx]; unfold lpadN; rw [if_pos hj]
  have hP := R_primeTD_pos pad (pbound d t.2.2.1)
  -- sizes of the input
  have hsx : size x ≤ 4 * V := by
    have := R_size_nat_le j
    have e1 : size x = size t + size pad + size j := rfl
    rw [e1, hpad, R_size_replicate]; omega
  -- the level pad
  have hU := R_unaryM_runs (lpadN d) x
  rw [← hlp] at hU
  set y : (PkC × ℕ) × List Unit := (x, List.replicate lp ()) with hy
  have hsy : size y ≤ 7 * V := by
    have e1 : size y = size x + size (List.replicate lp ()) := rfl
    rw [e1, R_size_replicate]; omega
  -- the levels
  have hL := R_levM_runs d y
  have hry : rOf d y.1.1.1 y.1.2 = r := rfl
  rw [hry] at hL
  set L := levelsL (primeTD y.1.1.2 (pbound d y.1.1.1.2.2.1)) d y.1.2 y.1.1.1.2.2.1.length
    (psetsL d y.1.1.1.2.2.1) y.1.1.1.2.2.2 y.2 r with hLdef
  have hLlev : L = levOf d t pad j := by
    rw [hLdef]; unfold levOf; rw [← hlpe]
  have hLprops := R_levels_props _ d j m hP (psetsL d t.2.2.1) t.2.2.2 (List.replicate lp ()) r
  rw [← hLdef] at hLprops
  have hsL : size L ≤ 9 * V ^ 3 := by
    have := R_levels_size _ d j m hP (psetsL d t.2.2.1) t.2.2.2 (List.replicate lp ()) r r le_rfl
    rw [← hLdef, List.length_replicate] at this
    have h1 : (lp + 1) * (r * (m + 1) + 2) ≤ (V + 1) * (V * V + 2) :=
      Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 2)
    have := R_cube V hV1
    omega
  have hsr := R_size_nat_le r
  have e2 : y.2.length = lp := List.length_replicate
  have e3 : y.1.1.1.2.2.1.length = m := rfl
  rw [e2, e3] at hL
  replace hL : (levM d).Runs y (2 * r) (40 * V ^ 3) L := hL.mono le_rfl (by
    have h1 : (lp + 1) * (r * (m + 1) + 2) ≤ (V + 1) * (V * V + 2) :=
      Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 2)
    have := R_cube V hV1
    omega)
  have hbest : ∀ v, pkBestL d t pad j = some v → v ≤ gLen d t := by
    intro v hv
    unfold pkBestL at hv
    split_ifs at hv with hjb
    · rw [← hLlev] at hv
      refine R_max?_le _ _ ?_ v hv
      intro w hw
      obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hw
      have h1 := hLprops.2 Q hQ
      have := R_wtL_le t Q h1.2 (by omega)
      have := R_gLen_ge d t
      omega
    · rw [List.foldl_map] at hv
      exact R_optMax_fold_le _ _ (fun F hF => by
        have hF' := R_mem_freqOutL (by unfold famsL at hF; exact hF)
        exact R_famBestL_le d t j F hF'.1 hF'.2) none (by simp) v hv
  refine ⟨hbest, ?_⟩
  -- the branch
  set z : PkL := (y, L) with hz
  have hsz : size z ≤ 16 * V ^ 3 := by
    have e1 : size z = size y + size L := rfl
    omega
  obtain ⟨Tb, Sb, hTb, hSb, hRb⟩ : ∃ Tb Sb : ℕ, Tb ≤ (if j < bParL d t.1 then 0
       else ((famsL d t pad j).map fun F =>
         engLam c tabEv (famBCsp t.2.2.1 t.2.2.2 j pad F) + 1).sum) * (Z0 + 3) + 1 ∧
      Sb ≤ 100 * V ^ 3 + Z0 ∧
      (Stepped.branch (jSel d) localM (sparseM d c1 cp x0)).Runs z Tb Sb (pkBestL d t pad j) := by
    by_cases hjb : j < bParL d t.1
    · have hsel : jSel d z = .inl z := by unfold jSel; rw [if_pos hjb]
      have hR := Stepped.branch_runs_inl (M₂ := sparseM d c1 cp x0) hsel
        (Stepped.ofFun_runs (fun z : PkL => (z.2.map (wtL z.1.1.1.1.2.2.2)).max?) z)
      have hval : (z.2.map (wtL z.1.1.1.1.2.2.2)).max? = pkBestL d t pad j := by
        unfold pkBestL; rw [if_pos hjb, ← hLlev]
      rw [hval] at hR
      refine ⟨_, _, by simp, ?_, hR⟩
      have := R_size_opt_le (pkBestL d t pad j) (gLen d t) (by
        rw [← hval]
        apply R_max?_le
        intro w hw
        obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hw
        change wtL t.2.2.2 Q ≤ gLen d t
        have h1 := (hLprops.2 Q hQ)
        have := R_wtL_le t Q h1.2 (by omega)
        have := R_gLen_ge d t
        omega)
      have : 0 ≤ Z0 := Nat.zero_le _
      omega
    · have hsel : jSel d z = .inr z := by unfold jSel; rw [if_neg hjb]
      have hfams : freqOutL m (dPar d j (bParL d t.1)) (capL (List.replicate lp ()).length L) =
          famsL d t pad j := by
        unfold famsL; rw [hLlev, List.length_replicate, hlpe]
      set fams := famsL d t pad j with hfamsdef
      have hfΛ : (fams.map fun F => engLam c tabEv (famBCsp t.2.2.1 t.2.2.2 j pad F) + 1).sum ≤ Λ := by
        rw [if_neg hjb] at hterm; omega
      have hcnt : fams.length ≤ Λ := by
        have := List.length_le_sum_of_one_le
          (fams.map fun F => engLam c tabEv (famBCsp t.2.2.1 t.2.2.2 j pad F) + 1)
          (by intro b hb; obtain ⟨F, -, rfl⟩ := List.mem_map.1 hb; omega)
        rw [List.length_map] at this; omega
      have hmem : ∀ F ∈ fams, (∀ i ∈ F, i < m) ∧ F.length ≤ m := fun F hF =>
        R_mem_freqOutL (by rw [hfamsdef] at hF; unfold famsL at hF; exact hF)
      obtain ⟨T1, S1, hT1, hS1, hR1⟩ := R_famLoop_runs c1 cp x0 c e' heng d t j fams hmem Λ
        (fun F hF => by
          have := List.le_sum_of_mem (List.mem_map_of_mem
            (f := fun F => engLam c tabEv (famBCsp t.2.2.1 t.2.2.2 j pad F) + 1) hF)
          exact Nat.le_of_succ_le (this.trans hfΛ))
      rw [← hpad] at hT1 hS1 hR1
      rw [← hG] at hT1 hS1
      rw [← hZ0] at hT1 hS1
      have hR := Stepped.branch_runs_inr (M₁ := localM) hsel
        (Stepped.mapIn_runs (f := sparseIn d) (M := famLoopM c1 cp x0)
          (a := z) (by change (famLoopM c1 cp x0).Runs
                         ((x, freqOutL m _ (capL (List.replicate lp ()).length L))) _ _ _
                       rw [hfams]; exact hR1))
      have hval : (fams.map (famBestL t.2.2.1 t.2.2.2 j pad)).foldl optMax none =
          pkBestL d t pad j := by
        unfold pkBestL; rw [if_neg hjb]
      rw [hval] at hR
      refine ⟨_, _, ?_, ?_, hR⟩
      · rw [if_neg hjb]; omega
      · have hsF : size fams ≤ 7 * V ^ 3 := by
          have := R_size_list_le fams (m * (m + 1) + 1) (fun F hF =>
            R_size_idx m m F (hmem F hF).2 (hmem F hF).1)
          have h1 : fams.length * (m * (m + 1) + 1 + 1) ≤ (V + 1) * (V * V + 2) :=
            Nat.mul_le_mul (by omega) (Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 2)
          have := R_cube V hV1
          omega
        have hszf : size (((t, pad), j), fams) ≤ 11 * V ^ 3 := by
          have : size (((t, pad), j), fams) = size x + size fams := rfl
          omega
        have h7 : 7 * G ^ 3 ≤ 7 * V ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        omega
  -- assembling
  have hR2 := Stepped.bind_runs hL hRb
  have hR3 := Stepped.bind_runs hU hR2
  refine ⟨_, _, ?_, ?_, hR3⟩
  · have hZ : 1 ≤ Z0 + 7 := by omega
    set FT := (if j < bParL d t.1 then 0
       else ((famsL d t pad j).map fun F =>
         engLam c tabEv (famBCsp t.2.2.1 t.2.2.2 j pad F) + 1).sum) with hFT
    have h1 : FT * (Z0 + 3) ≤ FT * (Z0 + 7) := Nat.mul_le_mul_left _ (by omega)
    have h2 : (lp + r + 1) * 4 ≤ (lp + r + 1) * (Z0 + 7) := Nat.mul_le_mul_left _ (by omega)
    have : (lp + r + 1 + FT) * (Z0 + 7) = (lp + r + 1) * (Z0 + 7) + FT * (Z0 + 7) := by ring
    rw [this]
    omega
  · have hsxy : size x + (2 * size x + 4 * lp + 6) ≤ 18 * V := by omega
    have : size y + 40 * V ^ 3 ≤ 47 * V ^ 3 := by omega
    have : 18 * V ≤ 18 * V ^ 3 := by omega
    omega

/-! ### Arithmetic -/

private theorem R_arith (Y Z a X : ℕ) (hY : 2 ≤ Y) (hZ : Z ≤ Y ^ a)
    (hX : X ≤ 1000 * Y ^ 3 * (Z + 1)) : X ≤ Y ^ (a + 14) := by
  have h1 : 1000 ≤ Y ^ 10 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left hY 10)
  have h2 : Z + 1 ≤ Y ^ (a + 1) := by
    rw [pow_succ]
    have : 1 ≤ Y ^ a := Nat.one_le_pow _ _ (by omega)
    nlinarith
  calc X ≤ 1000 * Y ^ 3 * (Z + 1) := hX
    _ ≤ Y ^ 10 * Y ^ 3 * Y ^ (a + 1) := Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) h2
    _ = Y ^ (a + 14) := by rw [← pow_add, ← pow_add]; ring_nf

private theorem R_Z0_le (Y Λ G e' : ℕ) (hY : 2 ≤ Y) (hΛ : Λ ≤ Y) (hG : G ≤ Y) :
    (Λ * (120 * G ^ 4 + 1)) ^ e' ≤ Y ^ (12 * e') := by
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have h1 : 121 ≤ Y ^ 7 := le_trans (by norm_num) (Nat.pow_le_pow_left hY 7)
  have h2 : G ^ 4 ≤ Y ^ 4 := Nat.pow_le_pow_left hG 4
  have h3 : 1 ≤ Y ^ 4 := Nat.one_le_pow _ _ (by omega)
  calc Λ * (120 * G ^ 4 + 1) ≤ Y * (Y ^ 7 * Y ^ 4) := Nat.mul_le_mul hΛ (by nlinarith)
    _ = Y ^ 12 := by rw [← pow_add, ← pow_succ']

private theorem R_core_fold (v : ℕ → Option ℕ) (B : ℕ) (hv : ∀ y v', v y = some v' → v' ≤ B) :
    ∀ k, (List.range k).foldl (fun c y => max c ((v y).getD 0)) 0 ≤ B
  | 0 => by simp
  | k + 1 => by
    rw [Stepped.foldl_range_succ]
    refine max_le (R_core_fold v B hv k) ?_
    cases h : v k with
    | none => simp
    | some a => simpa using hv k a h

theorem pkMainM_runs (d c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ e : ℕ, ∀ t : SCT, ∃ T S : ℕ,
      T ≤ (pkLam c d t * (size t + 1)) ^ e ∧ S ≤ (pkLam c d t * (size t + 1)) ^ e ∧
        (pkMainM d c1 cp x0).Runs t T S (pkSolveL d t) := by
  obtain ⟨x0, c, hc, e', heng⟩ := engM_runs c1 hc1 cp
  refine ⟨x0, c, hc, 12 * e' + 14, fun t => ?_⟩
  set pad := List.replicate (gLen d t) () with hpad
  set Λ := pkLam c d t with hΛ
  set G := Gb d t with hG
  set N := min t.1 t.2.2.1.length + 1 with hN
  set Z0 := (Λ * (120 * G ^ 4 + 1)) ^ e' with hZ0
  set Y := Λ * (size t + 1) with hY
  set term : ℕ → ℕ := fun j => lpadN d ((t, List.replicate (gLen d t) ()), j) + rOf d t j + 1 +
      (if j < bParL d t.1 then 0
       else ((famsL d t (List.replicate (gLen d t) ()) j).map fun F =>
         engLam c tabEv (famBCsp t.2.2.1 t.2.2.2 j (List.replicate (gLen d t) ()) F) + 1).sum)
    with hterm
  have hΛsum : Λ = gLen d t + ((List.range N).map term).sum := rfl
  have hterm_le : ∀ j < N, term j ≤ Λ := by
    intro j hj
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := term) (List.mem_range.2 hj))
    omega
  -- the targets
  have hJ : ∀ j : ℕ, ∃ T S : ℕ, j < N → (∀ v, pkBestL d t pad j = some v → v ≤ gLen d t) ∧
      T + 1 ≤ term j * (Z0 + 7) ∧ S ≤ 300 * (G + Λ) ^ 3 + Z0 ∧
      (pkJM d c1 cp x0).Runs ((t, pad), j) T S (pkBestL d t pad j) := by
    intro j
    by_cases hj : j < N
    · obtain ⟨hb, T, S, h1, h2, h3⟩ := R_pkJM_runs c1 cp x0 c e' (heng tabEv) d t j (by omega) Λ
        (hterm_le j hj)
      exact ⟨T, S, fun _ => ⟨hb, h1, h2, h3⟩⟩
    · exact ⟨0, 0, fun h => absurd h hj⟩
  choose Tj Sj hTj using hJ
  have hcore := Stepped.foldRange_runs (N := fun c : PkC => min c.1.1 c.1.2.2.1.length + 1)
    (M := pkJM d c1 cp x0) (g := fun acc _ o => max acc (o.getD 0)) (c₀ := fun _ => 0)
    (a := ((t, pad) : PkC)) Tj (fun j => pkBestL d t pad j) (gLen d t + 2) (300 * (G + Λ) ^ 3 + Z0)
    (fun j hj => (hTj j hj).2.2.2.mono le_rfl (hTj j hj).2.2.1)
    (fun k hk => by
      have := R_core_fold (fun j => if j < N then pkBestL d t pad j else none) (gLen d t)
        (fun y v hv => by
          split_ifs at hv with hy
          · exact (hTj y hy).1 v hv) k
      have e1 : (List.range k).foldl (fun c y => max c ((if y < N then pkBestL d t pad y
          else none).getD 0)) 0 = (List.range k).foldl (fun c y => max c ((pkBestL d t pad y).getD 0)) 0 := by
        apply List.foldl_ext
        intro c y hy
        have : y < N := lt_of_lt_of_le (List.mem_range.1 hy) hk
        rw [if_pos this]
      rw [e1] at this
      have := R_size_nat_le ((List.range k).foldl (fun c y => max c ((pkBestL d t pad y).getD 0)) 0)
      omega)
  have hval : (List.range N).foldl (fun c y => max c ((pkBestL d t pad y).getD 0)) 0 =
      pkSolveL d t := by
    unfold pkSolveL; rw [List.foldl_map]
  change (pkCoreM d c1 cp x0).Runs (t, pad) _ _
    ((List.range N).foldl (fun c y => max c ((pkBestL d t pad y).getD 0)) 0) at hcore
  rw [hval] at hcore
  have hU := R_unaryM_runs (gLen d) t
  have hR := Stepped.bind_runs hU hcore
  -- bounds
  have hge := R_gLen_ge d t
  have hgΛ : gLen d t ≤ Λ := by omega
  have hst : 4 ≤ size t := by
    have h1 : 1 ≤ size t.1 := by simp
    have h2 : 1 ≤ size t.2.1 := by simp
    have h3 : 1 ≤ size t.2.2.1 := by simp
    have h4 : 1 ≤ size t.2.2.2 := by simp
    have : size t = size t.1 + size t.2.1 + size t.2.2.1 + size t.2.2.2 := by
      simp only [size_prod]; ring
    omega
  have hY1 : size t + 2 * Λ + 1 ≤ Y := by
    have h1 : Λ * 4 ≤ Λ * size t := Nat.mul_le_mul_left _ hst
    have h2 : 5 * size t ≤ Λ * size t := Nat.mul_le_mul_right _ (by omega)
    have : Y = Λ * size t + Λ := by rw [hY]; ring
    omega
  have hY2 : 2 ≤ Y := by omega
  have hGY : G ≤ Y := by rw [hG]; unfold Gb; omega
  have hΛY : Λ ≤ Y := by omega
  have hVY : G + Λ ≤ Y := by rw [hG]; unfold Gb; omega
  have hZY := R_Z0_le Y Λ G e' hY2 hΛY hGY
  have hY3 : 1 ≤ Y ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hYY3 : Y ≤ Y ^ 3 := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hV3 : (G + Λ) ^ 3 ≤ Y ^ 3 := Nat.pow_le_pow_left hVY 3
  refine ⟨_, _, ?_, ?_, hR⟩
  · apply R_arith Y Z0 (12 * e') _ hY2 hZY
    have hsum : ∑ y ∈ Finset.range N, (Tj y + 1) ≤ Λ * (Z0 + 7) := by
      calc ∑ y ∈ Finset.range N, (Tj y + 1) ≤ ∑ y ∈ Finset.range N, term y * (Z0 + 7) :=
            Finset.sum_le_sum fun y hy => (hTj y (Finset.mem_range.1 hy)).2.1
        _ = ((List.range N).map term).sum * (Z0 + 7) := by
            rw [← Finset.sum_mul, R_sum_range]
        _ ≤ Λ * (Z0 + 7) := Nat.mul_le_mul_right _ (by omega)
    change 2 * gLen d t + 1 + ∑ y ∈ Finset.range N, (Tj y + 1) ≤ _
    have h1 : Λ * (Z0 + 7) ≤ Y * (Z0 + 7) := Nat.mul_le_mul_right _ hΛY
    have h2 : Y * (Z0 + 7) ≤ Y ^ 3 * (Z0 + 7) := Nat.mul_le_mul_right _ hYY3
    nlinarith
  · apply R_arith Y Z0 (12 * e') _ hY2 hZY
    have hsN := R_size_nat_le N
    have hNm : N ≤ size t + 1 := by have := R_m_le_size t; omega
    change max (size t + (2 * size t + 4 * gLen d t + 6)) (size t + size pad + size N +
      (gLen d t + 2 + (300 * (G + Λ) ^ 3 + Z0)) + 1) + 1 ≤ _
    rw [hpad, R_size_replicate]
    have h1 : 300 * (G + Λ) ^ 3 ≤ 300 * Y ^ 3 := Nat.mul_le_mul_left _ hV3
    have h2 : Y ^ 3 * 1 ≤ Y ^ 3 * (Z0 + 1) := Nat.mul_le_mul_left _ (by omega)
    have h3 : Z0 ≤ Y ^ 3 * (Z0 + 1) := by nlinarith
    have hsY : size t ≤ Y := by omega
    have hgY : gLen d t ≤ Y := by omega
    rw [mul_assoc]
    refine Nat.succ_le_of_lt (lt_of_le_of_lt (max_le_add_of_nonneg (Nat.zero_le _) (Nat.zero_le _)) ?_)
    omega

end RingCSP.Cont.Pack
