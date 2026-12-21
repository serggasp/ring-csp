module

public import RingCSP.Cont.SCEta

@[expose] public section

namespace RingCSP.Cont.SC

open Finset RingCSPSpecCont RingCSP.Cont

/-! ### Generic: the value of an assignment -/

private def gv (P : SCCsp) (φ : Fin P.nv → Bool) (j : ℕ) : Option ℕ :=
  P.ev j ((P.scopes.getD j []).map fun x => if h : x < P.nv then (φ ⟨x, h⟩).toNat else 0)

private theorem valueOf_eq (P : SCCsp) (φ : Fin P.nv → Bool) : P.valueOf φ =
    if ∀ j < P.scopes.length, (gv P φ j).isSome then
      some (∑ j ∈ Finset.range P.scopes.length, (gv P φ j).getD 0) else none := by
  unfold SCCsp.valueOf
  generalize P.scopes.length = N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases h : ∀ j < N, (gv P φ j).isSome
    · rw [if_pos h]
      rcases hg : gv P φ N with _ | a
      · rw [if_neg]
        · unfold gv at hg; rw [hg]
        · intro h'; have := h' N (by omega); rw [hg] at this; simp at this
      · rw [if_pos]
        · have hga : (gv P φ N).getD 0 = a := by rw [hg]; rfl
          unfold gv at hg; rw [hg, Finset.sum_range_succ, hga]
        · intro j hj
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
          · exact h j hj
          · subst hj; simp [hg]
    · rw [if_neg h, if_neg]
      intro h'; exact h fun j hj => h' j (by omega)

/-! ### Arithmetic of blocks -/

private theorem divmod {z : ℕ} (p q : ℕ) (hq : q < z) :
    (p * z + q) / z = p ∧ (p * z + q) % z = q := by
  have hz : 0 < z := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hz, Nat.div_eq_of_lt hq, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]

private theorem lt_sq {z p q : ℕ} (hp : p < z) (hq : q < z) : p * z + q < z * z := by
  nlinarith

private theorem blk_lt {z b : ℕ} (hb : b < z * z) :
    b / z < z ∧ b % z < z ∧ b / z * z + b % z = b := by
  have hz : 0 < z := by
    rcases Nat.eq_zero_or_pos z with h | h
    · subst h; simp at hb
    · exact h
  refine ⟨(Nat.div_lt_iff_lt_mul hz).2 hb, Nat.mod_lt _ hz, Nat.div_add_mod' b z⟩

variable (I : SCInst) (r : List ℕ)

private theorem scZ_pos : 0 < scZ I := by unfold scZ; omega

/-! ### Offsets -/

private theorem scOff_succ (b : ℕ) : scOff I r (b + 1) = scOff I r b + scBits I r b := by
  simp [scOff, List.range_succ]

private theorem scOff_mono {b b' : ℕ} (h : b ≤ b') : scOff I r b ≤ scOff I r b' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [scOff_succ]; omega

private theorem exists_blk (N x : ℕ) (hx : x < scOff I r N) :
    ∃ b < N, scOff I r b ≤ x ∧ x < scOff I r b + scBits I r b := by
  induction N with
  | zero => simp [scOff] at hx
  | succ N ih =>
    rw [scOff_succ] at hx
    by_cases h : x < scOff I r N
    · obtain ⟨b, hb, h1, h2⟩ := ih h
      exact ⟨b, by omega, h1, h2⟩
    · exact ⟨N, by omega, by omega, hx⟩

private theorem blk_unique {b b' x : ℕ} (h1 : scOff I r b ≤ x) (h2 : x < scOff I r b + scBits I r b)
    (h1' : scOff I r b' ≤ x) (h2' : x < scOff I r b' + scBits I r b') : b = b' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := scOff_mono I r (show b + 1 ≤ b' by omega)
    rw [scOff_succ] at this; omega
  · have := scOff_mono I r (show b' + 1 ≤ b by omega)
    rw [scOff_succ] at this; omega

/-! ### Values of blocks -/

private def vl (φ : Fin (scCsp I r).nv → Bool) (x : ℕ) : ℕ :=
  if h : x < (scCsp I r).nv then (φ ⟨x, h⟩).toNat else 0

private def bv (φ : Fin (scCsp I r).nv → Bool) (b : ℕ) : List ℕ := (scBlkVars I r b).map (vl I r φ)

private theorem bv_length (φ : Fin (scCsp I r).nv → Bool) (b : ℕ) :
    (bv I r φ b).length = scBits I r b := by simp [bv, scBlkVars]

private theorem bv_lt2 (φ : Fin (scCsp I r).nv → Bool) (b : ℕ) : ∀ v ∈ bv I r φ b, v < 2 := by
  intro v hv
  simp only [bv, scBlkVars, List.map_map, List.mem_map, List.mem_range, Function.comp] at hv
  obtain ⟨t, _, rfl⟩ := hv
  unfold vl
  split_ifs
  · cases φ _ <;> simp
  · omega

private def PR (b : ℕ) : List (ℕ × ℕ) := scPairs I (b / scZ I) (b % scZ I)

private def code (φ : Fin (scCsp I r).nv → Bool) (b : ℕ) : ℕ := ofBitsL (bv I r φ b)

private def valid (φ : Fin (scCsp I r).nv → Bool) (b : ℕ) : Prop :=
  code I r φ b < Nat.choose (PR I b).length (r.getD b 0)

private instance (φ : Fin (scCsp I r).nv → Bool) (b : ℕ) : Decidable (valid I r φ b) :=
  inferInstanceAs (Decidable (_ < _))

private def dec (φ : Fin (scCsp I r).nv → Bool) (b : ℕ) : List (ℕ × ℕ) :=
  (unrankSub (PR I b).length (r.getD b 0) (code I r φ b)).map fun pos => (PR I b).getD pos (0, 0)

private theorem scDecode_eq (φ : Fin (scCsp I r).nv → Bool) (b : ℕ) :
    scDecode I r b (bv I r φ b) = if valid I r φ b then some (dec I r φ b) else none := rfl

private theorem decAll (φ : Fin (scCsp I r).nv → Bool) (bs : List ℕ) :
    scDecodeAll I r bs (bs.flatMap (bv I r φ)) =
      if ∀ b ∈ bs, valid I r φ b then some (bs.flatMap (dec I r φ)) else none := by
  induction bs with
  | nil => simp [scDecodeAll]
  | cons b bs ih =>
    rw [List.flatMap_cons]
    simp only [scDecodeAll]
    rw [List.take_left' (bv_length I r φ b), List.drop_left' (bv_length I r φ b), scDecode_eq, ih]
    by_cases hb : valid I r φ b
    · rw [if_pos hb]
      by_cases hbs : ∀ b ∈ bs, valid I r φ b
      · rw [if_pos hbs, if_pos (List.forall_mem_cons.2 ⟨hb, hbs⟩)]; rfl
      · rw [if_neg hbs, if_neg (fun h => hbs (List.forall_mem_cons.1 h).2)]; rfl
    · rw [if_neg hb, if_neg (fun h => hb (List.forall_mem_cons.1 h).1)]; rfl

/-! ### The constraints -/

private theorem scopes_length : (scCsp I r).scopes.length = 2 * scZ I := by simp [scCsp]

private theorem gv_eq (φ : Fin (scCsp I r).nv → Bool) {j : ℕ} (hj : j < 2 * scZ I) :
    gv (scCsp I r) φ j = (scCsp I r).ev j ((scCBlocks I j).flatMap (bv I r φ)) := by
  have : (scCsp I r).scopes.getD j [] = (scCBlocks I j).flatMap (scBlkVars I r) := by
    simp [scCsp, hj]
  unfold gv
  rw [this, List.map_flatMap]
  rfl

private def Cq (sel : List (ℕ × ℕ)) (j : ℕ) : Prop :=
  (sel.map Prod.snd).Nodup ∧
    (sel.map Prod.snd).length = ((List.range I.n).filter fun u => u % scZ I = j).length

private theorem gv_lt (φ : Fin (scCsp I r).nv → Bool) {j : ℕ} (hj : j < scZ I) :
    (gv (scCsp I r) φ j).isSome ↔
      (∀ b ∈ scCBlocks I j, valid I r φ b) ∧ Cq I ((scCBlocks I j).flatMap (dec I r φ)) j := by
  rw [gv_eq I r φ (by omega)]
  show (match scDecodeAll I r (scCBlocks I j) ((scCBlocks I j).flatMap (bv I r φ)) with
    | none => none
    | some sel =>
      if j < scZ I then
        if (sel.map Prod.snd).Nodup ∧
            (sel.map Prod.snd).length = ((List.range I.n).filter fun u => u % scZ I = j).length
        then some 0 else none
      else some (setWt I.wtOf (sel.map Prod.fst).toFinset)).isSome ↔ _
  rw [decAll]
  by_cases hv : ∀ b ∈ scCBlocks I j, valid I r φ b
  · rw [if_pos hv]
    simp only [if_pos hj]
    unfold Cq
    split_ifs with h
    · simp only [Option.isSome_some, true_iff]; exact ⟨hv, h⟩
    · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; exact fun h' => h h'.2
  · rw [if_neg hv]
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; exact fun h' => hv h'.1

private theorem gv_ge (φ : Fin (scCsp I r).nv → Bool) {j : ℕ} (hj : ¬ j < scZ I)
    (hj' : j < 2 * scZ I) :
    gv (scCsp I r) φ j = if ∀ b ∈ scCBlocks I j, valid I r φ b then
      some (setWt I.wtOf (((scCBlocks I j).flatMap (dec I r φ)).map Prod.fst).toFinset)
      else none := by
  rw [gv_eq I r φ hj']
  show (match scDecodeAll I r (scCBlocks I j) ((scCBlocks I j).flatMap (bv I r φ)) with
    | none => none
    | some sel =>
      if j < scZ I then
        if (sel.map Prod.snd).Nodup ∧
            (sel.map Prod.snd).length = ((List.range I.n).filter fun u => u % scZ I = j).length
        then some 0 else none
      else some (setWt I.wtOf (sel.map Prod.fst).toFinset)) = _
  rw [decAll]
  by_cases hv : ∀ b ∈ scCBlocks I j, valid I r φ b
  · rw [if_pos hv, if_pos hv]
    simp only [if_neg hj]
  · rw [if_neg hv, if_neg hv]

private theorem gv_lt_val (φ : Fin (scCsp I r).nv → Bool) {j : ℕ} (hj : j < scZ I) :
    (gv (scCsp I r) φ j).getD 0 = 0 := by
  rw [gv_eq I r φ (by omega)]
  show (match scDecodeAll I r (scCBlocks I j) ((scCBlocks I j).flatMap (bv I r φ)) with
    | none => none
    | some sel =>
      if j < scZ I then
        if (sel.map Prod.snd).Nodup ∧
            (sel.map Prod.snd).length = ((List.range I.n).filter fun u => u % scZ I = j).length
        then some 0 else none
      else some (setWt I.wtOf (sel.map Prod.fst).toFinset)).getD 0 = 0
  rcases scDecodeAll I r (scCBlocks I j) ((scCBlocks I j).flatMap (bv I r φ)) with _ | sel
  · rfl
  · simp only [if_pos hj]
    split_ifs <;> rfl

private theorem CB_col {q : ℕ} (hq : q < scZ I) :
    scCBlocks I q = (List.range (scZ I)).map fun p => p * scZ I + q := by
  simp [scCBlocks, hq]

private theorem CB_row {p : ℕ} :
    scCBlocks I (scZ I + p) = (List.range (scZ I)).map fun q => p * scZ I + q := by
  simp [scCBlocks]

/-! ### Pairs -/

private theorem mem_scPairs (p q : ℕ) (x : ℕ × ℕ) :
    x ∈ scPairs I p q ↔ x.1 < I.m ∧ x.1 % scZ I = p ∧ x.2 ∈ I.setOf x.1 ∧ x.2 % scZ I = q := by
  obtain ⟨i, u⟩ := x
  simp only [scPairs, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map,
    Finset.mem_sort, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨i', ⟨hi, hp⟩, u', ⟨hu, hq⟩, rfl, rfl⟩
    exact ⟨hi, hp, hu, hq⟩
  · rintro ⟨hi, hp, hu, hq⟩
    exact ⟨i, ⟨hi, hp⟩, u, ⟨hu, hq⟩, rfl, rfl⟩

private theorem nodup_scPairs (p q : ℕ) : (scPairs I p q).Nodup := by
  unfold scPairs
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · refine List.Nodup.map (fun a b h => by simpa using h) ?_
    exact List.Nodup.filter _ (Finset.sort_nodup _ _)
  · refine List.Pairwise.imp_of_mem ?_ (List.Nodup.filter _ (List.nodup_range))
    intro a b _ _ hab x hx hx'
    simp only [List.mem_map] at hx hx'
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, h⟩ := hx'
    simp only [Prod.mk.injEq] at h
    exact hab h.1.symm

private theorem dec_sub (φ : Fin (scCsp I r).nv → Bool) (b : ℕ) (hv : valid I r φ b) :
    ∀ x ∈ dec I r φ b, x ∈ PR I b := by
  intro x hx
  simp only [dec, List.mem_map] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  have := (unrankSub_spec _ _ _ hv).2.2 t ht
  rw [List.getD_eq_getElem _ _ this]
  exact List.getElem_mem this

private theorem dec_nodup (φ : Fin (scCsp I r).nv → Bool) (b : ℕ) (hv : valid I r φ b) :
    (dec I r φ b).Nodup := by
  obtain ⟨_, h2, h3⟩ := unrankSub_spec _ _ _ hv
  refine List.Nodup.map_on ?_ h2.nodup
  intro x hx y hy hxy
  have hx' := h3 x hx
  have hy' := h3 y hy
  rw [List.getD_eq_getElem _ _ hx', List.getD_eq_getElem _ _ hy'] at hxy
  exact ((nodup_scPairs I _ _).getElem_inj_iff).1 hxy

/-! ### Semi-matchings and matching assignments -/

private def Psel (σ : Fin I.n → Fin I.m) (b : ℕ) : Finset (ℕ × ℕ) :=
  (univ.filter fun u : Fin I.n => (u : ℕ) % scZ I = b % scZ I ∧ (σ u : ℕ) % scZ I = b / scZ I).image
    fun u => ((σ u : ℕ), (u : ℕ))

private theorem mem_Psel (σ : Fin I.n → Fin I.m) (b : ℕ) (x : ℕ × ℕ) :
    x ∈ Psel I σ b ↔ ∃ u : Fin I.n, (u : ℕ) % scZ I = b % scZ I ∧
      (σ u : ℕ) % scZ I = b / scZ I ∧ x = ((σ u : ℕ), (u : ℕ)) := by
  simp only [Psel, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, ⟨h1, h2⟩, rfl⟩; exact ⟨u, h1, h2, rfl⟩
  · rintro ⟨u, h1, h2, rfl⟩; exact ⟨u, ⟨h1, h2⟩, rfl⟩

private theorem Psel_sub (σ : Fin I.n → Fin I.m) (hσ : IsSemi I σ) (b : ℕ) :
    ∀ x ∈ Psel I σ b, x ∈ PR I b := by
  intro x hx
  obtain ⟨u, h1, h2, rfl⟩ := (mem_Psel I σ b x).1 hx
  rw [PR, mem_scPairs]
  exact ⟨(σ u).2, h2, hσ u, h1⟩

private def posσ (σ : Fin I.n → Fin I.m) (b : ℕ) : Finset ℕ :=
  (range (PR I b).length).filter fun t => (PR I b).getD t (0, 0) ∈ Psel I σ b

private def Match (φ : Fin (scCsp I r).nv → Bool) (σ : Fin I.n → Fin I.m) : Prop :=
  ∀ b < scZ I * scZ I, valid I r φ b ∧
    (unrankSub (PR I b).length (r.getD b 0) (code I r φ b)).toFinset = posσ I σ b

private theorem mem_dec (φ : Fin (scCsp I r).nv → Bool) (σ : Fin I.n → Fin I.m)
    (hσ : IsSemi I σ) (b : ℕ) (_hv : valid I r φ b)
    (hpos : (unrankSub (PR I b).length (r.getD b 0) (code I r φ b)).toFinset = posσ I σ b)
    (x : ℕ × ℕ) : x ∈ dec I r φ b ↔ x ∈ Psel I σ b := by
  constructor
  · intro hx
    simp only [dec, List.mem_map] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    have : t ∈ posσ I σ b := by rw [← hpos]; simpa using ht
    exact (Finset.mem_filter.1 this).2
  · intro hx
    obtain ⟨t, ht, hte⟩ := List.getElem_of_mem (Psel_sub I σ hσ b x hx)
    have htp : t ∈ posσ I σ b := by
      simp only [posσ, Finset.mem_filter, Finset.mem_range]
      rw [List.getD_eq_getElem _ _ ht, hte]
      exact ⟨ht, hx⟩
    rw [← hpos, List.mem_toFinset] at htp
    simp only [dec, List.mem_map]
    exact ⟨t, htp, by rw [List.getD_eq_getElem _ _ ht, hte]⟩

private theorem card_posσ (σ : Fin I.n → Fin I.m) (hσ : IsSemi I σ) (b : ℕ) :
    (posσ I σ b).card = semiCnt I σ (b / scZ I) (b % scZ I) := by
  have h1 : (posσ I σ b).card = (Psel I σ b).card := by
    refine Finset.card_nbij (fun t => (PR I b).getD t (0, 0)) ?_ ?_ ?_
    · intro t ht
      exact (Finset.mem_filter.1 ht).2
    · intro t ht t' ht' h
      have ht1 := Finset.mem_range.1 (Finset.mem_filter.1 ht).1
      have ht1' := Finset.mem_range.1 (Finset.mem_filter.1 ht').1
      simp only at h
      rw [List.getD_eq_getElem _ _ ht1, List.getD_eq_getElem _ _ ht1'] at h
      exact ((nodup_scPairs I _ _).getElem_inj_iff).1 h
    · intro x hx
      obtain ⟨t, ht, hte⟩ := List.getElem_of_mem (Psel_sub I σ hσ b x hx)
      refine ⟨t, ?_, ?_⟩
      · simp only [posσ, Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
        rw [List.getD_eq_getElem _ _ ht, hte]
        exact ⟨ht, hx⟩
      · simp only
        rw [List.getD_eq_getElem _ _ ht, hte]
  rw [h1, Psel, Finset.card_image_of_injective]
  · rfl
  · intro u u' h
    simp only [Prod.mk.injEq] at h
    exact Fin.ext h.2

/-! ### (A) A matching assignment has the value of the semi-matching -/

private theorem memL (φ : Fin (scCsp I r).nv → Bool) (σ : Fin I.n → Fin I.m) (hσ : IsSemi I σ)
    (hM : Match I r φ σ) {q : ℕ} (hq : q < scZ I) (x : ℕ × ℕ) :
    x ∈ (scCBlocks I q).flatMap (dec I r φ) ↔
      ∃ u : Fin I.n, (u : ℕ) % scZ I = q ∧ x = ((σ u : ℕ), (u : ℕ)) := by
  rw [CB_col I hq, List.flatMap_map, List.mem_flatMap]
  constructor
  · rintro ⟨p, hp, hx⟩
    rw [List.mem_range] at hp
    have hb := lt_sq hp hq
    rw [mem_dec I r φ σ hσ _ (hM _ hb).1 (hM _ hb).2, mem_Psel, (divmod p q hq).1,
      (divmod p q hq).2] at hx
    obtain ⟨u, h1, _, rfl⟩ := hx
    exact ⟨u, h1, rfl⟩
  · rintro ⟨u, h1, rfl⟩
    have hp : (σ u : ℕ) % scZ I < scZ I := Nat.mod_lt _ (scZ_pos I)
    refine ⟨(σ u : ℕ) % scZ I, List.mem_range.2 hp, ?_⟩
    have hb := lt_sq hp hq
    rw [mem_dec I r φ σ hσ _ (hM _ hb).1 (hM _ hb).2, mem_Psel, (divmod _ q hq).1,
      (divmod _ q hq).2]
    exact ⟨u, h1, rfl, rfl⟩

private theorem memR (φ : Fin (scCsp I r).nv → Bool) (σ : Fin I.n → Fin I.m) (hσ : IsSemi I σ)
    (hM : Match I r φ σ) {p : ℕ} (hp : p < scZ I) (x : ℕ × ℕ) :
    x ∈ (scCBlocks I (scZ I + p)).flatMap (dec I r φ) ↔
      ∃ u : Fin I.n, (σ u : ℕ) % scZ I = p ∧ x = ((σ u : ℕ), (u : ℕ)) := by
  rw [CB_row I, List.flatMap_map, List.mem_flatMap]
  constructor
  · rintro ⟨q, hq, hx⟩
    rw [List.mem_range] at hq
    have hb := lt_sq hp hq
    rw [mem_dec I r φ σ hσ _ (hM _ hb).1 (hM _ hb).2, mem_Psel, (divmod p q hq).1,
      (divmod p q hq).2] at hx
    obtain ⟨u, _, h2, rfl⟩ := hx
    exact ⟨u, h2, rfl⟩
  · rintro ⟨u, h2, rfl⟩
    have hq : (u : ℕ) % scZ I < scZ I := Nat.mod_lt _ (scZ_pos I)
    refine ⟨(u : ℕ) % scZ I, List.mem_range.2 hq, ?_⟩
    have hb := lt_sq hp hq
    rw [mem_dec I r φ σ hσ _ (hM _ hb).1 (hM _ hb).2, mem_Psel, (divmod p _ hq).1,
      (divmod p _ hq).2]
    exact ⟨u, rfl, h2, rfl⟩

private theorem Cq_of_match (φ : Fin (scCsp I r).nv → Bool) (σ : Fin I.n → Fin I.m)
    (hσ : IsSemi I σ) (hM : Match I r φ σ) {q : ℕ} (hq : q < scZ I) :
    Cq I ((scCBlocks I q).flatMap (dec I r φ)) q := by
  have hnd : ((scCBlocks I q).flatMap (dec I r φ)).Nodup := by
    rw [CB_col I hq, List.flatMap_map, List.nodup_flatMap]
    refine ⟨fun p hp => ?_, ?_⟩
    · rw [List.mem_range] at hp
      exact dec_nodup I r φ _ (hM _ (lt_sq hp hq)).1
    · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro p p' hp hp' hne x hx hx'
      rw [List.mem_range] at hp hp'
      rw [mem_dec I r φ σ hσ _ (hM _ (lt_sq hp hq)).1 (hM _ (lt_sq hp hq)).2, mem_Psel,
        (divmod p q hq).1] at hx
      rw [mem_dec I r φ σ hσ _ (hM _ (lt_sq hp' hq)).1 (hM _ (lt_sq hp' hq)).2, mem_Psel,
        (divmod p' q hq).1] at hx'
      obtain ⟨u, _, h2, rfl⟩ := hx
      obtain ⟨u', _, h2', h'⟩ := hx'
      simp only [Prod.mk.injEq] at h'
      apply hne
      rw [← h2, ← h2', h'.1]
  have hmem := memL I r φ σ hσ hM hq
  have hsnd : (((scCBlocks I q).flatMap (dec I r φ)).map Prod.snd).Nodup := by
    refine List.Nodup.map_on ?_ hnd
    intro x hx y hy hxy
    obtain ⟨u, _, rfl⟩ := (hmem x).1 hx
    obtain ⟨u', _, rfl⟩ := (hmem y).1 hy
    have : u = u' := Fin.ext hxy
    subst this; rfl
  refine ⟨hsnd, ?_⟩
  refine List.Perm.length_eq (List.perm_of_nodup_nodup_toFinset_eq hsnd
    (List.Nodup.filter _ List.nodup_range) ?_)
  ext v
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨u, h1, rfl⟩ := (hmem x).1 hx
    exact ⟨u.2, h1⟩
  · rintro ⟨hv, h1⟩
    exact ⟨_, (hmem _).2 ⟨⟨v, hv⟩, h1, rfl⟩, rfl⟩

private theorem value_of_match (φ : Fin (scCsp I r).nv → Bool) (σ : Fin I.n → Fin I.m)
    (hσ : IsSemi I σ) (hM : Match I r φ σ) :
    (scCsp I r).valueOf φ = some (semiWt I σ) := by
  have hvalid : ∀ j, ∀ b ∈ scCBlocks I j, j < 2 * scZ I → valid I r φ b := by
    intro j b hb hj
    by_cases hjz : j < scZ I
    · rw [CB_col I hjz, List.mem_map] at hb
      obtain ⟨p, hp, rfl⟩ := hb
      exact (hM _ (lt_sq (List.mem_range.1 hp) hjz)).1
    · obtain ⟨p, rfl⟩ : ∃ p, j = scZ I + p := ⟨j - scZ I, by omega⟩
      rw [CB_row I, List.mem_map] at hb
      obtain ⟨q, hq, rfl⟩ := hb
      exact (hM _ (lt_sq (by omega) (List.mem_range.1 hq))).1
  rw [valueOf_eq, scopes_length, if_pos]
  · congr 1
    rw [two_mul, Finset.sum_range_add, Finset.sum_eq_zero (fun j hj =>
      gv_lt_val I r φ (Finset.mem_range.1 hj)), zero_add]
    have hrow : ∀ p ∈ range (scZ I), (gv (scCsp I r) φ (scZ I + p)).getD 0 =
        setWt I.wtOf ((univ.image fun u => (σ u : ℕ)).filter fun i => i % scZ I = p) := by
      intro p hp
      rw [Finset.mem_range] at hp
      rw [gv_ge I r φ (by omega) (by omega), if_pos (fun b hb => hvalid _ b hb (by omega))]
      simp only [Option.getD_some]
      congr 1
      ext i
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_filter, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨u, h2, rfl⟩ := (memR I r φ σ hσ hM hp x).1 hx
        exact ⟨⟨u, rfl⟩, h2⟩
      · rintro ⟨⟨u, rfl⟩, h2⟩
        exact ⟨_, (memR I r φ σ hσ hM hp _).2 ⟨u, h2, rfl⟩, rfl⟩
    rw [Finset.sum_congr rfl hrow]
    unfold setWt
    rw [Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_range.2 (Nat.mod_lt _ (scZ_pos I)))]
    rfl
  · intro j hj
    by_cases hjz : j < scZ I
    · rw [gv_lt I r φ hjz]
      exact ⟨fun b hb => hvalid j b hb hj, Cq_of_match I r φ σ hσ hM hjz⟩
    · rw [gv_ge I r φ hjz hj, if_pos (fun b hb => hvalid j b hb hj)]
      rfl

/-! ### (B) An assignment with a value is matching for a semi-matching -/

private theorem conds_of_value (φ : Fin (scCsp I r).nv → Bool) {e : ℕ}
    (h : (scCsp I r).valueOf φ = some e) :
    (∀ b < scZ I * scZ I, valid I r φ b) ∧
      ∀ q < scZ I, Cq I ((scCBlocks I q).flatMap (dec I r φ)) q := by
  rw [valueOf_eq, scopes_length] at h
  split_ifs at h with hc
  refine ⟨fun b hb => ?_, fun q hq => ((gv_lt I r φ hq).1 (hc q (by omega))).2⟩
  obtain ⟨h1, h2, h3⟩ := blk_lt hb
  have := ((gv_lt I r φ h2).1 (hc _ (by omega))).1 b
  apply this
  rw [CB_col I h2, List.mem_map]
  exact ⟨b / scZ I, List.mem_range.2 h1, h3⟩

private theorem memL_sub (φ : Fin (scCsp I r).nv → Bool) (hval : ∀ b < scZ I * scZ I, valid I r φ b)
    {q : ℕ} (hq : q < scZ I) (x : ℕ × ℕ) (hx : x ∈ (scCBlocks I q).flatMap (dec I r φ)) :
    x.1 < I.m ∧ x.2 ∈ I.setOf x.1 ∧ x.2 % scZ I = q ∧
      x ∈ dec I r φ ((x.1 % scZ I) * scZ I + q) := by
  rw [CB_col I hq, List.flatMap_map, List.mem_flatMap] at hx
  obtain ⟨p, hp, hx⟩ := hx
  rw [List.mem_range] at hp
  have hb := lt_sq hp hq
  have := dec_sub I r φ _ (hval _ hb) x hx
  rw [PR, mem_scPairs, (divmod p q hq).1, (divmod p q hq).2] at this
  obtain ⟨h1, h2, h3, h4⟩ := this
  rw [h2]
  exact ⟨h1, h3, h4, hx⟩

private theorem lt_n (hwf : I.WellFormed) {i u : ℕ} (hi : i < I.m) (hu : u ∈ I.setOf i) :
    u < I.n := by
  unfold SCInst.setOf at hu
  rw [List.getD_eq_getElem _ _ hi, List.mem_toFinset] at hu
  exact hwf.2.1 _ (List.getElem_mem hi) u hu

private theorem match_of_value (hwf : I.WellFormed) (φ : Fin (scCsp I r).nv → Bool) {e : ℕ}
    (h : (scCsp I r).valueOf φ = some e) :
    ∃ σ : Fin I.n → Fin I.m, IsSemi I σ ∧ Match I r φ σ := by
  classical
  obtain ⟨hval, hC⟩ := conds_of_value I r φ h
  have hex : ∀ u : Fin I.n, ∃ i : Fin I.m,
      ((i : ℕ), (u : ℕ)) ∈ (scCBlocks I ((u : ℕ) % scZ I)).flatMap (dec I r φ) := by
    intro u
    have hq : (u : ℕ) % scZ I < scZ I := Nat.mod_lt _ (scZ_pos I)
    obtain ⟨hnd, hlen⟩ := hC _ hq
    set L := (scCBlocks I ((u : ℕ) % scZ I)).flatMap (dec I r φ)
    have hsub : (L.map Prod.snd).toFinset ⊆
        ((List.range I.n).filter fun v => v % scZ I = (u : ℕ) % scZ I).toFinset := by
      intro v hv
      simp only [List.mem_toFinset, List.mem_map] at hv
      obtain ⟨x, hx, rfl⟩ := hv
      obtain ⟨h1, h2, h3, _⟩ := memL_sub I r φ hval hq x hx
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨lt_n I hwf h1 h2, h3⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup
        (List.Nodup.filter _ List.nodup_range), hlen])
    have hu : (u : ℕ) ∈ (L.map Prod.snd).toFinset := by
      rw [heq]; simp
    simp only [List.mem_toFinset, List.mem_map] at hu
    obtain ⟨x, hx, hxu⟩ := hu
    obtain ⟨h1, _, _, _⟩ := memL_sub I r φ hval hq x hx
    refine ⟨⟨x.1, h1⟩, ?_⟩
    rw [← hxu]
    exact hx
  let σ : Fin I.n → Fin I.m := fun u => Classical.choose (hex u)
  have hσ : ∀ u : Fin I.n, ((σ u : ℕ), (u : ℕ)) ∈ (scCBlocks I ((u : ℕ) % scZ I)).flatMap (dec I r φ) :=
    fun u => Classical.choose_spec (hex u)
  have huniq : ∀ q < scZ I, ∀ x ∈ (scCBlocks I q).flatMap (dec I r φ),
      ∀ y ∈ (scCBlocks I q).flatMap (dec I r φ), x.2 = y.2 → x = y :=
    fun q hq x hx y hy hxy => List.inj_on_of_nodup_map (hC q hq).1 hx hy hxy
  have hsemi : IsSemi I σ := fun u =>
    (memL_sub I r φ hval (Nat.mod_lt _ (scZ_pos I)) _ (hσ u)).2.1
  refine ⟨σ, hsemi, fun b hb => ⟨hval b hb, ?_⟩⟩
  obtain ⟨hb1, hb2, hb3⟩ := blk_lt hb
  have hdecL : ∀ x ∈ dec I r φ b, x ∈ (scCBlocks I (b % scZ I)).flatMap (dec I r φ) := by
    intro x hx
    rw [CB_col I hb2, List.flatMap_map, List.mem_flatMap]
    exact ⟨b / scZ I, List.mem_range.2 hb1, by rw [hb3]; exact hx⟩
  have hv := hval b hb
  obtain ⟨_, _, hlt⟩ := unrankSub_spec _ _ _ hv
  ext t
  simp only [List.mem_toFinset, posσ, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro ht
    have htE := hlt t ht
    refine ⟨htE, ?_⟩
    have hxd : (PR I b).getD t (0, 0) ∈ dec I r φ b := by
      simp only [dec, List.mem_map]; exact ⟨t, ht, rfl⟩
    have hxP := dec_sub I r φ b hv _ hxd
    set x := (PR I b).getD t (0, 0)
    rw [PR, mem_scPairs] at hxP
    obtain ⟨h1, h2, h3, h4⟩ := hxP
    let u : Fin I.n := ⟨x.2, lt_n I hwf h1 h3⟩
    have hu := hσ u
    have hq : (u : ℕ) % scZ I = b % scZ I := h4
    rw [hq] at hu
    have hxe := huniq _ hb2 _ (hdecL x hxd) _ hu rfl
    rw [mem_Psel]
    refine ⟨u, h4, ?_, hxe⟩
    rw [← h2, hxe]
  · rintro ⟨htE, hx⟩
    obtain ⟨u, h1, h2, hxe⟩ := (mem_Psel I σ b _).1 hx
    have hu := hσ u
    rw [h1] at hu
    obtain ⟨_, _, _, hu'⟩ := memL_sub I r φ hval hb2 _ hu
    simp only at hu'
    rw [h2, hb3] at hu'
    simp only [dec, List.mem_map] at hu'
    obtain ⟨t', ht', hte⟩ := hu'
    have ht'E := hlt t' ht'
    rw [← hxe, List.getD_eq_getElem _ _ ht'E, List.getD_eq_getElem _ _ htE] at hte
    rw [← ((nodup_scPairs I _ _).getElem_inj_iff).1 hte]
    exact ht'

/-! ### Uniqueness and existence -/

private theorem σ_unique (φ : Fin (scCsp I r).nv → Bool) (σ₁ σ₂ : Fin I.n → Fin I.m)
    (h₁ : IsSemi I σ₁) (h₂ : IsSemi I σ₂) (hM₁ : Match I r φ σ₁) (hM₂ : Match I r φ σ₂) :
    σ₁ = σ₂ := by
  funext u
  have hp : (σ₁ u : ℕ) % scZ I < scZ I := Nat.mod_lt _ (scZ_pos I)
  have hq : (u : ℕ) % scZ I < scZ I := Nat.mod_lt _ (scZ_pos I)
  have hb := lt_sq hp hq
  have hx : ((σ₁ u : ℕ), (u : ℕ)) ∈ Psel I σ₁ ((σ₁ u : ℕ) % scZ I * scZ I + (u : ℕ) % scZ I) := by
    rw [mem_Psel, (divmod _ _ hq).1, (divmod _ _ hq).2]
    exact ⟨u, rfl, rfl, rfl⟩
  rw [← mem_dec I r φ σ₁ h₁ _ (hM₁ _ hb).1 (hM₁ _ hb).2,
    mem_dec I r φ σ₂ h₂ _ (hM₂ _ hb).1 (hM₂ _ hb).2, mem_Psel] at hx
  obtain ⟨u', _, _, h⟩ := hx
  simp only [Prod.mk.injEq] at h
  have : u = u' := Fin.ext h.2
  subst this
  exact Fin.ext h.1

private theorem bv_getElem (φ : Fin (scCsp I r).nv → Bool) (b t : ℕ) (ht : t < (bv I r φ b).length) :
    (bv I r φ b)[t] = vl I r φ (scOff I r b + t) := by
  have ht' : t < scBits I r b := by rwa [bv_length] at ht
  have : (bv I r φ b)[t]? = some (vl I r φ (scOff I r b + t)) := by
    simp [bv, scBlkVars, ht']
  rw [List.getElem?_eq_getElem ht] at this
  exact Option.some.inj this

private theorem φ_of_bv (φ₁ φ₂ : Fin (scCsp I r).nv → Bool)
    (h : ∀ b < scZ I * scZ I, bv I r φ₁ b = bv I r φ₂ b) : φ₁ = φ₂ := by
  funext ⟨x, hx⟩
  obtain ⟨b, hb, h1, h2⟩ := exists_blk I r _ x hx
  have ht : x - scOff I r b < (bv I r φ₁ b).length := by rw [bv_length]; omega
  have ht' : x - scOff I r b < (bv I r φ₂ b).length := by rw [bv_length]; omega
  have := congrArg (fun l => l[x - scOff I r b]?) (h b hb)
  simp only [List.getElem?_eq_getElem ht, List.getElem?_eq_getElem ht', Option.some.injEq] at this
  rw [bv_getElem, bv_getElem] at this
  rw [show scOff I r b + (x - scOff I r b) = x by omega] at this
  unfold vl at this
  rw [dif_pos hx, dif_pos hx] at this
  revert this
  cases φ₁ ⟨x, hx⟩ <;> cases φ₂ ⟨x, hx⟩ <;> simp

private theorem φ_unique (φ₁ φ₂ : Fin (scCsp I r).nv → Bool) (σ : Fin I.n → Fin I.m)
    (hM₁ : Match I r φ₁ σ) (hM₂ : Match I r φ₂ σ) : φ₁ = φ₂ := by
  apply φ_of_bv
  intro b hb
  have hc : code I r φ₁ b = code I r φ₂ b :=
    (unrankSub_bijOn _ _).injOn (hM₁ b hb).1 (hM₂ b hb).1 (by
      show (unrankSub _ _ _).toFinset = (unrankSub _ _ _).toFinset
      rw [(hM₁ b hb).2, (hM₂ b hb).2])
  exact (ofBitsL_bijOn (scBits I r b)).injOn ⟨bv_length I r φ₁ b, bv_lt2 I r φ₁ b⟩
    ⟨bv_length I r φ₂ b, bv_lt2 I r φ₂ b⟩ hc

private theorem exists_codes (cs : ℕ → ℕ) (hcs : ∀ b < scZ I * scZ I, cs b < 2 ^ scBits I r b) :
    ∃ φ : Fin (scCsp I r).nv → Bool, ∀ b < scZ I * scZ I, code I r φ b = cs b := by
  classical
  have hV : ∀ b, ∃ vs : List ℕ, b < scZ I * scZ I →
      vs.length = scBits I r b ∧ (∀ v ∈ vs, v < 2) ∧ ofBitsL vs = cs b := by
    intro b
    by_cases hb : b < scZ I * scZ I
    · obtain ⟨vs, ⟨h1, h2⟩, h3⟩ := (ofBitsL_bijOn (scBits I r b)).surjOn (hcs b hb)
      exact ⟨vs, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨[], fun h => absurd h hb⟩
  choose V hV using hV
  let φ : Fin (scCsp I r).nv → Bool := fun x => decide (∃ b < scZ I * scZ I,
    scOff I r b ≤ (x : ℕ) ∧ (x : ℕ) < scOff I r b + scBits I r b ∧
      (V b).getD ((x : ℕ) - scOff I r b) 0 = 1)
  refine ⟨φ, fun b hb => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hV b hb
  rw [code, ← h3]
  congr 1
  apply List.ext_getElem (by rw [bv_length, h1])
  intro t ht ht'
  rw [bv_getElem]
  rw [bv_length] at ht
  have hx : scOff I r b + t < (scCsp I r).nv := by
    have := scOff_mono I r (show b + 1 ≤ scZ I * scZ I by omega)
    rw [scOff_succ] at this
    show scOff I r b + t < scOff I r (scZ I * scZ I)
    omega
  unfold vl
  rw [dif_pos hx]
  have hiff : (∃ b' < scZ I * scZ I, scOff I r b' ≤ scOff I r b + t ∧
      scOff I r b + t < scOff I r b' + scBits I r b' ∧
      (V b').getD (scOff I r b + t - scOff I r b') 0 = 1) ↔ (V b)[t] = 1 := by
    constructor
    · rintro ⟨b', _, h1', h2', h3'⟩
      have := blk_unique I r h1' h2' (show scOff I r b ≤ scOff I r b + t by omega)
        (show scOff I r b + t < scOff I r b + scBits I r b by omega)
      subst this
      rw [show scOff I r b' + t - scOff I r b' = t by omega, List.getD_eq_getElem _ _ ht'] at h3'
      exact h3'
    · intro hv
      refine ⟨b, hb, by omega, by omega, ?_⟩
      rw [show scOff I r b + t - scOff I r b = t by omega, List.getD_eq_getElem _ _ ht']
      exact hv
  have hlt := h2 _ (List.getElem_mem ht')
  show (decide (∃ b' < scZ I * scZ I, scOff I r b' ≤ scOff I r b + t ∧
      scOff I r b + t < scOff I r b' + scBits I r b' ∧
      (V b').getD (scOff I r b + t - scOff I r b') 0 = 1)).toNat = _
  by_cases hh : (V b)[t] = 1
  · rw [decide_eq_true (hiff.2 hh), hh]; rfl
  · rw [decide_eq_false (mt hiff.1 hh)]
    have : (V b)[t] = 0 := by omega
    rw [this]; rfl

private theorem match_of_semi (σ : Fin I.n → Fin I.m) (hσ : IsSemi I σ)
    (hcnt : ∀ p < scZ I, ∀ q < scZ I, semiCnt I σ p q = r.getD (p * scZ I + q) 0) :
    ∃ φ : Fin (scCsp I r).nv → Bool, Match I r φ σ := by
  classical
  have hc : ∀ b, ∃ c, b < scZ I * scZ I → c < Nat.choose (PR I b).length (r.getD b 0) ∧
      (unrankSub (PR I b).length (r.getD b 0) c).toFinset = posσ I σ b := by
    intro b
    by_cases hb : b < scZ I * scZ I
    · obtain ⟨h1, h2, h3⟩ := blk_lt hb
      have hmem : posσ I σ b ∈ ((range (PR I b).length).powersetCard (r.getD b 0) :
          Set (Finset ℕ)) := by
        rw [Finset.mem_coe, Finset.mem_powersetCard]
        refine ⟨Finset.filter_subset _ _, ?_⟩
        rw [card_posσ I σ hσ, hcnt _ h1 _ h2, h3]
      obtain ⟨c, hc1, hc2⟩ := (unrankSub_bijOn _ _).surjOn hmem
      exact ⟨c, fun _ => ⟨hc1, hc2⟩⟩
    · exact ⟨0, fun h => absurd h hb⟩
  choose cs hcs using hc
  obtain ⟨φ, hφ⟩ := exists_codes I r cs (fun b hb =>
    lt_of_lt_of_le (hcs b hb).1 (choose_le_two_pow_blkBits _ _))
  refine ⟨φ, fun b hb => ?_⟩
  unfold valid
  rw [hφ b hb]
  exact hcs b hb

/-! ### The coefficients -/

theorem scCsp_coeff (I : SCInst) (hwf : I.WellFormed) (r : List ℕ)
    (hr : r.length = scZ I * scZ I) (e : ℕ) :
    (scCsp I r).coeff e = by
      classical
      exact (univ.filter fun σ : Fin I.n → Fin I.m => IsSemi I σ ∧
        (∀ p < scZ I, ∀ q < scZ I, semiCnt I σ p q = r.getD (p * scZ I + q) 0) ∧
          semiWt I σ = e).card := by
  classical
  have _ := hr
  unfold SCCsp.coeff
  have hA : ∀ φ ∈ univ.filter (fun φ : Fin (scCsp I r).nv → Bool => (scCsp I r).valueOf φ = some e),
      ∃ σ, IsSemi I σ ∧ Match I r φ σ :=
    fun φ hφ => match_of_value I r hwf φ (Finset.mem_filter.1 hφ).2
  apply Finset.card_bij (fun φ hφ => Classical.choose (hA φ hφ))
  · intro φ hφ
    obtain ⟨hs, hM⟩ := Classical.choose_spec (hA φ hφ)
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hs, fun p hp q hq => ?_, ?_⟩
    · have hb := lt_sq hp hq
      have := card_posσ I _ hs (p * scZ I + q)
      rw [(divmod p q hq).1, (divmod p q hq).2] at this
      rw [← this, ← (hM _ hb).2]
      obtain ⟨h1, h2, _⟩ := unrankSub_spec _ _ _ (hM _ hb).1
      rw [List.toFinset_card_of_nodup h2.nodup, h1]
    · have := value_of_match I r φ _ hs hM
      rw [(Finset.mem_filter.1 hφ).2] at this
      exact (Option.some.inj this).symm
  · intro φ₁ h₁ φ₂ h₂ heq
    have M₂ := (Classical.choose_spec (hA φ₂ h₂)).2
    rw [← heq] at M₂
    exact φ_unique I r φ₁ φ₂ _ (Classical.choose_spec (hA φ₁ h₁)).2 M₂
  · intro σ hσ
    obtain ⟨_, hs, hc, hw⟩ := Finset.mem_filter.1 hσ
    obtain ⟨φ, hM⟩ := match_of_semi I r σ hs hc
    have hφ : φ ∈ univ.filter (fun φ : Fin (scCsp I r).nv → Bool =>
        (scCsp I r).valueOf φ = some e) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [value_of_match I r φ σ hs hM, hw]⟩
    refine ⟨φ, hφ, ?_⟩
    obtain ⟨hs', hM'⟩ := Classical.choose_spec (hA φ hφ)
    exact σ_unique I r φ _ _ hs' hs hM' hM

end RingCSP.Cont.SC
