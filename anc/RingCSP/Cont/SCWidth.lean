module

public import RingCSP.Cont.SCDefs

@[expose] public section

namespace RingCSP.Cont.SC

open Finset RingCSPSpecCont RingCSP.Cont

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

private theorem lsum (f : ℕ → ℕ) (N : ℕ) : ((List.range N).map f).sum = ∑ b ∈ range N, f b := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

private theorem sum_sq (f : ℕ → ℕ) (z N : ℕ) :
    ∑ b ∈ range (z * N), f b = ∑ p ∈ range N, ∑ q ∈ range z, f (p * z + q) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show z * (N + 1) = z * N + z by ring, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro q _
    rw [show z * N + q = N * z + q by ring]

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

private theorem mem_blkVars (b x : ℕ) :
    x ∈ scBlkVars I r b ↔ scOff I r b ≤ x ∧ x < scOff I r b + scBits I r b := by
  simp only [scBlkVars, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨x - scOff I r b, by omega, by omega⟩

private theorem CB_col {q : ℕ} (hq : q < scZ I) :
    scCBlocks I q = (List.range (scZ I)).map fun p => p * scZ I + q := by
  simp [scCBlocks, hq]

private theorem CB_row {p : ℕ} :
    scCBlocks I (scZ I + p) = (List.range (scZ I)).map fun q => p * scZ I + q := by
  simp [scCBlocks]

private theorem CB_nodup_lt {j : ℕ} (hj : j < 2 * scZ I) :
    (scCBlocks I j).Nodup ∧ ∀ b ∈ scCBlocks I j, b < scZ I * scZ I := by
  by_cases hjz : j < scZ I
  · rw [CB_col I hjz]
    refine ⟨List.Nodup.map (fun a a' h => ?_) List.nodup_range, ?_⟩
    · have := Nat.mul_right_cancel (scZ_pos I) (show a * scZ I = a' * scZ I by simpa using h)
      exact this
    · intro b hb
      simp only [List.mem_map, List.mem_range] at hb
      obtain ⟨p, hp, rfl⟩ := hb
      exact lt_sq hp hjz
  · obtain ⟨p, rfl⟩ : ∃ p, j = scZ I + p := ⟨j - scZ I, by omega⟩
    rw [CB_row I]
    refine ⟨List.Nodup.map (fun a a' h => by simpa using h) List.nodup_range, ?_⟩
    intro b hb
    simp only [List.mem_map, List.mem_range] at hb
    obtain ⟨q, hq, rfl⟩ := hb
    exact lt_sq (by omega) hq

private theorem mem_CB {j b : ℕ} (hj : j < 2 * scZ I) (hb : b < scZ I * scZ I) :
    b ∈ scCBlocks I j ↔ (j < scZ I ∧ b % scZ I = j) ∨ (scZ I ≤ j ∧ b / scZ I = j - scZ I) := by
  obtain ⟨h1, h2, h3⟩ := blk_lt hb
  by_cases hjz : j < scZ I
  · rw [CB_col I hjz]
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨p, hp, rfl⟩; left; exact ⟨hjz, (divmod p j hjz).2⟩
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact ⟨b / scZ I, h1, by rw [← h]; exact h3⟩
      · omega
  · obtain ⟨p, rfl⟩ : ∃ p, j = scZ I + p := ⟨j - scZ I, by omega⟩
    rw [CB_row I]
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨q, hq, rfl⟩; right; exact ⟨by omega, by rw [(divmod p q hq).1]; omega⟩
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · omega
      · exact ⟨b % scZ I, h2, by rw [show p = b / scZ I by omega]; exact h3⟩

/-! ### The scopes -/

private theorem mem_scopes (s : List ℕ) :
    s ∈ (scCsp I r).scopes ↔ ∃ j < 2 * scZ I, s = (scCBlocks I j).flatMap (scBlkVars I r) := by
  simp only [scCsp, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩

theorem scCsp_scopes_nodup (I : SCInst) (r : List ℕ) :
    ∀ s ∈ (scCsp I r).scopes, s.Nodup ∧ ∀ x ∈ s, x < (scCsp I r).nv := by
  intro s hs
  obtain ⟨j, hj, rfl⟩ := (mem_scopes I r s).1 hs
  obtain ⟨hnd, hlt⟩ := CB_nodup_lt I hj
  refine ⟨?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun b _ => List.Nodup.map (fun a a' h => by simpa using h) List.nodup_range, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ hnd
    intro b b' _ _ hne x hx hx'
    rw [mem_blkVars] at hx hx'
    exact hne (blk_unique I r hx.1 hx.2 hx'.1 hx'.2)
  · intro x hx
    rw [List.mem_flatMap] at hx
    obtain ⟨b, hb, hx⟩ := hx
    rw [mem_blkVars] at hx
    have := scOff_mono I r (show b + 1 ≤ scZ I * scZ I by have := hlt b hb; omega)
    rw [scOff_succ] at this
    show x < scOff I r (scZ I * scZ I)
    omega

theorem scCsp_two_scopes (I : SCInst) (r : List ℕ) (x : ℕ) (hx : x < (scCsp I r).nv) :
    ((scCsp I r).scopes.filter fun s => x ∈ s).length = 2 := by
  classical
  obtain ⟨b0, hb0, h1, h2⟩ := exists_blk I r _ x hx
  obtain ⟨hb1, hb2, _⟩ := blk_lt hb0
  have hz := scZ_pos I
  generalize hP : b0 / scZ I = P at hb1
  generalize hQ : b0 % scZ I = Q at hb2
  have hiff : ∀ j < 2 * scZ I, x ∈ (scCBlocks I j).flatMap (scBlkVars I r) ↔
      j = Q ∨ j = scZ I + P := by
    intro j hj
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨b, hb, hxb⟩
      rw [mem_blkVars] at hxb
      have := blk_unique I r hxb.1 hxb.2 h1 h2
      subst this
      rcases (mem_CB I hj hb0).1 hb with ⟨_, h⟩ | ⟨h, h'⟩
      · left; rw [← hQ]; exact h.symm
      · right; rw [hP] at h'; omega
    · intro h
      refine ⟨b0, (mem_CB I hj hb0).2 ?_, (mem_blkVars I r b0 x).2 ⟨h1, h2⟩⟩
      rcases h with h | h
      · left; exact ⟨by omega, by rw [hQ]; exact h.symm⟩
      · right; exact ⟨by omega, by rw [hP]; omega⟩
  simp only [scCsp, List.filter_map, List.length_map]
  have hnd : ((List.range (2 * scZ I)).filter
      ((fun s => decide (x ∈ s)) ∘ fun j => (scCBlocks I j).flatMap (scBlkVars I r))).Nodup :=
    List.Nodup.filter _ List.nodup_range
  rw [← List.toFinset_card_of_nodup hnd]
  have : ((List.range (2 * scZ I)).filter
      ((fun s => decide (x ∈ s)) ∘ fun j => (scCBlocks I j).flatMap (scBlkVars I r))).toFinset =
      {Q, scZ I + P} := by
    ext j
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Function.comp,
      decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hj, h⟩; exact (hiff j hj).1 h
    · intro h
      have hj : j < 2 * scZ I := by rcases h with h | h <;> omega
      exact ⟨hj, (hiff j hj).2 h⟩
  rw [this, Finset.card_pair (by omega)]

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

/-- The number of pairs of block `b`. -/
private def EE (b : ℕ) : ℕ := (scPairs I (b / scZ I) (b % scZ I)).length

private theorem sum_E_le (k : ℕ) (hk : ∀ i < I.m, (I.setOf i).card ≤ k) (bs : List ℕ)
    (hnd : bs.Nodup) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ b ∈ bs, ∀ x ∈ scPairs I (b / scZ I) (b % scZ I), P x.1) :
    (bs.map (EE I)).sum ≤ k * ((range I.m).filter P).card := by
  classical
  have hlen : (bs.map (EE I)).sum = (bs.flatMap fun b => scPairs I (b / scZ I) (b % scZ I)).length := by
    rw [List.length_flatMap]; rfl
  have hnd' : (bs.flatMap fun b => scPairs I (b / scZ I) (b % scZ I)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun b _ => nodup_scPairs I _ _, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ hnd
    intro b b' _ _ hne x hx hx'
    rw [mem_scPairs] at hx hx'
    apply hne
    rw [← Nat.div_add_mod' b (scZ I), ← Nat.div_add_mod' b' (scZ I), ← hx.2.1, ← hx.2.2.2,
      hx'.2.1, hx'.2.2.2]
  rw [hlen, ← List.toFinset_card_of_nodup hnd']
  let T := ((range I.m).filter P).biUnion fun i => (I.setOf i).image fun u => (i, u)
  have hsub : (bs.flatMap fun b => scPairs I (b / scZ I) (b % scZ I)).toFinset ⊆ T := by
    intro x hx
    simp only [List.mem_toFinset, List.mem_flatMap] at hx
    obtain ⟨b, hb, hx⟩ := hx
    have hP' := hP b hb x hx
    rw [mem_scPairs] at hx
    simp only [T, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    exact ⟨x.1, ⟨hx.1, hP'⟩, x.2, hx.2.2.1, rfl⟩
  calc _ ≤ T.card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ (range I.m).filter P, ((I.setOf i).image fun u => (i, u)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ i ∈ (range I.m).filter P, k := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_filter, Finset.mem_range] at hi
        exact le_trans Finset.card_image_le (hk i hi.1)
    _ = k * ((range I.m).filter P).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private theorem E_le (k : ℕ) (hk : ∀ i < I.m, (I.setOf i).card ≤ k) (b : ℕ) :
    EE I b ≤ k * I.m := by
  classical
  have := sum_E_le I k hk [b] (List.nodup_singleton b) (fun _ => True) (fun _ _ _ _ => trivial)
  simpa using this

private theorem sumE_le (k : ℕ) (hk : ∀ i < I.m, (I.setOf i).card ≤ k) (N : ℕ) :
    ((List.range N).map (EE I)).sum ≤ k * I.m := by
  classical
  have := sum_E_le I k hk (List.range N) List.nodup_range (fun _ => True) (fun _ _ _ _ => trivial)
  simpa using this

/-! ### Guesses -/

private theorem mem_boundedLists (bs l : List ℕ) (h : l ∈ boundedLists bs) :
    l.length = bs.length ∧ ∀ i, l.getD i 0 ≤ bs.getD i 0 := by
  induction bs generalizing l with
  | nil => simp [boundedLists] at h; subst h; simp
  | cons b bs ih =>
    simp only [boundedLists, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨x, hx, l', hl', rfl⟩ := h
    obtain ⟨h1, h2⟩ := ih l' hl'
    refine ⟨by simp [h1], fun i => ?_⟩
    cases i with
    | zero => simp; omega
    | succ i => simpa using h2 i

private theorem length_boundedLists (bs : List ℕ) :
    (boundedLists bs).length = (bs.map (· + 1)).prod := by
  induction bs with
  | nil => simp [boundedLists]
  | cons b bs ih =>
    simp only [boundedLists, List.length_flatMap, List.length_map, ih, List.map_const',
      List.sum_replicate, List.length_range, smul_eq_mul, List.map_cons, List.prod_cons]

private theorem prod_le_pow (l : List ℕ) (c : ℕ) (h : ∀ x ∈ l, x ≤ c) :
    l.prod ≤ c ^ l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.prod_cons, List.length_cons, pow_succ]
    rw [mul_comm (c ^ l.length)]
    exact Nat.mul_le_mul (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem scGuesses_length_le (I : SCInst) (k : ℕ) (hwf : I.WellFormed)
    (hk : ∀ i < I.m, (I.setOf i).card ≤ k) :
    (scGuesses I).length ≤ (k * I.m + 1) ^ (scZ I * scZ I) := by
  have _ := hwf
  unfold scGuesses
  refine le_trans (List.length_filter_le _ _) ?_
  rw [length_boundedLists]
  have := prod_le_pow (((List.range (scZ I * scZ I)).map fun b =>
      (scPairs I (b / scZ I) (b % scZ I)).length).map (· + 1)) (k * I.m + 1) (by
    intro x hx
    simp only [List.map_map, List.mem_map, List.mem_range, Function.comp] at hx
    obtain ⟨b, _, rfl⟩ := hx
    have := E_le I k hk b
    unfold EE at this
    omega)
  simpa using this

/-! ### Bits of a block -/

private theorem bits_le (E r : ℕ) (h : r ≤ E) : 2 ^ blkBits E r ≤ 2 * Nat.choose E r := by
  have hC := Nat.choose_pos h
  unfold blkBits
  rcases Nat.lt_or_ge 1 (Nat.choose E r) with h1 | h1
  · have h2 := Nat.pow_pred_clog_lt_self 2 h1
    have h3 : 1 ≤ Nat.clog 2 (Nat.choose E r) := Nat.clog_pos (by norm_num) h1
    have : 2 ^ Nat.clog 2 (Nat.choose E r) = 2 * 2 ^ (Nat.clog 2 (Nat.choose E r)).pred := by
      rw [← pow_succ']; exact congrArg _ (Nat.succ_pred_eq_of_pos h3).symm
    omega
  · have : Nat.choose E r = 1 := by omega
    rw [this]; simp

private theorem choose_mul_le (a b i j : ℕ) :
    Nat.choose a i * Nat.choose b j ≤ Nat.choose (a + b) (i + j) := by
  rw [Nat.add_choose_eq]
  exact Finset.single_le_sum (f := fun ij : ℕ × ℕ => a.choose ij.1 * b.choose ij.2)
    (fun _ _ => Nat.zero_le _) (a := (i, j)) (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl)

private theorem chain (l : List ℕ) (h : ∀ b ∈ l, r.getD b 0 ≤ EE I b) :
    2 ^ (l.map (scBits I r)).sum ≤
      2 ^ l.length * Nat.choose (l.map (EE I)).sum (l.map fun b => r.getD b 0).sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, pow_add, pow_succ]
    have h1 : 2 ^ scBits I r b ≤ 2 * Nat.choose (EE I b) (r.getD b 0) :=
      bits_le _ _ (h b (by simp))
    have h2 := ih (fun b' hb' => h b' (by simp [hb']))
    calc 2 ^ scBits I r b * 2 ^ (l.map (scBits I r)).sum
        ≤ (2 * Nat.choose (EE I b) (r.getD b 0)) *
          (2 ^ l.length * Nat.choose (l.map (EE I)).sum (l.map fun b => r.getD b 0).sum) :=
          Nat.mul_le_mul h1 h2
      _ = 2 ^ l.length * 2 * (Nat.choose (EE I b) (r.getD b 0) *
          Nat.choose (l.map (EE I)).sum (l.map fun b => r.getD b 0).sum) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (choose_mul_le _ _ _ _)

private theorem list_filter_len (N z q : ℕ) :
    ((List.range N).filter fun u => u % z = q).length = ((range N).filter fun u => u % z = q).card := by
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
  congr 1
  ext u; simp

private theorem card_mod_le (N z c : ℕ) :
    ((range N).filter fun u => u % z = c).card ≤ N / z + 1 := by
  have := Finset.card_le_card_of_injOn (fun u => u / z) (s := (range N).filter fun u => u % z = c)
    (t := range (N / z + 1)) (by
      intro u hu
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hu
      simp only [Finset.coe_range, Set.mem_Iio]
      have := Nat.div_le_div_right (c := z) hu.1.le
      omega) (by
      intro u hu u' hu' h
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hu hu'
      simp only at h
      rw [← Nat.div_add_mod u z, ← Nat.div_add_mod u' z, h, hu.2, hu'.2])
  simpa using this

private theorem card_mod_le_real (N z c : ℕ) :
    (((range N).filter fun u => u % z = c).card : ℝ) ≤ (N : ℝ) / z + 1 := by
  have h1 := card_mod_le N z c
  have h2 : ((N / z : ℕ) : ℝ) ≤ (N : ℝ) / z := Nat.cast_div_le
  have : (((range N).filter fun u => u % z = c).card : ℝ) ≤ ((N / z : ℕ) : ℝ) + 1 := by
    exact_mod_cast h1
  linarith

/-! ### Facts on the guesses -/

private theorem guess_facts (r : List ℕ) (hr : r ∈ scGuesses I) :
    (∀ b < scZ I * scZ I, r.getD b 0 ≤ EE I b) ∧
      ∀ q < scZ I, ∑ p ∈ range (scZ I), r.getD (p * scZ I + q) 0 =
        ((range I.n).filter fun u => u % scZ I = q).card := by
  unfold scGuesses at hr
  rw [List.mem_filter] at hr
  obtain ⟨hbl, hcol⟩ := hr
  obtain ⟨_, hle⟩ := mem_boundedLists _ _ hbl
  refine ⟨fun b hb => ?_, fun q hq => ?_⟩
  · have := hle b
    simpa [List.getD_eq_getElem?_getD, hb, EE] using this
  · have := of_decide_eq_true hcol q hq
    rw [lsum, list_filter_len] at this
    exact this

private theorem sum_r (r : List ℕ) (hr : r ∈ scGuesses I) :
    ((List.range (scZ I * scZ I)).map fun b => r.getD b 0).sum = I.n := by
  classical
  obtain ⟨_, hcol⟩ := guess_facts I r hr
  rw [lsum, sum_sq, Finset.sum_comm, Finset.sum_congr rfl (fun q hq => hcol q (Finset.mem_range.1 hq))]
  have := (Finset.card_eq_sum_card_fiberwise (f := fun u => u % scZ I) (s := range I.n)
    (t := range (scZ I)) (fun u _ => by
      simp only [Finset.coe_range, Set.mem_Iio]; exact Nat.mod_lt _ (scZ_pos I))).symm
  rw [Finset.card_range] at this
  exact this

theorem scCsp_nv_le (I : SCInst) (k : ℕ) (hwf : I.WellFormed) (hn : 1 ≤ I.n)
    (hk : ∀ i < I.m, (I.setOf i).card ≤ k) (r : List ℕ) (hr : r ∈ scGuesses I) :
    ((scCsp I r).nv : ℝ) ≤
      (scZ I : ℝ) ^ 2 + I.n * (2 + Real.logb 2 (1 + k * I.m / I.n)) := by
  have _ := hwf
  obtain ⟨hle, _⟩ := guess_facts I r hr
  have hchain := chain I r (List.range (scZ I * scZ I)) (fun b hb => hle b (List.mem_range.1 hb))
  rw [List.length_range, sum_r I r hr] at hchain
  have hN : 2 ^ (scCsp I r).nv ≤ 2 ^ (scZ I * scZ I) * Nat.choose (k * I.m) I.n :=
    le_trans hchain (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (sumE_le I k hk _)))
  set a : ℝ := (k : ℝ) * I.m with ha
  have ha0 : 0 ≤ a := by positivity
  have hn' : (0 : ℝ) < I.n := by exact_mod_cast hn
  have key : ((Nat.choose (k * I.m) I.n : ℕ) : ℝ) ≤ (4 * (1 + a / I.n)) ^ I.n := by
    have h1 : ((Nat.choose (k * I.m) I.n : ℕ) : ℝ) ≤ ((k * I.m : ℕ) : ℝ) ^ I.n / (I.n.factorial) :=
      Nat.choose_le_pow_div _ _
    have h2 : ((I.n : ℝ)) ^ I.n / (I.n.factorial) ≤ Real.exp 1 ^ I.n := by
      rw [← Real.exp_nat_mul, mul_one]
      exact Real.pow_div_factorial_le_exp _ (by positivity) _
    have h3 : ((k * I.m : ℕ) : ℝ) ^ I.n / (I.n.factorial) =
        (a / I.n) ^ I.n * ((I.n : ℝ) ^ I.n / (I.n.factorial)) := by
      rw [ha, div_pow]; push_cast
      field_simp
    have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc ((Nat.choose (k * I.m) I.n : ℕ) : ℝ) ≤ (a / I.n) ^ I.n * Real.exp 1 ^ I.n := by
          rw [h3] at h1
          exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = (a / I.n * Real.exp 1) ^ I.n := by rw [mul_pow]
      _ ≤ (4 * (1 + a / I.n)) ^ I.n := by
          apply pow_le_pow_left₀ (by positivity)
          have : 0 ≤ a / I.n := by positivity
          nlinarith
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (scZ I * scZ I) * (4 * (1 + a / I.n)) ^ I.n := by positivity
  have hle2 : (2 : ℝ) ^ ((scCsp I r).nv : ℝ) ≤ (2 : ℝ) ^ (scZ I * scZ I) * (4 * (1 + a / I.n)) ^ I.n := by
    rw [Real.rpow_natCast]
    calc (2 : ℝ) ^ (scCsp I r).nv ≤ ((2 ^ (scZ I * scZ I) * Nat.choose (k * I.m) I.n : ℕ) : ℝ) := by
          exact_mod_cast hN
      _ = (2 : ℝ) ^ (scZ I * scZ I) * ((Nat.choose (k * I.m) I.n : ℕ) : ℝ) := by push_cast; ring
      _ ≤ _ := by gcongr
  have h2 := (Real.le_logb_iff_rpow_le (by norm_num) hpos).2 hle2
  have hl2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have hl4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, hl2]; norm_num
  have h1a : (0 : ℝ) < 1 + a / I.n := by positivity
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_mul (by norm_num) h1a.ne', hl2, hl4] at h2
  have : a / I.n = k * I.m / I.n := by rw [ha]
  rw [this] at h2
  push_cast at h2
  nlinarith

theorem scCsp_scope_le (I : SCInst) (k : ℕ) (hwf : I.WellFormed)
    (hk : ∀ i < I.m, (I.setOf i).card ≤ k) (r : List ℕ) (hr : r ∈ scGuesses I) :
    ∀ s ∈ (scCsp I r).scopes, (s.length : ℝ) ≤
      scZ I + (I.n / scZ I + 1 + k * (I.m / scZ I + 1)) * Real.logb 2 (k * I.m + 1) := by
  classical
  have _ := hwf
  obtain ⟨hle, hcol⟩ := guess_facts I r hr
  have hz := scZ_pos I
  set L := Real.logb 2 (k * I.m + 1) with hL
  have hL0 : 0 ≤ L := Real.logb_nonneg (by norm_num) (by
    have : (0 : ℝ) ≤ k * I.m := by positivity
    linarith)
  have hbit : ∀ b < scZ I * scZ I, (scBits I r b : ℝ) ≤ 1 + r.getD b 0 * L := by
    intro b hb
    have h1 : 2 ^ scBits I r b ≤ 2 * (k * I.m + 1) ^ r.getD b 0 := by
      calc 2 ^ scBits I r b ≤ 2 * Nat.choose (EE I b) (r.getD b 0) := bits_le _ _ (hle b hb)
        _ ≤ 2 * (EE I b) ^ r.getD b 0 := Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)
        _ ≤ 2 * (k * I.m + 1) ^ r.getD b 0 := by
          have := E_le I k hk b
          gcongr; omega
    have hpos : (0 : ℝ) < 2 * ((k : ℝ) * I.m + 1) ^ r.getD b 0 := by positivity
    have h2 : (2 : ℝ) ^ (scBits I r b : ℝ) ≤ 2 * ((k : ℝ) * I.m + 1) ^ r.getD b 0 := by
      rw [Real.rpow_natCast]; exact_mod_cast h1
    have h3 := (Real.le_logb_iff_rpow_le (by norm_num) hpos).2 h2
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)] at h3
    rw [hL]; linarith
  have hgen : ∀ g : ℕ → ℕ, (∀ t < scZ I, g t < scZ I * scZ I) →
      ((((List.range (scZ I)).map g).flatMap (scBlkVars I r)).length : ℝ) ≤
        scZ I + ((∑ t ∈ range (scZ I), r.getD (g t) 0 : ℕ) : ℝ) * L := by
    intro g hg
    rw [List.length_flatMap, List.map_map]
    have : (fun b => (scBlkVars I r b).length) ∘ g = fun t => scBits I r (g t) := by
      funext t; simp [scBlkVars]
    rw [this, lsum]
    push_cast
    calc (∑ t ∈ range (scZ I), (scBits I r (g t) : ℝ))
        ≤ ∑ t ∈ range (scZ I), (1 + (r.getD (g t) 0 : ℝ) * L) :=
          Finset.sum_le_sum fun t ht => hbit _ (hg t (Finset.mem_range.1 ht))
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_mul]; simp
  have hA : (0 : ℝ) ≤ k * (I.m / scZ I + 1) := by positivity
  have hB : (0 : ℝ) ≤ I.n / scZ I + 1 := by positivity
  intro s hs
  obtain ⟨j, hj, rfl⟩ := (mem_scopes I r s).1 hs
  by_cases hjz : j < scZ I
  · rw [CB_col I hjz]
    refine le_trans (hgen _ fun t ht => lt_sq ht hjz) ?_
    rw [hcol j hjz]
    have := card_mod_le_real I.n (scZ I) j
    gcongr
    linarith
  · obtain ⟨p, rfl⟩ : ∃ p, j = scZ I + p := ⟨j - scZ I, by omega⟩
    have hp : p < scZ I := by omega
    rw [CB_row I]
    refine le_trans (hgen _ fun t ht => lt_sq hp ht) ?_
    have h1 : ∑ t ∈ range (scZ I), r.getD (p * scZ I + t) 0 ≤
        k * ((range I.m).filter fun i => i % scZ I = p).card := by
      calc ∑ t ∈ range (scZ I), r.getD (p * scZ I + t) 0
          ≤ ∑ t ∈ range (scZ I), EE I (p * scZ I + t) :=
            Finset.sum_le_sum fun t ht => hle _ (lt_sq hp (Finset.mem_range.1 ht))
        _ = (((List.range (scZ I)).map fun t => p * scZ I + t).map (EE I)).sum := by
            rw [List.map_map, lsum]; rfl
        _ ≤ _ := by
            apply sum_E_le I k hk _ (List.Nodup.map (fun a a' h => by simpa using h)
              List.nodup_range)
            intro b hb x hx
            simp only [List.mem_map, List.mem_range] at hb
            obtain ⟨t, ht, rfl⟩ := hb
            rw [mem_scPairs, (divmod p t ht).1] at hx
            exact hx.2.1
    have h2 := card_mod_le_real I.m (scZ I) p
    have h3 : ((∑ t ∈ range (scZ I), r.getD (p * scZ I + t) 0 : ℕ) : ℝ) ≤ k * (I.m / scZ I + 1) := by
      calc ((∑ t ∈ range (scZ I), r.getD (p * scZ I + t) 0 : ℕ) : ℝ)
          ≤ ((k * ((range I.m).filter fun i => i % scZ I = p).card : ℕ) : ℝ) := by exact_mod_cast h1
        _ ≤ _ := by push_cast; gcongr
    gcongr
    linarith

end RingCSP.Cont.SC
