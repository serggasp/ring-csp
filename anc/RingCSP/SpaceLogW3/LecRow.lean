module

public import RingCSP.SpaceLogW3.W3Defs
public import RingCSP.SpaceLogW3.LecCount
public import RingCSP.SpaceLogW3.FinShape
public import RingCSP.Space4.StructSpace

@[expose] public section

namespace RingCSP.SpaceLogW3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpace4 RingCSPSpecWRate RingCSPSpecSpaceLogW
  RingCSPSpecSpaceLogW2 RingCSPSpecSpaceLogW3

/-- Every scope of `lecScopes` is nonempty when the lists are nonempty. -/
theorem LecRow_scopes_nonempty {n m : ℕ} (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ)
    (hL : ∀ j, (L j).Nonempty) : ∀ s ∈ lecScopes E L, s.Nonempty := by
  intro s hs
  unfold lecScopes at hs
  rcases List.mem_append.1 hs with h | h
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 h
    obtain ⟨c0, hc0⟩ := hL j
    exact ⟨⟨j, c0, hc0⟩, by simp [edgeScope]⟩
  · exact of_decide_eq_true (List.mem_filter.1 h).2

/-- The number of variables is `ℓ*`. -/
theorem LecRow_card_LVar {m : ℕ} (L : Fin m → Finset ℕ) : Fintype.card (LVar L) = lStar L := by
  unfold LVar lStar
  rw [Fintype.card_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

theorem LecRow_edge_sum {m : ℕ} (L : Fin m → Finset ℕ) :
    ∑ j, (edgeScope L j).card = lStar L := by
  rw [← LecRow_card_LVar L, ← Finset.card_univ]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun z : LVar L => z.1) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  rfl

/-- The filter of a list only decreases the sum of a nonnegative (natural) function. -/
theorem LecRow_filter_sum_le {α : Type} (p : α → Bool) (f : α → ℕ) :
    ∀ l : List α, ((l.filter p).map f).sum ≤ (l.map f).sum
  | [] => by simp
  | x :: l => by
    have ih := LecRow_filter_sum_le p f l
    by_cases h : p x = true <;> simp [h] <;> omega

/-- Each variable lies in at most two vertex–colour scopes. -/
theorem LecRow_vc_sum {n m : ℕ} (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ) :
    ∑ vc ∈ Finset.univ ×ˢ allColours L, (vcScope E L vc.1 vc.2).card ≤ 2 * lStar L := by
  have hcard : ∀ (v : Fin n) (c : ℕ), (vcScope E L v c).card =
      ∑ z : LVar L, if z ∈ vcScope E L v c then 1 else 0 := by
    intro v c
    rw [Finset.sum_boole]
    simp
  have h1 : ∑ vc ∈ Finset.univ ×ˢ allColours L, (vcScope E L vc.1 vc.2).card
      = ∑ z : LVar L, ((Finset.univ ×ˢ allColours L).filter
          fun vc => z ∈ vcScope E L vc.1 vc.2).card := by
    simp only [hcard]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_boole, Nat.cast_id]
  have h2 : ∀ z : LVar L, ((Finset.univ ×ˢ allColours L).filter
      fun vc => z ∈ vcScope E L vc.1 vc.2).card ≤ 2 := by
    intro z
    refine le_trans (Finset.card_le_card (t := {((E z.1).1, z.2.1), ((E z.1).2, z.2.1)}) ?_)
      Finset.card_le_two
    intro vc hvc
    simp only [Finset.mem_filter, vcScope, Finset.mem_univ, true_and] at hvc
    obtain ⟨-, hv⟩ := hvc
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hv.1 with h | h
    · left; exact Prod.ext h.symm hv.2.symm
    · right; exact Prod.ext h.symm hv.2.symm
  rw [h1]
  calc ∑ z : LVar L, ((Finset.univ ×ˢ allColours L).filter
          fun vc => z ∈ vcScope E L vc.1 vc.2).card
      ≤ ∑ _z : LVar L, 2 := Finset.sum_le_sum fun z _ => h2 z
    _ = 2 * lStar L := by
      rw [Finset.sum_const, Finset.card_univ, LecRow_card_LVar, smul_eq_mul, mul_comm]

theorem LecRow_scopes_card_le {n m : ℕ} (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ) :
    ((lecScopes E L).map Finset.card).sum ≤ 3 * lStar L := by
  unfold lecScopes
  rw [List.map_append, List.sum_append]
  have hA : (((List.finRange m).map (edgeScope L)).map Finset.card).sum = lStar L := by
    rw [List.map_map, Function.comp_def, ← Fin.sum_univ_def, LecRow_edge_sum]
  have hB := LecRow_filter_sum_le (fun s : Finset (LVar L) => decide s.Nonempty) Finset.card
    (((Finset.univ ×ˢ allColours L).toList).map fun vc => vcScope E L vc.1 vc.2)
  have hC : ((((Finset.univ ×ˢ allColours L).toList).map fun vc => vcScope E L vc.1 vc.2).map
      Finset.card).sum ≤ 2 * lStar L := by
    rw [List.map_map, Function.comp_def, Finset.sum_map_toList]
    exact LecRow_vc_sum E L
  rw [hA]
  omega

theorem LecRow_totalWidth_eq {n m : ℕ} (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ) :
    (lecMPS E L).S.totalWidth = (((lecScopes E L).map Finset.card).sum : ℕ) := by
  have hd : ∀ x, (lecMPS E L).S.dom x = 2 := fun _ => rfl
  have hw : ∀ x, (lecMPS E L).S.width x = 1 := by
    intro x
    rw [Shape.width, hd]
    push_cast
    exact Real.logb_self_eq_one (by norm_num)
  have hnat : ∑ c : Fin (lecMPS E L).S.m, ((lecMPS E L).S.scope c).card
      = ((lecScopes E L).map Finset.card).sum := by
    have h1 : ∀ c : Fin (lecMPS E L).S.m,
        ((lecMPS E L).S.scope c).card = ((lecScopes E L).get c).card :=
      fun c => Finset.card_map _
    simp only [h1]
    rw [← List.sum_ofFn]
    congr 1
    conv_rhs => rw [← List.ofFn_get (lecScopes E L)]
    rw [List.map_ofFn]
    rfl
  unfold Shape.totalWidth Shape.cwidth
  simp only [hw, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← hnat]
  push_cast
  rfl

theorem LecRow_reduced {n m : ℕ} (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ)
    (hm : 1 ≤ m) (hL : ∀ j, (L j).Nonempty) : (lecMPS E L).S.Reduced := by
  have hd : ∀ x, (lecMPS E L).S.dom x = 2 := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : m ≤ (lecScopes E L).length := by
      unfold lecScopes
      simp only [List.length_append, List.length_map, List.length_finRange]
      omega
    show 0 < (lecScopes E L).length
    omega
  · intro c
    exact Finset.map_nonempty.2 (LecRow_scopes_nonempty E L hL _ (List.get_mem _ _))
  · intro x
    exact (hd x).ge
  · intro x
    set z := (Fintype.equivFin (LVar L)).symm x with hz
    have hmem : edgeScope L z.1 ∈ lecScopes E L := by
      unfold lecScopes
      apply List.mem_append_left
      exact List.mem_map.2 ⟨z.1, List.mem_finRange _, rfl⟩
    obtain ⟨c, hc⟩ := List.mem_iff_get.1 hmem
    refine ⟨c, ?_⟩
    show x ∈ ((lecScopes E L).get c).map (Fintype.equivFin (LVar L)).toEmbedding
    rw [hc]
    exact Finset.mem_map.2 ⟨z, by simp [z, edgeScope], Equiv.apply_symm_apply _ x⟩

theorem LecRow_space (a e : ℕ) (W ℓ : ℝ) (hW0 : 0 ≤ W) (hWℓ : W ≤ 3 * ℓ) :
    (a : ℝ) * (W * 1 + 1) ^ e ≤ (a : ℝ) * 3 ^ e * (ℓ + 1) ^ e := by
  have h1 : W * 1 + 1 ≤ 3 * (ℓ + 1) := by linarith
  have h0 : 0 ≤ W * 1 + 1 := by linarith
  have h2 : (W * 1 + 1) ^ e ≤ (3 * (ℓ + 1)) ^ e := pow_le_pow_left₀ h0 h1 e
  rw [mul_pow] at h2
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  calc (a : ℝ) * (W * 1 + 1) ^ e ≤ (a : ℝ) * (3 ^ e * (ℓ + 1) ^ e) :=
        mul_le_mul_of_nonneg_left h2 ha
    _ = (a : ℝ) * 3 ^ e * (ℓ + 1) ^ e := by ring

theorem LecRow_exp (c W ℓ : ℝ) (hc : 0 < c) (hW0 : 0 ≤ W) (hℓ : 0 ≤ ℓ) (hWℓ : W ≤ 3 * ℓ) :
    c * W * Real.logb 2 2 / Real.sqrt (Real.logb 2 (2 + W * Real.logb 2 2 / Real.logb 2 (2 * 2 ^ 2)))
      ≤ 3 * c * ℓ / Real.sqrt (Real.logb 2 (2 + ℓ)) := by
  have hL2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  have h8 : Real.logb 2 (2 * 2 ^ 2) = 3 := by
    rw [show (2 : ℝ) * 2 ^ 2 = 2 ^ 3 by norm_num, Real.logb_pow, hL2]
    norm_num
  rw [hL2, h8]
  have e1 : W * 1 / 3 = W / 3 := by ring
  rw [e1]
  have key := rate_le 1 (W / 3) ℓ le_rfl (div_nonneg hW0 (by norm_num)) hℓ (by linarith)
  calc c * W * 1 / Real.sqrt (Real.logb 2 (2 + W / 3))
      = (3 * c) * ((W / 3) / Real.sqrt (Real.logb 2 (2 + W / 3))) := by ring
    _ ≤ (3 * c) * (1 * (ℓ / Real.sqrt (Real.logb 2 (2 + ℓ)))) :=
        mul_le_mul_of_nonneg_left key (by linarith)
    _ = 3 * c * ℓ / Real.sqrt (Real.logb 2 (2 + ℓ)) := by ring

/-- The list edge colouring row of `tab:further`. -/
theorem tabFListEdgeColLogW : TabFListEdgeColLogW := by
  obtain ⟨c, hc, a, e, A, hA⟩ := RingCSP.Space4.corStructuredSpace
  refine ⟨3 * c, by positivity, a * 3 ^ e, e, A, ?_⟩
  intro n m E L hm hE hL
  refine ⟨?_, lec_partitionFn E L hE hL⟩
  obtain ⟨hlen, hregs, hval⟩ := hA (lecMPS E L) 2 (le_refl 2) (le_refl 2)
    (LecRow_reduced E L hm hL) (fun _ => le_refl 2)
  have hW0 : (0 : ℝ) ≤ (lecMPS E L).S.totalWidth := by
    rw [LecRow_totalWidth_eq]; exact Nat.cast_nonneg _
  have hWℓ : (lecMPS E L).S.totalWidth ≤ 3 * (lStar L : ℝ) := by
    rw [LecRow_totalWidth_eq]
    exact_mod_cast LecRow_scopes_card_le E L
  have hℓ : (0 : ℝ) ≤ (lStar L : ℝ) := Nat.cast_nonneg _
  have hp : ((lecMPS E L).p : ℝ) = 2 := by simp [lecMPS]
  have hd : ((2 : ℕ) : ℝ) * ((lecMPS E L).p : ℝ) ^ 2 = 2 * 2 ^ 2 := by
    rw [hp]; norm_num
  have hL2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  refine ⟨?_, ?_, hval⟩
  · refine le_trans hlen ?_
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [hd, hp]
    exact LecRow_exp c _ _ hc hW0 hℓ hWℓ
  · intro ins hins i hi
    have hreg := hregs ins hins i hi
    rw [hp, hL2] at hreg
    refine lt_of_lt_of_le hreg ?_
    have key := LecRow_space a e _ _ hW0 hWℓ
    push_cast
    exact key

end RingCSP.SpaceLogW3
