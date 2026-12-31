module

public import RingCSP.Group3W.WTreeDefs
public import RingCSP.Group3.Decode

@[expose] public section

namespace RingCSP.Group3W

open RingCSPSpecUniform RingCSP.Front RingCSP.Alg

private theorem ItemDecode_pairsZ_cons (a b : ℕ) (l : List ℕ) :
    pairsZ (a :: b :: l) = zOf a b :: pairsZ l := by
  unfold pairsZ
  have : (a :: b :: l).length / 2 = l.length / 2 + 1 := by simp; omega
  rw [this, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, List.cons.injEq]
  refine ⟨by simp, List.map_congr_left ?_⟩
  intro i _
  simp only [Function.comp_apply]
  rw [show 2 * (i + 1) = 2 * i + 2 by omega, show 2 * i + 2 + 1 = 2 * i + 1 + 2 by omega]
  simp

private theorem ItemDecode_zOf (z : ℤ) : zOf (if z < 0 then 1 else 0) z.natAbs = z := by
  unfold zOf
  by_cases h : z < 0
  · simp only [h, ite_true]
    have := Int.ofNat_natAbs_of_nonpos (le_of_lt h)
    omega
  · simp only [h, ite_false]
    have := Int.natAbs_of_nonneg (not_lt.mp h)
    simp only [show (0:ℕ) ≠ 1 by omega, ite_false]
    omega

theorem pairsZ_tabNats (t : List ℤ) : pairsZ (tabNats t) = t := by
  induction t with
  | nil => simp [tabNats, pairsZ]
  | cons z t ih =>
    have : tabNats (z :: t) = (if z < 0 then 1 else 0) :: z.natAbs :: tabNats t := by
      simp [tabNats]
    rw [this, ItemDecode_pairsZ_cons, ItemDecode_zOf, ih]

theorem itemScope_wEnc (s : List ℕ) (t : List ℤ) (hs : s ≠ []) (hnd : s.Nodup) :
    itemScope (wEnc s t) = s := by
  have hm : s.headD 0 ∈ s := by
    cases s with
    | nil => exact absurd rfl hs
    | cons a _ => simp
  unfold itemScope
  have key : ∀ m : ℕ, (List.replicate m (s.headD 0) ++ s).dedup = s := by
    intro m
    induction m with
    | zero => simpa using hnd.dedup
    | succ m ih =>
      rw [List.replicate_succ, List.cons_append, List.dedup_cons_of_mem, ih]
      exact List.mem_append_right _ hm
  have e1 : (wEnc s t).map Prod.fst = List.replicate (encNats (tabNats t)).length (s.headD 0) ++ s := by
    unfold wEnc
    simp [List.map_const', Function.comp_def]
  rw [e1, key]

theorem itemTab_wEnc (s : List ℕ) (t : List ℤ) (hs : s ≠ []) (hnd : s.Nodup) :
    itemTab (wEnc s t) = t := by
  unfold itemTab
  rw [itemScope_wEnc s t hs hnd]
  have hl : (wEnc s t).length - s.length = (encNats (tabNats t)).length := by
    simp [wEnc]
  rw [hl]
  have : (wEnc s t).take (encNats (tabNats t)).length
      = (encNats (tabNats t)).map (fun b => (s.headD 0, b)) := by
    unfold wEnc
    rw [List.take_append_of_le_length (by simp)]
    simp
  rw [this, List.map_map]
  have h2 : (Prod.snd ∘ fun b : Bool => (s.headD 0, b)) = id := rfl
  rw [h2, List.map_id, RingCSP.Group3.decNats_encNats, pairsZ_tabNats]

theorem itemVal_wEnc (s : List ℕ) (t : List ℤ) (hs : s ≠ []) (hnd : s.Nodup) (β : ℕ → Bool) :
    itemVal (wEnc s t) β = t.getD (yOf s β) 0 := by
  unfold itemVal
  rw [itemTab_wEnc s t hs hnd, itemScope_wEnc s t hs hnd]

theorem fst_mem_of_mem_wEnc (s : List ℕ) (t : List ℤ) (hs : s ≠ []) (l : ℕ × Bool)
    (hl : l ∈ wEnc s t) : l.1 ∈ s := by
  unfold wEnc at hl
  rw [List.mem_append] at hl
  rcases hl with hl | hl
  · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hl
    cases s with
    | nil => exact absurd rfl hs
    | cons a _ => simp
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hl
    exact hx

theorem wEnc_ne_nil (s : List ℕ) (t : List ℤ) (hs : s ≠ []) : wEnc s t ≠ [] := by
  unfold wEnc
  cases s with
  | nil => exact absurd rfl hs
  | cons a _ => simp

end RingCSP.Group3W
