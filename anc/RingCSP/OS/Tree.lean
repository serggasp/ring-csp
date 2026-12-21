module

public import RingCSP.OS.BrSpec
public import RingCSP.OS.DepthB
public import RingCSP.OS.Leaf

@[expose] public section

namespace RingCSP.OS

open RingCSPSpecOaiSparsify

theorem Tree_append (br : CNF → Option (CNF × CNF)) (u v : List Bool) :
    ∀ G : CNF, nodeAt br G (u ++ v) = (nodeAt br G u).bind fun G' => nodeAt br G' v := by
  induction u with
  | nil => intro G; simp [nodeAt]
  | cons b u ih =>
    intro G
    rcases hb : br G with _ | ⟨A, B⟩
    · simp [nodeAt, hb]
    · simp [nodeAt, hb, ih]

theorem Tree_pre (br : CNF → Option (CNF × CNF)) (G : CNF) (u v : List Bool) (H : CNF)
    (h : nodeAt br G (u ++ v) = some H) : ∃ G', nodeAt br G u = some G' := by
  rw [Tree_append] at h
  cases hu : nodeAt br G u with
  | none => simp [hu] at h
  | some G' => exact ⟨G', rfl⟩

theorem Tree_step (br : CNF → Option (CNF × CNF)) (G : CNF) (u : List Bool) (b : Bool) (X : CNF)
    (h : nodeAt br G (u ++ [b]) = some X) :
    ∃ G' A B, nodeAt br G u = some G' ∧ br G' = some (A, B) ∧ X = if b then B else A := by
  rw [Tree_append] at h
  cases hu : nodeAt br G u with
  | none => simp [hu] at h
  | some G' =>
    rw [hu] at h
    cases hb : br G' with
    | none => simp [nodeAt, hb] at h
    | some p =>
      obtain ⟨A, B⟩ := p
      refine ⟨G', A, B, rfl, hb, ?_⟩
      simp only [nodeAt, hb, Option.bind_some] at h
      simp only [Option.some.injEq] at h
      exact h.symm

theorem Tree_ovk {k n : ℕ} {X : CNF} (hX : NormalL X) (hg : Good n k (rep X)) :
    OnVars n X ∧ IsK k X :=
  ⟨(onVars_rep n X).2 hg.2.2.1, (isK_rep k X hX.1).2 hg.2.2.2⟩

theorem Tree_child {k M n : ℕ} {G A B : CNF} (hn : OnVars n G) (hG : NormalL G) (hK : IsK k G)
    (h : br k M G = some (A, B)) :
    NormalL A ∧ NormalL B ∧ OnVars n A ∧ IsK k A ∧ OnVars n B ∧ IsK k B := by
  obtain ⟨-, -, -, c, H, hch, hA, hB, hrA, hrB⟩ := br_some h
  have hgood : Good n k (rep G) := good_rep hG hn hK
  have gA : Good n k (rep A) := by rw [hrA]; exact good_kidA hgood hch.1
  have gB : Good n k (rep B) := by rw [hrB]; exact good_kidB hgood hch.1
  obtain ⟨oA, kA⟩ := Tree_ovk hA gA
  obtain ⟨oB, kB⟩ := Tree_ovk hB gB
  exact ⟨hA, hB, oA, kA, oB, kB⟩

theorem Tree_inv {k M n : ℕ} (w : List Bool) :
    ∀ (G H : CNF), NormalL G → OnVars n G → IsK k G → nodeAt (br k M) G w = some H →
      NormalL H ∧ OnVars n H ∧ IsK k H := by
  induction w with
  | nil =>
    intro G H hG hn hK h
    simp only [nodeAt, Option.some.injEq] at h
    subst h
    exact ⟨hG, hn, hK⟩
  | cons b w ih =>
    intro G H hG hn hK h
    rcases hbr : br k M G with _ | ⟨A, B⟩
    · simp [nodeAt, hbr] at h
    · have h' : nodeAt (br k M) (if b then B else A) w = some H := by
        simpa [nodeAt, hbr] using h
      obtain ⟨hA, hB, oA, kA, oB, kB⟩ := Tree_child hn hG hK hbr
      have hX : NormalL (if b then B else A) ∧ OnVars n (if b then B else A) ∧
          IsK k (if b then B else A) := by
        cases b
        · exact ⟨hA, oA, kA⟩
        · exact ⟨hB, oB, kB⟩
      exact ih _ H hX.1 hX.2.1 hX.2.2 h'

theorem Tree_path {k M n : ℕ} {F : CNF} (hF : OnVars n F) (hK : IsK k F)
    {w : List Bool} {H : CNF} (h : nodeAt (br k M) (normF F) w = some H) :
    IsPath M n k (fun t => rep ((nodeAt (br k M) (normF F) (w.take t)).getD []))
      (fun t => w.getD t false) w.length := by
  unfold IsPath
  refine ⟨?_, fun t ht => ?_⟩
  · simp only [List.take_zero, nodeAt, Option.getD_some]
    exact good_rep (normalL_normF F) (onVars_normF hF) (isK_normF hK)
  · have hb : w.take (t + 1) = w.take t ++ [w.getD t false] := by
      rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
      simp only [Option.toList_some, Option.getD_some]
    have h2 : nodeAt (br k M) (normF F) (w.take (t + 1) ++ w.drop (t + 1)) = some H := by
      rw [List.take_append_drop]; exact h
    obtain ⟨X, hsn⟩ := Tree_pre _ _ _ _ _ h2
    have hsn' := hsn
    rw [hb] at hsn'
    obtain ⟨G', A, B, hG', hbr, hX'⟩ := Tree_step _ _ _ _ _ hsn'
    obtain ⟨-, -, -, c, H', hch, -, -, hrA, hrB⟩ := br_some hbr
    refine ⟨c, H', ?_, ?_⟩
    · simp only [hG', Option.getD_some]
      exact hch
    · dsimp only
      rw [hb, hsn', hG']
      simp only [Option.getD_some]
      rw [hX']
      cases hbt : w.getD t false <;> simp [hrA, hrB]

theorem Tree_count (w : List Bool) :
    ((Finset.range w.length).filter fun t => w.getD t false = true).card = w.count true := by
  rw [Finset.card_filter]
  induction w with
  | nil => simp
  | cons b w ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih]
    cases b <;> simp

theorem node_props {k M n : ℕ} {F : CNF} (hM : 2 ≤ M) (hF : OnVars n F) (hK : IsK k F)
    {w : List Bool} {H : CNF} (h : nodeAt (br k M) (normF F) w = some H) :
    NormalL H ∧ OnVars n H ∧ IsK k H ∧ w.length ≤ Cc k M * n ∧ M * w.count true ≤ Gam k * n := by
  obtain ⟨hHN, hHV, hHK⟩ :=
    Tree_inv w (normF F) H (normalL_normF F) (onVars_normF hF) (isK_normF hK) h
  have hP := Tree_path hF hK h
  have hc := countB_le hM hP
  rw [Tree_count] at hc
  exact ⟨hHN, hHV, hHK, depth_le hM hP, hc⟩

theorem leaf_occ {k M n : ℕ} {F : CNF} (hM : 2 ≤ M) (hF : OnVars n F) (hK : IsK k F)
    {w : List Bool} {H : CNF} (h : nodeAt (br k M) (normF F) w = some H) (hl : br k M H = none)
    (v : ℕ) : occ H v ≤ 2 * geo k M := by
  obtain ⟨hHN, hHV, hHK⟩ :=
    Tree_inv w (normF F) H (normalL_normF F) (onVars_normF hF) (isK_normF hK) h
  have hG : Good n k (rep H) := good_rep hHN hHV hHK
  have hL := (br_none_iff hHN hHK hM).1 hl
  rw [occ_rep H hHN v]
  exact occ_leaf (by omega) hG hL v

end RingCSP.OS
