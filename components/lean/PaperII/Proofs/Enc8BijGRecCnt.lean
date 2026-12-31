import PaperII.Proofs.Enc8BijGRec
import PaperII.Proofs.Enc8Retained

/-! `enc:bijection` (Part G): **the record links of a level.** For task cores whose record lies in
`𝓡_𝔟`, the *record* links of level `i` that carry a payload number at most
`2(i+1)(t_i+2)⌊n/P_i⌋`: they are sent by tasks of `V_i(𝔯)`, each sending one owner notice, at most
`t_i` list copies, one witness copy and, for each of its at most `t_i + 2` claims, two certificate
steps per level `j < i`. Each payload has at most `recPayMax i` bits. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {m : ℕ}

/-- A record link of level `i`. -/
def recLvl (i : Fin (params x).h) : RL x C b m → Prop
  | .notice i' _ _ => i' = i
  | .copyL i' _ _ => i' = i
  | .copyW i' _ _ => i' = i
  | .cert i' _ _ _ _ _ => i' = i
  | _ => False

variable (b) in
/-- The payload of a record link sent by the task cores. -/
def payRec (cr : Fin (keyData x C).n → TaskCore x C) : RL x C b m → Option (List Bool)
  | .notice i v w => payTask b (m := m) (.notice i v w) (cr v)
  | .copyL i u v => payTask b (m := m) (.copyL i u v) (cr u)
  | .copyW i u y => payTask b (m := m) (.copyW i u y) (cr u)
  | .cert i kd u j r y => payTask b (m := m) (.cert i kd u j r y) (cr u)
  | _ => none

/-- The code of a record link (sender, sub-kind, entry, step, role). -/
def recCode : RL x C b m → Fin (keyData x C).n × ℕ × Option (Fin (keyData x C).n) × ℕ × Bool
  | .notice _ v _ => (v, 0, none, 0, false)
  | .copyL _ u v => (u, 1, some v, 0, false)
  | .copyW _ u _ => (u, 2, none, 0, false)
  | .cert _ none u j r _ => (u, 3, none, j, r)
  | .cert _ (some none) u j r _ => (u, 4, none, j, r)
  | .cert _ (some (some v)) u j r _ => (u, 5, some v, j, r)
  | _ => (⟨0, nT_pos x C⟩, 6, none, 0, false)

/-- The codes of the record links of level `i` sent by `u`. -/
def recFib (cr : Fin (keyData x C).n → TaskCore x C) (i : Fin (params x).h) (u : Fin (keyData x C).n) :
    Finset (Fin (keyData x C).n × ℕ × Option (Fin (keyData x C).n) × ℕ × Bool) :=
  {(u, 0, none, 0, false), (u, 2, none, 0, false)} ∪
    ((cr u).sl i).lst.image (fun v => (u, 1, some v, 0, false)) ∪
    ((range i ×ˢ (univ : Finset Bool)).image fun p => (u, 3, none, p.1, p.2)) ∪
    ((range i ×ˢ (univ : Finset Bool)).image fun p => (u, 4, none, p.1, p.2)) ∪
    ((((cr u).sl i).lst ×ˢ (range i ×ˢ (univ : Finset Bool))).image fun p => (u, 5, some p.1, p.2.1, p.2.2))

lemma card_recFib (cr : Fin (keyData x C).n → TaskCore x C) (i : Fin (params x).h) (u : Fin (keyData x C).n)
    (ht : ((cr u).sl i).lst.card ≤ (params x).t i) :
    (recFib cr i u).card ≤ 2 * ((i : ℕ) + 1) * ((params x).t i + 2) := by
  unfold recFib
  refine (card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _)) _)) _).trans ?_
  have a0 : ({(u, 0, none, 0, false), (u, 2, none, 0, false)} :
      Finset (Fin (keyData x C).n × ℕ × Option (Fin (keyData x C).n) × ℕ × Bool)).card ≤ 2 :=
    card_insert_le _ _
  have a1 := card_image_le (s := ((cr u).sl i).lst) (f := fun v => (u, 1, some v, 0, false))
  have a2 := card_image_le (s := range i ×ˢ (univ : Finset Bool))
    (f := fun p => ((u, 3, none, p.1, p.2) : Fin (keyData x C).n × ℕ × Option (Fin (keyData x C).n) × ℕ × Bool))
  have a3 := card_image_le (s := range i ×ˢ (univ : Finset Bool))
    (f := fun p => ((u, 4, none, p.1, p.2) : Fin (keyData x C).n × ℕ × Option (Fin (keyData x C).n) × ℕ × Bool))
  have a4 := card_image_le (s := ((cr u).sl i).lst ×ˢ (range i ×ˢ (univ : Finset Bool)))
    (f := fun p => (u, 5, some p.1, p.2.1, p.2.2))
  simp only [card_product, card_range, card_univ, Fintype.card_bool] at a2 a3 a4
  have := Nat.mul_le_mul_right ((i : ℕ) * 2) ht
  nlinarith

lemma isSome_claimOf {sl : Slots x C} {u : Fin (keyData x C).n} {i : Fin (params x).h}
    {kd : Option (Option (Fin (keyData x C).n))} (h : (claimOf sl u i kd).isSome) :
    (sl i).own.isSome ∨ (sl i).wit.isSome ∨ ∃ v, kd = some (some v) ∧ v ∈ (sl i).lst := by
  unfold claimOf at h
  rcases kd with _ | _ | v
  · left; revert h; cases (sl i).own <;> cases (sl i).ctO <;> simp
  · right; left; revert h; cases (sl i).wit <;> cases (sl i).ctW <;> simp
  · right; right; refine ⟨v, rfl, ?_⟩; by_contra hv; simp [hv] at h

lemma pay_notice {i : Fin (params x).h} {v w : Fin (keyData x C).n} {c : TaskCore x C}
    (h : (payTask b (m := m) (.notice i v w) c).isSome) : (c.sl i).own = some w := by
  simp only [payTask] at h; split_ifs at h with h1
  · exact h1
  · simp at h

lemma pay_copyL {i : Fin (params x).h} {u v : Fin (keyData x C).n} {c : TaskCore x C}
    (h : (payTask b (m := m) (.copyL i u v) c).isSome) : v ∈ (c.sl i).lst := by
  simp only [payTask] at h; split_ifs at h with h1
  · exact h1
  · simp at h

lemma pay_copyW {i : Fin (params x).h} {u y : Fin (keyData x C).n} {c : TaskCore x C}
    (h : (payTask b (m := m) (.copyW i u y) c).isSome) : (c.sl i).wit = some y := by
  simp only [payTask] at h; split_ifs at h with h1
  · exact h1
  · simp at h

lemma pay_cert {i : Fin (params x).h} {kd : Option (Option (Fin (keyData x C).n))} {u y : Fin (keyData x C).n}
    {j : Fin (params x).h} {r : Bool} {c : TaskCore x C}
    (h : (payTask b (m := m) (.cert i kd u j r y) c).isSome) : ∃ ce q, claimOf c.sl u i kd = some (ce, q) ∧
      (j : ℕ) < i ∧ (if r then (certAt ce q j).2 else (certAt ce q j).1) = y := by
  simp only [payTask] at h
  cases hc : claimOf c.sl u i kd with
  | none => rw [hc] at h; simp at h
  | some cq =>
    obtain ⟨ce, q⟩ := cq
    rw [hc] at h
    simp only at h
    by_cases h1 : (j : ℕ) < i ∧ (if r then (certAt ce q j).2 else (certAt ce q j).1) = y
    · exact ⟨ce, q, rfl, h1⟩
    · rw [if_neg h1] at h; simp at h

/-- The kind of claim of a record code. -/
def kdOfCode (c : Fin (keyData x C).n × ℕ × Option (Fin (keyData x C).n) × ℕ × Bool) :
    Option (Option (Fin (keyData x C).n)) :=
  if c.2.1 = 3 then none else if c.2.1 = 4 then some none else some c.2.2.1

/-- The receiver of a record link read off its code and the cores. -/
def recTgt (cr : Fin (keyData x C).n → TaskCore x C) (i : Fin (params x).h)
    (c : Fin (keyData x C).n × ℕ × Option (Fin (keyData x C).n) × ℕ × Bool) : Fin (keyData x C).n :=
  if c.2.1 = 0 then ((cr c.1).sl i).own.getD c.1
  else if c.2.1 = 1 then c.2.2.1.getD c.1
  else if c.2.1 = 2 then ((cr c.1).sl i).wit.getD c.1
  else match claimOf (cr c.1).sl c.1 i (kdOfCode c) with
    | some (ce, q) => if c.2.2.2.2 then (certAt ce q c.2.2.2.1).2 else (certAt ce q c.2.2.2.1).1
    | none => c.1

/-- A record link from its code and its receiver. -/
def recDec (i : Fin (params x).h) (c : Fin (keyData x C).n × ℕ × Option (Fin (keyData x C).n) × ℕ × Bool)
    (y : Fin (keyData x C).n) : RL x C b m :=
  if c.2.1 = 0 then .notice i c.1 y
  else if c.2.1 = 1 then .copyL i c.1 y
  else if c.2.1 = 2 then .copyW i c.1 y
  else .cert i (kdOfCode c) c.1 ⟨c.2.2.2.1 % (params x).h, Nat.mod_lt _ (by have := i.2; omega)⟩
    c.2.2.2.2 y

lemma recDec_code (cr : Fin (keyData x C).n → TaskCore x C) (i : Fin (params x).h) (l : RL x C b m)
    (hl : recLvl i l) (hp : (payRec b cr l).isSome) :
    recDec (b := b) (m := m) i (recCode l) (recTgt cr i (recCode l)) = l := by
  cases l with
  | notice i' v w =>
    simp only [recLvl] at hl; subst hl
    have h1 := pay_notice (b := b) (m := m) (v := v) hp
    simp [recDec, recTgt, recCode, h1]
  | copyL i' u v =>
    simp only [recLvl] at hl; subst hl
    simp [recDec, recTgt, recCode]
  | copyW i' u y =>
    simp only [recLvl] at hl; subst hl
    have h1 := pay_copyW (b := b) (m := m) (u := u) hp
    simp [recDec, recTgt, recCode, h1]
  | cert i' kd u j r y =>
    simp only [recLvl] at hl; subst hl
    obtain ⟨ce, q, hc, hj, hy⟩ := pay_cert (b := b) (m := m) (u := u) hp
    have hjm : (j : ℕ) % (params x).h = j := Nat.mod_eq_of_lt j.2
    rcases kd with _ | _ | v
    · simp only [recDec, recTgt, recCode, kdOfCode]
      cases r <;> simpa [hc, hjm] using hy
    · simp only [recDec, recTgt, recCode, kdOfCode]
      cases r <;> simpa [hc, hjm] using hy
    · simp only [recDec, recTgt, recCode, kdOfCode]
      cases r <;> simpa [hc, hjm] using hy
  | _ => simp [recLvl] at hl

/-- **The record links of level `i` with a payload number at most `2(i+1)(t_i+2)⌊n/P_i⌋`.** -/
theorem card_rec_le (cr : Fin (keyData x C).n → TaskCore x C) (hr : recOf cr ∈ recs (P := params x) b)
    (i : Fin (params x).h) (A : Finset (RL x C b m))
    (hA : ∀ l ∈ A, recLvl i l ∧ (payRec b cr l).isSome) :
    A.card ≤ 2 * ((i : ℕ) + 1) * ((params x).t i + 2) * nP (keyData x C) (params x) i := by
  have hr' := hr
  simp only [recs, mem_filter, mem_univ, true_and] at hr'
  obtain ⟨hI, hD, -⟩ := hr'
  have hfix : ∀ u, u ∉ Vr (recOf cr) i → (cr u).sl i = Slot.fixed _ i :=
    fun u hu => (hD i u).2.2.2.2.2.2.2.2.2.2.2.2.2 hu
  set V := Vr (recOf cr) i
  have hmaps : ∀ l ∈ A, recCode l ∈ univ.biUnion (fun u => if u ∈ V then recFib cr i u else ∅) := by
    intro l hl
    obtain ⟨hlv, hp⟩ := hA l hl
    rw [mem_biUnion]
    have inV : ∀ u, ((cr u).sl i).own.isSome ∨ ((cr u).sl i).wit.isSome ∨
        ((cr u).sl i).lst.Nonempty → u ∈ V := by
      intro u h
      by_contra hu
      rw [hfix u hu] at h
      simp [Slot.fixed] at h
    cases l with
    | notice i' v w =>
      simp only [recLvl] at hlv; subst hlv
      have h1 := pay_notice (b := b) (m := m) (v := v) hp
      have hv : v ∈ V := inV v (Or.inl (by rw [h1]; rfl))
      exact ⟨v, mem_univ _, by rw [if_pos hv]; simp [recFib, recCode]⟩
    | copyL i' u v =>
      simp only [recLvl] at hlv; subst hlv
      have h1 := pay_copyL (b := b) (m := m) (u := u) hp
      have hu : u ∈ V := inV u (Or.inr (Or.inr ⟨v, h1⟩))
      exact ⟨u, mem_univ _, by rw [if_pos hu]; simp [recFib, recCode, h1]⟩
    | copyW i' u y =>
      simp only [recLvl] at hlv; subst hlv
      have h1 := pay_copyW (b := b) (m := m) (u := u) hp
      have hu : u ∈ V := inV u (Or.inr (Or.inl (by rw [h1]; rfl)))
      exact ⟨u, mem_univ _, by rw [if_pos hu]; simp [recFib, recCode]⟩
    | cert i' kd u j r y =>
      simp only [recLvl] at hlv; subst hlv
      obtain ⟨ce, q, hc, hj, -⟩ := pay_cert (b := b) (m := m) (u := u) hp
      have hcl := isSome_claimOf (show (claimOf (cr u).sl u i' kd).isSome by rw [hc]; rfl)
      have hu : u ∈ V := by
        rcases hcl with h | h | ⟨v, -, hv⟩
        · exact inV u (Or.inl h)
        · exact inV u (Or.inr (Or.inl h))
        · exact inV u (Or.inr (Or.inr ⟨v, hv⟩))
      refine ⟨u, mem_univ _, ?_⟩
      rw [if_pos hu]
      rcases kd with _ | _ | v
      · simp [recFib, recCode, hj]
      · simp [recFib, recCode, hj]
      · have hv'' : v ∈ ((cr u).sl i').lst := by
          by_contra hn; simp [claimOf, hn] at hc
        simp [recFib, recCode, hj, hv'']
    | _ => simp [recLvl] at hlv
  have hinj : Set.InjOn recCode (A : Set (RL x C b m)) := by
    intro l hl l' hl' e
    obtain ⟨hlv, hp⟩ := hA l hl
    obtain ⟨hlv', hp'⟩ := hA l' hl'
    rw [← recDec_code cr i l hlv hp, ← recDec_code cr i l' hlv' hp', e]
  refine (card_le_card_of_injOn recCode hmaps hinj).trans ?_
  refine (Enc8Retained.card_biUnion_V V _ (2 * ((i : ℕ) + 1) * ((params x).t i + 2))
    (fun u hu => by rw [if_neg hu]) (fun u hu => by
      rw [if_pos hu]; exact card_recFib cr i u (hI i u).2.2.1)).trans ?_
  exact Nat.mul_le_mul_left _ (Enc8Retained.card_Vr_le hD (fun i => Enc8Retained.tStd_pos i) i)

end

end PaperII.Batch8.G.BijG

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {m : ℕ}

lemma bW_le_sup (R : ℕ) (u : Fin (keyData x C).n) :
    bW b R u ≤ (univ : Finset (Fin (keyData x C).n)).sup fun u => bW b R u :=
  Finset.le_sup (f := fun u => bW b R u) (mem_univ u)

/-- **A record payload of level `i` has at most `recPayMax i` bits.** -/
theorem recPay_len (cr : Fin (keyData x C).n → TaskCore x C) (i : Fin (params x).h) (l : RL x C b m)
    (hl : recLvl i l) {pl : List Bool} (hp : payRec b cr l = some pl) : pl.length ≤ recPayMax x C b i := by
  unfold recPayMax
  have hB := bW_le_sup (b := b) (3 * 4 ^ (i : ℕ))
  cases l with
  | notice i' v w =>
    simp only [recLvl] at hl; subst hl
    simp only [payRec, payTask] at hp; split_ifs at hp
    · cases hp; simp
  | copyL i' u v =>
    simp only [recLvl] at hl; subst hl
    simp only [payRec, payTask] at hp; split_ifs at hp
    · cases hp; rw [tCode_length]; have := hB u; omega
  | copyW i' u y =>
    simp only [recLvl] at hl; subst hl
    simp only [payRec, payTask] at hp; split_ifs at hp
    · cases hp; rw [tCode_length]; have := hB u; omega
  | cert i' kd u j r y =>
    simp only [recLvl] at hl; subst hl
    simp only [payRec, payTask] at hp
    cases hc : claimOf (cr u).sl u i' kd with
    | none => rw [hc] at hp; cases hp
    | some cq =>
      obtain ⟨ce, q⟩ := cq
      rw [hc] at hp
      simp only at hp
      split_ifs at hp <;>
        (cases hp; simp only [t4Code, List.length_append, tCode_length]; have := hB u; omega)
  | _ => simp [recLvl] at hl

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.card_rec_le
#print axioms PaperII.Batch8.G.BijG.recPay_len
