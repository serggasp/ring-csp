module

public import RingCSP.SpaceLogW4.W4Defs

@[expose] public section

namespace RingCSP.SpaceLogW4

open RingCSPSpec RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2 RingCSPSpecSpaceLogW4

variable {n m : ℕ} (F : Fin m → List (Fin n × Bool))

/-- The prefix OR `z` of occurrence `o` under the Boolean assignment `x`: one of the literals
`0, …, i` of its clause holds, where `i` is the position of `o`. -/
def MSCount_Z (x : Fin n → Bool) (o : Fin (litOcc F)) : Bool :=
  ((F ((msOcc F).symm o).1).take (((msOcc F).symm o).2.val + 1)).any (fun l => x l.1 == l.2)

/-- `z` of the previous occurrence of the same clause (`false` for the first literal). -/
def MSCount_Zp (x : Fin n → Bool) (o : Fin (litOcc F)) : Bool :=
  match msPrev F o with
  | some o' => MSCount_Z F x o'
  | none => false

/-- The Boolean restriction of a full assignment to the first `n` variables. -/
def MSCount_R (φ : (msShape F).FullAssign) : Fin n → Bool :=
  fun x => decide ((φ (Fin.castAdd (litOcc F) x) : ℕ) = 1)

/-- `z` of the previous occurrence under a full assignment (`false` for the first literal). -/
def MSCount_zp (φ : (msShape F).FullAssign) (o : Fin (litOcc F)) : Bool :=
  match msPrev F o with
  | some o' => decide ((φ (msZ F o') : ℕ) = 1)
  | none => false

/-- The extension of a Boolean assignment `b` of the first `n` variables by the prefix ORs. -/
def MSCount_ext (b : Fin n → Bool) : (msShape F).FullAssign :=
  Fin.append (fun x => if b x then (1 : Fin 2) else 0)
    (fun o => if MSCount_Z F b o then (1 : Fin 2) else 0)

theorem MSCount_fin2 : ∀ a : Fin 2, (if decide ((a : ℕ) = 1) = true then (1 : Fin 2) else 0) = a := by
  decide

theorem MSCount_take_succ {α : Type} (l : List α) (k : ℕ) (hk : k < l.length) (p : α → Bool) :
    (l.take (k + 1)).any p = ((l.take k).any p || p (l.get ⟨k, hk⟩)) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.any_append]
  simp [List.get_eq_getElem]

theorem MSCount_val (φ : (msShape F).FullAssign) (o : Fin (litOcc F)) (v : Fin (n + litOcc F))
    (hv : v ∈ msScope F o) :
    msVal F o (fun x => φ x) v = decide ((φ v : ℕ) = 1) := by
  have hv' : v ∈ (msShape F).scope o := hv
  unfold msVal
  rw [dif_pos hv']

theorem MSCount_mem_z (o : Fin (litOcc F)) : msZ F o ∈ msScope F o := by
  unfold msScope; simp

theorem MSCount_mem_x (o : Fin (litOcc F)) : msX F o ∈ msScope F o := by
  unfold msScope; simp

theorem MSCount_mem_prev (o o' : Fin (litOcc F)) (h : msPrev F o = some o') :
    msZ F o' ∈ msScope F o := by
  unfold msScope; rw [h]; simp

theorem MSCount_prev_some (o o' : Fin (litOcc F)) (h : msPrev F o = some o') :
    ((msOcc F).symm o').1 = ((msOcc F).symm o).1 ∧
      ((msOcc F).symm o').2.val + 1 = ((msOcc F).symm o).2.val := by
  unfold msPrev at h
  split_ifs at h with hpos
  · cases h
    rw [Equiv.symm_apply_apply]
    refine ⟨rfl, ?_⟩
    simp only [msI] at hpos ⊢
    omega

theorem MSCount_prev_none (o : Fin (litOcc F)) (h : msPrev F o = none) :
    ((msOcc F).symm o).2.val = 0 := by
  unfold msPrev at h
  by_contra hc
  have hpos : 0 < (msI F o).val := by simp only [msI]; omega
  rw [dif_pos hpos] at h
  simp at h

theorem MSCount_Z_step (x : Fin n → Bool) (o : Fin (litOcc F)) :
    MSCount_Z F x o = (MSCount_Zp F x o || (x (msLit F o).1 == (msLit F o).2)) := by
  unfold MSCount_Z
  have hk := ((msOcc F).symm o).2.isLt
  rw [MSCount_take_succ _ _ hk]
  unfold MSCount_Zp
  rcases hp : msPrev F o with _ | o'
  · have h0 := MSCount_prev_none F o hp
    have htk : ((F ((msOcc F).symm o).1).take ((msOcc F).symm o).2.val).any
        (fun l => x l.1 == l.2) = false := by
      rw [h0]; simp
    simp only [htk, Bool.false_or]
    rfl
  · obtain ⟨h1, h2⟩ := MSCount_prev_some F o o' hp
    have hz : ((F ((msOcc F).symm o').1).take (((msOcc F).symm o').2.val + 1)).any
        (fun l => x l.1 == l.2) = ((F ((msOcc F).symm o).1).take
          ((msOcc F).symm o).2.val).any (fun l => x l.1 == l.2) := by
      rw [h2, h1]
    dsimp only
    unfold MSCount_Z
    rw [hz]
    rfl

theorem MSCount_prevVal (φ : (msShape F).FullAssign) (o : Fin (litOcc F)) :
    msPrevVal F o (fun x => φ x) = MSCount_zp F φ o := by
  unfold msPrevVal MSCount_zp
  cases hp : msPrev F o with
  | none => rfl
  | some o' => exact MSCount_val F φ o _ (MSCount_mem_prev F o o' hp)

theorem MSCount_feas_iff (φ : (msShape F).FullAssign) (o : Fin (litOcc F)) :
    msFeas F o (fun x => φ x) = (decide ((φ (msZ F o) : ℕ) = 1) ==
      (MSCount_zp F φ o || (decide ((φ (msX F o) : ℕ) = 1) == (msLit F o).2))) := by
  unfold msFeas
  rw [MSCount_val F φ o _ (MSCount_mem_z F o), MSCount_prevVal F φ o,
    MSCount_val F φ o _ (MSCount_mem_x F o)]

theorem MSCount_feas_iff_Z (φ : (msShape F).FullAssign) :
    (∀ o, msFeas F o (fun x => φ x) = true) ↔
      ∀ o, decide ((φ (msZ F o) : ℕ) = 1) = MSCount_Z F (MSCount_R F φ) o := by
  constructor
  · intro h
    have key : ∀ k, ∀ o : Fin (litOcc F), ((msOcc F).symm o).2.val = k →
        decide ((φ (msZ F o) : ℕ) = 1) = MSCount_Z F (MSCount_R F φ) o := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro o hk
        have hf := h o
        rw [MSCount_feas_iff F φ o] at hf
        rw [MSCount_Z_step F]
        rcases hp : msPrev F o with _ | o'
        · have hp' : MSCount_zp F φ o = false := by simp [MSCount_zp, hp]
          have hp'' : MSCount_Zp F (MSCount_R F φ) o = false := by simp [MSCount_Zp, hp]
          rw [hp'] at hf
          rw [hp'']
          simp only [Bool.false_or] at hf ⊢
          exact beq_iff_eq.mp hf
        · obtain ⟨h1, h2⟩ := MSCount_prev_some F o o' hp
          have ih' := ih (((msOcc F).symm o').2.val) (by omega) o' rfl
          have hp' : MSCount_zp F φ o = decide ((φ (msZ F o') : ℕ) = 1) := by
            simp [MSCount_zp, hp]
          have hp'' : MSCount_Zp F (MSCount_R F φ) o = MSCount_Z F (MSCount_R F φ) o' := by
            simp [MSCount_Zp, hp]
          rw [hp'] at hf
          rw [hp'']
          rw [← ih']
          exact beq_iff_eq.mp hf
    intro o
    exact key _ o rfl
  · intro hZ o
    rw [MSCount_feas_iff F φ o, hZ o, MSCount_Z_step F]
    unfold MSCount_Zp MSCount_zp
    rcases hp : msPrev F o with _ | o'
    · simp only [hp, Bool.false_or]
      exact beq_iff_eq.mpr rfl
    · simp only [hp, hZ]
      exact beq_iff_eq.mpr rfl

theorem MSCount_last (j : Fin m) (i : Fin (F j).length) :
    msLast F (msOcc F ⟨j, i⟩) = decide (i.val + 1 = (F j).length) := by
  have hs : (msOcc F).symm (msOcc F ⟨j, i⟩) = ⟨j, i⟩ := Equiv.symm_apply_apply _ _
  unfold msLast msI msJ
  rw [hs]

theorem MSCount_J (j : Fin m) (i : Fin (F j).length) :
    msJ F (msOcc F ⟨j, i⟩) = j := by
  have hs : (msOcc F).symm (msOcc F ⟨j, i⟩) = ⟨j, i⟩ := Equiv.symm_apply_apply _ _
  unfold msJ
  rw [hs]

theorem MSCount_Z_occ (x : Fin n → Bool) (j : Fin m) (i : Fin (F j).length) :
    MSCount_Z F x (msOcc F ⟨j, i⟩) = ((F j).take (i.val + 1)).any (fun l => x l.1 == l.2) := by
  have hs : (msOcc F).symm (msOcc F ⟨j, i⟩) = ⟨j, i⟩ := Equiv.symm_apply_apply _ _
  unfold MSCount_Z
  rw [hs]

theorem MSCount_hz (φ : (msShape F).FullAssign) (x : Fin n → Bool)
    (hZ : ∀ o, decide ((φ (msZ F o) : ℕ) = 1) = MSCount_Z F x o) (j : Fin m)
    (i : Fin (F j).length) :
    decide ((φ (msZ F (msOcc F ⟨j, i⟩)) : ℕ) = 1) =
      ((F j).take (i.val + 1)).any (fun l => x l.1 == l.2) := by
  rw [hZ, MSCount_Z_occ]

theorem MSCount_clause {α : Type} (l : List α) (p : α → Bool) (w : ℕ) :
    ∑ i : Fin l.length, (if (i.val + 1 = l.length) && (l.take (i.val + 1)).any p then w else 0)
      = if l.any p then w else 0 := by
  rcases Nat.eq_zero_or_pos l.length with h0 | hpos
  · have hl : l = [] := List.eq_nil_of_length_eq_zero h0
    subst hl
    simp
  · rw [Finset.sum_eq_single (⟨l.length - 1, by omega⟩ : Fin l.length)]
    · have hk : l.length - 1 + 1 = l.length := by omega
      simp [hk]
    · intro i _ hi
      have hne : ¬ (i.val + 1 = l.length) := by
        intro he
        apply hi
        ext
        simp only
        omega
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem MSCount_sum (wt : Fin m → ℕ) (φ : (msShape F).FullAssign)
    (h : ∀ o, msFeas F o (fun x => φ x) = true) :
    ∑ o, (msCost F wt o (fun x => φ x)).getD 0 = satW F wt (MSCount_R F φ) := by
  have hZ := (MSCount_feas_iff_Z F φ).mp h
  have hc : ∀ o, (msCost F wt o (fun x => φ x)).getD 0 =
      if msLast F o && decide ((φ (msZ F o) : ℕ) = 1) then wt (msJ F o) else 0 := by
    intro o
    unfold msCost
    rw [if_pos (h o), Option.getD_some]
    unfold msHit
    rw [MSCount_val F φ o _ (MSCount_mem_z F o)]
  simp only [hc]
  rw [← (msOcc F).sum_comp]
  rw [Fintype.sum_sigma]
  unfold satW
  apply Finset.sum_congr rfl
  intro j _
  simp only [MSCount_last, MSCount_J, MSCount_hz F φ (MSCount_R F φ) hZ]
  exact MSCount_clause (F j) (fun l => MSCount_R F φ l.1 == l.2) (wt j)

theorem MSCount_ext_castAdd (b : Fin n → Bool) (x : Fin n) :
    MSCount_ext F b (Fin.castAdd (litOcc F) x) = if b x then (1 : Fin 2) else 0 := by
  simp [MSCount_ext, Fin.append_left]

theorem MSCount_ext_natAdd (b : Fin n → Bool) (o : Fin (litOcc F)) :
    MSCount_ext F b (Fin.natAdd n o) = if MSCount_Z F b o then (1 : Fin 2) else 0 := by
  simp [MSCount_ext, Fin.append_right]

theorem MSCount_ext_R (b : Fin n → Bool) : MSCount_R F (MSCount_ext F b) = b := by
  funext x
  unfold MSCount_R
  rw [MSCount_ext_castAdd]
  cases hb : b x <;> rfl

theorem MSCount_ext_Z (b : Fin n → Bool) (o : Fin (litOcc F)) :
    decide ((MSCount_ext F b (msZ F o) : ℕ) = 1) = MSCount_Z F b o := by
  show decide ((MSCount_ext F b (Fin.natAdd n o) : ℕ) = 1) = _
  rw [MSCount_ext_natAdd]
  cases hz : MSCount_Z F b o <;> rfl

theorem MSCount_ext_feas (b : Fin n → Bool) :
    ∀ o, msFeas F o (fun x => MSCount_ext F b x) = true := by
  refine (MSCount_feas_iff_Z F _).mpr ?_
  intro o
  rw [MSCount_ext_R F b]
  exact MSCount_ext_Z F b o

theorem MSCount_ext_eq (φ : (msShape F).FullAssign)
    (h : ∀ o, msFeas F o (fun x => φ x) = true) : MSCount_ext F (MSCount_R F φ) = φ := by
  have hZ := (MSCount_feas_iff_Z F φ).mp h
  funext v
  induction v using Fin.addCases with
  | left x =>
    rw [MSCount_ext_castAdd]
    exact MSCount_fin2 _
  | right o =>
    rw [MSCount_ext_natAdd, ← hZ o]
    exact MSCount_fin2 _

theorem MSCount_feas_of_ne (wt : Fin m → ℕ) (o : Fin (litOcc F)) (y : (msShape F).Assign ((msShape F).scope o))
    (h : msCost F wt o y ≠ none) : msFeas F o y = true := by
  by_contra hf
  apply h
  unfold msCost
  simp [hf]

/-- Max-SAT cost bound, used for the cost bound of the shape. -/
theorem ms_cost_le (wt : Fin m → ℕ) (W : ℕ) (hwt : ∀ j, wt j ≤ W) :
    ∀ o y b, msCost F wt o y = some b → b ≤ W := by
  intro o y b h
  unfold msCost at h
  split at h
  · cases h
    split
    · exact hwt _
    · exact Nat.zero_le _
  · cases h

theorem ms_count (wt : Fin m → ℕ) (a : ℕ) :
    costCount (msShape F) (msCost F wt) a = satCount F wt a := by
  classical
  unfold costCount satCount
  refine Finset.card_nbij' (fun φ => MSCount_R F φ) (fun b => MSCount_ext F b) ?_ ?_ ?_ ?_
  · intro φ hφ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
    have hf : ∀ o, msFeas F o (fun x => φ x) = true :=
      fun o => MSCount_feas_of_ne F wt o _ (hφ.1 o)
    rw [← MSCount_sum F wt φ hf]
    exact hφ.2
  · intro b hb
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    have hf := MSCount_ext_feas F b
    refine ⟨fun o => ?_, ?_⟩
    · unfold msCost
      simp [hf o]
    · rw [MSCount_sum F wt (MSCount_ext F b) hf, MSCount_ext_R F b]
      exact hb
  · intro φ hφ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hφ
    exact MSCount_ext_eq F φ (fun o => MSCount_feas_of_ne F wt o _ (hφ.1 o))
  · intro b _
    exact MSCount_ext_R F b

end RingCSP.SpaceLogW4
