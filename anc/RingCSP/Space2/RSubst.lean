module

public import RingCSP.Space2.RSLP

@[expose] public section

namespace RingCSP.Space2

open RingCSPSpecGroup2 RingCSPSpecSpace RingCSPSpecSpace2 RingCSP.Space RingCSP.WR

variable {Q Q' : Type}

private theorem R2_le_foldr_max (l : List ℕ) : ∀ x ∈ l, x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro x hx
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih x hx) (le_max_right _ _)

/-- Every register named by `P` is below `rNumRegs P`. -/
theorem lt_rNumRegs (P : List (RInstr Q)) : ∀ ins ∈ P, ∀ i ∈ ins.regs, i < rNumRegs P := by
  intro ins hins i hi
  unfold rNumRegs
  have : i + 1 ∈ (P.flatMap RInstr.regs).map (· + 1) :=
    List.mem_map.mpr ⟨i, List.mem_flatMap.mpr ⟨ins, hins, hi⟩, rfl⟩
  exact Nat.lt_of_succ_le (R2_le_foldr_max _ _ this)

section R2_run

variable {R : Type} [CommRing R] (h : Q → R)

private theorem R2_zeros (r : ℕ) (l : List ℕ) (hl : l.Nodup) (s : ℕ → R) :
    ∀ i ∈ l, rrunFrom h s (l.map (fun i => (RInstr.zero (r + i) : RInstr Q))) (r + i) = 0 := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    intro i hi
    have hl' := List.nodup_cons.mp hl
    rw [List.map_cons, rrunFrom_cons]
    by_cases hil : i ∈ l
    · exact ih hl'.2 _ i hil
    · have hia : i = a := by simpa [hil] using hi
      subst hia
      rw [rrunFrom_of_ne]
      · simp [rstep]
      · intro ins hins
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hins
        have : j ≠ i := fun e => hil (e ▸ hj)
        simp only [RInstr.dest]
        omega

variable (σ : Q' → RP Q) (env' : Q' → R) (B r : ℕ)
  (hσ0 : ∀ q (s : ℕ → R), rrunFrom h s (σ q B) B = env' q)
  (hσ1 : ∀ q (s : ℕ → R) i, i < B → rrunFrom h s (σ q B) i = s i)
include hσ0 hσ1

private theorem R2_step (ins : RInstr Q') (hins : ∀ j ∈ ins.regs, r + j < B) (s : ℕ → R)
    (t : ℕ → R) (hst : ∀ i, r + i < B → s (r + i) = t i) :
    ∀ i, r + i < B → rrunFrom h s (rSubstI σ B (rshiftI r ins)) (r + i) = rstep env' t ins i := by
  intro i hi
  cases ins with
  | zero d =>
    simp only [rshiftI, rSubstI, rrunFrom_cons, rrunFrom_nil, rstep]
    by_cases hid : i = d
    · subst hid; simp [add_comm]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne hid, hst i hi]
  | one d =>
    simp only [rshiftI, rSubstI, rrunFrom_cons, rrunFrom_nil, rstep]
    by_cases hid : i = d
    · subst hid; simp [add_comm]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne hid, hst i hi]
  | neg d a =>
    simp only [RInstr.regs, List.mem_cons, List.not_mem_nil, or_false] at hins
    have ha : s (r + a) = t a := hst a (hins a (by simp))
    simp only [rshiftI, rSubstI, rrunFrom_cons, rrunFrom_nil, rstep]
    by_cases hid : i = d
    · subst hid; simp [add_comm, ha]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne hid, hst i hi]
  | add d a b =>
    simp only [RInstr.regs, List.mem_cons, List.not_mem_nil, or_false] at hins
    have ha : s (r + a) = t a := hst a (hins a (by simp))
    have hb : s (r + b) = t b := hst b (hins b (by simp))
    simp only [rshiftI, rSubstI, rrunFrom_cons, rrunFrom_nil, rstep]
    by_cases hid : i = d
    · subst hid; simp [add_comm, ha, hb]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne hid, hst i hi]
  | mul d a b =>
    simp only [RInstr.regs, List.mem_cons, List.not_mem_nil, or_false] at hins
    have ha : s (r + a) = t a := hst a (hins a (by simp))
    have hb : s (r + b) = t b := hst b (hins b (by simp))
    simp only [rshiftI, rSubstI, rrunFrom_cons, rrunFrom_nil, rstep]
    by_cases hid : i = d
    · subst hid; simp [add_comm, ha, hb]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne hid, hst i hi]
  | query d q =>
    simp only [rshiftI, rSubstI, rrunFrom_append, rrunFrom_cons, rrunFrom_nil, rstep]
    by_cases hid : i = d
    · subst hid
      simp [add_comm, hσ0]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne hid, hσ1 q s _ hi, hst i hi]

private theorem R2_run (L : List (RInstr Q')) (hL : ∀ ins ∈ L, ∀ j ∈ ins.regs, r + j < B)
    (s : ℕ → R) (t : ℕ → R) (hst : ∀ i, r + i < B → s (r + i) = t i) :
    ∀ i, r + i < B → rrunFrom h s (rSubst σ B (rshift r L)) (r + i) = rrunFrom env' t L i := by
  induction L generalizing s t with
  | nil => simpa [rSubst, rshift] using hst
  | cons ins L ih =>
    intro i hi
    simp only [rshift, List.map_cons, rSubst, List.flatMap_cons, rrunFrom_append,
      rrunFrom_cons] at ih ⊢
    exact ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)) _ _
      (R2_step h σ env' B r hσ0 hσ1 ins (hL ins (by simp)) s t hst) i hi

end R2_run

theorem rSubstAt_correct (σ : Q' → RP Q) (P : List (RInstr Q'))
    (C : (R : Type) → [CommRing R] → Prop) (vσ : Q' → OVal Q) (k : ℕ)
    (hσ : ∀ q, RCorrectAt (σ q) C (vσ q)) (hσR : ∀ q, RRegsIn (σ q) k) (v : OVal Q')
    (hP : ∀ (R : Type) [CommRing R], C R → ∀ env : Q' → R, rrun env P 0 = v R env) :
    RCorrectAt (rSubstAt σ P) C (fun R _ h => v R (fun q => vσ q R h)) := by
  intro r R _ hC h regs
  have hrun := R2_run h σ (fun q => vσ q R h) (r + rNumRegs P + 1) r
    (fun q s => hσ q _ R hC h s)
    (fun q s i hi => (hσR q).rrunFrom_lt R h s _ i hi) P
    (fun ins hins j hj => by have := lt_rNumRegs P ins hins j hj; omega)
    (rrunFrom h regs ((List.range (rNumRegs P + 1)).map (fun i => .zero (r + i))))
    (fun _ => 0)
    (fun i hi => R2_zeros h r _ List.nodup_range regs i (List.mem_range.mpr (by omega)))
    0 (by omega)
  simp only [add_zero] at hrun
  rw [rSubstAt, rrunFrom_append, hrun, ← rrun_eq_rrunFrom]
  exact hP R hC _

private theorem R2_regs_rshiftI (r : ℕ) (ins : RInstr Q') :
    (rshiftI r ins).regs = ins.regs.map (· + r) := by
  cases ins <;> rfl

/-- The register bound with `max k 1` in place of `k`: the copy `neg d B` names `B` even when
the query programs name no register (`k = 0`). -/
private theorem R2_rSubstAt_regs_max (σ : Q' → RP Q) (P : List (RInstr Q')) (k : ℕ)
    (hσR : ∀ q, RRegsIn (σ q) k) : RRegsIn (rSubstAt σ P) (rNumRegs P + 1 + max k 1) := by
  intro r ins hins i hi
  have hk := le_max_left k 1
  have hk1 := le_max_right k 1
  simp only [rSubstAt, rSubst, rshift, List.mem_append, List.mem_map, List.mem_range,
    List.mem_flatMap] at hins
  rcases hins with ⟨a, ha, rfl⟩ | ⟨_, ⟨a, ha, rfl⟩, hins⟩
  · simp only [RInstr.regs, List.mem_cons, List.not_mem_nil, or_false] at hi
    omega
  · have hP := lt_rNumRegs P a ha
    have hP' : ∀ i ∈ (rshiftI r a).regs, r ≤ i ∧ i < r + rNumRegs P := by
      rw [R2_regs_rshiftI]
      intro i hi
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      have := hP j hj
      omega
    cases a with
    | query d q =>
      simp only [rshiftI, rSubstI, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hins
      have hd := hP d (by simp [RInstr.regs])
      rcases hins with hins | rfl | rfl
      · have := hσR q _ ins hins i hi
        omega
      all_goals simp only [RInstr.regs, List.mem_cons, List.not_mem_nil, or_false] at hi; omega
    | _ =>
      simp only [rshiftI, rSubstI, List.mem_cons, List.not_mem_nil, or_false] at hins hP'
      subst hins
      have := hP' i hi
      omega

theorem rSubstAt_regs (σ : Q' → RP Q) (P : List (RInstr Q')) (k : ℕ)
    (hσR : ∀ q, RRegsIn (σ q) k) (hk : 1 ≤ k) :
    RRegsIn (rSubstAt σ P) (rNumRegs P + 1 + k) := by
  simpa [Nat.max_eq_left hk] using R2_rSubstAt_regs_max σ P k hσR

theorem length_rSubstAt_le (σ : Q' → RP Q) (P : List (RInstr Q')) (L : ℕ)
    (hL : ∀ q r, (σ q r).length ≤ L) (r : ℕ) :
    (rSubstAt σ P r).length ≤ rNumRegs P + 1 + P.length * (L + 2) := by
  have key : ∀ (B : ℕ) (P' : List (RInstr Q')), (rSubst σ B P').length ≤ P'.length * (L + 2) := by
    intro B P'
    induction P' with
    | nil => simp [rSubst]
    | cons ins P' ih =>
      have h1 : (rSubstI σ B ins).length ≤ L + 2 := by
        cases ins with
        | query d q => simp only [rSubstI, List.length_append, List.length_cons,
            List.length_nil]; have := hL q B; omega
        | _ => simp [rSubstI]
      simp only [rSubst, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      nlinarith
  simp only [rSubstAt, List.length_append, List.length_map, List.length_range]
  have := key (r + rNumRegs P + 1) (rshift r P)
  rw [show (rshift r P).length = P.length by simp [rshift]] at this
  omega

end RingCSP.Space2
