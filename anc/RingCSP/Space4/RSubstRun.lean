module

public import RingCSP.Space2.RSubst

@[expose] public section

namespace RingCSP.Space4

open RingCSPSpecSpace RingCSPSpecSpace2 RingCSP.Space RingCSP.Space2

variable {Q Q' : Type}

section RSubstRun_run

variable {R : Type} [CommRing R] (h : Q → R)

private theorem RSubstRun_zeros (r : ℕ) (l : List ℕ) (hl : l.Nodup) (s : ℕ → R) :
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

private theorem RSubstRun_step (ins : RInstr Q') (hins : ∀ j ∈ ins.regs, r + j < B) (s : ℕ → R)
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

private theorem RSubstRun_run (L : List (RInstr Q')) (hL : ∀ ins ∈ L, ∀ j ∈ ins.regs, r + j < B)
    (s : ℕ → R) (t : ℕ → R) (hst : ∀ i, r + i < B → s (r + i) = t i) :
    ∀ i, r + i < B → rrunFrom h s (rSubst σ B (rshift r L)) (r + i) = rrunFrom env' t L i := by
  induction L generalizing s t with
  | nil => simpa [rSubst, rshift] using hst
  | cons ins L ih =>
    intro i hi
    simp only [rshift, List.map_cons, rSubst, List.flatMap_cons, rrunFrom_append,
      rrunFrom_cons] at ih ⊢
    exact ih (fun x hx => hL x (List.mem_cons_of_mem _ hx)) _ _
      (RSubstRun_step h σ env' B r hσ0 hσ1 ins (hL ins (by simp)) s t hst) i hi

end RSubstRun_run

private theorem RSubstRun_foldr_max_le (l : List ℕ) (N : ℕ) (h : ∀ x ∈ l, x ≤ N) :
    l.foldr max 0 ≤ N := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem RSubstRun_rNumRegs_le (P : List (RInstr Q)) (N : ℕ)
    (h : ∀ ins ∈ P, ∀ i ∈ ins.regs, i < N) : rNumRegs P ≤ N := by
  unfold rNumRegs
  apply RSubstRun_foldr_max_le
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨ins, hins, hy⟩ := List.mem_flatMap.mp hy
  exact h ins hins y hy

private theorem RSubstRun_cost_cons (cm co : ℕ) (x : RInstr Q) (l : List (RInstr Q)) :
    rBitCost cm co (x :: l) = rBitCost cm co [x] + rBitCost cm co l := by
  simp [rBitCost]

private theorem RSubstRun_cost_append (cm co : ℕ) (l l' : List (RInstr Q)) :
    rBitCost cm co (l ++ l') = rBitCost cm co l + rBitCost cm co l' := by
  simp [rBitCost]

/-- Against one oracle `h`, if every query program leaves `w q` in its base register, then the
registers `≤ rNumRegs P` of `rSubstAt σ P 0` end as those of `P` run against `w`. -/
theorem rSubstAt_run (σ : Q' → RP Q) (P : List (RInstr Q')) (k : ℕ)
    (hσR : ∀ q, RRegsIn (σ q) k) {R : Type} [CommRing R] (h : Q → R) (w : Q' → R)
    (hσ : ∀ q r (regs : ℕ → R), rrunFrom h regs (σ q r) r = w q)
    (d : ℕ) (hd : d ≤ rNumRegs P) :
    rrun h (rSubstAt σ P 0) d = rrun w P d := by
  have hrun := RSubstRun_run h σ w (0 + rNumRegs P + 1) 0
    (fun q s => hσ q _ s)
    (fun q s i hi => (hσR q).rrunFrom_lt R h s _ i hi) P
    (fun ins hins j hj => by have := lt_rNumRegs P ins hins j hj; omega)
    (rrunFrom h (fun _ => 0) ((List.range (rNumRegs P + 1)).map (fun i => .zero (0 + i))))
    (fun _ => 0)
    (fun i hi => RSubstRun_zeros h 0 _ List.nodup_range _ i (List.mem_range.mpr (by omega)))
    d (by omega)
  simp only [zero_add] at hrun
  show rrunFrom h (fun _ => 0) (rSubstAt σ P 0) d = rrunFrom w (fun _ => 0) P d
  rw [rSubstAt]
  simp only [zero_add]
  rw [rrunFrom_append, hrun]

/-- The bit cost of `rSubstAt σ P 0`. -/
theorem rBitCost_rSubstAt_le (σ : Q' → RP Q) (P : List (RInstr Q')) (cm co L : ℕ)
    (hL : ∀ q r, rBitCost cm co (σ q r) ≤ L * co) :
    rBitCost cm co (rSubstAt σ P 0) ≤ (rNumRegs P + 1) * co + (L + 2) * rBitCost cm co P := by
  have key : ∀ (B : ℕ) (P' : List (RInstr Q')),
      rBitCost cm co (rSubst σ B P') ≤ (L + 2) * rBitCost cm co P' := by
    intro B P'
    induction P' with
    | nil => simp [rSubst, rBitCost]
    | cons ins P' ih =>
      simp only [rSubst, List.flatMap_cons] at ih ⊢
      rw [RSubstRun_cost_append, RSubstRun_cost_cons cm co ins]
      have h1 : rBitCost cm co (rSubstI σ B ins) ≤ (L + 2) * rBitCost cm co [ins] := by
        cases ins with
        | query d q =>
          simp only [rSubstI, RSubstRun_cost_append]
          have := hL q B
          have h2 : rBitCost cm co ([.neg d B, .neg d d] : List (RInstr Q)) = 2 * co := by
            simp [rBitCost]; ring
          have h3 : rBitCost cm co [RInstr.query d q] = co := by simp [rBitCost]
          rw [h2, h3]
          nlinarith
        | mul d i j => simp [rSubstI, rBitCost]; nlinarith
        | _ => simp [rSubstI, rBitCost]; nlinarith
      nlinarith
  rw [rSubstAt, RSubstRun_cost_append]
  have h0 : rBitCost cm co ((List.range (rNumRegs P + 1)).map
      (fun i => (RInstr.zero (0 + i) : RInstr Q))) = (rNumRegs P + 1) * co := by
    simp [rBitCost, List.map_map, Function.comp_def]
  have h2 : rBitCost cm co (rshift 0 P) = rBitCost cm co P := by
    unfold rBitCost rshift
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro ins _
    cases ins <;> rfl
  have := key (0 + rNumRegs P + 1) (rshift 0 P)
  rw [h2] at this
  omega

/-- The registers of `rSubstAt σ P 0`. -/
theorem rNumRegs_rSubstAt_le (σ : Q' → RP Q) (P : List (RInstr Q')) (k : ℕ)
    (hσR : ∀ q, RRegsIn (σ q) k) (hk : 1 ≤ k) :
    rNumRegs (rSubstAt σ P 0) ≤ rNumRegs P + 1 + k := by
  have hR := rSubstAt_regs σ P k hσR hk 0
  have := RSubstRun_rNumRegs_le (rSubstAt σ P 0) (rNumRegs P + 1 + k)
    (fun ins hins i hi => by have := hR ins hins i hi; omega)
  exact this

end RingCSP.Space4
