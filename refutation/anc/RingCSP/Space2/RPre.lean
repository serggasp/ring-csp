module

public import RingCSP.Space2.RSLP
public import RingCSP.Par.PreRun
public import RingCSP.Par.SubstRun

@[expose] public section

namespace RingCSP.Space2

section

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecParity RingCSPSpecSpace RingCSPSpecSpace2
open RingCSP.Space RingCSP.Par

/-! ## Helpers for `rpre` -/

private theorem P1_foldr_ge (l : List ℕ) : ∀ x ∈ l, x + 1 ≤ (l.map (· + 1)).foldr max 0 := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons y ys ih =>
    intro x hx
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact le_max_left _ _
    · exact le_trans (ih x hx') (le_max_right _ _)

private theorem P1_lt_rNumRegs {Q : Type} (P : List (RInstr Q)) (ins : RInstr Q) (hins : ins ∈ P)
    (r : ℕ) (hr : r ∈ ins.regs) : r < rNumRegs P := by
  have hmem : r ∈ P.flatMap RInstr.regs := List.mem_flatMap.2 ⟨ins, hins, hr⟩
  have := P1_foldr_ge _ r hmem
  unfold rNumRegs
  omega

/-- The registers of one block `v` of `rpre` are `v` and the scratch register `n`. -/
private theorem P1_block_regs {n : ℕ} (v : Fin n) (ins : RInstr (DQ n))
    (hins : ins ∈ [RInstr.query (v : ℕ) (DQ.tw v), RInstr.query n (DQ.tw v)] ++
        List.replicate (Bp n - 1) (RInstr.mul (v : ℕ) v n) ++
        [RInstr.query n (DQ.tr v), RInstr.mul (v : ℕ) v n]) (i : ℕ) (hi : i ∈ ins.regs) :
    i = v ∨ i = n := by
  simp only [List.mem_append, List.mem_cons, List.mem_replicate, List.not_mem_nil, or_false]
    at hins
  rcases hins with ((h | h) | ⟨-, h⟩) | (h | h) <;> subst h <;> simp [RInstr.regs] at hi <;>
    omega

/-- Running `k` multiplications `v := v · n` (`v ≠ n`). -/
private theorem P1_rep_run {n : ℕ} {R : Type} [CommRing R] (env : DQ n → R) (v : Fin n)
    (hv : (v : ℕ) ≠ n) (k : ℕ) :
    ∀ regs : ℕ → R, rrunFrom env regs (List.replicate k (RInstr.mul (v : ℕ) v n)) (v : ℕ) =
      regs v * regs n ^ k := by
  induction k with
  | zero => intro regs; simp [rrunFrom_nil]
  | succ k ih =>
    intro regs
    rw [List.replicate_succ, rrunFrom_cons, ih]
    have hn : rstep env regs (RInstr.mul (v : ℕ) v n) n = regs n :=
      rstep_of_ne env regs _ n (by simpa [RInstr.dest] using hv)
    have hvv : rstep env regs (RInstr.mul (v : ℕ) v n) (v : ℕ) = regs v * regs n := by
      simp [rstep]
    rw [hn, hvv, pow_succ]
    ring

/-- One block of `rpre`, run from any registers: it leaves `tT^{eExp}` in register `v`. -/
private theorem P1_block_run {n D : ℕ} (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)) (v : Fin n)
    (regs : ℕ → PRing D) :
    rrunFrom (dOracle D w ω) regs
      ([RInstr.query (v : ℕ) (DQ.tw v), RInstr.query n (DQ.tw v)] ++
        List.replicate (Bp n - 1) (RInstr.mul (v : ℕ) v n) ++
        [RInstr.query n (DQ.tr v), RInstr.mul (v : ℕ) v n]) (v : ℕ) =
      tT D ^ eExp n w ω v := by
  have hv : (v : ℕ) ≠ n := by have := v.isLt; omega
  have hB : 1 ≤ Bp n := by unfold Bp; omega
  rw [rrunFrom_append, rrunFrom_append]
  simp only [rrunFrom_cons, rrunFrom_nil]
  have e1 : ∀ Y : ℕ → PRing D,
      rstep (dOracle D w ω) (rstep (dOracle D w ω) Y (RInstr.query (n : ℕ) (DQ.tr v)))
        (RInstr.mul (v : ℕ) v n) (v : ℕ) = Y v * tT D ^ (ω v : ℕ) := by
    intro Y
    simp [rstep, hv, dOracle, Function.update_apply]
  rw [e1, P1_rep_run (dOracle D w ω) v hv (Bp n - 1)]
  have hXv : rstep (dOracle D w ω) (rstep (dOracle D w ω) regs (RInstr.query (v : ℕ) (DQ.tw v)))
      (RInstr.query (n : ℕ) (DQ.tw v)) (v : ℕ) = tT D ^ w v := by
    simp [rstep, hv, dOracle, Function.update_apply]
  have hXn : rstep (dOracle D w ω) (rstep (dOracle D w ω) regs (RInstr.query (v : ℕ) (DQ.tw v)))
      (RInstr.query (n : ℕ) (DQ.tw v)) n = tT D ^ w v := by
    simp [rstep, dOracle, Function.update_apply]
  rw [hXv, hXn, ← pow_succ', Nat.sub_add_cancel hB, ← pow_mul, ← pow_add]
  simp only [eExp]
  rw [mul_comm (w v) (Bp n)]

/-- The block phase of `rpre`: for distinct blocks, register `u` holds the value of its own
block. -/
private theorem P1_pre_key {n D : ℕ} (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)) :
    ∀ (vs : List (Fin n)), vs.Nodup → ∀ (regs : ℕ → PRing D) (u : Fin n), u ∈ vs →
      rrunFrom (dOracle D w ω) regs (vs.flatMap fun v : Fin n =>
        [RInstr.query (v : ℕ) (DQ.tw v), RInstr.query n (DQ.tw v)] ++
          List.replicate (Bp n - 1) (RInstr.mul (v : ℕ) v n) ++
          [RInstr.query n (DQ.tr v), RInstr.mul (v : ℕ) v n]) (u : ℕ) =
        tT D ^ eExp n w ω u := by
  intro vs
  induction vs with
  | nil => intro _ _ u hu; simp at hu
  | cons v0 vs ih =>
    intro hnd regs u hu
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, rrunFrom_append]
    rcases List.mem_cons.1 hu with h | hu'
    · subst h
      have hframe : ∀ ins ∈ vs.flatMap (fun v : Fin n =>
          [RInstr.query (v : ℕ) (DQ.tw v), RInstr.query n (DQ.tw v)] ++
            List.replicate (Bp n - 1) (RInstr.mul (v : ℕ) v n) ++
            [RInstr.query n (DQ.tr v), RInstr.mul (v : ℕ) v n]), ins.dest ≠ (u : ℕ) := by
        intro ins hins hd
        obtain ⟨v', hv', hins'⟩ := List.mem_flatMap.1 hins
        have hreg := P1_block_regs v' ins hins' _ (dest_mem_regs ins)
        rw [hd] at hreg
        rcases hreg with h1 | h1
        · have : u = v' := Fin.ext h1
          exact hnd.1 (by rw [this]; exact hv')
        · have := u.isLt
          omega
      rw [rrunFrom_of_ne (dOracle D w ω) _ _ _ hframe]
      exact P1_block_run w ω _ regs
    · exact ih hnd.2 _ u hu'

/-! ## Statements -/

theorem rpre_run (n D : ℕ) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)) (v : Fin n) :
    rrun (dOracle D w ω) (rpre n) v = tT D ^ eExp n w ω v := by
  have := P1_pre_key (D := D) w ω (List.finRange n) (List.nodup_finRange n) (fun _ => 0) v
    (List.mem_finRange v)
  unfold rpre
  exact this

theorem rpre_regs (n : ℕ) : ∀ ins ∈ rpre n, ∀ i ∈ ins.regs, i ≤ n := by
  intro ins hins i hi
  unfold rpre at hins
  obtain ⟨v, -, hv⟩ := List.mem_flatMap.1 hins
  have := P1_block_regs v ins hv i hi
  have := v.isLt
  omega

theorem length_rpre (n : ℕ) : (rpre n).length = n * (Bp n + 3) := by
  have hB : 1 ≤ Bp n := by unfold Bp; omega
  have hb : ∀ v : Fin n, ([RInstr.query (v : ℕ) (DQ.tw v), RInstr.query n (DQ.tw v)] ++
      List.replicate (Bp n - 1) (RInstr.mul (v : ℕ) v n) ++
      [RInstr.query n (DQ.tr v), RInstr.mul (v : ℕ) v n] : List (RInstr (DQ n))).length
      = Bp n + 3 := by
    intro v
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    omega
  unfold rpre
  rw [List.length_flatMap]
  simp [List.length_finRange] <;> omega

variable {Q₁ Q₂ : Type}

/-! ## Helpers for the substitution -/

private theorem P1_sub_dest (off : ℕ) (σ : Q₁ → QRef) (ins : RInstr Q₁) :
    ∀ ins' ∈ (rsubstQI off σ ins : List (RInstr Q₂)), off ≤ ins'.dest := by
  intro ins' hins'
  cases ins with
  | zero d =>
    simp only [rsubstQI, List.mem_singleton] at hins'
    subst hins'
    simp [RInstr.dest]
  | one d =>
    simp only [rsubstQI, List.mem_singleton] at hins'
    subst hins'
    simp [RInstr.dest]
  | neg d i =>
    simp only [rsubstQI, List.mem_singleton] at hins'
    subst hins'
    simp [RInstr.dest]
  | add d i j =>
    simp only [rsubstQI, List.mem_singleton] at hins'
    subst hins'
    simp [RInstr.dest]
  | mul d i j =>
    simp only [rsubstQI, List.mem_singleton] at hins'
    subst hins'
    simp [RInstr.dest]
  | query d q =>
    rcases hq : σ q with _ | _ | u
    · simp only [rsubstQI, hq, List.mem_singleton] at hins'
      subst hins'
      simp [RInstr.dest]
    · simp only [rsubstQI, hq, List.mem_singleton] at hins'
      subst hins'
      simp [RInstr.dest]
    · simp only [rsubstQI, hq, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
        at hins'
      rcases hins' with h | h <;> subst h <;> simp [RInstr.dest]

private theorem P1_sub_regs (off M : ℕ) (σ : Q₁ → QRef)
    (hσ : ∀ q u, σ q = .reg u → u < off) (ins0 : RInstr Q₁) (hM : ∀ r ∈ ins0.regs, r < M) :
    ∀ ins ∈ (rsubstQI off σ ins0 : List (RInstr Q₂)), ∀ i ∈ ins.regs, i < off + M := by
  intro ins hins i hi
  cases ins0 with
  | zero d =>
    simp only [rsubstQI, List.mem_singleton] at hins
    subst hins
    simp [RInstr.regs] at hi
    have := hM d (by simp [RInstr.regs])
    omega
  | one d =>
    simp only [rsubstQI, List.mem_singleton] at hins
    subst hins
    simp [RInstr.regs] at hi
    have := hM d (by simp [RInstr.regs])
    omega
  | neg d a =>
    simp only [rsubstQI, List.mem_singleton] at hins
    subst hins
    simp [RInstr.regs] at hi
    have := hM d (by simp [RInstr.regs])
    have := hM a (by simp [RInstr.regs])
    omega
  | add d a b =>
    simp only [rsubstQI, List.mem_singleton] at hins
    subst hins
    simp [RInstr.regs] at hi
    have := hM d (by simp [RInstr.regs])
    have := hM a (by simp [RInstr.regs])
    have := hM b (by simp [RInstr.regs])
    omega
  | mul d a b =>
    simp only [rsubstQI, List.mem_singleton] at hins
    subst hins
    simp [RInstr.regs] at hi
    have := hM d (by simp [RInstr.regs])
    have := hM a (by simp [RInstr.regs])
    have := hM b (by simp [RInstr.regs])
    omega
  | query d q =>
    have hd := hM d (by simp [RInstr.regs])
    rcases hq : σ q with _ | _ | u
    · simp only [rsubstQI, hq, List.mem_singleton] at hins
      subst hins
      simp [RInstr.regs] at hi
      omega
    · simp only [rsubstQI, hq, List.mem_singleton] at hins
      subst hins
      simp [RInstr.regs] at hi
      omega
    · have hu := hσ q u hq
      simp only [rsubstQI, hq, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
        at hins
      rcases hins with h | h <;> subst h <;> simp [RInstr.regs] at hi <;> omega

private theorem P1_cost_sub (cm co off : ℕ) (σ : Q₁ → QRef) (ins : RInstr Q₁) :
    rBitCost cm co (rsubstQI off σ ins : List (RInstr Q₂)) ≤ 2 * rBitCost cm co [ins] := by
  cases ins with
  | zero d => simp [rsubstQI, rBitCost] <;> omega
  | one d => simp [rsubstQI, rBitCost] <;> omega
  | neg d i => simp [rsubstQI, rBitCost] <;> omega
  | add d i j => simp [rsubstQI, rBitCost] <;> omega
  | mul d i j => simp [rsubstQI, rBitCost] <;> omega
  | query d q =>
    rcases hq : σ q with _ | _ | u <;> simp [rsubstQI, hq, rBitCost] <;> omega

private theorem P1_sub_pre {R : Type} [CommRing R] (h : Q₂ → R) (off : ℕ) (σ : Q₁ → QRef)
    (ins : RInstr Q₁) (regs : ℕ → R) (j : ℕ) (hj : j < off) :
    rrunFrom h regs (rsubstQI off σ ins : List (RInstr Q₂)) j = regs j :=
  rrunFrom_of_ne h regs _ j (fun ins' hins' => by
    have := P1_sub_dest off σ ins ins' hins'
    omega)

private theorem P1_sub_step {R : Type} [CommRing R] (h : Q₂ → R) (off : ℕ) (σ : Q₁ → QRef)
    (S0 : ℕ → R) (hσ : ∀ q u, σ q = .reg u → u < off) (ins : RInstr Q₁) (regs regsP : ℕ → R)
    (hpre : ∀ j < off, regs j = S0 j) (hcomp : ∀ i, regs (i + off) = regsP i) (i : ℕ) :
    rrunFrom h regs (rsubstQI off σ ins : List (RInstr Q₂)) (i + off) =
      rstep (fun q => qrefVal S0 (σ q)) regsP ins i := by
  cases ins with
  | zero d =>
    simp [rsubstQI, rrunFrom_cons, rrunFrom_nil, rstep, Function.update_apply, hcomp]
  | one d =>
    simp [rsubstQI, rrunFrom_cons, rrunFrom_nil, rstep, Function.update_apply, hcomp]
  | neg d a =>
    simp [rsubstQI, rrunFrom_cons, rrunFrom_nil, rstep, Function.update_apply, hcomp]
  | add d a b =>
    simp [rsubstQI, rrunFrom_cons, rrunFrom_nil, rstep, Function.update_apply, hcomp]
  | mul d a b =>
    simp [rsubstQI, rrunFrom_cons, rrunFrom_nil, rstep, Function.update_apply, hcomp]
  | query d q =>
    rcases hq : σ q with _ | _ | u
    · simp [rsubstQI, hq, rrunFrom_cons, rrunFrom_nil, rstep, qrefVal, Function.update_apply,
        hcomp]
    · simp [rsubstQI, hq, rrunFrom_cons, rrunFrom_nil, rstep, qrefVal, Function.update_apply,
        hcomp]
    · have hu : regs u = S0 u := hpre u (hσ q u hq)
      have hne : u ≠ d + off := by have := hσ q u hq; omega
      simp [rsubstQI, hq, rrunFrom_cons, rrunFrom_nil, rstep, qrefVal, Function.update_apply,
        hcomp, hu, hne]

private theorem P1_sub_core {R : Type} [CommRing R] (h : Q₂ → R) (off : ℕ) (σ : Q₁ → QRef)
    (S0 : ℕ → R) (hσ : ∀ q u, σ q = .reg u → u < off) (P : List (RInstr Q₁)) :
    ∀ (regs regsP : ℕ → R), (∀ j < off, regs j = S0 j) → (∀ i, regs (i + off) = regsP i) →
      ∀ i, rrunFrom h regs (rsubstQ off σ P : List (RInstr Q₂)) (i + off) =
        rrunFrom (fun q => qrefVal S0 (σ q)) regsP P i := by
  induction P with
  | nil =>
    intro regs regsP _ hc i
    simp [rsubstQ, hc]
  | cons ins P ih =>
    intro regs regsP hpre hcomp i
    have e : (rsubstQ off σ (ins :: P) : List (RInstr Q₂)) =
        rsubstQI off σ ins ++ rsubstQ off σ P := by
      simp [rsubstQ]
    have hpre' : ∀ j < off, rrunFrom h regs (rsubstQI off σ ins : List (RInstr Q₂)) j = S0 j :=
      fun j hj => by
        rw [P1_sub_pre h off σ ins regs j hj]
        exact hpre j hj
    rw [e, rrunFrom_append, ih _ _ hpre' (P1_sub_step h off σ S0 hσ ins regs regsP hpre hcomp),
      rrunFrom_cons]

/-! ## Statements (substitution) -/

theorem rsubstQ_run {R : Type} [CommRing R] (h : Q₂ → R) (P0 : List (RInstr Q₂)) (off : ℕ)
    (σ : Q₁ → QRef) (P : List (RInstr Q₁)) (hP0 : ∀ ins ∈ P0, ∀ j ∈ ins.regs, j < off)
    (hσ : ∀ q u, σ q = .reg u → u < off) (i : ℕ) :
    rrun h (P0 ++ rsubstQ off σ P) (i + off) =
      rrun (fun q => qrefVal (rrun h P0) (σ q)) P i := by
  have hz : ∀ k, off ≤ k → rrunFrom h (fun _ => (0 : R)) P0 k = 0 := by
    intro k hk
    rw [rrunFrom_of_ne h _ P0 k]
    intro ins hins hd
    have := hP0 ins hins ins.dest (dest_mem_regs ins)
    omega
  show rrunFrom h (fun _ => 0) (P0 ++ rsubstQ off σ P) (i + off) =
    rrunFrom (fun q => qrefVal (rrun h P0) (σ q)) (fun _ => 0) P i
  rw [rrunFrom_append]
  exact P1_sub_core h off σ (rrun h P0) hσ P (rrunFrom h (fun _ => 0) P0) (fun _ => 0)
    (fun j _ => rfl) (fun i' => hz (i' + off) (by omega)) i

theorem rsubstQ_regs (off : ℕ) (σ : Q₁ → QRef) (P : List (RInstr Q₁))
    (hσ : ∀ q u, σ q = .reg u → u < off) :
    ∀ ins ∈ (rsubstQ off σ P : List (RInstr Q₂)), ∀ i ∈ ins.regs, i < off + rNumRegs P := by
  intro ins hins i hi
  unfold rsubstQ at hins
  obtain ⟨ins0, hins0, hins1⟩ := List.mem_flatMap.1 hins
  exact P1_sub_regs off (rNumRegs P) σ hσ ins0 (fun r hr => P1_lt_rNumRegs P ins0 hins0 r hr)
    ins hins1 i hi

theorem rsubstQ_cost (cm co off : ℕ) (σ : Q₁ → QRef) (P : List (RInstr Q₁)) :
    rBitCost cm co (rsubstQ off σ P : List (RInstr Q₂)) ≤ 2 * rBitCost cm co P := by
  induction P with
  | nil => simp [rsubstQ, rBitCost]
  | cons ins P ih =>
    have e1 : (rsubstQ off σ (ins :: P) : List (RInstr Q₂)) =
        rsubstQI off σ ins ++ rsubstQ off σ P := by
      simp [rsubstQ]
    have e2 : rBitCost cm co (ins :: P) = rBitCost cm co [ins] + rBitCost cm co P := by
      simp [rBitCost]
    have e3 : rBitCost cm co (rsubstQI off σ ins ++ rsubstQ off σ P : List (RInstr Q₂)) =
        rBitCost cm co (rsubstQI off σ ins : List (RInstr Q₂)) +
          rBitCost cm co (rsubstQ off σ P : List (RInstr Q₂)) := by
      simp [rBitCost, List.map_append, List.sum_append]
    have h1 := P1_cost_sub (Q₂ := Q₂) cm co off σ ins
    rw [e1, e3, e2]
    omega

theorem length_rsubstQ_le (off : ℕ) (σ : Q₁ → QRef) (P : List (RInstr Q₁)) :
    (rsubstQ off σ P : List (RInstr Q₂)).length ≤ 2 * P.length := by
  induction P with
  | nil => simp [rsubstQ]
  | cons ins P ih =>
    have e1 : (rsubstQ off σ (ins :: P) : List (RInstr Q₂)) =
        rsubstQI off σ ins ++ rsubstQ off σ P := by
      simp [rsubstQ]
    have h1 : (rsubstQI off σ ins : List (RInstr Q₂)).length ≤ 2 := by
      cases ins with
      | zero d => simp [rsubstQI]
      | one d => simp [rsubstQI]
      | neg d i => simp [rsubstQI]
      | add d i j => simp [rsubstQI]
      | mul d i j => simp [rsubstQI]
      | query d q => rcases hq : σ q with _ | _ | u <;> simp [rsubstQI, hq]
    rw [e1, List.length_append]
    simp only [List.length_cons]
    omega

end

end RingCSP.Space2
