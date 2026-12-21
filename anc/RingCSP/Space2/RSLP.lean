module

public import RingCSP.Space2.RDefs
public import RingCSP.Space.RRun
public import RingCSP.Space.RConst

@[expose] public section

namespace RingCSP.Space2

open RingCSPSpecGroup2 RingCSPSpecSpace RingCSPSpecSpace2 RingCSP.Space RingCSP.WR

variable {Q : Type} {ι : Type}

/-- A correct program at base `0` computes its value in register `0` from zero registers. -/
theorem RCorrectAt.rrun {P : RP Q} {C : (R : Type) → [CommRing R] → Prop} {v : OVal Q}
    (hP : RCorrectAt P C v) (R : Type) [CommRing R] (hC : C R) (h : Q → R) :
    rrun h (P 0) 0 = v R h := by
  exact hP 0 R hC h (fun _ => 0)

/-- A program at base `r` leaves the registers below `r` unchanged. -/
theorem RRegsIn.rrunFrom_lt {P : RP Q} {k : ℕ} (hP : RRegsIn P k) (R : Type) [CommRing R]
    (h : Q → R) (regs : ℕ → R) (r i : ℕ) (hi : i < r) : rrunFrom h regs (P r) i = regs i := by
  apply rrunFrom_of_ne h regs (P r) i
  intro ins hins hdest
  have hmem := hP r ins hins _ (dest_mem_regs ins)
  omega

theorem RRegsIn.mono {P : RP Q} {k k' : ℕ} (hP : RRegsIn P k) (hk : k ≤ k') : RRegsIn P k' := by
  intro r ins hins i hi
  have h := hP r ins hins i hi
  exact ⟨h.1, lt_of_lt_of_le h.2 (by omega)⟩

/-- Private: the sum loop. After the prefix `l`, register `r` holds `regs r` plus the sum. -/
private theorem R1_sum_run (P : ι → RP Q) (C : (R : Type) → [CommRing R] → Prop)
    (v : ι → OVal Q) (k : ℕ) (R : Type) [CommRing R] (hC : C R) (h : Q → R) (r : ℕ)
    (l : List ι) (hP : ∀ i ∈ l, RCorrectAt (P i) C (v i)) (hR : ∀ i ∈ l, RRegsIn (P i) k)
    (regs : ℕ → R) :
    rrunFrom h regs (l.flatMap fun i => P i (r + 1) ++ [RInstr.add r r (r + 1)]) r
      = regs r + (l.map fun i => v i R h).sum := by
  induction l generalizing regs with
  | nil => simp
  | cons a l ih =>
    have hA := hP a (by simp)
    have hRA := hR a (by simp)
    have hframe : rrunFrom h regs (P a (r + 1)) r = regs r :=
      hRA.rrunFrom_lt R h regs (r + 1) r (by omega)
    have hval : rrunFrom h regs (P a (r + 1)) (r + 1) = v a R h := hA (r + 1) R hC h regs
    have hstep : rrunFrom h regs (P a (r + 1) ++ [RInstr.add r r (r + 1)]) r
        = regs r + v a R h := by
      rw [rrunFrom_append, rrunFrom_cons, rrunFrom_nil]
      simp only [rstep, Function.update_self, hframe, hval]
    simp only [List.flatMap_cons]
    rw [rrunFrom_append, ih (fun i hi => hP i (List.mem_cons_of_mem _ hi))
      (fun i hi => hR i (List.mem_cons_of_mem _ hi)), hstep]
    simp only [List.map_cons, List.sum_cons]
    ring

/-- Private: the product loop. After the prefix `l`, register `r` holds `regs r` times the product. -/
private theorem R1_prod_run (P : ι → RP Q) (C : (R : Type) → [CommRing R] → Prop)
    (v : ι → OVal Q) (k : ℕ) (R : Type) [CommRing R] (hC : C R) (h : Q → R) (r : ℕ)
    (l : List ι) (hP : ∀ i ∈ l, RCorrectAt (P i) C (v i)) (hR : ∀ i ∈ l, RRegsIn (P i) k)
    (regs : ℕ → R) :
    rrunFrom h regs (l.flatMap fun i => P i (r + 1) ++ [RInstr.mul r r (r + 1)]) r
      = regs r * (l.map fun i => v i R h).prod := by
  induction l generalizing regs with
  | nil => simp
  | cons a l ih =>
    have hA := hP a (by simp)
    have hRA := hR a (by simp)
    have hframe : rrunFrom h regs (P a (r + 1)) r = regs r :=
      hRA.rrunFrom_lt R h regs (r + 1) r (by omega)
    have hval : rrunFrom h regs (P a (r + 1)) (r + 1) = v a R h := hA (r + 1) R hC h regs
    have hstep : rrunFrom h regs (P a (r + 1) ++ [RInstr.mul r r (r + 1)]) r
        = regs r * v a R h := by
      rw [rrunFrom_append, rrunFrom_cons, rrunFrom_nil]
      simp only [rstep, Function.update_self, hframe, hval]
    simp only [List.flatMap_cons]
    rw [rrunFrom_append, ih (fun i hi => hP i (List.mem_cons_of_mem _ hi))
      (fun i hi => hR i (List.mem_cons_of_mem _ hi)), hstep]
    simp only [List.map_cons, List.prod_cons]
    ring

theorem rsumL_correct (P : ι → RP Q) (l : List ι) (C : (R : Type) → [CommRing R] → Prop)
    (v : ι → OVal Q) (k : ℕ) (hP : ∀ i ∈ l, RCorrectAt (P i) C (v i))
    (hR : ∀ i ∈ l, RRegsIn (P i) k) :
    RCorrectAt (rsumL P l) C (fun R _ h => (l.map fun i => v i R h).sum) := by
  intro r R _ hC h regs
  show rrunFrom h regs
    (RInstr.zero r :: l.flatMap fun i => P i (r + 1) ++ [RInstr.add r r (r + 1)]) r = _
  rw [rrunFrom_cons, R1_sum_run P C v k R hC h r l hP hR (rstep h regs (RInstr.zero r))]
  simp [rstep]

theorem rprodL_correct (P : ι → RP Q) (l : List ι) (C : (R : Type) → [CommRing R] → Prop)
    (v : ι → OVal Q) (k : ℕ) (hP : ∀ i ∈ l, RCorrectAt (P i) C (v i))
    (hR : ∀ i ∈ l, RRegsIn (P i) k) :
    RCorrectAt (rprodL P l) C (fun R _ h => (l.map fun i => v i R h).prod) := by
  intro r R _ hC h regs
  show rrunFrom h regs
    (RInstr.one r :: l.flatMap fun i => P i (r + 1) ++ [RInstr.mul r r (r + 1)]) r = _
  rw [rrunFrom_cons, R1_prod_run P C v k R hC h r l hP hR (rstep h regs (RInstr.one r))]
  simp [rstep]

theorem rmulP_correct (P P' : RP Q) (C : (R : Type) → [CommRing R] → Prop) (v v' : OVal Q)
    (k : ℕ) (hP : RCorrectAt P C v) (hP' : RCorrectAt P' C v') (hR' : RRegsIn P' k) :
    RCorrectAt (rmulP P P') C (fun R _ h => v R h * v' R h) := by
  intro r R _ hC h regs
  show rrunFrom h regs (P r ++ P' (r + 1) ++ [RInstr.mul r r (r + 1)]) r = _
  rw [rrunFrom_append, rrunFrom_append, rrunFrom_cons, rrunFrom_nil]
  have h1 : rrunFrom h regs (P r) r = v R h := hP r R hC h regs
  have h2 : rrunFrom h (rrunFrom h regs (P r)) (P' (r + 1)) r = v R h := by
    rw [hR'.rrunFrom_lt R h _ (r + 1) r (by omega), h1]
  have h3 : rrunFrom h (rrunFrom h regs (P r)) (P' (r + 1)) (r + 1) = v' R h :=
    hP' (r + 1) R hC h _
  simp only [rstep, Function.update_self]
  rw [h2, h3]

theorem rconstP_correct (z : ℤ) (C : (R : Type) → [CommRing R] → Prop) :
    RCorrectAt (rconstP (Q := Q) z) C (fun R _ _ => (z : R)) := by
  intro r R _ hC h regs
  exact rConst_run h regs z r

theorem rWE_correct (e : WE Q) (C : (R : Type) → [CommRing R] → Prop) :
    RCorrectAt (rWE e) C (fun R _ h => e.ev h) := by
  intro r _ _ _ h regs
  cases e <;> simp [rWE, WE.ev, rrunFrom_cons, rstep]

theorem rsumL_regs (P : ι → RP Q) (l : List ι) (k : ℕ) (hR : ∀ i ∈ l, RRegsIn (P i) k)
    (hk : 1 ≤ k) : RRegsIn (rsumL P l) (k + 1) := by
  intro r ins hins i hi
  simp only [rsumL, List.mem_cons, List.mem_flatMap, List.mem_append, List.not_mem_nil, or_false] at hins
  rcases hins with rfl | ⟨j, hj, hins | rfl⟩
  · simp [RInstr.regs] at hi; omega
  · have := hR j hj (r + 1) ins hins i hi; omega
  · simp [RInstr.regs] at hi; omega

theorem rprodL_regs (P : ι → RP Q) (l : List ι) (k : ℕ) (hR : ∀ i ∈ l, RRegsIn (P i) k)
    (hk : 1 ≤ k) : RRegsIn (rprodL P l) (k + 1) := by
  intro r ins hins i hi
  simp only [rprodL, List.mem_cons, List.mem_flatMap, List.mem_append, List.not_mem_nil, or_false] at hins
  rcases hins with rfl | ⟨j, hj, hins | rfl⟩
  · simp [RInstr.regs] at hi; omega
  · have := hR j hj (r + 1) ins hins i hi; omega
  · simp [RInstr.regs] at hi; omega

theorem rmulP_regs (P P' : RP Q) (k k' : ℕ) (hR : RRegsIn P k) (hR' : RRegsIn P' k')
    (hk' : 1 ≤ k') : RRegsIn (rmulP P P') (max k (k' + 1)) := by
  intro r ins hins i hi
  simp only [rmulP, List.mem_append, List.mem_singleton] at hins
  rcases hins with (hins | hins) | rfl
  · have := hR r ins hins i hi; omega
  · have := hR' (r + 1) ins hins i hi; omega
  · simp [RInstr.regs] at hi; omega

theorem rconstP_regs (z : ℤ) : RRegsIn (rconstP (Q := Q) z) 2 := by
  intro r ins hins i hi
  have hins' : ins ∈ rConst (Q := Q) z r := hins
  have h := rConst_regs z r ins hins' i hi
  omega

theorem rWE_regs (e : WE Q) : RRegsIn (rWE e) 1 := by
  intro r ins hins i hi
  cases e <;> simp only [rWE, List.mem_singleton] at hins <;> subst hins <;>
    simp [RInstr.regs] at hi <;> omega

theorem length_rsumL (P : ι → RP Q) (l : List ι) (r : ℕ) :
    (rsumL P l r).length = 1 + (l.map fun i => (P i (r + 1)).length + 1).sum := by
  simp [rsumL, List.length_flatMap, List.length_append]
  omega

theorem length_rprodL (P : ι → RP Q) (l : List ι) (r : ℕ) :
    (rprodL P l r).length = 1 + (l.map fun i => (P i (r + 1)).length + 1).sum := by
  simp [rprodL, List.length_flatMap, List.length_append]
  omega

theorem length_rmulP (P P' : RP Q) (r : ℕ) :
    (rmulP P P' r).length = (P r).length + (P' (r + 1)).length + 1 := by
  simp only [rmulP, List.length_append, List.length_singleton]

/-- The length of a constant: as `oInt` (`length_oInt_le`) up to a factor. -/
theorem length_rconstP_le (z : ℤ) (B r : ℕ) (hz : |z| ≤ 2 ^ B) :
    (rconstP (Q := Q) z r).length ≤ 6 * B + 12 := by
  have h1 : z.natAbs ≤ 2 ^ B := by
    have h : ((z.natAbs : ℕ) : ℤ) ≤ ((2 ^ B : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]; push_cast; exact hz
    exact_mod_cast h
  have hp : 0 < 2 ^ B := by positivity
  have h2 : Nat.size z.natAbs ≤ B + 1 := by
    rw [Nat.size_le]
    have : 2 ^ B < 2 ^ (B + 1) := by rw [pow_succ]; omega
    omega
  have h3 := rConst_length_le (Q := Q) (O := Q) z r
  have h4 := RingCSP.Unif.emitConst_length_le (O := Q) z 0
  show (rConst (Q := Q) z r).length ≤ _
  omega

theorem length_rWE (e : WE Q) (r : ℕ) : (rWE e r).length = 1 := by
  cases e <;> simp [rWE]

end RingCSP.Space2
