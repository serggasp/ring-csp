module

public import RingCSP.SpaceLogW3.W3Defs
public import RingCSP.SpaceLogW.RHom

@[expose] public section

namespace RingCSP.SpaceLogW3

open RingCSPSpec RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpaceLogW

/-! ### Private helpers -/

/-- One block of `progSum` with the bound `N` (`N = rmax Ps` in `progSum`). -/
private def ProgSum_blk {Q : Type} (N : ℕ) (P : List (RInstr Q)) : List (RInstr Q) :=
  (List.range N).map RInstr.zero ++ P ++ [RInstr.add N N 0]

private theorem ProgSum_eq {Q : Type} (Ps : List (List (RInstr Q))) :
    progSum Ps = (Ps.flatMap (ProgSum_blk (rmax Ps))) ++ [RInstr.add 0 (rmax Ps) (rmax Ps + 1)] :=
  rfl

private theorem ProgSum_base_le (L : List ℕ) (b : ℕ) : b ≤ L.foldr max b := by
  induction L with
  | nil => exact le_rfl
  | cons a L ih => rw [List.foldr_cons]; exact le_trans ih (le_max_right _ _)

private theorem ProgSum_le_foldr {L : List ℕ} {b c : ℕ} (hb : b ≤ c) (h : ∀ x ∈ L, x ≤ c) :
    L.foldr max b ≤ c := by
  induction L with
  | nil => exact hb
  | cons a L ih =>
    rw [List.foldr_cons]
    exact max_le (h a (by simp)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem ProgSum_le_foldr_of_mem {L : List ℕ} {b x : ℕ} (hx : x ∈ L) :
    x ≤ L.foldr max b := by
  induction L with
  | nil => simp at hx
  | cons a L ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih hx) (le_max_right _ _)

private theorem ProgSum_le_rmax {Q : Type} (Ps : List (List (RInstr Q))) (P : List (RInstr Q))
    (hP : P ∈ Ps) : rNumRegs P ≤ rmax Ps := by
  unfold rmax
  exact ProgSum_le_foldr_of_mem (List.mem_map.2 ⟨P, hP, rfl⟩)

private theorem ProgSum_regs_lt {Q : Type} (P : List (RInstr Q)) {ins : RInstr Q}
    (hins : ins ∈ P) {i : ℕ} (hi : i ∈ ins.regs) : i < rNumRegs P := by
  have h1 : i + 1 ∈ (P.flatMap RInstr.regs).map (· + 1) :=
    List.mem_map.2 ⟨i, List.mem_flatMap.2 ⟨ins, hins, hi⟩, rfl⟩
  have h2 := ProgSum_le_foldr_of_mem (b := 0) h1
  unfold rNumRegs
  omega

private theorem ProgSum_regs_bound {Q : Type} (Ps : List (List (RInstr Q))) (ins : RInstr Q)
    (hins : ins ∈ progSum Ps) (i : ℕ) (hi : i ∈ ins.regs) : i ≤ rmax Ps + 1 := by
  rw [ProgSum_eq, List.mem_append] at hins
  rcases hins with h | h
  · obtain ⟨P, hP, h⟩ := List.mem_flatMap.1 h
    unfold ProgSum_blk at h
    rw [List.mem_append, List.mem_append] at h
    rcases h with (h | h) | h
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
      have hj' := List.mem_range.1 hj
      simp [RInstr.regs] at hi
      omega
    · have h1 := ProgSum_regs_lt P h hi
      have h2 := ProgSum_le_rmax Ps P hP
      omega
    · simp only [List.mem_singleton] at h
      subst h
      simp [RInstr.regs] at hi
      omega
  · simp only [List.mem_singleton] at h
    subst h
    simp [RInstr.regs] at hi
    omega

private theorem ProgSum_rmax_pos {Q : Type} (Ps : List (List (RInstr Q))) : 1 ≤ rmax Ps := by
  unfold rmax
  exact ProgSum_base_le _ 1

/-- One step agrees on the registers below `N` when the registers read by it are below `N`. -/
private theorem ProgSum_step_agree {Q K : Type} [CommRing K] (env : Q → K) (N : ℕ)
    (ins : RInstr Q) (hins : ∀ i ∈ ins.regs, i < N) (regs regs' : ℕ → K)
    (hag : ∀ j < N, regs j = regs' j) : ∀ j < N, rstep env regs ins j = rstep env regs' ins j := by
  intro j hj
  cases ins with
  | zero d =>
    simp only [rstep, Function.update_apply]
    split_ifs <;> first | rfl | exact hag j hj
  | one d =>
    simp only [rstep, Function.update_apply]
    split_ifs <;> first | rfl | exact hag j hj
  | neg d i =>
    have hi := hins i (by simp [RInstr.regs])
    simp only [rstep, Function.update_apply]
    split_ifs <;> first | rw [hag i hi] | exact hag j hj
  | add d i k =>
    have hi := hins i (by simp [RInstr.regs])
    have hk := hins k (by simp [RInstr.regs])
    simp only [rstep, Function.update_apply]
    split_ifs <;> first | rw [hag i hi, hag k hk] | exact hag j hj
  | mul d i k =>
    have hi := hins i (by simp [RInstr.regs])
    have hk := hins k (by simp [RInstr.regs])
    simp only [rstep, Function.update_apply]
    split_ifs <;> first | rw [hag i hi, hag k hk] | exact hag j hj
  | query d q =>
    simp only [rstep, Function.update_apply]
    split_ifs <;> first | rfl | exact hag j hj

private theorem ProgSum_foldl_agree {Q K : Type} [CommRing K] (env : Q → K) (N : ℕ) :
    ∀ (P : List (RInstr Q)), (∀ ins ∈ P, ∀ i ∈ ins.regs, i < N) →
      ∀ (regs regs' : ℕ → K), (∀ j < N, regs j = regs' j) →
        ∀ j < N, P.foldl (rstep env) regs j = P.foldl (rstep env) regs' j := by
  intro P
  induction P with
  | nil => intro _ regs regs' hag j hj; exact hag j hj
  | cons ins P ih =>
    intro hP regs regs' hag j hj
    rw [List.foldl_cons, List.foldl_cons]
    exact ih (fun ins' h => hP ins' (List.mem_cons_of_mem _ h)) _ _
      (ProgSum_step_agree env N ins (hP ins (by simp)) regs regs' hag) j hj

private theorem ProgSum_step_untouched {Q K : Type} [CommRing K] (env : Q → K) (N : ℕ)
    (ins : RInstr Q) (hins : ∀ i ∈ ins.regs, i < N) (regs : ℕ → K) (j : ℕ) (hj : N ≤ j) :
    rstep env regs ins j = regs j := by
  have hne : ∀ i ∈ ins.regs, j ≠ i := fun i hi => by
    have := hins i hi
    omega
  cases ins with
  | zero d => exact Function.update_of_ne (hne d (by simp [RInstr.regs])) _ _
  | one d => exact Function.update_of_ne (hne d (by simp [RInstr.regs])) _ _
  | neg d i => exact Function.update_of_ne (hne d (by simp [RInstr.regs])) _ _
  | add d i k => exact Function.update_of_ne (hne d (by simp [RInstr.regs])) _ _
  | mul d i k => exact Function.update_of_ne (hne d (by simp [RInstr.regs])) _ _
  | query d q => exact Function.update_of_ne (hne d (by simp [RInstr.regs])) _ _

private theorem ProgSum_foldl_untouched {Q K : Type} [CommRing K] (env : Q → K) (N : ℕ) :
    ∀ (P : List (RInstr Q)), (∀ ins ∈ P, ∀ i ∈ ins.regs, i < N) →
      ∀ (regs : ℕ → K) (j : ℕ), N ≤ j → P.foldl (rstep env) regs j = regs j := by
  intro P
  induction P with
  | nil => intro _ regs j _; rfl
  | cons ins P ih =>
    intro hP regs j hj
    rw [List.foldl_cons, ih (fun ins' h => hP ins' (List.mem_cons_of_mem _ h)) _ j hj,
      ProgSum_step_untouched env N ins (hP ins (by simp)) regs j hj]

private theorem ProgSum_zeros {Q K : Type} [CommRing K] (env : Q → K) (n : ℕ) (s : ℕ → K) :
    ((List.range n).map (RInstr.zero (Q := Q))).foldl (rstep env) s =
      fun j => if j < n then 0 else s j := by
  induction n with
  | zero => funext j; simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.foldl_append, ih]
    funext j
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, rstep,
      Function.update_apply]
    by_cases h : j = n
    · subst h; simp
    · simp only [h, ite_false]
      by_cases hl : j < n
      · simp [hl, show j < n + 1 by omega]
      · simp [hl, show ¬ j < n + 1 by omega]

private theorem ProgSum_block_aux {Q K : Type} [CommRing K] (env : Q → K) (N : ℕ) (hN : 1 ≤ N)
    (P : List (RInstr Q)) (hP : ∀ ins ∈ P, ∀ i ∈ ins.regs, i < N) (g s : ℕ → K)
    (hg0 : ∀ j < N, g j = 0) (hgs : ∀ j, N ≤ j → g j = s j) :
    rstep env (P.foldl (rstep env) g) (RInstr.add N N 0) N = s N + rrun env P 0 ∧
      rstep env (P.foldl (rstep env) g) (RInstr.add N N 0) (N + 1) = s (N + 1) := by
  have hw : ∀ j, N ≤ j → P.foldl (rstep env) g j = s j := fun j hj => by
    rw [ProgSum_foldl_untouched env N P hP g j hj, hgs j hj]
  have h0 : P.foldl (rstep env) g 0 = rrun env P 0 :=
    ProgSum_foldl_agree env N P hP g (fun _ => 0) (fun j hj => hg0 j hj) 0 (by omega)
  have e : ∀ x : ℕ → K, rstep env x (RInstr.add N N 0) = Function.update x N (x N + x 0) :=
    fun x => rfl
  rw [e]
  constructor
  · rw [Function.update_self, hw N le_rfl, h0]
  · rw [Function.update_of_ne (show N + 1 ≠ N by omega), hw (N + 1) (by omega)]

private theorem ProgSum_block {Q K : Type} [CommRing K] (env : Q → K) (N : ℕ) (hN : 1 ≤ N)
    (P : List (RInstr Q)) (hP : rNumRegs P ≤ N) (s : ℕ → K) :
    (ProgSum_blk N P).foldl (rstep env) s N = s N + rrun env P 0 ∧
      (ProgSum_blk N P).foldl (rstep env) s (N + 1) = s (N + 1) := by
  have hP' : ∀ ins ∈ P, ∀ i ∈ ins.regs, i < N := fun ins h i hi =>
    lt_of_lt_of_le (ProgSum_regs_lt P h hi) hP
  unfold ProgSum_blk
  rw [List.foldl_append, List.foldl_append, ProgSum_zeros, List.foldl_cons, List.foldl_nil]
  exact ProgSum_block_aux env N hN P hP' _ s (fun j hj => by simp [hj])
    (fun j hj => by simp [not_lt.2 hj])

private theorem ProgSum_blocks {Q K : Type} [CommRing K] (env : Q → K) (N : ℕ) (hN : 1 ≤ N)
    (Ps : List (List (RInstr Q))) :
    (∀ P ∈ Ps, rNumRegs P ≤ N) → ∀ s : ℕ → K,
      (Ps.flatMap (ProgSum_blk N)).foldl (rstep env) s N =
          s N + (Ps.map fun P => rrun env P 0).sum ∧
        (Ps.flatMap (ProgSum_blk N)).foldl (rstep env) s (N + 1) = s (N + 1) := by
  induction Ps with
  | nil => intro _ s; simp
  | cons P Ps ih =>
    intro hPs s
    obtain ⟨h1, h2⟩ := ProgSum_block env N hN P (hPs P (by simp)) s
    obtain ⟨h3, h4⟩ := ih (fun Q' h => hPs Q' (List.mem_cons_of_mem _ h))
      (List.foldl (rstep env) s (ProgSum_blk N P))
    rw [List.flatMap_cons, List.foldl_append]
    refine ⟨?_, ?_⟩
    · rw [h3, h1]
      simp only [List.map_cons, List.sum_cons]
      ring
    · rw [h4, h2]

private theorem ProgSum_bc_append {Q : Type} (cm co : ℕ) (P P' : List (RInstr Q)) :
    rBitCost cm co (P ++ P') = rBitCost cm co P + rBitCost cm co P' := by
  unfold rBitCost
  rw [List.map_append, List.sum_append]

private theorem ProgSum_bc_zeros {Q : Type} (cm co N : ℕ) :
    rBitCost cm co ((List.range N).map (RInstr.zero (Q := Q))) = N * co := by
  induction N with
  | zero => simp [rBitCost]
  | succ n ih =>
    rw [List.range_succ, List.map_append, ProgSum_bc_append, ih]
    simp [rBitCost]
    ring

private theorem ProgSum_bc_blk {Q : Type} (cm co N : ℕ) (P : List (RInstr Q)) :
    rBitCost cm co (ProgSum_blk N P) = rBitCost cm co P + (N + 1) * co := by
  unfold ProgSum_blk
  rw [ProgSum_bc_append, ProgSum_bc_append, ProgSum_bc_zeros]
  simp [rBitCost]
  ring

private theorem ProgSum_bc_blocks {Q : Type} (cm co N : ℕ) (Ps : List (List (RInstr Q))) :
    rBitCost cm co (Ps.flatMap (ProgSum_blk N)) =
      (Ps.map (rBitCost cm co)).sum + Ps.length * ((N + 1) * co) := by
  induction Ps with
  | nil => simp [rBitCost]
  | cons P Ps ih =>
    rw [List.flatMap_cons, ProgSum_bc_append, ProgSum_bc_blk, ih]
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    ring

/-- Register `0` of the sum program is the sum of the registers `0` of the programs. -/
theorem rrun_progSum {Q R : Type} [CommRing R] (env : Q → R) (Ps : List (List (RInstr Q))) :
    rrun env (progSum Ps) 0 = (Ps.map fun P => rrun env P 0).sum := by
  have hN : 1 ≤ rmax Ps := ProgSum_rmax_pos Ps
  have hL : rrun env (progSum Ps) 0 = ((progSum Ps).foldl (rstep env) (fun _ => (0 : R))) 0 :=
    rfl
  rw [hL, ProgSum_eq, List.foldl_append, List.foldl_cons, List.foldl_nil]
  obtain ⟨h1, h2⟩ := ProgSum_blocks env (rmax Ps) hN Ps (fun P hP => ProgSum_le_rmax Ps P hP)
    (fun _ => 0)
  have e : ∀ x : ℕ → R, rstep env x (RInstr.add 0 (rmax Ps) (rmax Ps + 1)) 0 =
      x (rmax Ps) + x (rmax Ps + 1) := fun x => by simp [rstep]
  rw [e, h1, h2]
  simp

/-- The cost of the sum program. -/
theorem gCost_progSum {Q : Type} (ν β : ℕ) (Ps : List (List (RInstr Q))) :
    gCost ν β (progSum Ps) ≤
      (Ps.map (gCost ν β)).sum + (Ps.length + 1) * (rmax Ps + 1) * (gBits ν β + 1) := by
  have hc : (gCost ν β : List (RInstr Q) → ℕ) =
      rBitCost ((gBits ν β + 1) ^ 2) (gBits ν β + 1) := rfl
  have hf : rBitCost (Q := Q) ((gBits ν β + 1) ^ 2) (gBits ν β + 1)
      [RInstr.add 0 (rmax Ps) (rmax Ps + 1)] = gBits ν β + 1 := by
    simp [rBitCost]
  rw [hc, ProgSum_eq, ProgSum_bc_append, ProgSum_bc_blocks, hf]
  have h1 : (Ps.length + 1) * (rmax Ps + 1) * (gBits ν β + 1) =
      Ps.length * ((rmax Ps + 1) * (gBits ν β + 1)) + (rmax Ps + 1) * (gBits ν β + 1) := by
    ring
  have h2 : gBits ν β + 1 ≤ (rmax Ps + 1) * (gBits ν β + 1) := by nlinarith
  omega

/-- The registers of the sum program. -/
theorem rNumRegs_progSum {Q : Type} (Ps : List (List (RInstr Q))) :
    rNumRegs (progSum Ps) ≤ rmax Ps + 2 := by
  unfold rNumRegs
  refine ProgSum_le_foldr (Nat.zero_le _) ?_
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  show i + 1 ≤ rmax Ps + 2
  obtain ⟨ins, hins, hi2⟩ := List.mem_flatMap.1 hi
  have := ProgSum_regs_bound Ps ins hins i hi2
  omega

/-- `rmax` is at most `1` plus the largest number of registers. -/
theorem rmax_le {Q : Type} (Ps : List (List (RInstr Q))) (B : ℕ) (hB : ∀ P ∈ Ps, rNumRegs P ≤ B) :
    rmax Ps ≤ B + 1 := by
  unfold rmax
  refine ProgSum_le_foldr (by omega) ?_
  intro x hx
  obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hx
  have := hB P hP
  omega

end RingCSP.SpaceLogW3
