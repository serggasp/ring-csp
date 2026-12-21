module

public import RingCSP.TM.T03aMoves
public import RingCSP.TM.T04aBlock

@[expose] public section

namespace RingCSP.TM

open Cslib.Turing (BiTape StackTape)
open Algolean.Algorithms TMQuery

variable {tm : Turing.FinTM2} [∀ k, Fintype (tm.Γ k)]

theorem BlockCode.length_flatMap_tr (code : BlockCode tm) (u : List code.A) :
    (u.flatMap code.tr).length = (u.flatMap code.blk).length := by
  simp [List.length_flatMap, code.blk_length, code.tr_length]

/-- The conversion loop over all blocks of `u` (starting at index `pre.length`, followed by
blanks): `3n` moves, `n = (u.flatMap code.blk).length`. -/
theorem initLoop_reaches (code : BlockCode tm) (pre : List (Option (Sym tm))) (u : List code.A)
    (s : St tm) (htape : s.config.BiTape = tapeAt (pre ++ (u.flatMap code.blk).map some) pre.length) :
    Reaches tm (whileLoop (.not (symIs tm none)) (readBlock tm code code.b [])) s
      (· = s.config.state)
      (tapeAt (pre ++ (u.flatMap code.tr).map (fun y => some (.cell (inCell tm y))))
        (pre.length + (u.flatMap code.blk).length))
      (s.headPos + (u.flatMap code.blk).length) (3 * (u.flatMap code.blk).length) := by
  have hnot : ∀ (cfg : (labelTM tm).Cfg),
      (TMCondition.not (symIs tm none)).eval cfg = !decide (cfg.BiTape.head = none) := by
    intro cfg
    rw [eval_not]
    congr 1
  by_cases hb : code.b = 0
  · have hI : u.flatMap code.blk = [] := by
      simp only [List.flatMap_eq_nil_iff]
      intro a _
      exact List.eq_nil_of_length_eq_zero ((code.blk_length a).trans hb)
    have hT : u.flatMap code.tr = [] := by
      simp only [List.flatMap_eq_nil_iff]
      intro a _
      exact List.eq_nil_of_length_eq_zero ((code.tr_length a).trans hb)
    rw [hI] at htape ⊢
    rw [hT]
    simp only [List.map_nil, List.append_nil, List.length_nil, add_zero, mul_zero, Nat.cast_zero] at htape ⊢
    rw [← htape]
    refine Reaches.while_false ?_
    rw [hnot, htape]
    simp
  · induction u generalizing pre s with
    | nil =>
      simp only [List.flatMap_nil, List.map_nil, List.append_nil, List.length_nil, add_zero,
        mul_zero, Nat.cast_zero] at htape ⊢
      rw [← htape]
      refine Reaches.while_false ?_
      rw [hnot, htape]
      simp
    | cons a u ih =>
      have hrb := readBlock_reaches code pre a ((u.flatMap code.blk).map some) s
        (by rw [htape, List.flatMap_cons, List.map_append, List.append_assoc])
      have hc : (TMCondition.not (symIs tm none)).eval s.config = true := by
        rw [hnot, htape, tapeAt_head]
        obtain ⟨x, xs, hx⟩ := List.exists_cons_of_length_pos
          (show 0 < (code.blk a).length by rw [code.blk_length]; omega)
        simp [List.flatMap_cons, hx]
      rw [show (List.flatMap code.blk (a :: u)).length = code.b + (u.flatMap code.blk).length by
        simp [code.blk_length]]
      rw [mul_add]
      refine Reaches.while_step hc hrb fun s' hl ht hp => ?_
      have := ih (pre ++ (code.tr a).map (fun y => some (.cell (inCell tm y)))) s'
          (by rw [ht, List.length_append, List.length_map, code.tr_length, List.append_assoc])
      simpa only [hp, hl, List.length_append, List.length_map, code.tr_length, add_assoc,
        List.append_assoc, List.flatMap_cons, List.map_append, Nat.cast_add] using this

/-- The first phase: from the initial state on the input `u.flatMap code.blk`, the simulation
tape of `initList tm (u.flatMap code.tr)` with label `run main initialState`, head at 0,
`4n + 4` moves. -/
theorem initProg_reaches (code : BlockCode tm) (u : List code.A) :
    Reaches tm (initProg tm code) (TMState.init (labelTM tm) (u.flatMap code.blk))
      (· = some (.run tm.main tm.initialState))
      (simTape tm (u.flatMap code.tr).length (Turing.initList tm (u.flatMap code.tr)).stk) 0
      (4 * (u.flatMap code.blk).length + 4) := by
  have h0 : (TMState.init (labelTM tm) (u.flatMap code.blk)).config.BiTape =
      tapeAt (none :: (u.flatMap code.blk).map some) 1 := by
    simp [Cslib.Turing.SingleTapeTM.initCfg, mk₁_eq_tapeAt]
  unfold initProg
  refine Reaches.mono ?_ (fun _ h => h)
    (show 1 + (0 + (1 + (3 * (u.flatMap code.blk).length +
      ((1 + (u.flatMap code.blk).length) + 1 + 0)))) ≤ 4 * (u.flatMap code.blk).length + 4 by
      omega)
  refine Reaches.seq (reaches_mv_left _) fun s1 l1 t1 p1 => ?_
  rw [h0, tapeAt_moveLeft] at t1
  refine Reaches.seq (reaches_wr _ _) fun s2 l2 t2 p2 => ?_
  rw [t1, tapeAt_write _ _ _ (by simp), List.set_cons_zero] at t2
  refine Reaches.seq (reaches_mv_right _) fun s3 l3 t3 p3 => ?_
  rw [t2, tapeAt_moveRight] at t3
  refine Reaches.seq (initLoop_reaches code [some .mark] u s3 (by rw [t3]; rfl))
    fun s4 l4 t4 p4 => ?_
  refine Reaches.seq (returnLeft_reaches
    ([some Sym.mark] ++ (u.flatMap code.tr).map (fun y => some (Sym.cell (inCell tm y))))
    (1 + (u.flatMap code.blk).length) (by simp) ?_ s4
    (by rw [t4]; rfl)) fun s5 l5 t5 p5 => ?_
  · intro j hj _
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    simp only [List.singleton_append, List.getD_eq_getElem?_getD]
    rcases hx : (List.flatMap code.tr u)[j]? with _ | y <;> simp [hx]
  have := reaches_upd s5 (.run tm.main tm.initialState)
  rw [t5, p5, p4, p3, p2, p1] at this
  simp only [TMState.init_headPos] at this
  rw [show (0 : ℤ) - 1 + 1 + ↑(List.flatMap code.blk u).length -
    ↑(1 + (List.flatMap code.blk u).length) + 1 = 0 by push_cast; ring] at this
  convert this using 2
  rw [simTape, simCells, layout_initList, List.map_map]
  rfl

end RingCSP.TM
