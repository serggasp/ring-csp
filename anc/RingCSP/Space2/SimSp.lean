module

public import RingCSP.Space2.LoopSp
public import RingCSP.Space2.CompileSp

@[expose] public section

namespace RingCSP.Space2

open RingCSPSpecSpace2 RingCSP.TM Algolean.Algorithms TMQuery
variable {tm : Turing.FinTM2} [∀ k, Fintype (tm.Γ k)]

/-- **S06.** `simMachine_outputs` with a space bound linear in the TM2 space `s` and the input
length. -/
theorem simMachine_outputs_space (code : BlockCode tm) (u : List code.A)
    (l : List (tm.Γ tm.k₁)) (t s : ℕ)
    (h : Nonempty (Turing.TM2OutputsInTime tm (u.flatMap code.tr) (some l) t))
    (hs : TM2RunsInSpace tm (u.flatMap code.tr) s) :
    OutputsWithinTimeSpace (simMachine tm code) (u.flatMap code.blk) (l.map Sym.out)
      (simConst tm code * (t + (u.flatMap code.blk).length + 1) ^ 2)
      (20 * (maxOps tm + 1) ^ 2 * (s + (u.flatMap code.blk).length + 1)) := by
  refine ⟨simMachine_outputs code u l t h, ?_⟩
  obtain ⟨⟨⟨n, hn⟩, hle⟩⟩ := h
  simp only [Option.map_some] at hn
  have hn' : (flip bind (Turing.TM2.step tm.m))^[n]
      (some (Turing.initList tm (u.flatMap code.tr))) = some (Turing.haltList tm l) := hn
  set w := u.flatMap code.blk with hw
  set D := maxOps tm with hD
  have hlen : (u.flatMap code.tr).length = w.length := BlockCode.length_flatMap_tr code u
  -- the input length is at most `s`
  have hws : w.length ≤ s := by
    have h0 := hs 0 _ rfl tm.k₀
    rw [← hlen]
    simpa [Turing.initList] using h0
  have h1 := Reaches.toA (initProg_reaches code u)
  rw [hlen] at h1
  have hfit0 : Fits tm w.length (Turing.initList tm (u.flatMap code.tr)).stk := by
    have := fits_initList (tm := tm) (u.flatMap code.tr)
    rwa [hlen] at this
  have hM : ∀ j ≤ n, ∀ d, (flip bind (Turing.TM2.step tm.m))^[j]
      (some (Turing.initList tm (u.flatMap code.tr))) = some d →
      ∀ k, (d.stk k).length ≤ s := fun j _ d hd k => hs j d hd k
  have hrest : ∀ s' : St tm, (· = some (Label.run tm.main tm.initialState)) s'.config.state →
      s'.config.BiTape = simTape tm w.length (Turing.initList tm (u.flatMap code.tr)).stk →
      s'.headPos = 0 →
      ReachesA tm (do mainLoop tm; finalProg tm) s' (fun _ => True)
        (Cslib.Turing.BiTape.mk₁ (l.map Sym.out)) 0
        (n * (D * (2 * (w.length + n * D) + 2)) + (2 * (s + D) + 2))
        (Finset.Icc (-(loopB tm s : ℤ)) (loopB tm s : ℤ) ∪
          Finset.Icc (-((2 * (s + D) + 2 : ℕ) : ℤ)) ((2 * (s + D) + 2 : ℕ) : ℤ)) := by
    intro s' hlab htape hpos
    obtain ⟨R', hR', hR's, hfit', hloop⟩ := mainLoop_reachesA n _ _ hn' rfl
      (show w.length ≤ s + D by omega) hfit0 hM s' hlab htape hpos
    refine ReachesA.seq hloop (fun s'' _ htape'' hpos'' => ?_)
    have hf := Reaches.toA (finalProg_reaches l hfit' s'' htape'' hpos'')
    rw [hpos''] at hf
    refine ReachesA.mono hf (fun _ h => h) (by omega) ?_
    intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    push_cast
    omega
  obtain ⟨cost, final, hcomp, -, -, -, -, hcells⟩ := ReachesA.seq h1 hrest
  have hsp := compile_runsInSpace (simProg tm code) w cost final hcomp
  refine RunsInSpace.mono hsp ?_
  have hinit : (TMState.init (labelTM tm) w).cellsAllocated.card ≤ w.length + 1 := by
    have := TMState.spaceUsed_init (labelTM tm) w
    unfold TMState.spaceUsed at this
    omega
  have hc := Finset.card_le_card hcells
  have hI : ∀ B : ℕ, (Finset.Icc (-(B : ℤ)) (B : ℤ)).card = 2 * B + 1 := by
    intro B; rw [Int.card_Icc]; omega
  have hpos0 : (TMState.init (labelTM tm) w).headPos = 0 := rfl
  rw [hpos0, zero_sub, zero_add] at hc
  have hu : ∀ X Y Z W : Finset ℤ, (X ∪ (Y ∪ (Z ∪ W))).card ≤
      X.card + (Y.card + (Z.card + W.card)) := fun X Y Z W =>
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _)
  have hc2 := hc.trans (hu _ _ _ _)
  rw [hI, hI, hI] at hc2
  have hL : loopB tm s = D * (2 * (s + 2 * D) + 2) := rfl
  simp only [← hw, hL] at hc2
  have key : (w.length + 1) + (2 * (4 * w.length + 4) + 1 + (2 * (D * (2 * (s + 2 * D) + 2)) + 1
      + (2 * (2 * (s + D) + 2) + 1))) ≤ 20 * (D + 1) ^ 2 * (s + w.length + 1) := by
    nlinarith [Nat.zero_le D, Nat.zero_le s, Nat.zero_le w.length, Nat.zero_le (D * s),
      Nat.zero_le (D * D * s), Nat.zero_le (D * w.length), Nat.zero_le (D * D * w.length)]
  omega

end RingCSP.Space2
