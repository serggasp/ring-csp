module

public import RingCSP.Space2.FragSp
public import CountKSat.Host
import all CountKSat.Host
import ToTuring.Machine.Host

/-!
# The port's host machine in space polynomial in the state size

Proof plan. Re-run the proof of `CountKSat.exists_tmW` (`External/FormalMathEth/proof/consequences/
CountKSat/Host.lean`) with `FragWithinSp` (S09) in place of `Frag.Within`, keeping the SAME
machine `⟨tmOf (HostW.prog Pi Ps Po), Equiv.refl _, Equiv.refl _⟩` and the same `q` for time (the
time part is literally `exists_tmW`'s: prove it by the existing argument or reuse it through
`FragWithinSp.toWithin`). Space: every fragment run used there is a `Within` of a polynomial-time
fragment (`hI`, `hS`, `hO` from `IsPolyT.*.elim`, `dupF_within`, `prologue_within`,
`epilogue_within`, `dropF_within`) turned into `FragWithinSp` by `of_within` with
`s₀ = |x| + 7 (|x| + S) + O(1)` (stack contents are words of states of length `≤ L = 7m`,
`m = |x| + S`, by `Carried.le`), and the loop is glued with `loop_iter`/`loop_exit` exactly as in
`HostW.mainLoop_within` (one iteration: `≤ tS L + 3L + 3 + tO L` steps, so its stacks are
`≤ s₀ + fragOps · (that)`); prove space versions of `within_io` (the io stacks hold `x` or `w`,
lengths `≤ |x|`, `≤ tO L`) and of `outputs_of_within` (`tmOf` runs = fragment runs; a TM2
configuration of the run `tm2At` is an iterate of the glued run). Choose `q` large enough for both
bounds (`PB` polynomial bounds as in the original, one more `PB` for the space).
-/

@[expose] public section

namespace RingCSP.Space2

open Groundwork Groundwork.TM Groundwork.Host Turing

/-- Stack bound for five stacks given by `withIO` and `st`. -/
private theorem S10_stk {W : List Bool} {M A B N : List Sym} {s : ℕ} (hW : W.length ≤ s)
    (hM : M.length ≤ s) (hA : A.length ≤ s) (hB : B.length ≤ s) (hN : N.length ≤ s) :
    ∀ k, (withIO W (st M A B N) k).length ≤ s := by
  intro k
  rcases k with _ | k
  · exact hW
  · cases k
    · exact hM
    · exact hA
    · exact hB
    · exact hN

/-- A fragment run with a stack bound gives a space bound for the bundled machine. -/
private theorem S10_space {H : FrIO} {x y : List Bool} {t s : ℕ}
    (h : FragWithinSp H (withIO x (st [] [] [] [])) t (withIO y (st [] [] [] [])) s)
    {x' : List Bool} (hx : x' = x) {s' : ℕ} (hs : s ≤ s') : TM2RunsInSpace (tmOf H) x' s' := by
  subst hx
  obtain ⟨n, -, hr, hsp⟩ := h
  intro i c hc k
  have e0 : tm2At (tmOf H) x' i = (flip bind (TM2.step H.m))^[i]
      (some ⟨some H.entry, none, withIO x' (st [] [] [] [])⟩) := by
    unfold tm2At; rw [initList_tmOf]; rfl
  rw [e0] at hc
  by_cases hi : i ≤ n
  · exact (hsp i hi c hc k).trans hs
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 + n := ⟨i - n - 1, by omega⟩
    rw [Function.iterate_add_apply, hr.iterate, Function.iterate_succ_apply] at hc
    have e1 : flip bind (TM2.step H.m)
        (some (⟨none, none, withIO y (st [] [] [] [])⟩ : TM2.Cfg Γio H.Λ (Option Sym))) = none := rfl
    rw [e1] at hc
    have hn : ∀ j, (flip bind (TM2.step H.m))^[j]
        (none : Option (TM2.Cfg Γio H.Λ (Option Sym))) = none := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply]; exact ih
    rw [hn] at hc
    cases hc

section machine

variable {M : Stepped (List Bool) (List Bool)} [Enc M.σ] {Ps Po : Fr} {tS tO : ℕ → ℕ}
  (hS : ∀ (s : M.σ) (M' A B N : List Sym),
    Ps.Within (st (wd s ++ M') A B N) (tS (len s)) (st (wd (M.step s) ++ M') A B N))
  (hO : ∀ (s : M.σ) (M' A B N : List Sym),
    Po.Within (st (wd s ++ M') A B N) (tO (len s)) (st (wd (M.out s) ++ M') A B N))

include hS hO in
/-- `CountKSat.HostW.mainLoop_within` with a stack bound `E`. -/
private theorem S10_mainLoop (mS : Monotone tS) (mO : Monotone tO)
    (lO : ∀ s : M.σ, len (M.out s) ≤ tO (len s)) {S L E : ℕ}
    (hL : ∀ s : M.σ, size s ≤ S → len s ≤ L) (hE1 : tO L + L ≤ E)
    (hE2 : L + fragOps (body Ps Po) * (tS L + (3 * L + 3 + tO L)) ≤ E) {w : List Bool}
    {s : M.σ} {t : ℕ} (h : M.Reaches S w s t) :
    ∃ s' : M.σ, size s' ≤ S ∧ M.out s' = some w ∧
      FragWithinSp (CountKSat.HostW.mainLoop Ps Po)
        (withIO [] (st (wd (M.out s) ++ (wd s ++ [])) [] [] []))
        (t * (1 + (tS L + (3 * L + 3 + tO L))) + 1)
        (withIO [] (st (wd w ++ (.L :: .R :: .R :: (wd s' ++ []))) [] [] [])) E := by
  induction h with
  | @halt s t ho hs =>
    refine ⟨s, hs, ho, ?_⟩
    have a1 : len (M.out s) ≤ tO L := (lO s).trans (mO (hL s hs))
    have a2 := hL s hs
    rw [ho] at a1 ⊢
    rw [len_some] at a1
    unfold len at a1 a2
    refine (FragWithinSp.loop_exit (CountKSat.HostW.chkW_some _ _ _ _ _ w) ?_ ?_).mono
      (by omega) le_rfl
    · refine S10_stk (by simp) ?_ (by simp) (by simp) (by simp)
      simp only [List.length_append, List.length_nil]
      have : (wd (some w)).length = (wd w).length + 4 := len_some w
      omega
    · refine S10_stk (by simp) ?_ (by simp) (by simp) (by simp)
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  | @step s t ho hs hr ih =>
    obtain ⟨s', hs', ho', ih'⟩ := ih
    have a2 := hL s hs
    have b1 := mS a2
    have b2 := hL _ (CountKSat.HostW.size_le_of_reaches hr)
    have b3 := mO b2
    have hb := within_io ((hS s [] [] [] []).seq
      (CountKSat.HostW.look_within hO (M.step s) [] [] [] [])) []
    have hb' := FragWithinSp.of_within (hb.mono (show tS (len s) + (3 * len (M.step s) + 3 +
        tO (len (M.step s))) ≤ tS L + (3 * L + 3 + tO L) by omega))
      (S10_stk (s := L) (by simp) (by simp only [List.append_nil]; exact a2) (by simp)
        (by simp) (by simp))
    have a1 : len (M.out s) ≤ tO L := (lO s).trans (mO a2)
    rw [ho] at a1 ⊢
    unfold len at a1 a2
    have hit := FragWithinSp.loop_iter (CountKSat.HostW.chkW_none _ _ _ _ _) ?_
      (hb'.mono le_rfl hE2) ih'
    · refine ⟨s', hs', ho', hit.mono ?_ le_rfl⟩
      have e : (t + 1) * (1 + (tS L + (3 * L + 3 + tO L))) =
          t * (1 + (tS L + (3 * L + 3 + tO L))) + (1 + (tS L + (3 * L + 3 + tO L))) :=
        Nat.succ_mul _ _
      omega
    · refine S10_stk (by simp) ?_ (by simp) (by simp) (by simp)
      simp only [List.length_append, List.length_nil]
      omega

end machine

/-- **S10.** `exists_tmW` with a space bound: the TM2 host runs in time `q (T+1)(|x|+S+1)^q` and
in space `q (|x|+S+1)^q`. -/
theorem exists_tmW_space (M : Stepped (List Bool) (List Bool)) [IsPolyT M] :
    ∃ (N : Turing.TM2ComputableAux Bool Bool) (q : ℕ), (∀ k, Finite (N.tm.Γ k)) ∧
      ∀ (x : List Bool) (T S : ℕ) (w : List Bool), M.Runs x T S w →
        Nonempty (Turing.TM2OutputsInTime N.tm (x.map N.inputAlphabet.invFun)
          (some (w.map N.outputAlphabet.invFun)) (q * (T + 1) * (x.length + S + 1) ^ q)) ∧
        TM2RunsInSpace N.tm (x.map N.inputAlphabet.invFun) (q * (x.length + S + 1) ^ q) := by
  obtain ⟨Pi, tI, pI, mI, hI, -⟩ := (IsPolyT.init (M := M)).elim
  obtain ⟨Ps, tS, pS, mS, hS, -⟩ := (IsPolyT.step (M := M)).elim
  obtain ⟨Po, tO, pO, mO, hO, lO⟩ := (IsPolyT.out (M := M)).elim
  have pL : PB fun m => 7 * m := (PB.const 7).mul PB.id'
  have pO' : PB fun m => tO (7 * m) := pO.comp pL
  have pK : PB fun m => 3 * (7 * m) + 3 + tO (7 * m) := (((PB.const 3).mul pL).add (PB.const 3)).add pO'
  have pG : PB fun m => 1 + (tS (7 * m) + (3 * (7 * m) + 3 + tO (7 * m))) := (PB.const 1).add ((pS.comp pL).add pK)
  have pQ : PB fun m => (4 * m + 3 + (tI (3 * m + 2) + (3 * (7 * m) + 3 + tO (7 * m))) + 1 + (4 * tO (7 * m) + 3) +
      (7 * m + 1)) + (1 + (tS (7 * m) + (3 * (7 * m) + 3 + tO (7 * m)))) :=
    (((((((PB.const 4).mul PB.id').add (PB.const 3)).add
      ((pI.comp (((PB.const 3).mul PB.id').add (PB.const 2))).add pK)).add (PB.const 1)).add
      (((PB.const 4).mul pO').add (PB.const 3))).add (pL.add (PB.const 1))).add pG
  obtain ⟨q₁, hq⟩ := pQ
  -- the space bound
  obtain ⟨D, hD⟩ : ∃ D, D = fragOps prologue + fragOps (Pi.seq (look Po)).io + fragOps (body Ps Po) +
      fragOps CountKSat.HostW.epilogue + fragOps dropF.io := ⟨_, rfl⟩
  have pU : PB fun m => tI (3 * m + 2) + tS (7 * m) + tO (7 * m) + m :=
    (((pI.comp (((PB.const 3).mul PB.id').add (PB.const 2))).add (pS.comp pL)).add pO').add PB.id'
  have pE : PB fun m => 20 * (tI (3 * m + 2) + tS (7 * m) + tO (7 * m) + m) + 10 +
      D * (60 * (tI (3 * m + 2) + tS (7 * m) + tO (7 * m) + m) + 30) :=
    (((PB.const 20).mul pU).add (PB.const 10)).add
      ((PB.const D).mul (((PB.const 60).mul pU).add (PB.const 30)))
  obtain ⟨q₂, hq₂⟩ := pE
  refine ⟨⟨tmOf (CountKSat.HostW.prog Pi Ps Po), Equiv.refl _, Equiv.refl _⟩, q₁ + q₂, fun k => ?_,
    fun x T S w hr => ?_⟩
  · rcases k with _ | k
    · exact inferInstanceAs (Finite Bool)
    · exact inferInstanceAs (Finite Sym)
  · obtain ⟨m, hm⟩ : ∃ m, m = x.length + S := ⟨_, rfl⟩
    obtain ⟨L, hLdef⟩ : ∃ L, L = 7 * m := ⟨_, rfl⟩
    have hL : ∀ s : M.σ, size s ≤ S → len s ≤ L := fun s hs => by
      have h1 := Carried.le s
      omega
    obtain ⟨U, hU⟩ : ∃ U, U = tI (3 * m + 2) + tS L + tO L + m := ⟨_, rfl⟩
    obtain ⟨E, hE⟩ : ∃ E, E = 20 * U + 10 + D * (60 * U + 30) := ⟨_, rfl⟩
    have hqE : E ≤ q₂ * (m + 1) ^ q₂ := by
      have := hq₂ m
      dsimp only at this
      rw [← hLdef, ← hU, ← hE] at this
      exact this
    have g1 := hL _ (CountKSat.HostW.size_le_of_reaches hr)
    have g2 := mO g1
    have g4 : len x = 3 * x.length + 2 := len_bools x
    have g6 : tI (3 * x.length + 2) ≤ tI (3 * m + 2) := mI (by omega)
    have hDle : ∀ {a b : ℕ}, a ≤ D → b ≤ 60 * U + 30 → a * b ≤ D * (60 * U + 30) :=
      fun h1 h2 => Nat.mul_le_mul h1 h2
    obtain ⟨s', hs', ho', h3⟩ := S10_mainLoop hS hO mS mO lO hL (E := E) (by omega)
      (by
        have := hDle (a := fragOps (body Ps Po)) (b := tS L + (3 * L + 3 + tO L)) (by omega)
          (by omega)
        omega) hr
    have g3 : (code (Enc.toV s')).length ≤ L := hL s' hs'
    have g7 : w.length ≤ tO L := by
      have a1 := lO s'
      rw [ho', len_some, len_bools] at a1
      have a2 := mO (hL s' hs')
      omega
    have h1 := prologue_within x
    have h2 := within_io ((hI x [] [] [] []).seq
      (CountKSat.HostW.look_within hO (M.init x) [] [] [] [])) []
    have h4 := CountKSat.HostW.epilogue_within w (wd s' ++ []) [] []
    have h5 := within_io (dropF_within (Enc.toV s') [] [] [] []) w
    rw [List.append_nil] at h2
    have k1 := (FragWithinSp.of_within h1 (S10_stk (s := m) (by omega) (by simp) (by simp)
      (by simp) (by simp))).mono le_rfl (show m + fragOps prologue * (4 * x.length + 3) ≤ E by
        have := hDle (a := fragOps prologue) (b := 4 * x.length + 3) (by omega) (by omega)
        omega)
    have k2 := (FragWithinSp.of_within h2 (S10_stk (s := len x) (by simp) le_rfl (by simp)
      (by simp) (by simp))).mono le_rfl (show len x + fragOps (Pi.seq (look Po)).io *
        (tI (len x) + (3 * len (M.init x) + 3 + tO (len (M.init x)))) ≤ E by
        have := hDle (a := fragOps (Pi.seq (look Po)).io)
          (b := tI (len x) + (3 * len (M.init x) + 3 + tO (len (M.init x)))) (by omega)
          (by rw [g4]; omega)
        omega)
    have k4 := (FragWithinSp.of_within h4 (S10_stk (s := (wd w).length + 3 + L) (by simp) (by
        simp only [List.length_append, List.length_cons, List.length_nil]
        have : (wd s').length ≤ L := g3
        omega) (by simp) (by simp) (by simp))).mono le_rfl
      (show (wd w).length + 3 + L + fragOps CountKSat.HostW.epilogue * (4 * w.length + 3) ≤ E by
        have := hDle (a := fragOps CountKSat.HostW.epilogue) (b := 4 * w.length + 3) (by omega)
          (by omega)
        have : (wd w).length = 3 * w.length + 2 := len_bools w
        omega)
    have k5 := (FragWithinSp.of_within h5 (S10_stk (s := w.length + L) (by omega) (by
        simp only [List.length_append, List.length_nil]
        omega) (by simp) (by simp) (by simp))).mono le_rfl
      (show w.length + L + fragOps dropF.io * ((code (Enc.toV s')).length + 1) ≤ E by
        have := hDle (a := fragOps dropF.io) (b := (code (Enc.toV s')).length + 1) (by omega)
          (by omega)
        omega)
    have h := (((k1.seq k2).seq h3).seq k4).seq k5
    simp only [max_self] at h
    have hmono : q₁ * (T + 1) * (x.length + S + 1) ^ q₁ ≤
        (q₁ + q₂) * (T + 1) * (x.length + S + 1) ^ (q₁ + q₂) := by
      have := PB.bound_le (n := x.length + S) (Nat.le_add_right q₁ q₂) (Nat.le_add_right q₁ q₂)
      calc q₁ * (T + 1) * (x.length + S + 1) ^ q₁ = (T + 1) * (q₁ * (x.length + S + 1) ^ q₁) := by
            ring
        _ ≤ (T + 1) * ((q₁ + q₂) * (x.length + S + 1) ^ (q₁ + q₂)) := Nat.mul_le_mul_left _ this
        _ = _ := by ring
    refine ⟨outputs_of_within (h.toWithin.mono (le_trans ?_ hmono)) (List.map_id x)
      (List.map_id w), S10_space h (List.map_id x) ?_⟩
    · have hq' := hq m
      dsimp only at hq'
      rw [← hLdef] at hq'
      rw [g4]
      obtain ⟨G, hG⟩ : ∃ G, G = 1 + (tS L + (3 * L + 3 + tO L)) := ⟨_, rfl⟩
      rw [← hG] at hq' ⊢
      rw [← hm]
      obtain ⟨Y, hY⟩ : ∃ Y, Y = q₁ * (m + 1) ^ q₁ := ⟨_, rfl⟩
      have e : q₁ * (T + 1) * (m + 1) ^ q₁ = T * Y + Y := by rw [hY]; ring
      rw [e]
      rw [← hY] at hq'
      have g5 : T * G ≤ T * Y := Nat.mul_le_mul_left _ (by omega)
      omega
    · rw [← hm]
      exact hqE.trans (PB.bound_le (Nat.le_add_left q₂ q₁) (Nat.le_add_left q₂ q₁))

end RingCSP.Space2
