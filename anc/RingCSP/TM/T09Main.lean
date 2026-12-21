module

public import RingCSP.TM.T04bInit
public import RingCSP.TM.T06Loop
public import RingCSP.TM.T07Final
public import RingCSP.TM.T08Time

@[expose] public section

namespace RingCSP.TM

open Cslib.Turing (BiTape StackTape SingleTapeTM)
open Algolean.Algorithms TMQuery

section Concrete

variable {tm : Turing.FinTM2} [∀ k, Fintype (tm.Γ k)]

/-- The simulation theorem for the concrete alphabet `Sym tm`. -/
theorem simMachine_outputs (code : BlockCode tm) (u : List code.A) (l : List (tm.Γ tm.k₁))
    (t : ℕ) (h : Nonempty (Turing.TM2OutputsInTime tm (u.flatMap code.tr) (some l) t)) :
    (simMachine tm code).OutputsWithinTime (u.flatMap code.blk) (l.map Sym.out)
      (simConst tm code * (t + (u.flatMap code.blk).length + 1) ^ 2) := by
  obtain ⟨⟨⟨n, hn⟩, hle⟩⟩ := h
  simp only [Option.map_some] at hn
  have hn' : (flip bind (Turing.TM2.step tm.m))^[n] (some (Turing.initList tm (u.flatMap code.tr)))
      = some (Turing.haltList tm l) := hn
  replace hle : n ≤ t := hle
  have hlen : (u.flatMap code.tr).length = (u.flatMap code.blk).length := BlockCode.length_flatMap_tr code u
  have h1 := initProg_reaches code u
  rw [hlen] at h1
  have hfit0 : Fits tm (u.flatMap code.blk).length (Turing.initList tm (u.flatMap code.tr)).stk := by
    have := fits_initList (tm := tm) (u.flatMap code.tr)
    rwa [hlen] at this
  have hrest : ∀ s' : St tm, (· = some (Label.run tm.main tm.initialState)) s'.config.state →
      s'.config.BiTape = simTape tm (u.flatMap code.blk).length (Turing.initList tm (u.flatMap code.tr)).stk →
      s'.headPos = 0 →
      Reaches tm (do mainLoop tm; finalProg tm) s' (fun _ => True)
        (Cslib.Turing.BiTape.mk₁ (l.map Sym.out)) 0
        (n * ((maxOps tm) * (2 * ((u.flatMap code.blk).length + n * (maxOps tm)) + 2)) + (2 * ((u.flatMap code.blk).length + n * (maxOps tm)) + 2)) := by
    intro s' hlab htape hpos
    obtain ⟨R', hR', hfit', hloop⟩ := mainLoop_reaches n _ _ hn' rfl hfit0 s' hlab htape hpos
    have := Reaches.seq hloop (fun s'' _ htape'' hpos'' => finalProg_reaches l hfit' s'' htape'' hpos'')
    exact Reaches.mono this (fun _ h => h) (by omega)
  have hall := Reaches.seq h1 hrest
  obtain ⟨cost, final, hcomp, -, htape, -, hsteps⟩ := hall
  have hout := Completes.outputsWithinTime hcomp htape le_rfl
  refine simMachine_outputsWithinTime code hout ?_ (by omega)
  have hm := loop_time_mono (D := maxOps tm) (R := (u.flatMap code.blk).length) hle
  have ha := sim_time_arith (u.flatMap code.blk).length t (maxOps tm)
  have hb : 2 * ((u.flatMap code.blk).length + n * (maxOps tm)) + 2 ≤ 2 * ((u.flatMap code.blk).length + t * (maxOps tm)) + 2 := by
    have := Nat.mul_le_mul_right (maxOps tm) hle
    omega
  calc _ ≤ (4 * (u.flatMap code.blk).length + 4) + (n * ((maxOps tm) * (2 * ((u.flatMap code.blk).length + n * (maxOps tm)) + 2)) + (2 * ((u.flatMap code.blk).length + n * (maxOps tm)) + 2)) := hsteps
    _ ≤ _ := by
      nlinarith [ha, hm, hb]

end Concrete

/-- **Phase T main theorem.** A `FinTM2` with finite stack alphabets is simulated by a Cslib
single-tape machine over an alphabet `Γ` fixed in advance, for any fixed-width injective input
block code over `Γ` chosen afterwards, with quadratic overhead `C (t + |w| + 1)^2`. The output
is written with the injective map `outΓ` and is exactly the tape `mk₁ (l.map outΓ)`. -/
theorem tm2_single_tape (tm : Turing.FinTM2) (hfin : ∀ k, Finite (tm.Γ k)) :
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (outΓ : tm.Γ tm.k₁ → Γ), Function.Injective outΓ ∧
      ∀ (A : Type) (blk : A → List Γ) (tr : A → List (tm.Γ tm.k₀)) (b : ℕ),
        (∀ a, (blk a).length = b) → (∀ a, (tr a).length = b) → Function.Injective blk →
        ∃ (M : SingleTapeTM Γ) (C : ℕ),
          ∀ (u : List A) (l : List (tm.Γ tm.k₁)) (t : ℕ),
            Nonempty (Turing.TM2OutputsInTime tm (u.flatMap tr) (some l) t) →
            M.OutputsWithinTime (u.flatMap blk) (l.map outΓ)
              (C * (t + (u.flatMap blk).length + 1) ^ 2) := by
  let _ : ∀ k, Fintype (tm.Γ k) := fun k => @Fintype.ofFinite _ (hfin k)
  refine ⟨Sym tm, inferInstance, inferInstance, inferInstance, inferInstance, Sym.out,
    fun _ _ h => Sym.out.inj h, ?_⟩
  intro A blk tr b hblk htr hinj
  let code : BlockCode tm := ⟨A, blk, tr, b, hblk, htr, hinj⟩
  exact ⟨simMachine tm code, simConst tm code, fun u l t h => simMachine_outputs code u l t h⟩

end RingCSP.TM
