module

public import RingCSP.TM.T09Main
public import CountKSat.Host

@[expose] public section

namespace RingCSP.Group3

open Groundwork

/-- Helper: a flat map of singleton images is the ordinary map. -/
private theorem Bridge_flatMap_singleton {β γ : Type} (f : β → γ) (l : List β) :
    l.flatMap (fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- **Group3-12.** One Cslib single-tape machine runs the `Stepped` machine `M`, reading and writing
Bool words through one injective map `enc`. -/
theorem stepped_singleTape (M : Stepped (List Bool) (List Bool)) [IsPolyT M] :
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (TM : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (C q : ℕ), Function.Injective enc ∧
      ∀ (x : List Bool) (T S : ℕ) (w : List Bool), M.Runs x T S w →
        TM.OutputsWithinTime (x.map enc) (w.map enc)
          (C * (q * (T + 1) * (x.length + S + 1) ^ q + x.length + 1) ^ 2) := by
  obtain ⟨N, q, hfin, hN⟩ := CountKSat.exists_tmW M
  obtain ⟨Γ, i1, i2, i3, i4, outΓ, hout, H⟩ := RingCSP.TM.tm2_single_tape N.tm hfin
  have henc : Function.Injective (outΓ ∘ N.outputAlphabet.invFun) :=
    hout.comp N.outputAlphabet.symm.injective
  have hblkinj : Function.Injective (fun x : Bool => [(outΓ ∘ N.outputAlphabet.invFun) x]) := by
    intro x y h
    exact henc (List.cons.inj h).1
  obtain ⟨M', C, hM⟩ := H Bool (fun x => [(outΓ ∘ N.outputAlphabet.invFun) x])
    (fun x => [N.inputAlphabet.invFun x]) 1 (by simp) (by simp) hblkinj
  refine ⟨Γ, i1, i2, i3, i4, M', outΓ ∘ N.outputAlphabet.invFun, C, q, henc,
    fun x T S w h => ?_⟩
  have hr := hN x T S w h
  have e1 : x.flatMap (fun a => [N.inputAlphabet.invFun a]) = x.map N.inputAlphabet.invFun := by
    exact Bridge_flatMap_singleton _ _
  have hr' : Nonempty (Turing.TM2OutputsInTime N.tm
      (x.flatMap (fun a => [N.inputAlphabet.invFun a]))
      (some (w.map N.outputAlphabet.invFun))
      (q * (T + 1) * (x.length + S + 1) ^ q)) := by
    rw [e1]; exact hr
  have h2 := hM x (w.map N.outputAlphabet.invFun) (q * (T + 1) * (x.length + S + 1) ^ q) hr'
  have e2 : x.flatMap (fun a => [(outΓ ∘ N.outputAlphabet.invFun) a]) =
      x.map (outΓ ∘ N.outputAlphabet.invFun) := by
    exact Bridge_flatMap_singleton _ _
  have e3 : (w.map N.outputAlphabet.invFun).map outΓ = w.map (outΓ ∘ N.outputAlphabet.invFun) := by
    simp [List.map_map]
  rw [e2, e3, List.length_map] at h2
  exact h2

end RingCSP.Group3
