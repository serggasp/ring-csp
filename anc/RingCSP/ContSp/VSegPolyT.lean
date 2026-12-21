module

public import RingCSP.ContSp.EngSegPolyT
public import RingCSP.ContSp.VCRSDefs
public import RingCSP.Value.MachinePolyT

@[expose] public section

namespace RingCSP.ContSp

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Alg RingCSP.Unif RingCSP.UnifSeg RingCSP.Value Groundwork

/-- The loop `foldRange` is `IsPolyT` (as `IsPolyT.foldRange`, `ToTuring/Poly/Range.lean`, which is
not in this file's import closure; the proof is that one, copied). -/
@[instance_reducible] private def VS3_foldRange {α β γ : Type} [Enc α] [HasSize α] [Carried α] [Enc β] [HasSize γ]
    [Enc γ] [Carried γ] {N : α → ℕ} {M : Stepped (α × ℕ) β} [IsPolyT M] {g : γ → ℕ → β → γ}
    {c₀ : α → γ} (hN : PolyT N) (hg : PolyT fun p : γ × ℕ × β => g p.1 p.2.1 p.2.2)
    (hc : PolyT c₀) : IsPolyT (Stepped.foldRange N M g c₀) := by
  have hs : PolyT (Stepped.rangeStart N) := by unfold Stepped.rangeStart; fun_prop
  have hn : PolyT (Stepped.rangeNext N) := by unfold Stepped.rangeNext; fun_prop
  exact IsPolyT.foldWhile hs hn
    (by unfold Stepped.rangeG; exact PolyT.comp (g := fun p : γ × (α × ℕ) × β => (p.1, p.2.1.2, p.2.2)) hg (by fun_prop)) hc

private theorem VS3_singleton : PolyT fun b : Bool => [b] :=
  PolyT.cons' (PolyT.id' (α := Bool)) (PolyT.const ([] : List Bool))

/-- The oracle leaf `oracleV (vModE e) K dom R q` is polynomial-time: it is `execV` on the
instruction `5` (an oracle instruction of `execV`), with the modulus `min N |pad|`. -/
private theorem VS3_oracle :
    PolyT fun p : (VPrep × List Unit) × UO => oracleV (vModE p.1) p.1.1.K p.1.1.dom p.1.1.R p.2 := by
  have h := PolyT.comp
    (f := fun a : List Unit × ℕ × ℕ × List ℕ × List VCon × List ℕ × List ℕ =>
      execV (min a.2.1 a.1.length) a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2.1 a.2.2.2.2.2.2)
    (g := fun p : (VPrep × List Unit) × UO =>
      (p.1.2, p.1.1.N, p.1.1.K, p.1.1.dom, p.1.1.R, ([] : List ℕ), 5 :: p.2.1 :: p.2.2))
    execV_polyT (by unfold VPrep.N VPrep.K VPrep.dom VPrep.R; fun_prop)
  refine PolyT.congr h fun p => ?_
  obtain ⟨⟨e, l⟩, q1, q2⟩ := p
  simp [execV, vModE]

private theorem VS3_vLf : PolyT fun p : (VPrep × List Unit) × UO => vLf p.1 p.2 := by
  unfold vLf
  exact PolyT.natCast VS3_oracle

/-- **V-S3.** -/
theorem vSegM_isPolyT (c1 cp x0 : ℕ) (hx : 1 ≤ x0)
    (htab : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default) :
    Nonempty (IsPolyT (RingCSP.ContSp.vSegM c1 cp x0)) := by
  have hL : Unary fun e : VPrep × List Unit => e.2.length :=
    Unary.of_length (w := fun e : VPrep × List Unit => e.2) (by fun_prop)
  have hN : PolyT fun e : VPrep × List Unit => e.1.N := by
    unfold VPrep.N; fun_prop
  have hvM : PolyT fun e : VPrep × List Unit => vModE e := by
    unfold vModE; exact PolyT.min' hN hL.poly
  have hmd : PolyT fun e : VPrep × List Unit => 2 ^ vModE e :=
    PolyT.two_pow (Unary.of_le hL hvM fun e => by unfold vModE; exact min_le_right _ _)
  have hw : PolyT fun e : VPrep × List Unit => vWord e.1 :=
    vWord_polyT.comp (g := fun e : VPrep × List Unit => e.1) (by fun_prop)
  have hdec : PolyT fun r : (VPrep × List Unit) × ℕ => vDec r := by
    unfold vDec VPrep.K VPrep.h'
    fun_prop
  have hPad : IsPolyT vPadM := by
    unfold vPadM
    have hM : IsPolyT (Stepped.ofFun fun _ : VPrep × ℕ => ()) := IsPolyT.ofFun (by fun_prop)
    exact VS3_foldRange (by unfold VPrep.N; fun_prop) (by fun_prop) (by fun_prop)
  obtain ⟨hS⟩ := segEvalM_isPolyT c1 cp x0 hx htab (fun e : VPrep × List Unit => vWord e.1) hw
    (fun e => 2 ^ vModE e) hmd vLf VS3_vLf
  have : IsPolyT (segEvalM c1 cp x0 (fun e : VPrep × List Unit => vWord e.1)
      (fun e => 2 ^ vModE e) vLf) := hS
  have : IsPolyT (Stepped.ofFun vDec) := IsPolyT.ofFun hdec
  have hInner : IsPolyT (Stepped.bind (segEvalM c1 cp x0 (fun e : VPrep × List Unit => vWord e.1)
      (fun e => 2 ^ vModE e) vLf) (Stepped.ofFun vDec)) := IsPolyT.bind
  have hCore : IsPolyT (vSegCore c1 cp x0) := by
    unfold vSegCore
    exact IsPolyT.bind
  have : IsPolyT (Stepped.ofFun (id : Bool → Bool)) := IsPolyT.ofFun PolyT.id'
  have : IsPolyT (Stepped.branch vSel (Stepped.ofFun (id : Bool → Bool)) (vSegCore c1 cp x0)) :=
    IsPolyT.branch vSel_polyT
  unfold RingCSP.ContSp.vSegM
  exact ⟨IsPolyT.mapOut VS3_singleton⟩

end RingCSP.ContSp
