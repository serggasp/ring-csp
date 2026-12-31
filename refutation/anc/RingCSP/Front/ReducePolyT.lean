module

public import RingCSP.Front.ParsePolyT

@[expose] public section

namespace RingCSP.Front

open Algolean.Problems.SAT Groundwork

private theorem ReducePolyT_pair :
    PolyT fun l : Literal Variable => (RingCSP.Front.Literal.pol l, l.name) :=
  PolyT.of_wd (PolyT.id' : PolyT fun x : Bool × Variable => x)
    (fun l : Literal Variable => (RingCSP.Front.Literal.pol l, l.name))
    (fun _ => rfl) (fun _ => rfl)

private theorem ReducePolyT_pol : PolyT fun l : Literal Variable => RingCSP.Front.Literal.pol l :=
  PolyT.fst ReducePolyT_pair

private theorem ReducePolyT_name : PolyT fun l : Literal Variable => l.name :=
  PolyT.snd ReducePolyT_pair

attribute [local fun_prop] ReducePolyT_name ReducePolyT_pol

/-- **F02c.** -/
theorem occ_polyT : PolyT occ := by
  have hn : PolyT fun q : RingCSPSpec.Formula × Clause Variable => q.2.map Literal.name := by
    fun_prop
  show PolyT fun F : RingCSPSpec.Formula => (F.flatMap fun cl => cl.map Literal.name).dedup
  fun_prop

/-- **F02c.** -/
theorem ren_polyT : PolyT ren := by
  have hl : PolyT fun q : RingCSPSpec.Formula × Literal Variable => renLit (occ q.1) q.2 := by
    have hocc : PolyT fun F : RingCSPSpec.Formula => occ F := occ_polyT
    unfold renLit
    fun_prop
  have hc : PolyT fun q : RingCSPSpec.Formula × Clause Variable => q.2.map (renLit (occ q.1)) :=
    PolyT.map (f := fun (q : RingCSPSpec.Formula × Clause Variable) (l : Literal Variable) => renLit (occ q.1) l)
      (l := fun q => q.2)
      (PolyT.comp hl (g := fun p : (RingCSPSpec.Formula × Clause Variable) × Literal Variable => (p.1.1, p.2))
        (by fun_prop)) (by fun_prop)
  show PolyT fun F : RingCSPSpec.Formula => (F.map fun cl => cl.map (renLit (occ F))).dedup
  fun_prop

/-- **F02c.** -/
theorem hasEmpty_polyT : PolyT hasEmpty := by
  show PolyT fun F : RingCSPSpec.Formula => F.any List.isEmpty
  fun_prop

/-- **F02c.** The whole front end on the input word is polynomial-time. -/
theorem frontW_polyT : PolyT frontW := by
  have hocc : PolyT fun F : RingCSPSpec.Formula => occ F := occ_polyT
  have hn : Unary fun F : RingCSPSpec.Formula => nVars F := Unary.of_length hocc
  have hrep : PolyT fun p : List Bool × RingCSPSpec.Formula => List.replicate (nVars p.2) () :=
    Unary.comp hn (h := fun p : List Bool × RingCSPSpec.Formula => p.2) (by fun_prop)
  have hf : PolyT fun p : List Bool × RingCSPSpec.Formula =>
      (hasEmpty p.2, List.replicate (nVars p.2) (), ren p.2) :=
    PolyT.prodMk (PolyT.comp hasEmpty_polyT (by fun_prop))
      (PolyT.prodMk hrep (PolyT.comp ren_polyT (by fun_prop)))
  exact PolyT.optionMap hf decodeWord_polyT

/-- **F02c.** -/
theorem rcnf_occ_polyT : PolyT RCNF.occ := by
  show PolyT fun G : RCNF => (G.flatMap fun cl => cl.map Prod.fst).dedup
  fun_prop

/-- **F02c.** Compression of a leaf formula is polynomial-time. -/
theorem compress_polyT : PolyT RCNF.compress := by
  have hocc : PolyT fun G : RCNF => RCNF.occ G := rcnf_occ_polyT
  show PolyT fun G : RCNF => G.map fun cl => cl.map fun l => ((RCNF.occ G).idxOf l.1, l.2)
  fun_prop

end RingCSP.Front
