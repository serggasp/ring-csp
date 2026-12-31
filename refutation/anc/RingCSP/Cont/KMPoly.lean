module

public import RingCSP.Cont.KMDfsPoly
public import RingCSP.Cont.KMContsPoly

@[expose] public section

namespace RingCSP.Cont

open Groundwork QueryMachines

theorem contQM_isPolyQ : Nonempty (QueryMachine.IsPolyQ contQM) := by
  obtain ⟨hD⟩ := dfsQM_isPolyQ
  have : QueryMachine.IsPolyQ dfsQM := hD
  have hg : PolyT fun p : ℕ × ℕ × ℕ => (p.1, p.2.1) := by fun_prop
  have : QueryMachine.IsPolyQ (QueryMachine.mapIn (fun p : ℕ × ℕ × ℕ => (p.1, p.2.1)) dfsQM) :=
    QueryMachine.IsPolyQ.mapIn hg dfsQM
  have : IsPolyT (Stepped.ofFun fun q : (ℕ × ℕ × ℕ) × List (List ℕ) =>
      contsL q.1.1 q.1.2.1 q.1.2.2 q.2) := IsPolyT.ofFun contsL_polyT
  have : QueryMachine.IsPolyQ (QueryMachine.lift (Stepped.ofFun fun q : (ℕ × ℕ × ℕ) × List (List ℕ) =>
      contsL q.1.1 q.1.2.1 q.1.2.2 q.2) : QueryMachine (List ℕ) Bool ((ℕ × ℕ × ℕ) × List (List ℕ)) (List (List ℕ))) :=
    QueryMachine.IsPolyQ.lift _
  unfold contQM
  exact ⟨QueryMachine.IsPolyQ.bind _ _⟩

theorem contFoldM_isPolyT {C β γ : Type} [HasSize C] [Enc C] [Carried C] [Enc β] [HasSize γ]
    [Enc γ] [Carried γ] (O : Stepped (C × List ℕ) Bool) [IsPolyT O]
    (B : Stepped (C × List ℕ) β) [IsPolyT B] {g : γ → ℕ → β → γ} {c₀ : C → γ}
    (hg : PolyT fun p : γ × ℕ × β => g p.1 p.2.1 p.2.2) (hc : PolyT c₀) :
    Nonempty (IsPolyT (contFoldM O B g c₀)) := by
  obtain ⟨hQ⟩ := contQM_isPolyQ
  have : QueryMachine.IsPolyQ contQM := hQ
  have hM : IsPolyT (contM O) := QueryMachine.plug_isPolyT contQM O
  have hB' : IsPolyT (Stepped.mapIn (bodyIn (C := C)) B) :=
    IsPolyT.mapIn (by unfold bodyIn; fun_prop)
  have hF : IsPolyT (Stepped.foldRange (fun p : (C × (ℕ × ℕ × ℕ)) × List (List ℕ) => p.2.length)
      (Stepped.mapIn (bodyIn (C := C)) B) g (fun p => c₀ p.1.1)) :=
    IsPolyT.foldRange (by fun_prop) hg (PolyT.comp (g := fun p : (C × (ℕ × ℕ × ℕ)) × List (List ℕ) => p.1.1) hc (by fun_prop))
  unfold contFoldM
  exact ⟨IsPolyT.bind⟩

end RingCSP.Cont
