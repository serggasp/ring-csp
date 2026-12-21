module

public import RingCSP.Chrom.ChDefs
public import RingCSP.Chrom.SelPolyT
public import ToTuring.Poly.Comb
public import ToTuring.Poly.Range

@[expose] public section

namespace RingCSP.Chrom

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSPSpecChrom RingCSP.Value RingCSP.Unif Groundwork

private theorem CorePolyT_endpts : PolyT endpts := by
  unfold endpts; fun_prop

private theorem CorePolyT_degIn : PolyT fun p : List (ℕ × ℕ) × ℕ => degIn p.1 p.2 := by
  unfold degIn; fun_prop

private theorem CorePolyT_lowV : PolyT lowV := by
  unfold lowV
  have := CorePolyT_degIn
  fun_prop

private theorem CorePolyT_step : PolyT coreStep := by
  have h := CorePolyT_lowV
  have hd := CorePolyT_degIn
  refine (show PolyT fun s : CoreSt => (lowV s).elim s
      (fun v => (s.1, s.2.1.filter (fun x => x != v), s.2.2.filter fun e => !(e.1 == v || e.2 == v)))
    by fun_prop).congr ?_
  intro s; unfold coreStep; cases lowV s <;> rfl

private theorem CorePolyT_out : PolyT coreOut := by
  have h := CorePolyT_lowV
  refine (show PolyT fun s : CoreSt => (lowV s).elim (some s) (fun _ => none) by fun_prop).congr ?_
  intro s; unfold coreOut; cases lowV s <;> rfl

/-- **H20a.** -/
theorem coreM_isPolyT : Nonempty (IsPolyT coreM) := by
  have he := CorePolyT_endpts
  have hi : PolyT fun a : CG × ℕ => ((a.2, endpts a.1.2, a.1.2) : CoreSt) := by fun_prop
  exact ⟨@IsPolyT.mk _ _ _ _ coreM (inferInstanceAs (Enc CoreSt)) (inferInstanceAs (Carried CoreSt))
    hi CorePolyT_step CorePolyT_out⟩

private theorem CorePolyT_idxIn : PolyT fun p : List ℕ × ℕ => idxIn p.1 p.2 := by
  unfold idxIn; fun_prop

private theorem CorePolyT_bruteOK : PolyT fun p : CoreSt × ℕ => bruteOK p.1 p.2 := by
  have hi := CorePolyT_idxIn
  have ha : PolyT fun q : (CoreSt × ℕ) × (ℕ × ℕ) => colOf q.1.1 q.1.2 q.2.1 := by
    unfold colOf; fun_prop
  have hb : PolyT fun q : (CoreSt × ℕ) × (ℕ × ℕ) => colOf q.1.1 q.1.2 q.2.2 := by
    unfold colOf; fun_prop
  have h2 : PolyT fun q : (CoreSt × ℕ) × (ℕ × ℕ) => colOf q.1.1 q.1.2 q.2.1 != colOf q.1.1 q.1.2 q.2.2 := by
    fun_prop
  exact PolyT.all (f := fun p : CoreSt × ℕ => fun e : ℕ × ℕ => colOf p.1 p.2 e.1 != colOf p.1 p.2 e.2)
    (l := fun p : CoreSt × ℕ => p.1.2.2) h2 (by fun_prop)

private theorem CorePolyT_N : PolyT fun s : CoreSt => s.1 ^ s.2.1.length :=
  PolyT.pow_unary (by fun_prop) (Unary.of_length (by fun_prop))

/-- **H20b.** -/
theorem bruteM_isPolyT : Nonempty (IsPolyT bruteM) := by
  have : IsPolyT (Stepped.ofFun fun p : CoreSt × ℕ => bruteOK p.1 p.2) := IsPolyT.ofFun CorePolyT_bruteOK
  have : IsPolyT (Stepped.firstRange (fun s : CoreSt => s.1 ^ s.2.1.length)
      (Stepped.ofFun fun p : CoreSt × ℕ => bruteOK p.1 p.2) id) :=
    IsPolyT.firstRange CorePolyT_N PolyT.id'
  unfold bruteM
  exact ⟨IsPolyT.mapOut (by fun_prop)⟩

/-- **H20c.** -/
theorem largeM_isPolyT : Nonempty (IsPolyT largeM) := by
  obtain ⟨hc⟩ := coreM_isPolyT
  obtain ⟨hb⟩ := bruteM_isPolyT
  have : IsPolyT coreM := hc
  have : IsPolyT bruteM := hb
  have : IsPolyT (Stepped.mapIn (Prod.snd : (CG × ℕ) × CoreSt → CoreSt) bruteM) :=
    IsPolyT.mapIn PolyT.id'.snd
  unfold largeM
  exact ⟨IsPolyT.bind⟩

end RingCSP.Chrom
