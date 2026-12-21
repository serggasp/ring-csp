module

public import RingCSP.Sparse3.ADefs
public import RingCSP.Sparse3.HMIsPoly
public import RingCSP.OS.PolyNorm

@[expose] public section

namespace RingCSP.Sparse3

open Groundwork RingCSPSpecOaiSparsify RingCSPSpecSparsify2 RingCSP.Sparse2 RingCSPSpecUniform

open Groundwork.PolyT

@[fun_prop] theorem APolyT_litNat : PolyT fun l : Lit => litNat l :=
  RingCSP.OS.PolyNorm_litNat_polyT

@[fun_prop] theorem APolyT_canonL : PolyT fun e : List ℕ => canonL e :=
  HMPolySet_canonL

@[fun_prop] theorem APolyT_hdedup : PolyT fun F : List (List ℕ) => hdedup F :=
  HMPolySet_hdedup

@[fun_prop] theorem APolyT_natLit : PolyT fun m : ℕ => natLit m := by
  unfold natLit; fun_prop

@[fun_prop] theorem APolyT_negL : PolyT fun m : ℕ => negL m := by
  unfold negL; fun_prop

@[fun_prop] theorem APolyT_complL : PolyT fun e : List ℕ => complL e := by
  unfold complL; fun_prop

theorem APolyT_cnfNats : PolyT fun p : ℕ × CNF => cnfNats p.1 p.2 := by
  unfold cnfNats; fun_prop

@[fun_prop] theorem APolyT_cnfOptNats : PolyT fun p : ℕ × Option CNF => cnfOptNats p.1 p.2 := by
  have hc : PolyT fun q : (ℕ × Option CNF) × CNF => cnfNats q.1.1 q.2 :=
    PolyT.comp (g := fun q : (ℕ × Option CNF) × CNF => (q.1.1, q.2)) APolyT_cnfNats (by fun_prop)
  have h : PolyT fun p : ℕ × Option CNF => (p.2).elim ([] : List ℕ) (fun G => cnfNats p.1 G) :=
    optionElim (o := fun p : ℕ × Option CNF => p.2) (d := fun _ => ([] : List ℕ))
      (f := fun (p : ℕ × Option CNF) (G : CNF) => cnfNats p.1 G) (by fun_prop) (by fun_prop) hc
  refine h.congr fun p => ?_
  rcases p with ⟨n, _ | G⟩ <;> rfl

@[fun_prop] theorem APolyT_normF : PolyT normF := by
  unfold normF; fun_prop

@[fun_prop] theorem APolyT_cnfOfPair : PolyT cnfOfPair := by
  unfold cnfOfPair; fun_prop

theorem APolyT_aDecL : PolyT fun l : List ℕ =>
    (l.headD 0, l.getD 1 0, l.getD 2 0, (parseHG (l.drop 3)).map fun e => e.map natLit) := by
  have hp : PolyT fun l : List ℕ => parseHG (l.drop 3) :=
    HMPolyEnum_parseHG.comp (by fun_prop)
  have hq : PolyT fun l : List ℕ => (parseHG (l.drop 3)).map fun e => e.map natLit :=
    PolyT.map (f := fun (_ : List ℕ) (e : List ℕ) => e.map natLit)
      (l := fun l : List ℕ => parseHG (l.drop 3)) (by fun_prop) hp
  fun_prop

theorem APolyT_aDec : PolyT aDec := by
  have h := APolyT_aDecL.comp (RingCSP.Group3.decNats_polyT)
  unfold aDec
  exact h

theorem APolyT_aCase (k : ℕ) : PolyT (aCase k) := by
  unfold aCase; fun_prop

theorem APolyT_aSmall : PolyT aSmall := by
  unfold aSmall; fun_prop

theorem APolyT_litHGP : PolyT fun x : List Unit × ℕ × CNF => litHGP x.1 x.2.1 x.2.2 := by
  have hr : PolyT fun p : List Unit × ℕ => rangeP p.1 p.2 := HMPolySet_rangeP
  have hRg : PolyT fun x : List Unit × ℕ × CNF => (x.1, x.2.1) := by fun_prop
  have hR : PolyT fun x : List Unit × ℕ × CNF => (rangeP x.1 x.2.1).map fun v => [2 * v, 2 * v + 1] :=
    PolyT.map (f := fun (_ : List Unit × ℕ × CNF) (v : ℕ) => [2 * v, 2 * v + 1])
      (l := fun x : List Unit × ℕ × CNF => rangeP x.1 x.2.1) (by fun_prop) (hr.comp hRg)
  have hF : PolyT fun x : List Unit × ℕ × CNF => x.2.2.map fun C => C.map litNat := by
    fun_prop
  unfold litHGP
  exact PolyT.append hF hR

theorem APolyT_aHsIn (k : ℕ) : PolyT (aHsIn k) := by
  have hr : PolyT fun x : List Unit × ℕ × CNF => litHGP x.1 x.2.1 x.2.2 := APolyT_litHGP
  have hL : PolyT fun q : AIn × List Unit => litHGP q.2 q.1.2.2.1 q.1.2.2.2 :=
    hr.comp (g := fun q : AIn × List Unit => (q.2, q.1.2.2.1, q.1.2.2.2)) (by fun_prop)
  have hP : PolyT fun q : AIn × List Unit => pow2P q.2 (q.1.1 + 1) :=
    LPolyT_pow2P.comp (g := fun q : AIn × List Unit => (q.2, q.1.1 + 1)) (by fun_prop)
  unfold aHsIn
  fun_prop

theorem APolyT_aOut (k : ℕ) : PolyT (aOut k) := by
  unfold aOut; fun_prop

theorem APolyT_aBig (k : ℕ) : Nonempty (IsPolyT (aBigM k)) := by
  obtain ⟨hC⟩ := HMIsPoly_hsCoreM
  obtain ⟨hU⟩ := S2Basic_unaryM_isPolyT (N := fun z : AIn => z.2.2.1 + z.1 + 2) (by fun_prop)
  have hH : IsPolyT (Stepped.mapIn (aHsIn k) hsCoreM) := IsPolyT.mapIn (APolyT_aHsIn k)
  have hO : IsPolyT (Stepped.ofFun (aOut k)) := IsPolyT.ofFun (APolyT_aOut k)
  have hN : IsPolyT (Stepped.bind (Stepped.mapIn (aHsIn k) hsCoreM) (Stepped.ofFun (aOut k))) :=
    IsPolyT.bind
  unfold aBigM
  exact ⟨IsPolyT.bind⟩

theorem APolyT_main (k : ℕ) : Nonempty (IsPolyT (lemAM k)) := by
  obtain ⟨hB⟩ := APolyT_aBig k
  have hS : IsPolyT (Stepped.ofFun aSmall) := IsPolyT.ofFun APolyT_aSmall
  have hE : IsPolyT (Stepped.ofFun fun _ : AIn => ([] : List ℕ)) := IsPolyT.ofFun (by fun_prop)
  have hI : IsPolyT (Stepped.branch id (Stepped.ofFun fun _ : AIn => ([] : List ℕ)) (aBigM k)) :=
    IsPolyT.branch (by fun_prop)
  have hBr : IsPolyT (Stepped.branch (aCase k) (Stepped.ofFun aSmall)
      (Stepped.branch id (Stepped.ofFun fun _ : AIn => ([] : List ℕ)) (aBigM k))) :=
    IsPolyT.branch (APolyT_aCase k)
  have hIn : IsPolyT (Stepped.mapIn aDec (Stepped.branch (aCase k) (Stepped.ofFun aSmall)
      (Stepped.branch id (Stepped.ofFun fun _ : AIn => ([] : List ℕ)) (aBigM k)))) :=
    IsPolyT.mapIn APolyT_aDec
  unfold lemAM
  exact ⟨IsPolyT.mapOut RingCSP.OS.encNats_polyT⟩

end RingCSP.Sparse3
