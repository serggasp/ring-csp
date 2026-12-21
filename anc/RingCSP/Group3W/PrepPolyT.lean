module

public import RingCSP.Group3W.WMachDefs
public import RingCSP.Group3W.ParsePolyT
public import RingCSP.Group3.Decode
public import RingCSP.Main.MainPolyT
public import RingCSP.Front.OutPolyT
public import ToTuring.Lib.List3
public import ToTuring.Lib.Table
public import ToTuring.Lib.Unary
public import ToTuring.Lib.Nat2
public import ToTuring.Lib.Int

@[expose] public section

namespace RingCSP.Group3W

open Groundwork Groundwork.PolyT RingCSP.Front RingCSPSpecUniform RingCSP.Main

private theorem PrepPolyT_encNat : PolyT encNat := by
  unfold encNat
  have hb : PolyT fun k : ℕ => Nat.bits k := RingCSP.Front.natWord_polyT
  exact append (flatMap (f := fun _ (b : Bool) => [true, b]) (by fun_prop) hb) (by fun_prop)

private theorem PrepPolyT_encNats : PolyT encNats := by
  unfold encNats
  exact flatMap (f := fun _ (k : ℕ) => encNat k) (PrepPolyT_encNat.comp (by fun_prop)) (by fun_prop)

private theorem PrepPolyT_tabNats : PolyT tabNats := by
  unfold tabNats
  exact flatMap (f := fun _ (z : ℤ) => [if z < 0 then 1 else 0, z.natAbs])
    (cons' (ite' (decide_ltZ (by fun_prop) (const 0)) (const 1) (const 0))
      (cons' (natAbs (by fun_prop)) (const []))) (by fun_prop)

theorem wEnc_polyT : PolyT fun p : List ℕ × List ℤ => wEnc p.1 p.2 := by
  unfold wEnc
  have h : PolyT fun p : List ℕ × List ℤ => encNats (tabNats p.2) :=
    PrepPolyT_encNats.comp (PrepPolyT_tabNats.comp (by fun_prop))
  exact append (map (f := fun (p : List ℕ × List ℤ) (b : Bool) => (p.1.headD 0, b))
    (prodMk (headD (by fun_prop) (const 0)) (by fun_prop)) h)
    (map (f := fun _ (x : ℕ) => (x, true)) (by fun_prop) (by fun_prop))

private theorem PrepPolyT_len_getD (c : WCon) (C : List WCon) (hc : c ∈ C) :
    len (c.2.getD 0 0) ≤ len C + 5 := by
  have h1 : len c ≤ len C := len_le_of_mem hc
  have h2 : len c = len c.1 + len c.2 + 2 := len_pair c.1 c.2
  rw [List.getD_eq_getElem?_getD]
  cases h : c.2[0]? with
  | none => simp only [Option.getD_none]; rw [len_int]; simp
  | some v =>
    simp only [Option.getD_some]
    have : v ∈ c.2 := List.mem_of_getElem? h
    have := len_le_of_mem this
    omega

private theorem PrepPolyT_kapOf : PolyT kapOf := by
  have h : PolyT fun C : List WCon =>
      ((C.filter fun c => c.1.isEmpty).map fun c => c.2.getD 0 0).foldl (fun a e => a * e) 1 := by
    refine PolyT.foldl_add (g := fun _ (a e : ℤ) => a * e) (by fun_prop) (by fun_prop)
      (mulZ (by fun_prop) (by fun_prop)) ⟨fun n => n + 5, PB.add PB.id' (PB.const 5), ?_⟩
    intro C a e he
    simp only [List.mem_map, List.mem_filter] at he
    obtain ⟨c, ⟨hc, -⟩, rfl⟩ := he
    have h1 := PrepPolyT_len_getD c C hc
    have h2 : len (a * c.2.getD 0 0) ≤ len a + len (c.2.getD 0 0) := by
      have := len_mul_le a.natAbs (c.2.getD 0 0).natAbs
      rw [len_int, len_int, len_int, Int.natAbs_mul]
      rw [len_nat, len_nat, len_nat] at this
      omega
    show len (a * c.2.getD 0 0) ≤ len a + (len C + 5)
    omega
  refine h.congr fun C => ?_
  unfold kapOf
  rw [← List.prod_eq_foldl]

private theorem PrepPolyT_parse_le (l : List ℕ) : (parseW l).1 ≤ l.length :=
  (List.takeWhile_sublist _).length_le

private theorem PrepPolyT_ctOf {α : Type} [Enc α] {n : α → ℕ} {C : α → List WCon}
    (hn : Unary n) (hC : PolyT C) : PolyT fun x => ctOf (n x) (C x) := by
  unfold ctOf
  have hf : PolyT fun x => (C x).filter fun c => !c.1.isEmpty :=
    filter (f := fun _ (c : WCon) => !c.1.isEmpty) (by fun_prop) hC
  have h1 : PolyT fun x => ((C x).filter fun c => !c.1.isEmpty).map fun c => wEnc c.1 c.2 :=
    map (f := fun _ (c : WCon) => wEnc c.1 c.2) (wEnc_polyT.comp (by fun_prop)) hf
  have h2' : PolyT fun p : α × ℕ => wEnc [p.2] [1, 1] :=
    wEnc_polyT.comp (g := fun p : α × ℕ => ([p.2], [(1 : ℤ), 1]))
      (prodMk (cons' (by fun_prop) (const [])) (const ([(1 : ℤ), 1])))
  have h2 : PolyT fun x => (List.range (n x)).map fun y => wEnc [y] [1, 1] :=
    map (f := fun (_ : α) (y : ℕ) => wEnc [y] [1, 1]) h2' (range hn)
  have hk : PolyT fun x => kapOf (C x) := PrepPolyT_kapOf.comp hC
  have h3' : PolyT fun x => wEnc [n x] [kapOf (C x), 0] :=
    wEnc_polyT.comp (g := fun x => ([n x], [kapOf (C x), 0]))
      (prodMk (cons' (Unary.poly hn) (const [])) (cons' hk (cons' (const 0) (const []))))
  have h3 : PolyT fun x => [wEnc [n x] [kapOf (C x), 0]] := cons' h3' (const [])
  exact append (append h1 h2) h3

theorem wInOf_polyT (s : ℕ) : PolyT (wInOf s) := by
  have hD : PolyT fun w : List Bool => parseW (RingCSP.Group3.decNats w) :=
    parseW_polyT.comp RingCSP.Group3.decNats_polyT
  have hn : PolyT fun w : List Bool => (parseW (RingCSP.Group3.decNats w)).1 := hD.fst
  have hU : Unary fun w : List Bool => (parseW (RingCSP.Group3.decNats w)).1 :=
    Unary.of_le (Unary.of_length RingCSP.Group3.decNats_polyT) hn
      fun w => PrepPolyT_parse_le _
  have hU1 : Unary fun w : List Bool => (parseW (RingCSP.Group3.decNats w)).1 + 1 :=
    Unary.add hU (Unary.const 1)
  have hrep : PolyT fun w : List Bool => List.replicate ((parseW (RingCSP.Group3.decNats w)).1 + 1) () :=
    hU1
  have hτ : PolyT fun _ : List Bool => PaddedDescent.tauOf s := PolyT.const _
  have hF : PolyT fun w : List Bool => (parseW (RingCSP.Group3.decNats w)).2.1 := hD.snd.fst
  have hC : PolyT fun w : List Bool => (parseW (RingCSP.Group3.decNats w)).2.2 := hD.snd.snd
  have hSp : PolyT fun w : List Bool => spIn s ((parseW (RingCSP.Group3.decNats w)).1 + 1)
      (parseW (RingCSP.Group3.decNats w)).2.1 :=
    prodMk (prodMk hτ hrep) hF
  have hM : PolyT fun w : List Bool => 2 ^ (2 * w.length + 2) :=
    two_pow (Unary.add (Unary.mul (Unary.const 2) (Unary.of_length (PolyT.id'))) (Unary.const 2))
  unfold wInOf
  exact prodMk hSp (prodMk (PrepPolyT_ctOf hU hC) hM)

theorem wFin_polyT : PolyT wFin := by
  unfold wFin liftZ
  have hM : PolyT fun p : WIn × ℕ => p.1.2.2 := by fun_prop
  have hr : PolyT fun p : WIn × ℕ => p.2 % p.1.2.2 := mod (by fun_prop) hM
  exact ite' (decide_lt (mul (const 2) hr) hM) (natCast hr) (subZ (natCast hr) (natCast hM))

end RingCSP.Group3W
