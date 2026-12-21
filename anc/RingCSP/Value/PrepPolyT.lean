module

public import RingCSP.Value.ParsePolyT
public import RingCSP.Group3.Decode
public import RingCSP.Unif.UPEmPolyT

@[expose] public section

namespace RingCSP.Value

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Unif RingCSP.Rcsp Groundwork

open Groundwork.PolyT

private theorem PrepPolyT_domL : PolyT fun q : List ℕ × ℕ => domL q.1 q.2 := by
  unfold domL
  exact getD (by fun_prop) (by fun_prop) (const 1)

private theorem PrepPolyT_effScope : PolyT fun q : List ℕ × List ℕ => effScope q.1 q.2 := by
  unfold effScope
  exact filter (f := fun (q : List ℕ × List ℕ) (x : ℕ) => decide (2 ≤ domL q.1 x))
    (decide_le (const 2) (PrepPolyT_domL.comp (g := fun p : (List ℕ × List ℕ) × ℕ => (p.1.1, p.2))
      (by fun_prop))) (by fun_prop)

private theorem PrepPolyT_isConst : PolyT fun q : List ℕ × VCon => isConst q.1 q.2 := by
  unfold isConst
  exact isEmpty (PrepPolyT_effScope.comp (g := fun q : List ℕ × VCon => (q.1, q.2.1)) (by fun_prop))

private theorem PrepPolyT_kapV : PolyT fun q : ℕ × List ℕ × List VCon => kapV q.1 q.2.1 q.2.2 := by
  unfold kapV
  have hf : PolyT fun q : ℕ × List ℕ × List VCon => q.2.2.filter (isConst q.2.1) :=
    filter (f := fun (q : ℕ × List ℕ × List VCon) (c : VCon) => isConst q.2.1 c)
      (PrepPolyT_isConst.comp (g := fun p : (ℕ × List ℕ × List VCon) × VCon => (p.1.2.1, p.2))
        (by fun_prop)) (by fun_prop)
  exact sum (map (f := fun (q : ℕ × List ℕ × List VCon) (c : VCon) => min (c.2.getD 0 0) q.1)
    (min' (getD (by fun_prop) (const 0) (const 0)) (by fun_prop)) hf)

private theorem PrepPolyT_remV : PolyT fun q : ℕ × List ℕ × List VCon => remV q.1 q.2.1 q.2.2 := by
  unfold remV capT
  have hp : PolyT fun p : (ℕ × List ℕ × List VCon) × VCon =>
      (!isConst p.1.2.1 p.2 && p.2.2.any (· != 0)) :=
    and' (not' (PrepPolyT_isConst.comp
      (g := fun p : (ℕ × List ℕ × List VCon) × VCon => (p.1.2.1, p.2)) (by fun_prop)))
      (any (f := fun (p : (ℕ × List ℕ × List VCon) × VCon) (v : ℕ) => v != 0)
        (bne' (by fun_prop) (const 0)) (by fun_prop))
  have hf : PolyT fun q : ℕ × List ℕ × List VCon =>
      q.2.2.filter fun c => !isConst q.2.1 c && c.2.any (· != 0) :=
    filter (f := fun (q : ℕ × List ℕ × List VCon) (c : VCon) => !isConst q.2.1 c && c.2.any (· != 0))
      hp (by fun_prop)
  have hg : PolyT fun p : (ℕ × List ℕ × List VCon) × VCon =>
      (effScope p.1.2.1 p.2.1, p.2.2.map fun v => min v p.1.1) :=
    prodMk (PrepPolyT_effScope.comp (g := fun p : (ℕ × List ℕ × List VCon) × VCon => (p.1.2.1, p.2.1))
      (by fun_prop))
      (map (f := fun (p : (ℕ × List ℕ × List VCon) × VCon) (v : ℕ) => min v p.1.1)
        (min' (by fun_prop) (by fun_prop)) (by fun_prop))
  exact map (f := fun (q : ℕ × List ℕ × List VCon) (c : VCon) =>
    (effScope q.2.1 c.1, c.2.map fun v => min v q.1)) hg hf

private theorem PrepPolyT_tabLenMax : PolyT tabLenMax := by
  unfold tabLenMax
  have hl : PolyT fun R : List VCon => R.map fun c => c.2.length :=
    map (f := fun (_ : List VCon) (c : VCon) => c.2.length) (by fun_prop) (by fun_prop)
  obtain ⟨t, ht, -, hlt⟩ := len_bound hl
  refine foldr_add (g := fun _ (e c : ℕ) => max e c) hl (const 0) (max' (by fun_prop) (by fun_prop))
    ⟨t, ht, fun R c e he => ?_⟩
  have h1 := (len_le_of_mem he).trans (hlt R)
  rcases le_total e c with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

private theorem PrepPolyT_kvars : PolyT fun q : List ℕ × List VCon => kvars q.1 q.2 := by
  unfold kvars
  have hp : PolyT fun p : (List ℕ × List VCon) × ℕ => p.1.2.any fun c => c.1.contains p.2 :=
    any (f := fun (p : (List ℕ × List VCon) × ℕ) (c : VCon) => c.1.contains p.2)
      (contains (by fun_prop) (by fun_prop)) (by fun_prop)
  exact filter (f := fun (q : List ℕ × List VCon) (x : ℕ) => q.2.any fun c => c.1.contains x) hp
    (range (Unary.of_length (by fun_prop)))

private theorem PrepPolyT_ofRep {α : Type} [Enc α] {g : α → SData} (h : PolyT fun x => (g x).rep) :
    PolyT g :=
  PolyT.of_wd h id (fun _ => rfl) (fun _ => rfl)

private theorem PrepPolyT_dom {α : Type} [Enc α] {g : α → SData} (h : PolyT g) :
    PolyT fun x => (g x).dom := by
  have hrep : PolyT fun sd : SData => sd.rep :=
    PolyT.of_wd (f := fun r : SDataRep => r) (by fun_prop) SData.rep (fun _ => rfl) (fun _ => rfl)
  have h2 : PolyT fun sd : SData => sd.dom := (fst (snd (snd hrep))).congr fun _ => rfl
  exact h2.comp h

private theorem PrepPolyT_sdV : PolyT fun q : List ℕ × List VCon => sdV q.1 q.2 := by
  have hX : PolyT fun q : List ℕ × List VCon => kvars q.1 q.2 := PrepPolyT_kvars
  have hsc : PolyT fun q : List ℕ × List VCon =>
      q.2.map fun c => (List.range (kvars q.1 q.2).length).filter
        fun i => c.1.contains ((kvars q.1 q.2).getD i 0) := by
    refine map (f := fun (q : List ℕ × List VCon) (c : VCon) => (List.range (kvars q.1 q.2).length).filter
        fun i => c.1.contains ((kvars q.1 q.2).getD i 0)) ?_ (by fun_prop)
    have hX' : PolyT fun p : (List ℕ × List VCon) × VCon => kvars p.1.1 p.1.2 := hX.comp (g := fun p : (List ℕ × List VCon) × VCon => p.1) (by fun_prop)
    exact filter (f := fun (p : (List ℕ × List VCon) × VCon) (i : ℕ) =>
        p.2.1.contains ((kvars p.1.1 p.1.2).getD i 0))
      (contains (getD (hX'.comp (g := fun p : ((List ℕ × List VCon) × VCon) × ℕ => p.1) (by fun_prop)) (by fun_prop) (const 0)) (by fun_prop))
      (range (Unary.of_length hX'))
  have hrep : PolyT fun q : List ℕ × List VCon => (sdV q.1 q.2).rep := by
    unfold sdV SData.rep
    exact prodMk (length hX) (prodMk (length (by fun_prop))
      (prodMk (map (f := fun (q : List ℕ × List VCon) (x : ℕ) => domL q.1 x)
        (PrepPolyT_domL.comp (g := fun p : (List ℕ × List VCon) × ℕ => (p.1.1, p.2)) (by fun_prop))
        hX) hsc))
  exact PrepPolyT_ofRep hrep

/-- **V11.** -/
theorem vPrepT_polyT : PolyT vPrepT := by
  have hk : PolyT fun p : ℕ × VT => kapV p.1 p.2.2.1 p.2.2.2 :=
    PrepPolyT_kapV.comp (g := fun p : ℕ × VT => (p.1, p.2.2.1, p.2.2.2)) (by fun_prop)
  have hh : PolyT fun p : ℕ × VT => p.1 - kapV p.1 p.2.2.1 p.2.2.2 := sub (by fun_prop) hk
  have hR : PolyT fun p : ℕ × VT => remV (p.1 - kapV p.1 p.2.2.1 p.2.2.2) p.2.2.1 p.2.2.2 :=
    PrepPolyT_remV.comp (g := fun p : ℕ × VT => (p.1 - kapV p.1 p.2.2.1 p.2.2.2, p.2.2.1, p.2.2.2))
      (prodMk hh (by fun_prop))
  have hsd : PolyT fun p : ℕ × VT =>
      sdV p.2.2.1 (remV (p.1 - kapV p.1 p.2.2.1 p.2.2.2) p.2.2.1 p.2.2.2) :=
    PrepPolyT_sdV.comp (g := fun p : ℕ × VT =>
      (p.2.2.1, remV (p.1 - kapV p.1 p.2.2.1 p.2.2.2) p.2.2.1 p.2.2.2)) (prodMk (by fun_prop) hR)
  have hK : PolyT fun p : ℕ × VT =>
      KV (sdV p.2.2.1 (remV (p.1 - kapV p.1 p.2.2.1 p.2.2.2) p.2.2.1 p.2.2.2)) := by
    unfold KV
    have hd : PolyT fun p : ℕ × VT =>
        (sdV p.2.2.1 (remV (p.1 - kapV p.1 p.2.2.1 p.2.2.2) p.2.2.1 p.2.2.2)).dom :=
      PrepPolyT_dom hsd
    exact add (sum (map (f := fun _ (x : ℕ) => Nat.size x) (size' (by fun_prop)) hd)) (const 1)
  have hN : PolyT fun p : ℕ × VT =>
      NV (KV (sdV p.2.2.1 (remV (p.1 - kapV p.1 p.2.2.1 p.2.2.2) p.2.2.1 p.2.2.2)))
        (remV (p.1 - kapV p.1 p.2.2.1 p.2.2.2) p.2.2.1 p.2.2.2).length
        (p.1 - kapV p.1 p.2.2.1 p.2.2.2) := by
    unfold NV
    exact mul hK (add (mul (length hR) hh) (const 1))
  have h : PolyT fun p : ℕ × VT =>
      if p.1 ≤ kapV p.1 p.2.2.1 p.2.2.2 then (Sum.inl true : Bool ⊕ VPrep) else
      if (remV (p.1 - kapV p.1 p.2.2.1 p.2.2.2) p.2.2.1 p.2.2.2).isEmpty then Sum.inl false
      else if tabLenMax (remV (p.1 - kapV p.1 p.2.2.1 p.2.2.2) p.2.2.1 p.2.2.2) *
          (p.1 - kapV p.1 p.2.2.1 p.2.2.2) ≤ (remV (p.1 - kapV p.1 p.2.2.1 p.2.2.2) p.2.2.1 p.2.2.2).length
        then Sum.inl true
      else Sum.inr (sdV p.2.2.1 (remV (p.1 - kapV p.1 p.2.2.1 p.2.2.2) p.2.2.1 p.2.2.2),
        remV (p.1 - kapV p.1 p.2.2.1 p.2.2.2) p.2.2.1 p.2.2.2, p.2.2.1,
        KV (sdV p.2.2.1 (remV (p.1 - kapV p.1 p.2.2.1 p.2.2.2) p.2.2.1 p.2.2.2)),
        p.1 - kapV p.1 p.2.2.1 p.2.2.2,
        NV (KV (sdV p.2.2.1 (remV (p.1 - kapV p.1 p.2.2.1 p.2.2.2) p.2.2.1 p.2.2.2)))
          (remV (p.1 - kapV p.1 p.2.2.1 p.2.2.2) p.2.2.1 p.2.2.2).length
          (p.1 - kapV p.1 p.2.2.1 p.2.2.2)) :=
    ite' (decide_le (f := fun p : ℕ × VT => p.1) (by fun_prop) hk)
    (const (Sum.inl true : Bool ⊕ VPrep))
    (ite' (decide_eq_true (isEmpty hR)) (const (Sum.inl false : Bool ⊕ VPrep))
      (ite' (decide_le (mul (PrepPolyT_tabLenMax.comp (g := fun p : ℕ × VT =>
        remV (p.1 - kapV p.1 p.2.2.1 p.2.2.2) p.2.2.1 p.2.2.2) hR) hh) (length hR))
        (const (Sum.inl true : Bool ⊕ VPrep))
        (inr' (prodMk hsd (prodMk hR (prodMk (by fun_prop) (prodMk hK (prodMk hh hN))))))))
  exact h.congr fun p => rfl

/-- **V11.** -/
theorem vSel_polyT : PolyT vSel :=
  vPrepT_polyT.comp (parseV_polyT.comp RingCSP.Group3.decNats_polyT)

private theorem PrepPolyT_encNats : PolyT encNats := by
  have h1 : PolyT encNat := by
    unfold encNat
    exact append (flatMap (f := fun _ (b : Bool) => [true, b]) (by fun_prop) (bits id'))
      (by fun_prop)
  unfold encNats
  exact flatMap (f := fun _ (k : ℕ) => encNat k) (h1.comp (by fun_prop)) (by fun_prop)

private theorem PrepPolyT_sdNats : PolyT sdNats := by
  have hrep : PolyT fun sd : SData => sd.rep :=
    PolyT.of_wd (f := fun r : SDataRep => r) (by fun_prop) SData.rep (fun _ => rfl) (fun _ => rfl)
  have h : PolyT fun r : SDataRep =>
      [r.1, r.2.1] ++ r.2.2.1 ++ (r.2.2.2.map fun s => s.length :: s).flatten :=
    append (append (cons' (by fun_prop) (cons' (by fun_prop) (const []))) (by fun_prop))
      (flatten (map (f := fun _ (s : List ℕ) => s.length :: s) (cons' (length (by fun_prop))
        (by fun_prop)) (by fun_prop)))
  exact (h.comp hrep).congr fun _ => rfl

/-- **V11.** -/
theorem vWord_polyT : PolyT vWord := by
  unfold vWord VPrep.sd
  exact PrepPolyT_encNats.comp (PrepPolyT_sdNats.comp (by fun_prop))

end RingCSP.Value
