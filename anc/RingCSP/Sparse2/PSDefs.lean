module

public import RingCSP.Sparse2.PPDefs
public import RingCSP.ContSp.KSDefs

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree RingCSP.Cont

/-- The data `(pad, I, d, j, ρ, Pn, PN, flL)`. -/
abbrev PSD : Type := List Unit × PI × ℕ × ℕ × ℕ × ℕ × ℕ × List Bool

/-- The pad. -/
def psPad (D : PSD) : List Unit := D.1
/-- The instance. -/
def psI (D : PSD) : PI := D.2.1
/-- `d`. -/
def psDd (D : PSD) : ℕ := D.2.2.1
/-- `j`. -/
def psJ (D : PSD) : ℕ := D.2.2.2.1
/-- `ρ`. -/
def psRho (D : PSD) : ℕ := D.2.2.2.2.1
/-- The least prime `> n`. -/
def psPn (D : PSD) : ℕ := D.2.2.2.2.2.1
/-- The least prime `> N`. -/
def psPN (D : PSD) : ℕ := D.2.2.2.2.2.2.1
/-- The field polynomial of `𝓛_{N,a,c}`. -/
def psFl (D : PSD) : List Bool := D.2.2.2.2.2.2.2

/-- `N = (dj)²`. -/
def psN (d j : ℕ) : ℕ := (d * j) ^ 2

/-- The natural `𝖽 = 2^{14} ⌈48 j/ρ⌉^d`. -/
def psDN (d j ρ : ℕ) : ℕ := 2 ^ 14 * ((48 * j + ρ - 1) / ρ) ^ d

/-- `𝖽` computed from the pad: `2^{14} ⌈48 j/ρ⌉^{min(d, |pad|)}` (equal to `psDN d j ρ` when
`d ≤ |pad|`). The machine `psStep` uses this form, so that every step is polynomial in the size of
its state (`psDN` alone has `≈ d` bits while `d` is given in binary).
Change of 2026-12-18 (version 1 of this file). -/
def psDNP (pad : List Unit) (d j ρ : ℕ) : ℕ :=
  (pad.take d).foldl (fun a _ => (48 * j + ρ - 1) / ρ * a) (2 ^ 14)

/-- The context of `𝓛_{N, dρ, d(j−ρ)}`. -/
def psLc (D : PSD) : LCtx :=
  (psPad D, psN (psDd D) (psJ D), psDd D * psRho D, psDd D * (psJ D - psRho D), psPN D, psFl D)

/-- The number of hash entries `(Pn − 1) Pn`. -/
def psHL (D : PSD) : ℕ := (psPn D - 1) * psPn D

/-- The image list of the hash entry `hi` (ground set `[N]`). -/
def imgInst (I : PI) (N P hi : ℕ) : PI :=
  (N, piW I, (piSets I).map (fun A => (A.map (hashP P N hi)).dedup), piWt I)

/-- The preferred-packing context of the image list of `hi`. -/
def psPpCtx (D : PSD) (hi : ℕ) : PCtx :=
  (psPad D, imgInst (psI D) (psN (psDd D) (psJ D)) (psPn D) hi, psDd D, psPN D)

/-- The packings `Q_g` (pure). -/
def psQs (D : PSD) (hi : ℕ) : List (List ℕ) :=
  (lopListC (psLc D)).filterMap fun g => ppVal (psPpCtx D hi) (psRho D) g

/-- The family `𝒮` of the hash entry `hi`. -/
def psMem (D : PSD) (hi : ℕ) (S : Finset ℕ) : Bool :=
  decide (∀ T ∈ S.powerset, T.card ≤ psRho D → ∃ Q ∈ psQs D hi, T ⊆ Q.toFinset)

/-- The containers of the hash entry `hi`. -/
def psConts (D : PSD) (hi : ℕ) : List (Finset ℕ) :=
  contsSpec (piSets (psI D)).length (psRho D) (psDN (psDd D) (psJ D) (psRho D)) (psMem D hi)

/-- **The listed sets** (pure), hash index after hash index. -/
def psList (D : PSD) : List (List ℕ) :=
  (List.range (psHL D)).flatMap fun hi => (psConts D hi).map sortL

/-! ## Machines -/

variable {β γ : Type} [HasSize β] [HasSize γ]

/-- The context of the container search: data, hash index, accumulator. -/
abbrev PSC (γ : Type) : Type := PSD × ℕ × γ

/-- The membership oracle: is `q` inside some `Q_g`. -/
def psOM : Stepped (PSC γ × List ℕ) Bool :=
  lopFoldM (fun z : PSC γ × List ℕ => psLc z.1.1)
    (Stepped.bind
      (Stepped.mapIn (fun p : (PSC γ × List ℕ) × List ℕ => (psPpCtx p.1.1.1 p.1.1.2.1,
        psRho p.1.1.1, p.2)) ppM)
      (Stepped.ofFun fun r : ((PSC γ × List ℕ) × List ℕ) × Option (List ℕ) =>
        match r.2 with
        | some Q => r.1.1.2.all Q.contains
        | none => false))
    (fun acc b => acc || b) (fun _ => false)

/-- One hash index: the containers of its image list, folded into the accumulator. -/
def psStep (B : Stepped (PSC γ × List ℕ) β) (g : γ → β → γ) :
    Stepped (PSC γ) (PSC γ ⊕ γ) :=
  Stepped.branch (fun s : PSC γ => if s.2.1 < psHL s.1 then Sum.inl s else Sum.inr s.2.2)
    (Stepped.bind
      (Stepped.mapIn (fun s : PSC γ =>
          (s, ((piSets (psI s.1)).length, psRho s.1,
            psDNP (psPad s.1) (psDd s.1) (psJ s.1) (psRho s.1))))
        (contFoldSM psOM B g fun x : PSC γ => x.2.2))
      (Stepped.ofFun fun p : PSC γ × γ => (Sum.inl (p.1.1, p.1.2.1 + 1, p.2) : PSC γ ⊕ γ)))
    (Stepped.ofFun (Sum.inr : γ → PSC γ ⊕ γ))

/-- **The fold over the listed sets**: on `(D, acc₀)`. -/
def psFoldM (B : Stepped (PSC γ × List ℕ) β) (g : γ → β → γ) : Stepped (PSD × γ) γ :=
  Stepped.mapIn (fun z : PSD × γ => ((z.1, 0, z.2) : PSC γ)) (whileM (psStep B g))

/-! ## The machine of `PropPackingSparsifyTM` -/

/-- The body that returns the container as an increasing list. -/
def sortB : Stepped (PSC (ℕ × ℕ × Option (List ℕ)) × List ℕ) (List ℕ) :=
  Stepped.ofFun fun p => p.2.insertionSort (· ≤ ·)

/-- The pad length: `𝓛_{N, dρ, ·}` and the preferred packings on `[N]`. -/
def psPadLen (N d ρ : ℕ) : ℕ := N + 4 * (Nat.clog 2 N + d * ρ) + 1

/-- The reachable data: the instance has nonempty sets of at most `d` elements in `[n]`, `d ≥ 1`,
`1 ≤ ρ`, `2ρ ≤ j ≤ m`, a long pad, the two primes and the field. (The cost hypothesis
`log₂(dj) ≤ ρ` is separate.) -/
def PSDOK (D : PSD) : Prop :=
  PIOK (psI D) (psDd D) ∧ 1 ≤ psDd D ∧ 1 ≤ psRho D ∧ 2 * psRho D ≤ psJ D ∧
    psJ D ≤ (piSets (psI D)).length ∧
    psPadLen (psN (psDd D) (psJ D)) (psDd D) (psRho D) ≤ (psPad D).length ∧
    psPn D = leastPrimeAbove (piN (psI D)) ∧ psPN D = leastPrimeAbove (psN (psDd D) (psJ D)) ∧
    psFl D = fieldOf (lMu (psN (psDd D) (psJ D)) (psDd D * psRho D))

/-- The data that `psCoreM` builds from `(d, j, ρ, I)` (`d' = min(d, n)`). -/
def psDv (d j ρ : ℕ) (I : PI) : PSD :=
  (List.replicate (psPadLen (psN (min d (piN I)) j) (min d (piN I)) ρ) (), I, min d (piN I), j, ρ,
    leastPrimeAbove (piN I), leastPrimeAbove (psN (min d (piN I)) j),
    fieldOf (lMu (psN (min d (piN I)) j) (min d (piN I) * ρ)))

/-- The input `(d, j, ρ, i, I)` from the word `encNats (d :: j :: ρ :: i :: I.nats)`. -/
def psPre (x : List Bool) : ℕ × ℕ × ℕ × ℕ × PI :=
  let l := RingCSP.Group3.decNats x
  (l.headD 0, l.getD 1 0, l.getD 2 0, l.getD 3 0, parseSC (l.drop 4))

/-- `j > m`: no `j`-packing, nothing is listed. -/
def psTriv (z : ℕ × ℕ × ℕ × ℕ × PI) : Unit ⊕ (ℕ × ℕ × ℕ × ℕ × PI) :=
  if (piSets z.2.2.2.2).length < z.2.1 then .inl () else .inr z

/-- `d' = min(d, n)`. -/
def psD (z : ℕ × ℕ × ℕ × ℕ × PI) : ℕ := min z.1 (piN z.2.2.2.2)

/-- The input of the prime `PN`. -/
def psNin (z : ℕ × ℕ × ℕ × ℕ × PI) : ℕ := psN (psD z) z.2.1 + 1

/-- The core of `psTopM`. -/
def psCoreM : Stepped (ℕ × ℕ × ℕ × ℕ × PI) (Option (List ℕ)) :=
  Stepped.branch psTriv (Stepped.ofFun fun _ : Unit => (none : Option (List ℕ)))
    (Stepped.bind
      (RingCSP.Cont.Pack.unaryM fun z : ℕ × ℕ × ℕ × ℕ × PI =>
        psPadLen (psN (psD z) z.2.1) (psD z) z.2.2.1)
      (Stepped.bind (Stepped.mapIn (fun q : (ℕ × ℕ × ℕ × ℕ × PI) × List Unit =>
          piN q.1.2.2.2.2 + 1) primeFromM)
        (Stepped.bind (Stepped.mapIn (fun q : ((ℕ × ℕ × ℕ × ℕ × PI) × List Unit) × ℕ =>
            psNin q.1.1) primeFromM)
          (Stepped.bind (Stepped.mapIn (fun q : (((ℕ × ℕ × ℕ × ℕ × PI) × List Unit) × ℕ) × ℕ =>
              (q.1.1.2, lMu (psN (psD q.1.1.1) q.1.1.1.2.1) (psD q.1.1.1 * q.1.1.1.2.2.1))) fieldM)
            (Stepped.mapOut
              (Stepped.mapIn (fun q : ((((ℕ × ℕ × ℕ × ℕ × PI) × List Unit) × ℕ) × ℕ) × List Bool =>
                (((q.1.1.1.2, q.1.1.1.1.2.2.2.2, psD q.1.1.1.1, q.1.1.1.1.2.1, q.1.1.1.1.2.2.1,
                    q.1.1.2, q.1.2, q.2) : PSD), ((q.1.1.1.1.2.2.2.1, 0, none) : ℕ × ℕ × Option (List ℕ))))
                (psFoldM sortB pickUpd))
              fun r => r.2.2)))))

/-- **The machine of `PropPackingSparsifyTM`.** -/
def psTopM : Stepped (List Bool) (List Bool) :=
  Stepped.mapOut (Stepped.mapIn psPre psCoreM) optListWord

end RingCSP.Sparse2
