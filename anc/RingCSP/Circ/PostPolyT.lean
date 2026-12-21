module

public import RingCSP.Circ.MDefs
public import RingCSP.Circ.ParsePolyT

@[expose] public section

namespace RingCSP.Circ

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCircuits RingCSPSpecHamSparse RingCSP.Unif RingCSP.Value RingCSP.Cont RingCSP.Rcsp Groundwork

/-! ### The word of the emitter -/

private theorem P3_encNats : PolyT encNats := by
  have h1 : PolyT encNat := by
    unfold encNat
    exact PolyT.append (PolyT.flatMap (f := fun _ (b : Bool) => [true, b]) (by fun_prop)
      (PolyT.bits PolyT.id')) (by fun_prop)
  unfold encNats
  exact PolyT.flatMap (f := fun _ (k : ℕ) => encNat k) (h1.comp (by fun_prop)) (by fun_prop)

private theorem P3_sdNats : PolyT sdNats := by
  have hrep : PolyT fun sd : SData => sd.rep :=
    PolyT.of_wd (f := fun r : SDataRep => r) (by fun_prop) SData.rep (fun _ => rfl) (fun _ => rfl)
  have h : PolyT fun r : SDataRep =>
      [r.1, r.2.1] ++ r.2.2.1 ++ (r.2.2.2.map fun s => s.length :: s).flatten :=
    PolyT.append (PolyT.append (PolyT.cons' (by fun_prop) (PolyT.cons' (by fun_prop) (PolyT.const [])))
      (by fun_prop))
      (PolyT.flatten (PolyT.map (f := fun _ (s : List ℕ) => s.length :: s)
        (PolyT.cons' (PolyT.length (by fun_prop)) (by fun_prop)) (by fun_prop)))
  exact (h.comp hrep).congr fun _ => rfl

theorem cWord_polyT : PolyT cWord := by
  unfold cWord CPrep.sd
  exact P3_encNats.comp (P3_sdNats.comp (PolyT.fst PolyT.id'))

/-! ### Extraction -/

private theorem P3_zcode_polyT : PolyT fun z : ℤ => zcode z := by
  unfold zcode
  refine PolyT.ite' (c := fun z : ℤ => 0 ≤ z) ?_ ?_ ?_
  · exact PolyT.decide_leZ (PolyT.const 0) PolyT.id'
  · exact PolyT.mul (PolyT.const 2) (PolyT.natAbs PolyT.id')
  · exact PolyT.sub (PolyT.mul (PolyT.const 2) (PolyT.natAbs PolyT.id')) (PolyT.const 1)

/-- The projections of a prepared datum `CPrep × ℕ`. -/
private theorem P3_K_polyT : PolyT fun q : CPrep × ℕ => q.1.K :=
  PolyT.length (l := fun q : CPrep × ℕ => q.1.2.2.1) (by fun_prop)

private theorem P3_D_polyT : PolyT fun q : CPrep × ℕ => q.1.D :=
  PolyT.length (l := fun q : CPrep × ℕ => q.1.2.2.2.1) (by fun_prop)

private theorem P3_Ku : Unary fun q : CPrep × ℕ => q.1.K :=
  Unary.of_length (w := fun q : CPrep × ℕ => q.1.2.2.1) (by fun_prop)

private theorem P3_Du : Unary fun q : CPrep × ℕ => q.1.D :=
  Unary.of_length (w := fun q : CPrep × ℕ => q.1.2.2.2.1) (by fun_prop)

private theorem P3_Du1 : Unary fun q : CPrep × ℕ => q.1.D + 1 :=
  Unary.add P3_Du (Unary.const 1)

private theorem P3_Nu : Unary fun q : CPrep × ℕ => q.1.N :=
  Unary.mul P3_Ku P3_Du1

/-- The shift `shiftC K D` as a sum of `D + 1` powers of two with exponents clamped at `D`
(the clamp is inactive on `e ∈ range (D + 1)`). -/
private theorem P3_shiftL_polyT :
    PolyT fun q : CPrep × ℕ => (List.range (q.1.D + 1)).map fun e =>
      2 ^ (q.1.K - 2 + q.1.K * min e q.1.D) := by
  have hKr : PolyT fun r : (CPrep × ℕ) × ℕ => r.1.1.K := P3_K_polyT.comp (PolyT.fst PolyT.id')
  have hDr : PolyT fun r : (CPrep × ℕ) × ℕ => r.1.1.D := P3_D_polyT.comp (PolyT.fst PolyT.id')
  have hEf : PolyT fun r : (CPrep × ℕ) × ℕ => r.1.1.K - 2 + r.1.1.K * min r.2 r.1.1.D :=
    PolyT.add (PolyT.sub hKr (PolyT.const 2))
      (PolyT.mul hKr (PolyT.min' (PolyT.snd PolyT.id') hDr))
  have hEu : Unary fun r : (CPrep × ℕ) × ℕ => r.1.1.K - 2 + r.1.1.K * min r.2 r.1.1.D := by
    refine Unary.of_le (Unary.mul (P3_Ku.comp (PolyT.fst PolyT.id'))
      (P3_Du1.comp (PolyT.fst PolyT.id'))) hEf fun r => ?_
    have h1 : r.1.1.K * min r.2 r.1.1.D ≤ r.1.1.K * r.1.1.D :=
      Nat.mul_le_mul_left _ (min_le_right _ _)
    calc r.1.1.K - 2 + r.1.1.K * min r.2 r.1.1.D ≤ r.1.1.K + r.1.1.K * r.1.1.D :=
          Nat.add_le_add (Nat.sub_le _ _) h1
      _ = r.1.1.K * (r.1.1.D + 1) := by ring
  have hF : PolyT fun r : (CPrep × ℕ) × ℕ => 2 ^ (r.1.1.K - 2 + r.1.1.K * min r.2 r.1.1.D) :=
    PolyT.two_pow hEu
  exact PolyT.map (f := fun (q : CPrep × ℕ) (e : ℕ) => 2 ^ (q.1.K - 2 + q.1.K * min e q.1.D))
    hF (PolyT.range P3_Du1)

private theorem P3_shift_polyT : PolyT fun q : CPrep × ℕ => shiftC q.1.K q.1.D := by
  refine (PolyT.sum P3_shiftL_polyT).congr fun q => ?_
  unfold shiftC
  congr 1
  refine List.map_congr_left fun e he => ?_
  rw [List.mem_range] at he
  rw [Nat.min_eq_left (by omega)]

/-- The digits of `(Z + shiftC) mod 2^N` as a list of natural numbers. -/
private theorem P3_digits_polyT :
    PolyT fun q : CPrep × ℕ => digitsK q.1.K q.1.D ((q.2 + shiftC q.1.K q.1.D) % 2 ^ q.1.N) := by
  have hW : PolyT fun q : CPrep × ℕ => (q.2 + shiftC q.1.K q.1.D) % 2 ^ q.1.N :=
    PolyT.mod (PolyT.add (PolyT.snd PolyT.id') P3_shift_polyT) (PolyT.two_pow P3_Nu)
  have hfun : PolyT fun p : (CPrep × ℕ) × ℕ =>
      ((p.1.2 + shiftC p.1.1.K p.1.1.D) % 2 ^ p.1.1.N) / 2 ^ (p.1.1.K * p.2) % 2 ^ p.1.1.K :=
    PolyT.mod
      (PolyT.div_pow (hW.comp (PolyT.fst PolyT.id')) (PolyT.const 2)
        (PolyT.mul (P3_K_polyT.comp (PolyT.fst PolyT.id')) (PolyT.snd PolyT.id')))
      (PolyT.two_pow (P3_Ku.comp (PolyT.fst PolyT.id')))
  unfold digitsK
  exact PolyT.map (f := fun (q : CPrep × ℕ) (e : ℕ) =>
      ((q.2 + shiftC q.1.K q.1.D) % 2 ^ q.1.N) / 2 ^ (q.1.K * e) % 2 ^ q.1.K) hfun
    (PolyT.range P3_Du1)

private theorem P3_flat (L : List ℕ) :
    L.flatMap (fun a : ℕ => [(a : ℤ)]) = L.map fun a : ℕ => (a : ℤ) := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

/-- `signedDigits` is the list of the digits with the integer coefficients `(u : ℤ) - 2 ^ (K - 2)`
(the frozen definition goes through the list monad; this is its `map` form). -/
private theorem P3_signed_eq (K D N Z : ℕ) :
    (digitsK K D ((Z + shiftC K D) % 2 ^ N)).map (fun u : ℕ => (u : ℤ) - ((2 ^ (K - 2) : ℕ) : ℤ))
      = signedDigits K D N Z := by
  unfold signedDigits
  generalize digitsK K D ((Z + shiftC K D) % 2 ^ N) = L
  simp [P3_flat, Nat.cast_pow]

set_option maxHeartbeats 800000 in
theorem cPost_polyT (d : ℕ) (red : List ℤ) : PolyT (cPost d red) := by
  -- the signed digits, with the integer coefficients `(u : ℤ) - 2 ^ (K - 2)`
  have hEu : Unary fun q : CPrep × ℕ => q.1.K - 2 :=
    Unary.of_le P3_Ku (PolyT.sub P3_K_polyT (PolyT.const 2)) fun _ => Nat.sub_le _ _
  have hfU : PolyT fun p : (CPrep × ℕ) × ℕ => (p.2 : ℤ) - ((2 ^ (p.1.1.K - 2) : ℕ) : ℤ) :=
    PolyT.subZ (PolyT.natCast (PolyT.snd PolyT.id'))
      (PolyT.natCast (PolyT.two_pow (hEu.comp (PolyT.fst PolyT.id'))))
  have hsd : PolyT fun q : CPrep × ℕ =>
      (digitsK q.1.K q.1.D ((q.2 + shiftC q.1.K q.1.D) % 2 ^ q.1.N)).map
        fun u : ℕ => (u : ℤ) - ((2 ^ (q.1.K - 2) : ℕ) : ℤ) :=
    PolyT.map (f := fun (q : CPrep × ℕ) (u : ℕ) => (u : ℤ) - ((2 ^ (q.1.K - 2) : ℕ) : ℤ))
      hfU P3_digits_polyT
  have hsig : PolyT fun q : CPrep × ℕ => signedDigits q.1.K q.1.D q.1.N q.2 :=
    hsd.congr fun q => P3_signed_eq q.1.K q.1.D q.1.N q.2
  -- the folded scalars, as integer coordinates
  have hgl : PolyT fun q : CPrep × ℕ => q.1.2.2.2.2.1 :=
    PolyT.fst (PolyT.snd (PolyT.snd (PolyT.snd (PolyT.snd (PolyT.fst PolyT.id')))))
  have hgn : PolyT fun q : CPrep × ℕ => q.1.gNum :=
    (PolyT.map (f := fun (_ : CPrep × ℕ) (a : ℕ) => zdecC a)
      (P1_zdecC_polyT.comp (PolyT.snd PolyT.id')) hgl).congr fun _ => rfl
  have hden : PolyT fun q : CPrep × ℕ => q.1.den :=
    PolyT.snd (PolyT.snd (PolyT.snd (PolyT.snd (PolyT.snd (PolyT.fst PolyT.id')))))
  have hM : PolyT fun q : CPrep × ℕ => mulRed d red q.1.gNum (signedDigits q.1.K q.1.D q.1.N q.2) :=
    PolyT.comp (f := fun p : List ℤ × List ℤ => mulRed d red p.1 p.2)
      (g := fun q : CPrep × ℕ => (q.1.gNum, signedDigits q.1.K q.1.D q.1.N q.2))
      (P1_mulRed_polyT d red) (PolyT.prodMk hgn hsig)
  have hout := PolyT.comp (f := fun p : List ℤ × ℕ => exactOutput p.1 p.2)
    (g := fun q : CPrep × ℕ => (mulRed d red q.1.gNum (signedDigits q.1.K q.1.D q.1.N q.2), q.1.den))
    P1_exactOutput_polyT (PolyT.prodMk hM hden)
  exact hout.congr fun _ => rfl

/-! ### Part `it:circ-approx`: the pad, the entries and the transducer -/

/-- The length of an integer is the length of its absolute value, plus a constant. -/
private theorem P3_len_int (z : ℤ) : len z = len z.natAbs + 3 := by
  have h : len z = len (decide (z < 0), z.natAbs) := rfl
  rw [h, len_pair, len_bool]
  omega

private theorem P3_len_dy (s : ℤ × ℕ) : len (dyStep s) ≤ len s + (len (2 : ℕ) + 5) := by
  obtain ⟨z, n⟩ := s
  unfold dyStep
  dsimp only
  split_ifs with h0 he
  · omega
  · rw [len_pair, len_pair, P3_len_int (z / 2), P3_len_int z]
    have hA : (z / 2).natAbs = z.natAbs / 2 := by omega
    have hB : len (z.natAbs / 2) ≤ len z.natAbs + 3 := PolyT.len_le_of_le_dbl (by omega)
    rw [hA]
    omega
  · rw [len_pair, len_pair]
    have := PolyT.len_mul_le 2 n
    omega

private theorem P3_dyStep_polyT : PolyT dyStep := by
  have hz : PolyT fun s : ℤ × ℕ => s.1 := PolyT.fst PolyT.id'
  have hn : PolyT fun s : ℤ × ℕ => s.2 := PolyT.snd PolyT.id'
  have hc0 : PolyT fun s : ℤ × ℕ => decide (s.1 = 0) := PolyT.decide_eq hz (PolyT.const 0)
  have hev : PolyT fun s : ℤ × ℕ => decide (s.1.natAbs % 2 = 0) :=
    PolyT.decide_eq (PolyT.mod (PolyT.natAbs hz) (PolyT.const 2)) (PolyT.const 0)
  have hhalf : PolyT fun s : ℤ × ℕ => (PolyT.mkZ (PolyT.sgn s.1) (s.1.natAbs / 2), s.2) :=
    PolyT.prodMk (PolyT.mkZ' (PolyT.sgn' hz) (PolyT.div (PolyT.natAbs hz) (PolyT.const 2))) hn
  have hodd : PolyT fun s : ℤ × ℕ => (s.1, 2 * s.2) :=
    PolyT.prodMk hz (PolyT.mul (PolyT.const 2) hn)
  have key : PolyT fun s : ℤ × ℕ =>
      if s.1 = 0 then s else if s.1.natAbs % 2 = 0 then (PolyT.mkZ (PolyT.sgn s.1) (s.1.natAbs / 2), s.2)
        else (s.1, 2 * s.2) :=
    PolyT.ite' (c := fun s : ℤ × ℕ => s.1 = 0) hc0 (PolyT.id')
      (PolyT.ite' (c := fun s : ℤ × ℕ => s.1.natAbs % 2 = 0) hev hhalf hodd)
  refine key.congr fun s => ?_
  obtain ⟨z, n⟩ := s
  unfold dyStep
  by_cases h0 : z = 0
  · subst h0
    simp
  · by_cases he : z % 2 = 0
    · have hna : z.natAbs % 2 = 0 := by omega
      have hh : z / 2 = PolyT.mkZ (PolyT.sgn z) (z.natAbs / 2) := by
        unfold PolyT.mkZ PolyT.sgn
        by_cases hl : z < 0
        · have hm : ((z.natAbs : ℕ) : ℤ) = -z := Int.ofNat_natAbs_of_nonpos hl.le
          simp only [hl, decide_true, Bool.cond_true]
          omega
        · have hm : ((z.natAbs : ℕ) : ℤ) = z := Int.natAbs_of_nonneg (by omega)
          simp only [hl, decide_false, Bool.cond_false]
          omega
      simp [h0, he, hna, hh]
    · have hna : ¬ z.natAbs % 2 = 0 := by omega
      simp [h0, he, hna]

/-- `dyNats` is polynomial-time (fold of `dyStep` over the pad). -/
private theorem P3_dyNats_polyT : PolyT fun q : ℤ × List Unit => dyNats q.1 q.2 := by
  have hfold : PolyT fun q : ℤ × List Unit => q.2.foldl (fun s _ => dyStep s) (q.1, 1) :=
    PolyT.foldl_add (l := fun q : ℤ × List Unit => q.2) (a := fun q : ℤ × List Unit => (q.1, 1))
      (g := fun _ s _ => dyStep s) (PolyT.snd PolyT.id')
      (PolyT.prodMk (PolyT.fst PolyT.id') (PolyT.const 1))
      (P3_dyStep_polyT.comp (PolyT.fst (PolyT.snd PolyT.id')))
      ⟨fun _ => len (2 : ℕ) + 5, PB.const _, fun _ c _ _ => P3_len_dy c⟩
  have hout : PolyT fun q : ℤ × List Unit =>
      [zcode (q.2.foldl (fun s _ => dyStep s) (q.1, 1)).1,
        (q.2.foldl (fun s _ => dyStep s) (q.1, 1)).2] :=
    PolyT.cons' (P3_zcode_polyT.comp (PolyT.fst hfold))
      (PolyT.cons' (PolyT.snd hfold) (PolyT.const []))
  exact hout.congr fun _ => rfl

/-- The entry map of part (b), as a function of the pad and one entry. -/
private theorem P3_bEntryU_polyT : PolyT fun q : List Unit × List (ℤ × ℕ) => bEntryU q.1 q.2 := by
  have hz0 : PolyT fun q : List Unit × List (ℤ × ℕ) => q.2.getD 0 (0, 0) :=
    PolyT.getD (PolyT.snd PolyT.id') (PolyT.const 0) (PolyT.const (0, 0))
  have hA : PolyT fun q : List Unit × List (ℤ × ℕ) => (q.2.getD 0 (0, 0)).1 :=
    PolyT.fst hz0
  have hB : PolyT fun q : List Unit × List (ℤ × ℕ) => (q.2.getD 0 (0, 0)).2 :=
    PolyT.snd hz0
  have hZ : PolyT fun q : List Unit × List (ℤ × ℕ) => zdecC (q.2.getD 0 (0, 0)).2 :=
    PolyT.comp (f := zdecC) (g := fun q : List Unit × List (ℤ × ℕ) => (q.2.getD 0 (0, 0)).2)
      P1_zdecC_polyT hB
  have h1 : PolyT fun q : List Unit × List (ℤ × ℕ) => dyNats (q.2.getD 0 (0, 0)).1 q.1 :=
    PolyT.comp (f := fun p : ℤ × List Unit => dyNats p.1 p.2)
      (g := fun q : List Unit × List (ℤ × ℕ) => ((q.2.getD 0 (0, 0)).1, q.1))
      P3_dyNats_polyT (PolyT.prodMk hA (PolyT.fst PolyT.id'))
  have h2 : PolyT fun q : List Unit × List (ℤ × ℕ) => dyNats (zdecC (q.2.getD 0 (0, 0)).2) q.1 :=
    PolyT.comp (f := fun p : ℤ × List Unit => dyNats p.1 p.2)
      (g := fun q : List Unit × List (ℤ × ℕ) => (zdecC (q.2.getD 0 (0, 0)).2, q.1))
      P3_dyNats_polyT (PolyT.prodMk hZ (PolyT.fst PolyT.id'))
  have hAp := PolyT.append h1 h2
  exact hAp.congr fun _ => rfl

/-- `Circ.nats` with entries written by `bEntryU` of a pad that depends on the input. -/
private theorem P3_nats_polyT {α : Type} [Enc α] {C : α → Circ (List (ℤ × ℕ))}
    {p : α → List Unit} (hC : PolyT C) (hp : PolyT p) :
    PolyT fun x => (C x).nats (bEntryU (p x)) := by
  have hCn : PolyT fun x => (C x).n :=
    PolyT.comp (f := fun C : Circ (List (ℤ × ℕ)) => C.n) (g := C) P1_circ_n hC
  have hCx : PolyT fun x => (C x).x :=
    PolyT.comp (f := fun C : Circ (List (ℤ × ℕ)) => C.x) (g := C) P1_circ_x hC
  have hCy : PolyT fun x => (C x).y :=
    PolyT.comp (f := fun C : Circ (List (ℤ × ℕ)) => C.y) (g := C) P1_circ_y hC
  have hCg : PolyT fun x => (C x).gates :=
    PolyT.comp (f := fun C : Circ (List (ℤ × ℕ)) => C.gates) (g := C) P1_circ_gates hC
  have hm : PolyT fun x => (C x).gates.length := PolyT.length hCg
  have hbit : PolyT fun q : α × Bool => (if q.2 then 1 else 0 : ℕ) :=
    (PolyT.toNat' (PolyT.snd PolyT.id')).congr fun q => by cases q.2 <;> rfl
  have hxs : PolyT fun x => (C x).x.map fun b => if b then 1 else 0 :=
    PolyT.map (f := fun (_ : α) (b : Bool) => if b then 1 else 0) hbit hCx
  have hys : PolyT fun x => (C x).y.map fun b => if b then 1 else 0 :=
    PolyT.map (f := fun (_ : α) (b : Bool) => if b then 1 else 0) hbit hCy
  -- the entries of one gate, written by `bEntryU` of the pad of the input
  have hbe : PolyT fun r : (α × Gate (List (ℤ × ℕ))) × List (ℤ × ℕ) => bEntryU (p r.1.1) r.2 :=
    PolyT.comp (f := fun q : List Unit × List (ℤ × ℕ) => bEntryU q.1 q.2)
      (g := fun r : (α × Gate (List (ℤ × ℕ))) × List (ℤ × ℕ) => (p r.1.1, r.2))
      P3_bEntryU_polyT
      (PolyT.prodMk (PolyT.comp (f := p) (g := fun r : (α × Gate (List (ℤ × ℕ))) × List (ℤ × ℕ) => r.1.1)
        hp (PolyT.fst (PolyT.fst PolyT.id'))) (PolyT.snd PolyT.id'))
  have hmatl : PolyT fun q : α × Gate (List (ℤ × ℕ)) => q.2.mat :=
    PolyT.comp (f := fun g : Gate (List (ℤ × ℕ)) => g.mat)
      (g := fun q : α × Gate (List (ℤ × ℕ)) => q.2) P1_gate_mat (PolyT.snd PolyT.id')
  have hmat : PolyT fun q : α × Gate (List (ℤ × ℕ)) => q.2.mat.map fun e => bEntryU (p q.1) e :=
    PolyT.map (f := fun (q : α × Gate (List (ℤ × ℕ))) (e : List (ℤ × ℕ)) => bEntryU (p q.1) e)
      hbe hmatl
  have hqub : PolyT fun q : α × Gate (List (ℤ × ℕ)) => q.2.qubits :=
    PolyT.comp (f := fun g : Gate (List (ℤ × ℕ)) => g.qubits)
      (g := fun q : α × Gate (List (ℤ × ℕ)) => q.2) P1_gate_qubits (PolyT.snd PolyT.id')
  have hgate : PolyT fun q : α × Gate (List (ℤ × ℕ)) =>
      (q.2.qubits.length :: q.2.qubits) ++ (q.2.mat.map fun e => bEntryU (p q.1) e).flatten :=
    PolyT.append (PolyT.cons' (PolyT.length hqub) hqub) (PolyT.flatten hmat)
  have hG : PolyT fun x => (C x).gates.map fun g =>
      (g.qubits.length :: g.qubits) ++ (g.mat.map fun e => bEntryU (p x) e).flatten :=
    PolyT.map (f := fun (x : α) (g : Gate (List (ℤ × ℕ))) =>
        (g.qubits.length :: g.qubits) ++ (g.mat.map fun e => bEntryU (p x) e).flatten)
      hgate hCg
  have hlist : PolyT fun x => [(C x).n, (C x).gates.length] :=
    PolyT.cons' hCn (PolyT.cons' hm (PolyT.const []))
  have hAll := PolyT.append (PolyT.append (PolyT.append hlist hxs) hys) (PolyT.flatten hG)
  exact hAll.congr fun _ => rfl

/-- **P3a.** The pad of the precision `p` (the second number of the input) is polynomial-time. -/
theorem bPadLen_polyT : PolyT bPadLen := by
  unfold bPadLen
  exact PolyT.headD (PolyT.drop (PolyT.const 1) RingCSP.Group3.decNats_polyT) (PolyT.const 0)

/-- **P3b.** The transducer `bTransU` of part (b) is polynomial-time. -/
theorem bTransU_polyT : PolyT bTransU := by
  have hA : PolyT fun a : List Bool × List Unit => cParseL 1 ((RingCSP.Group3.decNats a.1).drop 2) := by
    have h := (P1_cParse_polyT 1).comp (PolyT.comp (f := encNats) (g := fun a : List Bool × List Unit =>
        (RingCSP.Group3.decNats a.1).drop 2) P3_encNats
      (PolyT.drop (PolyT.const 2) (RingCSP.Group3.decNats_polyT.comp (PolyT.fst PolyT.id'))))
    exact h.congr fun a => by
      simp only [cParse, RingCSP.Group3.decNats_encNats]
  show PolyT fun a : List Bool × List Unit =>
    encNats ((cParseL 1 ((RingCSP.Group3.decNats a.1).drop 2)).nats (bEntryU a.2))
  exact P3_encNats.comp (P3_nats_polyT hA (PolyT.snd PolyT.id'))

end RingCSP.Circ
