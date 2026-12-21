module

public import RingCSP.Zamir.ZDefsM
public import ToTuring.Lib.Unary
public import ToTuring.Lib.Nat2
public import ToTuring.Lib.List3
public import ToTuring.Poly.NetFun

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC

variable {α : Type} [Enc α]

/-! ### Private helpers (prefix `ZParamPolyT_`) -/

@[fun_prop]
theorem ZParamPolyT_pair {a b : α → ℕ} (ha : PolyT a) (hb : PolyT b) :
    PolyT fun x => Nat.pair (a x) (b x) := by
  have h : PolyT fun x => if a x < b x then b x * b x + a x else a x * a x + a x + b x := by
    fun_prop
  exact h.congr fun x => rfl

theorem ZParamPolyT_foldr_lt (M a z : ℕ) (hM : 0 < M) (l : List ℕ) :
    l.foldr (fun i acc => (acc * a + ((z.testBit i).toNat)) % M) 0 < M := by
  induction l with
  | nil => exact hM
  | cons i l _ => exact Nat.mod_lt _ hM

theorem ZParamPolyT_zLg_add_one (m : ℕ) : zLg m + 1 = Nat.size (m + 4) := by
  unfold zLg
  have : 0 < Nat.size (m + 4) := Nat.size_pos.2 (by omega)
  omega

theorem ZParamPolyT_zLg_polyT : PolyT zLg := by
  unfold zLg
  fun_prop

theorem ZParamPolyT_zLg_succ_unary {X : α → ℕ} (hX : PolyT X) :
    Unary fun a => zLg (X a) + 1 := by
  have h : Unary fun a => (Nat.bits (X a + 4)).length :=
    Unary.of_length (PolyT.bits (PolyT.add hX (PolyT.const 4)))
  unfold Unary at h ⊢
  refine h.congr fun a => ?_
  dsimp only
  congr 1
  rw [ZParamPolyT_zLg_add_one, Nat.size_eq_bits_len]

theorem ZParamPolyT_isPrimeT {δ : Type} [Enc δ] {b q : δ → ℕ} (hb : Unary b) (hq : PolyT q) :
    PolyT fun x => isPrimeT (b x) (q x) := by
  have hmin : Unary fun x => min (q x) (b x) :=
    Unary.of_le hb (PolyT.min' hq hb.poly) fun x => min_le_right _ _
  have hall : PolyT fun x =>
      (List.range (min (q x) (b x))).all fun d => decide (d < 2) || decide (q x % d ≠ 0) := by
    refine PolyT.all (f := fun x d => decide (d < 2) || decide (q x % d ≠ 0)) ?_ (PolyT.range hmin)
    exact PolyT.or' (PolyT.decide_lt PolyT.id'.snd (PolyT.const 2))
      (PolyT.decide_ne (PolyT.mod (hq.comp PolyT.id'.fst) PolyT.id'.snd) (PolyT.const 0))
  unfold isPrimeT
  exact PolyT.and' (PolyT.decide_le (PolyT.const 2) hq) hall

theorem ZParamPolyT_primeIn_le (x : ℕ) : primeIn x ≤ 2 * x := by
  unfold primeIn
  generalize hl : (List.range (2 * x + 1)).filter
    (fun q => decide (x ≤ q) && isPrimeT (2 * x + 1) q) = l
  cases l with
  | nil => simp
  | cons a l =>
    have ha : a ∈ (List.range (2 * x + 1)).filter
        (fun q => decide (x ≤ q) && isPrimeT (2 * x + 1) q) := by
      rw [hl]; simp
    have hlt := List.mem_range.1 (List.mem_filter.1 ha).1
    simp only [List.headD_cons]
    omega

@[fun_prop]
theorem ZParamPolyT_zCodes_polyT : PolyT zCodes := by
  unfold zCodes
  fun_prop

theorem zm_unary : Unary zm := by
  have h : PolyT fun t : LECT => t.2.2 := by fun_prop
  exact Unary.of_length h

theorem zL_polyT : PolyT zL := by
  unfold zL
  exact PolyT.size' (Groundwork.Prog.NetE.foldr_max_polyT ZParamPolyT_zCodes_polyT)

theorem zL_unary : Unary zL := by
  have h : Unary fun t : LECT => (Nat.bits ((zCodes t).foldr max 0)).length :=
    Unary.of_length (PolyT.bits (Groundwork.Prog.NetE.foldr_max_polyT ZParamPolyT_zCodes_polyT))
  unfold Unary at h ⊢
  refine h.congr fun t => ?_
  dsimp only
  congr 1
  exact Nat.size_eq_bits_len _

theorem primeIn_polyT {X : α → ℕ} (hX : Unary X) : PolyT fun a => primeIn (X a) := by
  have hX' : PolyT X := hX.poly
  have hB : Unary fun a => 2 * X a + 1 :=
    Unary.add (Unary.mul (Unary.const 2) hX) (Unary.const 1)
  have hBp : Unary fun p : α × ℕ => 2 * X p.1 + 1 :=
    Unary.add (Unary.mul (Unary.const 2) (Unary.comp hX PolyT.id'.fst)) (Unary.const 1)
  have hpred : PolyT fun p : α × ℕ => decide (X p.1 ≤ p.2) && isPrimeT (2 * X p.1 + 1) p.2 :=
    PolyT.and' (PolyT.decide_le (hX'.comp PolyT.id'.fst) PolyT.id'.snd)
      (ZParamPolyT_isPrimeT hBp PolyT.id'.snd)
  have hf := PolyT.filter (f := fun a q => decide (X a ≤ q) && isPrimeT (2 * X a + 1) q)
    hpred (PolyT.range hB)
  exact PolyT.headD hf (PolyT.const 0)

theorem primeIn_unary {X : α → ℕ} (hX : Unary X) : Unary fun a => primeIn (X a) :=
  Unary.of_le (Unary.mul (Unary.const 2) hX) (primeIn_polyT hX)
    fun a => ZParamPolyT_primeIn_le (X a)

theorem polyHash_polyT {p a z L : α → ℕ} (hp : PolyT p) (ha : PolyT a) (hz : PolyT z)
    (hL : Unary L) : PolyT fun x => polyHash (p x) (a x) (z x) (L x) := by
  have hM : PolyT fun x => max (p x) 1 := PolyT.max' hp (PolyT.const 1)
  obtain ⟨-, t, ht, -, -, hlen⟩ := hM.elim
  refine (PolyT.foldr (l := fun x => List.range (L x)) (a := fun _ => 0)
    (g := fun x i acc => (acc * a x + ((z x).testBit i).toNat) % max (p x) 1)
    (PolyT.range hL) (PolyT.const 0) ?_ ⟨t, ht, fun x k => ?_⟩).congr fun x => rfl
  · fun_prop
  · have hpos : 0 < max (p x) 1 := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
    have hlt := ZParamPolyT_foldr_lt (max (p x) 1) (a x) (z x) hpos
      (((List.range (L x)).drop k))
    exact (len_nat_mono hlt.le).trans (hlen x)

theorem mulHash_polyT {p R b y : α → ℕ} (hp : PolyT p) (hR : PolyT R) (hb : PolyT b)
    (hy : PolyT y) : PolyT fun x => mulHash (p x) (R x) (b x) (y x) := by
  unfold mulHash
  fun_prop

theorem zSm_polyT : PolyT zSm := by
  have hU : Unary fun m : ℕ => zLg m + 1 :=
    ZParamPolyT_zLg_succ_unary (X := fun m : ℕ => m) PolyT.id'
  have hpred : PolyT fun p : ℕ × ℕ => decide (p.2 ^ 4 ≤ zLg p.1) :=
    PolyT.decide_le (PolyT.pow_const PolyT.id'.snd 4) (ZParamPolyT_zLg_polyT.comp PolyT.id'.fst)
  exact PolyT.length (PolyT.filter (f := fun m k => decide (k ^ 4 ≤ zLg m)) hpred (PolyT.range hU))

theorem zBm_polyT : PolyT zBm :=
  PolyT.add (PolyT.div (PolyT.mul (PolyT.const 2) PolyT.id') zSm_polyT) (PolyT.const 1)

theorem zEm_polyT : PolyT zEm := by
  unfold zEm
  fun_prop

theorem zLamm_polyT : PolyT zLamm :=
  PolyT.add (PolyT.add zBm_polyT (PolyT.mul (PolyT.const 8) PolyT.id'))
    (PolyT.mul (PolyT.mul (PolyT.const 16) zSm_polyT) PolyT.id')

theorem zL2m_polyT : PolyT zL2m := by
  unfold zL2m zK2m
  fun_prop

theorem zBm_unary : Unary fun t : LECT => zBm (zm t) := by
  refine Unary.of_le (g := fun t : LECT => 2 * zm t + 1)
    (Unary.add (Unary.mul (Unary.const 2) zm_unary) (Unary.const 1))
    (zBm_polyT.comp zm_unary.poly) (fun t => ?_)
  show zBm (zm t) ≤ 2 * zm t + 1
  unfold zBm
  exact Nat.add_le_add_right (Nat.div_le_self _ _) 1

theorem zEm_unary : Unary fun t : LECT => zEm (zm t) := by
  refine Unary.of_le (g := fun t : LECT => 2 * zm t) (Unary.mul (Unary.const 2) zm_unary)
    (zEm_polyT.comp zm_unary.poly) (fun t => ?_)
  show Nat.size (2 * zm t) ≤ 2 * zm t
  exact Nat.size_le.2 Nat.lt_two_pow_self

theorem zL2m_unary : Unary fun t : LECT => zL2m (zm t) := by
  refine Unary.of_le (g := fun t : LECT => 4 * zm t * zm t + 1)
    (Unary.add (Unary.mul (Unary.mul (Unary.const 4) zm_unary) zm_unary) (Unary.const 1))
    (zL2m_polyT.comp zm_unary.poly) (fun t => ?_)
  show Nat.size (max 1 (4 * zm t * zm t)) ≤ 4 * zm t * zm t + 1
  have h1 : Nat.size (max 1 (4 * zm t * zm t)) ≤ max 1 (4 * zm t * zm t) :=
    Nat.size_le.2 Nat.lt_two_pow_self
  have h2 : max 1 (4 * zm t * zm t) ≤ 4 * zm t * zm t + 1 :=
    max_le (Nat.le_add_left 1 _) (Nat.le_add_right _ 1)
  exact h1.trans h2

theorem zP1_polyT : PolyT zP1 := by
  have hX : Unary fun t : LECT => 4 * zm t * zm t * (zL t + 1) + 2 :=
    Unary.add (Unary.mul (Unary.mul (Unary.mul (Unary.const 4) zm_unary) zm_unary)
      (Unary.add zL_unary (Unary.const 1))) (Unary.const 2)
  exact primeIn_polyT hX

theorem outB_polyT : PolyT outB := by
  have hR : Unary fun t : LECT => zBm (zm t) := zBm_unary
  have hrep : PolyT fun t : LECT => List.replicate (zBm (zm t)) (zEm (zm t)) := by
    refine (PolyT.map (f := fun t (_ : ℕ) => zEm (zm t)) ?_ (PolyT.range hR)).congr fun t => ?_
    · exact (zEm_polyT.comp zm_unary.poly).comp PolyT.id'.fst
    · simp [List.map_const', List.length_range]
  have hP : PolyT fun t : LECT => zP1 t - 1 :=
    PolyT.sub zP1_polyT (PolyT.const 1)
  have hlist : PolyT fun t : LECT => [zP1 t - 1, zP1 t - 1, zP1 t - 1] :=
    PolyT.cons' hP (PolyT.cons' hP (PolyT.cons' hP (PolyT.const [])))
  unfold outB
  exact PolyT.append hlist hrep

end RingCSP.Zamir
