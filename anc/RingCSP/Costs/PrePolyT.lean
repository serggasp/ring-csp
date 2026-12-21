module

public import RingCSP.Costs.CostDefs
public import RingCSP.Costs.ParsePPolyT
public import RingCSP.Group3W.PrepPolyT
public import RingCSP.Group3.Decode

@[expose] public section

namespace RingCSP.Costs

open Groundwork Groundwork.PolyT RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup3 RingCSPSpecCosts

private theorem PrePolyT_encNat : PolyT encNat := by
  unfold encNat
  have hb : PolyT fun k : ℕ => Nat.bits k := RingCSP.Front.natWord_polyT
  exact append (flatMap (f := fun _ (b : Bool) => [true, b]) (by fun_prop) hb) (by fun_prop)

private theorem PrePolyT_encNats : PolyT encNats := by
  unfold encNats
  exact flatMap (f := fun _ (k : ℕ) => encNat k) (PrePolyT_encNat.comp (by fun_prop)) (by fun_prop)

private theorem PrePolyT_upow {α : Type} [Enc α] {f : α → ℕ} (hf : Unary f) (k : ℕ) :
    Unary fun x => f x ^ k := by
  induction k with
  | zero => simpa using Unary.const (α := α) 1
  | succ k ih =>
    rw [show (fun x => f x ^ (k + 1)) = fun x => f x ^ k * f x from funext fun x => pow_succ _ _]
    exact Unary.mul ih hf

private theorem PrePolyT_n_le (s : ℕ) (l : List ℕ) : (parseP s l).1 ≤ l.length :=
  (List.takeWhile_sublist _).length_le

private theorem PrePolyT_W_le (s : ℕ) (l : List ℕ) : (parseP s l).2.1 ≤ l.length := by
  unfold parseP
  exact ((List.takeWhile_sublist _).length_le).trans ((List.drop_sublist _ _).length_le)

private theorem PrePolyT_hP (s : ℕ) : PolyT fun w : List Bool => parseP s (RingCSP.Group3.decNats w) :=
  (parseP_polyT s).comp RingCSP.Group3.decNats_polyT

private theorem PrePolyT_uN (s : ℕ) :
    Unary fun w : List Bool => (parseP s (RingCSP.Group3.decNats w)).1 :=
  Unary.of_le (Unary.of_length RingCSP.Group3.decNats_polyT) (PrePolyT_hP s).fst
    fun _ => PrePolyT_n_le s _

private theorem PrePolyT_uW (s : ℕ) :
    Unary fun w : List Bool => (parseP s (RingCSP.Group3.decNats w)).2.1 :=
  Unary.of_le (Unary.of_length RingCSP.Group3.decNats_polyT) (PrePolyT_hP s).snd.fst
    fun _ => PrePolyT_W_le s _

private theorem PrePolyT_uD (s : ℕ) :
    Unary fun w : List Bool => (parseP s (RingCSP.Group3.decNats w)).2.2.2.length *
      (parseP s (RingCSP.Group3.decNats w)).2.1 :=
  Unary.mul (Unary.of_length (PrePolyT_hP s).snd.snd.snd) (PrePolyT_uW s)

private theorem PrePolyT_uβ (s : ℕ) : Unary fun w : List Bool => kβ s w := by
  unfold kβ
  exact Unary.mul (Unary.const _) (PrePolyT_upow (Unary.add (Unary.of_length PolyT.id') (Unary.const 1)) 2)

private theorem PrePolyT_kidx_le (s D W : ℕ) (l : List ℕ) :
    kidx s D W l ≤ s * (W * (D + 1) ^ s) := by
  unfold kidx
  have h := List.sum_le_length_nsmul ((List.range s).map fun i => min (l.getD i 0) W * (D + 1) ^ i)
    (W * (D + 1) ^ s) (by
      intro x hx
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact Nat.mul_le_mul (min_le_right _ _) (Nat.pow_le_pow_right (Nat.succ_pos _) hi.le))
  simpa using h

private theorem PrePolyT_kidx {γ : Type} [Enc γ] (s : ℕ) {D W : γ → ℕ} {l : γ → List ℕ}
    (hD : PolyT D) (hW : PolyT W) (hl : PolyT l) :
    PolyT fun q => kidx s (D q) (W q) (l q) := by
  have he : Unary fun r : γ × ℕ => min r.2 s :=
    Unary.of_le (Unary.const s) (by fun_prop) fun _ => min_le_right _ _
  have hf : PolyT fun r : γ × ℕ => min ((l r.1).getD r.2 0) (W r.1) * (D r.1 + 1) ^ min r.2 s :=
    mul (by fun_prop) (pow_unary (by fun_prop) he)
  refine (sum (map (f := fun q i => min ((l q).getD i 0) (W q) * (D q + 1) ^ min i s) hf
    (range (Unary.const s)))).congr fun q => ?_
  unfold kidx
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  rw [min_eq_left hi.le]

/-- The exponent `β · kidx` is unary. -/
private theorem PrePolyT_uexp (s : ℕ) {γ : Type} [Enc γ] {h : γ → List Bool} (hh : PolyT h)
    {l : γ → List ℕ} (hl : PolyT l) :
    Unary fun q => kβ s (h q) * kidx s ((parseP s (RingCSP.Group3.decNats (h q))).2.2.2.length *
      (parseP s (RingCSP.Group3.decNats (h q))).2.1) (parseP s (RingCSP.Group3.decNats (h q))).2.1 (l q) := by
  have hg : Unary fun w : List Bool => kβ s w * (s * ((parseP s (RingCSP.Group3.decNats w)).2.1 *
      ((parseP s (RingCSP.Group3.decNats w)).2.2.2.length * (parseP s (RingCSP.Group3.decNats w)).2.1 + 1) ^ s)) :=
    Unary.mul (PrePolyT_uβ s) (Unary.mul (Unary.const s) (Unary.mul (PrePolyT_uW s)
      (PrePolyT_upow (Unary.add (PrePolyT_uD s) (Unary.const 1)) s)))
  refine Unary.of_le (hg.comp hh) ?_ fun q => Nat.mul_le_mul_left _ (PrePolyT_kidx_le _ _ _ _)
  exact mul ((Unary.poly (PrePolyT_uβ s)).comp hh)
    (PrePolyT_kidx s (((Unary.poly (PrePolyT_uD s))).comp hh)
      ((Unary.poly (PrePolyT_uW s)).comp hh) hl)

private theorem PrePolyT_kronInt_eq (s β D W : ℕ) (p : PVal) :
    kronInt s β D W p =
      (((p.map fun tm => tm.2.toNat * 2 ^ (β * kidx s D W tm.1)).sum : ℕ) : ℤ) -
      (((p.map fun tm => (-tm.2).toNat * 2 ^ (β * kidx s D W tm.1)).sum : ℕ) : ℤ) := by
  unfold kronInt
  induction p with
  | nil => simp
  | cons tm p ih =>
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    push_cast
    have := Int.toNat_sub_toNat_neg tm.2
    linear_combination (-(2 : ℤ) ^ (β * kidx s D W tm.1)) * this

private theorem PrePolyT_kron (s : ℕ) {γ : Type} [Enc γ] {h : γ → List Bool} (hh : PolyT h)
    {pv : γ → PVal} (hpv : PolyT pv) :
    PolyT fun q => kronInt s (kβ s (h q)) ((parseP s (RingCSP.Group3.decNats (h q))).2.2.2.length *
      (parseP s (RingCSP.Group3.decNats (h q))).2.1) (parseP s (RingCSP.Group3.decNats (h q))).2.1 (pv q) := by
  set E : γ → List ℕ → ℕ := fun q l => kβ s (h q) * kidx s
    ((parseP s (RingCSP.Group3.decNats (h q))).2.2.2.length * (parseP s (RingCSP.Group3.decNats (h q))).2.1)
    (parseP s (RingCSP.Group3.decNats (h q))).2.1 l with hE
  have he : Unary fun r : γ × (List ℕ × ℤ) => E r.1 r.2.1 :=
    PrePolyT_uexp s (h := fun r : γ × (List ℕ × ℤ) => h r.1) (hh.comp (by fun_prop))
      (l := fun r => r.2.1) (by fun_prop)
  have h1 : PolyT fun r : γ × (List ℕ × ℤ) => r.2.2.toNat * 2 ^ E r.1 r.2.1 :=
    mul (toNat (by fun_prop)) (two_pow he)
  have h2 : PolyT fun r : γ × (List ℕ × ℤ) => (-r.2.2).toNat * 2 ^ E r.1 r.2.1 :=
    mul (toNat (negZ (by fun_prop))) (two_pow he)
  have m1 : PolyT fun q => ((pv q).map fun tm => tm.2.toNat * 2 ^ E q tm.1).sum :=
    sum (map (f := fun q (tm : List ℕ × ℤ) => tm.2.toNat * 2 ^ E q tm.1) h1 hpv)
  have m2 : PolyT fun q => ((pv q).map fun tm => (-tm.2).toNat * 2 ^ E q tm.1).sum :=
    sum (map (f := fun q (tm : List ℕ × ℤ) => (-tm.2).toNat * 2 ^ E q tm.1) h2 hpv)
  have hs : PolyT fun q => ((((pv q).map fun tm => tm.2.toNat * 2 ^ E q tm.1).sum : ℕ) : ℤ) -
      ((((pv q).map fun tm => (-tm.2).toNat * 2 ^ E q tm.1).sum : ℕ) : ℤ) :=
    subZ (natCast m1) (natCast m2)
  refine hs.congr fun q => ?_
  rw [PrePolyT_kronInt_eq]

private theorem PrePolyT_wtNats {α : Type} [Enc α] {n : α → ℕ} {F : α → List (List (ℕ × Bool))}
    {C : α → List RingCSP.Group3W.WCon} (hn : Unary n) (hF : PolyT F) (hC : PolyT C) :
    PolyT fun x => wtNats (n x, F x, C x) := by
  unfold wtNats
  have hr : PolyT fun x => List.replicate (n x) 1 :=
    (map (f := fun _ (_ : Unit) => (1 : ℕ)) (by fun_prop) hn).congr fun x => by
      simp [List.map_replicate]
  refine append (append (append (append hr (by fun_prop)) ?_) (by fun_prop)) ?_
  · exact flatten (map (f := fun _ (cl : List (ℕ × Bool)) =>
      cl.length :: cl.map fun l => 2 * l.1 + if l.2 then 1 else 0) (by fun_prop) hF)
  · exact flatten (map (f := fun _ (c : RingCSP.Group3W.WCon) => c.1.length :: c.1 ++
      (c.2.map fun z => [if z < 0 then 1 else 0, z.natAbs]).flatten) (by fun_prop) hC)

theorem preC_polyT (s : ℕ) : PolyT (preC s) := by
  have hP := PrePolyT_hP s
  have hk : PolyT fun q : List Bool × PCon => q.2.2.map fun p => kronInt s (kβ s q.1)
      ((parseP s (RingCSP.Group3.decNats q.1)).2.2.2.length * (parseP s (RingCSP.Group3.decNats q.1)).2.1)
      (parseP s (RingCSP.Group3.decNats q.1)).2.1 p :=
    map (f := fun (q : List Bool × PCon) p => kronInt s (kβ s q.1)
      ((parseP s (RingCSP.Group3.decNats q.1)).2.2.2.length * (parseP s (RingCSP.Group3.decNats q.1)).2.1)
      (parseP s (RingCSP.Group3.decNats q.1)).2.1 p)
      (PrePolyT_kron s (h := fun r : (List Bool × PCon) × PVal => r.1.1) (by fun_prop)
        (pv := fun r => r.2) (by fun_prop)) (by fun_prop)
  have hY : PolyT fun w : List Bool => (parseP s (RingCSP.Group3.decNats w)).2.2.2.map fun c =>
      (c.1, c.2.map (kronInt s (kβ s w) ((parseP s (RingCSP.Group3.decNats w)).2.2.2.length *
        (parseP s (RingCSP.Group3.decNats w)).2.1) (parseP s (RingCSP.Group3.decNats w)).2.1)) :=
    map (f := fun (w : List Bool) (c : PCon) => (c.1, c.2.map (kronInt s (kβ s w)
      ((parseP s (RingCSP.Group3.decNats w)).2.2.2.length * (parseP s (RingCSP.Group3.decNats w)).2.1)
      (parseP s (RingCSP.Group3.decNats w)).2.1)))
      (prodMk (by fun_prop) hk) hP.snd.snd.snd
  exact PrePolyT_encNats.comp (PrePolyT_wtNats (PrePolyT_uN s) hP.snd.snd.fst hY)

end RingCSP.Costs
