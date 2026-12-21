module

public import RingCSP.Costs.CostDefs
public import RingCSP.Costs.PrePolyT
public import RingCSP.Group3W.ParsePolyT
public import RingCSP.Group3.Decode

@[expose] public section

namespace RingCSP.Costs

open Groundwork Groundwork.PolyT RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup3 RingCSPSpecCosts

/-! ### Encoding -/

private theorem LinPolyT_encNat : PolyT encNat := by
  unfold encNat
  have hb : PolyT fun k : ℕ => Nat.bits k := RingCSP.Front.natWord_polyT
  exact append (flatMap (f := fun _ (b : Bool) => [true, b]) (by fun_prop) hb) (by fun_prop)

private theorem LinPolyT_encNats : PolyT encNats := by
  unfold encNats
  exact flatMap (f := fun _ (k : ℕ) => encNat k) (LinPolyT_encNat.comp (by fun_prop)) (by fun_prop)

/-! ### The loop (copied from C-02) -/

private theorem LinPolyT_loop_bound {α : Type} [Enc α] (p : List ℕ → α × List ℕ)
    (t : ℕ → ℕ) (ht : Monotone t) (hpt : ∀ r, len (p r) ≤ t (len r))
    (hp : ∀ r, len (p r).2 ≤ len r) (R : ℕ) :
    ∀ (m : ℕ) (st : List α × List ℕ), len st.2 ≤ R →
      len ((List.replicate m ()).foldl
        (fun (st : List α × List ℕ) (_ : Unit) => (st.1 ++ [(p st.2).1], (p st.2).2)) st).2 ≤ R ∧
      len ((List.replicate m ()).foldl
        (fun (st : List α × List ℕ) (_ : Unit) => (st.1 ++ [(p st.2).1], (p st.2).2)) st).1 ≤
        len st.1 + m * (t R + 2)
  | 0, st, h => by simpa using h
  | m + 1, st, h => by
    rw [List.replicate_succ, List.foldl_cons]
    have h2 : len (p st.2).2 ≤ R := (hp st.2).trans h
    obtain ⟨ih1, ih2⟩ := LinPolyT_loop_bound p t ht hpt hp R m
      (st.1 ++ [(p st.2).1], (p st.2).2) h2
    refine ⟨ih1, ?_⟩
    have h1 := len_append st.1 [(p st.2).1]
    have h3 : len (p st.2) ≤ t R := (hpt st.2).trans (ht h)
    have h4 : len (p st.2) = len (p st.2).1 + len (p st.2).2 + 2 := len_pair _ _
    simp only [len_cons, len_nil] at h1 ih2 ⊢
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem LinPolyT_loopP_polyT {α : Type} [Enc α] (p : List ℕ → α × List ℕ)
    (hpT : PolyT p) (hp : ∀ r, len (p r).2 ≤ len r) :
    PolyT fun x : ℕ × List ℕ => RingCSP.Group3W.loopP p x.1 x.2 := by
  obtain ⟨t, htp, htm, hpt⟩ := PolyT.len_bound hpT
  have hstep : PolyT fun st : List α × List ℕ => (st.1 ++ [(p st.2).1], (p st.2).2) := by
    fun_prop
  unfold RingCSP.Group3W.loopP
  refine PolyT.foldl (l := fun x : ℕ × List ℕ => List.replicate (min x.1 x.2.length) ())
    (a := fun x => (([] : List α), x.2))
    (g := fun _ st _ => (st.1 ++ [(p st.2).1], (p st.2).2))
    (PolyT.unary_min_length (by fun_prop) (by fun_prop)) (by fun_prop)
    (PolyT.comp hstep (by fun_prop))
    ⟨fun n => n * (t n + 2) + n + 6,
      ((PB.id'.mul (htp.add (PB.const 2))).add PB.id').add (PB.const 6), fun x k => ?_⟩
  rw [List.take_replicate]
  have hlx : len x = len x.1 + len x.2 + 2 := len_pair x.1 x.2
  have hx2 : len x.2 ≤ len x := by omega
  obtain ⟨hb1, hb2⟩ := LinPolyT_loop_bound p t htm hpt hp (len x.2)
    (min k (min x.1 x.2.length)) ([], x.2) le_rfl
  have hm : min k (min x.1 x.2.length) ≤ len x := by
    have := length_le_len x.2
    omega
  have hmul : min k (min x.1 x.2.length) * (t (len x.2) + 2) ≤ len x * (t (len x) + 2) :=
    Nat.mul_le_mul hm (by have := htm hx2; omega)
  show _ ≤ len x * (t (len x) + 2) + len x + 6
  rw [len_pair]
  simp only [len_nil] at hb2
  omega

private theorem LinPolyT_parseCl_rest (r : List ℕ) :
    len (RingCSP.Group3W.parseCl r).2 ≤ len r := by
  unfold RingCSP.Group3W.parseCl
  exact (len_drop_le _ _).trans (len_drop_le r 1)

private theorem LinPolyT_parseCl_polyT : PolyT RingCSP.Group3W.parseCl := by
  have : PolyT RingCSP.Group3W.litOf := by
    unfold RingCSP.Group3W.litOf
    fun_prop
  unfold RingCSP.Group3W.parseCl
  fun_prop

/-! ### The parser of `LInst.nats` -/

private theorem LinPolyT_parseL (s : ℕ) : PolyT (parseL s) := by
  have hF := LinPolyT_loopP_polyT RingCSP.Group3W.parseCl LinPolyT_parseCl_polyT LinPolyT_parseCl_rest
  have hF' : PolyT fun r : List ℕ => RingCSP.Group3W.loopP RingCSP.Group3W.parseCl (r.headD 0) (r.drop 1) :=
    PolyT.comp (f := fun x : ℕ × List ℕ => RingCSP.Group3W.loopP RingCSP.Group3W.parseCl x.1 x.2)
      (g := fun r : List ℕ => (r.headD 0, r.drop 1)) hF (by fun_prop)
  have hr : PolyT fun _ : List ℕ => List.range s := range (Unary.const s)
  unfold parseL
  simp only
  fun_prop

private theorem LinPolyT_hP (s : ℕ) : PolyT fun w : List Bool => parseL s (RingCSP.Group3.decNats w) :=
  (LinPolyT_parseL s).comp RingCSP.Group3.decNats_polyT

private theorem LinPolyT_uN (s : ℕ) :
    Unary fun w : List Bool => (parseL s (RingCSP.Group3.decNats w)).1 :=
  Unary.of_le (Unary.of_length RingCSP.Group3.decNats_polyT) (LinPolyT_hP s).fst
    fun _ => (List.takeWhile_sublist _).length_le

private theorem LinPolyT_uW (s : ℕ) :
    Unary fun w : List Bool => (parseL s (RingCSP.Group3.decNats w)).2.1 :=
  Unary.of_le (Unary.of_length RingCSP.Group3.decNats_polyT) (LinPolyT_hP s).snd.fst
    fun _ => by
      unfold parseL
      exact ((List.takeWhile_sublist _).length_le).trans ((List.drop_sublist _ _).length_le)

/-! ### The constraints and the numbers -/

private theorem LinPolyT_replicate {α : Type} [Enc α] {n : α → ℕ} (hn : Unary n) :
    PolyT fun x => List.replicate (n x) (1 : ℕ) :=
  (map (f := fun _ (_ : Unit) => (1 : ℕ)) (by fun_prop) hn).congr fun x => by
    simp [List.map_replicate]

private theorem LinPolyT_linCons {α : Type} [Enc α] (s : ℕ) {n : α → ℕ}
    {a : α → List (List ℕ)} (hn : Unary n) (ha : PolyT a) :
    PolyT fun x => linCons s (n x) (a x) := by
  have hr : PolyT fun _ : α × ℕ => List.range s := range (Unary.const s)
  have hc : PolyT fun p : α × ℕ => colL s (a p.1) p.2 := by
    unfold colL
    fun_prop
  unfold linCons
  exact map (f := fun x i => ([i], [[(List.replicate s 0, (1 : ℤ))], [(colL s (a x) i, 1)]]))
    (by fun_prop) (range hn)

private theorem LinPolyT_ptNats {α : Type} [Enc α] {n W : α → ℕ} {F : α → List (List (ℕ × Bool))}
    {C : α → List PCon} (hn : Unary n) (hW : Unary W) (hF : PolyT F) (hC : PolyT C) :
    PolyT fun x => ptNats (n x, W x, F x, C x) := by
  unfold ptNats
  have hrn := LinPolyT_replicate hn
  have hrW := LinPolyT_replicate hW
  refine append (append (append (append (append (append hrn (by fun_prop)) hrW)
    (by fun_prop)) ?_) (by fun_prop)) ?_
  · exact flatten (map (f := fun _ (cl : List (ℕ × Bool)) =>
      cl.length :: cl.map fun l => 2 * l.1 + if l.2 then 1 else 0) (by fun_prop) hF)
  · exact flatten (map (f := fun _ (c : PCon) => c.1.length :: c.1 ++
      (c.2.map fun p => p.length ::
        (p.map fun tm => tm.1 ++ [if tm.2 < 0 then 1 else 0, tm.2.natAbs]).flatten).flatten)
      (by fun_prop) hC)

theorem preA_polyT (s : ℕ) : PolyT (preA s) := by
  have hP := LinPolyT_hP s
  have hC := LinPolyT_linCons s (LinPolyT_uN s) hP.snd.snd.snd
  exact LinPolyT_encNats.comp (LinPolyT_ptNats (LinPolyT_uN s) (LinPolyT_uW s) hP.snd.snd.fst hC)

theorem postA_polyT : PolyT postA := by
  have hu : Unary fun l : List ℕ => l.length / 2 :=
    Unary.of_le (Unary.of_length PolyT.id') (by fun_prop) fun _ => Nat.div_le_self _ _
  have ho : PolyT oddPos := by
    unfold oddPos
    exact map (f := fun l r => l.getD (2 * r + 1) 0) (by fun_prop) (range hu)
  exact LinPolyT_encNats.comp (ho.comp RingCSP.Group3.decNats_polyT)

end RingCSP.Costs
