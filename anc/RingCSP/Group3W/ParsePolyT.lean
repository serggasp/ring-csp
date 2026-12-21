module

public import RingCSP.Group3W.WMachDefs
public import RingCSP.Front.PolyTDefs
public import ToTuring.Lib.List3
public import ToTuring.Lib.Table
public import ToTuring.Lib.Unary
public import ToTuring.Lib.Nat2
public import ToTuring.Lib.Int

@[expose] public section

namespace RingCSP.Group3W

open Groundwork

/-! ### The one-item parsers -/

private theorem ParsePolyT_litOf_polyT : PolyT litOf := by
  unfold litOf
  fun_prop

private theorem ParsePolyT_parseCl_polyT : PolyT parseCl := by
  have := ParsePolyT_litOf_polyT
  unfold parseCl
  fun_prop

private theorem ParsePolyT_zOf_eq (s a : ℕ) : zOf s a = PolyT.mkZ (s == 1) a := by
  unfold zOf PolyT.mkZ
  by_cases h : s = 1 <;> simp [h]

private theorem ParsePolyT_pairsZ_polyT : PolyT pairsZ := by
  unfold pairsZ
  have hu : Unary fun l : List ℕ => l.length / 2 :=
    Unary.of_le (Unary.of_length PolyT.id') (by fun_prop) (fun _ => Nat.div_le_self _ _)
  have hf : PolyT fun p : List ℕ × ℕ =>
      zOf (p.1.getD (2 * p.2) 0) (p.1.getD (2 * p.2 + 1) 0) := by
    simp only [ParsePolyT_zOf_eq]
    fun_prop
  exact PolyT.map hf (PolyT.range hu)

private theorem ParsePolyT_parseWCon_polyT : PolyT parseWCon := by
  have := ParsePolyT_pairsZ_polyT
  have he : PolyT fun r : List ℕ => 2 ^ min (r.headD 0) ((r.drop 1).drop (r.headD 0)).length :=
    PolyT.two_pow (PolyT.unary_min_length (by fun_prop) (by fun_prop))
  unfold parseWCon
  simp only
  fun_prop

/-! ### Lengths -/

private theorem ParsePolyT_len_take_drop (l : List ℕ) (k : ℕ) :
    len (l.take k) + len (l.drop k) = len l + 2 := by
  have := len_append (l.take k) (l.drop k)
  rw [List.take_append_drop] at this
  omega

private theorem ParsePolyT_len_drop1 (r : List ℕ) : len (r.drop 1) ≤ len r := len_drop_le r 1

private theorem ParsePolyT_len_map_litOf (l : List ℕ) : len (l.map litOf) ≤ 2 * len l := by
  induction l with
  | nil => simp [len_nil]
  | cons a t ih =>
    simp only [List.map_cons, len_cons]
    have h1 : len (litOf a) ≤ len a + 3 := by
      unfold litOf
      rw [len_pair, len_bool]
      have := len_nat_mono (Nat.div_le_self a 2)
      omega
    have h2 : 2 ≤ len a := by rw [len_nat]; omega
    omega

private theorem ParsePolyT_len_pairsZ : ∀ l : List ℕ, len (pairsZ l) ≤ len l
  | [] => by simp [pairsZ, len_nil]
  | [a] => by
    have : pairsZ [a] = [] := by simp [pairsZ]
    rw [this, len_nil, len_cons, len_nil]; omega
  | a :: b :: t => by
    have heq : pairsZ (a :: b :: t) = zOf a b :: pairsZ t := by
      unfold pairsZ
      have : (a :: b :: t).length / 2 = t.length / 2 + 1 := by simp; omega
      rw [this, List.range_succ_eq_map]
      simp [Function.comp_def, Nat.mul_succ]
    rw [heq, len_cons, len_cons, len_cons]
    have ih := ParsePolyT_len_pairsZ t
    have h1 : len (zOf a b) = len b + 3 := by
      rw [len_int, len_nat]
      have : (zOf a b).natAbs = b := by unfold zOf; split <;> simp
      rw [this]
    have h2 : 2 ≤ len a := by rw [len_nat]; omega
    omega

private theorem ParsePolyT_len_parseCl (r : List ℕ) :
    len (parseCl r).1 + 2 * len (parseCl r).2 ≤ 2 * len r + 4 := by
  unfold parseCl
  have h1 := ParsePolyT_len_map_litOf ((r.drop 1).take (r.headD 0))
  have h2 := ParsePolyT_len_take_drop (r.drop 1) (r.headD 0)
  have h3 := ParsePolyT_len_drop1 r
  simp only
  omega

private theorem ParsePolyT_len_parseWCon (r : List ℕ) :
    len (parseWCon r).1 + 2 * len (parseWCon r).2 ≤ 2 * len r + 10 := by
  unfold parseWCon
  simp only [len_pair]
  have h0 := ParsePolyT_len_drop1 r
  have h1 := ParsePolyT_len_take_drop (r.drop 1) (r.headD 0)
  have h2 := ParsePolyT_len_take_drop ((r.drop 1).drop (r.headD 0))
    (2 * 2 ^ min (r.headD 0) ((r.drop 1).drop (r.headD 0)).length)
  have h3 := ParsePolyT_len_pairsZ (((r.drop 1).drop (r.headD 0)).take
    (2 * 2 ^ min (r.headD 0) ((r.drop 1).drop (r.headD 0)).length))
  omega

/-! ### The loop -/

private theorem ParsePolyT_loop_bound {α : Type} [Enc α] (p : List ℕ → α × List ℕ) (c : ℕ)
    (hp : ∀ r, len (p r).1 + 2 * len (p r).2 ≤ 2 * len r + c) :
    ∀ (m : ℕ) (st : List α × List ℕ),
      len ((List.replicate m ()).foldl
        (fun (st : List α × List ℕ) (_ : Unit) => (st.1 ++ [(p st.2).1], (p st.2).2)) st).1 +
      2 * len ((List.replicate m ()).foldl
        (fun (st : List α × List ℕ) (_ : Unit) => (st.1 ++ [(p st.2).1], (p st.2).2)) st).2 ≤
        len st.1 + 2 * len st.2 + m * (c + 2)
  | 0, st => by simp
  | m + 1, st => by
    rw [List.replicate_succ, List.foldl_cons]
    have ih := ParsePolyT_loop_bound p c hp m (st.1 ++ [(p st.2).1], (p st.2).2)
    have h1 := len_append st.1 [(p st.2).1]
    have h2 := hp st.2
    simp only [len_cons, len_nil] at h1 ih ⊢
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem ParsePolyT_loopP_polyT {α : Type} [Enc α] (p : List ℕ → α × List ℕ) (c : ℕ)
    (hpT : PolyT p) (hp : ∀ r, len (p r).1 + 2 * len (p r).2 ≤ 2 * len r + c) :
    PolyT fun x : ℕ × List ℕ => loopP p x.1 x.2 := by
  have hstep : PolyT fun st : List α × List ℕ => (st.1 ++ [(p st.2).1], (p st.2).2) := by
    fun_prop
  unfold loopP
  refine PolyT.foldl (l := fun x : ℕ × List ℕ => List.replicate (min x.1 x.2.length) ())
    (a := fun x => (([] : List α), x.2))
    (g := fun _ st _ => (st.1 ++ [(p st.2).1], (p st.2).2))
    (PolyT.unary_min_length (by fun_prop) (by fun_prop)) (by fun_prop)
    (PolyT.comp hstep (by fun_prop))
    ⟨fun n => (c + 5) * n + 10, ((PB.const (c + 5)).mul PB.id').add (PB.const 10), fun x k => ?_⟩
  rw [List.take_replicate]
  have hb := ParsePolyT_loop_bound p c hp (min k (min x.1 x.2.length)) ([], x.2)
  have hm : min k (min x.1 x.2.length) ≤ len x := by
    have := length_le_len x.2
    have : len x = len x.1 + len x.2 + 2 := len_pair x.1 x.2
    omega
  have hx2 : len x.2 + 2 ≤ len x := by
    have : len x = len x.1 + len x.2 + 2 := len_pair x.1 x.2
    have := len_nat x.1
    omega
  have hmul := Nat.mul_le_mul_left (c + 2) hm
  rw [len_pair]
  simp only [len_nil] at hb
  nlinarith

/-! ### The parser -/

theorem parseW_polyT : PolyT parseW := by
  have hF := ParsePolyT_loopP_polyT parseCl 4 ParsePolyT_parseCl_polyT ParsePolyT_len_parseCl
  have hC := ParsePolyT_loopP_polyT parseWCon 10 ParsePolyT_parseWCon_polyT
    ParsePolyT_len_parseWCon
  have hF' : PolyT fun r : List ℕ => loopP parseCl (r.headD 0) (r.drop 1) :=
    PolyT.comp (f := fun x : ℕ × List ℕ => loopP parseCl x.1 x.2)
      (g := fun r : List ℕ => (r.headD 0, r.drop 1)) hF (by fun_prop)
  have hC' : PolyT fun r : List ℕ => loopP parseWCon (r.headD 0) (r.drop 1) :=
    PolyT.comp (f := fun x : ℕ × List ℕ => loopP parseWCon x.1 x.2)
      (g := fun r : List ℕ => (r.headD 0, r.drop 1)) hC (by fun_prop)
  unfold parseW
  fun_prop

end RingCSP.Group3W
