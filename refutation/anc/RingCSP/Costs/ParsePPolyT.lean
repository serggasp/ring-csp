module

public import RingCSP.Costs.CostDefs
public import RingCSP.Group3W.ParsePolyT

@[expose] public section

namespace RingCSP.Costs

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup3 RingCSPSpecCosts

/-! ### The loop -/

private theorem ParsePPolyT_loop_bound {α : Type} [Enc α] (p : List ℕ → α × List ℕ)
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
    obtain ⟨ih1, ih2⟩ := ParsePPolyT_loop_bound p t ht hpt hp R m
      (st.1 ++ [(p st.2).1], (p st.2).2) h2
    refine ⟨ih1, ?_⟩
    have h1 := len_append st.1 [(p st.2).1]
    have h3 : len (p st.2) ≤ t R := (hpt st.2).trans (ht h)
    have h4 : len (p st.2) = len (p st.2).1 + len (p st.2).2 + 2 := len_pair _ _
    simp only [len_cons, len_nil] at h1 ih2 ⊢
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem ParsePPolyT_loopP_rest {α : Type} [Enc α] (p : List ℕ → α × List ℕ)
    (hpT : PolyT p) (hp : ∀ r, len (p r).2 ≤ len r) (m : ℕ) (r : List ℕ) :
    len (RingCSP.Group3W.loopP p m r).2 ≤ len r := by
  obtain ⟨t, -, htm, hpt⟩ := PolyT.len_bound hpT
  exact (ParsePPolyT_loop_bound p t htm hpt hp (len r) _ ([], r) le_rfl).1

private theorem ParsePPolyT_loopP_polyT {α : Type} [Enc α] (p : List ℕ → α × List ℕ)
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
  obtain ⟨hb1, hb2⟩ := ParsePPolyT_loop_bound p t htm hpt hp (len x.2)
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

/-! ### The one-item parsers -/

private theorem ParsePPolyT_parseTerm_polyT (s : ℕ) : PolyT (parseTerm s) := by
  have he : ∀ a b : ℕ, RingCSP.Group3W.zOf a b = PolyT.mkZ (a == 1) b := by
    intro a b
    unfold RingCSP.Group3W.zOf PolyT.mkZ
    by_cases h : a = 1 <;> simp [h]
  unfold parseTerm
  simp only [he]
  fun_prop

private theorem ParsePPolyT_parseTerm_rest (s : ℕ) (r : List ℕ) :
    len (parseTerm s r).2 ≤ len r := len_drop_le r _

private theorem ParsePPolyT_parsePVal_polyT (s : ℕ) : PolyT (parsePVal s) := by
  have hL := ParsePPolyT_loopP_polyT (parseTerm s) (ParsePPolyT_parseTerm_polyT s)
    (ParsePPolyT_parseTerm_rest s)
  unfold parsePVal
  exact PolyT.comp (f := fun x : ℕ × List ℕ => RingCSP.Group3W.loopP (parseTerm s) x.1 x.2)
    (g := fun r : List ℕ => (r.headD 0, r.drop 1)) hL (by fun_prop)

private theorem ParsePPolyT_parsePVal_rest (s : ℕ) (r : List ℕ) :
    len (parsePVal s r).2 ≤ len r :=
  (ParsePPolyT_loopP_rest _ (ParsePPolyT_parseTerm_polyT s) (ParsePPolyT_parseTerm_rest s) _ _).trans
    (len_drop_le r 1)

private theorem ParsePPolyT_parsePCon_polyT (s : ℕ) : PolyT (parsePCon s) := by
  have hL := ParsePPolyT_loopP_polyT (parsePVal s) (ParsePPolyT_parsePVal_polyT s)
    (ParsePPolyT_parsePVal_rest s)
  have he : PolyT fun r : List ℕ => 2 ^ min (r.headD 0) ((r.drop 1).drop (r.headD 0)).length :=
    PolyT.two_pow (PolyT.unary_min_length (by fun_prop) (by fun_prop))
  have hL' : PolyT fun r : List ℕ => RingCSP.Group3W.loopP (parsePVal s)
      (2 ^ min (r.headD 0) ((r.drop 1).drop (r.headD 0)).length) ((r.drop 1).drop (r.headD 0)) :=
    PolyT.comp (f := fun x : ℕ × List ℕ => RingCSP.Group3W.loopP (parsePVal s) x.1 x.2)
      (g := fun r : List ℕ => (2 ^ min (r.headD 0) ((r.drop 1).drop (r.headD 0)).length,
        (r.drop 1).drop (r.headD 0))) hL (by fun_prop)
  unfold parsePCon
  simp only
  fun_prop

private theorem ParsePPolyT_parsePCon_rest (s : ℕ) (r : List ℕ) :
    len (parsePCon s r).2 ≤ len r := by
  unfold parsePCon
  simp only
  exact (ParsePPolyT_loopP_rest _ (ParsePPolyT_parsePVal_polyT s) (ParsePPolyT_parsePVal_rest s)
    _ _).trans ((len_drop_le _ _).trans (len_drop_le r 1))

private theorem ParsePPolyT_parseCl_rest (r : List ℕ) :
    len (RingCSP.Group3W.parseCl r).2 ≤ len r := by
  unfold RingCSP.Group3W.parseCl
  exact (len_drop_le _ _).trans (len_drop_le r 1)

private theorem ParsePPolyT_parseCl_polyT : PolyT RingCSP.Group3W.parseCl := by
  have : PolyT RingCSP.Group3W.litOf := by
    unfold RingCSP.Group3W.litOf
    fun_prop
  unfold RingCSP.Group3W.parseCl
  fun_prop

/-! ### The parser -/

theorem parseP_polyT (s : ℕ) : PolyT (parseP s) := by
  have hF := ParsePPolyT_loopP_polyT RingCSP.Group3W.parseCl ParsePPolyT_parseCl_polyT
    ParsePPolyT_parseCl_rest
  have hC := ParsePPolyT_loopP_polyT (parsePCon s) (ParsePPolyT_parsePCon_polyT s)
    (ParsePPolyT_parsePCon_rest s)
  have hF' : PolyT fun r : List ℕ => RingCSP.Group3W.loopP RingCSP.Group3W.parseCl (r.headD 0) (r.drop 1) :=
    PolyT.comp (f := fun x : ℕ × List ℕ => RingCSP.Group3W.loopP RingCSP.Group3W.parseCl x.1 x.2)
      (g := fun r : List ℕ => (r.headD 0, r.drop 1)) hF (by fun_prop)
  have hC' : PolyT fun r : List ℕ => RingCSP.Group3W.loopP (parsePCon s) (r.headD 0) (r.drop 1) :=
    PolyT.comp (f := fun x : ℕ × List ℕ => RingCSP.Group3W.loopP (parsePCon s) x.1 x.2)
      (g := fun r : List ℕ => (r.headD 0, r.drop 1)) hC (by fun_prop)
  unfold parseP
  fun_prop

end RingCSP.Costs
