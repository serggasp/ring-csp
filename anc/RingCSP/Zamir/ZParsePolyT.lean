module

public import RingCSP.Zamir.ZDefs
public import ToTuring.PolyT
public import RingCSP.Cont.IOPolyT

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC

private theorem ZParsePolyT_len_head (r : List ℕ) :
    len (r.headD 0) + len (r.drop 1) ≤ len r + 2 := by
  cases r with
  | nil => simp [len_nil]; rfl
  | cons a t => simp [len_cons]; omega

/-- The polynomial bound `4 + n + n (d n + K + 2)` of the loop states. -/
private theorem ZParsePolyT_pb (d K : ℕ) : PB fun n => 4 + n + n * (d * n + K + 2) := by
  refine ⟨d + K + 6, fun n => ?_⟩
  show 4 + n + n * (d * n + K + 2) ≤ (d + K + 6) * (n + 1) ^ (d + K + 6)
  have h1 : (n + 1) ^ 2 ≤ (n + 1) ^ (d + K + 6) := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
  have h2 : (d + K + 6) * (n + 1) ^ 2 ≤ (d + K + 6) * (n + 1) ^ (d + K + 6) := Nat.mul_le_mul_left _ h1
  have h3 : 4 + n + n * (d * n + K + 2) ≤ (d + K + 6) * (n + 1) ^ 2 := by
    ring_nf
    nlinarith [Nat.zero_le (K * n ^ 2), Nat.zero_le (K * n), Nat.zero_le (d * n), Nat.zero_le (d * n ^ 2),
      Nat.zero_le (n ^ 2), Nat.zero_le (K * d), Nat.zero_le (d * K)]
  exact h3.trans h2

/-- The length of a loop state, by induction on the list of rounds: one round adds at most
`d · len(rest) + K + 2` to the total length of the accumulator and the rest. -/
private theorem ZParsePolyT_fold_len {α ε : Type} [Enc α] (p : List ℕ → α × List ℕ) (d K M : ℕ)
    (hG : ∀ r, len (p r).2 ≤ len r)
    (hF : ∀ r, len (p r).1 + len (p r).2 ≤ len r + d * len r + K) (l : List ε) :
    ∀ (st : List α × List ℕ) (B : ℕ), len st.2 ≤ M → len st.1 + len st.2 ≤ B →
      len (l.foldl (fun (s : List α × List ℕ) (_ : ε) => (s.1 ++ [(p s.2).1], (p s.2).2)) st).2 ≤ M ∧
      len (l.foldl (fun (s : List α × List ℕ) (_ : ε) => (s.1 ++ [(p s.2).1], (p s.2).2)) st).1 +
        len (l.foldl (fun (s : List α × List ℕ) (_ : ε) => (s.1 ++ [(p s.2).1], (p s.2).2)) st).2 ≤
        B + l.length * (d * M + K + 2) := by
  induction l with
  | nil =>
    intro st B hM hB
    simp only [List.foldl_nil, List.length_nil, zero_mul, add_zero]
    exact ⟨hM, hB⟩
  | cons e l ih =>
    intro st B hM hB
    have hA : len (p st.2).2 ≤ len st.2 := hG st.2
    have hF' := hF st.2
    have hlen := len_append st.1 [(p st.2).1]
    have hc1 := len_cons (p st.2).1 ([] : List α)
    have hc2 : len ([] : List α) = 2 := len_nil
    have hstate : len (st.1 ++ [(p st.2).1]) + len (p st.2).2 ≤
        len st.1 + len st.2 + d * len st.2 + K + 2 := by
      omega
    have hdM : d * len st.2 ≤ d * M := Nat.mul_le_mul_left d hM
    have hA' : len (p st.2).2 ≤ M := hA.trans hM
    have hB' : len (st.1 ++ [(p st.2).1]) + len (p st.2).2 ≤ B + (d * M + K + 2) := by
      omega
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (st.1 ++ [(p st.2).1], (p st.2).2) (B + (d * M + K + 2)) hA' hB'
    refine ⟨h1, ?_⟩
    rw [List.length_cons, add_mul, one_mul]
    omega

/-- The loop `loopIO p m r`: the rest is never longer than `r`, and the total length is at most
quadratic in `len r`. -/
private theorem ZParsePolyT_loop_len {α : Type} [Enc α] (p : List ℕ → α × List ℕ) (d K m : ℕ)
    (r : List ℕ) (hG : ∀ r, len (p r).2 ≤ len r)
    (hF : ∀ r, len (p r).1 + len (p r).2 ≤ len r + d * len r + K) :
    len (loopIO p m r).2 ≤ len r ∧
      len (loopIO p m r).1 + len (loopIO p m r).2 ≤ 2 + len r + len r * (d * len r + K + 2) := by
  unfold loopIO
  obtain ⟨h1, h2⟩ := ZParsePolyT_fold_len p d K (len r) hG hF (List.replicate (min m r.length) ())
    ([], r) (2 + len r) le_rfl (by simp [len_nil])
  have h3 : (List.replicate (min m r.length) ()).length ≤ len r := by
    rw [List.length_replicate]
    exact (min_le_right _ _).trans (length_le_len r)
  exact ⟨h1, h2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h3) _)⟩

/-- The loop `loopIO p` is polynomial-time, for a one-item parser `p` that does not lengthen the
rest and whose growth is at most `d · len(rest) + K`. -/
private theorem ZParsePolyT_loop {α : Type} [Enc α] (p : List ℕ → α × List ℕ) (hp : PolyT p)
    (d K : ℕ) (hG : ∀ r, len (p r).2 ≤ len r)
    (hF : ∀ r, len (p r).1 + len (p r).2 ≤ len r + d * len r + K) :
    PolyT fun x : ℕ × List ℕ => loopIO p x.1 x.2 := by
  have hstep : PolyT fun q : (ℕ × List ℕ) × (List α × List ℕ) × Unit =>
      (q.2.1.1 ++ [(p q.2.1.2).1], (p q.2.1.2).2) := by
    have h1 : PolyT fun q : (ℕ × List ℕ) × (List α × List ℕ) × Unit => p q.2.1.2 :=
      PolyT.comp (f := p) hp (by fun_prop)
    have h2 : PolyT fun q : (ℕ × List ℕ) × (List α × List ℕ) × Unit => (p q.2.1.2).1 :=
      PolyT.comp (f := Prod.fst) (by fun_prop) h1
    have h3 : PolyT fun q : (ℕ × List ℕ) × (List α × List ℕ) × Unit => (p q.2.1.2).2 :=
      PolyT.comp (f := Prod.snd) (by fun_prop) h1
    fun_prop
  unfold loopIO
  refine PolyT.foldl
    (l := fun x : ℕ × List ℕ => List.replicate (min x.1 x.2.length) ())
    (a := fun x => (([] : List α), x.2))
    (g := fun _ st _ => (st.1 ++ [(p st.2).1], (p st.2).2))
    (PolyT.unary_min_length (by fun_prop) (by fun_prop)) (by fun_prop) hstep ?_
  refine ⟨fun n => 4 + n + n * (d * n + K + 2), ZParsePolyT_pb d K, fun x k => ?_⟩
  dsimp only
  have hx : len x = len x.1 + len x.2 + 2 := len_pair x.1 x.2
  have hMx : len x.2 ≤ len x := by omega
  have hL : ((List.replicate (min x.1 x.2.length) ()).take k).length ≤ len x.2 := by
    refine (List.length_take_le' _ _).trans ?_
    rw [List.length_replicate]
    exact (min_le_right _ _).trans (length_le_len x.2)
  obtain ⟨-, h⟩ := ZParsePolyT_fold_len p d K (len x.2) hG hF
    ((List.replicate (min x.1 x.2.length) ()).take k) (([] : List α), x.2) (2 + len x.2) le_rfl
    (by simp [len_nil])
  have e : ∀ s : List α × List ℕ, len s = len s.1 + len s.2 + 2 := fun s => len_pair s.1 s.2
  rw [e]
  have hm1 := Nat.mul_le_mul_right (d * len x.2 + K + 2) hL
  have hm2 : len x.2 * (d * len x.2 + K + 2) ≤ len x * (d * len x + K + 2) :=
    Nat.mul_le_mul hMx (by have := Nat.mul_le_mul_left d hMx; omega)
  omega

/-- The parser of one pair `(colour, cost)`. -/
private theorem ZParsePolyT_parsePair : PolyT parsePair := by
  unfold parsePair
  fun_prop

private theorem ZParsePolyT_parsePair_len (r : List ℕ) :
    len (parsePair r).1 + len (parsePair r).2 ≤ len r + 0 * len r + 6 := by
  have e : r.drop 2 = (r.drop 1).drop 1 := by simp
  have h1 := ZParsePolyT_len_head r
  have h2 := ZParsePolyT_len_head (r.drop 1)
  unfold parsePair
  simp only [len_pair]
  rw [e]
  omega

private theorem ZParsePolyT_parseEdge_len (r : List ℕ) :
    len (parseEdge r).2 ≤ len r ∧
      len (parseEdge r).1 + len (parseEdge r).2 ≤ len r + 9 * len r + 10 := by
  obtain ⟨hA, hB⟩ := ZParsePolyT_loop_len parsePair 0 6 ((r.drop 2).headD 0) (r.drop 3)
    (fun s => len_drop_le s 2) ZParsePolyT_parsePair_len
  simp only [zero_mul, zero_add] at hB
  have hs : len (r.drop 3) ≤ len r := len_drop_le r 3
  have h1 := ZParsePolyT_len_head r
  have h2 := ZParsePolyT_len_head (r.drop 1)
  unfold parseEdge
  simp only [len_pair]
  omega

/-- The parser of one edge `u, v, |L|, L…`. -/
private theorem ZParsePolyT_parseEdge : PolyT parseEdge := by
  have hL : PolyT fun r : List ℕ => loopIO parsePair ((r.drop 2).headD 0) (r.drop 3) :=
    (ZParsePolyT_loop parsePair ZParsePolyT_parsePair 0 6 (fun s => len_drop_le s 2)
      ZParsePolyT_parsePair_len).comp (g := fun r : List ℕ => ((r.drop 2).headD 0, r.drop 3))
      (by fun_prop)
  have h1 := PolyT.comp (f := Prod.fst) (by fun_prop) hL
  have h2 := PolyT.comp (f := Prod.snd) (by fun_prop) hL
  unfold parseEdge
  simp only
  fun_prop

/-- The parser of the edge list. -/
private theorem ZParsePolyT_parseLEC : PolyT parseLEC := by
  have hL : PolyT fun l : List ℕ => loopIO parseEdge ((l.drop 2).headD 0) (l.drop 3) :=
    (ZParsePolyT_loop parseEdge ZParsePolyT_parseEdge 9 10
      (fun s => (ZParsePolyT_parseEdge_len s).1)
      (fun s => (ZParsePolyT_parseEdge_len s).2)).comp
      (g := fun l : List ℕ => ((l.drop 2).headD 0, l.drop 3)) (by fun_prop)
  have h1 := PolyT.comp (f := Prod.fst) (by fun_prop) hL
  unfold parseLEC
  fun_prop

/-- The decoder is polynomial-time. -/
theorem decLEC_polyT : PolyT decLEC := by
  exact ZParsePolyT_parseLEC.comp RingCSP.Group3.decNats_polyT

end RingCSP.Zamir
