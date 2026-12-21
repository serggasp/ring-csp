module

public import RingCSP.Par.ParDefs
public import RingCSP.Prog.Translate
public import RingCSP.Prog.RunO

@[expose] public section

namespace RingCSP.Par

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecParity

/-- `multiplication by a fixed register` chain: after `k` steps the registers `o + m` hold
`a^(m+1)` for `m ≤ k`. -/
private theorem p04_mul_chain {Q R : Type} [CommRing R] (h : Q → R) (o : ℕ) (a : R)
    (regs : List R) (hlen : regs.length = o + 1) (ha : regs.getD o 0 = a) (k : ℕ) :
    (((List.range k).map (fun j => (OInstr.mul (o + j) o : OInstr Q))).foldl
        (RingCSP.Prog.oStep h) regs).length = o + 1 + k ∧
    (((List.range k).map (fun j => (OInstr.mul (o + j) o : OInstr Q))).foldl
        (RingCSP.Prog.oStep h) regs).getD (o + k) 0 = a ^ (k + 1) ∧
    (((List.range k).map (fun j => (OInstr.mul (o + j) o : OInstr Q))).foldl
        (RingCSP.Prog.oStep h) regs).getD o 0 = a := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> simp only [List.range_zero, List.map_nil, List.foldl_nil,
      Nat.add_zero, pow_one, zero_add]
    · omega
    · exact ha
    · exact ha
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [List.range_succ, List.map_append, List.foldl_append]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    set S := (((List.range k).map (fun j => (OInstr.mul (o + j) o : OInstr Q))).foldl
        (RingCSP.Prog.oStep h) regs) with hS
    rw [RingCSP.Prog.Bit.oStep_eq]
    simp only [RingCSP.Prog.Bit.oVal]
    have hget1 : (S ++ [S.getD (o + k) 0 * S.getD o 0]).getD o 0 = a := by
      rw [List.getD_append _ _ _ _ (by omega), h3]
    have hget2 : (S ++ [S.getD (o + k) 0 * S.getD o 0]).getD (o + (k + 1)) 0
        = a ^ (k + 1 + 1) := by
      rw [List.getD_append_right _ _ _ _ (by omega)]
      have e : o + (k + 1) - S.length = 0 := by omega
      rw [e, List.getD_cons_zero, h2, h3]
      ring
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]
      omega
    · rw [show o + (k + 1) = o + (k + 1) from rfl, hget2]
    · exact hget1

/-- Running one block `blockV B o v` from a list of length `o`. -/
private theorem p04_blk_run {n : ℕ} {R : Type} [CommRing R] (h : DQ n → R) (B : ℕ) (hB : 1 ≤ B)
    (v : Fin n) (o : ℕ) (regs : List R) (hlen : regs.length = o) :
    ((blockV B o v).foldl (RingCSP.Prog.oStep h) regs).length = regs.length + (B + 2) ∧
    ((blockV B o v).foldl (RingCSP.Prog.oStep h) regs).getD (o + B + 1) 0 =
      h (.tw v) ^ B * h (.tr v) := by
  obtain ⟨m, rfl⟩ : ∃ m, B = m + 1 := ⟨B - 1, by omega⟩
  have e1 : m + 1 - 1 = m := by omega
  have e2 : o + (m + 1) - 1 = o + m := by omega
  unfold blockV
  rw [e1, e2]
  have hX0 : ([OInstr.query (DQ.tw v)] : List (OInstr (DQ n))).foldl
      (RingCSP.Prog.oStep h) regs = regs ++ [h (.tw v)] := rfl
  rw [List.foldl_append, List.foldl_append, hX0]
  have hlen' : (regs ++ [h (.tw v)]).length = o + 1 := by simp [hlen]
  have ha' : (regs ++ [h (.tw v)]).getD o 0 = h (.tw v) := by
    rw [List.getD_append_right _ _ _ _ (by omega)]
    simp [hlen]
  obtain ⟨c1, c2, c3⟩ := p04_mul_chain h o (h (.tw v)) (regs ++ [h (.tw v)]) hlen' ha' m
  generalize hS : (((List.range m).map (fun j => (OInstr.mul (o + j) o : OInstr (DQ n)))).foldl
      (RingCSP.Prog.oStep h) (regs ++ [h (.tw v)])) = S at c1 c2 c3 ⊢
  have hT : (S ++ [h (.tr v)]).getD (o + m) 0 = h (.tw v) ^ (m + 1) := by
    rw [List.getD_append _ _ _ _ (by omega), c2]
  have hT2 : (S ++ [h (.tr v)]).getD (o + (m + 1)) 0 = h (.tr v) := by
    rw [List.getD_append_right _ _ _ _ (by omega)]
    have e : o + (m + 1) - S.length = 0 := by omega
    rw [e]
    simp
  simp only [List.foldl_cons, List.foldl_nil]
  rw [show (RingCSP.Prog.oStep h S (OInstr.query (DQ.tr v))) = S ++ [h (.tr v)] from rfl]
  rw [RingCSP.Prog.Bit.oStep_eq]
  simp only [RingCSP.Prog.Bit.oVal]
  refine ⟨?_, ?_⟩
  · simp only [List.length_append, List.length_singleton, c1]
    omega
  · rw [List.getD_append_right _ _ _ _ (by simp only [List.length_append, List.length_singleton, c1]; omega)]
    have e3 : o + (m + 1) + 1 - (S ++ [h (.tr v)]).length = 0 := by
      simp only [List.length_append, List.length_singleton, c1]
      omega
    rw [e3, List.getD_cons_zero, hT, hT2]

/-- The block phase of `pre`, over the blocks `v ∈ vs` (consecutive values from `c`). -/
private theorem p04_flat_run {n : ℕ} {R : Type} [CommRing R] (h : DQ n → R) (B : ℕ) (hB : 1 ≤ B)
    (vs : List (Fin n)) :
    ∀ (c : ℕ) (regs : List R), regs.length = 2 + c * (B + 2) →
      (∀ i (hi : i < vs.length), (vs[i]).val = c + i) →
      ((vs.flatMap fun v : Fin n => blockV B (2 + (v : ℕ) * (B + 2)) v).foldl
          (RingCSP.Prog.oStep h) regs).length = regs.length + vs.length * (B + 2) ∧
      ∀ v ∈ vs, ((vs.flatMap fun v : Fin n => blockV B (2 + (v : ℕ) * (B + 2)) v).foldl
          (RingCSP.Prog.oStep h) regs).getD (2 + (v : ℕ) * (B + 2) + B + 1) 0 =
            h (.tw v) ^ B * h (.tr v) := by
  induction vs with
  | nil => intro c regs _ _; simp
  | cons v0 vs ih =>
    intro c regs hlen hcons
    have hv0 : (v0 : ℕ) = c := by
      have h0 := hcons 0 (by simp)
      simp only [List.getElem_cons_zero, Nat.add_zero] at h0
      exact h0
    have hlen0 : regs.length = 2 + (v0 : ℕ) * (B + 2) := by rw [hlen, hv0]
    obtain ⟨hL1, hL2⟩ := p04_blk_run h B hB v0 (2 + (v0 : ℕ) * (B + 2)) regs hlen0
    rw [List.flatMap_cons, List.foldl_append]
    set Lb := (blockV B (2 + (v0 : ℕ) * (B + 2)) v0).foldl (RingCSP.Prog.oStep h) regs with hLb
    obtain ⟨ih1, ih2⟩ := ih (c + 1) Lb (by rw [hL1, hlen]; ring) (fun i hi => by
      have := hcons (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      omega)
    constructor
    · rw [ih1, hL1]
      simp
      ring
    · intro v hv
      rcases List.mem_cons.1 hv with rfl | hv'
      · have hi : 2 + (v : ℕ) * (B + 2) + B + 1 < Lb.length := by
          rw [hL1]
          linarith
        rw [RingCSP.Prog.Bit.getD_foldl_oStep h _ Lb hi, hL2]
      · exact ih2 v hv'

theorem length_pre (n : ℕ) : (pre n).length = 2 + n * (Bp n + 2) := by
  have hB : 1 ≤ Bp n := by unfold Bp; omega
  unfold pre blockV
  simp [List.length_flatMap, List.length_finRange]
  have e : Bp n - 1 + 2 + 1 = Bp n + 2 := by omega
  rw [e]
  ring

theorem uIdx_lt (n : ℕ) (v : Fin n) : uIdx n v < (pre n).length := by
  rw [length_pre]
  unfold uIdx
  have h1 : (v : ℕ) + 1 ≤ n := v.isLt
  have h2 := Nat.mul_le_mul_right (Bp n + 2) h1
  nlinarith [h2]

theorem pre_run (n D : ℕ) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)) :
    (runO (PRing D) (dOracle D w ω) (pre n)).getD 0 0 = 0 ∧
    ∀ v, (runO (PRing D) (dOracle D w ω) (pre n)).getD (uIdx n v) 0 = tT D ^ eExp n w ω v := by
  have hB : 1 ≤ Bp n := by unfold Bp; omega
  have hP : runO (PRing D) (dOracle D w ω) (pre n) =
      ((List.finRange n).flatMap fun v : Fin n =>
        blockV (Bp n) (2 + (v : ℕ) * (Bp n + 2)) v).foldl
        (RingCSP.Prog.oStep (dOracle D w ω)) [0, 1] := by
    show List.foldl (RingCSP.Prog.oStep (dOracle D w ω)) [] (pre n) = _
    unfold pre
    rw [List.foldl_append]
    rfl
  rw [hP]
  obtain ⟨-, hall⟩ := p04_flat_run (dOracle D w ω) (Bp n) hB (List.finRange n) 0 [0, 1]
    (by simp) (by intro i hi; simp)
  refine ⟨?_, ?_⟩
  · rw [RingCSP.Prog.Bit.getD_foldl_oStep (dOracle D w ω) _ [0, 1] (i := 0) (by simp)]
    rfl
  · intro v
    unfold uIdx
    rw [hall v (List.mem_finRange v)]
    simp only [dOracle, eExp]
    rw [← pow_mul, ← pow_add]
    congr 1
    ring

end RingCSP.Par
