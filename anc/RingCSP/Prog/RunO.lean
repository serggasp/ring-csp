module

public import RingCSP.Prog.BitDefs
public import RingCSP.Prog.Translate

@[expose] public section

namespace RingCSP.Prog.Bit

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSP.Prog

variable {Q R : Type} [CommRing R]

/-- The value of one instruction after the results `regs`. -/
def oVal (h : Q → R) (regs : List R) : OInstr Q → R
  | .zero => 0
  | .one => 1
  | .neg i => -(regs.getD i 0)
  | .add i j => regs.getD i 0 + regs.getD j 0
  | .mul i j => regs.getD i 0 * regs.getD j 0
  | .query q => h q

theorem oStep_eq (h : Q → R) (regs : List R) (ins : OInstr Q) :
    oStep h regs ins = regs ++ [oVal h regs ins] := by
  cases ins <;> rfl

theorem length_foldl_oStep (h : Q → R) (P : List (OInstr Q)) (regs : List R) :
    (P.foldl (oStep h) regs).length = regs.length + P.length := by
  induction P generalizing regs with
  | nil => rfl
  | cons ins P ih =>
    rw [List.foldl_cons, ih, oStep_eq]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem getD_foldl_oStep (h : Q → R) (P : List (OInstr Q)) (regs : List R) {i : ℕ}
    (hi : i < regs.length) : (P.foldl (oStep h) regs).getD i 0 = regs.getD i 0 := by
  revert hi
  induction P generalizing regs with
  | nil => intro hi; rfl
  | cons ins P ih =>
    intro hi
    have hlen : i < (oStep h regs ins).length := by
      rw [oStep_eq]
      simp only [List.length_append, List.length_singleton]
      omega
    rw [List.foldl_cons, ih _ hlen, oStep_eq, List.getD_append _ _ _ _ hi]

variable {S : Shape} {s D : ℕ}

theorem length_subBlock (k : ℕ) (ins : Instr S) (n : ℕ) (e : Exps s D) :
    (subBlock k ins n e).length = sb s D := by
  cases ins with
  | zero => simp [subBlock, sb]
  | one => simp [subBlock, sb]
  | neg i => simp [subBlock, sb]
  | add i j => simp [subBlock, sb]
  | mul i j =>
    simp [subBlock, sb, List.length_flatMap, List.map_const', List.length_finRange]
    ring
  | eval c y => simp [subBlock, sb]

theorem length_block (k : ℕ) (ins : Instr S) : (block s D k ins).length = bl s D := by
  simp [block, length_subBlock, bl, sb, List.length_flatMap, List.map_const',
    List.length_finRange]

theorem length_compAux (k : ℕ) (P : List (Instr S)) :
    (compAux s D k P).length = P.length * bl s D := by
  induction P generalizing k with
  | nil => simp [compAux]
  | cons ins P ih =>
    simp only [compAux, List.length_append, length_block, ih, List.length_cons]
    ring

theorem length_compile (P : List (Instr S)) :
    (compile s D P).length = 1 + P.length * bl s D := by
  simp only [compile, List.length_cons, length_compAux]
  ring

/-- Non-product sub-blocks are `2K` zeros followed by the single instruction. -/
private theorem bit_subBlock_nonmul (k : ℕ) (ins : Instr S)
    (hins : ∀ i j, ins ≠ .mul i j) (n : ℕ) (e : Exps s D) :
    subBlock k ins n e = List.replicate (2 * KK s D) (.zero : OInstr (CoefIdx S s D)) ++
      [single k e ins] := by
  cases ins with
  | zero => rfl
  | one => rfl
  | neg i => rfl
  | add i j => rfl
  | mul i j => exact absurd rfl (hins i j)
  | eval c y => rfl

private theorem bit_foldl_rep_zero (h : Q → R) (m : ℕ) : ∀ regs : List R,
    (List.replicate m (OInstr.zero : OInstr Q)).foldl (oStep h) regs =
      regs ++ List.replicate m 0 := by
  induction m with
  | zero => intro regs; simp
  | succ m ih =>
    intro regs
    rw [List.replicate_succ, List.foldl_cons, ih, oStep_eq]
    simp [oVal, List.replicate_succ]

theorem subBlock_other_run (h : CoefIdx S s D → R) (k : ℕ) (ins : Instr S)
    (hins : ∀ i j, ins ≠ .mul i j) (n : ℕ) (e : Exps s D) (regs : List R) :
    (subBlock k ins n e).foldl (oStep h) regs =
      regs ++ List.replicate (2 * KK s D) 0 ++
        [oVal h (regs ++ List.replicate (2 * KK s D) 0) (single k e ins)] := by
  rw [bit_subBlock_nonmul k ins hins n e, List.foldl_append, List.foldl_cons, List.foldl_nil,
    bit_foldl_rep_zero, oStep_eq]

/-- Running instructions that read only registers below `n`. -/
private def bitGood {Q : Type} (n : ℕ) : OInstr Q → Prop
  | .neg a => a < n
  | .add a b => a < n ∧ b < n
  | .mul a b => a < n ∧ b < n
  | _ => True

private theorem bit_good_mono {Q : Type} {n m : ℕ} (hnm : n ≤ m) (i : OInstr Q)
    (hi : bitGood n i) : bitGood m i := by
  cases i <;> simp only [bitGood] at hi ⊢ <;> omega

private theorem bit_oVal_append (h : Q → R) (L X : List R) (i : OInstr Q)
    (hi : bitGood L.length i) : oVal h (L ++ X) i = oVal h L i := by
  cases i with
  | zero => rfl
  | one => rfl
  | query q => rfl
  | neg a =>
    simp only [bitGood] at hi
    simp only [oVal]
    rw [List.getD_append _ _ _ _ hi]
  | add a b =>
    simp only [bitGood] at hi
    simp only [oVal]
    rw [List.getD_append _ _ _ _ hi.1, List.getD_append _ _ _ _ hi.2]
  | mul a b =>
    simp only [bitGood] at hi
    simp only [oVal]
    rw [List.getD_append _ _ _ _ hi.1, List.getD_append _ _ _ _ hi.2]

/-- Running `K` pairs (a product instruction, then the running sum) from a list of length `n+1`. -/
private theorem bit_pairs_run (h : Q → R) : ∀ (K n : ℕ) (f : Fin K → OInstr Q) (L : List R),
    L.length = n + 1 → (∀ t, bitGood n (f t)) →
    (((List.finRange K).flatMap (fun t : Fin K =>
        [f t, OInstr.add (n + 2 * (t : ℕ)) (n + 2 * (t : ℕ) + 1)])).foldl (oStep h) L).length
      = n + 1 + 2 * K ∧
    (((List.finRange K).flatMap (fun t : Fin K =>
        [f t, OInstr.add (n + 2 * (t : ℕ)) (n + 2 * (t : ℕ) + 1)])).foldl (oStep h) L).getD
        (n + 2 * K) 0 = L.getD n 0 + ∑ t : Fin K, oVal h L (f t) := by
  intro K
  induction K with
  | zero => intro n f L hL _; simp [hL]
  | succ K ih =>
    intro n f L hL hf
    have key : (List.finRange K).flatMap (fun a : Fin K =>
        [f a.succ, OInstr.add (n + 2 * ((a.succ : Fin (K + 1)) : ℕ))
          (n + 2 * ((a.succ : Fin (K + 1)) : ℕ) + 1)]) =
        (List.finRange K).flatMap (fun t : Fin K =>
          [f t.succ, OInstr.add ((n + 2) + 2 * (t : ℕ)) ((n + 2) + 2 * (t : ℕ) + 1)]) := by
      congr 1
      funext a
      rw [Fin.val_succ]
      have e1 : n + 2 * ((a : ℕ) + 1) = n + 2 + 2 * (a : ℕ) := by omega
      have e2 : n + 2 * ((a : ℕ) + 1) + 1 = n + 2 + 2 * (a : ℕ) + 1 := by omega
      rw [e1]
    have hget1 : (L ++ [oVal h L (f 0)]).getD n 0 = L.getD n 0 :=
      List.getD_append _ _ _ _ (by omega)
    have hget2 : (L ++ [oVal h L (f 0)]).getD (n + 1) 0 = oVal h L (f 0) := by
      rw [List.getD_append_right _ _ _ _ (by omega)]
      simp [hL]
    have e1 : ((List.finRange (K + 1)).flatMap (fun t : Fin (K + 1) =>
          [f t, OInstr.add (n + 2 * (t : ℕ)) (n + 2 * (t : ℕ) + 1)])) =
        [f 0, OInstr.add n (n + 1)] ++ (List.finRange K).flatMap (fun a : Fin K =>
          [f a.succ, OInstr.add (n + 2 * ((a.succ : Fin (K + 1)) : ℕ))
            (n + 2 * ((a.succ : Fin (K + 1)) : ℕ) + 1)]) := by
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
      simp
    have e2 : ([f 0, OInstr.add n (n + 1)] : List (OInstr Q)).foldl (oStep h) L =
        L ++ [oVal h L (f 0), L.getD n 0 + oVal h L (f 0)] := by
      have hadd : oVal h (L ++ [oVal h L (f 0)]) (OInstr.add n (n + 1)) =
          L.getD n 0 + oVal h L (f 0) := by
        show (L ++ [oVal h L (f 0)]).getD n 0 + (L ++ [oVal h L (f 0)]).getD (n + 1) 0 = _
        rw [hget1, hget2]
      simp only [List.foldl_cons, List.foldl_nil, oStep_eq, hadd, List.append_assoc,
        List.singleton_append]
    have hL2 : (L ++ [oVal h L (f 0), L.getD n 0 + oVal h L (f 0)]).length = (n + 2) + 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil, hL]
    have hf2 : ∀ t : Fin K, bitGood (n + 2) (f t.succ) :=
      fun t => bit_good_mono (by omega) _ (hf t.succ)
    obtain ⟨h1, h2⟩ := ih (n + 2) (fun t => f t.succ) _ hL2 hf2
    have hs : ∀ t : Fin K, oVal h (L ++ [oVal h L (f 0), L.getD n 0 + oVal h L (f 0)])
        (f t.succ) = oVal h L (f t.succ) := fun t =>
      bit_oVal_append h L _ _ (bit_good_mono (by omega) _ (hf t.succ))
    have hget3 : (L ++ [oVal h L (f 0), L.getD n 0 + oVal h L (f 0)]).getD (n + 2) 0 =
        L.getD n 0 + oVal h L (f 0) := by
      rw [List.getD_append_right _ _ _ _ (by omega), show n + 2 - L.length = 1 by omega]
      rfl
    have hidx : n + 2 * (K + 1) = (n + 2) + 2 * K := by ring
    rw [e1, List.foldl_append, e2]
    constructor
    · rw [key, h1]
      omega
    · rw [hidx, key, h2, hget3]
      simp only [hs]
      rw [Fin.sum_univ_succ]
      ring

theorem subBlock_mul_run (h : CoefIdx S s D → R) (k i j n : ℕ) (e : Exps s D) (regs : List R)
    (hn : regs.length = n) (hloc : ∀ a : Exps s D, loc s D k i a < n ∧ loc s D k j a < n) :
    ((subBlock k (.mul i j : Instr S) n e).foldl (oStep h) regs).length = n + sb s D ∧
    ((subBlock k (.mul i j : Instr S) n e).foldl (oStep h) regs).getD (n + 2 * KK s D) 0 =
      ∑ t : Fin (KK s D),
        if leE ((eix s D).symm t) e then
          regs.getD (loc s D k i ((eix s D).symm t)) 0 *
            regs.getD (loc s D k j (subE e ((eix s D).symm t))) 0
        else 0 := by
  let f : Fin (KK s D) → OInstr (CoefIdx S s D) := fun t =>
    if leE ((eix s D).symm t) e then
      .mul (loc s D k i ((eix s D).symm t)) (loc s D k j (subE e ((eix s D).symm t)))
    else .zero
  have hsub : subBlock k (.mul i j : Instr S) n e = .zero :: (List.finRange (KK s D)).flatMap
      (fun t : Fin (KK s D) => [f t, OInstr.add (n + 2 * (t : ℕ)) (n + 2 * (t : ℕ) + 1)]) := rfl
  have hgood : ∀ t, bitGood n (f t) := by
    intro t
    simp only [f]
    split_ifs
    · simp only [bitGood]
      exact ⟨(hloc _).1, (hloc _).2⟩
    · trivial
  have hlen : (regs ++ [(0 : R)]).length = n + 1 := by simp [hn]
  obtain ⟨h1, h2⟩ := bit_pairs_run h (KK s D) n f (regs ++ [0]) hlen hgood
  have hL : oStep h regs (.zero : OInstr (CoefIdx S s D)) = regs ++ [0] := by
    rw [oStep_eq]
    rfl
  rw [hsub, List.foldl_cons, hL]
  refine ⟨?_, ?_⟩
  · rw [h1]
    simp only [sb]
    omega
  · rw [h2]
    have hz : (regs ++ [(0 : R)]).getD n 0 = 0 := by
      rw [List.getD_append_right _ _ _ _ (by omega)]
      simp [hn]
    rw [hz, zero_add]
    apply Finset.sum_congr rfl
    intro t _
    have hg : bitGood regs.length (f t) := by rw [hn]; exact hgood t
    rw [bit_oVal_append h regs [0] (f t) hg]
    simp only [f]
    split_ifs with hc
    · simp [oVal]
    · simp [oVal]

end RingCSP.Prog.Bit
