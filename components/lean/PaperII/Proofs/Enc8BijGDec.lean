import PaperII.Spec.Batch8h
import PaperII.Proofs.Enc7RedIdCode
import PaperII.Proofs.Enc7DecUnique

/-! `enc:bijection` (Part G): **the decoders of `ℒ_{𝔟,F,𝔛}` decode true words uniquely.**

* Instruction words of valid instructions are self-delimiting (`insWord_cancel`): the header is an
  Elias gamma list (`listCode`, prefix-free) of an injective serialisation (`serOb`), the code part
  is `0`, or `1` and a valid code of the test's width (grade `ρ ≤ L < 2^⌈log₂(L+1)⌉` in fixed
  width, then the branch bit and a summand of the length fixed by grade and branch). Hence
  `decIns (insListWord l) = some l` for every list of valid instructions (`decIns_word`).
* `tCode b R u` is injective on null and the tasks of `Ball_R(u)` (fixed width), and a task outside
  the ball never has the code of a task inside it (`tCode_out_ne`); so `dec1`, `dec4` and `decArr`
  return the true values (`dec1_tCode`, `dec4_t4Code`, `decArr_word`). -/

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6
open PaperII.Batch7.Proofs.RedIdCode

open Classical

/-! ### The serialisations of instructions are prefix-free -/

lemma sideN_inj {s s' : Side} (h : sideN s = sideN s') : s = s' := by
  cases s <;> cases s' <;> simp_all [sideN]

lemma serDesc_cancel (d d' : Desc) (t t' : List ℕ) (e : serDesc d ++ t = serDesc d' ++ t') :
    d = d' ∧ t = t' := by
  cases d <;> cases d' <;> simp_all [serDesc]

lemma serSD_cancel (d d' : SDesc) (t t' : List ℕ) (e : serSD d ++ t = serSD d' ++ t') :
    d = d' ∧ t = t' := by
  cases d <;> cases d' <;> simp_all [serSD]

lemma serOpnd_cancel (o o' : Opnd) (t t' : List ℕ) (e : serOpnd o ++ t = serOpnd o' ++ t') :
    o = o' ∧ t = t' := by
  obtain ⟨hm, d⟩ := o
  obtain ⟨hm', d'⟩ := o'
  unfold serOpnd at e
  simp only [List.append_assoc] at e
  rcases hm with _ | ⟨s, j⟩ <;> rcases hm' with _ | ⟨s', j'⟩
  · simp only [List.singleton_append, List.cons.injEq, true_and] at e
    obtain ⟨rfl, rfl⟩ := serDesc_cancel _ _ _ _ e
    exact ⟨rfl, rfl⟩
  · simp at e
  · simp at e
  · simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at e
    obtain ⟨hs, rfl, e⟩ := e
    obtain ⟨rfl, rfl⟩ := serDesc_cancel _ _ _ _ e
    rw [sideN_inj hs]
    exact ⟨rfl, rfl⟩

lemma serOb_cancel (ob ob' : Oblig) (t t' : List ℕ) (e : serOb ob ++ t = serOb ob' ++ t') :
    ob = ob' ∧ t = t' := by
  cases ob with
  | sread hm d v =>
    cases ob' with
    | sread hm' d' v' =>
      obtain ⟨s, j⟩ := hm
      obtain ⟨s', j'⟩ := hm'
      simp only [serOb, List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at e
      obtain ⟨hs, rfl, e1⟩ := e
      obtain ⟨rfl, e2⟩ := serSD_cancel _ _ _ _ e1
      simp only [List.cons.injEq] at e2
      obtain ⟨rfl, rfl⟩ := e2
      rw [sideN_inj hs]
      exact ⟨rfl, rfl⟩
    | half => simp [serOb] at e
    | pref => simp [serOb] at e
  | half o j bit =>
    cases ob' with
    | half o' j' bit' =>
      simp only [serOb, List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at e
      obtain ⟨rfl, e1⟩ := serOpnd_cancel _ _ _ _ e
      simp only [List.cons.injEq] at e1
      obtain ⟨rfl, hb, rfl⟩ := e1
      have : bit = bit' := by cases bit <;> cases bit' <;> simp_all
      subst this
      exact ⟨rfl, rfl⟩
    | sread => simp [serOb] at e
    | pref => simp [serOb] at e
  | pref o1 o2 L =>
    cases ob' with
    | pref o1' o2' L' =>
      simp only [serOb, List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at e
      obtain ⟨rfl, e1⟩ := serOpnd_cancel _ _ _ _ e
      obtain ⟨rfl, e2⟩ := serOpnd_cancel _ _ _ _ e1
      simp only [List.cons.injEq] at e2
      obtain ⟨rfl, rfl⟩ := e2
      exact ⟨rfl, rfl⟩
    | sread => simp [serOb] at e
    | half => simp [serOb] at e

/-- The header of an instruction determines it. -/
lemma header_inj {i i' : Instr} (h : [sideN i.side, i.lvl] ++ serOb i.ob = [sideN i'.side, i'.lvl] ++ serOb i'.ob) :
    i = i' := by
  obtain ⟨s, l, ob⟩ := i
  obtain ⟨s', l', ob'⟩ := i'
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
  obtain ⟨hs, rfl, h⟩ := h
  have := (serOb_cancel ob ob' [] [] (by simpa using h)).1
  subst this
  rw [sideN_inj hs]

/-! ### Codes -/

lemma codeWord_cancel {w : ℕ} {c c' : Codes.Code} (hc : c ∈ Batch7.PF.codeSet w)
    (hc' : c' ∈ Batch7.PF.codeSet w) (t t' : List Bool)
    (h : Batch7.PF.codeWord w c ++ t = Batch7.PF.codeWord w c' ++ t') : c = c' ∧ t = t' := by
  unfold Batch7.PF.codeWord at h
  simp only [List.append_assoc, List.cons_append] at h
  have hl := List.append_inj h (by simp [Batch7.Proofs.natBits_length])
  have hm := Batch7.Proofs.codeSet_spec hc
  have hm' := Batch7.Proofs.codeSet_spec hc'
  have hlt : ∀ q, q ≤ w → q < 2 ^ Nat.clog 2 (w + 1) := fun q hq =>
    lt_of_lt_of_le (by omega) (Nat.le_pow_clog (by norm_num) _)
  have hρ := Batch7.Proofs.natBits_inj (hlt _ hm.2.1) (hlt _ hm'.2.1) hl.1
  have h2 := hl.2
  simp only [List.cons.injEq] at h2
  obtain ⟨hp, h3⟩ := h2
  have hlen : c.summand.length = c'.summand.length := by rw [hm.2.2, hm'.2.2, hρ, hp]
  obtain ⟨hs, ht⟩ := List.append_inj h3 hlen
  refine ⟨?_, ht⟩
  cases c; cases c'
  simp only at hρ hp hs
  rw [hρ, hp, hs]

/-! ### Instruction words -/

/-- **Valid instruction words are self-delimiting.** -/
lemma insWord_cancel {ins ins' : InsC} (hv : InsValid ins) (hv' : InsValid ins') (t t' : List Bool)
    (h : insWord ins ++ t = insWord ins' ++ t') : ins = ins' ∧ t = t' := by
  unfold insWord at h
  simp only [List.append_assoc] at h
  obtain ⟨hh, h⟩ := listCode_cancel _ _ _ _ h
  have hi := header_inj hh
  obtain ⟨i, κo⟩ := ins
  obtain ⟨i', κo'⟩ := ins'
  simp only at hi
  subst hi
  rcases κo with _ | κ <;> rcases κo' with _ | κ'
  · simpa using h
  · simp at h
  · simp at h
  · simp only [List.cons_append, List.cons.injEq, true_and] at h
    obtain ⟨rfl, rfl⟩ := codeWord_cancel (hv κ rfl) (hv' κ' rfl) _ _ h
    exact ⟨rfl, rfl⟩

lemma insWord_ne_nil (ins : InsC) : insWord ins ≠ [] := by
  obtain ⟨i, κo⟩ := ins
  cases κo <;> simp [insWord]

/-- Lists of valid instructions are determined by their words. -/
lemma insListWord_inj : ∀ (l l' : List InsC), (∀ ins ∈ l, InsValid ins) →
    (∀ ins ∈ l', InsValid ins) → insListWord l = insListWord l' → l = l'
  | [], [], _, _, _ => rfl
  | [], a :: l', _, _, h => by
    simp only [insListWord, List.flatMap_nil, List.flatMap_cons] at h
    exact absurd (List.append_eq_nil_iff.1 h.symm).1 (insWord_ne_nil a)
  | a :: l, [], _, _, h => by
    simp only [insListWord, List.flatMap_nil, List.flatMap_cons] at h
    exact absurd (List.append_eq_nil_iff.1 h).1 (insWord_ne_nil a)
  | a :: l, a' :: l', hv, hv', h => by
    simp only [insListWord, List.flatMap_cons] at h
    obtain ⟨rfl, h2⟩ := insWord_cancel (hv a (by simp)) (hv' a' (by simp)) (insListWord l)
      (insListWord l') h
    rw [insListWord_inj l l' (fun i hi => hv i (by simp [hi])) (fun i hi => hv' i (by simp [hi])) h2]

/-- **`decIns` decodes the word of a list of valid instructions.** -/
theorem decIns_word {l : List InsC} (hv : ∀ ins ∈ l, InsValid ins) : decIns (insListWord l) = some l := by
  have hex : ∃ l', (∀ ins ∈ l', InsValid ins) ∧ insListWord l' = insListWord l := ⟨l, hv, rfl⟩
  unfold decIns
  rw [dif_pos hex]
  exact congrArg some (insListWord_inj _ _ hex.choose_spec.1 hv hex.choose_spec.2)

/-- `decIns` returns only lists of valid instructions with the given word. -/
lemma decIns_spec {w : List Bool} {l : List InsC} (h : decIns w = some l) :
    (∀ ins ∈ l, InsValid ins) ∧ insListWord l = w := by
  unfold decIns at h
  split_ifs at h with hex
  cases h
  exact hex.choose_spec

/-! ### Tasks written relative to a task -/

lemma natBitsG_length (m q : ℕ) : (natBits m q).length = m := by
  unfold natBits; simp

lemma natBitsG_inj {m q q' : ℕ} (hq : q < 2 ^ m) (hq' : q' < 2 ^ m) (h : natBits m q = natBits m q') :
    q = q' := by
  unfold natBits at h
  have h2 := List.ofFn_injective h
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < m
  · have := congrFun h2 ⟨m - 1 - i, by omega⟩
    simp only at this
    have e : m - 1 - (m - 1 - i) = i := by omega
    rwa [e] at this
  · replace hi := Nat.le_of_not_lt hi
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hq (Nat.pow_le_pow_right (by norm_num) hi)),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hq' (Nat.pow_le_pow_right (by norm_num) hi))]

lemma natBitsG_mod (m q : ℕ) : natBits m q = natBits m (q % 2 ^ m) := by
  unfold natBits
  congr 1
  funext j
  rw [Nat.testBit_mod_two_pow]
  simp only [show m - 1 - (j : ℕ) < m by omega, decide_true, Bool.true_and]

section Tasks

variable {x : RedInput} {C : ℕ} (b : ExtBranch (keyData x C))

lemma tCode_length (R : ℕ) (u : Fin (keyData x C).n) (o : Option (Fin (keyData x C).n)) :
    (tCode b R u o).length = bW b R u := by
  unfold tCode; exact natBitsG_length _ _

lemma bIdx_lt {R : ℕ} {u v : Fin (keyData x C).n} (hv : v ∈ ball (params x) b R u) :
    bIdx b R u v < (ball (params x) b R u).card := by
  unfold bIdx
  rw [← Finset.length_sort (· ≤ ·)]
  exact List.idxOf_lt_length_of_mem (by simpa using hv)

lemma bIdx_out {R : ℕ} {u v : Fin (keyData x C).n} (hv : v ∉ ball (params x) b R u) :
    bIdx b R u v = (ball (params x) b R u).card := by
  unfold bIdx
  rw [List.idxOf_eq_length (by simpa using hv), Finset.length_sort]

lemma bIdx_inj {R : ℕ} {u v w : Fin (keyData x C).n} (hv : v ∈ ball (params x) b R u)
    (hw : w ∈ ball (params x) b R u) (h : bIdx b R u v = bIdx b R u w) : v = w := by
  unfold bIdx at h
  have hv' : v ∈ (ball (params x) b R u).sort (· ≤ ·) := by simpa using hv
  have hw' : w ∈ (ball (params x) b R u).sort (· ≤ ·) := by simpa using hw
  rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hv'),
    ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hw')]
  simp only [h]

lemma card_lt_pow (R : ℕ) (u : Fin (keyData x C).n) :
    (ball (params x) b R u).card + 1 ≤ 2 ^ bW b R u := by
  unfold bW; exact Nat.le_pow_clog (by norm_num) _

/-- The number written for null or a task. -/
noncomputable def tNum (R : ℕ) (u : Fin (keyData x C).n) (o : Option (Fin (keyData x C).n)) : ℕ :=
  o.elim 0 fun v => bIdx b R u v + 1

lemma tNum_lt {R : ℕ} {u : Fin (keyData x C).n} {o : Option (Fin (keyData x C).n)}
    (ho : InBall b R u o) : tNum b R u o < 2 ^ bW b R u := by
  have := card_lt_pow b R u
  rcases o with _ | v
  · simp only [tNum, Option.elim_none]; omega
  · have := bIdx_lt b (ho v rfl)
    simp only [tNum, Option.elim_some]; omega

/-- **`tCode` is injective on null and the tasks of the ball.** -/
lemma tCode_inj {R : ℕ} {u : Fin (keyData x C).n} {o o' : Option (Fin (keyData x C).n)}
    (ho : InBall b R u o) (ho' : InBall b R u o') (h : tCode b R u o = tCode b R u o') : o = o' := by
  have e := natBitsG_inj (tNum_lt b ho) (tNum_lt b ho') h
  rcases o with _ | v <;> rcases o' with _ | v' <;> simp only [tNum, Option.elim_none,
    Option.elim_some] at e
  · rfl
  · omega
  · omega
  · rw [bIdx_inj b (ho v rfl) (ho' v' rfl) (by omega)]

/-- A task outside the ball never has the code of a task inside it. -/
lemma tCode_out_ne {R : ℕ} {u v w : Fin (keyData x C).n} (hv : v ∉ ball (params x) b R u)
    (hw : w ∈ ball (params x) b R u) : tCode b R u (some v) ≠ tCode b R u (some w) := by
  intro h
  unfold tCode at h
  simp only [Option.elim_some] at h
  rw [bIdx_out b hv, natBitsG_mod] at h
  have hc := card_lt_pow b R u
  have hw2 := bIdx_lt b hw
  have e := natBitsG_inj (Nat.mod_lt _ (by positivity)) (by omega) h
  rcases Nat.lt_or_ge ((ball (params x) b R u).card + 1) (2 ^ bW b R u) with hl | hl
  · rw [Nat.mod_eq_of_lt hl] at e; omega
  · have : (ball (params x) b R u).card + 1 = 2 ^ bW b R u := by omega
    rw [this, Nat.mod_self] at e; omega

/-- Two codes of tasks, the second in the ball, are equal only for equal tasks. -/
lemma tCode_some_eq {R : ℕ} {u v w : Fin (keyData x C).n} (hw : w ∈ ball (params x) b R u)
    (h : tCode b R u (some v) = tCode b R u (some w)) : v = w := by
  by_cases hv : v ∈ ball (params x) b R u
  · exact Option.some_injective _ (tCode_inj b (fun _ e => by cases e; exact hv)
      (fun _ e => by cases e; exact hw) h)
  · exact absurd h (tCode_out_ne b hv hw)

/-- **`dec1` decodes the code of null or a task of the ball.** -/
theorem dec1_tCode {R : ℕ} {u : Fin (keyData x C).n} {o : Option (Fin (keyData x C).n)}
    (ho : InBall b R u o) : dec1 b R u (tCode b R u o) = some o := by
  have hex : ∃ o', InBall b R u o' ∧ tCode b R u o' = tCode b R u o := ⟨o, ho, rfl⟩
  unfold dec1
  rw [dif_pos hex]
  exact congrArg some (tCode_inj b hex.choose_spec.1 ho hex.choose_spec.2)

lemma dec1_spec {R : ℕ} {u : Fin (keyData x C).n} {w : List Bool} {o : Option (Fin (keyData x C).n)}
    (h : dec1 b R u w = some o) : InBall b R u o ∧ tCode b R u o = w := by
  unfold dec1 at h
  split_ifs at h with hex
  cases h
  exact hex.choose_spec

lemma t4Code_split {R : ℕ} {u : Fin (keyData x C).n}
    {q q' : Fin (keyData x C).n × Fin (keyData x C).n × Fin (keyData x C).n × Fin (keyData x C).n}
    (h : t4Code b R u q = t4Code b R u q') :
    tCode b R u (some q.1) = tCode b R u (some q'.1) ∧
    tCode b R u (some q.2.1) = tCode b R u (some q'.2.1) ∧
    tCode b R u (some q.2.2.1) = tCode b R u (some q'.2.2.1) ∧
    tCode b R u (some q.2.2.2) = tCode b R u (some q'.2.2.2) := by
  unfold t4Code at h
  simp only [List.append_assoc] at h
  have l := tCode_length b R u
  obtain ⟨h1, h⟩ := List.append_inj h (by rw [l, l])
  obtain ⟨h2, h⟩ := List.append_inj h (by rw [l, l])
  obtain ⟨h3, h4⟩ := List.append_inj h (by rw [l, l])
  exact ⟨h1, h2, h3, h4⟩

/-- **`dec4` decodes four tasks of the ball.** -/
theorem dec4_t4Code {R : ℕ} {u : Fin (keyData x C).n}
    {q : Fin (keyData x C).n × Fin (keyData x C).n × Fin (keyData x C).n × Fin (keyData x C).n}
    (h1 : q.1 ∈ ball (params x) b R u) (h2 : q.2.1 ∈ ball (params x) b R u)
    (h3 : q.2.2.1 ∈ ball (params x) b R u) (h4 : q.2.2.2 ∈ ball (params x) b R u) :
    dec4 b R u (t4Code b R u q) = some q := by
  have hex : ∃ q', t4Code b R u q' = t4Code b R u q := ⟨q, rfl⟩
  unfold dec4
  rw [dif_pos hex]
  refine congrArg some ?_
  obtain ⟨e1, e2, e3, e4⟩ := t4Code_split b hex.choose_spec
  generalize hex.choose = q' at e1 e2 e3 e4
  obtain ⟨a, c, d, f⟩ := q
  obtain ⟨a', c', d', f'⟩ := q'
  simp only at e1 e2 e3 e4 h1 h2 h3 h4 ⊢
  rw [tCode_some_eq b h1 e1, tCode_some_eq b h2 e2, tCode_some_eq b h3 e3,
    tCode_some_eq b h4 e4]

lemma dec4_spec {R : ℕ} {u : Fin (keyData x C).n} {w : List Bool}
    {q : Fin (keyData x C).n × Fin (keyData x C).n × Fin (keyData x C).n × Fin (keyData x C).n}
    (h : dec4 b R u w = some q) : t4Code b R u q = w := by
  unfold dec4 at h
  split_ifs at h with hex
  cases h
  exact hex.choose_spec

/-- **`decArr` decodes an array payload**: the instructions, and the entry if there is one. -/
theorem decArr_word {R : ℕ} {u : Fin (keyData x C).n} (hasE : Bool) {o : Option (Fin (keyData x C).n)}
    (ho : InBall b R u o) {l : List InsC} (hl : ∀ ins ∈ l, InsValid ins) :
    ∃ o', decArr b R u hasE ((if hasE then tCode b R u o else []) ++ insListWord l) = some (o', l) ∧
      (hasE = true → o' = o) := by
  have hex : ∃ o' l', InBall b R u o' ∧ (∀ ins ∈ l', InsValid ins) ∧
      (if hasE then tCode b R u o' else []) ++ insListWord l' =
        (if hasE then tCode b R u o else []) ++ insListWord l := ⟨o, l, ho, hl, rfl⟩
  unfold decArr
  rw [dif_pos hex]
  have hs := hex.choose_spec.choose_spec
  refine ⟨hex.choose, ?_, ?_⟩
  · congr 2
    cases hasE
    · simpa using insListWord_inj _ _ hs.2.1 hl (by simpa using hs.2.2)
    · have e := hs.2.2
      simp only [ite_true] at e
      exact insListWord_inj _ _ hs.2.1 hl (List.append_inj e (by rw [tCode_length, tCode_length])).2
  · intro hE
    subst hE
    have e := hs.2.2
    simp only [ite_true] at e
    exact tCode_inj b hs.1 ho (List.append_inj e (by rw [tCode_length, tCode_length])).1

lemma decArr_spec {R : ℕ} {u : Fin (keyData x C).n} {hasE : Bool} {w : List Bool}
    {ol : Option (Fin (keyData x C).n) × List InsC} (h : decArr b R u hasE w = some ol) :
    InBall b R u ol.1 ∧ (∀ ins ∈ ol.2, InsValid ins) ∧
      (if hasE then tCode b R u ol.1 else []) ++ insListWord ol.2 = w := by
  unfold decArr at h
  by_cases hex : ∃ o l, InBall b R u o ∧ (∀ ins ∈ l, InsValid ins) ∧
      (if hasE then tCode b R u o else []) ++ insListWord l = w
  · rw [dif_pos hex] at h
    cases h
    exact hex.choose_spec.choose_spec
  · rw [dif_neg hex] at h
    cases h

end Tasks

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.decIns_word
#print axioms PaperII.Batch8.G.BijG.dec1_tCode
#print axioms PaperII.Batch8.G.BijG.dec4_t4Code
#print axioms PaperII.Batch8.G.BijG.decArr_word
