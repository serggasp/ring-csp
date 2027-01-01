/-
Paper II, Appendix A, Part G, `enc:final-sum` (support): the algebra of the proof. Step (1): the
sum `E1` of tree tests over records, fields, trees and mark sets has value `S_{𝔟,F}(A)`
(`enc:rows`, `enc:marks`, `enc:kruskal`). Step (2): its truncation expanded into tree codes.
Step (3): the parity expansion with the cap (K2); the discarded part is a multiple of
`2^{H'_𝔟+1}`. Step (4): transcripts. Steps (5), (6): the sum `E2` of prefix tests and its
truncation expanded into prefix codes.
-/
import PaperII.Proofs.Enc8FinalSumTerms
import PaperII.Proofs.Enc8FinalSumKruskal
import PaperII.Proofs.Enc8Naming
import PaperII.Proofs.Enc8RecId

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace PaperII.Batch8.G.Enc8Final

open PaperII.Batch8.G Finset PaperII.Batch6 PaperII.Batch1 Enc8Trial

open Classical

/-! ### Sums of equality tests given as lists -/

section Lists

open Truncation

lemma value_append (l1 l2 : EqSum) : value (l1 ++ l2) = value l1 + value l2 := by
  simp [value]

lemma trunc_append (l1 l2 : EqSum) (R : ℕ) : trunc (l1 ++ l2) R = trunc l1 R + trunc l2 R := by
  simp [trunc]

lemma norm1_append (l1 l2 : EqSum) : norm1 (l1 ++ l2) = norm1 l1 + norm1 l2 := by
  simp [norm1]

lemma value_flatMap {α : Type*} (L : List α) (g : α → EqSum) :
    value (L.flatMap g) = (L.map fun a => value (g a)).sum := by
  induction L with
  | nil => simp [value]
  | cons a L ih => rw [List.flatMap_cons, value_append, ih, List.map_cons, List.sum_cons]

lemma trunc_flatMap {α : Type*} (L : List α) (g : α → EqSum) (R : ℕ) :
    trunc (L.flatMap g) R = (L.map fun a => trunc (g a) R).sum := by
  induction L with
  | nil => simp [trunc]
  | cons a L ih => rw [List.flatMap_cons, trunc_append, ih, List.map_cons, List.sum_cons]

lemma norm1_flatMap {α : Type*} (L : List α) (g : α → EqSum) :
    norm1 (L.flatMap g) = (L.map fun a => norm1 (g a)).sum := by
  induction L with
  | nil => simp [norm1]
  | cons a L ih => rw [List.flatMap_cons, norm1_append, ih, List.map_cons, List.sum_cons]

lemma value_fs {α : Type*} (s : Finset α) (g : α → EqSum) :
    value (s.toList.flatMap g) = ∑ a ∈ s, value (g a) := by
  rw [value_flatMap, Finset.sum_map_toList]

lemma trunc_fs {α : Type*} (s : Finset α) (g : α → EqSum) (R : ℕ) :
    trunc (s.toList.flatMap g) R = ∑ a ∈ s, trunc (g a) R := by
  rw [trunc_flatMap, Finset.sum_map_toList]

lemma norm1_fs {α : Type*} (s : Finset α) (g : α → EqSum) :
    norm1 (s.toList.flatMap g) = ∑ a ∈ s, norm1 (g a) := by
  rw [norm1_flatMap, Finset.sum_map_toList]

lemma value_single (T : EqTerm) : value [T] = T.c * (T.tests.map EqTest.ind).prod := by
  simp [value]

lemma trunc_single (T : EqTerm) (R : ℕ) : trunc [T] R = T.trunc R := by
  simp [trunc]

lemma norm1_single (T : EqTerm) : norm1 [T] = |T.c| := by
  simp [norm1]

lemma mem_fs {α : Type*} {s : Finset α} {g : α → EqSum} {T : EqTerm}
    (h : T ∈ s.toList.flatMap g) : ∃ a ∈ s, T ∈ g a := by
  rw [List.mem_flatMap] at h
  obtain ⟨a, ha, hT⟩ := h
  exact ⟨a, mem_toList.1 ha, hT⟩

end Lists

/-! ### Basic facts about the instance -/

section Basic

variable {x : PaperII.Batch5.Enc.RedInput} {C : ℕ}

lemma wNu_pos (x : PaperII.Batch5.Enc.RedInput) (C : ℕ) : 1 ≤ wNu (keyData x C) (params x) := by
  unfold wNu
  have h1 := nT_pos x C
  have : 1 ≤ VpotMax (keyData x C) (params x) := by unfold VpotMax; omega
  exact Nat.clog_pos (by norm_num) (by omega)

lemma D_posG (x : PaperII.Batch5.Enc.RedInput) (C : ℕ) : 1 ≤ (keyData x C).D := DG_pos' x C

lemma varpiG01 {B : ℕ} (h : x.Hyp B C) (b : ExtBranch (keyData x C))
    (r : ORec (keyData x C) (params x)) (f : (copyData x C b r).Fields) :
    varpiG x C b r f = 0 ∨ varpiG x C b r f = 1 := by
  unfold varpiG
  by_cases hz : ∃ c : Fin (NF.I1 x).further.length,
      (let cc := (NF.I1 x).further.get c
       let ts := (List.finRange (testsD x).length).filter fun t => ((testsD x).get t).2.2 = Sum.inl c
       if h : ∃ bb ∈ scopeBox cc.scope (NF.lo1 x) (NF.hi1 x), ∀ t ∈ ts,
          ∀ (h1 : ((testsD x).get t).1 ∈ cc.scope) (h2 : ((testsD x).get t).2.1 ∈ cc.scope),
            ∀ (ht : (t : ℕ) < (copyData x C b r).nI),
              relOfG (bb ⟨_, h1⟩) (bb ⟨_, h2⟩) = CopyData.oc f ⟨t, ht⟩
       then cc.f h.choose else (0 : ℚ)) = 0
  · obtain ⟨c, hc⟩ := hz
    exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ c) hc)
  · push Not at hz
    refine Or.inr (Finset.prod_eq_one fun c _ => ?_)
    have hc := hz c
    revert hc
    dsimp only
    split_ifs with hh
    · intro hne
      rcases PaperII.Batch7.Proofs.cons01 x h _ (List.get_mem _ _) _ hh.choose_spec.1 with e | e
      · exact absurd e hne
      · exact e
    · intro hne; exact absurd rfl hne

/-- The rows of `𝒮_𝔟` are subsets of `G_0^𝔟`. -/
lemma rows_sub {K : KeyData} {P : GParams} (hk : 1 ≤ P.kstar) (b : ExtBranch K) :
    ∀ ς ∈ rowsOf (P := P) b, ς ⊆ G0 P b := by
  intro ς hς
  by_cases hM : P.kstar ≤ M0 P b
  · have := (Enc8Rows.iter (b := b) hk hM (nrw (P := P) b)).2.2 ς hς
    obtain ⟨c, rfl⟩ := this
    exact Enc8Rows.candRow_sub (b := b) c
  · have e : nrw (P := P) b = 0 := by unfold nrw; rw [if_neg hM]
    unfold rowsOf at hς
    rw [e] at hς
    simp at hς

end Basic

/-! ### Tree tests of a general copy graph -/

section Gen

variable {G : CopyData} {w : ℕ} (hw : 1 ≤ w)
  (ν : G.Fields → Finset (Fin G.M1) → Fin G.M1 → Fin G.nV → Fin w → Bool)

/-- The tree test of an edge outside `T`. -/
def tstG (f : G.Fields) (T : Finset (Fin G.M1)) (e : {e // e ∉ T}) : Truncation.EqTest :=
  ⟨w, hw, ν f T e.1 (G.ends e.1).1, ν f T e.1 (G.ends e.1).2⟩

/-- A numbering of the edges outside `T`. -/
noncomputable def gTG (T : Finset (Fin G.M1)) : Fin (Fintype.card {e // e ∉ T}) ≃ {e // e ∉ T} :=
  (Fintype.equivFin _).symm

/-- The tree tests of `(𝔣, T)`. -/
noncomputable def ttlG (f : G.Fields) (T : Finset (Fin G.M1)) : List Truncation.EqTest :=
  List.ofFn fun j => tstG hw ν f T (gTG T j)

/-- All tree tests of `(𝔣, T)` hold. -/
def TTG (f : G.Fields) (T : Finset (Fin G.M1)) : Prop :=
  ∀ e : {e // e ∉ T}, ν f T e.1 (G.ends e.1).1 = ν f T e.1 (G.ends e.1).2

/-- The checks of a tuple of tree codes. -/
def TreeOKG (f : G.Fields) (T : Finset (Fin G.M1)) (tc : {e // e ∉ T} → Codes.Code) : Prop :=
  ∀ e : {e // e ∉ T}, (tc e).check w (ν f T e.1 (G.ends e.1).1) ∧
    (tc e).check w (ν f T e.1 (G.ends e.1).2)

/-- The coefficient of a tuple of tree codes, times its checks. -/
noncomputable def ctcG (f : G.Fields) (T : Finset (Fin G.M1)) (tc : {e // e ∉ T} → Codes.Code) : ℚ :=
  (∏ e, (tc e).coef w) * (if TreeOKG ν f T tc then 1 else 0)

variable (w) in
/-- The tuples of tree codes of width `w` with total grade at most `R`. -/
noncomputable def KTG (T : Finset (Fin G.M1)) (R : ℕ) : Finset ({e // e ∉ T} → Codes.Code) :=
  (Fintype.piFinset fun _ => codesAll w).filter fun tc => ∑ e, (tc e).ρ ≤ R

lemma prod_ttlG (f : G.Fields) (T : Finset (Fin G.M1)) :
    ((ttlG hw ν f T).map Truncation.EqTest.ind).prod = if TTG ν f T then 1 else 0 := by
  simp only [ttlG, List.map_ofFn, List.prod_ofFn, Function.comp]
  rw [Equiv.prod_comp (gTG T) (fun e => Truncation.EqTest.ind (tstG hw ν f T e))]
  simp only [Truncation.EqTest.ind, tstG]
  by_cases h : TTG ν f T
  · rw [if_pos h]; exact Finset.prod_eq_one fun e _ => if_pos (h e)
  · rw [if_neg h]
    simp only [TTG, not_forall] at h
    obtain ⟨e, hne⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ e) (if_neg hne)

lemma len_ttlG (f : G.Fields) (T : Finset (Fin G.M1)) :
    (ttlG hw ν f T).length = Fintype.card {e // e ∉ T} := List.length_ofFn

/-- The numbering of the tests of `ttlG`. -/
noncomputable def ggG (f : G.Fields) (T : Finset (Fin G.M1)) :
    Fin (ttlG hw ν f T).length ≃ {e // e ∉ T} :=
  (finCongr (len_ttlG hw ν f T)).trans (gTG T)

lemma get_ttlG (f : G.Fields) (T : Finset (Fin G.M1)) (i : Fin (ttlG hw ν f T).length) :
    (ttlG hw ν f T).get i = tstG hw ν f T (ggG hw ν f T i) :=
  List.get_ofFn (fun j => tstG hw ν f T (gTG T j)) i

/-- **Step (2)** for one term: the truncation of a term with the tree tests of `(𝔣, T)`, expanded
into tree codes. -/
theorem trunc_ttlG (R : ℕ) (c : ℚ) (f : G.Fields) (T : Finset (Fin G.M1)) :
    (⟨c, ttlG hw ν f T⟩ : Truncation.EqTerm).trunc R = c * ∑ tc ∈ KTG w T R, ctcG ν f T tc := by
  unfold Truncation.EqTerm.trunc
  dsimp only
  congr 1
  set E := (ttlG hw ν f T).get
  have hE : ∀ i, E i = tstG hw ν f T (ggG hw ν f T i) := fun i => get_ttlG hw ν f T i
  have hb' : ∀ i, (E i).b = w := fun i => by rw [hE i]; rfl
  have hexp := (PaperII.Batch6.TruncCodesProof.encTruncCodesM.2 _ E R).1
  refine (Finset.sum_congr rfl fun ρ hρ => hexp ρ (by
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hρ
    exact hρ.1)).trans ?_
  simp only [hb']
  rw [code_sum_gen (ggG hw ν f T) (fun _ => w) R]
  refine Finset.sum_congr rfl fun tc _ => ?_
  have hF : ∀ i, Codes.Code.term (E i).b (tc (ggG hw ν f T i)) (E i).x (E i).x' =
      Codes.Code.term w (tc (ggG hw ν f T i))
        (tstG hw ν f T (ggG hw ν f T i)).x (tstG hw ν f T (ggG hw ν f T i)).x' := fun i => by
    rw [hE i]; rfl
  rw [Finset.prod_congr rfl fun i _ => hF i]
  rw [Equiv.prod_comp (ggG hw ν f T) (fun e => (tc e).term w (tstG hw ν f T e).x (tstG hw ν f T e).x')]
  simp only [Codes.Code.term, Finset.prod_mul_distrib, ctcG, tstG, mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib]
  unfold TreeOKG
  split_ifs with h
  · refine Finset.prod_eq_one fun e _ => ?_
    simp [(h e).1, (h e).2]
  · simp only [not_forall] at h
    obtain ⟨e, hne⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
    by_cases h1 : (tc e).check w (ν f T e.1 (G.ends e.1).1)
    · have h2 : ¬ (tc e).check w (ν f T e.1 (G.ends e.1).2) := fun h2 => hne ⟨h1, h2⟩
      simp [h2]
    · simp [h1]

end Gen

/-! ### Step (1): the sum of tree tests -/

section Main

variable {x : PaperII.Batch5.Enc.RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

/-- The tree tests of `(𝔯, 𝔣, T)`. -/
noncomputable abbrev ttl (ν : NamingG x C b) (r : ORec (keyData x C) (params x))
    (f : (copyData x C b r).Fields) (T : Finset (Fin (copyData x C b r).M1)) :
    List Truncation.EqTest :=
  ttlG (wNu_pos x C) (ν r) f T

variable (b) in
/-- The indicator that `𝔯` passes the rows `𝒮_𝔟`. -/
noncomputable def rowInd (r : ORec (keyData x C) (params x)) : ℚ :=
  if ∀ ς ∈ rowsOf (P := params x) b, Passes b r ς then 1 else 0

variable (b) in
/-- `Π_{𝔭∈𝓜} z_𝔭(𝔯)`. -/
noncomputable def zM (r : ORec (keyData x C) (params x)) (M : Finset (Ps (keyData x C))) : ℚ :=
  ∏ p ∈ M, (zz b r p : ℚ)

/-- `t_{𝔯,𝔣,T} = 1[pin-consistent] 1[F(𝔣,T) = F] ϖ(𝔣) A(a_U(𝔣))`. -/
noncomputable def ttF (F : ℕ) (A : (Fin x.U.card → Bool) → ℕ) (r : ORec (keyData x C) (params x))
    (f : (copyData x C b r).Fields) (T : Finset (Fin (copyData x C b r).M1)) : ℚ :=
  (if CopyData.PinCons f T then 1 else 0) * (if CopyData.Fcount f T = F then 1 else 0) *
    varpiG x C b r f * (A (aUG x C b r f) : ℚ)

/-- The coefficient of a term of step (1). -/
noncomputable def c1 (F : ℕ) (A : (Fin x.U.card → Bool) → ℕ) (r : ORec (keyData x C) (params x))
    (f : (copyData x C b r).Fields) (T : Finset (Fin (copyData x C b r).M1))
    (M : Finset (Ps (keyData x C))) : ℚ :=
  (-1) ^ M.card * rowInd b r * zM b r M * ttF F A r f T

variable (b) in
/-- **The sum of step (1)**, with the tree tests as its tests. -/
noncomputable def E1 (ν : NamingG x C b) (F : ℕ) (A : (Fin x.U.card → Bool) → ℕ) :
    Truncation.EqSum :=
  (recs (P := params x) b).toList.flatMap fun r =>
    (FS (b := b) r).toList.flatMap fun f =>
      (CopyData.STC (copyData x C b r)).toList.flatMap fun T =>
        (Mk b).toList.flatMap fun M => [⟨c1 F A r f T M, ttl ν r f T⟩]

/-- All tree tests of `(𝔯, 𝔣, T)` hold. -/
abbrev TT (ν : NamingG x C b) (r : ORec (keyData x C) (params x)) (f : (copyData x C b r).Fields)
    (T : Finset (Fin (copyData x C b r).M1)) : Prop := TTG (ν r) f T

lemma value_E1 (ν : NamingG x C b) (F : ℕ) (A : (Fin x.U.card → Bool) → ℕ) :
    Truncation.value (E1 b ν F A) = ∑ r ∈ recs (P := params x) b, ∑ f ∈ FS (b := b) r,
      ∑ T ∈ CopyData.STC (copyData x C b r), ∑ M ∈ Mk b,
        c1 F A r f T M * (if TT ν r f T then 1 else 0) := by
  unfold E1
  simp only [value_fs, value_single, ttl, prod_ttlG]

lemma zM_eq (r : ORec (keyData x C) (params x)) (M : Finset (Ps (keyData x C))) :
    zM b r M = if M ⊆ (G0 (params x) b).filter (fun p => ZFail b r p) ∨
      (∀ p ∈ M, ZFail b r p) then (if ∀ p ∈ M, ZFail b r p then 1 else 0) else 0 := by
  unfold zM
  have := prod_zz (b := b) r M
  have h2 : (∏ p ∈ M, (zz b r p : ℚ)) = ((∏ p ∈ M, zz b r p : ℤ) : ℚ) := by push_cast; rfl
  rw [h2, this]
  split_ifs <;> simp_all

/-- `enc:marks` for the mark sets of `Mk`. -/
lemma marks_sum (r : ORec (keyData x C) (params x)) (hz : zcount b r < (params x).kstar) :
    ∑ M ∈ Mk b, (-1 : ℚ) ^ M.card * zM b r M = if zcount b r = 0 then 1 else 0 := by
  set W := (G0 (params x) b).filter (fun p => ZFail b r p) with hW
  have hzW : zcount b r = W.card := rfl
  have h1 : ∀ M ∈ Mk b, (-1 : ℚ) ^ M.card * zM b r M =
      if M ⊆ W then (-1 : ℚ) ^ M.card else 0 := by
    intro M hM
    simp only [Mk, mem_filter, mem_powerset] at hM
    unfold zM
    have := prod_zz (b := b) r M
    have h2 : (∏ p ∈ M, (zz b r p : ℚ)) = ((∏ p ∈ M, zz b r p : ℤ) : ℚ) := by push_cast; rfl
    rw [h2, this]
    have hiff : (∀ p ∈ M, ZFail b r p) ↔ M ⊆ W := by
      constructor
      · intro h p hp; rw [hW, mem_filter]; exact ⟨hM.1 hp, h p hp⟩
      · intro h p hp; exact (mem_filter.1 (h hp)).2
    by_cases hs : M ⊆ W
    · rw [if_pos (hiff.2 hs), if_pos hs]; simp
    · rw [if_neg (mt hiff.1 hs), if_neg hs]; simp
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
  have h3 : (Mk b).filter (fun M => M ⊆ W) = W.powerset := by
    ext M
    simp only [Mk, mem_filter, mem_powerset]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h
      refine ⟨⟨h.trans (filter_subset _ _), ?_⟩, h⟩
      exact lt_of_le_of_lt (card_le_card h) (hzW ▸ hz)
  rw [h3]
  have hs := Finset.sum_powerset_neg_one_pow_card (x := W)
  have hs' : ∑ m ∈ W.powerset, (-1 : ℚ) ^ m.card = if W = ∅ then 1 else 0 := by
    have : ((∑ m ∈ W.powerset, (-1 : ℤ) ^ m.card : ℤ) : ℚ) = ((if W = ∅ then 1 else 0 : ℤ) : ℚ) := by
      rw [hs]
    push_cast at this
    rw [this]
  rw [hs']
  by_cases h0 : W = ∅
  · rw [if_pos h0, if_pos (by rw [hzW, h0]; rfl)]
  · rw [if_neg h0, if_neg (by rw [hzW]; exact fun h => h0 (card_eq_zero.1 h))]

/-- **Step (1)**: the value of `E1` is `S_{𝔟,F}(A)`. -/
theorem value_E1_eq {B : ℕ} (hH : x.Hyp B C) (hP : (params x).Pos)
    (hb : b ∈ extBranches (keyData x C) (params x)) (ν : NamingG x C b)
    (hν : ∀ r ∈ recs (P := params x) b, IsNamingG x C b r (ν r)) (F : ℕ)
    (A : (Fin x.U.card → Bool) → ℕ) :
    Truncation.value (E1 b ν F A) = Ssum x C b F A := by
  have hK := Enc8RecId.keyData_good hH
  obtain ⟨-, hRa, hRb, -⟩ := Enc8Rows.rows_exact (keyData x C) (params x) hK hP b hb
  rw [value_E1]
  unfold Ssum
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun r hr => ?_
  -- the tree tests are the Kruskal test
  have hTT : ∀ f : (copyData x C b r).Fields, ∀ T ∈ CopyData.STC (copyData x C b r),
      TT ν r f T ↔ T = CopyData.Tstar f := by
    intro f T hT
    rw [← Enc8RecId.tests_iff f (Enc8Naming.items_ne hb hr) (nT_pos x C) T hT]
    constructor
    · intro h e he
      exact (hν r hr f T hT e _ _).1 (h ⟨e, he⟩)
    · intro h e
      exact (hν r hr f T hT e.1 _ _).2 (h e.1 e.2)
  -- the rows and the marks
  have hrm : rowInd b r * ∑ M ∈ Mk b, (-1 : ℚ) ^ M.card * zM b r M =
      if zcount b r = 0 then 1 else 0 := by
    unfold rowInd
    by_cases hp : ∀ ς ∈ rowsOf (P := params x) b, Passes b r ς
    · rw [if_pos hp, one_mul, marks_sum r (hRa r hr hp)]
    · rw [if_neg hp, zero_mul, if_neg]
      intro h0; exact hp (hRb r hr h0)
  have e1 : ∀ f ∈ FS (b := b) r, ∀ T ∈ CopyData.STC (copyData x C b r),
      ∑ M ∈ Mk b, c1 F A r f T M * (if TT ν r f T then 1 else 0) =
        (if zcount b r = 0 then 1 else 0) * ((if T = CopyData.Tstar f then 1 else 0) *
          ttF F A r f T) := by
    intro f _ T hT
    rw [← hrm]
    unfold c1
    rw [if_congr (hTT f T hT) rfl rfl, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun M _ => ?_
    ring
  rw [Finset.sum_congr rfl fun f hf => Finset.sum_congr rfl fun T hT => e1 f hf T hT]
  unfold FS ttF
  by_cases h0 : zcount b r = 0
  · simp only [if_pos h0, one_mul]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun T _ => ?_
    ring
  · simp only [if_neg h0, zero_mul, Finset.sum_const_zero]

/-! ### Step (2): the truncation of `E1`, expanded into tree codes -/

/-- The coefficient of a tuple of tree codes, times its checks. -/
noncomputable abbrev ctc (ν : NamingG x C b) (r : ORec (keyData x C) (params x))
    (f : (copyData x C b r).Fields) (T : Finset (Fin (copyData x C b r).M1))
    (tc : {e // e ∉ T} → Codes.Code) : ℚ :=
  ctcG (ν r) f T tc

lemma trunc_E1 (ν : NamingG x C b) (F : ℕ) (A : (Fin x.U.card → Bool) → ℕ) (R : ℕ) :
    Truncation.trunc (E1 b ν F A) R = ∑ r ∈ recs (P := params x) b, ∑ f ∈ FS (b := b) r,
      ∑ T ∈ CopyData.STC (copyData x C b r), ∑ M ∈ Mk b,
        c1 F A r f T M * ∑ tc ∈ KT r T R, ctc ν r f T tc := by
  unfold E1
  simp only [trunc_fs, trunc_single, ttl, trunc_ttlG]
  rfl

end Main

end PaperII.Batch8.G.Enc8Final
