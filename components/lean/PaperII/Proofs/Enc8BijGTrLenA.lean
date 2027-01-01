import PaperII.Proofs.Enc8BijGTrSet
import PaperII.Proofs.Enc8TranscriptC
import PaperII.Proofs.Enc8PayloadG4

/-! `enc:bijection` (Part G): **the instruction words of one requested position.** The word of the
instructions of a transcript with its prefix codes splits into the headers (at most `I_0` bits in
all, by the definition of `I_0`) and the codes, each code written with at most two instructions;
a valid code of grade `ρ` for a test of width `L` takes at most `2ρ + 3⌈log₂(2L)⌉ + 1` bits. With
the bounds of `enc:transcript` (at most `2(10h+1) ≤ 2c_0(h+1)` prefix tests, `Σ⌈log₂(2L)⌉ ≤ c_tr λ`),
the word has at most `I_0 + 2(2Σρ + 3c_tr λ + 2c_0(h+1))` bits. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C B : ℕ}

/-- The header bits of an instruction word (Elias list and the flag bit). -/
def hdBits (ins : InsC) : ℕ :=
  (Batch7.RedF.listCode ([sideN ins.1.side, ins.1.lvl] ++ serOb ins.1.ob)).length + 1

/-- The code bits of an instruction word. -/
def cdBits (ins : InsC) : ℕ :=
  match ins.2 with
  | none => 0
  | some κ => (Batch7.PF.codeWord (obWidth ins.1.ob) κ).length

lemma insWord_len (ins : InsC) : (insWord ins).length = hdBits ins + cdBits ins := by
  rcases ins with ⟨i, _ | κ⟩ <;> simp [insWord, hdBits, cdBits] <;> omega

lemma insListWord_len (l : List InsC) :
    (insListWord l).length = (l.map hdBits).sum + (l.map cdBits).sum := by
  rw [Enc8PayloadG.insListWord_length]
  simp only [insWord_len, List.sum_map_add]

/-- The bits of a code of a test of width `L`. -/
def kBits (L : ℕ) (κ : Codes.Code) : ℕ := (Batch7.PF.codeWord L κ).length

lemma cd_none (l : List Instr) : ((l.map fun i => ((i, none) : InsC)).map cdBits).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; rfl

/-- Every code is written by at most two instructions. -/
lemma instrsC_cd : ∀ (obs : List Oblig) (cs : List Codes.Code),
    ((instrsC obs cs).map cdBits).sum ≤ 2 * (((prefTests obs).zip cs).map fun e => kBits e.1.2.2 e.2).sum
  | [], cs => by simp [instrsC]
  | ob :: obs, cs => by
    cases ob with
    | pref o1 o2 L =>
      have ih := instrsC_cd obs cs.tail
      obtain ⟨hlen, hob⟩ := Enc8PayloadG.obInstrs_spec (.pref o1 o2 L)
      have hp : prefTests (.pref o1 o2 L :: obs) = (o1, o2, L) :: prefTests obs := by
        simp [prefTests]
      rcases cs with _ | ⟨κ, cs⟩
      · have h0 := cd_none (obInstrs (.pref o1 o2 L))
        simp only [instrsC, List.head?_nil, List.map_append, List.sum_append, h0, List.tail_nil] at ih ⊢
        simpa using ih
      · have h1 : (((obInstrs (.pref o1 o2 L)).map fun i => (i, some κ)).map cdBits).sum ≤
            2 * kBits L κ := by
          rw [List.map_map]
          have : ∀ y ∈ (obInstrs (.pref o1 o2 L)).map (cdBits ∘ fun i => (i, some κ)), y ≤ kBits L κ := by
            intro y hy
            simp only [List.mem_map, Function.comp] at hy
            obtain ⟨i, hi, rfl⟩ := hy
            simp [cdBits, (hob i hi).1, obWidth, kBits]
          refine (List.sum_le_length_nsmul _ _ this).trans ?_
          simp only [List.length_map, smul_eq_mul]
          exact Nat.mul_le_mul_right _ hlen
        simp only [instrsC, List.head?_cons, List.tail_cons, List.map_append, List.sum_append, hp,
          List.zip_cons_cons, List.map_cons, List.sum_cons] at ih ⊢
        omega
    | sread hm d v =>
      have ih := instrsC_cd obs cs
      have hp : prefTests (.sread hm d v :: obs) = prefTests obs := by simp [prefTests]
      simp only [instrsC, List.map_append, List.sum_append, hp]
      have := cd_none (obInstrs (.sread hm d v))
      omega
    | half o j bit =>
      have ih := instrsC_cd obs cs
      have hp : prefTests (.half o j bit :: obs) = prefTests obs := by simp [prefTests]
      simp only [instrsC, List.map_append, List.sum_append, hp]
      have := cd_none (obInstrs (.half o j bit))
      omega

/-- **A valid code of grade `ρ` for width `L` takes at most `2ρ + 3⌈log₂(2L)⌉ + 1` bits.** -/
lemma kBits_le {L : ℕ} {κ : Codes.Code} (h : κ.Valid L) :
    kBits L κ ≤ 2 * κ.ρ + 3 * Nat.clog 2 (2 * L) + 1 := by
  obtain ⟨h1, h2, -, h4⟩ := h
  unfold kBits
  rw [Enc8PayloadG.codeWord_length, h4]
  have hc : Nat.clog 2 (L + 1) ≤ Nat.clog 2 (2 * L) := Nat.clog_mono_right _ (by omega)
  have hr : κ.rho' ≤ κ.ρ := by unfold Codes.Code.rho'; split_ifs <;> omega
  unfold Codes.Code.sumLen Codes.lamW
  split_ifs with h5
  · omega
  · omega

lemma zip_kBits : ∀ (ts : List (Opnd × Opnd × ℕ)) (cs : List Codes.Code),
    (∀ e ∈ ts.zip cs, e.2.Valid e.1.2.2) →
    ((ts.zip cs).map fun e => kBits e.1.2.2 e.2).sum ≤
      2 * (cs.map Codes.Code.ρ).sum + 3 * (ts.map fun e => Nat.clog 2 (2 * e.2.2)).sum + ts.length
  | [], cs, _ => by simp
  | t :: ts, [], _ => by simp
  | t :: ts, κ :: cs, h => by
    have ih := zip_kBits ts cs (fun e he => h e (by simp [he]))
    have hk := kBits_le (h (t, κ) (by simp))
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.length_cons] at ih hk ⊢
    omega

lemma valid_zip {obs : List Oblig} {cs : List Codes.Code}
    (hval : ∀ j : Fin (prefTests obs).length, ∀ κ, cs[j.1]? = some κ → κ.Valid ((prefTests obs).get j).2.2) :
    ∀ e ∈ (prefTests obs).zip cs, e.2.Valid e.1.2.2 := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hi1 : i < (prefTests obs).length := by simp at hi; omega
  have hi2 : i < cs.length := by simp at hi; omega
  simp only [List.getElem_zip]
  exact hval ⟨i, hi1⟩ _ (List.getElem?_eq_getElem hi2)

variable (x C) in
/-- The bound on the instruction word of one requested position. -/
def posBound (ρs : ℕ) : ℕ :=
  I0G x C + 2 * (2 * ρs + 3 * ctrG x C * (params x).lam + 2 * 10 * ((params x).h + 1))

/-- **The instruction word of one requested position.** -/
theorem insOf_len (hH : x.Hyp B C) {pc : List TItem × List Codes.Code} (hpc : pc ∈ trCodeSet x C) :
    (insListWord (insOf (x := x) (C := C) pc)).length ≤ posBound x C (pc.2.map Codes.Code.ρ).sum := by
  have hhd : ((insOf (x := x) (C := C) pc).map hdBits).sum ≤ I0G x C := by
    unfold I0G
    exact Finset.le_sup (f := fun pc => ((insOf (x := x) (C := C) pc).map hdBits).sum) hpc
  obtain ⟨tr, cs⟩ := pc
  obtain ⟨obs, bits, hr, -, hval⟩ := (mem_trCodeSet_iff hH).1 hpc
  have hins : insOf (x := x) (C := C) (tr, cs) = instrsC obs cs := by
    simp only [insOf, hr]
  have hcd := instrsC_cd obs cs
  have hz := zip_kBits (prefTests obs) cs (valid_zip hval)
  have hpcnt := (Enc8Transcript.replay_progFrom (K := keyData x C) (P := params x) (params x).h 0
    (by omega) tr obs bits hr).1
  have hpl := ((trBound_ctrG' hH) tr obs bits hr).2
  unfold Enc8Transcript.pc at hpcnt
  rw [insListWord_len]
  rw [hins] at hhd ⊢
  unfold posBound
  simp only at hhd ⊢
  nlinarith

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.insOf_len
