import PaperII.Proofs.Enc8BijGMainVertDec

/-! `enc:bijection` (Part G), vertex part: **record words do not determine the listed
neighbours.** A relative name `relName z y` is the class of `y` and the index of `y` among the
neighbours of `z` of that class in `⌈log₂ ℓ⌉` bits, `ℓ` their number. `RecDG.WF` does not ask the
listed neighbours to be neighbours of `z` in `Γ^pot(𝔟)`; for a vertex `y'` of the class that is
not such a neighbour, the index is `ℓ`, and if `ℓ = 2^m` its `m` low bits are those of `0`. So
`y'` gets the name of the first neighbour of that class (`relName_collide`), and replacing that
neighbour by `y'` in record data keeps it well formed and keeps the record word
(`recWordG_ambiguous`). Hence `decRecG` (a choice among all well-formed data with the word) need
not return the genuine record data, and the views `viewG` of genuine records, read by (C6) and
(C7), depend on that choice. *Resolved*: `RecDG.WF` now asks every listed neighbour to be a
neighbour of `z` in `Γ^pot(𝔟)` (records list edges of `Γ ⊆ Γ^pot(𝔟)`); the witnesses below are
restated with that hypothesis on `y'`, so they no longer apply to a non-neighbour `y'`. Example: the anchor of task `0` when task `0` has a permanent port
and `n ≥ 3`: its neighbours of class `0` are the anchor of task `1` (index `0`) and the first
permanent port (`ℓ = 2`), and the anchor of task `2` gets the name of the anchor of task `1` at
the slot `dumR`. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

lemma natBitsV_two_pow (m : ℕ) : G.natBits m (2 ^ m) = G.natBits m 0 := by
  unfold G.natBits
  congr 1
  funext j
  rw [Nat.testBit_two_pow, Nat.zero_testBit]
  simp only [decide_eq_false_iff_not]
  omega

/-- **Colliding relative names**: a vertex `y'` of class `c` that is not a neighbour of `z` gets
the name of the first neighbour `y` of `z` of class `c` when the number of these neighbours is a
power of two. -/
theorem relName_collide (z y y' : PV x C b) (m : ℕ) (hc : pCls y' = pCls y)
    (hy : (nbrCls z (pCls y)).idxOf y = 0) (hy' : y' ∉ nbrCls z (pCls y))
    (hl : (nbrCls z (pCls y)).length = 2 ^ m) : relName z y' = relName z y := by
  unfold relName
  rw [hc, hy, List.idxOf_eq_length hy', hl, Nat.clog_pow 2 m (by norm_num), natBitsV_two_pow]

/-- Record data with the neighbour at slot `s` replaced by `y'`. -/
def updNb {z : PV x C b} (d : RecDG b z) (s : ESlot) (y' : PV x C b) : RecDG b z :=
  { d with nb := Function.update d.nb s (some y') }

lemma updNb_WF {z : PV x C b} {d : RecDG b z} (hd : d.WF) {s : ESlot} (hs : s ∈ slotsOf b z)
    (y' : PV x C b) (hadj : (potGr b).Adj z y') : (updNb d s y').WF := by
  obtain ⟨own, inc, bdm, bdp, nb⟩ := d
  unfold RecDG.WF at hd ⊢
  dsimp only [updNb] at hd ⊢
  generalize desSlot z = o1 at hd ⊢
  generalize incSlot z = o2 at hd ⊢
  generalize pKind z = o3 at hd ⊢
  obtain ⟨h1, h2, h3, h4, h5⟩ := hd
  refine ⟨h1, h2, h3, fun s' hs' => ?_, fun s' w hw => ?_⟩
  · have hne : s' ≠ s := by rintro rfl; exact hs' hs
    rw [Function.update_of_ne hne]
    exact h4 s' hs'
  · by_cases hne : s' = s
    · subst hne
      rw [Function.update_self, Option.some.injEq] at hw
      exact hw ▸ hadj
    · rw [Function.update_of_ne hne] at hw
      exact h5 s' w hw

lemma updNb_word {z : PV x C b} (d : RecDG b z) (s : ESlot) (y y' : PV x C b)
    (hy : d.nb s = some y) (hn : relName z y' = relName z y) :
    recWordG z (updNb d s y') = recWordG z d := by
  obtain ⟨own, inc, bdm, bdp, nb⟩ := d
  unfold recWordG
  dsimp only [updNb, RecDG.fieldsAt] at hy ⊢
  refine congrArg₂ (· ++ ·) ?_ rfl
  refine List.flatMap_congr fun t _ => ?_
  by_cases ht : t = s
  · subst ht
    rw [Function.update_self, hy]
    dsimp only
    rw [hn]
  · rw [Function.update_of_ne ht]

/-- **Ambiguous record words**: replacing a listed neighbour by a vertex of the same relative name
keeps the record data well formed (`y'` a neighbour of `z` in `Γ^pot(𝔟)`) and keeps the record
word, and changes the data. -/
theorem recWordG_ambiguous {z : PV x C b} (d : RecDG b z) (hd : d.WF) (s : ESlot) (y y' : PV x C b)
    (hs : s ∈ slotsOf b z) (hy : d.nb s = some y) (hn : relName z y' = relName z y) (hne : y ≠ y')
    (hadj : (potGr b).Adj z y') :
    (updNb d s y').WF ∧ recWordG z (updNb d s y') = recWordG z d ∧ updNb d s y' ≠ d := by
  refine ⟨updNb_WF hd hs y' hadj, updNb_word d s y y' hy hn, fun he => hne ?_⟩
  have := congrArg (fun e : RecDG b z => e.nb s) he
  simp only [updNb, Function.update_self, hy, Option.some.injEq] at this
  exact this.symm

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.relName_collide
#print axioms PaperII.Batch8.G.BijG.recWordG_ambiguous
