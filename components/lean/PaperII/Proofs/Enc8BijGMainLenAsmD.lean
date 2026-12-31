import PaperII.Proofs.Enc8BijGMainLenAsmC

/-! `enc:bijection` (Part G): **the assembly bounds of a vertex part from the assembly data.**
The assembly weight of a vertex part is `Σ_k 2^k cnt_k`, with `cnt_k` the number of vertices with
`ptr_z = (·, k)` (`asmWt_eq`), the form of `enc:assembly-fixed` (b). The assembly length is at
most `(𝔡 + 1) Σ_{y ∈ P} (|R_y| + 3)` if the senders store the records `R_y` of the vertices of
their sets `out_z`, these sets lie in `P` and every vertex lies in at most `𝔡 + 1` of them
(`enc:assembly-fixed` (c)) (`asmLen_le_of`); so it is at most `lTm 4` if
`Σ_{y ∈ P} (|R_y| + 3) ≤ V_max(r_0^G + 3) + 3c_id λ m_tot + 2b_tr` (`asmLen_le_lTm`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

/-- The pointer of a vertex in a vertex part (`none` if absent). -/
def ptrAt (vp : VP b) (z : PV x C b) : Option (PV x C b × Fin (KmaxG x + 1)) :=
  (vAt vp z).bind fun val => val.1.2.ptr

/-- The set `out_z` of a vertex with a pointer (empty otherwise). -/
def outAt (vp : VP b) (z : PV x C b) : Finset (PV x C b) :=
  match vAt vp z with
  | some val => if val.1.2.ptr.isSome then val.1.2.out z else ∅
  | none => ∅

/-- The stored record words of a vertex (empty if absent). -/
def recsAt (vp : VP b) (z : PV x C b) : PV x C b → List Bool :=
  match vAt vp z with
  | some val => val.1.2.recs
  | none => fun _ => []

/-- The weight of a pointer. -/
def wOf (o : Option (PV x C b × Fin (KmaxG x + 1))) : ℕ :=
  match o with
  | some q => 2 ^ (q.2 : ℕ)
  | none => 0

lemma wAt_wOf (vp : VP b) (z : PV x C b) : wAt vp z = wOf (ptrAt vp z) := by
  unfold wAt ptrAt
  cases vAt vp z with
  | none => rfl
  | some val => rfl

lemma wOf_eq (o : Option (PV x C b × Fin (KmaxG x + 1))) :
    wOf o = ∑ k : Fin (KmaxG x + 1), if ∃ p, o = some (p, k) then 2 ^ (k : ℕ) else 0 := by
  rcases o with _ | ⟨p, q⟩
  · simp [wOf]
  · rw [sum_eq_single q]
    · rw [if_pos ⟨p, rfl⟩]; rfl
    · intro k _ hk
      rw [if_neg]
      rintro ⟨p', hp⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      exact hk hp.2.symm
    · simp

lemma wAt_eq (vp : VP b) (z : PV x C b) :
    wAt vp z = ∑ k : Fin (KmaxG x + 1), if ∃ p, ptrAt vp z = some (p, k) then 2 ^ (k : ℕ) else 0 := by
  rw [wAt_wOf, wOf_eq]

/-- **The assembly weight is `Σ_k 2^k cnt_k`.** -/
theorem asmWt_eq (vp : VP b) :
    asmWt b vp = ∑ k : Fin (KmaxG x + 1),
      2 ^ (k : ℕ) * (univ.filter fun z => ∃ p, ptrAt vp z = some (p, k)).card := by
  unfold asmWt
  simp only [wAt_eq]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]

lemma lAt_le (vp : VP b) (z : PV x C b) :
    lAt vp z ≤ ∑ y ∈ outAt vp z, ((recsAt vp z y).length + 3) := by
  unfold lAt outAt recsAt
  cases hv : vAt vp z with
  | none => simp
  | some val =>
    simp only
    split_ifs with hp
    · have hS : z ∈ val.1.2.S := by
        obtain ⟨-, hS, -⟩ := val.2.2
        exact hS
      have hz : z ∈ val.1.2.out z := by
        unfold CompG.out
        split_ifs
        · exact hS
        · exact mem_singleton_self z
      have := nodeWordG_length_le z (val.1.2.out z) val.1.2.recs
      rwa [insert_eq_of_mem hz] at this
    · exact Nat.zero_le _

/-- **The assembly length from the stored records and the multiplicity of the sets `out_z`.** -/
theorem asmLen_le_of (vp : VP b) (R : PV x C b → List Bool) (P : Finset (PV x C b))
    (hR : ∀ z y, y ∈ outAt vp z → recsAt vp z y = R y) (hP : ∀ z, outAt vp z ⊆ P)
    (hM : ∀ y, (univ.filter fun z => y ∈ outAt vp z).card ≤ ddG x + 1) :
    asmLen b vp ≤ (ddG x + 1) * ∑ y ∈ P, ((R y).length + 3) := by
  calc asmLen b vp ≤ ∑ z, ∑ y ∈ outAt vp z, ((R y).length + 3) := by
        refine sum_le_sum fun z _ => (lAt_le vp z).trans (le_of_eq ?_)
        exact sum_congr rfl fun y hy => by rw [hR z y hy]
    _ = ∑ z, ∑ y ∈ P, if y ∈ outAt vp z then (R y).length + 3 else 0 := by
        refine sum_congr rfl fun z _ => ?_
        rw [sum_ite_mem, inter_eq_right.2 (hP z)]
    _ = ∑ y ∈ P, (univ.filter fun z => y ∈ outAt vp z).card * ((R y).length + 3) := by
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        rw [← sum_filter, sum_const, smul_eq_mul]
    _ ≤ ∑ y ∈ P, (ddG x + 1) * ((R y).length + 3) :=
        sum_le_sum fun y _ => Nat.mul_le_mul_right _ (hM y)
    _ = (ddG x + 1) * ∑ y ∈ P, ((R y).length + 3) := (mul_sum _ _ _).symm

/-- **The assembly length is at most `lTm 4`** under the record budget
`Σ_{y ∈ P} (|R_y| + 3) ≤ V_max(r_0^G + 3) + 3c_id λ m_tot + 2b_tr`. -/
theorem asmLen_le_lTm (vp : VP b) (R : PV x C b → List Bool) (P : Finset (PV x C b))
    (hR : ∀ z y, y ∈ outAt vp z → recsAt vp z y = R y) (hP : ∀ z, outAt vp z ⊆ P)
    (hM : ∀ y, (univ.filter fun z => y ∈ outAt vp z).card ≤ ddG x + 1)
    (hB : ∑ y ∈ P, ((R y).length + 3) ≤ Vmax (keyData x C) (params x) * (r0G x C + 3) +
      3 * cidG x C b * (params x).lam * mTot (keyData x C) (params x) + 2 * btrG x C (numsG x C b x.μ')) :
    asmLen b vp ≤ lTm x C b (numsG x C b x.μ') 4 :=
  (asmLen_le_of vp R P hR hP hM).trans (Nat.mul_le_mul_left _ hB)

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.asmWt_eq
#print axioms PaperII.Batch8.G.BijG.asmLen_le_of
#print axioms PaperII.Batch8.G.BijG.asmLen_le_lTm
