import PaperII.Proofs.Enc8BijGMainRows
import PaperII.Proofs.Enc8AsmPotCount

/-! `enc:bijection` (Part G): **the copy kind of `ℒ_{𝔟,F,𝔛}` has total length at most
`c_id λ m_host`.** The *copy* link of `v` carries the name of the first present hosted port `y` of
`v` relative to the last permanent port, at most `c_id λ m(y)` bits (the definition of `c_id`).
The present hosted ports of a locally valid term are issuers' ports whose arc exists, at most
`(2t_i+2)⌊n/P_i⌋` of mass `4^i` per level, and ports named by them (of the same mass); so their
total mass is at most `m_host`. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {S : List (Row (keyData x C))}
  {X : Expo.Cand (nPV x C b)}

lemma pMass_pos (z : PV x C b) : 1 ≤ pMass z := by
  unfold pMass potMass
  split_ifs
  · exact Nat.one_le_pow _ _ (by norm_num)
  · exact le_refl _

/-- **A relative name has at most `c_id λ m(w)` bits.** -/
lemma relName_le (z w : PV x C b) :
    (relName z w).length ≤ cidG x C b * ((params x).lam * pMass w) := by
  have hl := Enc8AsmPot.lam_pos' x
  have hm := pMass_pos w
  have hsup : ((relName z w).length + max 1 ((params x).lam * pMass w) - 1) /
      max 1 ((params x).lam * pMass w) ≤ cidG x C b := by
    have := Finset.le_sup (f := fun zw : PV x C b × PV x C b =>
      ((relName zw.1 zw.2).length + max 1 ((params x).lam * pMass zw.2) - 1) /
        max 1 ((params x).lam * pMass zw.2)) (mem_univ (z, w))
    exact this
  have hd' : max 1 ((params x).lam * pMass w) = (params x).lam * pMass w :=
    max_eq_right (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
  rw [hd'] at hsup
  generalize hD : (params x).lam * pMass w = d at hsup ⊢
  generalize (relName z w).length = L at hsup ⊢
  have hdpos : 1 ≤ d := by rw [← hD]; exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have h1 := Nat.div_add_mod (L + d - 1) d
  have h2 := Nat.mod_lt (L + d - 1) (show d > 0 by omega)
  have h3 : L ≤ d * ((L + d - 1) / d) := by omega
  calc L ≤ d * ((L + d - 1) / d) := h3
    _ ≤ d * cidG x C b := Nat.mul_le_mul_left _ hsup
    _ = cidG x C b * d := by ring

/-- The mass of a hosted port of level `i` is `4^i`. -/
lemma pMass_hosted {z : PV x C b} (hk : pKind z = 2) : pMass z = 4 ^ pCls z := by
  obtain ⟨i, ρ, k, y, w, -, -, -, -, -, hcode, -, hcl, -⟩ := Enc8ParamsG.hosted_shape hk
  unfold pMass potMass
  rw [hcode, hcl]
  simp

/-- `m_host` as the sum over the levels. -/
lemma mHost_eq : mHost (keyData x C) (params x) =
    2 * ∑ i : Fin (params x).h, 4 ^ (i : ℕ) * ((2 * (params x).t i + 2) * nP (keyData x C) (params x) i) := by
  unfold mHost
  rw [← Fin.sum_univ_eq_sum_range (fun i => 2 * 4 ^ i * (2 * (params x).t i + 2) * nP (keyData x C) (params x) i),
    mul_sum]
  refine sum_congr rfl fun i _ => by ring

/-- **The issuers' ports whose arc exists have total mass at most `m_host / 2`.** -/
lemma mass_issAll (cr : Fin (keyData x C).n → TaskCore x C) (hr : recOf cr ∈ recs (P := params x) b) :
    ∑ z ∈ issAll (b := b) cr, pMass z ≤
      ∑ i : Fin (params x).h, 4 ^ (i : ℕ) * ((2 * (params x).t i + 2) * nP (keyData x C) (params x) i) := by
  have hsub : issAll (b := b) cr = univ.biUnion fun i : Fin (params x).h => issB (b := b) cr i := by
    ext z
    simp only [issAll, issB, mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · intro hz
      obtain ⟨i, -, -, -, -, hi, -, -, -, -, -, -, hcl, -⟩ := Enc8ParamsG.hosted_shape hz.1.1
      exact ⟨⟨i, hi⟩, hz, hcl⟩
    · rintro ⟨i, hz, -⟩; exact hz
  rw [hsub, sum_biUnion]
  · refine sum_le_sum fun i _ => ?_
    have : ∀ z ∈ issB (b := b) cr i, pMass z = 4 ^ (i : ℕ) := by
      intro z hz
      simp only [issB, mem_filter, mem_univ, true_and] at hz
      rw [pMass_hosted hz.1.1.1, hz.2]
    rw [sum_congr rfl this, sum_const, smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left _ (card_issB cr hr i)
  · intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro z h1 h2
    simp only [issB, mem_filter, mem_univ, true_and] at h1 h2
    exact hij (Fin.ext (h1.2.symm.trans h2.2))

lemma issuerOf_mass {z z0 : PV x C b} (hk : pKind z = 2) (h : issuerOf z = some z0) :
    pMass z0 = pMass z := by
  have hk0 := (Enc8PotEmbed.pkey_of_pidx h).1
  have hk0' : pKind z0 = 2 := by unfold pKind; rw [hk0]; simp [potKey]
  rw [pMass_hosted hk, pMass_hosted hk0']
  unfold pCls
  rw [if_pos hk, if_pos hk0']
  unfold pA
  rw [hk0]
  simp [potKey, kI]

/-- The present hosted ports of the task cells. -/
def presH2 (t : (Lsys b S X).Term) : Finset (PV x C b) := (presT t).filter fun z => pKind z = 2

/-- **The present hosted ports of a locally valid term have total mass at most `m_host`.** -/
theorem mass_presH2 {t : (Lsys b S X).Term} (hv : (Lsys b S X).Valid t)
    (hr : recOf (coresM t) ∈ recs (P := params x) b) :
    ∑ z ∈ presH2 t, pMass z ≤ mHost (keyData x C) (params x) := by
  set I := issAll (b := b) (coresM t)
  set R := (presT t).filter fun z => pKind z = 2 ∧ ¬ IsIssuerPort z
  have hsub : presH2 t ⊆ I ∪ R := by
    intro z hz
    simp only [presH2, mem_filter] at hz
    obtain ⟨hzp, hk2⟩ := hz
    have hz' := hzp
    simp only [presT, mem_filter, mem_univ, true_and] at hz'
    obtain ⟨h1, hp⟩ := hz'
    by_cases hi : IsIssuerPort z
    · refine mem_union_left _ ?_
      simp only [I, issAll, mem_filter, mem_univ, true_and]
      refine ⟨hi, ?_⟩
      have hV := ((validM_iff t).1 hv (.inl (pTask z))).2
      rcases (hV.2.1 ⟨z, rfl, h1⟩ hk2).1 hp with ⟨-, ho⟩ | ⟨hn, -⟩
      · exact ho
      · exact absurd hi hn
    · exact mem_union_right _ (mem_filter.2 ⟨hzp, hk2, hi⟩)
  have hR : ∑ z ∈ R, pMass z ≤ ∑ z ∈ I, pMass z := by
    have key : ∀ z ∈ R, ∃ z0, issuerOf z = some z0 ∧ z0 ∈ I ∧
        otherPort (coresM t (pTask z0)).sl z0 = some z := by
      intro z hz
      simp only [R, presT, mem_filter, mem_univ, true_and] at hz
      obtain ⟨⟨h1, hp⟩, hk2, hni⟩ := hz
      obtain ⟨z0, hz0, hop⟩ := recv_of_present hv hk2 hni hp
      refine ⟨z0, hz0, ?_, hop⟩
      simp only [I, issAll, mem_filter, mem_univ, true_and]
      refine ⟨issuerOf_iss hz0, ?_⟩
      unfold otherPort at hop
      rw [Option.bind_eq_some_iff] at hop
      obtain ⟨w, hw, -⟩ := hop
      rw [hw]; rfl
    obtain ⟨g, hg⟩ : ∃ g : PV x C b → PV x C b, ∀ z, g z = (issuerOf z).getD z := ⟨_, fun _ => rfl⟩
    have hinj : Set.InjOn g (R : Set (PV x C b)) := by
      intro z hz z' hz' e
      obtain ⟨z0, hz0, -, hop⟩ := key z hz
      obtain ⟨z0', hz0', -, hop'⟩ := key z' hz'
      simp only [hg, hz0, hz0', Option.getD_some] at e
      subst e
      rw [hop] at hop'
      exact Option.some.inj hop'
    have hmass : ∀ z ∈ R, pMass z = pMass (g z) := by
      intro z hz
      obtain ⟨z0, hz0, -, -⟩ := key z hz
      have hk2 : pKind z = 2 := (mem_filter.1 hz).2.1
      rw [hg, hz0, Option.getD_some]
      exact (issuerOf_mass hk2 hz0).symm
    calc ∑ z ∈ R, pMass z = ∑ z ∈ R, pMass (g z) := sum_congr rfl hmass
      _ = ∑ y ∈ R.image g, pMass y := (sum_image hinj).symm
      _ ≤ ∑ z ∈ I, pMass z := by
        refine sum_le_sum_of_subset (fun y hy => ?_)
        obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
        obtain ⟨z0, hz0, hI, -⟩ := key z hz
        rw [hg, hz0, Option.getD_some]
        exact hI
  have hI := mass_issAll (coresM t) hr
  calc ∑ z ∈ presH2 t, pMass z ≤ ∑ z ∈ I ∪ R, pMass z := sum_le_sum_of_subset hsub
    _ ≤ ∑ z ∈ I, pMass z + ∑ z ∈ R, pMass z :=
        (Nat.le_add_right _ _).trans (le_of_eq sum_union_inter)
    _ ≤ mHost (keyData x C) (params x) := by
        rw [mHost_eq (x := x) (C := C)]
        exact (Nat.add_le_add hI (hR.trans hI)).trans (le_of_eq (two_mul _).symm)

lemma mem_presH_head {t : (Lsys b S X).Term} {v : Fin (keyData x C).n} {y : PV x C b}
    (h : (presH (t (.inl v)).2).head? = some y) : y ∈ presH2 t ∧ pTask y = v := by
  have hm : y ∈ presH (t (.inl v)).2 := List.mem_of_mem_head? h
  unfold presH at hm
  rw [Finset.mem_sort] at hm
  simp only [mem_filter, mem_univ, true_and] at hm
  obtain ⟨hk2, hh, hp⟩ := hm
  obtain ⟨hv, h1⟩ := hh
  subst hv
  exact ⟨mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h1, hp⟩, hk2⟩, rfl⟩

/-- The task of a copy link. -/
def copyV {m : ℕ} : RL x C b m → Fin (keyData x C).n
  | .copy v => v
  | _ => ⟨0, nT_pos x C⟩

/-- **The copy kind of a locally valid term: total length at most `c_id λ m_host`.** -/
theorem main_copy_len {t : (Lsys b S X).Term} (hv : (Lsys b S X).Valid t)
    (hr : recOf (coresM t) ∈ recs (P := params x) b) :
    ∑ γ ∈ univ.filter (fun γ : (Lsys b S X).Chan => kindT γ.1.2.2 = 2), ((Lsys b S X).outer t).len γ ≤
      cidG x C b * (params x).lam * mHost (keyData x C) (params x) := by
  have h1 := sum_len_le (Lsys b S X) t (fun ϑ => kindT ϑ = 2)
  refine le_trans (by convert h1 using 2; ext γ; simp) ?_
  obtain ⟨c, hc⟩ : ∃ c, c = cidG x C b * (params x).lam := ⟨_, rfl⟩
  rw [← hc]
  obtain ⟨cv, hcv⟩ : ∃ cv : Fin (keyData x C).n → ℕ, ∀ v,
      cv v = ∑ y ∈ (presH2 t).filter (fun y => pTask y = v), c * pMass y := ⟨_, fun _ => rfl⟩
  obtain ⟨vOf, hvOf⟩ : ∃ vOf : (Lsys b S X).Link → Fin (keyData x C).n, ∀ ψ, vOf ψ = copyV ψ.1 :=
    ⟨_, fun _ => rfl⟩
  have hle : ∀ ψ ∈ paidP (Lsys b S X) t (fun ϑ => kindT ϑ = 2), plen (Lsys b S X) t ψ ≤ cv (vOf ψ) := by
    intro ψ hψ
    simp only [paidP, mem_filter, mem_univ, true_and] at hψ
    obtain ⟨v, hq⟩ := kind2_cases ψ.1 hψ.1
    have e : plen (Lsys b S X) t ψ = ((payM b S.length ψ.1 (t (sndR ψ.1))).map List.length).getD 0 := rfl
    have hvo : vOf ψ = v := by rw [hvOf, hq]; rfl
    rw [e, hvo]
    obtain ⟨l, hl⟩ := ψ
    simp only at hq ⊢
    subst hq
    simp only [payM, Option.map_some, Option.getD_some]
    split
    · rename_i y w hy hw
      obtain ⟨hyP, hyv⟩ := mem_presH_head hy
      refine (relName_le w y).trans ?_
      rw [← mul_assoc, ← hc, hcv]
      have : y ∈ (presH2 t).filter (fun y => pTask y = v) := mem_filter.2 ⟨hyP, hyv⟩
      exact single_le_sum (f := fun y => c * pMass y) (fun _ _ => Nat.zero_le _) this
    · exact Nat.zero_le _
  refine (sum_le_sum hle).trans ?_
  have hinj : Set.InjOn vOf (paidP (Lsys b S X) t (fun ϑ => kindT ϑ = 2) : Set _) := by
    intro ψ hψ ψ' hψ' e
    simp only [paidP, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hψ hψ'
    obtain ⟨v, hq⟩ := kind2_cases ψ.1 hψ.1
    obtain ⟨v', hq'⟩ := kind2_cases ψ'.1 hψ'.1
    rw [hvOf, hvOf, hq, hq'] at e
    subst e
    exact Subtype.ext (hq.trans hq'.symm)
  calc ∑ ψ ∈ paidP (Lsys b S X) t (fun ϑ => kindT ϑ = 2), cv (vOf ψ)
      = ∑ v ∈ (paidP (Lsys b S X) t (fun ϑ => kindT ϑ = 2)).image vOf, cv v := (sum_image hinj).symm
    _ ≤ ∑ v, cv v := sum_le_sum_of_subset (subset_univ _)
    _ = ∑ y ∈ presH2 t, c * pMass y := by
        simp only [hcv]
        exact sum_fiberwise (presH2 t) pTask (fun y => c * pMass y)
    _ = c * ∑ y ∈ presH2 t, pMass y := (mul_sum _ _ _).symm
    _ ≤ c * mHost (keyData x C) (params x) := Nat.mul_le_mul_left _ (mass_presH2 hv hr)

/-- **Admissibility of a kept locally valid term of `ℒ_{𝔟,F,𝔛}`** whose record lies in `𝓡_𝔟`, given
the lengths of the kinds edge, assembly, base and array and the assembly weight. -/
theorem admM_of_kept' {F : ℕ} {σE : ℤ × ℤ} {X : Expo.Cand (nPV x C b)}
    {t : (Lsys b (rowsOf (P := params x) b) X).Term} (hv : (Lsys b (rowsOf (P := params x) b) X).Valid t)
    (hr : recOf (coresM t) ∈ recs (P := params x) b)
    (hK : KeptG x C b F σE ⟨X, (Lsys b (rowsOf (P := params x) b) X).outer t⟩)
    (hL : ∀ κ : Fin 8, (κ = 1 ∨ κ = 4 ∨ κ = 6 ∨ κ = 7) →
      ∑ γ ∈ univ.filter (fun γ : (Lsys b (rowsOf (P := params x) b) X).Chan => kindT γ.1.2.2 = κ),
        ((Lsys b (rowsOf (P := params x) b) X).outer t).len γ ≤ lTm x C b (numsG x C b x.μ') κ)
    (hW : ∑ γ : (Lsys b (rowsOf (P := params x) b) X).Chan,
        awG x γ.1.2.2 * ((Lsys b (rowsOf (P := params x) b) X).outer t).cnt γ ≤
      4 * ddG x * mTot (keyData x C) (params x)) :
    (Lsys b (rowsOf (P := params x) b) X).outer t ∈ admSetM x C b X := by
  refine admM_of_kept hv hr hK (fun κ hκ => ?_) hW
  rcases hκ with h | h | h | h | h
  · exact hL κ (Or.inl h)
  · subst h
    exact (main_copy_len hv hr).trans (le_of_eq (by simp [lTm]))
  · exact hL κ (Or.inr (Or.inl h))
  · exact hL κ (Or.inr (Or.inr (Or.inl h)))
  · exact hL κ (Or.inr (Or.inr (Or.inr h)))

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.relName_le
#print axioms PaperII.Batch8.G.BijG.mass_presH2
#print axioms PaperII.Batch8.G.BijG.main_copy_len
#print axioms PaperII.Batch8.G.BijG.admM_of_kept'
