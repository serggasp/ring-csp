/-
Paper II, Appendix A, Part G, `enc:parameters`: the number of candidates of bounded format over
`V^pot(𝔟)` (as `Enc7PFOuter` for Part F).
-/
import PaperII.Proofs.Enc8ParamsG4
import PaperII.Proofs.Enc7PFOuter

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PaperII.Batch8

namespace G

namespace Enc8ParamsG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6
open Batch7.Proofs (mem_filter_any card_small_finsets)

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

/-! ### Compressed edges of a candidate of bounded format -/

lemma termsAt_card (X : Expo.Cand (nPV x C b)) (h : PV x C b) :
    (termsAtN X h).card ≤ (X.cuts.filter fun e => e.hu = h).card +
      (X.cuts.filter fun e => e.hv = h).card := by
  unfold termsAtN
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

lemma comps_host_card (X : Expo.Cand (nPV x C b)) (hX : BoundedFmtG X) (h : PV x C b)
    (hh : h ∈ X.hosts) :
    (X.comps.filter fun cr => cr.host = h).card ≤ 2 * (termsAtN X h).card := by
  have H := hX.2.2.2.2.2 h hh
  simp only at H
  by_cases hT : termsAtN X h = ∅
  · rw [H.1 hT]; simp
  · have hne : (termsAtN X h).Nonempty := Finset.nonempty_iff_ne_empty.2 hT
    have ⟨htree, hV⟩ := H.2 hne
    have hle : (X.comps.filter fun cr => cr.host = h).card + 1 ≤
        (termsAtN X h ∪ (X.comps.filter fun cr => cr.host = h).image Expo.CompRec.u ∪
          (X.comps.filter fun cr => cr.host = h).image Expo.CompRec.v).card := by
      rw [← htree.2]
      apply Nat.succ_le_succ
      refine Finset.card_le_card_of_injOn (fun cr => (cr.u, cr.v)) ?_ ?_
      · intro cr hcr
        have hcr' := Finset.mem_filter.1 hcr
        have hlt := (hX.2.2.2.1 cr hcr'.1).2
        have hu : cr.u ∈ termsAtN X h ∪ (X.comps.filter fun cr => cr.host = h).image Expo.CompRec.u ∪
            (X.comps.filter fun cr => cr.host = h).image Expo.CompRec.v := by
          simp only [Finset.mem_union, Finset.mem_image]
          exact Or.inl (Or.inr ⟨cr, hcr, rfl⟩)
        have hv : cr.v ∈ termsAtN X h ∪ (X.comps.filter fun cr => cr.host = h).image Expo.CompRec.u ∪
            (X.comps.filter fun cr => cr.host = h).image Expo.CompRec.v := by
          simp only [Finset.mem_union, Finset.mem_image]
          exact Or.inr ⟨cr, hcr, rfl⟩
        have hadj : (SimpleGraph.fromRel fun a b => ∃ cr ∈ X.comps.filter (fun cr => cr.host = h),
            cr.u = a ∧ cr.v = b).Adj cr.u cr.v := by
          rw [SimpleGraph.fromRel_adj]
          exact ⟨ne_of_lt hlt, Or.inl ⟨cr, hcr, rfl, rfl⟩⟩
        exact Finset.mem_coe.2 (mem_filter_any.2 ⟨Finset.mem_product.2 ⟨hu, hv⟩, hlt, hadj⟩)
      · intro a ha b hb hab
        have ha' := Finset.mem_filter.1 ha
        have hb' := Finset.mem_filter.1 hb
        simp only [Prod.mk.injEq] at hab
        exact hX.2.2.2.2.1 a ha'.1 b hb'.1 (ha'.2.trans hb'.2.symm) hab.1 hab.2
    have := hne.card_pos
    omega

lemma comps_card (X : Expo.Cand (nPV x C b)) (hX : BoundedFmtG X) :
    X.comps.card ≤ 4 * X.cuts.card := by
  have hfib := Finset.card_eq_sum_card_fiberwise (f := Expo.CompRec.host) (s := X.comps)
    (t := X.hosts) (fun cr hcr => (hX.2.2.2.1 cr hcr).1)
  rw [hfib]
  have h1 : ∀ h ∈ X.hosts, (X.comps.filter fun cr => cr.host = h).card ≤
      2 * ((X.cuts.filter fun e => e.hu = h).card + (X.cuts.filter fun e => e.hv = h).card) :=
    fun h hh => (comps_host_card X hX h hh).trans (Nat.mul_le_mul_left _ (termsAt_card X h))
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hu := Finset.card_eq_sum_card_fiberwise (f := Expo.CutRec.hu) (s := X.cuts)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  have hv := Finset.card_eq_sum_card_fiberwise (f := Expo.CutRec.hv) (s := X.cuts)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  have hu' := Finset.sum_le_sum_of_subset (f := fun h => (X.cuts.filter fun e => e.hu = h).card)
    (Finset.subset_univ X.hosts)
  have hv' := Finset.sum_le_sum_of_subset (f := fun h => (X.cuts.filter fun e => e.hv = h).card)
    (Finset.subset_univ X.hosts)
  omega

/-! ### Candidates of bounded format -/

variable (x C b) in
/-- Raw cut edges and raw compressed edges. -/
abbrev RCutG := Fin (DG x C + 2) × Fin (nPV x C b) × PV x C b × PV x C b × PV x C b × PV x C b

variable (x C b) in
abbrev RCompG := PV x C b × PV x C b × PV x C b × Fin (DG x C + 2) × Fin (nPV x C b)

variable (x C b) in
/-- The code of a raw candidate: hosts with masses and flags, raw cut and compressed edges, and
the statuses of the terminals. -/
abbrev CodeTG := Finset (PV x C b × Fin (massB x + 1) × Bool) × Finset (RCutG x C b) ×
  Finset (RCompG x C b) × Finset (PV x C b × (Fin (DG x C) → Fin 4))

variable (x C b) in
def codeOfG (r : RawCandG x C b) : CodeTG x C b :=
  (r.1.image fun h => (h, r.2.1 h, r.2.2.1 h), r.2.2.2.1, r.2.2.2.2.1,
    (toCandG r).terms.image fun t => (t, r.2.2.2.2.2 t))

lemma toCand_eq_of_code {r r' : RawCandG x C b} (h : codeOfG x C b r = codeOfG x C b r') :
    toCandG r = toCandG r' := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := r
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := r'
  simp only [codeOfG, Prod.mk.injEq] at h
  obtain ⟨h1, h4, h5, h6⟩ := h
  have e1 : a1 = b1 := by
    have := congrArg (Finset.image Prod.fst) h1
    simpa [Finset.image_image, Function.comp_def] using this
  subst e1 h4 h5
  have em : ∀ v ∈ a1, a2 v = b2 v ∧ a3 v = b3 v := by
    intro v hv
    have : (v, a2 v, a3 v) ∈ a1.image fun h => (h, b2 h, b3 h) := by
      rw [← h1]; exact Finset.mem_image.2 ⟨v, hv, rfl⟩
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1 this
    simp only [Prod.mk.injEq] at hw
    obtain ⟨rfl, h2, h3⟩ := hw
    exact ⟨h2.symm, h3.symm⟩
  have hterms : (toCandG (a1, a2, a3, a4, a5, a6)).terms =
      (toCandG (a1, b2, b3, a4, a5, b6)).terms := rfl
  have es : ∀ t ∈ (toCandG (a1, a2, a3, a4, a5, a6)).terms, a6 t = b6 t := by
    intro t ht
    have : (t, a6 t) ∈ (toCandG (a1, b2, b3, a4, a5, b6)).terms.image fun t => (t, b6 t) := by
      rw [← h6]; exact Finset.mem_image.2 ⟨t, ht, rfl⟩
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1 this
    simp only [Prod.mk.injEq] at hw
    obtain ⟨rfl, h2⟩ := hw
    exact h2.symm
  simp only [toCandG, Expo.Cand.mk.injEq, true_and]
  refine ⟨funext fun v => ?_, funext fun v => ?_, funext fun t => funext fun j => ?_⟩
  · split_ifs with hv
    · rw [(em v hv).1]
    · rfl
  · by_cases hv : v ∈ a1
    · simp [hv, (em v hv).2]
    · simp [hv]
  · split_ifs with ht
    · rw [es t ht.1]
    · rfl

variable (x C b) in
/-- A raw candidate of a candidate. -/
def rawOfG (X : Expo.Cand (nPV x C b)) : RawCandG x C b :=
  Classical.epsilon fun r => toCandG r = X

lemma toCand_rawOf {X : Expo.Cand (nPV x C b)} (hX : X ∈ candSetG x C b) :
    toCandG (rawOfG x C b X) = X := by
  have := (Finset.mem_filter.1 hX).1
  obtain ⟨r, -, hr⟩ := Finset.mem_image.1 this
  exact Classical.epsilon_spec (p := fun r => toCandG r = X) ⟨r, hr⟩

lemma toCand_cuts_card (r : RawCandG x C b) : (toCandG r).cuts.card = r.2.2.2.1.card := by
  simp only [toCandG]
  refine Finset.card_image_of_injective _ ?_
  intro c c' h
  simp only [Expo.CutRec.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ := h
  ext <;> simp_all [Fin.ext_iff]

lemma toCand_comps_card (r : RawCandG x C b) : (toCandG r).comps.card = r.2.2.2.2.1.card := by
  simp only [toCandG]
  refine Finset.card_image_of_injective _ ?_
  intro c c' h
  simp only [Expo.CompRec.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  ext <;> simp_all [Fin.ext_iff]

variable (x C) in
/-- The bound `⌊(8|V(Γ)| + B_e)/B_e⌋` on the number of hosts. -/
def h0G : ℕ := (8 * mTot (keyData x C) (params x) + (params x).Be) / (params x).Be

lemma hosts_le {X : Expo.Cand (nPV x C b)} (hX : BoundedFmtG X) (hBe : 0 < (params x).Be) :
    X.hosts.card ≤ h0G x C :=
  (Nat.le_div_iff_mul_le hBe).2 hX.1

theorem candSet_card (hBe : 0 < (params x).Be) :
    (candSetG x C b).card ≤
      (Fintype.card (PV x C b × Fin (massB x + 1) × Bool) + 1) ^ h0G x C *
      ((Fintype.card (RCutG x C b) + 1) ^ h0G x C * ((Fintype.card (RCompG x C b) + 1) ^ (4 * h0G x C) *
      (Fintype.card (PV x C b × (Fin (DG x C) → Fin 4)) + 1) ^ (2 * h0G x C))) := by
  let S1 := (Finset.univ : Finset (Finset (PV x C b × Fin (massB x + 1) × Bool))).filter
    fun s => s.card ≤ h0G x C
  let S2 := (Finset.univ : Finset (Finset (RCutG x C b))).filter fun s => s.card ≤ h0G x C
  let S3 := (Finset.univ : Finset (Finset (RCompG x C b))).filter fun s => s.card ≤ 4 * h0G x C
  let S4 := (Finset.univ : Finset (Finset (PV x C b × (Fin (DG x C) → Fin 4)))).filter
    fun s => s.card ≤ 2 * h0G x C
  have hmaps : ∀ X ∈ candSetG x C b, codeOfG x C b (rawOfG x C b X) ∈ S1 ×ˢ S2 ×ˢ S3 ×ˢ S4 := by
    intro X hX
    have hB := (Finset.mem_filter.1 hX).2
    have hr := toCand_rawOf hX
    set r := rawOfG x C b X
    have hh : r.1.card ≤ h0G x C := by
      have := hosts_le hB hBe; rw [← hr] at this; exact this
    have hc : r.2.2.2.1.card ≤ h0G x C := by
      have h1 := hB.2.1
      rw [← hr, toCand_cuts_card] at h1
      have : (toCandG r).hosts = r.1 := rfl
      rw [this] at h1; omega
    have hp : r.2.2.2.2.1.card ≤ 4 * h0G x C := by
      have h1 := comps_card X hB
      rw [← hr, toCand_cuts_card, toCand_comps_card] at h1; omega
    have ht : (toCandG r).terms.card ≤ 2 * h0G x C := by
      unfold Expo.Cand.terms
      have := (Finset.card_union_le _ _).trans
        (Nat.add_le_add (Finset.card_image_le (s := (toCandG r).cuts) (f := Expo.CutRec.u))
          (Finset.card_image_le (s := (toCandG r).cuts) (f := Expo.CutRec.v)))
      rw [toCand_cuts_card] at this; omega
    simp only [codeOfG, Finset.mem_product, S1, S2, S3, S4, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨Finset.card_image_le.trans hh, hc, hp, Finset.card_image_le.trans ht⟩
  have hinj : Set.InjOn (fun X => codeOfG x C b (rawOfG x C b X)) (candSetG x C b) := by
    intro X hX X' hX' h
    have := toCand_eq_of_code h
    rwa [toCand_rawOf hX, toCand_rawOf hX'] at this
  refine (Finset.card_le_card_of_injOn _ hmaps hinj).trans ?_
  simp only [Finset.card_product]
  exact Nat.mul_le_mul
    (card_small_finsets (PV x C b × Fin (massB x + 1) × Bool) (h0G x C) S1
      fun s hs => (mem_filter_any.1 hs).2)
    (Nat.mul_le_mul
    (card_small_finsets (RCutG x C b) (h0G x C) S2 fun s hs => (mem_filter_any.1 hs).2)
    (Nat.mul_le_mul
    (card_small_finsets (RCompG x C b) (4 * h0G x C) S3 fun s hs => (mem_filter_any.1 hs).2)
    (card_small_finsets (PV x C b × (Fin (DG x C) → Fin 4)) (2 * h0G x C) S4
      fun s hs => (mem_filter_any.1 hs).2)))


end

end Enc8ParamsG

end G

end PaperII.Batch8

#print axioms PaperII.Batch8.G.Enc8ParamsG.candSet_card
