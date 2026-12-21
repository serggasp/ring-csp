module

public import RingCSP.Steps.ProfDefs

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps

variable {n g ℓ : ℕ}

private theorem S19_ord_comm {g : ℕ} {a b : Fin g} (h : a ≠ b) : ord a b = ord b a := by
  unfold ord
  rcases lt_trichotomy a b with hab | hab | hab
  · simp [hab, not_lt.mpr hab.le]
  · exact absurd hab h
  · simp [hab, not_lt.mpr hab.le]

private theorem S19_ord_of_lt {g : ℕ} {a b : Fin g} (h : a < b) : ord a b = (a, b) := by
  simp [ord, h]

open Classical in
theorem zprof_eq_fam {R : Type} [CommRing R] (hg : 0 < g) (grp : Fin n → Fin g)
    (Φ : Finset (Clause n)) (D : Fin ℓ → Finset (Clause n)) {M : ℕ} (μ : Prof g M) (hμ : ProfSym μ)
    (Wt : (a : Fin g) → GAsg grp a × Finset (Obj n ℓ) → R) :
    Zprof hg grp Φ D μ Wt =
      ∑ fam ∈ (Fintype.piFinset (settings hg grp Φ D)).filter
          (fun fam => Consistent hg grp fam ∧ ∀ a, Belongs hg grp μ a (fam a)),
        ∏ a, Wt a (fam a) := by
  set P : (a : Fin g) → (Fin g × Fin g → Finset (Obj n ℓ) × Finset (Obj n ℓ)) →
      GAsg grp a × Finset (Obj n ℓ) → Prop := fun a z s => Belongs hg grp μ a s ∧
      ∀ b, b ≠ a → (s.2.filter fun o => kind o = 0 ∧ ord a b ∈ tests hg grp o) = (z (ord a b)).1 ∧
        (s.2.filter fun o => kind o = 1 ∧ ord a b ∈ tests hg grp o) = (z (ord a b)).2 with hP
  set z0 : Fam grp ℓ → Fin g × Fin g → Finset (Obj n ℓ) × Finset (Obj n ℓ) := fun fam p =>
    if p.1 < p.2 then (TestSet hg grp 0 p.1 p.2 (fam p.1).2, TestSet hg grp 1 p.1 p.2 (fam p.1).2)
    else (∅, ∅) with hz0
  -- uniqueness
  have huniq : ∀ fam : Fam grp ℓ, ∀ z ∈ Fintype.piFinset (zdom hg grp Φ D μ),
      (∀ a, P a z (fam a)) → z = z0 fam := by
    intro fam z hz hPa
    funext p
    rw [Fintype.mem_piFinset] at hz
    obtain ⟨x, y⟩ := p
    by_cases h : x < y
    · have := (hPa x).2 y (ne_of_gt h)
      simp only [S19_ord_of_lt h] at this
      simp only [hz0, h, ite_true, TestSet, S19_ord_of_lt h]
      exact Prod.ext this.1.symm this.2.symm
    · have := hz (x, y)
      simp only [zdom, h, ite_false, Finset.mem_singleton] at this
      simp only [hz0, h, ite_false, this]
  -- conditions give consistency
  have hcons : ∀ fam : Fam grp ℓ, ∀ z, (∀ a, P a z (fam a)) →
      Consistent hg grp fam ∧ ∀ a, Belongs hg grp μ a (fam a) := by
    intro fam z hPa
    refine ⟨fun a b hab κ hκ => ?_, fun a => (hPa a).1⟩
    have h1 := (hPa a).2 b (Ne.symm hab)
    have h2 := (hPa b).2 a hab
    have e : z (ord b a) = z (ord a b) := (congrArg z (S19_ord_comm hab)).symm
    rw [e] at h2
    interval_cases κ
    · simp only [TestSet]; rw [h1.1, h2.1]
    · simp only [TestSet]; rw [h1.2, h2.2]
  -- existence
  have hex : ∀ fam ∈ Fintype.piFinset (settings hg grp Φ D),
      (Consistent hg grp fam ∧ ∀ a, Belongs hg grp μ a (fam a)) →
      z0 fam ∈ Fintype.piFinset (zdom hg grp Φ D μ) ∧ ∀ a, P a (z0 fam) (fam a) := by
    intro fam hfam ⟨hC, hB⟩
    rw [Fintype.mem_piFinset] at hfam
    refine ⟨Fintype.mem_piFinset.mpr fun p => ?_, fun a => ⟨hB a, fun b hb => ?_⟩⟩
    · by_cases h : p.1 < p.2
      · have hs := hfam p.1
        simp only [settings, Finset.mem_product, Finset.mem_powerset] at hs
        have hsub : ∀ κ, TestSet hg grp κ p.1 p.2 (fam p.1).2 ⊆ testObjs hg grp Φ D p κ := by
          intro κ o ho
          simp only [TestSet, Finset.mem_filter] at ho
          have := hs.2 ho.1
          simp only [objsAt, Finset.mem_filter] at this
          simp only [testObjs, Finset.mem_filter]
          refine ⟨this.1, ho.2.1, ?_⟩
          have := ho.2.2
          rwa [S19_ord_of_lt h] at this
        have hc := fun κ : Fin 2 => ((hB p.1) κ).2 p.2 (ne_of_gt h)
        simp only [zdom, h, ite_true, hz0, Finset.mem_product, Finset.mem_powersetCard]
        refine ⟨⟨hsub 0, ?_⟩, ⟨hsub 1, ?_⟩⟩
        · simpa [TestSet] using hc 0
        · simpa [TestSet] using hc 1
      · simp [zdom, h, hz0]
    · rcases lt_or_gt_of_ne hb with h | h
      · -- b < a
        have hab : ord a b = (b, a) := by rw [S19_ord_comm hb.symm]; exact S19_ord_of_lt h
        have hc0 := hC a b hb.symm 0 (by norm_num)
        have hc1 := hC a b hb.symm 1 (by norm_num)
        simp only [hab, hz0, h, ite_true, TestSet, S19_ord_of_lt h] at hc0 hc1 ⊢
        exact ⟨hc0, hc1⟩
      · have hab : ord a b = (a, b) := S19_ord_of_lt h
        simp [hab, hz0, h, TestSet]
  have hpi : ∀ z, Fintype.piFinset (fun a => (settings hg grp Φ D a).filter (fun s => P a z s)) =
      (Fintype.piFinset (settings hg grp Φ D)).filter (fun fam => ∀ a, P a z (fam a)) := by
    intro z; ext fam
    simp only [Fintype.mem_piFinset, Finset.mem_filter, forall_and]
  have hL : Zprof hg grp Φ D μ Wt = ∑ z ∈ Fintype.piFinset (zdom hg grp Φ D μ),
      ∑ fam ∈ Fintype.piFinset (fun a => (settings hg grp Φ D a).filter (fun s => P a z s)),
        ∏ a, Wt a (fam a) := by
    unfold Zprof cvalP
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.prod_univ_sum]
  rw [hL]
  simp_rw [hpi, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun fam hfam => ?_
  split_ifs with hQ
  · obtain ⟨hz0m, hz0P⟩ := hex fam hfam hQ
    rw [Finset.sum_eq_single_of_mem (z0 fam) hz0m]
    · simp [hz0P]
    · intro z hz hne
      exact ite_eq_right_iff.mpr fun hPa => absurd (huniq fam z hz hPa) hne
  · refine Finset.sum_eq_zero fun z _ => ?_
    exact ite_eq_right_iff.mpr fun hPa => absurd (hcons fam z hPa) hQ

end RingCSP.Steps
