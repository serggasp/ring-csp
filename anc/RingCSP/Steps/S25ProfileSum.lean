module

public import RingCSP.Steps.S19ZprofFam
public import RingCSP.Steps.S20Consistent
public import RingCSP.Steps.S21ProfileOf
public import RingCSP.Steps.S22ProdW
public import RingCSP.Steps.S23StruncObj
public import RingCSP.Steps.S24CardProf
public import RingCSP.Steps.S37StruncFull

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps

variable {n g ℓ : ℕ}

private theorem S25_ne {k : ℕ} {Φ : Finset (Clause n)} {D : Fin ℓ → Finset (Clause n)}
    (hk : ∀ E ∈ Φ, ClauseOK k E) (hD : ∀ j, D j ⊆ Φ) {Pm : Finset (Obj n ℓ)}
    (hPm : Pm ⊆ objs Φ D) : ∀ o ∈ Pm, (oCl o).Nonempty := by
  intro o ho
  have h := hPm ho
  simp only [objs, mem_union, mem_image, mem_biUnion, mem_univ, true_and] at h
  rcases h with ⟨E, hE, rfl⟩ | ⟨j, E, hE, rfl⟩
  · exact (hk E hE).1
  · exact (hk E (hD j hE)).1

open Classical in
private theorem S25_reindex {R : Type} [CommRing R] (k nb ρ i : ℕ) (hg : 0 < g)
    (grp : Fin n → Fin g) (Φ : Finset (Clause n)) (D : Fin ℓ → Finset (Clause n))
    (hk : ∀ E ∈ Φ, ClauseOK k E) (hD : ∀ j, D j ⊆ Φ)
    (Wt : (a : Fin g) → GAsg grp a × Finset (Obj n ℓ) → R) :
    ∑ μ ∈ univ.filter (fun μ : Prof g (Mbound Φ D) => Admissible hg grp Φ D k nb ρ i μ),
        Zprof hg grp Φ D μ Wt =
      ∑ φ : Asg n, ∑ Pm ∈ (objs Φ D).powerset.filter (fun Pm =>
          nKind 1 Pm ≤ ρ ∧ (if i = 0 then nKind 0 Pm ≤ nb else nKind 0 Pm = nb + 1)),
        ∏ a, Wt a (famOf hg grp φ Pm a) := by
  have hne : ∀ E ∈ Φ, E.Nonempty := fun E hE => (hk E hE).1
  rw [Finset.sum_congr rfl (fun μ hμ => zprof_eq_fam hg grp Φ D μ
    (Finset.mem_filter.1 hμ).2.1 Wt), Finset.sum_sigma', Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun x hx => ⟨(profile_exists hg grp Φ D x.1 x.2
      (Finset.mem_powerset.1 (Finset.mem_filter.1 (Finset.mem_sigma.1 hx).2).1)).choose,
      famOf hg grp x.1 x.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨φ, Pm⟩ hx
    have hx' := Finset.mem_sigma.1 hx
    obtain ⟨hPm, hc⟩ := Finset.mem_filter.1 hx'.2
    have hPm' := Finset.mem_powerset.1 hPm
    obtain ⟨hS, hB⟩ := (profile_exists hg grp Φ D φ Pm hPm').choose_spec
    refine Finset.mem_sigma.2 ⟨?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      exact (admissible_famOf_iff k nb ρ i hg grp Φ D hk hD φ Pm hPm' _ hS hB).2 hc
    · exact Finset.mem_filter.2 ⟨famOf_mem hg grp Φ D φ Pm hPm',
        famOf_consistent hg grp φ Pm, hB⟩
  · rintro ⟨φ, Pm⟩ hx ⟨φ', Pm'⟩ hx' h
    have h2 := congrArg Sigma.snd h
    simp only at h2
    obtain ⟨rfl, rfl⟩ := famOf_inj hg grp Φ D hne φ φ' Pm Pm'
      (Finset.mem_powerset.1 (Finset.mem_filter.1 (Finset.mem_sigma.1 hx).2).1)
      (Finset.mem_powerset.1 (Finset.mem_filter.1 (Finset.mem_sigma.1 hx').2).1) h2
    rfl
  · rintro ⟨μ, fam⟩ hy
    have hy' := Finset.mem_sigma.1 hy
    have hA := (Finset.mem_filter.1 hy'.1).2
    obtain ⟨hfam, hc, hB⟩ := Finset.mem_filter.1 hy'.2
    obtain ⟨φ, Pm, hPm, rfl⟩ := consistent_exists hg grp Φ D fam hfam hc
    have hcond := (admissible_famOf_iff k nb ρ i hg grp Φ D hk hD φ Pm hPm μ hA.1 hB).1 hA
    have hmem : (⟨φ, Pm⟩ : (_ : Asg n) × Finset (Obj n ℓ)) ∈ univ.sigma (fun _ : Asg n =>
        (objs Φ D).powerset.filter (fun Pm =>
          nKind 1 Pm ≤ ρ ∧ (if i = 0 then nKind 0 Pm ≤ nb else nKind 0 Pm = nb + 1))) :=
      Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hPm, hcond⟩⟩
    refine ⟨⟨φ, Pm⟩, hmem, ?_⟩
    obtain ⟨hS, hB'⟩ := (profile_exists hg grp Φ D φ Pm hPm).choose_spec
    have := profile_unique hg grp _ μ hS hA.1 _ hB' hB
    simp only [this]
  · intro x hx
    rfl

theorem lemProfileSum : LemProfileSum := by
  classical
  intro n k g ℓ nb ρ hg grp Φ D hk hD
  have hne : ∀ Pm ∈ (objs Φ D).powerset, ∀ o ∈ Pm, (oCl o).Nonempty := fun Pm hPm =>
    S25_ne hk hD (Finset.mem_powerset.1 hPm)
  refine ⟨?_, ?_, card_profSym_le Φ D, fun R _ f hρ => strunc_eq_sfull Φ D f ρ hρ⟩
  · intro R _ u
    rw [strunc_f0_eq Φ D nb ρ u hD, S25_reindex k nb ρ 0 hg grp Φ D hk hD]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun Pm hPm => ?_
    rw [prod_W0_famOf hg grp u φ Pm (hne Pm hPm), prod_W1_famOf]
    by_cases hv : ∀ o ∈ Pm, Viol φ (oCl o) <;> by_cases h0 : nKind 0 Pm ≤ nb <;>
      by_cases h1 : nKind 1 Pm ≤ ρ <;> simp [h0, h1]
  · rw [strunc_psi1_eq Φ D nb ρ hD, S25_reindex k nb ρ 1 hg grp Φ D hk hD]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun Pm hPm => ?_
    rw [prod_W1_famOf]
    by_cases hv : ∀ o ∈ Pm, Viol φ (oCl o) <;> by_cases h0 : nKind 0 Pm = nb + 1 <;>
      by_cases h1 : nKind 1 Pm ≤ ρ <;> simp [h0, h1]

end RingCSP.Steps
