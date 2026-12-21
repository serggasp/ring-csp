module

public import RingCSP.Chrom.ChDefs
public import RingCSP.Chrom.CoreSem

@[expose] public section

namespace RingCSP.Chrom

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSPSpecChrom RingCSP.Value RingCSP.Unif Groundwork

private theorem CoreRuns_lowV_some {s : CoreSt} {v : ℕ} (h : lowV s = some v) :
    v ∈ s.2.1 ∧ degIn s.2.2 v < s.1 := by
  unfold lowV at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

private theorem CoreRuns_lowV_none {s : CoreSt} (h : lowV s = none) :
    ∀ v ∈ s.2.1, s.1 ≤ degIn s.2.2 v := by
  unfold lowV at h
  intro v hv
  have := List.find?_eq_none.mp h v hv
  simpa using this

private theorem CoreRuns_size_list_le {α : Type} [HasSize α] {l l' : List α}
    (h : l.Sublist l') : size l ≤ size l' := by
  show (l.map fun x => size x + 1).sum + 1 ≤ (l'.map fun x => size x + 1).sum + 1
  have := (h.map (fun x => size x + 1)).sum_le_sum (fun _ _ => Nat.zero_le _)
  omega

private theorem CoreRuns_aux (q : ℕ) (V0 : List ℕ) (E0 : List (ℕ × ℕ)) :
    ∀ n : ℕ, ∀ s : CoreSt, s.2.1.length ≤ n → s.1 = q → StInv s → s.2.1.Sublist V0 →
      s.2.2.Sublist E0 →
      ∃ (s' : CoreSt) (t : ℕ), t ≤ s.2.1.length ∧
        coreM.Reaches (size ((q, V0, E0) : CoreSt)) s' s t ∧
        s'.1 = q ∧ StInv s' ∧ (StCol s' ↔ StCol s) ∧
        (∀ v ∈ s'.2.1, q ≤ degIn s'.2.2 v) ∧ s'.2.1.Sublist V0 ∧ s'.2.2.Sublist E0 := by
  have hsz : ∀ s : CoreSt, s.1 = q → s.2.1.Sublist V0 → s.2.2.Sublist E0 →
      size s ≤ size ((q, V0, E0) : CoreSt) := by
    rintro ⟨q', V, E⟩ hq hV hE
    simp only at hq hV hE
    subst hq
    show size q' + (size V + size E) ≤ size q' + (size V0 + size E0)
    have := CoreRuns_size_list_le hV
    have := CoreRuns_size_list_le hE
    omega
  have hhalt : ∀ s : CoreSt, lowV s = none → s.1 = q → StInv s → s.2.1.Sublist V0 →
      s.2.2.Sublist E0 →
      ∃ (s' : CoreSt) (t : ℕ), t ≤ s.2.1.length ∧
        coreM.Reaches (size ((q, V0, E0) : CoreSt)) s' s t ∧
        s'.1 = q ∧ StInv s' ∧ (StCol s' ↔ StCol s) ∧
        (∀ v ∈ s'.2.1, q ≤ degIn s'.2.2 v) ∧ s'.2.1.Sublist V0 ∧ s'.2.2.Sublist E0 := by
    intro s hl hq hinv hV hE
    refine ⟨s, 0, Nat.zero_le _, ?_, hq, hinv, Iff.rfl, ?_, hV, hE⟩
    · refine Stepped.Reaches.halt ?_ (hsz s hq hV hE)
      show coreOut s = some s
      simp [coreOut, hl]
    · intro v hv
      rw [← hq]
      exact CoreRuns_lowV_none hl v hv
  intro n
  induction n with
  | zero =>
    intro s hlen hq hinv hV hE
    rcases hl : lowV s with _ | v
    · exact hhalt s hl hq hinv hV hE
    · have := (CoreRuns_lowV_some hl).1
      have : s.2.1 = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp_all
  | succ n ih =>
    intro s hlen hq hinv hV hE
    rcases hl : lowV s with _ | v
    · exact hhalt s hl hq hinv hV hE
    · obtain ⟨hvm, -⟩ := CoreRuns_lowV_some hl
      have hstep : coreStep s = (s.1, s.2.1.filter (fun x => x != v),
          s.2.2.filter fun e => !(e.1 == v || e.2 == v)) := by
        simp [coreStep, hl]
      have hlt : (s.2.1.filter (fun x => x != v)).length < s.2.1.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨v, hvm, by simp⟩
      have hinv1 := coreStep_inv s hinv
      have hcol1 := stCol_coreStep s hinv
      rw [hstep] at hinv1 hcol1
      obtain ⟨s', t, ht, hR, h1, h2, h3, h4, h5, h6⟩ :=
        ih (s.1, s.2.1.filter (fun x => x != v), s.2.2.filter fun e => !(e.1 == v || e.2 == v))
          (by simp only; omega) hq hinv1 ((List.filter_sublist).trans hV)
          ((List.filter_sublist).trans hE)
      refine ⟨s', t + 1, by simp only at ht; omega, ?_, h1, h2, h3.trans hcol1, h4, h5, h6⟩
      refine Stepped.Reaches.step ?_ (hsz s hq hV hE) ?_
      · show coreOut s = none
        simp [coreOut, hl]
      · show coreM.Reaches _ s' (coreStep s) t
        rw [hstep]
        exact hR

/-- **H12.** -/
theorem coreM_runs (g : CG) (hg : CGOK g) (q : ℕ) :
    ∃ (s : CoreSt) (t : ℕ), t ≤ (endpts g.2).length + 1 ∧
      coreM.Runs (g, q) t (size ((q, endpts g.2, g.2) : CoreSt)) s ∧
      s.1 = q ∧ StInv s ∧ (StCol s ↔ StCol (q, endpts g.2, g.2)) ∧
      (∀ v ∈ s.2.1, q ≤ degIn s.2.2 v) ∧ s.2.1.length ≤ (endpts g.2).length ∧
      s.2.2.length ≤ g.2.length ∧ size s ≤ size ((q, endpts g.2, g.2) : CoreSt) := by
  obtain ⟨s, t, ht, hR, h1, h2, h3, h4, h5, h6⟩ :=
    CoreRuns_aux q (endpts g.2) g.2 _ ((q, endpts g.2, g.2) : CoreSt) le_rfl rfl
      (stInv_init g hg q) (List.Sublist.refl _) (List.Sublist.refl _)
  refine ⟨s, t, by simp only at ht; omega, hR, h1, h2, h3, h4, h5.length_le, h6.length_le, ?_⟩
  obtain ⟨q', V, E⟩ := s
  simp only at h1 h5 h6
  subst h1
  show size q' + (size V + size E) ≤ size q' + (size (endpts g.2) + size g.2)
  have := CoreRuns_size_list_le h5
  have := CoreRuns_size_list_le h6
  omega

end RingCSP.Chrom
