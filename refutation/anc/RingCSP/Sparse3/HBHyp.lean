module

public import RingCSP.Sparse3.HBSet

@[expose] public section

namespace RingCSP.Sparse3

theorem HBHyp_hins (e : List ℕ) (h : List (List ℕ)) (hh : h.Nodup) :
    (hins e h).Nodup ∧ ∀ x, x ∈ hins e h ↔ x = e ∨ x ∈ h := by
  unfold hins
  by_cases hc : h.contains e = true
  · rw [if_pos hc]
    have hm : e ∈ h := List.contains_iff_mem.mp hc
    refine ⟨hh, fun x => ⟨fun hx => Or.inr hx, fun hx => ?_⟩⟩
    rcases hx with rfl | hx
    · exact hm
    · exact hx
  · rw [if_neg hc]
    have hm : e ∉ h := fun hm => hc (List.contains_iff_mem.mpr hm)
    refine ⟨?_, fun x => ?_⟩
    · rw [List.nodup_append]
      refine ⟨hh, List.nodup_singleton e, ?_⟩
      intro a ha b hb hab
      rw [List.mem_singleton] at hb
      rw [hb] at hab
      rw [hab] at ha
      exact hm ha
    · rw [List.mem_append, List.mem_singleton, or_comm]

theorem HBHyp_hunion (h f : List (List ℕ)) (hh : h.Nodup) :
    (hunion h f).Nodup ∧ ∀ x, x ∈ hunion h f ↔ x ∈ h ∨ x ∈ f := by
  induction f generalizing h with
  | nil => exact ⟨hh, fun x => by simp [hunion]⟩
  | cons e f ih =>
    have hi := HBHyp_hins e h hh
    have key : hunion h (e :: f) = hunion (hins e h) f := rfl
    have hu := ih (hins e h) hi.1
    rw [key]
    refine ⟨hu.1, fun x => ?_⟩
    rw [hu.2 x, hi.2 x, List.mem_cons]
    tauto

theorem HBHyp_hdedup (h : List (List ℕ)) : (hdedup h).Nodup ∧ ∀ x, x ∈ hdedup h ↔ x ∈ h := by
  have hu := HBHyp_hunion [] h List.nodup_nil
  unfold hdedup
  exact ⟨hu.1, fun x => by rw [hu.2 x]; simp⟩

theorem HBHyp_hmin (h : List (List ℕ)) (hh : h.Nodup) :
    (hmin h).Nodup ∧
      ∀ x, x ∈ hmin h ↔ x ∈ h ∧ ∀ e ∈ h, e.toFinset ⊆ x.toFinset → e = x := by
  unfold hmin
  refine ⟨hh.filter _, fun x => ?_⟩
  rw [List.mem_filter]
  constructor
  · rintro ⟨hx, hall⟩
    refine ⟨hx, fun e he hsub => ?_⟩
    have h1 := List.all_eq_true.mp hall e he
    have h2 : lsub e x = true := (HBSet_lsub e x).mpr hsub
    simp [h2] at h1
    exact h1
  · rintro ⟨hx, hall⟩
    refine ⟨hx, List.all_eq_true.mpr fun e he => ?_⟩
    by_cases hs : lsub e x = true
    · have hsub := (HBSet_lsub e x).mp hs
      have heq := hall e he hsub
      subst heq
      simp
    · simp [hs]

theorem HBHyp_hlink (q : List ℕ) (h : List (List ℕ)) :
    (hlink q h).Nodup ∧
      ∀ x, x ∈ hlink q h ↔ ∃ e ∈ h, q.toFinset ⊆ e.toFinset ∧ e ≠ q ∧ x = ldiff e q := by
  unfold hlink
  refine ⟨(HBHyp_hdedup _).1, fun x => ?_⟩
  rw [(HBHyp_hdedup _).2 x, List.mem_map]
  constructor
  · rintro ⟨e, he, rfl⟩
    rw [List.mem_filter] at he
    obtain ⟨he1, he2⟩ := he
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at he2
    exact ⟨e, he1, (HBSet_lsub q e).mp he2.1, he2.2, rfl⟩
  · rintro ⟨e, he, hsub, hne, rfl⟩
    exact ⟨e, List.mem_filter.mpr ⟨he, by simp [(HBSet_lsub q e).mpr hsub, hne]⟩, rfl⟩

theorem HBHyp_hslink (l : List ℕ) (h : List (List ℕ)) (s : ℕ) :
    (hslink l h s).Nodup ∧
      ∀ x, x ∈ hslink l h s ↔ ∃ e ∈ h, e.length = s ∧ l.toFinset ⊆ e.toFinset ∧ x = ldiff e l := by
  unfold hslink
  refine ⟨(HBHyp_hdedup _).1, fun x => ?_⟩
  rw [(HBHyp_hdedup _).2 x, List.mem_map]
  constructor
  · rintro ⟨e, he, rfl⟩
    rw [List.mem_filter] at he
    obtain ⟨he1, he2⟩ := he
    simp only [Bool.and_eq_true, beq_iff_eq] at he2
    exact ⟨e, he1, he2.1, (HBSet_lsub l e).mp he2.2, rfl⟩
  · rintro ⟨e, he, hlen, hsub, rfl⟩
    exact ⟨e, List.mem_filter.mpr ⟨he, by simp [hlen, (HBSet_lsub l e).mpr hsub]⟩, rfl⟩

end RingCSP.Sparse3
