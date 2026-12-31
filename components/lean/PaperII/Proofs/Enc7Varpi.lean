import PaperII.Proofs.Enc7TieRank

namespace PaperII.Batch7.Proofs

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF

open Classical

lemma relOf_lt {a b a' b' : ℤ} (h : relOf a b = relOf a' b') : (a < b ↔ a' < b') := by
  unfold relOf at h
  split_ifs at h <;> constructor <;> intro <;> omega

lemma relOf_gt {a b a' b' : ℤ} (h : relOf a b = relOf a' b') : (b < a ↔ b' < a') := by
  unfold relOf at h
  split_ifs at h <;> constructor <;> intro <;> omega

lemma ι_inj (x : RedInput) : Function.Injective (ι x) := (tieRank_spec x).1

lemma test_mem (x : RedInput) (c : Fin (nc x)) (p q : Fin (n x))
    (hp : p ∈ ((cons1 x).get c).scope) (hq : q ∈ ((cons1 x).get c).scope) (hne : p ≠ q)
    (hι : ι x p < ι x q) : ∃ t ∈ testsOfCon (x := x) c, (tests x).get t = (p, q, Sum.inl c) := by
  have hmem : (p, q, (Sum.inl c : Dest x)) ∈ tests x := by
    unfold tests
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, Finset.mem_toList,
      Finset.mem_filter, Finset.mem_product]
    exact Or.inl ⟨c, List.mem_finRange _, (p, q), ⟨⟨hp, hq⟩, hne, hι⟩, rfl⟩
  obtain ⟨t, ht⟩ := List.mem_iff_get.1 hmem
  refine ⟨t, ?_, ht⟩
  simp only [testsOfCon, Finset.mem_filter, Finset.mem_univ, true_and]; rw [ht]

theorem varpiWellDefinedM : PF.VarpiWellDefinedM := by
  intro x _ c rel bb _ bb' _ h
  apply ((cons1 x).get c).inv
  intro p q
  by_cases hpq : p = q
  · subst hpq; simp
  have hne : (p : Fin (n x)) ≠ q := fun e => hpq (Subtype.ext e)
  rcases lt_or_gt_of_ne (fun e => hne (ι_inj x e)) with hl | hl
  · obtain ⟨t, ht, hget⟩ := test_mem x c p q p.2 q.2 hne hl
    have := h t ht (by rw [hget]; exact p.2) (by rw [hget]; exact q.2)
    have hr := this.1.trans this.2.symm
    have e1 : (⟨((tests x).get t).1, by rw [hget]; exact p.2⟩ : ((cons1 x).get c).scope) = p :=
      Subtype.ext (congrArg Prod.fst hget)
    have e2 : (⟨((tests x).get t).2.1, by rw [hget]; exact q.2⟩ : ((cons1 x).get c).scope) = q :=
      Subtype.ext (congrArg (fun z => z.2.1) hget)
    rw [e1, e2] at hr
    exact relOf_lt hr
  · obtain ⟨t, ht, hget⟩ := test_mem x c q p q.2 p.2 (Ne.symm hne) hl
    have := h t ht (by rw [hget]; exact q.2) (by rw [hget]; exact p.2)
    have hr := this.1.trans this.2.symm
    have e1 : (⟨((tests x).get t).1, by rw [hget]; exact q.2⟩ : ((cons1 x).get c).scope) = q :=
      Subtype.ext (congrArg Prod.fst hget)
    have e2 : (⟨((tests x).get t).2.1, by rw [hget]; exact p.2⟩ : ((cons1 x).get c).scope) = p :=
      Subtype.ext (congrArg (fun z => z.2.1) hget)
    rw [e1, e2] at hr
    exact relOf_gt hr

end PaperII.Batch7.Proofs

#print axioms PaperII.Batch7.Proofs.varpiWellDefinedM
