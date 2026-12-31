import PaperII.Spec.Batch7

/-! A tie rank exists (part of `enc:keys`), for every input. -/

namespace PaperII.Batch7.Proofs

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7

open Classical

/-- An acyclic relation on `Fin m` has an injective rank function below `m`, increasing along the
relation. -/
lemma exists_rank {m : ℕ} (R : Fin m → Fin m → Prop) (hac : ∀ a, ¬ Relation.TransGen R a a) :
    ∃ f : Fin m → ℕ, Function.Injective f ∧ (∀ a, f a < m) ∧ ∀ a b, R a b → f a < f b := by
  have : IsTrans (Fin m) (Relation.TransGen R) := ⟨fun _ _ _ => Relation.TransGen.trans⟩
  have : Std.Irrefl (Relation.TransGen R) := ⟨hac⟩
  have hwf : WellFounded (Relation.TransGen R) :=
    Finite.wellFounded_of_trans_of_irrefl _
  let key : Fin m → Lex (Ordinal × ℕ) := fun a => toLex (WellFounded.rank (Relation.TransGen R) a, a.val)
  let f : Fin m → ℕ := fun a => (Finset.univ.filter fun b => key b < key a).card
  have mono : ∀ a b, key a < key b → f a < f b := by
    intro a b h
    apply Finset.card_lt_card
    refine ⟨fun c hc => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; exact hc.trans h
    · have : a ∈ Finset.univ.filter fun c => key c < key a := hsub (by simp [h])
      simp at this
  refine ⟨f, fun a b hab => ?_, fun a => ?_, fun a b hab => mono a b ?_⟩
  · rcases lt_trichotomy (key a) (key b) with h | h | h
    · exact absurd hab (mono a b h).ne
    · have := congrArg (fun p => (ofLex p).2) h; exact Fin.ext this
    · exact absurd hab (mono b a h).ne'
  · calc f a < (Finset.univ : Finset (Fin m)).card := by
          apply Finset.card_lt_card
          refine ⟨Finset.subset_univ _, fun hsub => ?_⟩
          have : a ∈ Finset.univ.filter fun c => key c < key a := hsub (Finset.mem_univ a)
          simp at this
      _ = m := by simp
  · exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (WellFounded.rank_lt_of_rel (Relation.TransGen.single hab)))


namespace TieRank

variable (x : RedInput)

/-- The arcs along which a tie rank must increase. -/
def Arc (a b : Fin (NF.nT x)) : Prop :=
  ∃ c ∈ NF.cmp1 x, (c.strict = false ∧ c.x = a ∧ c.x' = b) ∨ (c.strict = true ∧ c.x' = a ∧ c.x = b)

lemma old_inj {u v : Fin x.I0.n0} (h : NF.old x u = NF.old x v) : u = v := by
  simp only [NF.old, Fin.ext_iff] at h; exact Fin.ext h

lemma twin_inj {u v : Fin x.I0.n0} (h : NF.twin x u = NF.twin x v) : u = v := by
  simp only [NF.twin, Fin.ext_iff] at h; exact Fin.ext (by omega)

lemma old_ne_twin (u v : Fin x.I0.n0) : NF.old x u ≠ NF.twin x v := by
  simp only [NF.old, NF.twin, ne_eq, Fin.ext_iff]; omega

lemma arc_cases {a b : Fin (NF.nT x)} (h : Arc x a b) :
    (∃ u v, a = NF.old x u ∧ b = NF.old x v ∧ NF.cmpArc x u v ∧ ¬ NF.SameSCC x u v) ∨
    (∃ u v, a = NF.twin x v ∧ b = NF.twin x u ∧ NF.cmpArc x u v ∧ ¬ NF.SameSCC x u v) := by
  obtain ⟨c, hc, hab⟩ := h
  unfold NF.cmp1 at hc
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hc
  obtain ⟨c0, ⟨hc0, hns⟩, rfl⟩ := hc
  have harc : NF.cmpArc x c0.x c0.x' := ⟨c0, hc0, rfl, rfl⟩
  by_cases hs : c0.strict = true
  · simp only [hs, ite_true] at hab
    rcases hab with ⟨h1, _⟩ | ⟨_, h2, h3⟩
    · exact absurd h1 (by simp)
    · exact Or.inr ⟨c0.x, c0.x', h2.symm, h3.symm, harc, hns⟩
  · simp only [hs, Bool.false_eq_true, ite_false] at hab
    rcases hab with ⟨_, h2, h3⟩ | ⟨h1, _⟩
    · exact Or.inl ⟨c0.x, c0.x', h2.symm, h3.symm, harc, hns⟩
    · exact absurd h1 (by simp)

lemma path_cases {a b : Fin (NF.nT x)} (h : Relation.ReflTransGen (Arc x) a b) :
    a = b ∨ (∃ u v, a = NF.old x u ∧ b = NF.old x v ∧ Relation.ReflTransGen (NF.cmpArc x) u v) ∨
    (∃ u v, a = NF.twin x v ∧ b = NF.twin x u ∧ Relation.ReflTransGen (NF.cmpArc x) u v) := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hbc ih =>
    rcases arc_cases x hbc with ⟨u', v', hb, hc, harc, _⟩ | ⟨u', v', hb, hc, harc, _⟩
    · rcases ih with rfl | ⟨u, v, ha, hb', hr⟩ | ⟨u, v, ha, hb', hr⟩
      · exact Or.inr (Or.inl ⟨u', v', hb, hc, Relation.ReflTransGen.single harc⟩)
      · rw [hb] at hb'; have := old_inj x hb'; subst this
        exact Or.inr (Or.inl ⟨u, v', ha, hc, hr.tail harc⟩)
      · rw [hb] at hb'; exact absurd hb' (old_ne_twin x _ _)
    · rcases ih with rfl | ⟨u, v, ha, hb', hr⟩ | ⟨u, v, ha, hb', hr⟩
      · exact Or.inr (Or.inr ⟨u', v', hb, hc, Relation.ReflTransGen.single harc⟩)
      · rw [hb] at hb'; exact absurd hb'.symm (old_ne_twin x _ _)
      · rw [hb] at hb'; have := twin_inj x hb'; subst this
        exact Or.inr (Or.inr ⟨u', v, ha, hc, Relation.ReflTransGen.head harc hr⟩)

lemma acyclic (a : Fin (NF.nT x)) : ¬ Relation.TransGen (Arc x) a a := by
  intro h
  obtain ⟨b, hab, hba⟩ := Relation.TransGen.head'_iff.1 h
  have refl_scc : ∀ u, NF.SameSCC x u u := fun u => ⟨.refl, .refl⟩
  rcases arc_cases x hab with ⟨u, v, ha, hb, harc, hns⟩ | ⟨u, v, ha, hb, harc, hns⟩
  · rcases path_cases x hba with he | ⟨v', u', hb', ha', hr⟩ | ⟨_, _, hb', _, _⟩
    · rw [ha, hb] at he; have := old_inj x he; subst this; exact hns (refl_scc _)
    · rw [hb] at hb'; rw [ha] at ha'
      have := old_inj x hb'; have := old_inj x ha'; subst_vars
      exact hns ⟨Relation.ReflTransGen.single harc, hr⟩
    · rw [hb] at hb'; exact old_ne_twin x _ _ hb'
  · rcases path_cases x hba with he | ⟨_, _, hb', _, _⟩ | ⟨u', v', hb', ha', hr⟩
    · rw [ha, hb] at he; have := twin_inj x he; subst this; exact hns (refl_scc _)
    · rw [hb] at hb'; exact old_ne_twin x _ _ hb'.symm
    · rw [hb] at hb'; rw [ha] at ha'
      have := twin_inj x hb'; have := twin_inj x ha'; subst_vars
      exact hns ⟨Relation.ReflTransGen.single harc, hr⟩

end TieRank

/-- A tie rank exists (part of `enc:keys`; it needs no hypothesis). -/
theorem exists_tieRank (x : RedInput) : ∃ ι, NF.IsTieRank x ι := by
  obtain ⟨f, hinj, hlt, hmono⟩ := exists_rank (TieRank.Arc x) (TieRank.acyclic x)
  refine ⟨f, hinj, fun v => ?_, fun c hc hs => hmono _ _ ⟨c, hc, Or.inl ⟨hs, rfl, rfl⟩⟩,
    fun c hc hs => hmono _ _ ⟨c, hc, Or.inr ⟨hs, rfl, rfl⟩⟩⟩
  have := hlt v
  have h2 : 2 * x.I0.n0 + 2 ≤ 2 ^ NF.Diota x := Nat.le_pow_clog (by norm_num) _
  unfold NF.nT at this
  omega

theorem tieRank_spec (x : RedInput) : NF.IsTieRank x (NF.tieRank x) :=
  Classical.epsilon_spec (exists_tieRank x)

end PaperII.Batch7.Proofs
