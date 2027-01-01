/-
Paper II, Appendix A, proof of `enc:reduction-fixed`: the naming `ν_{T,e}` of F.3 (`PF.νF`) is a
naming (`PF.IsNaming`), as `enc:rounding-fixed` requires.
-/
import PaperII.Proofs.Enc7Kruskal

namespace PaperII.Batch7.Proofs.RedIdNaming

open PaperII PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
  PaperII.Batch7.Proofs

open Classical

variable {x : RedInput} {C : ℕ}

/-- The name `ν_θ(y)` lies in the component of `y`. -/
lemma nu_mem {n : ℕ} (F : Expo.Frame n) (T : SimpleGraph (Fin n)) (Be : ℕ) (θ : Expo.Cutoff)
    (y : Fin n) : Expo.nu F T Be θ y ∈ Expo.compTheta F T θ y := by
  unfold Expo.nu
  split_ifs with h
  · exact (Finset.mem_inter.1 (Finset.min'_mem _ h)).1
  · exact Finset.min'_mem _ _

lemma compTheta_eq {n : ℕ} (F : Expo.Frame n) (T : SimpleGraph (Fin n)) (θ : Expo.Cutoff)
    {y y' : Fin n} (h : (Expo.above F T θ).Reachable y y') :
    Expo.compTheta F T θ y = Expo.compTheta F T θ y' := by
  ext z
  simp only [Expo.compTheta, Expo.gcomp, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hz => h.symm.trans hz, fun hz => h.trans hz⟩

lemma nu_eq_iff {n : ℕ} (F : Expo.Frame n) (T : SimpleGraph (Fin n)) (Be : ℕ) (θ : Expo.Cutoff)
    (y y' : Fin n) :
    Expo.nu F T Be θ y = Expo.nu F T Be θ y' ↔ (Expo.above F T θ).Reachable y y' := by
  constructor
  · intro h
    have h1 := nu_mem F T Be θ y
    have h2 := nu_mem F T Be θ y'
    rw [h] at h1
    simp only [Expo.compTheta, Expo.gcomp, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h1.trans h2.symm
  · intro h
    have hA := compTheta_eq F T θ h
    have key : ∀ {A B : Finset (Fin n)} (hA : A.Nonempty) (hB : B.Nonempty), A = B →
        A.min' hA = B.min' hB := by
      intro A B _ _ h; subst h; rfl
    unfold Expo.nu
    split_ifs with h1 h2 h2
    · exact key _ _ (by rw [hA])
    · exact absurd (hA ▸ h1) h2
    · exact absurd (hA ▸ h2) h1
    · exact key _ _ hA

lemma eid_ends (e : Fin (M1 x)) : eid x s((ends x e).1, (ends x e).2) = some e := by
  unfold eid
  have h : ∃ e', s((ends x e').1, (ends x e').2) = s((ends x e).1, (ends x e).2) := ⟨e, rfl⟩
  rw [dif_pos h]
  exact congrArg some (ends_inj x h.choose_spec)

lemma sym_ends {f : Fin (M1 x)} {u v : Fin (nV x)} (h : ends x f = (u, v) ∨ ends x f = (v, u)) :
    s(u, v) = s((ends x f).1, (ends x f).2) := by
  rcases h with h | h <;> rw [h]
  exact Sym2.eq_swap

/-- `T^{>θ_e}` of the frame is the graph of `above T e`. -/
lemma above_eq (𝔣 : Fields x C) (T : Finset (Fin (M1 x))) (e : Fin (M1 x)) :
    Expo.above (frame 𝔣) (gr x T) (.prio (prio 𝔣 e)) = gr x (above 𝔣 T e) := by
  have key : ∀ f : Fin (M1 x), Expo.Above (.prio (prio 𝔣 e))
      ((frame 𝔣).prio s((ends x f).1, (ends x f).2)) ↔ prioN 𝔣 e < prioN 𝔣 f := by
    intro f
    simp only [frame, eid_ends, Option.map_some, Option.getD_some, Expo.Above, prio,
      Prod.Lex.toLex_lt_toLex, prioN]
    have := e.2; have := f.2
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · have : (weight 𝔣 e + 1) * M1 x ≤ weight 𝔣 f * M1 x := Nat.mul_le_mul_right _ h
        nlinarith
      · rw [h1]; omega
    · intro h
      rcases lt_trichotomy (weight 𝔣 e) (weight 𝔣 f) with h1 | h1 | h1
      · exact Or.inl h1
      · right; refine ⟨h1, ?_⟩; rw [h1] at h; omega
      · have : (weight 𝔣 f + 1) * M1 x ≤ weight 𝔣 e * M1 x := Nat.mul_le_mul_right _ h1
        nlinarith
  ext u v
  rw [gr_adj (above 𝔣 T e) u v]
  unfold Expo.above
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨huv, ⟨hg, ha⟩ | ⟨hg, ha⟩⟩
    · obtain ⟨-, f, hf, hends⟩ := (gr_adj T u v).1 hg
      rw [sym_ends hends, key] at ha
      exact ⟨huv, f, Finset.mem_filter.2 ⟨hf, ha⟩, hends⟩
    · obtain ⟨-, f, hf, hends⟩ := (gr_adj T v u).1 hg
      rw [sym_ends hends, key] at ha
      exact ⟨huv, f, Finset.mem_filter.2 ⟨hf, ha⟩, hends.symm⟩
  · rintro ⟨huv, f, hf, hends⟩
    obtain ⟨hfT, hlt⟩ := Finset.mem_filter.1 hf
    refine ⟨huv, Or.inl ⟨(gr_adj T u v).2 ⟨huv, f, hfT, hends⟩, ?_⟩⟩
    rw [sym_ends hends, key]
    exact hlt

lemma nameW_inj {z z' : Fin (nV x)} (h : nameW x z = nameW x z') : z = z' := by
  have hb : ∀ z : Fin (nV x), (z : ℕ) < 2 ^ wν x := fun z =>
    lt_of_lt_of_le (by omega) (Nat.le_pow_clog (by norm_num) (nV x + 1))
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < wν x
  · exact congrFun h ⟨i, hi⟩
  · replace hi := Nat.le_of_not_lt hi
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hb z) (Nat.pow_le_pow_right (by norm_num) hi)),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hb z') (Nat.pow_le_pow_right (by norm_num) hi))]

/-- **The naming of F.3 is a naming.** -/
theorem naming_νF (x : RedInput) (C : ℕ) (𝔣 : Fields x C) : IsNaming 𝔣 (νF x C) := by
  intro T _ e y y'
  rw [← above_eq 𝔣 T e, ← nu_eq_iff _ _ (Be x)]
  constructor
  · exact nameW_inj
  · intro h
    unfold νF
    rw [h]

end PaperII.Batch7.Proofs.RedIdNaming

#print axioms PaperII.Batch7.Proofs.RedIdNaming.naming_νF
