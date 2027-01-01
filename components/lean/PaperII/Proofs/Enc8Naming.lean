/-
Paper II, Appendix A, Part G: the naming `ν_{T,e}` of Part G is a naming (`G.NamingPotM`).
-/
import PaperII.Proofs.Enc8PotEmbed
import PaperII.Proofs.Enc8CopyGraph
import PaperII.Proofs.Enc8LocalityParts

namespace PaperII.Batch8

namespace G

namespace Enc8Naming

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8CopyGraph

open Classical

/-- The items of `Γ(𝔟,𝔯)` are not loops. -/
lemma items_ne {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}
    (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b) :
    ∀ p ∈ (copyData x C b r).items, p.1 ≠ p.2 := by
  have hr' := hr
  simp only [recs, mem_filter, mem_univ, true_and] at hr'
  obtain ⟨hI, hD, -⟩ := hr'
  suffices h : ∀ p ∈ (keyData x C).tests ++ (retList x C b r).map fun e => (e.tail, e.head),
      p.1 ≠ p.2 from h
  intro p hp
  rw [List.mem_append, List.mem_map] at hp
  rcases hp with hp | ⟨e, he, rfl⟩
  · apply PaperII.Batch7.Proofs.item_ne_mem x
    have hp' : p ∈ (testsD x).map fun t => (t.1, t.2.1) := hp
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp'
    unfold PaperII.Batch7.PF.items
    exact List.mem_append_right _ (List.mem_map.2 ⟨t, ht, rfl⟩)
  · exact (Enc8PotEmbed.arcOK hb (Enc8PotEmbed.keyData_noloop x C) hI hD
      (Enc8PotEmbed.mem_retList he)).ne

lemma natBits_inj {m q q' : ℕ} (hq : q < 2 ^ m) (hq' : q' < 2 ^ m)
    (h : natBits m q = natBits m q') : q = q' := by
  unfold natBits at h
  have h2 := List.ofFn_injective h
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < m
  · have := congrFun h2 ⟨m - 1 - i, by omega⟩
    simp only at this
    have e : m - 1 - (m - 1 - i) = i := by omega
    rwa [e] at this
  · replace hi := Nat.le_of_not_lt hi
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hq (Nat.pow_le_pow_right (by norm_num) hi)),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hq' (Nat.pow_le_pow_right (by norm_num) hi))]

lemma bits_fun_inj {m q q' : ℕ} (hq : q < 2 ^ m) (hq' : q' < 2 ^ m)
    (h : (fun j : Fin m => (natBits m q).getD (j : ℕ) false) =
      fun j : Fin m => (natBits m q').getD (j : ℕ) false) :
    q = q' := by
  apply natBits_inj hq hq'
  apply List.ext_getElem (by simp [natBits])
  intro j h1 h2
  have := congrFun h ⟨j, by simpa [natBits] using h1⟩
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
    using this

/-- `|V^pot(𝔟)| ≤ VpotMax`. -/
lemma nPV_le {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}
    (hb : b ∈ extBranches (keyData x C) (params x)) :
    nPV x C b ≤ VpotMax (keyData x C) (params x) := by
  unfold nPV potList
  rw [Finset.length_sort]
  exact card_image_le.trans (Enc8LocalityParts.Vpot_card_le x C hb)

/-- The name `ν_θ(y)` lies in the component of `y`. -/
lemma nu_mem {n : ℕ} (F : Expo.Frame n) (T : SimpleGraph (Fin n)) (Be : ℕ) (θ : Expo.Cutoff)
    (y : Fin n) : Expo.nu F T Be θ y ∈ Expo.compTheta F T θ y := by
  unfold Expo.nu
  split_ifs with h
  · exact (mem_inter.1 (min'_mem _ h)).1
  · exact min'_mem _ _

lemma compTheta_eq {n : ℕ} (F : Expo.Frame n) (T : SimpleGraph (Fin n)) (θ : Expo.Cutoff)
    {y y' : Fin n} (h : (Expo.above F T θ).Reachable y y') :
    Expo.compTheta F T θ y = Expo.compTheta F T θ y' := by
  ext z
  simp only [Expo.compTheta, Expo.gcomp, mem_filter, mem_univ, true_and]
  exact ⟨fun hz => h.symm.trans hz, fun hz => h.trans hz⟩

lemma nu_eq_iff {n : ℕ} (F : Expo.Frame n) (T : SimpleGraph (Fin n)) (Be : ℕ) (θ : Expo.Cutoff)
    (y y' : Fin n) :
    Expo.nu F T Be θ y = Expo.nu F T Be θ y' ↔ (Expo.above F T θ).Reachable y y' := by
  constructor
  · intro h
    have h1 := nu_mem F T Be θ y
    have h2 := nu_mem F T Be θ y'
    rw [h] at h1
    simp only [Expo.compTheta, Expo.gcomp, mem_filter, mem_univ, true_and] at h1 h2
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

/-- **`NamingPotM`**: the naming of Part G is a naming. -/
theorem namingPotM : NamingPotM := by
  intro x B C _ _ b hb r hr 𝔣 T _ e y y'
  have hI := items_ne hb hr
  rw [← CG.above_eq hI 𝔣 T e, ← nu_eq_iff _ _ (params x).Be]
  have hinj : ∀ v w : Fin (copyData x C b r).nV, pnum b (potKeyOf b r v) = pnum b (potKeyOf b r w) →
      v = w := by
    intro v w h
    rcases lt_trichotomy v w with h' | h' | h'
    · exact absurd h (Enc8PotEmbed.mono_part hb hr (Enc8PotEmbed.retSorted x C b r) v w h').ne
    · exact h'
    · exact absurd h.symm (Enc8PotEmbed.mono_part hb hr (Enc8PotEmbed.retSorted x C b r) w v h').ne
  have hlt : ∀ v : Fin (copyData x C b r).nV,
      pnum b (potKeyOf b r v) < 2 ^ wNu (keyData x C) (params x) := by
    intro v
    obtain ⟨z, hz, -⟩ := Enc8PotEmbed.vertex_part hb hr v
    unfold pidx at hz
    split_ifs at hz with h
    refine lt_of_lt_of_le (h.trans_le (nPV_le hb)) ?_
    unfold wNu
    exact (Nat.lt_succ_self _).le.trans (Nat.le_pow_clog (by norm_num) _)
  constructor
  · intro h
    exact hinj _ _ (bits_fun_inj (hlt _) (hlt _) h)
  · intro h
    unfold nuPot
    rw [h]

end Enc8Naming

end G

end PaperII.Batch8

#print axioms PaperII.Batch8.G.Enc8Naming.namingPotM
