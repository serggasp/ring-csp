/-
Proof of `enc:assembly-fixed` (Paper II, Appendix A): `EncAssemblyFixedM`.
Does not depend on `TandonHyp`.
-/
import PaperII.Proofs.Enc6AssemblyCount
import PaperII.Proofs.Enc6AssemblyBall

namespace PaperII.Batch6.Assembly

open PaperII.Batch6 Expo Asm CentroidsProof ExpoBase AsmTree AsmKept AsmCanon AsmConds AsmForward
  AsmUnique AsmBounds AsmCount

open Classical

/-- **enc:assembly-fixed**. -/
theorem encAssemblyFixedM : EncAssemblyFixedM := by
  intro n F Γ T Be ℓ0 X hΓ _ hℓ0 hTΓ hE1 hE2 hcuts
  have hpos := hΓ.2.2.1
  have hdegT : ∀ v, (Finset.univ.filter (T.Adj v)).card ≤ 3 := fun v =>
    (Finset.card_le_card (fun w hw => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; exact hTΓ hw)).trans
      (hΓ.2.1 v)
  refine ⟨⟨fun ⟨A, hA⟩ => ⟨(forward hA hpos hE1 hE2 hcuts).1, (forward hA hpos hE1 hE2 hcuts).2.1⟩,
    fun ⟨ht, hag⟩ => ⟨_, canon_conds ⟨ht, hpos⟩ hℓ0 hag⟩⟩, fun ht hag => ?_⟩
  have hh : H0 F T := ⟨ht, hpos⟩
  intro A P
  refine ⟨fun A' => ⟨fun hA' => unique hh hℓ0 hag hA' (forward hA' hpos hE1 hE2 hcuts).2.2,
      fun h => h ▸ canon_conds hh hℓ0 hag⟩, fun v => descr hh v,
    fun Q hQ Y hY => part_a1 hh hℓ0 hdegT hQ hY,
    fun Q hQ Y d hd h2 => part_a2 hh (Finset.mem_filter.mp hQ).2 hd h2,
    part_b1 _ _, part_b2 hh hℓ0 hdegT, fun v => part_c hh hℓ0 v,
    fun v p k hk => part_d hh hℓ0 hTΓ hk, fun _ k => AsmBall.pairs_bound hΓ.1 hΓ.2.1 _⟩

end PaperII.Batch6.Assembly

#print axioms PaperII.Batch6.Assembly.encAssemblyFixedM
