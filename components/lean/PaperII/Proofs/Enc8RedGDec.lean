/-
Paper II, Appendix A, proof of `enc:reduction` (Part G): the description words `G.RedG.codeDG`
are injective on the descriptions that the reduction outputs (`G.RedG.DescOKG`), so the decoder
`G.RedG.decG` returns the instance `G.RedG.buildG d` of every such description (`redG_decode`).
-/
import PaperII.Spec.Batch8h
import PaperII.Proofs.Enc7RedIdCode

namespace PaperII.Batch8.G.Enc8RedG

open Finset PaperII PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7.RedF
  PaperII.Batch7.Proofs.RedIdCode PaperII.Batch8.G.RedG

open Classical

/-- **`serBranch` is injective.** -/
theorem serBranch_inj {K : KeyData} {b b' : ExtBranch K} (e : serBranch b = serBranch b') :
    b = b' := by
  unfold serBranch at e
  rw [List.append_assoc, List.append_assoc] at e
  obtain ⟨hl, e⟩ := List.cons_eq_cons.1 e
  obtain ⟨hc, e⟩ := flat_fixed _ _ 2 (fun _ => rfl) (fun _ => rfl) _ _ _ _ hl e
  have h1 : b.1 = b'.1 := by
    have := hc.imp (fun a c h => show a = c by
      simp only [List.cons.injEq, and_true] at h
      exact Prod.ext (Fin.ext h.1) (Fin.ext h.2))
    exact List.forall₂_eq_eq_eq ▸ this
  have h2 : b.2 = b'.2 := by
    funext v
    have := List.map_inj_left.1 e v (List.mem_finRange v)
    rcases hb : b.2 v with _ | κ <;> rcases hb' : b'.2 v with _ | κ' <;>
      simp only [hb, hb', Option.elim] at this
    · rfl
    · omega
    · omega
    · rw [Fin.ext (by omega : (κ : ℕ) = κ')]
  exact Prod.ext h1 h2

/-- Candidates of bounded format are normalised. -/
lemma normC_of_memG {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}
    {X : Expo.Cand (nPV x C b)} (hX : X ∈ candSetG x C b) : NormC (DG x C) X := by
  simp only [candSetG, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and] at hX
  obtain ⟨⟨r, rfl⟩, -⟩ := hX
  refine ⟨fun h hh => ?_, fun t j htj => ?_⟩
  · simp only [toCandG] at hh ⊢
    simp [hh]
  · simp only [toCandG]
    exact dif_neg htj

/-- **`serOuterG` is injective.** -/
theorem serOuterG_inj {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}
    {X : Expo.Cand (nPV x C b)} {o o' : (Lsys b (rowsOf (P := params x) b) X).OuterData}
    (e : serOuterG (b := b) ⟨X, o⟩ = serOuterG (b := b) ⟨X, o'⟩) : o = o' := by
  unfold serOuterG at e
  obtain ⟨hsub, e⟩ := flat_same _ _ 11 (fun _ => by simp) (fun _ => by simp) _ _ _ e
  have hcl := flat_same' _ _ 2 (fun _ => rfl) (fun _ => rfl) _ e
  obtain ⟨s, c, l⟩ := o
  obtain ⟨s', c', l'⟩ := o'
  have e1 : s = s' := by
    funext g i
    have := List.map_inj_left.1 (hsub g (List.mem_finRange g)) i (List.mem_finRange i)
    exact zig_inj this
  have e2 : c = c' ∧ l = l' := by
    constructor <;> funext γ <;>
    · have := hcl γ (Finset.mem_toList.2 (Finset.mem_univ γ))
      simp only [List.cons.injEq, and_true] at this
      first | exact this.1 | exact this.2
  obtain ⟨rfl, rfl⟩ := e2
  subst e1
  rfl

/-- **`codeDG` is injective on the descriptions that the reduction outputs.** -/
theorem codeDG_inj {C : ℕ} {d d' : DescG C} (hd : DescOKG C d) (hd' : DescOKG C d')
    (e : codeDG d = codeDG d') : d = d' := by
  cases d with
  | small x =>
    cases d' with
    | small x' =>
      simp only [codeDG] at e
      obtain ⟨-, e⟩ := gamma_cancel _ _ _ _ e
      have := (listCode_cancel _ _ [] [] (by simpa using e)).1
      rw [serX_inj hd hd' this]
    | empty k => simp only [codeDG] at e; exact absurd (gamma_cancel _ _ _ _ e).1 (by decide)
    | inst x' b' o' =>
      simp only [codeDG, List.append_assoc] at e
      exact absurd (gamma_cancel _ _ _ _ e).1 (by decide)
  | empty k =>
    cases d' with
    | small x' => simp only [codeDG] at e; exact absurd (gamma_cancel _ _ _ _ e).1 (by decide)
    | empty k' =>
      simp only [codeDG] at e
      obtain ⟨-, e⟩ := gamma_cancel _ _ _ _ e
      have := (gamma_cancel k k' [] [] (by simpa using e)).1
      rw [this]
    | inst x' b' o' =>
      simp only [codeDG, List.append_assoc] at e
      exact absurd (gamma_cancel _ _ _ _ e).1 (by decide)
  | inst x b o =>
    cases d' with
    | small x' =>
      simp only [codeDG, List.append_assoc] at e
      exact absurd (gamma_cancel _ _ _ _ e).1 (by decide)
    | empty k' =>
      simp only [codeDG, List.append_assoc] at e
      exact absurd (gamma_cancel _ _ _ _ e).1 (by decide)
    | inst x' b' o' =>
      simp only [codeDG, List.append_assoc] at e
      obtain ⟨-, e⟩ := gamma_cancel _ _ _ _ e
      obtain ⟨hx, e⟩ := listCode_cancel _ _ _ _ e
      have := serX_inj hd.1 hd'.1 hx
      subst this
      obtain ⟨hb, e⟩ := listCode_cancel _ _ _ _ e
      have := serBranch_inj hb
      subst this
      obtain ⟨hX, e⟩ := listCode_cancel _ _ _ _ e
      have e' := (listCode_cancel _ _ [] [] (by simpa using e)).1
      obtain ⟨X, od⟩ := o
      obtain ⟨X', od'⟩ := o'
      have hm := Finset.mem_sigma.1 hd.2.2.2
      have hm' := Finset.mem_sigma.1 hd'.2.2.2
      have := serCand_inj (normC_of_memG hm.1) (normC_of_memG hm'.1) hX
      subst this
      have h := serOuterG_inj e'
      rw [h]

/-- **The decoder decodes**: for every description output by the reduction of Part G, `decG`
applied to its word is its instance. -/
theorem redG_decode (B C : ℕ) (d : DescG C) (hd : DescOKG C d) :
    decG B C (codeDG d) = buildG d := by
  unfold decG
  have h : ∃ d' : DescG C, DescOKG C d' ∧ codeDG d' = codeDG d := ⟨d, hd, rfl⟩
  rw [dif_pos h]
  rw [codeDG_inj h.choose_spec.1 hd h.choose_spec.2]

end PaperII.Batch8.G.Enc8RedG

#print axioms PaperII.Batch8.G.Enc8RedG.redG_decode
