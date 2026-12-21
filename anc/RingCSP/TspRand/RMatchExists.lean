module

public import RingCSP.TspRand.RDefs
public import RingCSP.TspRand.RCode

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp

theorem RMatchExists_mem_rDom (P : Digraph) (p q : ℕ) (x : ℕ × Bool) :
    x ∈ rDom P p q ↔ x.1 < P.arcs.length ∧ (arcAt P x.1).1 % tZ P.n = p ∧
      (arcAt P x.1).2 % tZ P.n = q := by
  obtain ⟨i, c⟩ := x
  cases c <;> simp [rDom, List.mem_flatMap]

theorem RMatchExists_arcAt_inj (P : Digraph) (hwf : P.WellFormed) {i j : ℕ}
    (hi : i < P.arcs.length) (hj : j < P.arcs.length) (h : arcAt P i = arcAt P j) : i = j := by
  have hnd := hwf.2
  have e : ∀ k (hk : k < P.arcs.length), arcAt P k =
      (P.arcs.map fun a => (a.1, a.2.1))[k]'(by simpa using hk) := by
    intro k hk
    simp [arcAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rw [e i hi, e j hj] at h
  exact (List.Nodup.getElem_inj_iff hnd).1 h

theorem RMatchExists_rgAt (P : Digraph) (s : Fin P.n → Fin P.n) (b : ℕ × ℕ)
    (hb : b ∈ rBList (tZ P.n)) :
    rgAt (tZ P.n) (rOf P s) b.1 b.2 =
      (univ.filter fun v : Fin P.n => (v : ℕ) % tZ P.n = b.1 ∧ (s v : ℕ) % tZ P.n = b.2).card := by
  obtain ⟨hp, hq⟩ := (rBList_mem _ _).1 hb
  obtain ⟨hg, hlt⟩ := rBList_getD (tZ P.n) b.1 b.2 hp hq
  unfold rgAt rOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at hg
  simp only [Option.getD_some] at hg
  simp [hg]

theorem RMatchExists_card (P : Digraph) (hwf : P.WellFormed) (s : Fin P.n → Fin P.n)
    (κ : Fin P.n → Bool) (hc : ColCover P s κ) (b : ℕ × ℕ) (hb : b ∈ rBList (tZ P.n)) :
    (coverBlock P s κ b).card = rgAt (tZ P.n) (rOf P s) b.1 b.2 := by
  classical
  rw [RMatchExists_rgAt P s b hb]
  have hlt : ∀ x ∈ coverBlock P s κ b, (arcAt P x.1).1 < P.n := by
    intro x hx
    simp only [coverBlock, Finset.mem_filter] at hx
    obtain ⟨_, v, hv, _⟩ := hx
    rw [hv]; exact v.2
  refine Finset.card_bij (fun x hx => (⟨(arcAt P x.1).1, hlt x hx⟩ : Fin P.n)) ?_ ?_ ?_
  · intro x hx
    have hx' := hx
    simp only [coverBlock, Finset.mem_filter, List.mem_toFinset] at hx'
    obtain ⟨hd, v, hv, _⟩ := hx'
    rw [RMatchExists_mem_rDom] at hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hv1 : (arcAt P x.1).1 = v := by rw [hv]
    have hv2 : (arcAt P x.1).2 = s v := by rw [hv]
    have : (⟨(arcAt P x.1).1, hlt x hx⟩ : Fin P.n) = v := Fin.ext hv1
    rw [this]
    exact ⟨hv1 ▸ hd.2.1, hv2 ▸ hd.2.2⟩
  · intro x hx x' hx' heq
    simp only [Fin.mk.injEq] at heq
    simp only [coverBlock, Finset.mem_filter, List.mem_toFinset] at hx hx'
    obtain ⟨hd, v, hv, hκ⟩ := hx
    obtain ⟨hd', v', hv', hκ'⟩ := hx'
    rw [RMatchExists_mem_rDom] at hd hd'
    have hvv : v = v' := by
      apply Fin.ext
      have h1 : (arcAt P x.1).1 = v := by rw [hv]
      have h2 : (arcAt P x'.1).1 = v' := by rw [hv']
      omega
    subst hvv
    have := RMatchExists_arcAt_inj P hwf hd.1 hd'.1 (hv.trans hv'.symm)
    exact Prod.ext this (hκ.trans hκ'.symm)
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨w, hw⟩ := hc.1 v
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.1 hw
    have ha : arcAt P i = ((v : ℕ), (s v : ℕ)) := by
      simp [arcAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hget]
    refine ⟨(i, κ v), ?_, ?_⟩
    · simp only [coverBlock, Finset.mem_filter, List.mem_toFinset]
      refine ⟨?_, v, ha, rfl⟩
      rw [RMatchExists_mem_rDom]
      simp only [ha]
      exact ⟨hi, hv.1, hv.2⟩
    · apply Fin.ext; simp [ha]

/-- **M07.** -/
theorem exists_match (P : Digraph) (hwf : P.WellFormed) (s : Fin P.n → Fin P.n)
    (κ : Fin P.n → Bool) (hc : ColCover P s κ) :
    ∃ φ : Fin (rNv P (rOf P s)) → Bool, RMatch P (rOf P s) (bitsFn (rNv P (rOf P s)) φ) s κ := by
  classical
  set r := rOf P s with hr
  have hsurj : ∀ b ∈ rBList (tZ P.n), ∃ bits : List Bool, bits.length = rBits P r b ∧
      ∀ φ : ℕ → ℕ, (∀ i < rBits P r b, φ (rOff P r b + i) = (bits.getD i false).toNat) →
        ∃ L, rBSet P r φ b = some L ∧ L.toFinset = coverBlock P s κ b := fun b hb =>
    rBSet_surj P r b _ (Finset.filter_subset _ _) (RMatchExists_card P hwf s κ hc b hb)
  let bitsOf : ℕ × ℕ → List Bool := fun b =>
    if hb : b ∈ rBList (tZ P.n) then Classical.choose (hsurj b hb) else []
  let ψ : ℕ → Bool := fun x =>
    if h : ∃ c : (ℕ × ℕ) × ℕ, c.1 ∈ rBList (tZ P.n) ∧ c.2 < rBits P r c.1 ∧
        x = rOff P r c.1 + c.2 then
      (bitsOf (Classical.choose h).1).getD (Classical.choose h).2 false
    else false
  have hψ : ∀ b ∈ rBList (tZ P.n), ∀ i < rBits P r b,
      ψ (rOff P r b + i) = (bitsOf b).getD i false := by
    intro b hb i hi
    have h : ∃ c : (ℕ × ℕ) × ℕ, c.1 ∈ rBList (tZ P.n) ∧ c.2 < rBits P r c.1 ∧
        rOff P r b + i = rOff P r c.1 + c.2 := ⟨(b, i), hb, hi, rfl⟩
    have e : ψ (rOff P r b + i) =
        (bitsOf (Classical.choose h).1).getD (Classical.choose h).2 false := dite_eq_left h
    rw [e]
    obtain ⟨hb', hi', heq⟩ := Classical.choose_spec h
    have hbb : (Classical.choose h).1 = b := by
      by_contra hne
      exact rOff_disj P r _ _ hb' hb hne _ _ hi' hi heq.symm
    rw [hbb] at heq
    have hii : (Classical.choose h).2 = i := by omega
    rw [hii, hbb]
  refine ⟨fun x => ψ x, ?_⟩
  intro b hb
  obtain ⟨_, hgood⟩ := Classical.choose_spec (hsurj b hb)
  apply hgood
  intro i hi
  have hlt : rOff P r b + i < rNv P r := lt_of_lt_of_le (by omega) (rOff_add_le P r b hb)
  rw [bitsFn, dite_eq_left hlt]
  rw [hψ b hb i hi]
  simp only [bitsOf, hb, dite_true]

end RingCSP.TspRand
