/-
Paper II, Appendix A, Part G: the record identity of a general copy graph (`enc:record-fixed` read
through `enc:rem-reuse`): the sum over allowed fields passing the direction checks and spanning
trees containing the copy edges equals the sum over the key vectors in the intervals that satisfy
every arc item (`sum_fields_trees`).
-/
import PaperII.Proofs.Enc8RecIdCount

namespace PaperII.Batch8

namespace G

namespace Enc8RecId

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {G : CopyData}

/-- The key vectors in the intervals that satisfy every arc item (non-permanent item). -/
def KS (G : CopyData) : Finset (Fin G.n → ℕ) :=
  (keys G).filter fun k => (∀ v, G.α v ≤ k v ∧ k v ≤ G.ω v) ∧
    ∀ i : Fin G.nI, G.nPerm ≤ (i : ℕ) → k (G.items.get i).1 < k (G.items.get i).2

/-- The allowed fields passing the direction checks. -/
def FD (G : CopyData) : Finset G.Fields := univ.filter fun 𝔣 : G.Fields => 𝔣.Allowed ∧ 𝔣.Dir

lemma fields_unique {k : Fin G.n → ℕ} {𝔣1 𝔣2 : G.Fields} (h1 : G.Extends 𝔣1 k)
    (h2 : G.Extends 𝔣2 k) : 𝔣1 = 𝔣2 := by
  have hj : 𝔣1.j = 𝔣2.j := by
    funext i
    have := (h1.1 i).1.symm.trans (h2.1 i).1
    exact Fin.ext (by simpa using this)
  have hb : 𝔣1.b = 𝔣2.b := by
    funext i
    have e1 := (h1.1 i).2
    have e2 := (h2.1 i).2
    rw [hj] at e1
    exact e1.symm.trans e2
  have hm : ∀ (o1 o2 : Option (Fin G.D)),
      (o1.map (fun j => (j : ℕ) + 1) : Option ℕ) = o2.map (fun j => (j : ℕ) + 1) → o1 = o2 := by
    intro o1 o2 h
    cases o1 <;> cases o2 <;> simp_all [Fin.ext_iff]
  have hdm : 𝔣1.bdm = 𝔣2.bdm := by
    funext v
    exact hm _ _ ((h1.2 v).2.2.1.symm.trans (h2.2 v).2.2.1)
  have hdp : 𝔣1.bdp = 𝔣2.bdp := by
    funext v
    exact hm _ _ ((h1.2 v).2.2.2.symm.trans (h2.2 v).2.2.2)
  cases 𝔣1; cases 𝔣2
  simp only at hj hb hdm hdp
  subst hj hb hdm hdp
  rfl

lemma fd_exists {q q' : ℕ} (hq : q < 2 ^ G.D) (hq' : q' < 2 ^ G.D) (hne : q ≠ q') :
    ∃ j : Fin G.D, G.firstDiff q q' = some ((j : ℕ) + 1) := by
  cases h : G.firstDiff q q' with
  | none => exact absurd ((fd_none_eq hq hq').1 h) hne
  | some m =>
    have hm := (fd_some.1 h).1
    exact ⟨⟨m - 1, by omega⟩, by simp; omega⟩

lemma fd_opt (q q' : ℕ) :
    G.firstDiff q q' = (if h : ∃ j : Fin G.D, G.firstDiff q q' = some ((j : ℕ) + 1)
      then some h.choose else none).map (fun j => (j : ℕ) + 1) := by
  split_ifs with h
  · exact h.choose_spec
  · cases hf : G.firstDiff q q' with
    | none => rfl
    | some m =>
      have hm := (fd_some.1 hf).1
      exact absurd ⟨⟨m - 1, by omega⟩, by rw [hf]; simp; omega⟩ h

lemma exists_fields (hαω : ∀ v, G.α v < 2 ^ G.D ∧ G.ω v < 2 ^ G.D)
    (hdist : ∀ k ∈ keys G, ∀ p ∈ G.items, k p.1 ≠ k p.2) {k : Fin G.n → ℕ} (hk : k ∈ KS G) :
    ∃ 𝔣 : G.Fields, 𝔣 ∈ FD G ∧ G.Extends 𝔣 k := by
  simp only [KS, Finset.mem_filter] at hk
  obtain ⟨hk, hle, hdir⟩ := hk
  have hlt := (mem_keys.1 hk).1
  have hj : ∀ i : Fin G.nI, ∃ j : Fin G.D,
      G.firstDiff (k (G.items.get i).1) (k (G.items.get i).2) = some ((j : ℕ) + 1) :=
    fun i => fd_exists (hlt _) (hlt _) (hdist k hk _ (List.get_mem _ _))
  let 𝔣 : G.Fields :=
    { j := fun i => (hj i).choose
      b := fun i => G.dig (k (G.items.get i).1) (((hj i).choose : ℕ) + 1)
      bdm := fun v => if h : ∃ j : Fin G.D, G.firstDiff (G.α v) (k v) = some ((j : ℕ) + 1)
        then some h.choose else none
      bdp := fun v => if h : ∃ j : Fin G.D, G.firstDiff (G.ω v) (k v) = some ((j : ℕ) + 1)
        then some h.choose else none }
  have hext : G.Extends 𝔣 k :=
    ⟨fun i => ⟨(hj i).choose_spec, rfl⟩, fun v => ⟨(hle v).1, (hle v).2, fd_opt _ _, fd_opt _ _⟩⟩
  refine ⟨𝔣, ?_, hext⟩
  simp only [FD, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun v => ⟨fun j hjv => ?_, fun j hjv => ?_⟩, fun i hi => ?_⟩
  · have hfd : G.firstDiff (G.α v) (k v) = some ((j : ℕ) + 1) := by
      have := (hext.2 v).2.2.1; rw [hjv] at this; exact this
    have hne : G.α v ≠ k v := fun he => by rw [he] at hfd; exact (fd_some.1 hfd).2.1 rfl
    exact dig_false_of_lt (hαω v).1 (hlt v) (lt_of_le_of_ne (hle v).1 hne) hfd
  · have hfd : G.firstDiff (G.ω v) (k v) = some ((j : ℕ) + 1) := by
      have := (hext.2 v).2.2.2; rw [hjv] at this; exact this
    have hne : k v ≠ G.ω v := fun he => by rw [he] at hfd; exact (fd_some.1 hfd).2.1 rfl
    have hfd' := hfd
    rw [fd_symm] at hfd'
    have h0 := dig_false_of_lt (hlt v) (hαω v).2 (lt_of_le_of_ne (hle v).2 hne) hfd'
    have := dig_ne_flip (fd_some.1 hfd').2.1 h0
    simpa using this
  · exact dig_false_of_lt (hlt _) (hlt _) (hdir i hi) (hj i).choose_spec

/-- **The record identity of a general copy graph.** -/
theorem sum_fields_trees (hI : ∀ p ∈ G.items, p.1 ≠ p.2) (hn : 0 < G.n)
    (hαω : ∀ v, G.α v < 2 ^ G.D ∧ G.ω v < 2 ^ G.D)
    (hdist : ∀ k ∈ keys G, ∀ p ∈ G.items, k p.1 ≠ k p.2)
    (g : (Fin G.n → ℕ) → ℚ) (V1 V2 : G.Fields → ℚ)
    (hV : ∀ 𝔣 : G.Fields, 𝔣.Allowed → ∀ k ∈ keys G, G.Extends 𝔣 k → g k = V1 𝔣 * V2 𝔣) :
    ∑ 𝔣 ∈ (univ : Finset G.Fields).filter (fun 𝔣 => 𝔣.Allowed ∧ 𝔣.Dir),
      ∑ T ∈ CopyData.STC G,
        (if T = CopyData.Tstar 𝔣 then 1 else 0) * (if CopyData.PinCons 𝔣 T then 1 else 0) *
          (2 : ℚ) ^ CopyData.Fcount 𝔣 T * V1 𝔣 * V2 𝔣 =
      ∑ k ∈ KS G, g k := by
  have step1 : ∀ 𝔣 ∈ FD G, (∑ T ∈ CopyData.STC G,
      (if T = CopyData.Tstar 𝔣 then 1 else 0) * (if CopyData.PinCons 𝔣 T then 1 else 0) *
        (2 : ℚ) ^ CopyData.Fcount 𝔣 T * V1 𝔣 * V2 𝔣) =
      ∑ k ∈ (keys G).filter (G.Extends 𝔣), g k := by
    intro 𝔣 h𝔣
    simp only [FD, Finset.mem_filter, Finset.mem_univ, true_and] at h𝔣
    rw [Finset.sum_eq_single (CopyData.Tstar 𝔣) (fun T _ hT => by simp [hT])
      (fun h => absurd (Tstar_mem 𝔣 hI hn) h)]
    rw [Finset.sum_congr rfl (fun k hk => hV 𝔣 h𝔣.1 k (Finset.mem_filter.1 hk).1
      (Finset.mem_filter.1 hk).2), Finset.sum_const, nsmul_eq_mul, card_keys 𝔣 hαω h𝔣.1,
      if_pos rfl, one_mul]
    split_ifs <;> push_cast <;> ring
  change ∑ 𝔣 ∈ FD G, _ = _
  rw [Finset.sum_congr rfl step1]
  rw [Finset.sum_comm' (t' := KS G) (s' := fun k => (FD G).filter fun 𝔣 => G.Extends 𝔣 k)]
  · apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨𝔣0, h0, he0⟩ := exists_fields hαω hdist hk
    have : (FD G).filter (fun 𝔣 => G.Extends 𝔣 k) = {𝔣0} := by
      ext 𝔣
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨-, he⟩; exact fields_unique he he0
      · rintro rfl; exact ⟨h0, he0⟩
    rw [this, Finset.sum_singleton]
  · intro 𝔣 k
    simp only [Finset.mem_filter, KS, FD, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hA, hdir⟩, hk, he⟩
      refine ⟨⟨⟨hA, hdir⟩, he⟩, hk, fun v => ⟨(he.2 v).1, (he.2 v).2.1⟩, fun i hi => ?_⟩
      have hlt := (mem_keys.1 hk).1
      obtain ⟨hfd, hb⟩ := he.1 i
      rw [hdir i hi] at hb
      exact lt_of_fd (hlt _) (hlt _) hfd hb
    · rintro ⟨⟨hfd, he⟩, hk, -⟩
      exact ⟨hfd, hk, he⟩

end

end Enc8RecId

end G

end PaperII.Batch8
