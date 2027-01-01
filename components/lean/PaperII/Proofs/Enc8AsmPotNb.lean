/-
Paper II, Appendix A, Part G, `enc:assembly` (support): the neighbours of a vertex of `Γ^pot(𝔟)`
lie in an explicit finite set (seven fixed candidates and the potential hosted ports of the same
task, of the same family, or the port at the owner).
-/
import PaperII.Proofs.Enc8AsmPotWalk
import PaperII.Proofs.Enc8PayloadG1

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.multiGoal false

namespace PaperII.Batch8.G.Enc8AsmPot

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

/-- Vertex codes. -/
abbrev V6 := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

lemma fp_task {v : ℕ} {y : V6} (h : y ∈ fixedPath x C v) : potTask x C y = v := by
  unfold fixedPath at h
  rcases List.mem_cons.1 h with rfl | h
  · simp [potTask]
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    exact of_decide_eq_true (List.mem_filter.1 hp).2

lemma fp_nodup (v : ℕ) : (fixedPath x C v).Nodup := by
  unfold fixedPath
  refine List.nodup_cons.2 ⟨?_, ?_⟩
  · intro h
    obtain ⟨p, -, hp⟩ := List.mem_map.1 h
    simp at hp
  · refine List.Nodup.map (fun p q h => by simpa using h) ?_
    exact List.Nodup.filter _ List.nodup_range

/-- The cases of a potential vertex. -/
lemma vpot_cases {w : V6} (hw : w ∈ Vpot x C b) :
    (w.1 = 0 ∧ w = (0, w.2.1, 0, 0, 0, 0)) ∨ (w.1 = 1 ∧ w = (1, w.2.1, 0, 0, 0, 0)) ∨
      (w.1 = 2 ∧ w.2.1 < (params x).h) := by
  unfold Vpot at hw
  simp only [mem_union, mem_image, mem_range, mem_biUnion, mem_product, mem_Icc, mem_filter,
    mem_univ, true_and] at hw
  rcases hw with (⟨v, -, rfl⟩ | ⟨p, -, rfl⟩) | ⟨i, hi, ρ, -, y, ⟨k, z⟩, -, rfl⟩
  · simp
  · simp
  · simp [hi]

/-- The hosted potential vertices. -/
lemma vpot_hosted {w : V6} (hw : w ∈ Vpot x C b) (h2 : w.1 = 2) :
    ∃ (y z : Fin (keyData x C).n), w.2.2.2.1 = y ∧ w.2.2.2.2.2 = z ∧ w.2.2.1 < 4 ∧
      1 ≤ w.2.2.2.2.1 ∧ w.2.2.2.2.1 ≤ (params x).t w.2.1 ∧
      (undir (G0 (params x) b)).edist y z ≤ 2 * 4 ^ w.2.1 := by
  unfold Vpot at hw
  simp only [mem_union, mem_image, mem_range, mem_biUnion, mem_product, mem_Icc, mem_filter,
    mem_univ, true_and] at hw
  rcases hw with (⟨v, -, rfl⟩ | ⟨p, -, rfl⟩) | ⟨i, hi, ρ, hρ, y, ⟨k, z⟩, ⟨⟨hk1, hk2⟩, hz⟩, rfl⟩
  · simp at h2
  · simp at h2
  · refine ⟨y, z, rfl, rfl, hρ, hk1, ?_, hz⟩
    have ht : 1 ≤ (params x).t i := by show 1 ≤ tStd i; exact Nat.one_le_two_pow
    dsimp only at hk2 ⊢
    split_ifs at hk2 <;> omega

/-- The successor on the fixed path of the task. -/
def fsucc (u : V6) : V6 :=
  ((fixedPath x C (potTask x C u))[(fixedPath x C (potTask x C u)).idxOf u + 1]?).getD u

/-- The predecessor on the fixed path of the task. -/
def fpred (u : V6) : V6 :=
  if (fixedPath x C (potTask x C u)).idxOf u = 0 then u
  else ((fixedPath x C (potTask x C u))[(fixedPath x C (potTask x C u)).idxOf u - 1]?).getD u

/-- The last vertex of the fixed path of the task. -/
def flast (u : V6) : V6 := ((fixedPath x C (potTask x C u)).getLast?).getD u

/-- The potential hosted port at the owner. -/
def owner (u : V6) : V6 := (2, u.2.1, u.2.2.1, u.2.2.2.1, u.2.2.2.2.1, u.2.2.2.1)

variable (x C) in
/-- Seven fixed candidates. -/
def light (u : V6) : Finset V6 :=
  {fsucc (x := x) (C := C) u, fpred (x := x) (C := C) u, flast (x := x) (C := C) u,
    (1, 2 * (u.2.1 / 2), 0, 0, 0, 0), (1, 2 * (u.2.1 / 2) + 1, 0, 0, 0, 0),
    (0, u.2.1 + 1, 0, 0, 0, 0), (0, u.2.1 - 1, 0, 0, 0, 0)}

variable (b) in
/-- The candidate hosted ports of level `i`. -/
def Hpart (u : V6) (i : ℕ) : Finset V6 :=
  (Vpot x C b).filter fun w => w.1 = 2 ∧ w.2.1 = i ∧
    (potTask x C w = potTask x C u ∨ w = owner u ∨
      (w.2.2.1 = u.2.2.1 ∧ w.2.2.2.1 = u.2.2.2.1 ∧ w.2.2.2.2.1 = u.2.2.2.2.1))

variable (b) in
/-- The candidate neighbours. -/
def Nb (u : V6) : Finset V6 := light x C u ∪ (range (params x).h).biUnion (Hpart b u)

lemma mem_light {u w : V6}
    (h : w = fsucc (x := x) (C := C) u ∨ w = fpred (x := x) (C := C) u ∨
      w = flast (x := x) (C := C) u ∨
      w = (1, 2 * (u.2.1 / 2), 0, 0, 0, 0) ∨ w = (1, 2 * (u.2.1 / 2) + 1, 0, 0, 0, 0) ∨
      w = (0, u.2.1 + 1, 0, 0, 0, 0) ∨ w = (0, u.2.1 - 1, 0, 0, 0, 0)) : w ∈ Nb b u := by
  refine mem_union_left _ ?_
  unfold light
  simp only [mem_insert, mem_singleton]
  exact h

lemma mem_Nb_hosted {u w : V6} (hw : w ∈ Vpot x C b) (h2 : w.1 = 2)
    (h : potTask x C w = potTask x C u ∨ w = owner u ∨
      (w.2.2.1 = u.2.2.1 ∧ w.2.2.2.1 = u.2.2.2.1 ∧ w.2.2.2.2.1 = u.2.2.2.2.1)) :
    w ∈ Nb b u := by
  have hl : w.2.1 < (params x).h := by
    rcases vpot_cases hw with ⟨h0, -⟩ | ⟨h1, -⟩ | ⟨-, hl⟩
    · omega
    · omega
    · exact hl
  refine mem_union_right _ (mem_biUnion.2 ⟨w.2.1, mem_range.2 hl, ?_⟩)
  exact mem_filter.2 ⟨hw, h2, rfl, h⟩

lemma succ_eq {v k : ℕ} {u w : V6} (h1 : (fixedPath x C v)[k]? = some u)
    (h2 : (fixedPath x C v)[k + 1]? = some w) : fsucc (x := x) (C := C) u = w := by
  have hv : potTask x C u = v := fp_task (List.mem_of_getElem? h1)
  obtain ⟨hk, hku⟩ := List.getElem?_eq_some_iff.1 h1
  have hidx : (fixedPath x C v).idxOf u = k := by
    rw [← hku]; exact (fp_nodup v).idxOf_getElem k hk
  unfold fsucc
  rw [hv, hidx, h2]; rfl

lemma pred_eq {v k : ℕ} {u w : V6} (h1 : (fixedPath x C v)[k]? = some w)
    (h2 : (fixedPath x C v)[k + 1]? = some u) : fpred (x := x) (C := C) u = w := by
  have hv : potTask x C u = v := fp_task (List.mem_of_getElem? h2)
  obtain ⟨hk, hku⟩ := List.getElem?_eq_some_iff.1 h2
  have hidx : (fixedPath x C v).idxOf u = k + 1 := by
    rw [← hku]; exact (fp_nodup v).idxOf_getElem (k + 1) hk
  unfold fpred
  rw [hv, hidx, if_neg (show ¬ (k + 1 = 0) by omega), show k + 1 - 1 = k by omega, h1]; rfl

set_option maxHeartbeats 2000000 in
/-- **The neighbours lie in `Nb`.** -/
theorem adj_mem {u w : V6} (h : (potGraph x C b).Adj u w) : w ∈ Nb b u := by
  unfold potGraph at h
  rw [SimpleGraph.fromRel_adj] at h
  obtain ⟨-, h | h⟩ := h
  · -- `potAdj u w`
    obtain ⟨hu, hw, -, h⟩ := h
    rcases h with ⟨v, k, h1, h2⟩ | ⟨v, h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
        ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
    · exact mem_light (Or.inl (succ_eq h1 h2).symm)
    · have hv : potTask x C u = v := fp_task (List.mem_of_getLast? h1)
      exact mem_Nb_hosted hw h2 (Or.inl (by rw [h3, hv]))
    · exact mem_Nb_hosted hw h2 (Or.inl h3.symm)
    · rcases vpot_cases hw with ⟨h0, -⟩ | ⟨-, hw1⟩ | ⟨h0, -⟩
      · omega
      · have : w.2.1 = 2 * (u.2.1 / 2) ∨ w.2.1 = 2 * (u.2.1 / 2) + 1 := by omega
        rcases this with e | e
        · exact mem_light (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hw1, e])))))
        · exact mem_light (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hw1, e]))))))
      · omega
    · exact mem_Nb_hosted hw h2 (Or.inr (Or.inl h4))
    · rcases vpot_cases hw with ⟨-, hw1⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
      · exact mem_light (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hw1, h3])))))))
      · omega
      · omega
  · -- `potAdj w u`
    obtain ⟨hw, hu, -, h⟩ := h
    rcases h with ⟨v, k, h1, h2⟩ | ⟨v, h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
        ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
    · exact mem_light (Or.inr (Or.inl (pred_eq h1 h2).symm))
    · have hw' : flast (x := x) (C := C) u = w := by
        unfold flast; rw [h3, h1]; rfl
      exact mem_light (Or.inr (Or.inr (Or.inl hw'.symm)))
    · have h1' : w.1 = 2 := h1
      have h3' : potTask x C w = potTask x C u := h3
      exact mem_Nb_hosted hw h1' (Or.inl h3')
    · rcases vpot_cases hw with ⟨h0, -⟩ | ⟨-, hw1⟩ | ⟨h0, -⟩
      · omega
      · have : w.2.1 = 2 * (u.2.1 / 2) ∨ w.2.1 = 2 * (u.2.1 / 2) + 1 := by omega
        rcases this with e | e
        · exact mem_light (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hw1, e])))))
        · exact mem_light (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hw1, e]))))))
      · omega
    · refine mem_Nb_hosted hw h1 (Or.inr (Or.inr ?_))
      obtain ⟨u1, u2, u3, u4, u5, u6⟩ := u
      simp only [Prod.mk.injEq] at h4
      obtain ⟨-, -, e3, e4, e5, -⟩ := h4
      exact ⟨e3.symm, e4.symm, e5.symm⟩
    · rcases vpot_cases hw with ⟨-, hw1⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
      · have e : w.2.1 = u.2.1 - 1 := by omega
        exact mem_light (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [hw1, e])))))))
      · omega
      · omega

end

end PaperII.Batch8.G.Enc8AsmPot
