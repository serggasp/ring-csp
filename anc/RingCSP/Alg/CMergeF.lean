module

public import RingCSP.Alg.MixedRadix
public import RingCSP.Alg.RectList

@[expose] public section

namespace RingCSP.Alg

namespace CG

variable {R : Type} (G : CG R)

private theorem CMergeF_val_lt (x : G.Asg) {a b : ℕ} (h : a < b ∧ b < G.N) :
    G.val x a b < G.d a b := by
  unfold val; rw [dif_pos h]; exact (x _).2

private theorem CMergeF_digit (l : List (ℕ × ℕ)) (hl : ∀ e ∈ l, e.1 < e.2 ∧ e.2 < G.N)
    (x : G.Asg) (i : ℕ) (hi : i < l.length) :
    mrDigit (l.map fun e => G.d e.1 e.2) (G.edgeCode l x) i = G.val x l[i].1 l[i].2 := by
  unfold edgeCode
  rw [mrDigit_mrEncode _ _ (by simp) ?_ i (by simpa using hi)]
  · rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp
  · intro j hj
    rw [List.length_map] at hj
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ (by simpa using hj)]
    simp only [List.getElem_map]
    exact G.CMergeF_val_lt x (hl _ (List.getElem_mem hj))

private theorem CMergeF_edgeDigit (l : List (ℕ × ℕ)) (hl : ∀ e ∈ l, e.1 < e.2 ∧ e.2 < G.N)
    (x : G.Asg) (e : ℕ × ℕ) (he : e ∈ l) :
    G.edgeDigit l (G.edgeCode l x) e = G.val x e.1 e.2 := by
  unfold edgeDigit
  have hi : l.idxOf e < l.length := List.idxOf_lt_length_iff.2 he
  rw [G.CMergeF_digit l hl x _ hi]
  simp [List.getElem_idxOf]

private theorem CMergeF_mem (N : ℕ) (μ : ℕ → ℕ) (A B : ℕ) (e : ℕ × ℕ) :
    e ∈ edgesOver N μ A B ↔ (e.1 < e.2 ∧ e.2 < N) ∧
      ((μ e.1 = A ∧ μ e.2 = B) ∨ (μ e.1 = B ∧ μ e.2 = A)) := by
  obtain ⟨a, b⟩ := e
  simp [edgesOver, List.mem_filter, mem_pairs]

private theorem CMergeF_wf (μ : ℕ → ℕ) (A B : ℕ) :
    ∀ e ∈ edgesOver G.N μ A B, e.1 < e.2 ∧ e.2 < G.N :=
  fun e he => ((CMergeF_mem G.N μ A B e).1 he).1

theorem cmergeCode_lt (μ : ℕ → ℕ) (A B : ℕ) (x : G.Asg) :
    G.cmergeCode μ A B x < G.cdProd μ A B := by
  unfold cmergeCode edgeCode cdProd
  apply mrEncode_lt _ _ (by simp)
  intro j hj
  rw [List.length_map] at hj
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ (by simpa using hj)]
  simp only [List.getElem_map]
  exact G.CMergeF_val_lt x (G.CMergeF_wf μ A B _ (List.getElem_mem hj))

theorem mview_cmergeCode (μ : ℕ → ℕ) (x : G.Asg) (a : ℕ) (ha : a < G.N) :
    G.mview μ (μ a) (fun B => G.cmergeCode μ (μ a) B x) (G.cmergeCode μ (μ a) (μ a) x) a =
      G.sym x a := by
  funext b
  unfold mview sym
  split_ifs with h1 h2
  · unfold cmergeCode
    rw [G.CMergeF_edgeDigit _ (G.CMergeF_wf μ _ _) x]
    rw [CMergeF_mem]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [min_lt_iff, lt_max_iff]; omega
    · simp only [max_lt_iff]; omega
    · left; constructor
      · rcases min_choice a b with h | h <;> simp [h, h2]
      · rcases max_choice a b with h | h <;> simp [h, h2]
  · unfold cmergeCode
    rw [G.CMergeF_edgeDigit _ (G.CMergeF_wf μ _ _) x]
    rw [CMergeF_mem]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [min_lt_iff, lt_max_iff]; omega
    · simp only [max_lt_iff]; omega
    · rcases le_total a b with h | h
      · left; simp [min_eq_left h, max_eq_right h]
      · right; simp [min_eq_right h, max_eq_left h]
  · unfold val
    rw [dif_neg]
    intro h
    apply h1
    refine ⟨?_, ?_⟩
    · have := h.2; simp only [max_lt_iff] at this; exact this.2
    · intro hb; subst hb; simp at h

private theorem CMergeF_minmax (μ : ℕ → ℕ) (a b : ℕ) (hab : a < b) (hb : b < G.N) :
    (a, b) ∈ edgesOver G.N μ (min (μ a) (μ b)) (max (μ a) (μ b)) := by
  rw [CMergeF_mem]
  refine ⟨⟨hab, hb⟩, ?_⟩
  rcases le_total (μ a) (μ b) with h | h
  · left; simp [min_eq_left h, max_eq_right h]
  · right; simp [min_eq_right h, max_eq_left h]

theorem cmergeCode_inj (N' : ℕ) (μ : ℕ → ℕ) (hμ : ∀ a < G.N, μ a < N') (x x' : G.Asg)
    (h : ∀ A B, A ≤ B → B < N' → G.cmergeCode μ A B x = G.cmergeCode μ A B x') : x = x' := by
  funext p
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab⟩ := p
  have hab' : a < b := hab
  have hc := h (min (μ a) (μ b)) (max (μ a) (μ b)) (min_le_max) (max_lt (hμ a ha) (hμ b hb))
  have mem := G.CMergeF_minmax μ a b hab' hb
  have e1 := G.CMergeF_edgeDigit _ (G.CMergeF_wf μ _ _) x _ mem
  have e2 := G.CMergeF_edgeDigit _ (G.CMergeF_wf μ _ _) x' _ mem
  unfold cmergeCode at hc
  rw [hc, e2] at e1
  unfold val at e1
  rw [dif_pos ⟨hab', hb⟩, dif_pos ⟨hab', hb⟩] at e1
  exact Fin.ext e1.symm

private theorem CMergeF_digit_lt (μ : ℕ → ℕ) (A B c : ℕ) (hc : c < G.cdProd μ A B)
    (e : ℕ × ℕ) (he : e ∈ edgesOver G.N μ A B) :
    G.edgeDigit (edgesOver G.N μ A B) c e < G.d e.1 e.2 := by
  unfold edgeDigit
  have hi : (edgesOver G.N μ A B).idxOf e < (edgesOver G.N μ A B).length :=
    List.idxOf_lt_length_iff.2 he
  have hget : ((edgesOver G.N μ A B).map fun e => G.d e.1 e.2).getD
      ((edgesOver G.N μ A B).idxOf e) 1 = G.d e.1 e.2 := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp [List.getElem_idxOf]
  rw [← hget]
  apply mrDigit_lt
  rw [hget]
  rcases Nat.eq_zero_or_pos (G.d e.1 e.2) with h0 | h0
  · exfalso
    have : G.cdProd μ A B = 0 := by
      unfold cdProd
      rw [List.prod_eq_zero_iff]
      exact List.mem_map.2 ⟨e, he, h0⟩
    omega
  · exact h0

theorem cmergeCode_surj (N' : ℕ) (μ : ℕ → ℕ) (hμ : ∀ a < G.N, μ a < N') (w : ℕ → ℕ → ℕ)
    (hw : ∀ A B, A ≤ B → B < N' → w A B < G.cdProd μ A B) :
    ∃ x : G.Asg, ∀ A B, A ≤ B → B < N' → G.cmergeCode μ A B x = w A B := by
  let x : G.Asg := fun p =>
    ⟨G.edgeDigit (edgesOver G.N μ (min (μ p.1.1) (μ p.1.2)) (max (μ p.1.1) (μ p.1.2)))
      (w (min (μ p.1.1) (μ p.1.2)) (max (μ p.1.1) (μ p.1.2))) (p.1.1.val, p.1.2.val),
      G.CMergeF_digit_lt μ _ _ _
        (hw _ _ min_le_max (max_lt (hμ _ p.1.1.2) (hμ _ p.1.2.2))) _
        (G.CMergeF_minmax μ _ _ p.2 p.1.2.2)⟩
  refine ⟨x, fun A B hAB hB => ?_⟩
  apply mrDigit_inj _ _ _ (G.cmergeCode_lt μ A B x) (hw A B hAB hB)
  intro i hi
  rw [List.length_map] at hi
  unfold cmergeCode
  rw [G.CMergeF_digit _ (G.CMergeF_wf μ _ _) x i hi]
  have hmem := List.getElem_mem hi
  obtain ⟨⟨h1, h2⟩, hμe⟩ := (CMergeF_mem G.N μ A B _).1 hmem
  generalize hE : (edgesOver G.N μ A B) = l at hi hmem h1 h2 hμe
  have hnd : l.Nodup := hE ▸ (pairs_nodup G.N).filter _
  have hmin : min (μ l[i].1) (μ l[i].2) = A ∧ max (μ l[i].1) (μ l[i].2) = B := by
    rcases hμe with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] <;> omega
  unfold val
  rw [dif_pos ⟨h1, h2⟩]
  simp only [x, hmin]
  rw [hE]
  unfold edgeDigit
  rw [show (l[i].1, l[i].2) = l[i] from rfl, hnd.idxOf_getElem]

end CG

end RingCSP.Alg
