import PaperII.Proofs.Enc7Graph

/-! Balls in the copy graph `Γ` (maximum degree `3`, connected) and the number of potential
*assembly*`_k` links: at most `3 · 2^{2^{k+1}} |V(Γ)|` (the count of `enc:assembly-fixed` (d), proved
here directly for `Γ`). -/

namespace PaperII.Batch7.Proofs

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF

open Classical

section Ball

variable {V : Type} [Fintype V] {G : SimpleGraph V}

lemma exists_prev (hG : G.Connected) (v p : V) (r : ℕ) (hp : G.dist v p = r + 1) :
    ∃ q, G.Adj q p ∧ G.dist v q = r := by
  obtain ⟨w, hw⟩ := (hG.preconnected v p).exists_walk_length_eq_dist
  rw [hp] at hw
  cases h : w.reverse with
  | nil =>
    have hl := congrArg SimpleGraph.Walk.length h
    rw [SimpleGraph.Walk.length_reverse, hw] at hl
    simp at hl
  | cons hpq w' =>
    rename_i q
    have hl : w'.length = r := by
      have := congrArg SimpleGraph.Walk.length h
      simp [SimpleGraph.Walk.length_reverse] at this; omega
    refine ⟨q, hpq.symm, le_antisymm ?_ ?_⟩
    · rw [SimpleGraph.dist_comm]; exact (SimpleGraph.dist_le w').trans hl.le
    · have h1 := hG.dist_triangle (u := v) (v := q) (w := p)
      have h2 : G.dist q p ≤ 1 := (SimpleGraph.dist_le (hpq.symm.toWalk)).trans (by simp)
      omega

/-- The sphere of radius `r` around `v`. -/
noncomputable def sph (G : SimpleGraph V) (v : V) (r : ℕ) : Finset V :=
  Finset.univ.filter fun p => G.dist v p = r

lemma sph_succ_sub (hG : G.Connected) (v : V) (r : ℕ) :
    sph G v (r + 1) ⊆ (sph G v r).biUnion fun q =>
      Finset.univ.filter fun p => G.Adj q p ∧ G.dist v p = r + 1 := by
  intro p hp
  simp only [sph, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨q, hq, hd⟩ := exists_prev hG v p r hp
  simp only [Finset.mem_biUnion, sph, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨q, hd, hq, hp⟩

lemma sph_card_succ (hG : G.Connected) (hdeg : ∀ y, (Finset.univ.filter (G.Adj y)).card ≤ 3)
    (v : V) : ∀ r, (sph G v (r + 1)).card ≤ 3 * 2 ^ r := by
  intro r
  induction r with
  | zero =>
    have h0 : sph G v 0 = {v} := by
      ext p; simp only [sph, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [hG.dist_eq_zero_iff]; exact eq_comm
    refine (Finset.card_le_card (sph_succ_sub hG v 0)).trans ?_
    rw [h0, Finset.singleton_biUnion]
    exact (Finset.card_le_card (fun p hp => by
      rw [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩)).trans (hdeg v)
  | succ r ih =>
    refine (Finset.card_le_card (sph_succ_sub hG v (r + 1))).trans ?_
    refine Finset.card_biUnion_le.trans ?_
    have : ∀ q ∈ sph G v (r + 1), (Finset.univ.filter fun p =>
        G.Adj q p ∧ G.dist v p = r + 1 + 1).card ≤ 2 := by
      intro q hq
      simp only [sph, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      obtain ⟨w, hw, hwd⟩ := exists_prev hG v q r hq
      have hsub : (Finset.univ.filter fun p => G.Adj q p ∧ G.dist v p = r + 1 + 1) ⊆
          (Finset.univ.filter (G.Adj q)).erase w := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hp ⊢
        exact ⟨fun h => by subst h; omega, hp.1⟩
      have hwm : w ∈ Finset.univ.filter (G.Adj q) := by simpa using hw.symm
      have := Finset.card_erase_of_mem hwm
      have := hdeg q
      have := Finset.card_le_card hsub
      omega
    calc ∑ q ∈ sph G v (r + 1), _ ≤ ∑ q ∈ sph G v (r + 1), 2 := Finset.sum_le_sum this
      _ = 2 * (sph G v (r + 1)).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * (3 * 2 ^ r) := Nat.mul_le_mul_left _ ih
      _ = 3 * 2 ^ (r + 1) := by ring

lemma ball_card (hG : G.Connected) (hdeg : ∀ y, (Finset.univ.filter (G.Adj y)).card ≤ 3)
    (v : V) : ∀ R, (Finset.univ.filter fun p => G.dist v p ≤ R).card + 2 ≤ 3 * 2 ^ R := by
  intro R
  induction R with
  | zero =>
    have : (Finset.univ.filter fun p => G.dist v p ≤ 0) = {v} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Nat.le_zero]
      rw [hG.dist_eq_zero_iff]; exact eq_comm
    rw [this]; simp
  | succ R ih =>
    have hsplit : (Finset.univ.filter fun p => G.dist v p ≤ R + 1) ⊆
        (Finset.univ.filter fun p => G.dist v p ≤ R) ∪ sph G v (R + 1) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, sph] at hp ⊢
      omega
    have h1 := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
    have h2 := sph_card_succ hG hdeg v R
    rw [pow_succ]
    omega

lemma pairs_card (hG : G.Connected) (hdeg : ∀ y, (Finset.univ.filter (G.Adj y)).card ≤ 3)
    (R : ℕ) (hR : 1 ≤ R) :
    ((Finset.univ : Finset (V × V)).filter fun e => G.dist e.1 e.2 < R).card ≤
      3 * 2 ^ R * Fintype.card V := by
  have : ((Finset.univ : Finset (V × V)).filter fun e => G.dist e.1 e.2 < R).card =
      ∑ v, (Finset.univ.filter fun p => G.dist v p ≤ R - 1).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : G.dist v p < R
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  rw [this]
  calc ∑ v, (Finset.univ.filter fun p => G.dist v p ≤ R - 1).card
      ≤ ∑ _v : V, 3 * 2 ^ R := Finset.sum_le_sum fun v _ => by
        have := ball_card hG hdeg v (R - 1)
        have h2 : 2 ^ (R - 1) ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    _ = _ := by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, mul_comm]

end Ball

variable (x : RedInput)

lemma nV_pos' : 0 < nV x := by have := n_pos x; unfold nV; omega

/-- The potential *assembly*`_k` links: at most `3 · 2^{2^{k+1}} |V(Γ)|`. -/
lemma asm_links_card (kk : Fin (Kmax x + 1)) :
    (Finset.univ.filter fun ψ : Link x => ty x ψ = some (some kk)).card ≤
      3 * 2 ^ (2 ^ ((kk : ℕ) + 1)) * nV x := by
  have hsub : (Finset.univ.filter fun ψ : Link x => ty x ψ = some (some kk)).card ≤
      ((Finset.univ : Finset (Fin (nV x) × Fin (nV x))).filter fun e =>
        (Γ x).dist e.1 e.2 < 2 ^ ((kk : ℕ) + 1)).card := by
    refine Finset.card_le_card_of_injOn
      (fun ψ => match ψ.1 with
        | .inr (.inr (_, v, p)) => (v, p)
        | _ => (⟨0, nV_pos' x⟩, ⟨0, nV_pos' x⟩)) ?_ ?_
    · intro ψ hψ
      obtain ⟨l, hl⟩ := ψ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hψ ⊢
      rcases l with e | t | ⟨kk', v, p⟩
      · simp [ty] at hψ
      · simp [ty] at hψ
      · exact hl.2.2.trans_le (by simp [ty] at hψ; subst hψ; exact le_rfl)
    · intro ψ hψ ψ' hψ' h
      obtain ⟨l, hl⟩ := ψ
      obtain ⟨l', hl'⟩ := ψ'
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hψ hψ'
      rcases l with e | t | ⟨k1, v, p⟩ <;> simp [ty] at hψ
      rcases l' with e | t | ⟨k2, v', p'⟩ <;> simp [ty] at hψ'
      subst hψ hψ'
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  refine hsub.trans ?_
  have := pairs_card (Γ_connected x) (deg_le x) (2 ^ ((kk : ℕ) + 1)) Nat.one_le_two_pow
  simpa using this

end PaperII.Batch7.Proofs

#print axioms PaperII.Batch7.Proofs.asm_links_card
