module

public import RingCSP.Alg.CMergeF
public import RingCSP.Alg.GIRelabel
public import RingCSP.Rcsp.GIMergeCost

@[expose] public section

namespace RingCSP.Alg

open RingCSP.Rcsp

namespace CG

variable {R : Type} [CommRing R] (G : CG R)

private theorem CMergeZ_mem (N : ℕ) (μ : ℕ → ℕ) (A B a b : ℕ) :
    (a, b) ∈ edgesOver N μ A B ↔ (a < b ∧ b < N) ∧
      ((μ a = A ∧ μ b = B) ∨ (μ a = B ∧ μ b = A)) := by
  simp [edgesOver, List.mem_filter, mem_pairs]

private theorem CMergeZ_edgesOver_comm (N : ℕ) (μ : ℕ → ℕ) (A B : ℕ) :
    edgesOver N μ A B = edgesOver N μ B A := by
  unfold edgesOver
  congr 1
  funext e
  simp only [or_comm]

omit [CommRing R] in
private theorem CMergeZ_mview_congr (μ : ℕ → ℕ) (A : ℕ) (z z' : ℕ → ℕ) (y a : ℕ)
    (h : ∀ b < G.N, μ b ≠ A → z (μ b) = z' (μ b)) :
    G.mview μ A z y a = G.mview μ A z' y a := by
  funext b
  unfold mview
  split_ifs with h1 h2
  · rfl
  · rw [h b h1.1 h2]
  · rfl

omit [CommRing R] in
private theorem CMergeZ_cdProd (N' : ℕ) (μ : ℕ → ℕ) (hμ : ∀ a < G.N, μ a < N') (A B : Fin N') :
    G.cdProd μ A B = ∏ e : {e : {e : Sym2 (Fin G.N) // ¬ e.IsDiag} //
        e.1.map (fun a : Fin G.N => (⟨μ a, hμ a a.2⟩ : Fin N')) = s(A, B)},
      toSym2 G.N G.d e.1.1 := by
  classical
  have hnd : (edgesOver G.N μ A B).Nodup := (pairs_nodup G.N).filter _
  unfold cdProd
  rw [← List.prod_toFinset _ hnd]
  have key : ∀ p ∈ (edgesOver G.N μ A B).toFinset, (p.1 < p.2 ∧ p.2 < G.N) ∧
      ((μ p.1 = A ∧ μ p.2 = B) ∨ (μ p.1 = B ∧ μ p.2 = A)) := fun p hp =>
    (CMergeZ_mem G.N μ A B p.1 p.2).1 (List.mem_toFinset.1 hp)
  refine Finset.prod_bij (fun p hp =>
    ⟨⟨s((⟨p.1, lt_trans (key p hp).1.1 (key p hp).1.2⟩ : Fin G.N), ⟨p.2, (key p hp).1.2⟩), by
        rw [Sym2.mk_isDiag_iff]; intro h; have := congrArg Fin.val h
        simp at this; have := (key p hp).1.1; omega⟩, by
      rcases (key p hp).2 with h | h
      · simp only [Sym2.map_mk]; congr 1 <;> exact Fin.ext (by simp [h])
      · rw [Sym2.map_mk, Sym2.eq_swap]; congr 1 <;> exact Fin.ext (by simp [h])⟩) ?_ ?_ ?_ ?_
  · intro p hp; exact Finset.mem_univ _
  · intro p hp q hq h
    have h' := congrArg (fun e => e.1.1) h
    simp only [Sym2.eq_iff, Fin.ext_iff] at h'
    have := (key p hp).1.1; have := (key q hq).1.1
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · omega
  · rintro ⟨⟨e, he⟩, hm⟩ -
    induction e using Sym2.ind with
    | h u v =>
      have huv : (u : ℕ) ≠ v := fun h => he (by rw [Sym2.mk_isDiag_iff]; exact Fin.ext h)
      simp only [Sym2.map_mk, Sym2.eq_iff, Fin.ext_iff] at hm
      rcases lt_or_gt_of_ne huv with h | h
      · refine ⟨(u.1, v.1), List.mem_toFinset.2 ((CMergeZ_mem _ _ _ _ _ _).2 ⟨⟨h, v.2⟩, hm⟩), ?_⟩
        rfl
      · refine ⟨(v.1, u.1), List.mem_toFinset.2 ((CMergeZ_mem _ _ _ _ _ _).2 ⟨⟨h, u.2⟩, ?_⟩), ?_⟩
        · rcases hm with hm | hm
          · exact Or.inr ⟨hm.2, hm.1⟩
          · exact Or.inl ⟨hm.2, hm.1⟩
        · apply Subtype.ext; apply Subtype.ext
          exact Sym2.eq_swap
  · intro p hp
    show _ = G.d (min p.1 p.2) (max p.1 p.2)
    have := (key p hp).1.1
    rw [min_eq_left this.le, max_eq_right this.le]

theorem cmerge_Z (N' : ℕ) (μ : ℕ → ℕ) (hμ : ∀ a < G.N, μ a < N') :
    (cmerge G N' μ).Z = G.Z := by
  classical
  show ∑ w : (cmerge G N' μ).Asg, ∏ A : Fin N', (∑ y ∈ Finset.range (G.cdProd μ A A),
      ∏ a ∈ (Finset.range G.N).filter (fun a => μ a = A),
        G.F a (G.mview μ A ((cmerge G N' μ).sym w A) y a)) =
    ∑ x : G.Asg, ∏ a : Fin G.N, G.F a (G.sym x a)
  simp_rw [Finset.prod_univ_sum]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun x _ => ((fun p => ⟨G.cmergeCode μ p.1.1 p.1.2 x, G.cmergeCode_lt μ _ _ x⟩ :
      (cmerge G N' μ).Asg), fun A => G.cmergeCode μ A A x)) ?_ ?_ ?_ ?_
  · intro x _
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      Finset.mem_range]
    exact fun A => G.cmergeCode_lt μ _ _ x
  · intro x _ x' _ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    refine G.cmergeCode_inj N' μ hμ x x' fun A B hAB hB => ?_
    rcases hAB.lt_or_eq with hlt | heq
    · exact congrArg Fin.val (congrFun h1 ⟨(⟨A, lt_trans hlt hB⟩, ⟨B, hB⟩), hlt⟩)
    · subst heq
      exact congrFun h2 ⟨A, hB⟩
  · rintro ⟨w, Y⟩ hY
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      Finset.mem_range] at hY
    obtain ⟨x, hx⟩ := G.cmergeCode_surj N' μ hμ
      (fun A B => if h : A < N' then (if A = B then Y ⟨A, h⟩ else (cmerge G N' μ).val w A B)
        else 0) (by
        intro A B hAB hB
        rw [dite_eq_left_of_eq_true (eq_true (lt_of_le_of_lt hAB hB))]
        split_ifs with he
        · subst he; exact hY _
        · have hlt : A < B ∧ B < (cmerge G N' μ).N := ⟨lt_of_le_of_ne hAB he, hB⟩
          unfold CG.val
          rw [dite_eq_left_of_eq_true (eq_true hlt)]
          exact (w _).isLt)
    refine ⟨x, Finset.mem_univ _, ?_⟩
    refine Prod.ext ?_ ?_
    · funext p
      apply Fin.ext
      show G.cmergeCode μ p.1.1 p.1.2 x = _
      rw [hx _ _ (le_of_lt p.2) p.1.2.2,
        dite_eq_left_of_eq_true (eq_true (show (p.1.1 : ℕ) < N' from p.1.1.2)),
        ite_eq_right_of_eq_false _ _ (eq_false (show (p.1.1 : ℕ) ≠ p.1.2 from ne_of_lt p.2))]
      unfold CG.val
      rw [dite_eq_left_of_eq_true (eq_true (show (p.1.1 : ℕ) < p.1.2 ∧ (p.1.2 : ℕ) < (cmerge G N' μ).N
        from ⟨p.2, p.1.2.2⟩))]
    · funext A
      show G.cmergeCode μ A A x = _
      rw [hx _ _ le_rfl A.2, dite_eq_left_of_eq_true (eq_true A.2),
        ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  · intro x _
    rw [Fin.prod_univ_eq_prod_range (fun a => G.F a (G.sym x a)),
      ← Finset.prod_fiberwise_of_maps_to (g := μ) (t := Finset.range N')
        (fun a ha => Finset.mem_range.2 (hμ a (Finset.mem_range.1 ha))),
      ← Fin.prod_univ_eq_prod_range (fun A => ∏ a ∈ (Finset.range G.N).filter (fun a => μ a = A),
        G.F a (G.sym x a)) N']
    refine Finset.prod_congr rfl fun A _ => Finset.prod_congr rfl fun a ha => ?_
    rw [Finset.mem_filter, Finset.mem_range] at ha
    congr 1
    rw [← G.mview_cmergeCode μ x a ha.1, ha.2]
    refine G.CMergeZ_mview_congr μ A _ _ _ a fun b hb hne => ?_
    have hbN : μ b < N' := hμ b hb
    have hAb : (A : ℕ) ≠ μ b := fun h => hne h.symm
    unfold CG.sym CG.val
    rw [dite_eq_left_of_eq_true (eq_true (show min (A : ℕ) (μ b) < max (A : ℕ) (μ b) ∧
      max (A : ℕ) (μ b) < (cmerge G N' μ).N from ⟨by omega, max_lt A.2 hbN⟩))]
    show _ = G.cmergeCode μ (min (A : ℕ) (μ b)) (max (A : ℕ) (μ b)) x
    rcases le_total (A : ℕ) (μ b) with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]
      unfold cmergeCode
      rw [CMergeZ_edgesOver_comm]

theorem Z_eq_flat :
    G.Z = ∑ y ∈ Finset.range (G.cdProd (fun _ => 0) 0 0),
      ∏ a ∈ Finset.range G.N, G.F a (G.mview (fun _ => 0) 0 (fun _ => 0) y a) := by
  rw [← G.cmerge_Z 1 (fun _ => 0) (fun _ _ => Nat.one_pos)]
  have hsym : ∀ w : (cmerge G 1 (fun _ => 0)).Asg, (cmerge G 1 (fun _ => 0)).sym w 0 = fun _ => 0 := by
    intro w
    funext b
    unfold CG.sym CG.val
    rw [dite_eq_right_of_eq_false (eq_false (show ¬ (min 0 b < max 0 b ∧
      max 0 b < (cmerge G 1 (fun _ => 0)).N) from fun h => by
        have h2 : max 0 b < 1 := h.2
        omega))]
  have hsub : Subsingleton (cmerge G 1 (fun _ => 0)).Asg :=
    ⟨fun w w' => funext fun p => absurd p.2 (by have := p.1.1.2; have := p.1.2.2; change _ < 1 at *; omega)⟩
  let w0 : (cmerge G 1 (fun _ => 0)).Asg := fun p =>
    absurd p.2 (by have := p.1.1.2; have := p.1.2.2; change _ < 1 at *; omega)
  show ∑ w : (cmerge G 1 (fun _ => 0)).Asg, ∏ A : Fin 1, (cmerge G 1 (fun _ => 0)).F A
    ((cmerge G 1 (fun _ => 0)).sym w A) = _
  rw [Fintype.sum_subsingleton _ w0, Fin.prod_univ_one]
  show (cmerge G 1 (fun _ => 0)).F 0 ((cmerge G 1 (fun _ => 0)).sym w0 0) = _
  rw [hsym w0]
  show ∑ y ∈ Finset.range (G.cdProd (fun _ => 0) 0 0),
    ∏ a ∈ (Finset.range G.N).filter (fun _ => (0 : ℕ) = 0), _ = _
  rw [Finset.filter_true_of_mem (fun _ _ => rfl)]

theorem cmerge_d_card (N' : ℕ) (μ : ℕ → ℕ) (hμ : ∀ a < G.N, μ a < N') (A B : Fin N') :
    (cmerge G N' μ).d A B =
      Fintype.card ((G.toGI.merge (fun a : Fin G.N => (⟨μ a, hμ a a.2⟩ : Fin N'))).D s(A, B)) := by
  refine (G.CMergeZ_cdProd N' μ hμ A B).trans (Eq.trans ?_ (GI.card_merge_D G.toGI _ s(A, B)).symm)
  exact Finset.prod_congr rfl fun e _ => (Fintype.card_fin _).symm

theorem cmerge_inner_card (N' : ℕ) (μ : ℕ → ℕ) (hμ : ∀ a < G.N, μ a < N') (A : Fin N') :
    (cmerge G N' μ).d A A =
      Fintype.card (G.toGI.InnerAsg (fun a : Fin G.N => (⟨μ a, hμ a a.2⟩ : Fin N')) A) := by
  refine (G.CMergeZ_cdProd N' μ hμ A A).trans (Eq.trans ?_ (GI.card_innerAsg G.toGI _ A).symm)
  exact Finset.prod_congr rfl fun e _ => (Fintype.card_fin _).symm

theorem toGI_card_D (a b : Fin G.N) (h : a < b) :
    Fintype.card (G.toGI.D s(a, b)) = G.d a b := by
  show Fintype.card (Fin _) = _
  rw [Fintype.card_fin]
  show G.d (min a.1 b.1) (max a.1 b.1) = _
  rw [min_eq_left (Fin.le_def.1 h.le), max_eq_right (Fin.le_def.1 h.le)]

end CG

end RingCSP.Alg
