/-
`enc:assembly-fixed` (Paper II, Appendix A), the description of `canon` and the bounds (a), (c),
(d) for a tree.
Does not depend on `TandonHyp`.
-/
import PaperII.Proofs.Enc6AssemblyUnique

namespace PaperII.Batch6.AsmBounds

open PaperII.Batch6 Expo Asm CentroidsProof ExpoBase AsmTree AsmKept AsmCanon AsmConds AsmForward

open Classical

variable {n : ℕ} {F : Frame n} {T : SimpleGraph (Fin n)} {ℓ0 Be : ℕ}

/-- The depth of `S_v` in the decomposition tree of the piece of `v`. -/
noncomputable def dep (F : Frame n) (T : SimpleGraph (Fin n)) (ℓ0 Be : ℕ) (v : Fin n) : ℕ :=
  if h : ∃ d, DecNode F T (pieceOf F T Be v) ((canon F T ℓ0 Be).S v) d then h.choose else 0

lemma walk_support_sub {Z : Finset (Fin n)} {a b : Fin n} (p : (restr T Z).Walk a b) (ha : a ∈ Z) :
    ∀ z ∈ p.support, z ∈ Z := by
  induction p with
  | nil => intro z hz; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; rw [hz]; exact ha
  | cons hadj p ih =>
    intro z hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ha
    · exact ih ((restr_adj T Z _ _).mp hadj).2.2 z hz

section
variable (hh : H0 F T) (h0 : 1 ≤ ℓ0)
include hh

lemma dep_spec {v : Fin n} {d : ℕ}
    (hd : DecNode F T (pieceOf F T Be v) ((canon F T ℓ0 Be).S v) d) : dep F T ℓ0 Be v = d := by
  have hex : ∃ d, DecNode F T (pieceOf F T Be v) ((canon F T ℓ0 Be).S v) d := ⟨d, hd⟩
  unfold dep; rw [dif_pos hex]
  exact dec_depth_unique hh (Q_sub hh v) hex.choose_spec hd

/-- (a), first part. -/
lemma part_a1 (h0 : 1 ≤ ℓ0) (hdeg : ∀ v, (Finset.univ.filter (T.Adj v)).card ≤ 3) {Q : Finset (Fin n)}
    (hQ : Q ∈ pieces F T Be) {Y : Finset (Fin n)} (hY : KeptInt F T ℓ0 Q Y) :
    {Y' | Kept F T ℓ0 Q Y' ∧ KeptParent F T ℓ0 Q Y' Y} = Fr F T ℓ0 Y ∧
      (Fr F T ℓ0 Y).ncard ≤ 4 ^ ℓ0 := by
  have hQ' : IsPiece F T Be Q := (Finset.mem_filter.mp hQ).2
  have hQs := piece_subtree hh hQ'
  obtain ⟨d, hd, _, _⟩ := id hY
  exact ⟨kept_children hh h0 hQs hY, fr_card hdeg (dec_subtree hQs hd) ℓ0⟩

omit h0 in
/-- (a), second part. -/
lemma part_a2 {Q : Finset (Fin n)} (hQ : IsPiece F T Be Q) {Y : Finset (Fin n)} {d : ℕ}
    (hd : DecNode F T Q Y d) (h2 : 2 ≤ Y.card) : 2 ^ d < Be ∧ d / ℓ0 < dd ℓ0 Be := by
  have hm := dec_mass hd h2
  have hmY := h2.trans (massOf_ge_card hh Y)
  have hmQ := piece_mass_le hQ (h2.trans (Finset.card_le_card (dec_sub hd)))
  have h3 : 2 ^ (d + 1) ≤ Be := by
    calc 2 ^ (d + 1) = 2 ^ d * 2 := pow_succ 2 d
      _ ≤ 2 ^ d * F.massOf Y := Nat.mul_le_mul_left _ hmY
      _ ≤ F.massOf Q := hm
      _ ≤ Be := hmQ
  refine ⟨lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) (by omega)) h3, ?_⟩
  have h4 := Nat.le_log_of_pow_le (by norm_num) h3
  unfold dd
  have := Nat.div_le_div_right (c := ℓ0) (show d ≤ Nat.log 2 Be by omega)
  omega

/-- The description of `canon`. -/
lemma descr (v : Fin n) :
    (canon F T ℓ0 Be).out v = (canon F T ℓ0 Be).S v ∧
      ((∃ Q, IsHost F T Be Q v) → (canon F T ℓ0 Be).out v = pieceOf F T Be v) ∧
      ((¬ ∃ Q, IsHost F T Be Q v) → ∃ p k, (canon F T ℓ0 Be).ptr v = some (p, k) ∧
        KeptParent F T ℓ0 (pieceOf F T Be v) ((canon F T ℓ0 Be).out v) ((canon F T ℓ0 Be).S p) ∧
        (canon F T ℓ0 Be).act p = true ∧ k = Nat.log 2 (F.massOf ((canon F T ℓ0 Be).S p))) := by
  refine ⟨canon_out v, fun hv => by rw [canon_out]; exact S_host hh hv, fun hv => ?_⟩
  have hS := canon_S_of_some (hosted_parent hh hv (ℓ0 := ℓ0) (Be := Be))
  refine ⟨_, _, ptr_nonhost hv, ?_, canon_act_iff.mpr ⟨_, hosted_parent hh hv⟩, by rw [hS]⟩
  rw [canon_out, hS]; exact (parentOf_spec hh hv).2

/-- (d). -/
lemma part_d (h0 : 1 ≤ ℓ0) {Γ : SimpleGraph (Fin n)} (hTΓ : T ≤ Γ) {v p : Fin n} {k : ℕ}
    (hk : (canon F T ℓ0 Be).ptr v = some (p, k)) :
    2 * F.massOf ((canon F T ℓ0 Be).out v) ≤ F.massOf ((canon F T ℓ0 Be).S p) ∧
      F.massOf ((canon F T ℓ0 Be).S p) < 2 ^ (k + 1) ∧
      (∃ w : (restr T ((canon F T ℓ0 Be).S p)).Walk p v, w.IsPath ∧
        ∑ z ∈ w.support.toFinset, F.mass z < 2 ^ (k + 1)) ∧
      ((∀ u, F.mass u = 1) → Γ.dist p v < 2 ^ (k + 1)) := by
  have hv : ¬ ∃ P, IsHost F T Be P v := by
    intro h; rw [ptr_host h] at hk; cases hk
  rw [ptr_nonhost hv] at hk
  simp only [Option.some.injEq, Prod.mk.injEq] at hk
  obtain ⟨rfl, rfl⟩ := hk
  set Z := parentOf F T ℓ0 Be v with hZ
  have hS := canon_S_of_some (hosted_parent hh hv (ℓ0 := ℓ0) (Be := Be))
  rw [← hZ] at hS
  rw [hS, canon_out]
  obtain ⟨⟨dz, hdz, hZ2, _⟩, -⟩ := parentOf_spec hh hv (ℓ0 := ℓ0) (Be := Be)
  rw [← hZ] at hdz hZ2
  have hZs : IsSubtree T Z := dec_subtree (Q_sub hh v) hdz
  have hlc := lcOr_spec hh hZs v (F := F)
  have hfr := S_mem_fr hh h0 hv (ℓ0 := ℓ0) (Be := Be)
  rw [← hZ] at hfr
  obtain ⟨e, he⟩ := fr_node hfr
  have hvZ : v ∈ Z := dec_sub he (self_mem_S hh v)
  have hpZ : lcOr F T Z v ∈ Z := lc_mem F T hlc
  have hpv := ptr_target_ne hh hv (ℓ0 := ℓ0) (Be := Be)
  rw [← hZ] at hpv
  have hmZ : F.massOf Z < 2 ^ (Nat.log 2 (F.massOf Z) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  refine ⟨?_, hmZ, ?_, ?_⟩
  · have he1 : 1 ≤ e := by
      rcases Nat.eq_zero_or_pos e with rfl | hp
      · exfalso
        rw [dec_zero he] at hfr
        rcases hfr with hfr | ⟨e', he', hl, hc⟩
        · have := dec_depth_unique hh hZs hfr DecNode.root; omega
        · omega
      · exact hp
    obtain ⟨C', hC', hsub⟩ := dec_anc he 1 he1
    obtain ⟨S', c, hS', _, hc, hC''⟩ := dec_inv (show DecNode F T Z C' (0 + 1) from hC')
    have hS'Z := dec_zero hS'
    subst hS'Z
    have hcp := lc_unique F T hc hlc
    subst hcp
    rcases hC'' with rfl | ⟨y, hy, rfl⟩
    · exfalso
      exact hpv (Finset.mem_singleton.mp (hsub (self_mem_S hh v))).symm
    · have := lc_half F T hc hy
      have := massOf_mono F hsub
      omega
  · obtain ⟨w⟩ := hZs.2 _ hpZ v hvZ
    refine ⟨w.bypass, w.bypass_isPath, lt_of_le_of_lt ?_ hmZ⟩
    apply Finset.sum_le_sum_of_subset
    intro z hz
    exact walk_support_sub w.bypass hpZ z (List.mem_toFinset.mp hz)
  · intro hunit
    obtain ⟨w⟩ := hZs.2 _ hpZ v hvZ
    have hP := w.bypass_isPath
    have h1 := SimpleGraph.dist_le (w.bypass.mapLe (le_trans (restr_le T Z) hTΓ))
    rw [SimpleGraph.Walk.length_mapLe] at h1
    have h2 : w.bypass.support.toFinset.card = w.bypass.length + 1 := by
      rw [List.toFinset_card_of_nodup hP.support_nodup, SimpleGraph.Walk.length_support]
    have h3 : ∑ z ∈ w.bypass.support.toFinset, F.mass z ≤ F.massOf Z := by
      apply Finset.sum_le_sum_of_subset
      intro z hz
      exact walk_support_sub w.bypass hpZ z (List.mem_toFinset.mp hz)
    simp only [hunit, Finset.sum_const, smul_eq_mul, mul_one] at h3
    omega

/-- (c). -/
lemma part_c (h0 : 1 ≤ ℓ0) (v : Fin n) :
    (Finset.univ.filter fun w => (canon F T ℓ0 Be).ptr w ≠ none ∧
      v ∈ (canon F T ℓ0 Be).out w).card ≤ dd ℓ0 Be + 1 := by
  set f : Fin n → ℕ := fun w => if ((canon F T ℓ0 Be).S w).card = 1 then 0
    else dep F T ℓ0 Be w / ℓ0 with hf
  have hnh : ∀ w, (canon F T ℓ0 Be).ptr w ≠ none → ¬ ∃ P, IsHost F T Be P w := by
    intro w hw h; exact hw (ptr_host h)
  -- the level of an internal `S_w` of a non-host
  have hlev : ∀ w, (¬ ∃ P, IsHost F T Be P w) → ((canon F T ℓ0 Be).S w).card ≠ 1 →
      ∃ d, DecNode F T (pieceOf F T Be w) ((canon F T ℓ0 Be).S w) d ∧ ℓ0 ∣ d ∧ 1 ≤ d ∧
        dep F T ℓ0 Be w = d ∧ d / ℓ0 < dd ℓ0 Be := by
    intro w hw hc
    obtain ⟨-, d, hd1, hd⟩ := S_nonhost hh hw (ℓ0 := ℓ0) (Be := Be)
    cases hhw : hosted F T ℓ0 Be w with
    | none => rw [canon_S_of_none hhw] at hc; simp at hc
    | some Y =>
      obtain ⟨hK, -⟩ := (hosted_some hh).mp hhw
      rw [canon_S_of_some hhw] at hd ⊢
      have h2 := hosted_card hh hhw
      refine ⟨d, hd, keptInt_depth hh (Q_sub hh w) hK hd, hd1, ?_,
        (part_a2 hh (pieceOf_spec hh Be w).1 hd h2).2⟩
      have : DecNode F T (pieceOf F T Be w) ((canon F T ℓ0 Be).S w) d := by
        rw [canon_S_of_some hhw]; exact hd
      exact dep_spec hh this
  have hpv : ∀ w, v ∈ (canon F T ℓ0 Be).out w → pieceOf F T Be w = pieceOf F T Be v := by
    intro w hw
    rw [canon_out] at hw
    exact (pieceOf_eq hh (pieceOf_spec hh Be w).1 (S_sub_Q hh w hw)).symm
  calc _ ≤ (Finset.range (dd ℓ0 Be + 1)).card := by
        apply Finset.card_le_card_of_injOn f
        · intro w hw
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw
          simp only [Finset.coe_range, Set.mem_Iio, hf]
          split_ifs with hc
          · omega
          · obtain ⟨d, -, -, -, hdep, hlt⟩ := hlev w (hnh w hw.1) hc
            rw [hdep]; omega
        · intro w1 hw1 w2 hw2 he
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw1 hw2
          have hv1 := hw1.2; have hv2 := hw2.2
          rw [canon_out] at hv1 hv2
          have single : ∀ w, ((canon F T ℓ0 Be).S w).card = 1 → v ∈ (canon F T ℓ0 Be).S w →
              w = v := by
            intro w hc hv
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
            have h1 := self_mem_S hh w (ℓ0 := ℓ0) (Be := Be)
            rw [ha] at h1 hv
            rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp hv]
          simp only [hf] at he
          split_ifs at he with hc1 hc2 hc2
          · rw [single w1 hc1 hv1, single w2 hc2 hv2]
          · obtain ⟨d, -, hdv, hd1, hdep, -⟩ := hlev w2 (hnh w2 hw2.1) hc2
            obtain ⟨m, rfl⟩ := hdv
            exfalso; rw [hdep, Nat.mul_div_cancel_left _ (by omega)] at he
            rcases Nat.eq_zero_or_pos m with rfl | hm
            · simp at hd1
            · omega
          · obtain ⟨d, -, hdv, hd1, hdep, -⟩ := hlev w1 (hnh w1 hw1.1) hc1
            obtain ⟨m, rfl⟩ := hdv
            exfalso; rw [hdep, Nat.mul_div_cancel_left _ (by omega)] at he
            rcases Nat.eq_zero_or_pos m with rfl | hm
            · simp at hd1
            · omega
          · obtain ⟨d1, hd1, hdv1, -, hdep1, -⟩ := hlev w1 (hnh w1 hw1.1) hc1
            obtain ⟨d2, hd2, hdv2, -, hdep2, -⟩ := hlev w2 (hnh w2 hw2.1) hc2
            obtain ⟨m1, rfl⟩ := hdv1
            obtain ⟨m2, rfl⟩ := hdv2
            rw [hdep1, hdep2, Nat.mul_div_cancel_left _ (by omega),
              Nat.mul_div_cancel_left _ (by omega)] at he
            subst he
            rw [hpv w1 (by rw [canon_out]; exact hv1)] at hd1
            rw [hpv w2 (by rw [canon_out]; exact hv2)] at hd2
            exact S_inj hh (dec_same_depth hh hd1 hd2 ⟨v, Finset.mem_inter.mpr ⟨hv1, hv2⟩⟩)
    _ = dd ℓ0 Be + 1 := Finset.card_range _

end

end PaperII.Batch6.AsmBounds
