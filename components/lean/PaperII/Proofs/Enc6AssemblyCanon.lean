/-
The assembly data `canon` of `enc:assembly-fixed` (Paper II, Appendix A) for a tree: hosted
nodes, kept parents, pointers and the sets `R_v`.
Does not depend on `TandonHyp`.
-/
import PaperII.Proofs.Enc6AssemblyKept

namespace PaperII.Batch6.AsmCanon

open PaperII.Batch6 Expo Asm CentroidsProof ExpoBase AsmTree AsmKept

open Classical

variable {n : ℕ} {F : Frame n} {T : SimpleGraph (Fin n)} {ℓ0 Be : ℕ}

local notation "Qv" v => pieceOf F T Be v

section
variable (hh : H0 F T)
include hh

lemma Q_sub (v : Fin n) : IsSubtree T (pieceOf F T Be v) :=
  piece_subtree hh (pieceOf_spec hh Be v).1

lemma hosted_some {v : Fin n} {Y : Finset (Fin n)} :
    hosted F T ℓ0 Be v = some Y ↔ KeptInt F T ℓ0 (pieceOf F T Be v) Y ∧ IsLC F T Y v := by
  unfold hosted
  split_ifs with h
  · constructor
    · intro he; cases he; exact h.choose_spec
    · rintro ⟨hK, hl⟩
      obtain ⟨hK', hl'⟩ := h.choose_spec
      obtain ⟨d, hd, h2, _⟩ := hK
      obtain ⟨d', hd', h2', _⟩ := hK'
      rw [dec_host_unique hh (Q_sub hh v) hd' hd h2' h2 hl' hl]
  · simp only [false_iff]
    exact fun h' => h ⟨Y, h'⟩

lemma hosted_card {v : Fin n} {Y : Finset (Fin n)} (h : hosted F T ℓ0 Be v = some Y) :
    2 ≤ Y.card := by
  obtain ⟨⟨_, _, h2, _⟩, _⟩ := (hosted_some hh).mp h; exact h2

end

lemma canon_act (v : Fin n) : (canon F T ℓ0 Be).act v = (hosted F T ℓ0 Be v).isSome := rfl
lemma canon_S (v : Fin n) : (canon F T ℓ0 Be).S v = (hosted F T ℓ0 Be v).getD {v} := rfl

lemma canon_out (v : Fin n) : (canon F T ℓ0 Be).out v = (canon F T ℓ0 Be).S v := by
  unfold AsmData.out
  rw [canon_act, canon_S]
  cases h : hosted F T ℓ0 Be v <;> simp

lemma canon_S_of_some {v : Fin n} {Y : Finset (Fin n)} (h : hosted F T ℓ0 Be v = some Y) :
    (canon F T ℓ0 Be).S v = Y := by rw [canon_S, h]; rfl

lemma canon_S_of_none {v : Fin n} (h : hosted F T ℓ0 Be v = none) :
    (canon F T ℓ0 Be).S v = {v} := by rw [canon_S, h]; rfl

lemma canon_act_iff {v : Fin n} :
    (canon F T ℓ0 Be).act v = true ↔ ∃ Y, hosted F T ℓ0 Be v = some Y := by
  rw [canon_act]; cases hosted F T ℓ0 Be v <;> simp

section
variable (hh : H0 F T) (h0 : 1 ≤ ℓ0)
include hh

lemma self_mem_S (v : Fin n) : v ∈ (canon F T ℓ0 Be).S v := by
  cases h : hosted F T ℓ0 Be v with
  | none => rw [canon_S_of_none h]; exact Finset.mem_singleton_self v
  | some Y => rw [canon_S_of_some h]; exact lc_mem F T ((hosted_some hh).mp h).2

lemma S_sub_Q (v : Fin n) : (canon F T ℓ0 Be).S v ⊆ pieceOf F T Be v := by
  cases h : hosted F T ℓ0 Be v with
  | none => rw [canon_S_of_none h]; exact Finset.singleton_subset_iff.mpr (pieceOf_spec hh Be v).2
  | some Y =>
    rw [canon_S_of_some h]
    obtain ⟨⟨d, hd, _, _⟩, _⟩ := (hosted_some hh).mp h; exact dec_sub hd

lemma S_inj {v w : Fin n} (he : (canon F T ℓ0 Be).S v = (canon F T ℓ0 Be).S w) : v = w := by
  cases h : hosted F T ℓ0 Be v with
  | none =>
    cases h' : hosted F T ℓ0 Be w with
    | none => rw [canon_S_of_none h, canon_S_of_none h'] at he; exact Finset.singleton_inj.mp he
    | some Y' =>
      rw [canon_S_of_none h, canon_S_of_some h'] at he
      have := hosted_card hh h'; rw [← he] at this; simp at this
  | some Y =>
    cases h' : hosted F T ℓ0 Be w with
    | none =>
      rw [canon_S_of_some h, canon_S_of_none h'] at he
      have := hosted_card hh h; rw [he] at this; simp at this
    | some Y' =>
      rw [canon_S_of_some h, canon_S_of_some h'] at he
      have h1 := ((hosted_some hh).mp h).2
      have h2 := ((hosted_some hh).mp h').2
      rw [he] at h1; exact lc_unique F T h1 h2

/-- A host has its piece as `S_v`. -/
lemma S_host {v : Fin n} (hv : ∃ P, IsHost F T Be P v) :
    (canon F T ℓ0 Be).S v = pieceOf F T Be v := by
  obtain ⟨P, hP, hl⟩ := hv
  have hPQ : pieceOf F T Be v = P := pieceOf_eq hh hP (lc_mem F T hl)
  by_cases h2 : 2 ≤ P.card
  · have : hosted F T ℓ0 Be v = some P :=
      (hosted_some hh).mpr ⟨by rw [hPQ]; exact ⟨0, DecNode.root, h2, dvd_zero _⟩, hl⟩
    rw [canon_S_of_some this, hPQ]
  · have hP1 : P = {v} := by
      have := (lc_mem F T hl)
      exact Finset.eq_singleton_iff_unique_mem.mpr ⟨this, fun x hx =>
        Finset.card_le_one.mp (by omega) x hx v this⟩
    have : hosted F T ℓ0 Be v = none := by
      cases h : hosted F T ℓ0 Be v with
      | none => rfl
      | some Y =>
        exfalso
        obtain ⟨⟨d, hd, h2', _⟩, _⟩ := (hosted_some hh).mp h
        have := Finset.card_le_card (dec_sub hd); rw [hPQ, hP1] at this; simp at this; omega
    rw [canon_S_of_none this, hPQ, hP1]

/-- A non-host has a kept node below the root as `S_v`. -/
lemma S_nonhost {v : Fin n} (hv : ¬ ∃ P, IsHost F T Be P v) :
    Kept F T ℓ0 (pieceOf F T Be v) ((canon F T ℓ0 Be).S v) ∧
      ∃ d, 1 ≤ d ∧ DecNode F T (pieceOf F T Be v) ((canon F T ℓ0 Be).S v) d := by
  have hQ := (pieceOf_spec hh Be v).1
  cases h : hosted F T ℓ0 Be v with
  | none =>
    rw [canon_S_of_none h]
    obtain ⟨d, hd⟩ := dec_leaf hh (Q_sub hh v) (pieceOf_spec hh Be v).2
    refine ⟨Or.inr ⟨d, hd, by simp⟩, d, ?_, hd⟩
    rcases Nat.eq_zero_or_pos d with rfl | hp
    · exfalso
      have he := dec_zero hd
      rw [← he] at hQ
      exact hv ⟨_, hQ, lc_singleton F T v⟩
    · exact hp
  | some Y =>
    rw [canon_S_of_some h]
    obtain ⟨⟨d, hd, h2, hdv⟩, hl⟩ := (hosted_some hh).mp h
    refine ⟨Or.inl ⟨d, hd, h2, hdv⟩, d, ?_, hd⟩
    rcases Nat.eq_zero_or_pos d with rfl | hp
    · exfalso; rw [dec_zero hd] at hl; exact hv ⟨_, hQ, hl⟩
    · exact hp

lemma parentOf_spec {v : Fin n} (hv : ¬ ∃ P, IsHost F T Be P v) :
    KeptInt F T ℓ0 (pieceOf F T Be v) (parentOf F T ℓ0 Be v) ∧
      KeptParent F T ℓ0 (pieceOf F T Be v) ((canon F T ℓ0 Be).S v) (parentOf F T ℓ0 Be v) := by
  obtain ⟨_, d, hd1, hd⟩ := S_nonhost hh hv (ℓ0 := ℓ0)
  obtain ⟨Z, hZ, hpar⟩ := exists_keptParent (ℓ0 := ℓ0) hh (Q_sub hh v) hd hd1
  have hex : ∃ Y', KeptParent F T ℓ0 (pieceOf F T Be v) ((canon F T ℓ0 Be).S v) Y' := ⟨Z, hpar⟩
  have hdef : parentOf F T ℓ0 Be v = hex.choose := by
    unfold parentOf; exact dif_pos hex
  rw [hdef]
  have := hex.choose_spec
  rw [keptParent_unique hh (Q_sub hh v) this hpar]
  exact ⟨hZ, hpar⟩

lemma lcOr_spec {S : Finset (Fin n)} (hS : IsSubtree T S) (v : Fin n) : IsLC F T S (lcOr F T S v) := by
  have hex := lc_exists F T hh hS
  unfold lcOr; rw [dif_pos hex]; exact hex.choose_spec

omit hh in
/-- The pointer of a non-host. -/
lemma ptr_nonhost {v : Fin n} (hv : ¬ ∃ P, IsHost F T Be P v) :
    (canon F T ℓ0 Be).ptr v = some (lcOr F T (parentOf F T ℓ0 Be v) v,
      Nat.log 2 (F.massOf (parentOf F T ℓ0 Be v))) := by
  show (if ∃ P, IsHost F T Be P v then none else _) = _
  rw [if_neg hv]

omit hh in
lemma ptr_host {v : Fin n} (hv : ∃ P, IsHost F T Be P v) : (canon F T ℓ0 Be).ptr v = none := by
  show (if ∃ P, IsHost F T Be P v then none else _) = _
  rw [if_pos hv]

/-- The target of the pointer of a non-host hosts the kept parent. -/
lemma hosted_parent {v : Fin n} (hv : ¬ ∃ P, IsHost F T Be P v) :
    hosted F T ℓ0 Be (lcOr F T (parentOf F T ℓ0 Be v) v) = some (parentOf F T ℓ0 Be v) := by
  obtain ⟨hK, -⟩ := parentOf_spec hh hv (ℓ0 := ℓ0)
  obtain ⟨d, hd, h2, hdv⟩ := hK
  have hl := lcOr_spec hh (dec_subtree (Q_sub hh v) hd) v
  have hpQ : pieceOf F T Be (lcOr F T (parentOf F T ℓ0 Be v) v) = pieceOf F T Be v :=
    pieceOf_eq hh (pieceOf_spec hh Be v).1 (dec_sub hd (lc_mem F T hl))
  exact (hosted_some hh).mpr ⟨by rw [hpQ]; exact ⟨d, hd, h2, hdv⟩, hl⟩

end


section
variable (hh : H0 F T)
include hh

lemma S_mem_fr (h0 : 1 ≤ ℓ0) {v : Fin n} (hv : ¬ ∃ P, IsHost F T Be P v) :
    (canon F T ℓ0 Be).S v ∈ Fr F T ℓ0 (parentOf F T ℓ0 Be v) := by
  obtain ⟨hK, hpar⟩ := parentOf_spec hh hv (ℓ0 := ℓ0)
  have := kept_children hh h0 (Q_sub hh v) hK
  have hmem : (canon F T ℓ0 Be).S v ∈ {Y' | Kept F T ℓ0 (pieceOf F T Be v) Y' ∧
      KeptParent F T ℓ0 (pieceOf F T Be v) Y' (parentOf F T ℓ0 Be v)} :=
    ⟨(S_nonhost hh hv).1, hpar⟩
  rw [this] at hmem; exact hmem

lemma ptr_target_ne {v : Fin n} (hv : ¬ ∃ P, IsHost F T Be P v) :
    lcOr F T (parentOf F T ℓ0 Be v) v ≠ v := by
  intro he
  have h1 := hosted_parent hh hv (ℓ0 := ℓ0)
  rw [he] at h1
  have hS := canon_S_of_some h1
  obtain ⟨-, d, hd, hd1, hZ, -⟩ := parentOf_spec hh hv (ℓ0 := ℓ0)
  rw [hS] at hd
  have := dec_depth_unique hh (Q_sub hh v) hd hZ
  have hle : ℓ0 * ((d - 1) / ℓ0) ≤ d - 1 := Nat.mul_div_le (d - 1) ℓ0
  omega

omit hh in
lemma piece_mass_le {Q : Finset (Fin n)} (hQ : IsPiece F T Be Q) (h2 : 2 ≤ Q.card) :
    F.massOf Q ≤ Be := by
  rcases hQ with hQ | ⟨S, c, _, _, _, rfl⟩
  · exact hQ.2
  · simp at h2

lemma parent_mass {v : Fin n} (hv : ¬ ∃ P, IsHost F T Be P v) :
    2 ≤ F.massOf (parentOf F T ℓ0 Be v) ∧ F.massOf (parentOf F T ℓ0 Be v) ≤ Be ∧
      2 ≤ (parentOf F T ℓ0 Be v).card := by
  obtain ⟨⟨d, hd, h2, _⟩, -⟩ := parentOf_spec hh hv (ℓ0 := ℓ0)
  refine ⟨h2.trans (massOf_ge_card hh _), ?_, h2⟩
  have hsub := dec_sub hd
  exact (massOf_mono F hsub).trans (piece_mass_le (pieceOf_spec hh Be v).1
    (h2.trans (Finset.card_le_card hsub)))

lemma R_iff {v w : Fin n} {Y : Finset (Fin n)} (h : hosted F T ℓ0 Be v = some Y) :
    w ∈ (canon F T ℓ0 Be).R v ↔ (¬ ∃ P, IsHost F T Be P w) ∧ parentOf F T ℓ0 Be w = Y := by
  unfold AsmData.R
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk⟩
    by_cases hw : ∃ P, IsHost F T Be P w
    · rw [ptr_host hw] at hk; cases hk
    · rw [ptr_nonhost hw] at hk
      simp only [Option.some.injEq, Prod.mk.injEq] at hk
      have h1 := hosted_parent hh hw (ℓ0 := ℓ0)
      rw [hk.1, h] at h1
      exact ⟨hw, (Option.some.inj h1).symm⟩
  · rintro ⟨hw, hp⟩
    refine ⟨Nat.log 2 (F.massOf (parentOf F T ℓ0 Be w)), ?_⟩
    rw [ptr_nonhost hw]
    obtain ⟨⟨d, hd, _, _⟩, hl⟩ := (hosted_some hh).mp h
    have hl' := lcOr_spec hh (dec_subtree (Q_sub hh v) hd) w (F := F)
    rw [hp, lc_unique F T hl' hl]

omit hh in
lemma ms_aux {ℓ0 m m'' : ℕ} (h0 : 1 ≤ ℓ0) (h1 : ℓ0 * m ≤ ℓ0 * m'') (h2 : ℓ0 * m'' < ℓ0 * m + ℓ0) :
    m'' = m := by
  have a := Nat.le_of_mul_le_mul_left h1 (by omega)
  have b : ℓ0 * m'' < ℓ0 * (m + 1) := by rw [mul_add, mul_one]; exact h2
  have b' := Nat.lt_of_mul_lt_mul_left b
  omega

/-- The frontier of the node hosted by `v`: `{v}` and the sets `S_w`, `w ∈ R_v`. -/
lemma fr_iff (h0 : 1 ≤ ℓ0) {v : Fin n} {Y : Finset (Fin n)} (h : hosted F T ℓ0 Be v = some Y)
    {Y' : Finset (Fin n)} :
    Y' ∈ Fr F T ℓ0 Y ↔ Y' = {v} ∨ ∃ w ∈ (canon F T ℓ0 Be).R v, (canon F T ℓ0 Be).S w = Y' := by
  obtain ⟨hK, hl⟩ := (hosted_some hh).mp h
  have hKc := hK
  obtain ⟨d, hd, h2, ⟨m, hm⟩⟩ := hK
  subst hm
  have hQs := Q_sub hh v (F := F) (T := T) (Be := Be)
  constructor
  · intro hF
    by_cases hv1 : Y' = {v}
    · exact Or.inl hv1
    right
    have hmem : Y' ∈ {Y' | Kept F T ℓ0 (pieceOf F T Be v) Y' ∧
        KeptParent F T ℓ0 (pieceOf F T Be v) Y' Y} := by
      rw [kept_children hh h0 hQs hKc]; exact hF
    obtain ⟨hK', hpar⟩ := hmem
    obtain ⟨d', hd', hd1, hY, hsub⟩ := hpar
    have hdd := dec_depth_unique hh hQs hd hY
    obtain ⟨e, he1, he2, rfl⟩ := depth_split h0 hd1 hdd
    have hY's := dec_subtree hQs hd'
    have hparY : KeptParent F T ℓ0 (pieceOf F T Be v) Y' Y := ⟨_, hd', hd1, hY, hsub⟩
    by_cases h2' : 2 ≤ Y'.card
    · obtain ⟨c, hc⟩ := lc_exists F T hh hY's
      have hcQ : pieceOf F T Be c = pieceOf F T Be v :=
        pieceOf_eq hh (pieceOf_spec hh Be v).1 (dec_sub hd' (lc_mem F T hc))
      have hKY' : KeptInt F T ℓ0 (pieceOf F T Be v) Y' := by
        rcases hK' with hK' | ⟨_, _, h1⟩
        · exact hK'
        · omega
      have hhc : hosted F T ℓ0 Be c = some Y' := (hosted_some hh).mpr ⟨by rw [hcQ]; exact hKY', hc⟩
      have hcn : ¬ ∃ P, IsHost F T Be P c := by
        rintro ⟨P, hP, hlP⟩
        have hPQ : P = pieceOf F T Be v := by rw [← hcQ]; exact (pieceOf_eq hh hP (lc_mem F T hlP)).symm
        rw [hPQ] at hlP
        have := root_lc_only hlP hd' hd1 (lc_mem F T hc) hQs
        rw [this] at h2'; simp at h2'
      refine ⟨c, (R_iff hh h).mpr ⟨hcn, ?_⟩, canon_S_of_some hhc⟩
      obtain ⟨-, hp⟩ := parentOf_spec hh hcn (ℓ0 := ℓ0)
      rw [canon_S_of_some hhc, hcQ] at hp
      exact keptParent_unique hh hQs hp hparY
    · obtain ⟨w, rfl⟩ : ∃ w, Y' = {w} := by
        have := (dec_nonempty hQs hd').card_pos
        exact Finset.card_eq_one.mp (by omega)
      have hwQ : pieceOf F T Be w = pieceOf F T Be v :=
        pieceOf_eq hh (pieceOf_spec hh Be v).1 (dec_sub hd' (Finset.mem_singleton_self w))
      have hnone : hosted F T ℓ0 Be w = none := by
        cases hw : hosted F T ℓ0 Be w with
        | none => rfl
        | some Y'' =>
          exfalso
          obtain ⟨⟨d'', hd'', h2'', ⟨m'', rfl⟩⟩, hl''⟩ := (hosted_some hh).mp hw
          rw [hwQ] at hd''
          have hleaf := DecNode.leaf hd'' h2'' hl''
          have hdep := dec_depth_unique hh hQs hleaf hd'
          have hmm := ms_aux (m := m) (m'' := m'') h0 (by omega) (by omega)
          subst hmm
          have hYY := dec_same_depth hh hd'' hd ⟨w, Finset.mem_inter.mpr
            ⟨lc_mem F T hl'', hsub (Finset.mem_singleton_self w)⟩⟩
          rw [hYY] at hl''
          exact hv1 (by rw [lc_unique F T hl'' hl])
      have hwn : ¬ ∃ P, IsHost F T Be P w := by
        rintro ⟨P, hP, hlP⟩
        have hPQ : P = pieceOf F T Be v := by rw [← hwQ]; exact (pieceOf_eq hh hP (lc_mem F T hlP)).symm
        rw [hPQ] at hlP
        have hQ2 : 2 ≤ (pieceOf F T Be v).card := h2.trans (Finset.card_le_card (dec_sub hd))
        have hleaf := DecNode.leaf DecNode.root hQ2 hlP
        have := dec_depth_unique hh hQs hleaf hd'
        have hm0 : m = 0 := by
          rcases Nat.eq_zero_or_pos m with h | h
          · exact h
          · have := Nat.le_mul_of_pos_right ℓ0 h; omega
        subst hm0
        rw [mul_zero] at hd
        rw [dec_zero hd] at hl
        exact hv1 (by rw [lc_unique F T hlP hl])
      refine ⟨w, (R_iff hh h).mpr ⟨hwn, ?_⟩, canon_S_of_none hnone⟩
      obtain ⟨-, hp⟩ := parentOf_spec hh hwn (ℓ0 := ℓ0)
      rw [canon_S_of_none hnone, hwQ] at hp
      exact keptParent_unique hh hQs hp hparY
  · rintro (rfl | ⟨w, hw, rfl⟩)
    · exact lc_mem_fr h0 h2 hl
    · obtain ⟨hwn, hp⟩ := (R_iff hh h).mp hw
      have := S_mem_fr hh h0 hwn (Be := Be)
      rw [hp] at this; exact this

end

end PaperII.Batch6.AsmCanon
