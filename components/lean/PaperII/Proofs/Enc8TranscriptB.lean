/-
Paper II, Appendix A, Part G, `enc:transcript`: the count of valid transcripts of `P_𝔭` is `z_𝔭`.
-/
import PaperII.Proofs.Enc8TranscriptA

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false

namespace PaperII.Batch8.G.Enc8Transcript

open PaperII.Batch8.G Finset Enc8CheckProg

variable {K : KeyData} {P : GParams} {b : ExtBranch K} {r : ORec K P} {p : Fin K.n × Fin K.n}

variable (K P b r p) in
/-- The facts about one node of a program that its transcripts use. -/
def NodeOK : StepInfo → Prop
  | .read _ _ _ => True
  | .cmp o1 o2 _ => o1.desc.width P K = o2.desc.width P K
  | .search o hm i _ => ∃ w cx cs, SOK K P b r p o hm i w cx cs ∧ ∀ next : SrchRes → Prog,
      run b r p (.search o hm i next) =
        run b r p (next (searchWords (natBits w cx) (cs.map (natBits w))))

lemma phi_of_bnd (hI : InDom b r) {Q : StepInfo → Prop} {C : Prog} {n : ℕ} {Pr : Prog}
    (h : Enc8CheckProg.Bnd Q C n Pr) (hQ : ∀ st, Q st → NodeOK K P b r p st)
    (hC : Phi K P b r p C) : Phi K P b r p Pr := by
  induction h with
  | out bit => exact phi_out bit
  | cont => exact hC
  | read _ _ ih => exact phi_read hI (fun v _ => ih v)
  | @cmp n o1 o2 next hq _ ih =>
    exact phi_cmp (hQ _ (hq .eq)) (fun x y _ _ => ih _)
  | @search n o hm i next hq _ ih =>
    obtain ⟨w, cx, cs, S, hrun⟩ := hQ _ (hq (.gap 0))
    exact S.phi (hrun next) (ih _)

/-- The shape facts of the nodes of level `i`. -/
def QW (i : ℕ) : StepInfo → Prop
  | .read _ _ _ => True
  | .cmp o1 o2 _ => o1.desc.width P K = o2.desc.width P K
  | .search o hm j _ => o = ⟨some (.hd, i), .self i⟩ ∧ hm = (.tl, i) ∧ j = i

set_option maxHeartbeats 2000000 in
lemma bnd_levelW (i : ℕ) (C : Prog) : Enc8CheckProg.Bnd (QW (P := P) (K := K) i) C 10 (levelProg i C) := by
  dsimp only [levelProg]
  repeat (first
    | exact Enc8CheckProg.Bnd.out _
    | exact Enc8CheckProg.Bnd.cont
    | (refine Enc8CheckProg.Bnd.read (fun _ => ?_) (fun _ => ?_))
    | (refine Enc8CheckProg.Bnd.cmp (fun _ => ?_) (fun _ => ?_))
    | (refine Enc8CheckProg.Bnd.search (fun _ => ?_) (fun _ => ?_))
    | (refine Enc8CheckProg.bnd_opt (fun _ => ?_) (fun _ => ?_))
    | (refine Enc8CheckProg.bnd_ite ?_ ?_)
    | exact trivial
    | (exact ⟨rfl, rfl, rfl⟩)
    | (exact rfl)
    | (dsimp only))

lemma sorted_cols {i : ℕ} {u : Fin K.n} {L : Finset (Fin K.n)}
    (hL : L ⊆ ball P b (16 * 4 ^ i) u) :
    ((sortedEntries (P := P) b i L).map (col P b i)).Pairwise (· < ·) := by
  have hsort := List.pairwise_mergeSort
    (le := fun x y : Fin K.n => decide (ordT P b i x ≤ ordT P b i y))
    (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
    (fun a b => by simp; omega) L.toList
  have hnd : (sortedEntries (P := P) b i L).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList L)
  rw [List.pairwise_map]
  have hmem : ∀ x ∈ sortedEntries (P := P) b i L, x ∈ ball P b (16 * 4 ^ i) u :=
    fun x hx => hL (mem_sortedEntries.1 hx)
  have h2 : (sortedEntries (P := P) b i L).Pairwise
      (fun x y => decide (ordT P b i x ≤ ordT P b i y) = true ∧ x ≠ y) := hsort.and hnd
  refine h2.imp_of_mem (fun {x y} hx hy hxy => ?_)
  obtain ⟨hle, hne⟩ := hxy
  have hle' : ordT P b i x ≤ ordT P b i y := by simpa using hle
  have hne' : ordT P b i x ≠ ordT P b i y := by
    intro e; apply hne
    unfold ordT at e
    have hx2 := x.2; have hy2 := y.2
    have := lex_eq (n := K.n) hx2 hy2 e
    exact Fin.ext this.2
  exact (Enc8Locality.col_order b i u x (hmem x hx) y (hmem y hy)).2 (lt_of_le_of_ne hle' hne')

lemma nodeOK_level (hP : P.Pos) (hb : b ∈ extBranches K P) (hI : InDom b r) {i : ℕ} (hi : i < P.h)
    {u v : Fin K.n} (hu : homeTask r p (.tl, i) = some u) (hv : homeTask r p (.hd, i) = some v) :
    ∀ st, QW (P := P) (K := K) i st → NodeOK K P b r p st
  | .read _ _ _, _ => trivial
  | .cmp _ _ _, h => h
  | .search o hm j c, h => by
    obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨-, -, -, eL⟩ := evalS_at (r := r) (p := p) hu hi
    obtain ⟨-, -, -, -, eE, -⟩ := evalOp_at (b := b) (r := r) (p := p) hu hi
    obtain ⟨eS, -⟩ := evalOp_at (b := b) (r := r) (p := p) hv hi
    set E := sortedEntries (P := P) b j (r ⟨j, hi⟩ u).lst
    have hlstB : (r ⟨j, hi⟩ u).lst ⊆ ball P b (16 * 4 ^ j) u := fun x hx =>
      mem_ball_mono ((hI ⟨j, hi⟩ u).2.1 hx)
        (by (try simp only [Fin.val_mk]); have := Nat.one_le_pow j 4 (by norm_num); omega)
    have hlen : (E.map (col P b j)).length = (r ⟨j, hi⟩ u).lst.card := by
      simp [E, sortedEntries, List.length_mergeSort]
    refine ⟨wcol P j, col P b j v, E.map (col P b j), ⟨rfl, eS, col_lt_pow hP hb j v, ?_,
      sorted_cols hlstB, ?_, ?_, ?_⟩, ?_⟩
    · intro c hc
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc
      exact col_lt_pow hP hb j x
    · intro k
      rw [entryOp, eE k, List.getElem?_map, Option.map_map]
      rfl
    · rw [eL, hlen]
    · rw [hlen]; exact (hI ⟨j, hi⟩ u).2.2.1
    · intro next
      simp only [run, eS, hu, hi, Option.bind_some, dite_true, List.map_map]
      rfl

lemma phi_read_none {hm : Side × ℕ} {d : SDesc} {next : ℕ → Prog} (h : evalS r p hm d = none) :
    Phi K P b r p (.read hm d next) := by
  refine ⟨fun t t' h1 _ => ?_, fun t h1 => ?_, fun h1 => ?_⟩
  · obtain ⟨v, -, -, -, he, -⟩ := valid_read_iff.1 h1; rw [h] at he; cases he
  · obtain ⟨v, -, -, -, he, -⟩ := valid_read_iff.1 h1; rw [h] at he; cases he
  · simp [run, h] at h1

lemma phi_level (hP : P.Pos) (hb : b ∈ extBranches K P) (hI : InDom b r) {i : ℕ} (hi : i < P.h)
    {C : Prog} (hC : Phi K P b r p C) : Phi K P b r p (levelProg i C) := by
  cases hu : homeTask r p (.tl, i) with
  | none =>
    exact phi_read_none (by simp [evalS, hu])
  | some u =>
    cases hv : homeTask r p (.hd, i) with
    | none =>
      exact phi_read hI (fun _ _ => phi_read_none (by simp [evalS, hv]))
    | some v =>
      exact phi_of_bnd hI (bnd_levelW i C) (nodeOK_level hP hb hI hi hu hv) hC

lemma phi_last (hI : InDom b r) : Phi K P b r p (lastProg P.h) :=
  phi_of_bnd (Q := QH P) hI (bnd_last (.out true)) (by rintro st ⟨c, rfl⟩; simp [NodeOK, Desc.width])
    (phi_out true)

lemma phi_progFrom (hP : P.Pos) (hb : b ∈ extBranches K P) (hI : InDom b r) :
    ∀ (k i : ℕ), i + k = P.h → Phi K P b r p (progFrom P.h i k)
  | 0, i, hik => by
    simp only [Nat.add_zero] at hik; subst hik
    exact phi_last hI
  | k + 1, i, hik => phi_level hP hb hI (by omega) (phi_progFrom hP hb hI k (i + 1) (by omega))

theorem count_eq (hK : K.Good) (hP : P.Pos) (hb : b ∈ extBranches K P) (hp : p ∈ G0 P b)
    (hr : r ∈ recs (P := P) b) :
    {t : List TItem | ∃ obs bits, replay P K (checkProg P) t = some (obs, bits) ∧
      LocCons b r p obs ∧ PrefixOK b r p obs}.encard = (zbit b r p : ℕ∞) := by
  have hI : InDom b r := by
    simp only [recs, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact hr.1
  have hPhi : Phi K P b r p (checkProg P) := phi_progFrom hP hb hI P.h 0 (by omega)
  have hrun := run_checkProg hK hP hb hp hr
  change {t | Valid K P b r p (checkProg P) t}.encard = _
  unfold zbit
  split_ifs with hz
  · have h1 : run b r p (checkProg P) = some true := by rw [hrun, zbit, if_pos hz]; rfl
    obtain ⟨t, ht⟩ := hPhi.2.2 h1
    have : {t | Valid K P b r p (checkProg P) t} = {t} := by
      ext t'
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      exact ⟨fun h => hPhi.1 _ _ h ht, fun e => e ▸ ht⟩
    rw [this, Set.encard_singleton]; rfl
  · have : {t | Valid K P b r p (checkProg P) t} = ∅ := by
      ext t'
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      have := hPhi.2.1 _ h
      rw [hrun, zbit, if_neg hz] at this
      simp at this
    rw [this, Set.encard_empty]; rfl

end PaperII.Batch8.G.Enc8Transcript

#print axioms PaperII.Batch8.G.Enc8Transcript.count_eq
