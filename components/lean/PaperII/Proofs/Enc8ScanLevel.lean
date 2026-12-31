/-
Paper II, Appendix A, Part G, `enc:def-scan`: a declarative description of the scan of one level
(`G.scanLevel`): after the scan, the slots at every visited task `u` are those of its visit, with
the claimed set `Cl` at the visit equal to the set of tasks owned by tasks of larger key (S1).
-/
import PaperII.Spec.Batch8a

namespace PaperII.Batch8

namespace G

namespace Enc8Scan

open Finset

open Classical

variable {K : KeyData}

section Defs

variable (κ : Fin K.n → ℤ)

/-- The tasks owned (under `own`) by a task of key larger than that of `u`. -/
def ClK (own : Fin K.n → Option (Fin K.n)) (u : Fin K.n) : Finset (Fin K.n) :=
  univ.filter fun v => ∃ x, own v = some x ∧ κ u < κ x

/-- The owners of the tasks of `S`. -/
def ownersOf (own : Fin K.n → Option (Fin K.n)) (S : Finset (Fin K.n)) : Finset (Fin K.n) :=
  S.biUnion fun v => (own v).toFinset

variable (G : Finset (Fin K.n × Fin K.n)) (t : ℕ) (ord : Fin K.n → ℕ)

/-- The slots of `u` in the state `o` are those of the visit of `u`, with `Cl = ClK o.own u`. -/
structure VisitSpec (o : ScanSt K.n) (u : Fin K.n) : Prop where
  sel : o.sel u = decide (t < (outOf G u \ ClK κ o.own u).card)
  own : t < (outOf G u \ ClK κ o.own u).card → ∀ v ∈ outOf G u \ ClK κ o.own u, o.own v = some u
  lst : o.lst u = if t < (outOf G u \ ClK κ o.own u).card then ∅ else outOf G u \ ClK κ o.own u
  thr : o.thr u = if t < (outOf G u \ ClK κ o.own u).card then none else
    (ownersOf o.own (outOf G u ∩ ClK κ o.own u)).toList.argmin κ
  wit : o.wit u = if t < (outOf G u \ ClK κ o.own u).card then none else
    match (ownersOf o.own (outOf G u ∩ ClK κ o.own u)).toList.argmin κ with
    | some x => ((outOf G u ∩ ClK κ o.own u).filter fun v => o.own v = some x).toList.argmin ord
    | none => none

/-- The invariant of the scan after the visits of the tasks of `D`. -/
structure Inv (st : ScanSt K.n) (D : Finset (Fin K.n)) : Prop where
  out : ∀ u ∉ D, st.sel u = false ∧ st.lst u = ∅ ∧ st.thr u = none ∧ st.wit u = none
  cl : ∀ v, v ∈ st.Cl ↔ (st.own v).isSome
  own : ∀ v x, st.own v = some x → x ∈ D ∧ st.sel x = true ∧ v ∈ outOf G x ∧ v ∉ ClK κ st.own x
  spec : ∀ u ∈ D, VisitSpec κ G t ord st u

end Defs

variable {κ : Fin K.n → ℤ} {G : Finset (Fin K.n × Fin K.n)} {t : ℕ} {ord : Fin K.n → ℕ}

lemma inv_empty : Inv κ G t ord (ScanSt.empty K.n) ∅ where
  out u _ := ⟨rfl, rfl, rfl, rfl⟩
  cl v := by simp [ScanSt.empty]
  own v x h := by simp [ScanSt.empty] at h
  spec u h := by simp at h

/-- The visit of `u`, unfolded. -/
lemma visit_eq (st : ScanSt K.n) (u : Fin K.n) :
    scanVisit G t κ ord st u =
      if t < (outOf G u \ st.Cl).card then
        { st with Cl := st.Cl ∪ (outOf G u \ st.Cl), sel := Function.update st.sel u true,
                  own := fun v => if v ∈ outOf G u \ st.Cl then some u else st.own v }
      else
        { st with lst := Function.update st.lst u (outOf G u \ st.Cl),
                  thr := Function.update st.thr u
                    ((ownersOf st.own (outOf G u ∩ st.Cl)).toList.argmin κ),
                  wit := Function.update st.wit u
                    (match (ownersOf st.own (outOf G u ∩ st.Cl)).toList.argmin κ with
                      | some x => ((outOf G u ∩ st.Cl).filter fun v => st.own v = some x).toList.argmin ord
                      | none => none) } := by
  unfold scanVisit ownersOf
  rfl

/-- The claimed set changes only by owners of key `κ u`: `ClK` at tasks of key at least `κ u`
does not see them. -/
lemma clK_congr {own own' : Fin K.n → Option (Fin K.n)} {u x : Fin K.n} (hx : ¬ κ x < κ u)
    (h : ∀ v, own' v ≠ own v → own v = none ∧ own' v = some u) : ClK κ own' x = ClK κ own x := by
  ext v
  simp only [ClK, mem_filter, mem_univ, true_and]
  by_cases hv : own' v = own v
  · rw [hv]
  · obtain ⟨h1, h2⟩ := h v hv
    rw [h1, h2]
    simp only [Option.some.injEq, exists_eq_left', reduceCtorEq, false_and, exists_false,
      iff_false]
    exact hx

lemma visit_step {st : ScanSt K.n} {D : Finset (Fin K.n)} {u : Fin K.n}
    (hI : Inv κ G t ord st D) (hu : u ∉ D) (hk : ∀ x ∈ D, κ u < κ x) :
    Inv κ G t ord (scanVisit G t κ ord st u) (insert u D) := by
  -- the claimed set at the visit is `ClK κ st.own u`
  have hCl : st.Cl = ClK κ st.own u := by
    ext v
    rw [hI.cl v]
    simp only [ClK, mem_filter, mem_univ, true_and]
    constructor
    · intro h
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
      exact ⟨x, hx, hk x (hI.own v x hx).1⟩
    · rintro ⟨x, hx, -⟩; rw [hx]; rfl
  have hout := hI.out u hu
  rw [visit_eq]
  split_ifs with hsel
  · -- `u` is selected
    set new := outOf G u \ st.Cl with hnew
    set own' : Fin K.n → Option (Fin K.n) := fun v => if v ∈ new then some u else st.own v
      with hown'
    have hnewnone : ∀ v ∈ new, st.own v = none := by
      intro v hv
      rw [hnew, mem_sdiff, hI.cl v] at hv
      simpa using hv.2
    have hdiff : ∀ v, own' v ≠ st.own v → st.own v = none ∧ own' v = some u := by
      intro v hv
      simp only [hown'] at hv ⊢
      split_ifs at hv ⊢ with h
      · exact ⟨hnewnone v h, rfl⟩
      · exact absurd rfl hv
    have hClx : ∀ x, ¬ κ x < κ u → ClK κ own' x = ClK κ st.own x := fun x hx => clK_congr hx hdiff
    have hsame : ∀ v, (st.own v).isSome → own' v = st.own v := by
      intro v hv
      by_contra hc
      have := (hdiff v hc).1
      rw [this] at hv; simp at hv
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w hw
      simp only [mem_insert, not_or] at hw
      have := hI.out w hw.2
      simp only [Function.update_of_ne hw.1]
      exact this
    · intro v
      simp only [mem_union, hI.cl v, hown']
      split_ifs with h
      · simp [h]
      · simp [h]
    · intro v x hx
      simp only [hown'] at hx
      split_ifs at hx with h
      · cases hx
        refine ⟨mem_insert_self _ _, by simp, (mem_sdiff.1 h).1, ?_⟩
        rw [hClx u (lt_irrefl _), ← hCl]
        exact (mem_sdiff.1 h).2
      · obtain ⟨h1, h2, h3, h4⟩ := hI.own v x hx
        have hxu : x ≠ u := fun e => hu (e ▸ h1)
        refine ⟨mem_insert_of_mem h1, by simp [Function.update_of_ne hxu, h2], h3, ?_⟩
        rw [hClx x (not_lt.2 (hk x h1).le)]
        exact h4
    · intro w hw
      rcases mem_insert.1 hw with rfl | hw
      · have hC : ClK κ own' w = st.Cl := by rw [hClx w (lt_irrefl _), hCl]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hC, ← hnew]
        · simp [hsel]
        · intro _ v hv; simp [hown', hv]
        · simp [hsel, hout.2.1]
        · simp [hsel, hout.2.2.1]
        · simp [hsel, hout.2.2.2]
      · have hS := hI.spec w hw
        have hwu : w ≠ u := fun e => hu (e ▸ hw)
        have hC : ClK κ own' w = ClK κ st.own w := hClx w (not_lt.2 (hk w hw).le)
        have hown_sk : ∀ v ∈ outOf G w ∩ ClK κ st.own w, own' v = st.own v := by
          intro v hv
          apply hsame
          have := (mem_inter.1 hv).2
          simp only [ClK, mem_filter, mem_univ, true_and] at this
          obtain ⟨y, hy, -⟩ := this
          rw [hy]; rfl
        have hown_o : ownersOf own' (outOf G w ∩ ClK κ st.own w) =
            ownersOf st.own (outOf G w ∩ ClK κ st.own w) := by
          unfold ownersOf
          exact biUnion_congr rfl fun v hv => by rw [hown_sk v hv]
        have hfil : ∀ x, ((outOf G w ∩ ClK κ st.own w).filter fun v => own' v = some x) =
            ((outOf G w ∩ ClK κ st.own w).filter fun v => st.own v = some x) := by
          intro x
          exact filter_congr fun v hv => by rw [hown_sk v hv]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hC, hown_o, hfil]
        · simp only [Function.update_of_ne hwu]; exact hS.sel
        · intro h v hv
          have := hS.own h v hv
          rw [hsame v (by rw [this]; rfl), this]
        · exact hS.lst
        · exact hS.thr
        · exact hS.wit
  · -- `u` is not selected
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro w hw
      simp only [mem_insert, not_or] at hw
      have := hI.out w hw.2
      simp only [Function.update_of_ne hw.1]
      exact this
    · exact hI.cl
    · intro v x hx
      obtain ⟨h1, h2, h3, h4⟩ := hI.own v x hx
      exact ⟨mem_insert_of_mem h1, h2, h3, h4⟩
    · intro w hw
      rcases mem_insert.1 hw with rfl | hw
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [← hCl]
        · simp [hsel, hout.1]
        · intro h; exact absurd h hsel
        · simp [hsel]
        · simp [hsel]
        · simp [hsel]
      · have hS := hI.spec w hw
        have hwu : w ≠ u := fun e => hu (e ▸ hw)
        refine ⟨hS.sel, hS.own, ?_, ?_, ?_⟩
        · simp only [Function.update_of_ne hwu]; exact hS.lst
        · simp only [Function.update_of_ne hwu]; exact hS.thr
        · simp only [Function.update_of_ne hwu]; exact hS.wit

lemma foldl_inv : ∀ (l : List (Fin K.n)) (st : ScanSt K.n) (D : Finset (Fin K.n)),
    l.Pairwise (fun u v => κ v < κ u) → (∀ u ∈ l, u ∉ D ∧ ∀ x ∈ D, κ u < κ x) →
    Inv κ G t ord st D → Inv κ G t ord (l.foldl (scanVisit G t κ ord) st) (D ∪ l.toFinset)
  | [], st, D, _, _, h => by simpa using h
  | u :: l, st, D, hp, hl, h => by
    rw [List.pairwise_cons] at hp
    have h1 := visit_step h (hl u (by simp)).1 (hl u (by simp)).2
    have := foldl_inv l _ (insert u D) hp.2 (by
      intro w hw
      refine ⟨?_, ?_⟩
      · simp only [mem_insert, not_or]
        refine ⟨fun e => ?_, (hl w (by simp [hw])).1⟩
        subst e
        exact lt_irrefl _ (hp.1 w hw)
      · intro x hx
        rcases mem_insert.1 hx with rfl | hx
        · exact hp.1 w hw
        · exact (hl w (by simp [hw])).2 x hx) h1
    simp only [List.foldl_cons]
    have e : D ∪ (u :: l).toFinset = insert u D ∪ l.toFinset := by
      ext w; simp only [mem_union, List.mem_toFinset, List.mem_cons, mem_insert]; tauto
    rw [e]; exact this

/-- **The scan of one level**: with injective keys, the result of `scanLevel` satisfies the
invariant for the visited set `V`. -/
theorem scanLevel_inv (P : GParams) (b : ExtBranch K) (i : ℕ) (hκ : Function.Injective κ)
    (V : Finset (Fin K.n)) (G : Finset (Fin K.n × Fin K.n)) :
    Inv κ G (P.t i) (ordT P b i) (scanLevel P b i κ V G) V := by
  unfold scanLevel
  set L := V.toList.mergeSort fun u v => decide (κ v ≤ κ u)
  have hperm : L.Perm V.toList := List.mergeSort_perm _ _
  have hnd : L.Nodup := hperm.nodup_iff.2 (nodup_toList V)
  have hsort : L.Pairwise fun u v => decide (κ v ≤ κ u) = true := by
    apply List.pairwise_mergeSort
    · intro a b c h1 h2; simp only [decide_eq_true_eq] at *; exact h2.trans h1
    · intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _
  have hstrict : L.Pairwise fun u v => κ v < κ u := by
    have := hsort.and hnd
    refine this.imp fun {u v} h => ?_
    simp only [decide_eq_true_eq] at h
    exact lt_of_le_of_ne h.1 fun e => h.2 (hκ e).symm
  have := foldl_inv (G := G) (t := P.t i) (ord := ordT P b i) L _ ∅ hstrict (by simp) inv_empty
  have e : (∅ : Finset (Fin K.n)) ∪ L.toFinset = V := by ext w; simp [hperm.mem_iff]
  rw [e] at this; exact this

end Enc8Scan

end G

end PaperII.Batch8
