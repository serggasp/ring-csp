module

public import RingCSP.Sparse2.PPDefs
public import RingCSP.Sparse2.LMPolyT
public import RingCSP.Sparse2.PPOmega
public import RingCSP.ContSp.WhileRuns
public import RingCSP.WFree.Prime
public import RingCSP.Cont.IOPolyT

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree

open Groundwork.PolyT

theorem PPPolyT_clog {α : Type} [Enc α] {n : α → ℕ} (hn : PolyT n) :
    PolyT fun x => Nat.clog 2 (n x) := by
  have h : PolyT fun x => Nat.size (n x - 1) := by fun_prop
  refine h.congr fun x => ?_
  have key : ∀ y, Nat.clog 2 (n x) ≤ y ↔ Nat.size (n x - 1) ≤ y := fun y => by
    rw [Nat.clog_le_iff_le_pow (by norm_num), Nat.size_le]
    have := Nat.one_le_two_pow (n := y)
    omega
  exact le_antisymm ((key _).1 le_rfl) ((key _).2 le_rfl)

theorem PPPolyT_ppMu : PolyT fun p : PCtx × ℕ => ppMu p.1 p.2 := by
  have h1 : PolyT fun p : PCtx × ℕ => piN p.1.2.1 := by
    unfold piN; fun_prop
  have h3 := PPPolyT_clog h1
  unfold ppMu lMu
  fun_prop

@[fun_prop] theorem PPPolyT_frRho : PolyT frRho := by unfold frRho; fun_prop
@[fun_prop] theorem PPPolyT_frG : PolyT frG := by unfold frG; fun_prop
@[fun_prop] theorem PPPolyT_frFl : PolyT frFl := by unfold frFl; fun_prop
@[fun_prop] theorem PPPolyT_frIdx : PolyT frIdx := by unfold frIdx; fun_prop
@[fun_prop] theorem PPPolyT_frCur : PolyT frCur := by unfold frCur; fun_prop
@[fun_prop] theorem PPPolyT_frF1 : PolyT frF1 := by unfold frF1; fun_prop
@[fun_prop] theorem PPPolyT_frBest : PolyT frBest := by unfold frBest; fun_prop
@[fun_prop] theorem PPPolyT_frPh : PolyT frPh := by unfold frPh; fun_prop

set_option maxHeartbeats 2000000 in
theorem PPPolyT_ppLc : PolyT fun p : PCtx × ℕ × List Bool => ppLc p.1 p.2.1 p.2.2 := by
  have h1 : PolyT fun p : PCtx × ℕ × List Bool => p.1.1 :=
    Groundwork.PolyT.fst (f := fun p : PCtx × ℕ × List Bool => p.1) (by fun_prop)
  have h2 : PolyT fun p : PCtx × ℕ × List Bool => piN p.1.2.1 := by unfold piN; fun_prop
  have h3 : PolyT fun p : PCtx × ℕ × List Bool => p.1.2.2.1 * (p.2.1 / 2) := by fun_prop
  have h4 : PolyT fun p : PCtx × ℕ × List Bool => p.1.2.2.1 * ((p.2.1 + 1) / 2) := by fun_prop
  have h5 : PolyT fun p : PCtx × ℕ × List Bool => p.1.2.2.2 := by fun_prop
  have h6 : PolyT fun p : PCtx × ℕ × List Bool => p.2.2 := by fun_prop
  refine (prodMk h1 (prodMk h2 (prodMk h3 (prodMk h4 (prodMk h5 h6))))).congr fun p => ?_
  rfl

@[fun_prop] theorem PPPolyT_lOut : PolyT fun p : List ℕ × List ℕ => lOut p.1 p.2 := by
  unfold lOut
  fun_prop

@[fun_prop] theorem PPPolyT_lIn : PolyT fun p : List ℕ × List ℕ => lIn p.1 p.2 := by
  unfold lIn
  fun_prop

theorem PPPolyT_len_nat_le (n : ℕ) : len n ≤ 3 * n + 2 := by
  rw [len_nat]
  have := Nat.size_le.2 n.lt_two_pow_self
  omega

theorem PPPolyT_len_succ (k : ℕ) : len (k + 1) ≤ len k + 3 := by
  rw [len_nat, len_nat]
  have h : Nat.size (k + 1) ≤ Nat.size k + 1 := by
    rw [Nat.size_le]
    have h1 := Nat.lt_size_self k
    have h2 : 2 ^ Nat.size k < 2 ^ (Nat.size k + 1) :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  omega

theorem PPPolyT_len_two_mul (c : ℕ) : len (2 * c) ≤ len c + 11 := by
  have h := len_mul_le 2 c
  have h2 := PPPolyT_len_nat_le 2
  omega

theorem PPPolyT_pow2L {α β : Type} [Enc α] [Enc β] {l : α → List β} (hl : PolyT l) :
    PolyT fun x => (l x).foldl (fun (a : ℕ) (_ : β) => 2 * a) 1 :=
  PolyT.foldl_add hl (PolyT.const 1) (g := fun _ (a : ℕ) (_ : β) => 2 * a) (by fun_prop)
    ⟨fun _ => 11, PB.const 11, fun _ c _ _ => PPPolyT_len_two_mul c⟩

theorem PPPolyT_pow2L_sets : PolyT fun I : PI => pow2L (piSets I) := by
  have h := PPPolyT_pow2L (l := fun I : PI => piSets I) (by unfold piSets; fun_prop)
  exact h

/-- The `i`-th term of `ω` (the summand of `omegaL`). -/
def PPPolyT_term (I : PI) (i : ℕ) : ℕ :=
  pow2L (piSets I) * (piWt I).getD i 0 + pow2L ((piSets I).drop (i + 1))

theorem PPPolyT_term_poly : PolyT fun q : PI × ℕ => PPPolyT_term q.1 q.2 := by
  have h1 : PolyT fun q : PI × ℕ => pow2L (piSets q.1) := PPPolyT_pow2L_sets.comp (by fun_prop)
  have h2 : PolyT fun q : PI × ℕ => (piWt q.1).getD q.2 0 := by
    unfold piWt; fun_prop
  have h3 : PolyT fun q : PI × ℕ => pow2L ((piSets q.1).drop (q.2 + 1)) := by
    have h := PPPolyT_pow2L (l := fun q : PI × ℕ => (piSets q.1).drop (q.2 + 1))
      (PolyT.drop (n := fun q : PI × ℕ => q.2 + 1) (by fun_prop) (by unfold piSets; fun_prop))
    exact h
  unfold PPPolyT_term
  exact (PolyT.add (PolyT.mul h1 h2) h3)

theorem PPPolyT_omegaL : PolyT fun p : PI × List ℕ => omegaL p.1 p.2 := by
  have hmap : PolyT fun p : PI × List ℕ => p.2.map (PPPolyT_term p.1) :=
    PolyT.map (f := fun (p : PI × List ℕ) (i : ℕ) => PPPolyT_term p.1 i)
      (PPPolyT_term_poly.comp (g := fun q : (PI × List ℕ) × ℕ => (q.1.1, q.2)) (by fun_prop))
      (by fun_prop)
  exact (PolyT.sum hmap).congr fun p => rfl

theorem PPPolyT_len_better (I : PI) (o : Option (List ℕ)) (F : List ℕ) :
    len (better I o F) ≤ len o + len F + 4 := by
  cases o with
  | none =>
    unfold better
    rw [len_some, len_none]
    omega
  | some G =>
    dsimp only [better]
    split_ifs <;> simp only [len_some] <;> omega

theorem PPPolyT_better : PolyT fun p : PI × Option (List ℕ) × List ℕ => better p.1 p.2.1 p.2.2 := by
  have hcmp : PolyT fun q : (PI × Option (List ℕ) × List ℕ) × List ℕ =>
      decide (omegaL q.1.1 q.2 < omegaL q.1.1 q.1.2.2) :=
    PolyT.decide_lt (PPPolyT_omegaL.comp (g := fun q : (PI × Option (List ℕ) × List ℕ) × List ℕ =>
        (q.1.1, q.2)) (by fun_prop))
      (PPPolyT_omegaL.comp (g := fun q : (PI × Option (List ℕ) × List ℕ) × List ℕ =>
        (q.1.1, q.1.2.2)) (by fun_prop))
  have hf : PolyT fun q : (PI × Option (List ℕ) × List ℕ) × List ℕ =>
      (if omegaL q.1.1 q.2 < omegaL q.1.1 q.1.2.2 then some q.1.2.2 else some q.2) :=
    ite' (c := fun q : (PI × Option (List ℕ) × List ℕ) × List ℕ =>
        omegaL q.1.1 q.2 < omegaL q.1.1 q.1.2.2) hcmp
      (PolyT.some' (by fun_prop)) (PolyT.some' (by fun_prop))
  have h := optionElim (o := fun p : PI × Option (List ℕ) × List ℕ => p.2.1)
    (d := fun p : PI × Option (List ℕ) × List ℕ => some p.2.2)
    (f := fun (p : PI × Option (List ℕ) × List ℕ) (G : List ℕ) =>
      if omegaL p.1 G < omegaL p.1 p.2.2 then some p.2.2 else some G)
    (by fun_prop) (PolyT.some' (by fun_prop)) hf
  refine h.congr fun p => ?_
  rcases p with ⟨I, o, F⟩
  cases o <;> rfl

theorem PPPolyT_oi : PolyT fun p : List ℕ × ℕ => p.1.orderedInsert (· ≤ ·) p.2 := by
  refine (show PolyT fun p : List ℕ × ℕ => p.1.takeWhile (fun b => decide (b < p.2)) ++
      p.2 :: p.1.dropWhile (fun b => decide (b < p.2)) by fun_prop).congr ?_
  intro p
  rw [List.orderedInsert_eq_take_drop]
  simp

theorem PPPolyT_len_oi (c : List ℕ) (a : ℕ) :
    len (c.orderedInsert (· ≤ ·) a) = len (a :: c) := by
  rw [len_list, len_list, ((List.perm_orderedInsert (· ≤ ·) a c).map _).sum_eq]

theorem PPPolyT_mergeL : PolyT fun p : List ℕ × List ℕ => mergeL p.1 p.2 := by
  obtain ⟨s, hs, _, hls⟩ := PolyT.len_bound (PolyT.snd (f := fun p : List ℕ × List ℕ => p) (by fun_prop))
  have h : PolyT fun p : List ℕ × List ℕ => p.2.foldl (fun l x => l.orderedInsert (· ≤ ·) x) p.1 := by
    refine PolyT.foldl_add (l := fun p : List ℕ × List ℕ => p.2) (a := fun p => p.1)
      (g := fun _ (c : List ℕ) (a : ℕ) => c.orderedInsert (· ≤ ·) a) (by fun_prop) (by fun_prop) ?_
      ⟨fun n => s n + 2, hs.add (PB.const 2), ?_⟩
    · exact PolyT.comp (g := fun p : (List ℕ × List ℕ) × List ℕ × ℕ => (p.2.1, p.2.2)) PPPolyT_oi
        (by fun_prop)
    intro x c e he
    have h1 : len e ≤ len x.2 := len_le_of_mem he
    have h2 := hls x
    dsimp only at h2 ⊢
    rw [PPPolyT_len_oi, len_cons]
    omega
  exact h

theorem PPPolyT_base_eq (I : PI) (g : List ℕ) :
    ppBase I g = (List.zip (piSets I) (List.range (piSets I).length)).foldl
      (fun (o : Option (List ℕ)) (e : List ℕ × ℕ) => if e.1.all g.contains then better I o [e.2] else o)
      none := by
  unfold ppBase
  rw [List.zipIdx_eq_zip_range', List.range_eq_range']

theorem PPPolyT_ppBase : PolyT fun p : PI × List ℕ => ppBase p.1 p.2 := by
  have hl : PolyT fun p : PI × List ℕ => List.zip (piSets p.1) (List.range (piSets p.1).length) := by
    have hu : Unary fun p : PI × List ℕ => (piSets p.1).length := by
      unfold Unary
      have h : PolyT fun p : PI × List ℕ => (piSets p.1).map (fun _ => ()) :=
        PolyT.map (f := fun (_ : PI × List ℕ) (_ : List ℕ) => ()) (by fun_prop)
          (by unfold piSets; fun_prop)
      exact h.congr fun p => by rw [List.map_const']
    exact PolyT.zip (by unfold piSets; fun_prop) (PolyT.range hu)
  have hall : PolyT fun p : (PI × List ℕ) × Option (List ℕ) × (List ℕ × ℕ) =>
      p.2.2.1.all p.1.2.contains :=
    PolyT.all (f := fun (p : (PI × List ℕ) × Option (List ℕ) × (List ℕ × ℕ)) (v : ℕ) => p.1.2.contains v)
      (by fun_prop) (by fun_prop)
  have hbetter : PolyT fun p : (PI × List ℕ) × Option (List ℕ) × (List ℕ × ℕ) =>
      better p.1.1 p.2.1 [p.2.2.2] :=
    PPPolyT_better.comp (g := fun p : (PI × List ℕ) × Option (List ℕ) × (List ℕ × ℕ) =>
      (p.1.1, p.2.1, [p.2.2.2])) (by fun_prop)
  have hg : PolyT fun p : (PI × List ℕ) × Option (List ℕ) × (List ℕ × ℕ) =>
      (if p.2.2.1.all p.1.2.contains = true then better p.1.1 p.2.1 [p.2.2.2] else p.2.1) := by
    have h := PolyT.cond' (c := fun p : (PI × List ℕ) × Option (List ℕ) × (List ℕ × ℕ) =>
        p.2.2.1.all p.1.2.contains) (f := fun p : (PI × List ℕ) × Option (List ℕ) × (List ℕ × ℕ) =>
        better p.1.1 p.2.1 [p.2.2.2]) (g := fun p : (PI × List ℕ) × Option (List ℕ) × (List ℕ × ℕ) =>
        p.2.1) hall hbetter (by fun_prop)
    exact h.congr fun p => by cases p.2.2.1.all p.1.2.contains <;> rfl
  obtain ⟨s, hs, _, hls⟩ := PolyT.len_bound hl
  have hF : PolyT fun p : PI × List ℕ => (List.zip (piSets p.1) (List.range (piSets p.1).length)).foldl
      (fun (o : Option (List ℕ)) (e : List ℕ × ℕ) => if e.1.all p.2.contains = true then better p.1 o [e.2] else o)
      none := by
    refine PolyT.foldl_add (l := fun p : PI × List ℕ => List.zip (piSets p.1) (List.range (piSets p.1).length))
      (a := fun _ => (none : Option (List ℕ)))
      (g := fun (p : PI × List ℕ) (o : Option (List ℕ)) (e : List ℕ × ℕ) =>
        if e.1.all p.2.contains = true then better p.1 o [e.2] else o) hl (by fun_prop) ?_
      ⟨fun n => s n + 8, hs.add (PB.const 8), ?_⟩
    · exact hg
    intro x c e he
    have h1 : len e ≤ len (List.zip (piSets x.1) (List.range (piSets x.1).length)) := len_le_of_mem he
    have h2 := hls x
    dsimp only at h1 h2 ⊢
    obtain ⟨A, k⟩ := e
    have h3 := PPPolyT_len_better x.1 c [k]
    have h4 : len [k] = len k + 4 := by
      rw [len_cons, len_nil]
    have h5 : len (A, k) = len A + len k + 2 := len_pair A k
    split_ifs
    · dsimp only at h3 h4 h5 ⊢
      omega
    · omega
  exact hF.congr fun p => (PPPolyT_base_eq p.1 p.2).symm

theorem PPPolyT_better_of {α : Type} [Enc α] {I : α → PI} {o : α → Option (List ℕ)} {F : α → List ℕ}
    (hI : PolyT I) (ho : PolyT o) (hF : PolyT F) : PolyT fun x => better (I x) (o x) (F x) :=
  PPPolyT_better.comp (prodMk hI (prodMk ho hF))

theorem PPPolyT_mergeL_of {α : Type} [Enc α] {F₁ F₂ : α → List ℕ} (h1 : PolyT F₁) (h2 : PolyT F₂) :
    PolyT fun x => mergeL (F₁ x) (F₂ x) :=
  PPPolyT_mergeL.comp (prodMk h1 h2)

theorem PPPolyT_cand : PolyT fun p : PI × PFr × Option (List ℕ) => ppCand p.1 p.2.1 p.2.2 := by
  have hcase : ∀ (I : PI) (f : PFr) (r : Option (List ℕ)), ppCand I f r =
      (frF1 f).elim (frBest f) (fun F₁ => r.elim (frBest f) (fun F₂ => better I (frBest f) (mergeL F₁ F₂))) := by
    intro I f r
    unfold ppCand
    cases frF1 f <;> cases r <;> rfl
  have hinner : PolyT fun q : (PI × PFr × Option (List ℕ)) × List ℕ =>
      (q.1.2.2).elim (frBest q.1.2.1) (fun F₂ => better q.1.1 (frBest q.1.2.1) (mergeL q.2 F₂)) :=
    optionElim (o := fun q : (PI × PFr × Option (List ℕ)) × List ℕ => q.1.2.2)
      (d := fun q : (PI × PFr × Option (List ℕ)) × List ℕ => frBest q.1.2.1)
      (f := fun (q : (PI × PFr × Option (List ℕ)) × List ℕ) (F₂ : List ℕ) =>
        better q.1.1 (frBest q.1.2.1) (mergeL q.2 F₂))
      (by fun_prop) (PPPolyT_frBest.comp (by fun_prop))
      (PPPolyT_better_of (by fun_prop) (PPPolyT_frBest.comp (by fun_prop))
        (PPPolyT_mergeL_of (by fun_prop) (by fun_prop)))
  have hcand := optionElim (o := fun p : PI × PFr × Option (List ℕ) => frF1 p.2.1)
    (d := fun p : PI × PFr × Option (List ℕ) => frBest p.2.1)
    (f := fun (p : PI × PFr × Option (List ℕ)) (F₁ : List ℕ) =>
      (p.2.2).elim (frBest p.2.1) (fun F₂ => better p.1 (frBest p.2.1) (mergeL F₁ F₂)))
    (PPPolyT_frF1.comp (by fun_prop)) (PPPolyT_frBest.comp (by fun_prop)) hinner
  exact hcand.congr fun p => (hcase p.1 p.2.1 p.2.2).symm

attribute [fun_prop] LPolyT_entry LPolyT_next LPolyT_start

@[fun_prop] theorem PPPolyT_frNew : PolyT fun q : ℕ × List ℕ => frNew q.1 q.2 := by
  unfold frNew; fun_prop

@[fun_prop] theorem PPPolyT_frAt : PolyT fun q : PFr × List Bool × LIdx × List ℕ × Option (List ℕ) =>
    frAt q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  unfold frAt; fun_prop

@[fun_prop] theorem PPPolyT_frWait2 : PolyT fun q : PFr × List ℕ => frWait2 q.1 q.2 := by
  unfold frWait2; fun_prop

theorem PPPolyT_ppLc_of {α : Type} [Enc α] {c : α → PCtx} {r : α → ℕ} {fl : α → List Bool}
    (hc : PolyT c) (hr : PolyT r) (hfl : PolyT fl) : PolyT fun x => ppLc (c x) (r x) (fl x) :=
  PPPolyT_ppLc.comp (prodMk hc (prodMk hr hfl))

theorem PPPolyT_go : PolyT fun z : PCtx × PFr × List Bool × Option (List ℕ) × Option LIdx × List PFr =>
    ppGo z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 := by
  have hLc : PolyT fun p : (PCtx × PFr × List Bool × Option (List ℕ) × Option LIdx × List PFr) × LIdx =>
      ppLc p.1.1 (frRho p.1.2.1) p.1.2.2.1 :=
    PPPolyT_ppLc_of (by fun_prop) (by fun_prop) (by fun_prop)
  have hE : PolyT fun p : (PCtx × PFr × List Bool × Option (List ℕ) × Option LIdx × List PFr) × LIdx =>
      lopEntry (ppLc p.1.1 (frRho p.1.2.1) p.1.2.2.1) p.2 :=
    LPolyT_entry.comp (g := fun p : (PCtx × PFr × List Bool × Option (List ℕ) × Option LIdx × List PFr) × LIdx =>
      (ppLc p.1.1 (frRho p.1.2.1) p.1.2.2.1, p.2)) (prodMk hLc (by fun_prop))
  have hG : PolyT fun p : (PCtx × PFr × List Bool × Option (List ℕ) × Option LIdx × List PFr) × LIdx =>
      lOut (frG p.1.2.1) (lopEntry (ppLc p.1.1 (frRho p.1.2.1) p.1.2.2.1) p.2) :=
    PPPolyT_lOut.comp (g := fun p : (PCtx × PFr × List Bool × Option (List ℕ) × Option LIdx × List PFr) × LIdx =>
      (frG p.1.2.1, lopEntry (ppLc p.1.1 (frRho p.1.2.1) p.1.2.2.1) p.2)) (prodMk (by fun_prop) hE)
  have hN : PolyT fun p : (PCtx × PFr × List Bool × Option (List ℕ) × Option LIdx × List PFr) × LIdx =>
      frNew ((frRho p.1.2.1 + 1) / 2) (lOut (frG p.1.2.1) (lopEntry (ppLc p.1.1 (frRho p.1.2.1) p.1.2.2.1) p.2)) :=
    PPPolyT_frNew.comp (g := fun p : (PCtx × PFr × List Bool × Option (List ℕ) × Option LIdx × List PFr) × LIdx =>
      ((frRho p.1.2.1 + 1) / 2, lOut (frG p.1.2.1) (lopEntry (ppLc p.1.1 (frRho p.1.2.1) p.1.2.2.1) p.2)))
      (prodMk (by fun_prop) hG)
  have hA : PolyT fun p : (PCtx × PFr × List Bool × Option (List ℕ) × Option LIdx × List PFr) × LIdx =>
      frAt p.1.2.1 p.1.2.2.1 p.2 (lopEntry (ppLc p.1.1 (frRho p.1.2.1) p.1.2.2.1) p.2) p.1.2.2.2.1 :=
    PPPolyT_frAt.comp (g := fun p : (PCtx × PFr × List Bool × Option (List ℕ) × Option LIdx × List PFr) × LIdx =>
      (p.1.2.1, p.1.2.2.1, p.2, lopEntry (ppLc p.1.1 (frRho p.1.2.1) p.1.2.2.1) p.2, p.1.2.2.2.1))
      (prodMk (by fun_prop) (prodMk (by fun_prop) (prodMk (by fun_prop) (prodMk hE (by fun_prop)))))
  have hd : PolyT fun z : PCtx × PFr × List Bool × Option (List ℕ) × Option LIdx × List PFr =>
      (z.1, z.2.2.2.2.2, some z.2.2.2.1) := by
    fun_prop
  have hf : PolyT fun p : (PCtx × PFr × List Bool × Option (List ℕ) × Option LIdx × List PFr) × LIdx =>
      (p.1.1, frNew ((frRho p.1.2.1 + 1) / 2) (lOut (frG p.1.2.1) (lopEntry (ppLc p.1.1 (frRho p.1.2.1) p.1.2.2.1) p.2))
        :: frAt p.1.2.1 p.1.2.2.1 p.2 (lopEntry (ppLc p.1.1 (frRho p.1.2.1) p.1.2.2.1) p.2) p.1.2.2.2.1
        :: p.1.2.2.2.2.2, (none : Option (Option (List ℕ)))) :=
    by
      refine PolyT.prodMk (by fun_prop) (PolyT.prodMk ?_ (by fun_prop))
      exact PolyT.cons' hN (PolyT.cons' hA (by fun_prop))
  have h := optionElim (o := fun z : PCtx × PFr × List Bool × Option (List ℕ) × Option LIdx × List PFr => z.2.2.2.2.1)
    (d := fun z : PCtx × PFr × List Bool × Option (List ℕ) × Option LIdx × List PFr => (z.1, z.2.2.2.2.2, some z.2.2.2.1))
    (f := fun (z : PCtx × PFr × List Bool × Option (List ℕ) × Option LIdx × List PFr) (i : LIdx) =>
      (z.1, frNew ((frRho z.2.1 + 1) / 2) (lOut (frG z.2.1) (lopEntry (ppLc z.1 (frRho z.2.1) z.2.2.1) i))
        :: frAt z.2.1 z.2.2.1 i (lopEntry (ppLc z.1 (frRho z.2.1) z.2.2.1) i) z.2.2.2.1
        :: z.2.2.2.2.2, (none : Option (Option (List ℕ)))))
    (by fun_prop) hd hf
  refine h.congr fun z => ?_
  rcases z with ⟨ctx, f, fl, best, o, rest⟩
  cases o <;> rfl

set_option maxHeartbeats 1000000 in
theorem PPPolyT_afterField : PolyT fun p : PS × List Bool => ppAfterField p.1 p.2 := by
  have hl : PolyT fun p : PS × List Bool => p.1.2.1 := by fun_prop
  have hd : PolyT fun p : PS × List Bool => p.1 := by fun_prop
  have hL : PolyT fun q : (PS × List Bool) × PFr × List PFr => ppLc q.1.1.1 (frRho q.2.1) q.1.2 :=
    PPPolyT_ppLc_of (by fun_prop) (by fun_prop) (by fun_prop)
  have hS : PolyT fun q : (PS × List Bool) × PFr × List PFr => lopStart (ppLc q.1.1.1 (frRho q.2.1) q.1.2) :=
    LPolyT_start.comp hL
  have hf : PolyT fun q : (PS × List Bool) × PFr × List PFr =>
      ppGo q.1.1.1 q.2.1 q.1.2 none (lopStart (ppLc q.1.1.1 (frRho q.2.1) q.1.2)) q.2.2 := by
    refine PPPolyT_go.comp (g := fun q : (PS × List Bool) × PFr × List PFr =>
      (q.1.1.1, q.2.1, q.1.2, (none : Option (List ℕ)), lopStart (ppLc q.1.1.1 (frRho q.2.1) q.1.2), q.2.2))
      ?_
    exact PolyT.prodMk (by fun_prop) (PolyT.prodMk (by fun_prop) (PolyT.prodMk (by fun_prop)
      (PolyT.prodMk (by fun_prop) (PolyT.prodMk hS (by fun_prop)))))
  refine (listCases (f := fun (x : PS × List Bool) (e : PFr) (r : List PFr) =>
    ppGo x.1.1 e x.2 none (lopStart (ppLc x.1.1 (frRho e) x.2)) r) hl hd hf).congr fun p => ?_
  rcases p with ⟨s, fl⟩
  obtain ⟨ctx, stk, r⟩ := s
  cases stk <;> rfl

theorem PPPolyT_sel : PolyT ppSel := by
  have hl : PolyT fun s : PS => s.2.1 := by fun_prop
  have hd : PolyT fun s : PS => (Sum.inr s : (PS × ℕ) ⊕ PS) := PolyT.inr' (by fun_prop)
  have hc : PolyT fun p : PS × PFr × List PFr => decide (frPh p.2.1 = 0 ∧ 2 ≤ frRho p.2.1) :=
    PolyT.decide_and (PolyT.decide_eq (by fun_prop) (PolyT.const 0))
      (PolyT.decide_le (PolyT.const 2) (by fun_prop))
  have hM : PolyT fun p : PS × PFr × List PFr => ppMu p.1.1 (frRho p.2.1) :=
    PPPolyT_ppMu.comp (g := fun p : PS × PFr × List PFr => (p.1.1, frRho p.2.1)) (by fun_prop)
  have hf : PolyT fun p : PS × PFr × List PFr =>
      (if frPh p.2.1 = 0 ∧ 2 ≤ frRho p.2.1 then (Sum.inl (p.1, ppMu p.1.1 (frRho p.2.1)) : (PS × ℕ) ⊕ PS)
        else Sum.inr p.1) :=
    ite' (c := fun p : PS × PFr × List PFr => frPh p.2.1 = 0 ∧ 2 ≤ frRho p.2.1) hc
      (PolyT.inl' (PolyT.prodMk (by fun_prop) hM)) (PolyT.inr' (by fun_prop))
  refine (listCases (f := fun (s : PS) (f : PFr) (_ : List PFr) =>
    (if frPh f = 0 ∧ 2 ≤ frRho f then (Sum.inl (s, ppMu s.1 (frRho f)) : (PS × ℕ) ⊕ PS)
      else Sum.inr s)) hl hd hf).congr fun s => ?_
  obtain ⟨ctx, stk, r⟩ := s
  cases stk <;> rfl

/-- The branch of `ppPure` for a frame with no answer. -/
def PPPolyT_h0 (x : PS × PFr × List PFr) : PS ⊕ Option (List ℕ) :=
  if frPh x.2.1 = 0 then Sum.inl (x.1.1, x.2.2, some (ppBase x.1.1.2.1 (frG x.2.1)))
  else Sum.inl (x.1.1, x.2.2, some none)

/-- The branch of `ppPure` for a frame with the answer `r` of its last child. -/
def PPPolyT_h1 (y : (PS × PFr × List PFr) × Option (List ℕ)) : PS ⊕ Option (List ℕ) :=
  if frPh y.1.2.1 = 1 then
    (y.2).elim (Sum.inl (ppGo y.1.1.1 y.1.2.1 (frFl y.1.2.1) (frBest y.1.2.1)
        (lopNext (ppLc y.1.1.1 (frRho y.1.2.1) (frFl y.1.2.1)) (frIdx y.1.2.1)) y.1.2.2))
      (fun F₁ => Sum.inl (y.1.1.1, frNew (frRho y.1.2.1 / 2) (lIn (frG y.1.2.1) (frCur y.1.2.1)) ::
        frWait2 y.1.2.1 F₁ :: y.1.2.2, none))
  else if frPh y.1.2.1 = 2 then
    Sum.inl (ppGo y.1.1.1 y.1.2.1 (frFl y.1.2.1) (ppCand y.1.1.1.2.1 y.1.2.1 y.2)
      (lopNext (ppLc y.1.1.1 (frRho y.1.2.1) (frFl y.1.2.1)) (frIdx y.1.2.1)) y.1.2.2)
  else Sum.inl (y.1.1.1, y.1.2.2, some none)

/-- The branch of `ppPure` for a frame on top of the stack. -/
def PPPolyT_g (x : PS × PFr × List PFr) : PS ⊕ Option (List ℕ) :=
  (x.1.2.2).elim (PPPolyT_h0 x) (fun r => PPPolyT_h1 (x, r))

theorem PPPolyT_h0_poly : PolyT PPPolyT_h0 := by
  have hfr : PolyT fun x : PS × PFr × List PFr => frPh x.2.1 := by fun_prop
  have hB : PolyT fun x : PS × PFr × List PFr => ppBase x.1.1.2.1 (frG x.2.1) :=
    PPPolyT_ppBase.comp (g := fun x : PS × PFr × List PFr => (x.1.1.2.1, frG x.2.1))
      (prodMk (by fun_prop) (by fun_prop))
  have hL0 : PolyT fun x : PS × PFr × List PFr =>
      (Sum.inl (x.1.1, x.2.2, some (ppBase x.1.1.2.1 (frG x.2.1))) : PS ⊕ Option (List ℕ)) :=
    PolyT.inl' (by fun_prop)
  have hL1 : PolyT fun x : PS × PFr × List PFr =>
      (Sum.inl (x.1.1, x.2.2, some none) : PS ⊕ Option (List ℕ)) := PolyT.inl' (by fun_prop)
  unfold PPPolyT_h0
  exact ite' (c := fun x : PS × PFr × List PFr => frPh x.2.1 = 0)
    (PolyT.decide_eq hfr (PolyT.const 0)) hL0 hL1

set_option maxHeartbeats 1000000 in
theorem PPPolyT_h1_poly : PolyT PPPolyT_h1 := by
  have hyf : PolyT fun y : (PS × PFr × List PFr) × Option (List ℕ) => frPh y.1.2.1 := by fun_prop
  have hLN : PolyT fun y : (PS × PFr × List PFr) × Option (List ℕ) =>
      lopNext (ppLc y.1.1.1 (frRho y.1.2.1) (frFl y.1.2.1)) (frIdx y.1.2.1) :=
    LPolyT_next.comp (g := fun y : (PS × PFr × List PFr) × Option (List ℕ) =>
      (ppLc y.1.1.1 (frRho y.1.2.1) (frFl y.1.2.1), frIdx y.1.2.1))
      (prodMk (PPPolyT_ppLc_of (by fun_prop) (by fun_prop) (by fun_prop)) (by fun_prop))
  have hGo : PolyT fun y : (PS × PFr × List PFr) × Option (List ℕ) =>
      ppGo y.1.1.1 y.1.2.1 (frFl y.1.2.1) (frBest y.1.2.1)
        (lopNext (ppLc y.1.1.1 (frRho y.1.2.1) (frFl y.1.2.1)) (frIdx y.1.2.1)) y.1.2.2 := by
    refine PPPolyT_go.comp (g := fun y : (PS × PFr × List PFr) × Option (List ℕ) =>
      (y.1.1.1, y.1.2.1, frFl y.1.2.1, frBest y.1.2.1,
        lopNext (ppLc y.1.1.1 (frRho y.1.2.1) (frFl y.1.2.1)) (frIdx y.1.2.1), y.1.2.2)) ?_
    exact PolyT.prodMk (by fun_prop) (PolyT.prodMk (by fun_prop) (PolyT.prodMk (by fun_prop)
      (PolyT.prodMk (by fun_prop) (PolyT.prodMk hLN (by fun_prop)))))
  have hCand : PolyT fun y : (PS × PFr × List PFr) × Option (List ℕ) =>
      ppCand y.1.1.1.2.1 y.1.2.1 y.2 :=
    PPPolyT_cand.comp (g := fun y : (PS × PFr × List PFr) × Option (List ℕ) =>
      (y.1.1.1.2.1, y.1.2.1, y.2)) (prodMk (by fun_prop) (prodMk (by fun_prop) (by fun_prop)))
  have hGo2 : PolyT fun y : (PS × PFr × List PFr) × Option (List ℕ) =>
      ppGo y.1.1.1 y.1.2.1 (frFl y.1.2.1) (ppCand y.1.1.1.2.1 y.1.2.1 y.2)
        (lopNext (ppLc y.1.1.1 (frRho y.1.2.1) (frFl y.1.2.1)) (frIdx y.1.2.1)) y.1.2.2 := by
    refine PPPolyT_go.comp (g := fun y : (PS × PFr × List PFr) × Option (List ℕ) =>
      (y.1.1.1, y.1.2.1, frFl y.1.2.1, ppCand y.1.1.1.2.1 y.1.2.1 y.2,
        lopNext (ppLc y.1.1.1 (frRho y.1.2.1) (frFl y.1.2.1)) (frIdx y.1.2.1), y.1.2.2)) ?_
    exact PolyT.prodMk (by fun_prop) (PolyT.prodMk (by fun_prop) (PolyT.prodMk (by fun_prop)
      (PolyT.prodMk hCand (PolyT.prodMk hLN (by fun_prop)))))
  -- the second child: `F₁` came back
  have hN1 : PolyT fun p : ((PS × PFr × List PFr) × Option (List ℕ)) × List ℕ =>
      frNew (frRho p.1.1.2.1 / 2) (lIn (frG p.1.1.2.1) (frCur p.1.1.2.1)) :=
    PPPolyT_frNew.comp (g := fun p : ((PS × PFr × List PFr) × Option (List ℕ)) × List ℕ =>
      (frRho p.1.1.2.1 / 2, lIn (frG p.1.1.2.1) (frCur p.1.1.2.1)))
      (prodMk (by fun_prop) (PPPolyT_lIn.comp (g := fun p : ((PS × PFr × List PFr) × Option (List ℕ)) × List ℕ =>
        (frG p.1.1.2.1, frCur p.1.1.2.1)) (prodMk (by fun_prop) (by fun_prop))))
  have hW : PolyT fun p : ((PS × PFr × List PFr) × Option (List ℕ)) × List ℕ =>
      frWait2 p.1.1.2.1 p.2 :=
    PPPolyT_frWait2.comp (g := fun p : ((PS × PFr × List PFr) × Option (List ℕ)) × List ℕ =>
      (p.1.1.2.1, p.2)) (prodMk (by fun_prop) (by fun_prop))
  have hF1 : PolyT fun p : ((PS × PFr × List PFr) × Option (List ℕ)) × List ℕ =>
      (Sum.inl (p.1.1.1.1, frNew (frRho p.1.1.2.1 / 2) (lIn (frG p.1.1.2.1) (frCur p.1.1.2.1)) ::
        frWait2 p.1.1.2.1 p.2 :: p.1.1.2.2, (none : Option (Option (List ℕ)))) : PS ⊕ Option (List ℕ)) :=
    PolyT.inl' (PolyT.prodMk (by fun_prop) (PolyT.prodMk
      (PolyT.cons' hN1 (PolyT.cons' hW (by fun_prop))) (by fun_prop)))
  have hMatch : PolyT fun y : (PS × PFr × List PFr) × Option (List ℕ) =>
      (y.2).elim (Sum.inl (ppGo y.1.1.1 y.1.2.1 (frFl y.1.2.1) (frBest y.1.2.1)
          (lopNext (ppLc y.1.1.1 (frRho y.1.2.1) (frFl y.1.2.1)) (frIdx y.1.2.1)) y.1.2.2)
          : PS ⊕ Option (List ℕ))
        (fun F₁ => (Sum.inl (y.1.1.1, frNew (frRho y.1.2.1 / 2) (lIn (frG y.1.2.1) (frCur y.1.2.1)) ::
          frWait2 y.1.2.1 F₁ :: y.1.2.2, none) : PS ⊕ Option (List ℕ))) :=
    PolyT.optionElim (o := fun y : (PS × PFr × List PFr) × Option (List ℕ) => y.2)
      (d := fun y : (PS × PFr × List PFr) × Option (List ℕ) =>
        (Sum.inl (ppGo y.1.1.1 y.1.2.1 (frFl y.1.2.1) (frBest y.1.2.1)
          (lopNext (ppLc y.1.1.1 (frRho y.1.2.1) (frFl y.1.2.1)) (frIdx y.1.2.1)) y.1.2.2)
          : PS ⊕ Option (List ℕ)))
      (f := fun (y : (PS × PFr × List PFr) × Option (List ℕ)) (F₁ : List ℕ) =>
        (Sum.inl (y.1.1.1, frNew (frRho y.1.2.1 / 2) (lIn (frG y.1.2.1) (frCur y.1.2.1)) ::
          frWait2 y.1.2.1 F₁ :: y.1.2.2, none) : PS ⊕ Option (List ℕ)))
      (by fun_prop) (PolyT.inl' hGo) hF1
  have hL3 : PolyT fun y : (PS × PFr × List PFr) × Option (List ℕ) =>
      (Sum.inl (y.1.1.1, y.1.2.2, some none) : PS ⊕ Option (List ℕ)) := PolyT.inl' (by fun_prop)
  unfold PPPolyT_h1
  exact ite' (c := fun y : (PS × PFr × List PFr) × Option (List ℕ) => frPh y.1.2.1 = 1)
    (PolyT.decide_eq hyf (PolyT.const 1)) hMatch
    (ite' (c := fun y : (PS × PFr × List PFr) × Option (List ℕ) => frPh y.1.2.1 = 2)
      (PolyT.decide_eq hyf (PolyT.const 2)) (PolyT.inl' hGo2) hL3)

set_option maxHeartbeats 1000000 in
theorem PPPolyT_g_poly : PolyT PPPolyT_g := by
  have hG := PolyT.optionElim (o := fun x : PS × PFr × List PFr => x.1.2.2)
    (d := PPPolyT_h0) (f := fun (x : PS × PFr × List PFr) (r : Option (List ℕ)) => PPPolyT_h1 (x, r))
    (by fun_prop) PPPolyT_h0_poly
    (PPPolyT_h1_poly.comp (g := fun p : (PS × PFr × List PFr) × Option (List ℕ) => p) (by fun_prop))
  unfold PPPolyT_g
  exact hG

theorem PPPolyT_pure_eq (s : PS) : ppPure s = (match s.2.1 with
    | [] => Sum.inr (s.2.2.getD none)
    | f :: rest => PPPolyT_g (s, f, rest)) := by
  obtain ⟨ctx, stk, r⟩ := s
  cases stk with
  | nil => rfl
  | cons f rest =>
    unfold PPPolyT_g PPPolyT_h0 PPPolyT_h1
    rcases r with _ | ⟨_ | _⟩ <;> rfl

theorem PPPolyT_pure : PolyT ppPure := by
  have hl : PolyT fun s : PS => s.2.1 := by fun_prop
  have hd : PolyT fun s : PS => (Sum.inr (s.2.2.getD none) : PS ⊕ Option (List ℕ)) :=
    PolyT.inr' (PolyT.optionGetD (o := fun s : PS => s.2.2) (d := fun _ => (none : Option (List ℕ)))
      (by fun_prop) (by fun_prop))
  have hG : PolyT fun p : PS × PFr × List PFr => PPPolyT_g (p.1, p.2.1, p.2.2) :=
    PPPolyT_g_poly.comp (g := fun p : PS × PFr × List PFr => (p.1, p.2.1, p.2.2)) (by fun_prop)
  refine (listCases (f := fun (s : PS) (f : PFr) (rest : List PFr) => PPPolyT_g (s, f, rest))
    hl hd hG).congr fun s => ?_
  rw [PPPolyT_pure_eq]
  cases s.2.1 <;> rfl

theorem PPPolyT_ppTriv_poly : PolyT ppTriv := by
  unfold ppTriv
  have hc : PolyT fun z : ℕ × ℕ × List ℕ × PI =>
      decide (min (piN z.2.2.2) (piSets z.2.2.2).length < z.2.1) := by
    unfold piN piSets
    fun_prop
  exact ite' (c := fun z : ℕ × ℕ × List ℕ × PI => min (piN z.2.2.2) (piSets z.2.2.2).length < z.2.1)
    hc (PolyT.const (Sum.inl () : Unit ⊕ (ℕ × ℕ × List ℕ × PI)))
    (PolyT.inr' (PolyT.id'))

theorem PPPolyT_padLen_poly : PolyT fun z : ℕ × ℕ × List ℕ × PI => ppPadLen (piN z.2.2.2) (ppD z) z.2.1 := by
  have hcl : PolyT fun z : ℕ × ℕ × List ℕ × PI => Nat.clog 2 z.2.2.2.1 :=
    PPPolyT_clog (n := fun z : ℕ × ℕ × List ℕ × PI => z.2.2.2.1) (by fun_prop)
  unfold ppPadLen ppD piN
  fun_prop

theorem PPPolyT_body : Nonempty (IsPolyT ppBody) := by
  obtain ⟨hF⟩ := LMPolyT_fieldM
  have hMap : IsPolyT (Stepped.mapIn (fun p : PS × ℕ => (p.1.1.1, p.2)) fieldM) :=
    IsPolyT.mapIn (by fun_prop)
  have hOf : IsPolyT (Stepped.ofFun fun q : (PS × ℕ) × List Bool =>
      (Sum.inl (ppAfterField q.1.1 q.2) : PS ⊕ Option (List ℕ))) :=
    IsPolyT.ofFun (PolyT.inl' (PPPolyT_afterField.comp (g := fun q : (PS × ℕ) × List Bool => (q.1.1, q.2))
      (by fun_prop)))
  have hBind := (IsPolyT.bind (M := Stepped.mapIn (fun p : PS × ℕ => (p.1.1.1, p.2)) fieldM)
    (N := Stepped.ofFun fun q : (PS × ℕ) × List Bool =>
      (Sum.inl (ppAfterField q.1.1 q.2) : PS ⊕ Option (List ℕ))))
  have hPure : IsPolyT (Stepped.ofFun ppPure) := IsPolyT.ofFun PPPolyT_pure
  unfold ppBody
  exact ⟨IsPolyT.branch PPPolyT_sel⟩

theorem PPPolyT_ppM : Nonempty (IsPolyT ppM) := by
  obtain ⟨hB⟩ := PPPolyT_body
  obtain ⟨hW⟩ := whileM_isPolyT ppBody
  have hz : PolyT fun z : PCtx × ℕ × List ℕ =>
      ((z.1, [frNew z.2.1 z.2.2], (none : Option (Option (List ℕ)))) : PS) :=
    PolyT.prodMk (by fun_prop) (PolyT.prodMk
      (PolyT.cons' (PPPolyT_frNew.comp (g := fun z : PCtx × ℕ × List ℕ => (z.2.1, z.2.2))
        (by fun_prop)) (PolyT.const []))
      (by fun_prop))
  unfold ppM
  exact ⟨IsPolyT.mapIn hz⟩

theorem PPPolyT_core : Nonempty (IsPolyT ppCoreM) := by
  obtain ⟨hP⟩ := primeFromM_isPolyT
  obtain ⟨hPM⟩ := PPPolyT_ppM
  have hN : PolyT fun z : ℕ × ℕ × List ℕ × PI => ppPadLen (piN z.2.2.2) (ppD z) z.2.1 :=
    PPPolyT_padLen_poly
  obtain ⟨hU⟩ := S2Basic_unaryM_isPolyT hN
  have hMapP : IsPolyT (Stepped.mapIn (fun q : (ℕ × ℕ × List ℕ × PI) × List Unit => piN q.1.2.2.2 + 1)
      primeFromM) := IsPolyT.mapIn (by unfold piN; fun_prop)
  have hMapM : IsPolyT (Stepped.mapIn (fun q : ((ℕ × ℕ × List ℕ × PI) × List Unit) × ℕ =>
      (((q.1.2, q.1.1.2.2.2, ppD q.1.1, q.2) : PCtx), q.1.1.2.1, q.1.1.2.2.1)) ppM) :=
    IsPolyT.mapIn (by unfold ppD piN; fun_prop)
  have hInner := (IsPolyT.bind (M := Stepped.mapIn (fun q : (ℕ × ℕ × List ℕ × PI) × List Unit =>
      piN q.1.2.2.2 + 1) primeFromM)
    (N := Stepped.mapIn (fun q : ((ℕ × ℕ × List ℕ × PI) × List Unit) × ℕ =>
      (((q.1.2, q.1.1.2.2.2, ppD q.1.1, q.2) : PCtx), q.1.1.2.1, q.1.1.2.2.1)) ppM))
  have hOuter := (IsPolyT.bind (M := RingCSP.Cont.Pack.unaryM fun z : ℕ × ℕ × List ℕ × PI =>
      ppPadLen (piN z.2.2.2) (ppD z) z.2.1)
    (N := Stepped.bind (Stepped.mapIn (fun q : (ℕ × ℕ × List ℕ × PI) × List Unit =>
        piN q.1.2.2.2 + 1) primeFromM)
      (Stepped.mapIn (fun q : ((ℕ × ℕ × List ℕ × PI) × List Unit) × ℕ =>
        (((q.1.2, q.1.1.2.2.2, ppD q.1.1, q.2) : PCtx), q.1.1.2.1, q.1.1.2.2.1)) ppM)))
  have hOf : IsPolyT (Stepped.ofFun fun _ : Unit => (none : Option (List ℕ))) :=
    IsPolyT.ofFun (PolyT.const _)
  unfold ppCoreM
  exact ⟨IsPolyT.branch PPPolyT_ppTriv_poly⟩

theorem PPPolyT_top : Nonempty (IsPolyT ppTopM) := by
  obtain ⟨hC⟩ := PPPolyT_core
  have hl : PolyT fun x : List Bool => RingCSP.Group3.decNats x := RingCSP.Group3.decNats_polyT
  have h1 : PolyT fun x : List Bool => (RingCSP.Group3.decNats x).headD 0 :=
    PolyT.headD hl (PolyT.const 0)
  have h2 : PolyT fun x : List Bool => (RingCSP.Group3.decNats x).getD 1 0 :=
    PolyT.getD hl (PolyT.const 1) (PolyT.const 0)
  have h3 : PolyT fun x : List Bool => (RingCSP.Group3.decNats x).getD 2 0 :=
    PolyT.getD hl (PolyT.const 2) (PolyT.const 0)
  have h4 : PolyT fun x : List Bool => ((RingCSP.Group3.decNats x).drop 3).take ((RingCSP.Group3.decNats x).getD 2 0) :=
    PolyT.take h3 (PolyT.drop (PolyT.const 3) hl)
  have h5 : PolyT fun x : List Bool => RingCSP.Cont.parseSC ((RingCSP.Group3.decNats x).drop (3 + (RingCSP.Group3.decNats x).getD 2 0)) :=
    RingCSP.Cont.parseSC_polyT.comp (PolyT.drop (PolyT.add (PolyT.const 3) h3) hl)
  have hPre : PolyT ppPre := (prodMk h1 (prodMk h2 (prodMk h4 h5))).congr fun x => rfl
  have hOpt : PolyT optListWord := by
    have h : PolyT fun o : Option (List ℕ) => o.elim ([] : List Bool) (fun l => true :: encNats l) :=
      PolyT.optionElim (o := fun o : Option (List ℕ) => o) (d := fun _ => ([] : List Bool))
        (f := fun (_ : Option (List ℕ)) (l : List ℕ) => (true :: encNats l : List Bool))
        PolyT.id' (PolyT.const []) (PolyT.cons' (PolyT.const true)
          (RingCSP.Cont.encNats_polyT.comp (g := fun p : Option (List ℕ) × List ℕ => p.2) (by fun_prop)))
    exact h.congr fun o => by cases o <;> rfl
  have : IsPolyT (Stepped.mapIn ppPre ppCoreM) := IsPolyT.mapIn hPre
  unfold ppTopM
  exact ⟨IsPolyT.mapOut hOpt⟩

end RingCSP.Sparse2
