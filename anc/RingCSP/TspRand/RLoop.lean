module

public import RingCSP.TspRand.RMDefs
public import RingCSP.WFree.WCount

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp RingCSP.Cont.TM RingCSP.WFree

private inductive RLoop_Ch {τ : Type} (nxt : τ → Option τ) : Option τ → List τ → Option τ → Prop
  | nil (o : Option τ) : RLoop_Ch nxt o [] o
  | cons {x : τ} {xs : List τ} {o : Option τ} : RLoop_Ch nxt (nxt x) xs o → RLoop_Ch nxt (some x) (x :: xs) o

private theorem RLoop_Ch.append {τ : Type} {nxt : τ → Option τ} {o o1 o2 : Option τ} {L L' : List τ}
    (h : RLoop_Ch nxt o L o1) (h' : RLoop_Ch nxt o1 L' o2) : RLoop_Ch nxt o (L ++ L') o2 := by
  induction h with
  | nil => simpa
  | cons _ ih => exact .cons (ih h')

private theorem RLoop_Ch.orbit {τ : Type} {nxt : τ → Option τ} {o : Option τ} {L : List τ}
    (h : RLoop_Ch nxt o L none) : Groundwork.Stepped.Orbit nxt o L := by
  generalize hn : (none : Option τ) = e at h
  induction h with
  | nil o => subst hn; exact .nil
  | cons _ ih => exact .cons (ih hn)

private theorem RLoop_ch_lift (b : ℕ) (bs : List ℕ) (x : ℕ) : ∀ (M : List (List ℕ)) (t : List ℕ),
    RLoop_Ch (SC.nextBL bs) (some t) M none →
    RLoop_Ch (SC.nextBL (b :: bs)) (some (x :: t)) (M.map (x :: ·))
      (if x < b then some ((x + 1) :: bs.map fun _ => 0) else none) := by
  intro M
  induction M with
  | nil => intro t h; cases h
  | cons y M ih =>
    intro t h
    cases h with
    | cons h' =>
      cases hn : SC.nextBL bs y with
      | none =>
        rw [hn] at h'
        cases h'
        refine .cons ?_
        have : SC.nextBL (b :: bs) (x :: y) =
            (if x < b then some ((x + 1) :: bs.map fun _ => 0) else none) := by
          simp [SC.nextBL, hn]
        rw [this]; exact .nil _
      | some t' =>
        rw [hn] at h'
        refine .cons ?_
        have : SC.nextBL (b :: bs) (x :: y) = some (x :: t') := by
          simp [SC.nextBL, hn]
        rw [this]; exact ih t' h'

private theorem RLoop_ch_BL : ∀ bs : List ℕ,
    RLoop_Ch (SC.nextBL bs) (some (bs.map fun _ => 0)) (SC.boundedLists bs) none
  | [] => by
    simp only [SC.boundedLists, List.map_nil]
    exact .cons (by simp only [SC.nextBL]; exact .nil _)
  | b :: bs => by
    have ih := RLoop_ch_BL bs
    have key : ∀ k x, x + k = b → RLoop_Ch (SC.nextBL (b :: bs)) (some (x :: bs.map fun _ => 0))
        ((List.range' x (k + 1)).flatMap fun y => (SC.boundedLists bs).map (y :: ·)) none := by
      intro k
      induction k with
      | zero =>
        intro x hx
        have h := RLoop_ch_lift b bs x _ _ ih
        rw [ite_eq_right_iff.2 (fun _ => by omega)] at h
        simpa [List.range'] using h
      | succ k ihk =>
        intro x hx
        rw [List.range'_succ, List.flatMap_cons]
        have h := RLoop_ch_lift b bs x _ _ ih
        rw [ite_eq_left_iff.2 (fun _ => by omega)] at h
        exact h.append (ihk (x + 1) (by omega))
    simpa [SC.boundedLists, List.range_eq_range'] using key b 0 (by omega)

private theorem RLoop_BL_append : ∀ A B : List ℕ, SC.boundedLists (A ++ B) =
    (SC.boundedLists A).flatMap fun c => (SC.boundedLists B).map (c ++ ·)
  | [], B => by simp [SC.boundedLists]
  | a :: A, B => by
    simp only [List.cons_append, SC.boundedLists, RLoop_BL_append A B, List.flatMap_assoc,
      List.map_flatMap, List.flatMap_map, List.map_map]
    rfl

private theorem RLoop_BL_replicate (B : ℕ) : ∀ k : ℕ, SC.boundedLists (List.replicate k B) = allLists k B
  | 0 => rfl
  | k + 1 => by simp only [List.replicate_succ, SC.boundedLists, allLists, RLoop_BL_replicate B k]

private theorem RLoop_Ch.map {τ τ' : Type} {nxt : τ → Option τ} {nxt' : τ' → Option τ'} (g : τ → τ')
    (hg : ∀ x, nxt' (g x) = (nxt x).map g) {o e : Option τ} {L : List τ} (h : RLoop_Ch nxt o L e) :
    RLoop_Ch nxt' (o.map g) (L.map g) (e.map g) := by
  induction h with
  | nil o => exact .nil _
  | cons _ ih => exact .cons (by rw [hg]; exact ih)

/-- **R03.** The states of the guess loop: `(x, l)` for the lists `l` of `allLists` in order. -/
theorem rLoop_orbit (x : TC) (hx : nOK x = true) :
    Groundwork.Stepped.Orbit rNext (rStart x)
      ((allLists (tZ (toDig x.1).n * tZ (toDig x.1).n) (toDig x.1).n).map fun l => (x, l)) := by
  have hB : rBoundsS x = List.replicate (tZ (toDig x.1).n * tZ (toDig x.1).n) (toDig x.1).n := by
    simp [rBoundsS, hx]
  have hS : rStart x = some (x, (List.replicate (tZ (toDig x.1).n * tZ (toDig x.1).n)
      (toDig x.1).n).map fun _ => 0) := by
    simp [rStart, hx, hB]
  have hg : ∀ y : List ℕ, rNext (x, y) = (SC.nextBL (List.replicate
      (tZ (toDig x.1).n * tZ (toDig x.1).n) (toDig x.1).n) y).map fun v => (x, v) := by
    intro y; simp [rNext, hB]
  have hbl := RLoop_ch_BL (List.replicate (tZ (toDig x.1).n * tZ (toDig x.1).n) (toDig x.1).n)
  rw [RLoop_BL_replicate] at hbl
  have hmap := RLoop_Ch.map (fun y : List ℕ => (x, y)) hg hbl
  rw [hS]
  exact RLoop_Ch.orbit hmap

end RingCSP.TspRand
