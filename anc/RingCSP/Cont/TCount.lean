module

public import RingCSP.Cont.TGen
public import RingCSP.Cont.TPad
public import RingCSP.Cont.TBranch

@[expose] public section

namespace RingCSP.Cont

open Finset RingCSPSpecCont

private lemma t10_vecAdd_getD : ∀ (l1 l2 : List ℕ) (a : ℕ),
    (vecAdd l1 l2).getD a 0 = l1.getD a 0 + l2.getD a 0
  | [], l2, a => by simp [vecAdd]
  | l1, [], a => by cases l1 <;> simp [vecAdd]
  | x :: l1, y :: l2, a => by
    cases a with
    | zero => simp [vecAdd]
    | succ a =>
      simp only [vecAdd, List.getD_cons_succ]
      exact t10_vecAdd_getD l1 l2 a

private lemma t10_vecAdd_length : ∀ (l1 l2 : List ℕ) (m : ℕ),
    l1.length = m → l2.length = m → (vecAdd l1 l2).length = m
  | [], [], m, h1, _ => by simp at h1; simp [vecAdd, ← h1]
  | [], _ :: _, m, h1, h2 => by simp at h1; simp_all [vecAdd]
  | _ :: _, [], m, h1, h2 => by simp at h2; simp_all [vecAdd]
  | x :: l1, y :: l2, m, h1, h2 => by
    simp only [List.length_cons] at h1 h2
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [vecAdd, List.length_cons]
    rw [t10_vecAdd_length l1 l2 m' (by omega) (by omega)]

private lemma t10_foldl_getD (Ls : List (List ℕ)) : ∀ (init : List ℕ) (a : ℕ),
    (Ls.foldl vecAdd init).getD a 0 = init.getD a 0 + (Ls.map fun l => l.getD a 0).sum := by
  induction Ls with
  | nil => intro init a; simp
  | cons l Ls ih =>
    intro init a
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, t10_vecAdd_getD]
    ring

private lemma t10_foldl_length (Ls : List (List ℕ)) : ∀ (init : List ℕ) (m : ℕ),
    init.length = m → (∀ l ∈ Ls, l.length = m) → (Ls.foldl vecAdd init).length = m := by
  induction Ls with
  | nil => intro init m h _; simpa using h
  | cons l Ls ih =>
    intro init m h hl
    simp only [List.foldl_cons]
    exact ih _ m (t10_vecAdd_length init l m h (hl l List.mem_cons_self))
      (fun l' hl' => hl l' (List.mem_cons_of_mem _ hl'))

private lemma t10_gf_getD (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (a : ℕ)
    (ha : a < b.D + 1) : (gf ev b).getD a 0 = gfCoef ev b a := by
  unfold gf
  rw [List.getD_eq_getElem _ _ (by simpa using ha)]
  simp

private lemma t10_gf_length (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) :
    (gf ev b).length = b.D + 1 := by
  unfold gf
  simp

private lemma t10_flatMap_sum {α : Type} (a : ℕ) : ∀ (L : List α) (F : α → List (List ℕ)),
    ((L.flatMap F).map fun l => l.getD a 0).sum =
      (L.map fun x => ((F x).map fun l => l.getD a 0).sum).sum := by
  intro L
  induction L with
  | nil => intro F; simp
  | cons x L ih =>
    intro F
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    rw [ih F]

private lemma t10_tBCsp_D (G : Digraph) (r : List ℕ) : (tBCsp G r).D = G.n * G.W := by
  simp [BCsp.D, BCsp.deg, tBCsp]

theorem tspCountL_eq (G : Digraph) (hwf : G.WellFormed) (hn : 2 ≤ G.n) :
    tspCountL G = G.hamCounts := by
  obtain ⟨hPwf, hPn, hPpad, hle, -, hPW, -⟩ := padG_spec G hwf hn
  have hGP : G.n ≤ (padG G).n := by rw [hPn]; exact hle
  have hpre : padN (padG G).n = (padG G).n := hPpad
  have hpre' := hpre
  -- entries of the fold
  have hentry : ∀ a, a ≤ (padG G).n * (padG G).W → (tspCountP (padG G)).getD a 0 =
      (padG G).hamCount a := by
    intro a ha
    unfold tspCountP
    rw [t10_foldl_getD]
    have hrep : (List.replicate ((padG G).n * (padG G).W + 1) 0).getD a 0 = 0 := by
      simp
    rw [hrep, zero_add, t10_flatMap_sum a]
    have hstep : ∀ A ∈ tBranches (padG G),
        (((tGuesses (restrictG (padG G) A)).map fun r =>
          gf tEvE (tBCsp (restrictG (padG G) A) r)).map fun l => l.getD a 0).sum =
        ((tGuesses (restrictG (padG G) A)).map fun r => tCount (restrictG (padG G) A) r a).sum := by
      intro A _
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro r _
      simp only [Function.comp_apply]
      rw [t10_gf_getD tEvE _ a (by rw [t10_tBCsp_D]; exact Nat.lt_succ_of_le ha), gfCoef_tBCsp]
    rw [List.map_congr_left hstep]
    have hsum : ∀ A ∈ tBranches (padG G),
        ((tGuesses (restrictG (padG G) A)).map fun r => tCount (restrictG (padG G) A) r a).sum =
          (restrictG (padG G) A).hamCount a := fun A _ =>
      sum_tCount (restrictG (padG G) A) (restrictG_wellFormed (padG G) hPwf A).1 hpre a
    rw [List.map_congr_left hsum]
    exact branch_hamCount (padG G) hPwf a
  have hlen : (tspCountP (padG G)).length = (padG G).n * (padG G).W + 1 := by
    unfold tspCountP
    apply t10_foldl_length
    · simp
    · intro l hl
      obtain ⟨A, _, hl'⟩ := List.mem_flatMap.1 hl
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 hl'
      rw [t10_gf_length, t10_tBCsp_D]
      rfl
  have hnw : G.n * G.W ≤ (padG G).n * (padG G).W := by
    rw [hPW]
    exact Nat.mul_le_mul_right _ hGP
  unfold tspCountL Digraph.hamCounts
  refine List.ext_getElem ?_ ?_
  · simp only [List.length_take, List.length_map, List.length_range, hlen]
    omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_map, List.getElem_range]
    have hi : i < (padG G).n * (padG G).W + 1 := by
      simp only [List.length_take, List.length_map, List.length_range, hlen] at h1
      omega
    rw [← List.getD_eq_getElem _ _ (by rw [hlen]; exact hi)]
    rw [hentry i (by omega), hamCount_padG G hwf hn i]

end RingCSP.Cont
