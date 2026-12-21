module

public import RingCSP.WFree.WAppDefs
public import RingCSP.Cont.TCount

@[expose] public section

namespace RingCSP.WFree

open Finset Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Unif RingCSP.UnifSeg RingCSP.Cont
  RingCSP.ContSp RingCSP.Cont.TM RingCSP.Cont.Y

/-- Entrywise sum: the `e`-th entry of `vecAdd a b` is the sum of the entries (default `0`). -/
private theorem T0_vecAdd_getD (a b : List ℕ) (e : ℕ) :
    (vecAdd a b).getD e 0 = a.getD e 0 + b.getD e 0 := by
  induction a generalizing b e with
  | nil => simp [vecAdd]
  | cons x l ih =>
    cases b with
    | nil => simp [vecAdd]
    | cons y l' =>
      cases e with
      | zero => simp [vecAdd]
      | succ e => simp only [vecAdd, List.getD_cons_succ]; exact ih l' e

/-- The `e`-th entry of a fold of `vecAdd`. -/
private theorem T0_foldl_vecAdd_getD (L : List (List ℕ)) (init : List ℕ) (e : ℕ) :
    (L.foldl vecAdd init).getD e 0 = init.getD e 0 + (L.map fun l => l.getD e 0).sum := by
  induction L generalizing init with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, ih, T0_vecAdd_getD, List.map_cons, List.sum_cons]; omega

/-- The `e`-th entry of `gf` (for `e` in range) is the coefficient. -/
private theorem T0_gf_getD (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (e : ℕ)
    (he : e < b.D + 1) : (gf ev b).getD e 0 = gfCoef ev b e := by
  simp [gf, List.getD_eq_getElem?_getD, he]

/-- **T0.** The W-free instance has the coefficients of the old one. -/
theorem gfCoef_tBCspW (ev : List ℕ → ℕ → List ℕ → Option ℕ) (P : Digraph) (r : List ℕ) (e : ℕ) :
    gfCoef ev (tBCspW P r) e = gfCoef ev (tBCsp P r) e := by
  rfl

/-- **T0.** An entry of the counting vector is the sum of the single coefficients. -/
theorem tspCountP_getD (P : Digraph) (e : ℕ) (he : e ≤ P.n * P.W) :
    (tspCountP P).getD e 0 = ((tBranches P).flatMap fun A =>
      (tGuesses (restrictG P A)).map fun r => gfCoef tEvE (tBCsp (restrictG P A) r) e).sum := by
  have hD : ∀ A : Finset ℕ, ∀ r : List ℕ,
      (gf tEvE (tBCsp (restrictG P A) r)).getD e 0 = gfCoef tEvE (tBCsp (restrictG P A) r) e := by
    intro A r
    apply T0_gf_getD
    have : (tBCsp (restrictG P A) r).D = P.n * P.W := by
      simp [BCsp.D, BCsp.deg, tBCsp, restrictG]
    omega
  have hz : ∀ k : ℕ, (List.replicate k 0).getD e 0 = 0 := by
    intro k
    rcases Nat.lt_or_ge e k with h | h
    · simp [List.getD_eq_getElem?_getD, h]
    · simp [List.getD_eq_getElem?_getD, Nat.not_lt.2 h]
  unfold tspCountP
  rw [T0_foldl_vecAdd_getD, hz, zero_add]
  simp only [List.map_flatMap, List.map_map, Function.comp_def, hD]

/-- **T0.** The coefficient of degree `e ≤ n W` of the padded digraph counts the Hamiltonian
cycles of weight `e`. -/
theorem hamCount_coef (G : Digraph) (hwf : G.WellFormed) (hn : 2 ≤ G.n) (e : ℕ)
    (he : e ≤ G.n * G.W) : (tspCountP (padG G)).getD e 0 = G.hamCount e := by
  have h1 := tspCountL_eq G hwf hn
  unfold tspCountL Digraph.hamCounts at h1
  have h2 := congrArg (fun l : List ℕ => l.getD e 0) h1
  have hlt : e < G.n * G.W + 1 := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_map,
    List.getElem?_range, hlt, ite_true] at h2
  simpa [List.getD_eq_getElem?_getD, hlt] using h2

/-- The list of positions `0, …, l.length - 1` reads back `l`. -/
private theorem T0_range_map_getD (l : List ℕ) :
    (List.range l.length).map (fun e => l.getD e 0) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- The streamed first nonzero entry, before the final read-out. -/
private theorem T0_firstStep_range (l : List ℕ) (n : ℕ) :
    (List.range n).foldl (fun acc e => firstStep acc e (l.getD e 0)) none
      = ((List.range n).map fun e => l.getD e 0).findIdx? (fun v => v != 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, List.map_append, List.findIdx?_append]
    simp only [List.foldl_cons, List.foldl_nil, firstStep, List.map_cons, List.map_nil,
      List.length_map, List.length_range, List.findIdx?_cons, List.findIdx?_nil]
    cases h : ((List.range n).map fun e => l.getD e 0).findIdx? (fun v => v != 0) <;>
      split <;> simp_all

/-- **T0.** The streamed first nonzero entry. -/
theorem firstStep_fold (l : List ℕ) :
    (List.range l.length).foldl (fun acc e => firstStep acc e (l.getD e 0)) none = firstNZ l := by
  rw [T0_firstStep_range, T0_range_map_getD]
  rfl

/-- **T0.** The streamed list of the counts. -/
theorem append_fold (l : List ℕ) :
    (List.range l.length).foldl (fun acc e => acc ++ [l.getD e 0]) [] = l := by
  have key : ∀ n : ℕ, (List.range n).foldl (fun acc e => acc ++ [l.getD e 0]) []
      = (List.range n).map fun e => l.getD e 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.foldl_append, ih]; simp
  rw [key, T0_range_map_getD]

end RingCSP.WFree
