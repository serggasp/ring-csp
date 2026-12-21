module

public import RingCSP.Sparse3.HDefs
public import RingCSP.Sparse2.LDefs

@[expose] public section

namespace RingCSP.Sparse3

open Finset RingCSPSpecSparsify RingCSP.Sparse RingCSP.Sparse2

/-! ## Sets as increasing lists -/

/-- Insert `x` into an increasing list (no change if present). -/
def lins (x : ℕ) (a : List ℕ) : List ℕ := if a.contains x then a else a.orderedInsert (· ≤ ·) x

/-- The union, increasing if `a` is. -/
def lunion (a b : List ℕ) : List ℕ := b.foldl (fun acc x => lins x acc) a

/-- The increasing list of the elements of `e`. -/
def canonL (e : List ℕ) : List ℕ := lunion [] e

/-- The difference. -/
def ldiff (a b : List ℕ) : List ℕ := a.filter fun x => !b.contains x

/-- Inclusion. -/
def lsub (a b : List ℕ) : Bool := a.all fun x => b.contains x

/-- `[0, n)` from the pad (equal to `List.range n` if `n ≤ |pad|`). -/
def rangeP (pad : List Unit) (n : ℕ) : List ℕ :=
  (pad.take n).foldl (fun acc _ => acc ++ [acc.length]) []

/-- `b^e` from the pad (equal to `b ^ e` if `e ≤ |pad|`). -/
def powP (pad : List Unit) (b e : ℕ) : ℕ := (pad.take e).foldl (fun a _ => a * b) 1

/-! ## Hypergraphs as lists -/

/-- Add an edge (no change if present). -/
def hins (e : List ℕ) (h : List (List ℕ)) : List (List ℕ) := if h.contains e then h else h ++ [e]

/-- The union. -/
def hunion (h f : List (List ℕ)) : List (List ℕ) := f.foldl (fun acc e => hins e acc) h

/-- Remove repeated edges. -/
def hdedup (h : List (List ℕ)) : List (List ℕ) := hunion [] h

/-- `min H`: the edges that contain no other edge. -/
def hmin (h : List (List ℕ)) : List (List ℕ) :=
  h.filter fun e => h.all fun e' => !lsub e' e || e' == e

/-- The link `∂_Q H`. -/
def hlink (q : List ℕ) (h : List (List ℕ)) : List (List ℕ) :=
  hdedup ((h.filter fun e => lsub q e && e != q).map fun e => ldiff e q)

/-- `∂_L H^s`. -/
def hslink (l : List ℕ) (h : List (List ℕ)) (s : ℕ) : List (List ℕ) :=
  hdedup ((h.filter fun e => e.length == s && lsub l e).map fun e => ldiff e l)

/-- `H^{>1}`. -/
def hbig (h : List (List ℕ)) : List (List ℕ) := h.filter fun e => 2 ≤ e.length

/-- `|C|`, `C` the vertices `< c` without a singleton edge. -/
def hcsetCard (c : ℕ) (h : List (List ℕ)) : ℕ := c - (h.filter fun e => e.length == 1).length

/-- The vertices that occur in an edge, increasing. -/
def vertsL (h : List (List ℕ)) : List ℕ := h.foldl lunion []

/-- The degree. -/
def degL (v : ℕ) (h : List (List ℕ)) : ℕ := (h.filter fun e => e.contains v).length

/-! ## The context -/

/-- The context `(pad, N, k, D, Δ)`. -/
abbrev HCtx : Type := List Unit × ℕ × ℕ × ℕ × ℕ

/-- The pad. -/
def hcPad (hc : HCtx) : List Unit := hc.1
/-- `N`. -/
def hcN (hc : HCtx) : ℕ := hc.2.1
/-- `k` (the reduced `k' = hsK N k`; `r = k` for the CS rule). -/
def hcK (hc : HCtx) : ℕ := hc.2.2.1
/-- `D` (`p = 1/D`). -/
def hcD (hc : HCtx) : ℕ := hc.2.2.2.1
/-- `Δ`. -/
def hcDl (hc : HCtx) : ℕ := hc.2.2.2.2
/-- `c = N + k − 1`, the number of vertices of `V⁺`. -/
def hcC (hc : HCtx) : ℕ := hcN hc + hcK hc - 1
/-- `m₁ = ⌊8 k² c / D⌋`, the bound on the size of the first-stage sets. -/
def hcM (hc : HCtx) : ℕ := 8 * hcK hc ^ 2 * hcC hc / hcD hc

/-- The length of the pad: `2N + 4 ≥ N + k' + 1`. -/
def hsPadLen (N : ℕ) : ℕ := 2 * N + 4

/-- The context from a pad and `(N, k, s)`. -/
def hcMk (pad : List Unit) (N k s : ℕ) : HCtx :=
  (pad, N, hsK N k, hsD (hsK N k) s, 8 * hsK N k * s * powP pad (hsD (hsK N k) s) (hsK N k - 1))

/-- The context of the input `(N, k, s)`. -/
def hcOf (N k s : ℕ) : HCtx := hcMk (List.replicate (hsPadLen N) ()) N k s

/-! ## The CS rule -/

/-- `Σ_{E} D^{r − |E|}`. -/
def wN (hc : HCtx) (h : List (List ℕ)) : ℕ :=
  (h.map fun e => powP (hcPad hc) (hcD hc) (hcK hc - e.length)).sum

/-- The stopping test `w_p(H^{>1}) ≤ p |C|`. -/
def csStop (hc : HCtx) (h : List (List ℕ)) : Bool :=
  decide (wN hc (hbig h) ≤ hcsetCard (hcC hc) h * powP (hcPad hc) (hcD hc) (hcK hc - 1))

/-- `L` is good for `s`. -/
def goodL (hc : HCtx) (h : List (List ℕ)) (s : ℕ) (l : List ℕ) : Bool :=
  decide (2 ≤ s) && decide (s ≤ hcK hc) && !l.isEmpty && !h.contains l &&
    decide (powP (hcPad hc) (hcD hc) (hcK hc) < 4 * hcK hc * wN hc (hslink l h s))

/-- The least `s ∈ [2, r]` for which `L` is good. -/
def sOfL (hc : HCtx) (h : List (List ℕ)) (l : List ℕ) : Option ℕ :=
  ((rangeP (hcPad hc) (hcK hc - 1)).map (· + 2)).find? fun s => goodL hc h s l

/-- Keep the best pair `(s, L)`: least `s`, then largest `|L|`, the first one. -/
def csUpd (hc : HCtx) (h : List (List ℕ)) (acc : Option (ℕ × List ℕ)) (l : List ℕ) :
    Option (ℕ × List ℕ) :=
  match sOfL hc h l with
  | none => acc
  | some s => match acc with
    | none => some (s, l)
    | some (s0, l0) => if s < s0 ∨ (s = s0 ∧ l0.length < l.length) then some (s, l) else acc

/-- A decreasing list of elements of `[1, c]` (an element of `combList`) as an increasing list of
elements of `[0, c)`. -/
def candOfR (R : List ℕ) : List ℕ := (R.map (· - 1)).reverse

/-- The candidates `L`: all subsets of `[0, c)` of size `≤ a`. -/
def candL (c a : ℕ) : List (List ℕ) := (combList c a).map candOfR

/-- The CS rule on lists (the first-stage set is not used). -/
def csRuleL (hc : HCtx) (h : List (List ℕ)) : Option (List ℕ × List (List ℕ)) :=
  if csStop hc h then none else
  match (candL (hcC hc) (min (hcK hc) (hcC hc))).foldl (csUpd hc h) none with
  | none => none
  | some (s, l) => some (l, hslink l h s)

/-- One step of the first-stage run on `X = x`. -/
def run1StepL (hc : HCtx) (x : List ℕ) (st : List ℕ × List (List ℕ)) :
    List ℕ × List (List ℕ) :=
  match csRuleL hc st.2 with
  | none => st
  | some (q, f) =>
    if lsub q x then (lunion st.1 q, hmin (hunion st.2 f)) else (st.1, hmin (hins q st.2))

/-- `T` steps of the first-stage run from `([], h₀)`. -/
def run1L (hc : HCtx) (h₀ : List (List ℕ)) (x : List ℕ) (T : ℕ) : List ℕ × List (List ℕ) :=
  (run1StepL hc x)^[T] ([], h₀)

/-- `T₁ = Σ_{j < k} C(N + k − 1, j)`, the steps of the CS runs on `V⁺`. -/
def t1N (N k : ℕ) : ℕ := ∑ j ∈ range k, (N + k - 1).choose j

/-- `E ∪ {N + i : i < k − |E|, i < k − 1}` (`padE`). -/
def padL (hc : HCtx) (e : List ℕ) : List ℕ :=
  lunion e (((rangeP (hcPad hc) (hcK hc - 1)).filter fun i => i < hcK hc - e.length).map
    (hcN hc + ·))

/-- `H⁺` (edges made increasing first). -/
def hPlusL (hc : HCtx) (H : List (List ℕ)) : List (List ℕ) :=
  hdedup (H.map fun e => padL hc (canonL e))

/-! ## Stage 2 -/

/-- `G_S = {E \ (S ∪ D)}` from the result `r1` of the run on `S`. -/
def hsGL (N : ℕ) (r1 : List ℕ × List (List ℕ)) (S : List ℕ) : List (List ℕ) :=
  hdedup (r1.2.map fun e => ldiff (e.filter (· < N)) (S.filter (· < N)))

/-- The vertices of degree `> Δ`, increasing. -/
def hsHiL (Δ : ℕ) (g : List (List ℕ)) : List ℕ := (vertsL g).filter fun v => decide (Δ < degL v g)

/-- The degree rule on lists: the least `v ∉ S''` of degree `> Δ`. -/
def degRuleL (Δ : ℕ) (S'' : List ℕ) (g : List (List ℕ)) : Option ℕ :=
  (vertsL g).find? fun v => !S''.contains v && decide (Δ < degL v g)

/-- One step of the second-stage run on `X = x`. -/
def run2StepL (Δ : ℕ) (x : List ℕ) (st : List ℕ × List (List ℕ)) : List ℕ × List (List ℕ) :=
  match degRuleL Δ st.1 st.2 with
  | none => st
  | some v =>
    if x.contains v then (lins v st.1, hmin (hunion st.2 (hlink [v] st.2)))
    else (st.1, hmin (hins [v] st.2))

/-- `T` steps of the second-stage run from `([], g)`. -/
def run2L (Δ : ℕ) (g : List (List ℕ)) (x : List ℕ) (T : ℕ) : List ℕ × List (List ℕ) :=
  (run2StepL Δ x)^[T] ([], g)

/-- `H'' = {E \ S''}` from the result `r2` of the second-stage run. -/
def outHL (r2 : List ℕ × List (List ℕ)) (S'' : List ℕ) : List (List ℕ) :=
  hdedup (r2.2.map fun e => ldiff e S'')

/-- The subset of `hi` with index `j` (bit `b` of `j` selects the `b`-th element). -/
def subOfIdx (hi : List ℕ) (j : ℕ) : List ℕ :=
  (hi.foldl (fun (acc : List ℕ × ℕ) v => (if acc.2 % 2 = 1 then acc.1 ++ [v] else acc.1, acc.2 / 2))
    ([], j)).1

/-! ## The list of pairs -/

/-- The first-stage candidates: subsets of `[0, c)` of size `≤ m` (`c ≥ 1`). -/
def sCandL (c m : ℕ) : List (List ℕ) :=
  ((combList c (max 1 (min m c))).filter fun R => R.length ≤ m).map candOfR

/-- Stage 1 for the candidate `S`: `G_S` if `S` is closed and `∅ ∉ G_S`. -/
def row1L (hc : HCtx) (hP : List (List ℕ)) (S : List ℕ) : Option (List (List ℕ)) :=
  let r1 := run1L hc hP S (t1N (hcN hc) (hcK hc))
  if r1.1 = S ∧ [] ∉ hsGL (hcN hc) r1 S then some (hsGL (hcN hc) r1 S) else none

/-- Stage 2 for `S''`: the entry if `S''` is closed and `∅ ∉ H''`. -/
def row2L (hc : HCtx) (S : List ℕ) (g : List (List ℕ)) (S'' : List ℕ) :
    Option (List ℕ × List (List ℕ)) :=
  let r2 := run2L (hcDl hc) g S'' (hcN hc)
  if r2.1 = S'' ∧ [] ∉ outHL r2 S'' then some (lunion (S.filter (· < hcN hc)) S'', outHL r2 S'')
  else none

/-- The list of the context `hc` for the padded hypergraph `hP`. -/
def hsListC (hc : HCtx) (hP : List (List ℕ)) : List (List ℕ × List (List ℕ)) :=
  (sCandL (hcC hc) (hcM hc)).flatMap fun S =>
    match row1L hc hP S with
    | none => []
    | some g => ((List.range (2 ^ (hsHiL (hcDl hc) g).length)).map
        (subOfIdx (hsHiL (hcDl hc) g))).filterMap (row2L hc S g)

/-- **The list of `PropHypergraphSparsifyTM`** for the input `(N, k, s, H)`. -/
def hsListL (N k s : ℕ) (H : List (List ℕ)) : List (List ℕ × List (List ℕ)) :=
  hsListC (hcOf N k s) (hPlusL (hcOf N k s) H)

/-! ## The `Finset` side -/

/-- The numbering of `V⁺ = Fin N ⊕ Fin (k − 1)`. -/
def vnum (N k : ℕ) : VP (Fin N) k → ℕ := Sum.elim (fun v => v.val) (fun i => N + i.val)

/-- A set as its increasing list of numbers. -/
def encG {W : Type} (num : W → ℕ) (S : Finset W) : List ℕ := (S.image num).sort (· ≤ ·)

/-- The set of the numbers in a list. -/
def decG {W : Type} [Fintype W] (num : W → ℕ) (l : List ℕ) : Finset W :=
  univ.filter fun w => num w ∈ l

/-- `hl` represents `H`: duplicate-free, its members are the lists of the edges. -/
def RepG {W : Type} (num : W → ℕ) (hl : List (List ℕ)) (H : Hyp W) : Prop :=
  hl.Nodup ∧ ∀ e, e ∈ hl ↔ ∃ E ∈ H, e = encG num E

/-- The input hypergraph on `Fin N`. -/
def hgOf (N : ℕ) (H : List (List ℕ)) : Hyp (Fin N) := (H.map (decG (fun v : Fin N => v.val))).toFinset

section Rules

open Classical

/-- The least `s ∈ [2, k]` with `CSGood k (1/D) H s L`. -/
noncomputable def sOfC {N : ℕ} (k D : ℕ) (H : Hyp (VP (Fin N) k)) (L : Finset (VP (Fin N) k)) :
    Option ℕ :=
  (List.range' 2 (k - 1)).find? fun s => decide (CSGood k (1 / (D : ℚ)) H s L)

/-- The update of the best pair, on `Finset`s. -/
noncomputable def csUpdC {N : ℕ} (k D : ℕ) (H : Hyp (VP (Fin N) k))
    (acc : Option (ℕ × Finset (VP (Fin N) k))) (L : Finset (VP (Fin N) k)) :
    Option (ℕ × Finset (VP (Fin N) k)) :=
  match sOfC k D H L with
  | none => acc
  | some s => match acc with
    | none => some (s, L)
    | some (s0, L0) => if s < s0 ∨ (s = s0 ∧ L0.card < L.card) then some (s, L) else acc

/-- **The computable CS rule on `Finset`s** (`r = k`, `p = 1/D`, candidates in the order of
`candL`). -/
noncomputable def csRuleC (N k D : ℕ) : QueryRule (VP (Fin N) k) := fun _ H =>
  if pw (1 / (D : ℚ)) (big H) ≤ 1 / (D : ℚ) * (cSet H).card then none else
  match ((candL (N + k - 1) (min k (N + k - 1))).map (decG (vnum N k))).foldl (csUpdC k D H) none with
  | none => none
  | some (s, L) => some (L, sLink L H s)

/-- **The computable degree rule on `Finset`s**: the least `v ∉ S` of degree `> Δ`. -/
noncomputable def degRuleC (N Δ : ℕ) : QueryRule (Fin N) := fun S G =>
  if h : (univ.filter fun v => v ∉ S ∧ Δ < deg G v).Nonempty then
    some ({(univ.filter fun v => v ∉ S ∧ Δ < deg G v).min' h},
      link {(univ.filter fun v => v ∉ S ∧ Δ < deg G v).min' h} G)
  else none

end Rules

/-- The list form of the entry of the pair `x` (as `hsListC` computes it). -/
def hsEntL (N k : ℕ) (hc : HCtx) (hP : List (List ℕ)) (x : Finset (VP (Fin N) k) × Finset (Fin N)) :
    List ℕ × List (List ℕ) :=
  let S := encG (vnum N k) x.1
  let S'' := encG (fun v : Fin N => v.val) x.2
  let g := hsGL N (run1L hc hP S (t1N N k)) S
  (lunion (S.filter (· < N)) S'', outHL (run2L (hcDl hc) g S'' N) S'')

end RingCSP.Sparse3
