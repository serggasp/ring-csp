module

public import RingCSP.Sparse3.HMDefs
public import RingCSP.Group3.Decode

@[expose] public section

namespace RingCSP.Sparse3

private def HMParse_step (st : ℕ × List ℕ × List (List ℕ)) (x : ℕ) :
    ℕ × List ℕ × List (List ℕ) :=
  if st.1 = 0 then (if x = 0 then (0, [], st.2.2 ++ [[]]) else (x, [], st.2.2))
  else if st.1 = 1 then (0, [], st.2.2 ++ [st.2.1 ++ [x]])
  else (st.1 - 1, st.2.1 ++ [x], st.2.2)

private theorem HMParse_parse_eq (l : List ℕ) :
    parseHG l = (l.tail.foldl HMParse_step (0, [], [])).2.2 := rfl

/-- An edge of length `c ≥ 1` read in counter state `c`. -/
private theorem HMParse_edge (E : List ℕ) : ∀ (c : ℕ) (cur : List ℕ) (acc : List (List ℕ)),
    1 ≤ c → E.length = c →
    E.foldl HMParse_step (c, cur, acc) = (0, [], acc ++ [cur ++ E]) := by
  induction E with
  | nil => intro c cur acc hc hl; simp at hl; omega
  | cons x E ih =>
    intro c cur acc hc hl
    cases E with
    | nil =>
      have hc1 : c = 1 := by simp at hl; omega
      subst hc1
      simp [HMParse_step]
    | cons y E' =>
      have hc2 : c ≠ 0 := by omega
      have hc3 : c ≠ 1 := by simp at hl; omega
      have hstep : HMParse_step (c, cur, acc) x = (c - 1, cur ++ [x], acc) := by
        simp only [HMParse_step, hc2, ite_false, hc3]
      rw [List.foldl_cons, hstep]
      have hl' : (y :: E').length = c - 1 := by simp at hl ⊢; omega
      rw [ih (c - 1) (cur ++ [x]) acc (by omega) hl']
      simp

/-- The edge list folded from state `0`. -/
private theorem HMParse_edges (H : List (List ℕ)) : ∀ (acc : List (List ℕ)),
    ((H.map fun E => E.length :: E).flatten).foldl HMParse_step (0, [], acc)
      = (0, [], acc ++ H) := by
  induction H with
  | nil => intro acc; simp
  | cons E H' ih =>
    intro acc
    rw [List.map_cons, List.flatten_cons, List.cons_append, List.foldl_cons]
    rw [List.foldl_append] at *
    cases E with
    | nil =>
      simp [HMParse_step, ih]
    | cons y E' =>
      have hstep : HMParse_step (0, [], acc) (y :: E').length
          = ((y :: E').length, [], acc) := by
        simp [HMParse_step]
      rw [hstep]
      rw [HMParse_edge (y :: E') _ [] acc (by simp) rfl]
      simp [ih]

theorem HMParse_hgNats (H : List (List ℕ)) : parseHG (RingCSPSpecSparsify2.hgNats H) = H := by
  rw [HMParse_parse_eq, RingCSPSpecSparsify2.hgNats, List.tail_cons]
  rw [HMParse_edges]
  simp

theorem HMParse_dec (N k s i : ℕ) (H : List (List ℕ)) :
    hsDec (RingCSPSpecUniform.encNats (N :: k :: s :: i :: RingCSPSpecSparsify2.hgNats H)) = (N, k, s, i, H) := by
  unfold hsDec
  rw [RingCSP.Group3.decNats_encNats]
  simp [HMParse_hgNats]

end RingCSP.Sparse3
