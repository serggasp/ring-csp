module

public import RingCSP.Unif.UKDefs
public import RingCSP.Unif.SParse

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup2 RingCSP.Rcsp Groundwork

private theorem UKMpsParse_inner (t : List ℕ) :
    ∀ (y : ℕ) (vs : List ℕ) (acc : List (List ℕ)),
      (y :: t).foldl scStep (acc, some (vs, t.length + 1)) = (acc ++ [vs ++ y :: t], none) := by
  induction t with
  | nil => intro y vs acc; simp [scStep]
  | cons z t ih =>
    intro y vs acc
    have e : scStep (acc, some (vs, t.length + 1 + 1)) y = (acc, some (vs ++ [y], t.length + 1)) := by
      simp [scStep]
    rw [List.foldl_cons, List.length_cons, e, ih z (vs ++ [y]) acc]
    simp

private theorem UKMpsParse_flat (ls : List (List ℕ)) :
    ∀ (acc : List (List ℕ)),
      (ls.map fun l => l.length :: l).flatten.foldl scStep (acc, none) = (acc ++ ls, none) := by
  induction ls with
  | nil => intro acc; simp
  | cons a ls ih =>
    intro acc
    cases a with
    | nil =>
      have key : (([] : List ℕ).length :: ([] : List ℕ)).foldl scStep (acc, none) = (acc ++ [[]], none) := by
        simp [scStep]
      rw [List.map_cons, List.flatten_cons, List.foldl_append, key, ih]
      simp
    | cons y t =>
      have e : scStep (acc, none) (t.length + 1) = (acc, some ([], t.length + 1)) := by
        simp [scStep]
      have key : ((y :: t).length :: (y :: t)).foldl scStep (acc, none) = (acc ++ [y :: t], none) := by
        rw [List.foldl_cons, List.length_cons, e, UKMpsParse_inner t y [] acc]
        simp
      rw [List.map_cons, List.flatten_cons, List.foldl_append, key, ih]
      simp

private theorem UKMpsParse_prefix (T : List ℕ) :
    ∀ (st : List (List ℕ) × Option (List ℕ × ℕ)), st.1 <+: (T.foldl scStep st).1 := by
  induction T with
  | nil => intro st; simp
  | cons x T ih =>
    intro st
    rw [List.foldl_cons]
    refine List.IsPrefix.trans ?_ (ih _)
    rcases st with ⟨a, o⟩
    unfold scStep
    rcases o with _ | ⟨vs, k⟩
    · by_cases h : x = 0 <;> simp [h, List.prefix_append]
    · by_cases h : k ≤ 1 <;> simp [h, List.prefix_append]

private theorem UKMpsParse_scopes (ls : List (List ℕ)) (T : List ℕ) :
    (parseScopes ((ls.map fun l => l.length :: l).flatten ++ T)).take ls.length = ls := by
  have h1 := UKMpsParse_flat ls []
  have h2 := UKMpsParse_prefix T (ls, none)
  obtain ⟨Z, hZ⟩ := h2
  unfold parseScopes
  rw [List.foldl_append]
  simp only [List.nil_append] at h1
  rw [h1, ← hZ]
  simp

private theorem UKMpsParse_parse (S : Shape) (T : List ℕ) :
    parseShape (shapeNats S ++ T) = sdata S := by
  have hsc : (List.ofFn fun c => (scopeList S c).length :: (scopeList S c).map Fin.val) =
      (List.ofFn fun c => (scopeList S c).map Fin.val).map fun l => l.length :: l := by
    simp [List.map_ofFn, Function.comp_def]
  have hs : shapeNats S ++ T = S.n :: S.m :: ((List.ofFn fun x => S.dom x) ++
      (((List.ofFn fun c => (scopeList S c).map Fin.val).map fun l => l.length :: l).flatten ++ T)) := by
    simp [shapeNats, hsc, List.append_assoc]
  rw [hs]
  have hd : ((List.ofFn fun x => S.dom x) ++
      (((List.ofFn fun c => (scopeList S c).map Fin.val).map fun l => l.length :: l).flatten ++ T)).take S.n
        = List.ofFn fun x => S.dom x := List.take_left' (by simp)
  have hr : List.drop (2 + S.n) (S.n :: S.m :: ((List.ofFn fun x => S.dom x) ++
      (((List.ofFn fun c => (scopeList S c).map Fin.val).map fun l => l.length :: l).flatten ++ T))) =
      ((List.ofFn fun c => (scopeList S c).map Fin.val).map fun l => l.length :: l).flatten ++ T := by
    rw [show 2 + S.n = S.n + 2 by omega]
    simp
  have hsc2 := UKMpsParse_scopes (List.ofFn fun c => (scopeList S c).map Fin.val) T
  rw [List.length_ofFn] at hsc2
  unfold parseShape
  simp only [List.headD_cons, List.drop_succ_cons, List.drop_zero]
  rw [hd, hr, hsc2]
  rfl

private theorem UKMpsParse_splitLens : ∀ (Ls : List (List ℕ)),
    splitLens (Ls.map List.length) Ls.flatten = Ls
  | [] => by simp [splitLens]
  | a :: Ls => by
    simp only [List.map_cons, List.flatten_cons, splitLens]
    rw [List.take_left' rfl, List.drop_left' rfl, UKMpsParse_splitLens Ls]

private theorem UKMpsParse_len (M : MPSShape) (c : Fin M.S.m) :
    (scopeList M.S c).length = (M.ord c).length := by
  unfold scopeList
  rw [Finset.length_sort, ← M.ord_scope c, List.toFinset_card_of_nodup (M.ord_nodup c)]

private theorem UKMpsParse_scopeEq (S : Shape) (c : Fin S.m) :
    (sdata S).scope c = (scopeList S c).map Fin.val := by
  simp [SData.scope, sdata, List.getD_eq_getElem?_getD]

private theorem UKMpsParse_sum (m : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).sum = (List.ofFn fun c : Fin m => f c).sum := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.sum_ofFn, List.sum_ofFn,
      Fin.sum_univ_castSucc]
    simp

private theorem UKMpsParse_lenK (S : Shape) :
    (shapeNats S).length = 2 + S.n + ((List.range S.m).map fun c => ((sdata S).scope c).length + 1).sum := by
  rw [UKMpsParse_sum]
  simp [shapeNats, UKMpsParse_scopeEq, List.length_flatten, List.map_ofFn, List.sum_ofFn]
  omega

theorem mpsParse_mpsNats (M : MPSShape) : mpsParse (mpsNats M) = (sdata M.S, M.p, ordsOf M) := by
  have hN : mpsNats M = shapeNats M.S ++ ([M.p] ++ (ordsOf M).flatten) := by
    simp [mpsNats, ordsOf, List.append_assoc]
  have hP : parseShape (mpsNats M) = sdata M.S := by
    rw [hN]; exact UKMpsParse_parse _ _
  have hlens : (List.range (sdata M.S).m).map (fun c => ((sdata M.S).scope c).length) =
      (ordsOf M).map List.length := by
    apply List.ext_getElem
    · simp [ordsOf, sdata]
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, ordsOf, List.getElem_ofFn, List.length_map]
      have hi : i < M.S.m := by simpa [sdata] using h1
      rw [UKMpsParse_scopeEq M.S ⟨i, hi⟩]
      simp only [List.length_map]
      exact UKMpsParse_len M ⟨i, hi⟩
  have hk : 2 + (sdata M.S).n + ((List.range (sdata M.S).m).map fun c =>
      ((sdata M.S).scope c).length + 1).sum = (shapeNats M.S).length := (UKMpsParse_lenK M.S).symm
  have g1 : (shapeNats M.S ++ ([M.p] ++ (ordsOf M).flatten)).getD (shapeNats M.S).length 0 = M.p := by
    simp [List.getD_eq_getElem?_getD]
  have g2 : (shapeNats M.S ++ ([M.p] ++ (ordsOf M).flatten)).drop ((shapeNats M.S).length + 1) =
      (ordsOf M).flatten := by
    have h3 : List.drop ((shapeNats M.S).length + 1) ((shapeNats M.S ++ [M.p]) ++ (ordsOf M).flatten) =
        (ordsOf M).flatten := by
      apply List.drop_left'
      simp
    rw [← List.append_assoc]
    exact h3
  simp only [mpsParse]
  rw [hP, hN, hk, g1, g2, hlens, UKMpsParse_splitLens]

end RingCSP.Unif
