module

public import RingCSP.Sparse2.LDefs
public import RingCSP.Sparse2.LComb
public import RingCSP.Sparse.HashLen

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree

/-- A segment of an orbit: from `o`, the points `l`, ending at `o'`. -/
private inductive LIdx_Seg {τ : Type} (nxt : τ → Option τ) : Option τ → List τ → Option τ → Prop
  | nil {o : Option τ} : LIdx_Seg nxt o [] o
  | cons {x : τ} {l : List τ} {o' : Option τ} : LIdx_Seg nxt (nxt x) l o' →
      LIdx_Seg nxt (some x) (x :: l) o'

private theorem LIdx_Seg_append {τ : Type} {nxt : τ → Option τ} {o o' o'' : Option τ}
    {l l' : List τ} (h : LIdx_Seg nxt o l o') (h' : LIdx_Seg nxt o' l' o'') :
    LIdx_Seg nxt o (l ++ l') o'' := by
  induction h with
  | nil => exact h'
  | cons _ ih => exact .cons (ih h')

private theorem LIdx_Seg_orbit {τ : Type} {nxt : τ → Option τ} {o : Option τ} {l : List τ}
    (h : LIdx_Seg nxt o l none) : Stepped.Orbit nxt o l := by
  generalize e : (none : Option τ) = z at h
  induction h with
  | nil => subst e; exact .nil
  | cons _ ih => exact .cons (ih e)

theorem LIdx_orbitL {τ : Type} {nxt : τ → Option τ} {o : Option τ} {l : List τ}
    (h : Stepped.Orbit nxt o l) (k : ℕ) (hk : l.length + 1 ≤ k) : orbitL nxt k o = l := by
  induction h generalizing k with
  | nil => obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩; rfl
  | cons _ ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [orbitL]
    rw [ih k (by simp at hk; omega)]

private theorem LIdx_orbitL_length {τ : Type} (nxt : τ → Option τ) :
    ∀ (k : ℕ) (o : Option τ), (orbitL nxt k o).length ≤ k
  | 0, _ => by simp [orbitL]
  | _ + 1, none => by simp [orbitL]
  | k + 1, some x => by
    simp only [orbitL, List.length_cons]
    have := LIdx_orbitL_length nxt k (nxt x)
    omega

/-- What follows the last index of the block `hi`. -/
private def LIdx_afterHi (lc : LCtx) (hi : ℕ) : Option LIdx :=
  if hi + 1 < lHL lc then some (hi + 1, [], 0) else none

/-- What follows the last index of the block `(hi, R)`. -/
private def LIdx_afterR (lc : LCtx) (hi : ℕ) (R : List ℕ) : Option LIdx :=
  match combNextR (lcC lc) (lcA lc) R with
    | some R' => some (hi, R', 0)
    | none => if hi + 1 < lHL lc then some (hi + 1, [], 0) else none

private theorem LIdx_next_eq (lc : LCtx) (hi p : ℕ) (R : List ℕ) :
    lopNext lc (hi, R, p) =
      if p + 1 < lQ lc then some (hi, R, p + 1) else LIdx_afterR lc hi R := rfl

private theorem LIdx_segP (lc : LCtx) (hi : ℕ) (R : List ℕ) :
    ∀ n p : ℕ, p + (n + 1) = lQ lc →
      LIdx_Seg (lopNext lc) (some (hi, R, p)) ((List.range' p (n + 1)).map fun q => (hi, R, q))
        (LIdx_afterR lc hi R)
  | 0, p, h => by
    rw [Nat.zero_add, List.range'_one, List.map_cons, List.map_nil]
    refine .cons ?_
    rw [LIdx_next_eq, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    exact .nil
  | n + 1, p, h => by
    rw [List.range'_succ, List.map_cons]
    refine .cons ?_
    rw [LIdx_next_eq, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    exact LIdx_segP lc hi R n (p + 1) (by omega)

private def LIdx_blk (lc : LCtx) (hi : ℕ) : List LIdx :=
  (combList (lcC lc) (lcA lc)).flatMap fun R => (List.range (lQ lc)).map fun q => (hi, R, q)

private def LIdx_explicit (lc : LCtx) : List LIdx :=
  (List.range (lHL lc)).flatMap fun hi => LIdx_blk lc hi

private theorem LIdx_segR (lc : LCtx) (hQ : 0 < lQ lc) (hi : ℕ) :
    ∀ (L : List (List ℕ)) (R : List ℕ), Stepped.Orbit (combNextR (lcC lc) (lcA lc)) (some R) L →
      LIdx_Seg (lopNext lc) (some (hi, R, 0))
        (L.flatMap fun R => (List.range (lQ lc)).map fun q => (hi, R, q)) (LIdx_afterHi lc hi)
  | [], R, h => by cases h
  | R0 :: L, R, h => by
    cases h with
    | cons h' =>
    rw [List.flatMap_cons]
    rw [List.range_eq_range']
    have e1 : lQ lc = lQ lc - 1 + 1 := by omega
    refine LIdx_Seg_append (o' := LIdx_afterR lc hi R0) ?_ ?_
    · rw [e1]; exact LIdx_segP lc hi R0 (lQ lc - 1) 0 (by omega)
    · rcases hc : combNextR (lcC lc) (lcA lc) R0 with _ | R'
      · rw [hc] at h'
        cases h'
        simp only [List.flatMap_nil]
        unfold LIdx_afterR LIdx_afterHi
        rw [hc]
        exact .nil
      · rw [hc] at h'
        have := LIdx_segR lc hQ hi L R' h'
        unfold LIdx_afterR
        rw [hc]
        simpa [List.range_eq_range'] using this

private theorem LIdx_segH (lc : LCtx) (hQ : 0 < lQ lc) (hac : Stepped.Orbit
    (combNextR (lcC lc) (lcA lc)) (some []) (combList (lcC lc) (lcA lc))) :
    ∀ n hi : ℕ, hi + (n + 1) = lHL lc →
      LIdx_Seg (lopNext lc) (some (hi, [], 0))
        ((List.range' hi (n + 1)).flatMap fun h => LIdx_blk lc h) none
  | 0, hi, h => by
    rw [Nat.zero_add, List.range'_one, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have := LIdx_segR lc hQ hi _ [] hac
    unfold LIdx_afterHi at this
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))] at this
    exact this
  | n + 1, hi, h => by
    rw [List.range'_succ, List.flatMap_cons]
    refine LIdx_Seg_append (LIdx_segR lc hQ hi _ [] hac) ?_
    unfold LIdx_afterHi
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    exact LIdx_segH lc hQ hac n (hi + 1) (by omega)

private theorem LIdx_orbit_explicit (lc : LCtx) (ha : 1 ≤ lcA lc) (hac : lcA lc ≤ lcC lc) :
    Stepped.Orbit (lopNext lc) (lopStart lc) (LIdx_explicit lc) := by
  unfold lopStart
  by_cases h : 0 < lHL lc ∧ 0 < lQ lc
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    apply LIdx_Seg_orbit
    have := LIdx_segH lc h.2 (LComb_orbit _ _ ha hac) (lHL lc - 1) 0 (by omega)
    unfold LIdx_explicit
    rw [List.range_eq_range']
    have e1 : lHL lc = lHL lc - 1 + 1 := by omega
    rw [e1]
    exact this
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    have : LIdx_explicit lc = [] := by
      unfold LIdx_explicit LIdx_blk
      rcases Nat.eq_zero_or_pos (lHL lc) with h1 | h1
      · simp [h1]
      · have h2 : lQ lc = 0 := by omega
        simp [h2]
    rw [this]
    exact .nil

private theorem LIdx_explicit_length (lc : LCtx) :
    (LIdx_explicit lc).length = lHL lc * (combList (lcC lc) (lcA lc)).length * lQ lc := by
  unfold LIdx_explicit LIdx_blk
  simp [List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_assoc]

private theorem LIdx_eq (lc : LCtx) (ha : 1 ≤ lcA lc) (hac : lcA lc ≤ lcC lc) :
    lopIdxList lc = LIdx_explicit lc := by
  unfold lopIdxList
  apply LIdx_orbitL (LIdx_orbit_explicit lc ha hac)
  rw [LIdx_explicit_length]
  have := LIdx_orbitL_length (combNextR (lcC lc) (lcA lc)) (2 ^ lcC lc + 1) (some [])
  have h2 : (combList (lcC lc) (lcA lc)).length ≤ 2 ^ lcC lc + 1 := this
  have := Nat.mul_le_mul_right (lQ lc) (Nat.mul_le_mul_left (lHL lc) h2)
  omega

private theorem LIdx_getElem_flatMap {α β : Type} (P : ℕ) (f : α → List β)
    (hf : ∀ a, (f a).length = P) :
    ∀ (l : List α) (q r : ℕ), r < P → (l.flatMap f)[q * P + r]? = (l[q]?).bind fun a => (f a)[r]?
  | [], q, r, _ => by simp
  | a :: l, q, r, hr => by
    rw [List.flatMap_cons]
    rcases q with _ | q
    · rw [List.getElem?_append_left (by rw [hf]; omega)]
      simp
    · rw [List.getElem?_append_right (by rw [hf]; nlinarith), hf]
      have : (q + 1) * P + r - P = q * P + r := by rw [Nat.succ_mul]; omega
      rw [this, LIdx_getElem_flatMap P f hf l q r hr]
      simp

private theorem LIdx_sumR (c : ℕ) :
    ∀ R : List ℕ, (∀ x ∈ R, 1 ≤ x ∧ x ≤ c) →
      (R.map fun x => size x + 1).sum ≤ R.length * (Nat.size c + 2)
  | [], _ => by simp
  | x :: R, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have e : size x = Nat.size x + 1 := rfl
    have h1 := LIdx_sumR c R fun y hy => h y (by simp [hy])
    have h2 : Nat.size x ≤ Nat.size c := Nat.size_le_size (h x (by simp)).2
    rw [Nat.succ_mul]
    omega

theorem LIdx_orbit (lc : LCtx) (ha : 1 ≤ lcA lc) (hac : lcA lc ≤ lcC lc) :
    Stepped.Orbit (lopNext lc) (lopStart lc) (lopIdxList lc) := by
  rw [LIdx_eq lc ha hac]
  exact LIdx_orbit_explicit lc ha hac

theorem LIdx_mem (lc : LCtx) (ha : 1 ≤ lcA lc) (hac : lcA lc ≤ lcC lc) (x : LIdx) :
    x ∈ lopIdxList lc ↔
      x.1 < lHL lc ∧ x.2.1 ∈ combList (lcC lc) (lcA lc) ∧ x.2.2 < lQ lc := by
  rw [LIdx_eq lc ha hac]
  obtain ⟨hi, R, p⟩ := x
  unfold LIdx_explicit LIdx_blk
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨h, hh, R', hR', q, hq, e⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨hh, hR', hq⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨hi, h1, R, h2, p, h3, rfl⟩

theorem LIdx_length (lc : LCtx) (ha : 1 ≤ lcA lc) (hac : lcA lc ≤ lcC lc) :
    (lopIdxList lc).length = lHL lc * (combList (lcC lc) (lcA lc)).length * lQ lc := by
  rw [LIdx_eq lc ha hac, LIdx_explicit_length]

theorem LIdx_size (lc : LCtx) (ha : 1 ≤ lcA lc) (hac : lcA lc ≤ lcC lc) (x : LIdx)
    (hx : x ∈ lopIdxList lc) :
    size x ≤ size (lHL lc) + size (lQ lc) + (lcA lc + 1) * (size (lcC lc) + 2) + 1 := by
  obtain ⟨h1, h2, h3⟩ := (LIdx_mem lc ha hac x).1 hx
  obtain ⟨hi, R, p⟩ := x
  obtain ⟨hl, -, hR⟩ := (LComb_mem _ _ ha hac R).1 h2
  have s1 : Nat.size hi ≤ Nat.size (lHL lc) := Nat.size_le_size h1.le
  have s2 : Nat.size p ≤ Nat.size (lQ lc) := Nat.size_le_size h3.le
  have s3 := LIdx_sumR _ R hR
  have s4 : R.length * (Nat.size (lcC lc) + 2) ≤ (lcA lc + 1) * (Nat.size (lcC lc) + 2) :=
    Nat.mul_le_mul_right _ (by omega)
  simp only [size_prod, size_nat, size_list] at *
  nlinarith

theorem LIdx_hash (N hi : ℕ) (hN : 1 ≤ N)
    (hhi : hi < (leastPrimeAbove N - 1) * leastPrimeAbove N) :
    (hashList N)[hi]? = some (1 + hi / leastPrimeAbove N, hi % leastPrimeAbove N) := by
  have _hN := hN
  set P := leastPrimeAbove N with hP
  have hP0 : 0 < P := by
    rcases Nat.eq_zero_or_pos P with h | h
    · rw [h] at hhi; simp at hhi
    · exact h
  unfold hashList
  rw [← hP]
  have hq : hi / P < P - 1 := by
    rw [Nat.div_lt_iff_lt_mul hP0]; exact hhi
  have e : hi = hi / P * P + hi % P := (Nat.div_add_mod' hi P).symm
  conv_lhs => rw [e]
  rw [LIdx_getElem_flatMap P _ (fun _ => by simp) _ _ _ (Nat.mod_lt _ hP0)]
  rw [List.getElem?_range' hq]
  simp [Nat.mod_lt _ hP0, Nat.add_comm]

theorem LIdx_hashP (N c hi v : ℕ) :
    hashP (leastPrimeAbove N) c hi v =
      hashApply N c (1 + hi / leastPrimeAbove N, hi % leastPrimeAbove N) v := by
  rfl

end RingCSP.Sparse2
