module

public import RingCSP.Cont.PMDefs
public import RingCSP.Cont.PGreedy

@[expose] public section

namespace RingCSP.Cont.Pack

open RingCSP.Cont

private theorem fnz_some (l : List ℕ) (i : ℕ) (h : firstNZ l = some i) :
    i < l.length ∧ l.getD i 0 ≠ 0 := by
  unfold firstNZ at h
  rw [List.findIdx?_eq_some_iff_getElem] at h
  obtain ⟨h, h1, -⟩ := h
  refine ⟨h, ?_⟩
  rw [List.getD_eq_getElem _ _ h]; simpa using h1

private theorem fnz_none (l : List ℕ) : firstNZ l = none ↔ ∀ i, l.getD i 0 = 0 := by
  unfold firstNZ
  rw [List.findIdx?_eq_none_iff]
  constructor
  · intro h i
    by_cases hi : i < l.length
    · rw [List.getD_eq_getElem _ _ hi]
      have := h l[i] (List.getElem_mem hi)
      simpa using this
    · rw [List.getD_eq_default _ _ (by omega)]
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := h i
    rw [List.getD_eq_getElem _ _ hi] at this
    simpa using this

section
variable (P : ℕ)

private theorem lcomb_length (a b : ℕ) (u v : List ℕ) :
    (lcomb P a u b v).length = min u.length v.length := by
  simp [lcomb]

private theorem lcomb_getD (a b : ℕ) (u v : List ℕ) (i : ℕ) :
    (lcomb P a u b v).getD i 0 = if i < u.length ∧ i < v.length then
      (a * u.getD i 0 + (P - b % P) * v.getD i 0) % P else 0 := by
  unfold lcomb
  split_ifs with hi
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_zipWith,
      List.getD_eq_getElem _ _ hi.1, List.getD_eq_getElem _ _ hi.2]
  · rw [List.getD_eq_default _ _ (by simp; omega)]

private theorem lcomb_lt (hP : 0 < P) (a b : ℕ) (u v : List ℕ) : ∀ e ∈ lcomb P a u b v, e < P := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  simp only [lcomb, List.getElem_zipWith]
  exact Nat.mod_lt _ hP

/-- Entries `< P`. -/
private def EOK (v : List ℕ) : Prop := ∀ e ∈ v, e < P

private theorem getD_lt (hP : 0 < P) {v : List ℕ} (hv : EOK P v) (i : ℕ) : v.getD i 0 < P := by
  by_cases hi : i < v.length
  · rw [List.getD_eq_getElem _ _ hi]; exact hv _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]; exact hP

/-- One reduction step. -/
private def step1 (v : List ℕ) (r : ℕ × List ℕ) : List ℕ :=
  if v.getD r.1 0 = 0 then v else lcomb P (r.2.getD r.1 0) v (v.getD r.1 0) r.2

private theorem reduceV_nil (v : List ℕ) : reduceV P [] v = v := rfl

private theorem reduceV_cons (r : ℕ × List ℕ) (rows : List (ℕ × List ℕ)) (v : List ℕ) :
    reduceV P (r :: rows) v = reduceV P rows (step1 P v r) := rfl

private theorem step1_eok (hP : 0 < P) (v : List ℕ) (r : ℕ × List ℕ) (hv : EOK P v) :
    EOK P (step1 P v r) := by
  unfold step1; split_ifs
  · exact hv
  · exact lcomb_lt P hP _ _ _ _

private theorem step1_len (v : List ℕ) (r : ℕ × List ℕ) : (step1 P v r).length ≤ v.length := by
  unfold step1; split_ifs
  · exact le_rfl
  · rw [lcomb_length]; exact min_le_left _ _

private theorem step1_len_eq (n : ℕ) (v : List ℕ) (r : ℕ × List ℕ) (hv : v.length = n)
    (hr : r.2.length = n) : (step1 P v r).length = n := by
  unfold step1; split_ifs
  · exact hv
  · rw [lcomb_length, hv, hr, min_self]

private theorem step1_keep (v : List ℕ) (r : ℕ × List ℕ) (q : ℕ) (hr : r.2.getD q 0 = 0)
    (hv : v.getD q 0 = 0) : (step1 P v r).getD q 0 = 0 := by
  unfold step1; split_ifs
  · exact hv
  · rw [lcomb_getD, hr, hv]; simp

private theorem step1_piv (hP : 0 < P) (v : List ℕ) (r : ℕ × List ℕ) (hv : EOK P v) :
    (step1 P v r).getD r.1 0 = 0 := by
  unfold step1; split_ifs with h
  · exact h
  · rw [lcomb_getD]
    split_ifs
    · have hc := getD_lt P hP hv r.1
      rw [Nat.mod_eq_of_lt hc]
      have : r.2.getD r.1 0 * v.getD r.1 0 + (P - v.getD r.1 0) * r.2.getD r.1 0 =
          r.2.getD r.1 0 * P := by
        rw [mul_comm (P - _), ← Nat.mul_add, Nat.add_sub_cancel' hc.le]
      rw [this, Nat.mul_mod_left]
    · rfl

private theorem reduceV_eok (hP : 0 < P) (rows : List (ℕ × List ℕ)) (v : List ℕ) (hv : EOK P v) :
    EOK P (reduceV P rows v) := by
  induction rows generalizing v with
  | nil => exact hv
  | cons r rows ih => rw [reduceV_cons]; exact ih _ (step1_eok P hP v r hv)

private theorem reduceV_len (rows : List (ℕ × List ℕ)) (v : List ℕ) :
    (reduceV P rows v).length ≤ v.length := by
  induction rows generalizing v with
  | nil => exact le_rfl
  | cons r rows ih => rw [reduceV_cons]; exact (ih _).trans (step1_len P v r)

private theorem reduceV_len_eq (n : ℕ) (rows : List (ℕ × List ℕ)) (hr : ∀ r ∈ rows, r.2.length = n)
    (v : List ℕ) (hv : v.length = n) : (reduceV P rows v).length = n := by
  induction rows generalizing v with
  | nil => exact hv
  | cons r rows ih =>
    rw [reduceV_cons]
    exact ih (fun s hs => hr s (List.mem_cons_of_mem _ hs)) _
      (step1_len_eq P n v r hv (hr r (List.mem_cons_self ..)))

private theorem reduceV_keep (rows : List (ℕ × List ℕ)) (q : ℕ) (hr : ∀ r ∈ rows, r.2.getD q 0 = 0)
    (v : List ℕ) (hv : v.getD q 0 = 0) : (reduceV P rows v).getD q 0 = 0 := by
  induction rows generalizing v with
  | nil => exact hv
  | cons r rows ih =>
    rw [reduceV_cons]
    exact ih (fun s hs => hr s (List.mem_cons_of_mem _ hs)) _
      (step1_keep P v r q (hr r (List.mem_cons_self ..)) hv)

/-- Row echelon structure: each pivot entry is nonzero, later rows vanish at it. -/
private def Good : List (ℕ × List ℕ) → Prop
  | [] => True
  | r :: rest => r.2.getD r.1 0 ≠ 0 ∧ (∀ s ∈ rest, s.2.getD r.1 0 = 0) ∧ Good rest

private theorem good_piv : ∀ rows : List (ℕ × List ℕ), Good rows → ∀ s ∈ rows, s.2.getD s.1 0 ≠ 0
  | [], _ => by simp
  | r :: rest, ⟨h1, _, h3⟩ => by
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact h1
    · exact good_piv rest h3 s hs

private theorem good_nodup : ∀ rows : List (ℕ × List ℕ), Good rows → (rows.map Prod.fst).Nodup
  | [], _ => by simp
  | r :: rest, ⟨_, h2, h3⟩ => by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, good_nodup rest h3⟩
    obtain ⟨s, hs, hse⟩ := List.mem_map.mp hm
    exact good_piv rest h3 s hs (hse ▸ h2 s hs)

private theorem good_append : ∀ (rows : List (ℕ × List ℕ)) (p : ℕ) (w : List ℕ), Good rows →
    (∀ r ∈ rows, w.getD r.1 0 = 0) → w.getD p 0 ≠ 0 → Good (rows ++ [(p, w)])
  | [], p, w, _, _, hw => ⟨hw, by simp, trivial⟩
  | r :: rest, p, w, ⟨h1, h2, h3⟩, hz, hw => by
    refine ⟨h1, fun s hs => ?_, good_append rest p w h3
      (fun s hs => hz s (List.mem_cons_of_mem _ hs)) hw⟩
    rcases List.mem_append.mp hs with hs | hs
    · exact h2 s hs
    · rw [List.mem_singleton.mp hs]; exact hz r (List.mem_cons_self ..)

private theorem reduceV_zero (hP : 0 < P) : ∀ (rows : List (ℕ × List ℕ)), Good rows →
    ∀ v : List ℕ, EOK P v → ∀ r ∈ rows, (reduceV P rows v).getD r.1 0 = 0
  | [], _, _, _ => by simp
  | r :: rest, ⟨_, h2, h3⟩, v, hv => by
    intro s hs
    rw [reduceV_cons]
    rcases List.mem_cons.mp hs with rfl | hs
    · exact reduceV_keep P rest s.1 h2 _ (step1_piv P hP v s hv)
    · exact reduceV_zero hP rest h3 _ (step1_eok P hP v r hv) s hs

private theorem gauss_fold_sub {α : Type} (vec : α → List ℕ) (C : List α)
    (st : List α × List (ℕ × List ℕ)) :
    ∃ t, t.Sublist C ∧ (C.foldl (gaussStep P vec) st).1 = st.1 ++ t := by
  induction C generalizing st with
  | nil => exact ⟨[], List.Sublist.slnil, by simp⟩
  | cons x C ih =>
    simp only [List.foldl_cons]
    obtain ⟨t, ht, he⟩ := ih (gaussStep P vec st x)
    unfold gaussStep at he ⊢
    split at he
    · exact ⟨t, ht.cons x, he⟩
    · exact ⟨x :: t, ht.cons_cons x, by simpa using he⟩

private theorem gauss_fold_len (hP : 0 < P) {α : Type} (vec : α → List ℕ) (n : ℕ)
    (C : List α) (hC : ∀ x ∈ C, (vec x).length ≤ n) (st : List α × List (ℕ × List ℕ))
    (h1 : st.1.length = st.2.length) (h2 : Good st.2) (h3 : ∀ r ∈ st.2, r.1 < n ∧ EOK P r.2) :
    (C.foldl (gaussStep P vec) st).1.length ≤ n := by
  induction C generalizing st with
  | nil =>
    simp only [List.foldl_nil, h1]
    have hnd := good_nodup _ h2
    rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup hnd]
    calc _ ≤ (Finset.range n).card := Finset.card_le_card (fun p hp => by
            simp only [List.mem_toFinset, List.mem_map] at hp
            obtain ⟨r, hr, rfl⟩ := hp
            exact Finset.mem_range.mpr (h3 r hr).1)
      _ = n := Finset.card_range n
  | cons x C ih =>
    simp only [List.foldl_cons]
    apply ih (fun y hy => hC y (List.mem_cons_of_mem _ hy))
    all_goals unfold gaussStep
    all_goals split
    · exact h1
    · simp [h1]
    · exact h2
    · next p hp =>
      have hv : EOK P ((vec x).map (· % P)) := by
        intro e he; obtain ⟨a, -, rfl⟩ := List.mem_map.mp he; exact Nat.mod_lt _ hP
      exact good_append _ _ _ h2 (reduceV_zero P hP _ h2 _ hv) (fnz_some _ _ hp).2
    · exact h3
    · next p hp =>
      have hv : EOK P ((vec x).map (· % P)) := by
        intro e he; obtain ⟨a, -, rfl⟩ := List.mem_map.mp he; exact Nat.mod_lt _ hP
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact h3 r hr
      · rw [List.mem_singleton.mp hr]
        refine ⟨?_, reduceV_eok P hP _ _ hv⟩
        have := (fnz_some _ _ hp).1
        have := reduceV_len P st.2 ((vec x).map (· % P))
        have := hC x (List.mem_cons_self ..)
        simp only [List.length_map] at *
        omega

end

theorem gaussSel_sublist (P : ℕ) {α : Type} (vec : α → List ℕ) (C : List α) :
    (gaussSel P vec C).Sublist C := by
  obtain ⟨t, ht, he⟩ := gauss_fold_sub P vec C ([], [])
  unfold gaussSel; rw [he]; simpa using ht

theorem gaussSel_length_le (P : ℕ) (hP : 1 ≤ P) {α : Type} (vec : α → List ℕ) (n : ℕ)
    (C : List α) (hC : ∀ x ∈ C, (vec x).length ≤ n) : (gaussSel P vec C).length ≤ n :=
  gauss_fold_len P hP vec n C hC ([], []) rfl trivial (by simp)

section
variable (P : ℕ)

private theorem natCast_ne [Fact P.Prime] (a : ℕ) (ha : a < P) (h0 : a ≠ 0) : (a : ZMod P) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => h0 (Nat.eq_zero_of_dvd_of_lt h ha)

private theorem toV_lcomb [Fact P.Prime] (n a b : ℕ) (u v : List ℕ) (h : u.length = v.length) :
    toVecZ P n (lcomb P a u b v) = (a : ZMod P) • toVecZ P n u - (b : ZMod P) • toVecZ P n v := by
  funext i
  simp only [toVecZ, lcomb_getD P a b u v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hb : b % P ≤ P := (Nat.mod_lt b (Nat.Prime.pos Fact.out)).le
  split_ifs with hi
  · rw [ZMod.natCast_mod]
    push_cast [Nat.cast_sub hb]
    rw [ZMod.natCast_self, ZMod.natCast_mod]; ring
  · have : ¬ (i : ℕ) < u.length := fun h' => hi ⟨h', h ▸ h'⟩
    rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]; simp

/-- The vectors of the rows. -/
private def rowSet (n : ℕ) (rows : List (ℕ × List ℕ)) : Set (Fin n → ZMod P) :=
  {z | ∃ r ∈ rows, toVecZ P n r.2 = z}

private theorem rowSet_cons (n : ℕ) (r : ℕ × List ℕ) (rows : List (ℕ × List ℕ)) :
    rowSet P n (r :: rows) = insert (toVecZ P n r.2) (rowSet P n rows) := by
  ext z; simp [rowSet, eq_comm]

private theorem rowSet_append (n : ℕ) (r : ℕ × List ℕ) (rows : List (ℕ × List ℕ)) :
    rowSet P n (rows ++ [r]) = insert (toVecZ P n r.2) (rowSet P n rows) := by
  ext z; simp [rowSet, eq_comm, or_comm]

private theorem reduceV_span [Fact P.Prime] (n : ℕ) : ∀ (rows : List (ℕ × List ℕ)), Good rows →
    (∀ r ∈ rows, r.2.length = n ∧ EOK P r.2) → ∀ v : List ℕ, v.length = n → EOK P v →
    ∃ u : ZMod P, u ≠ 0 ∧ toVecZ P n (reduceV P rows v) - u • toVecZ P n v ∈
      Submodule.span (ZMod P) (rowSet P n rows)
  | [], _, _, v, _, _ => ⟨1, one_ne_zero, by simp [reduceV_nil]⟩
  | r :: rest, ⟨h1, _, h3⟩, hr, v, hvl, hv => by
    have hP : 0 < P := Nat.Prime.pos Fact.out
    have hrr := hr r (List.mem_cons_self ..)
    obtain ⟨u1, hu1, hs⟩ := reduceV_span n rest h3 (fun s hs => hr s (List.mem_cons_of_mem _ hs))
      (step1 P v r) (step1_len_eq P n v r hvl hrr.1) (step1_eok P hP v r hv)
    rw [reduceV_cons]
    have hmono : Submodule.span (ZMod P) (rowSet P n rest) ≤
        Submodule.span (ZMod P) (rowSet P n (r :: rest)) :=
      Submodule.span_mono (by rw [rowSet_cons]; exact Set.subset_insert _ _)
    have hrmem : toVecZ P n r.2 ∈ Submodule.span (ZMod P) (rowSet P n (r :: rest)) :=
      Submodule.subset_span (by rw [rowSet_cons]; exact Set.mem_insert _ _)
    unfold step1 at hs ⊢
    split_ifs at hs ⊢ with hz
    · exact ⟨u1, hu1, hmono hs⟩
    · refine ⟨u1 * (r.2.getD r.1 0 : ZMod P),
        mul_ne_zero hu1 (natCast_ne P _ (getD_lt P hP hrr.2 _) h1), ?_⟩
      rw [toV_lcomb P n _ _ _ _ (by rw [hvl, hrr.1])] at hs
      have : toVecZ P n (reduceV P rest (lcomb P (r.2.getD r.1 0) v (v.getD r.1 0) r.2)) -
          (u1 * (r.2.getD r.1 0 : ZMod P)) • toVecZ P n v =
          (toVecZ P n (reduceV P rest (lcomb P (r.2.getD r.1 0) v (v.getD r.1 0) r.2)) -
            u1 • ((r.2.getD r.1 0 : ZMod P) • toVecZ P n v -
              (v.getD r.1 0 : ZMod P) • toVecZ P n r.2)) +
          (-(u1 * (v.getD r.1 0 : ZMod P))) • toVecZ P n r.2 := by
        rw [smul_sub, mul_smul, neg_smul, mul_smul]; abel
      rw [this]
      exact Submodule.add_mem _ (hmono hs) (Submodule.smul_mem _ _ hrmem)

private theorem span_zero [Fact P.Prime] (n : ℕ) : ∀ (rows : List (ℕ × List ℕ)), Good rows →
    (∀ r ∈ rows, r.2.length = n ∧ EOK P r.2) → ∀ z : Fin n → ZMod P,
    z ∈ Submodule.span (ZMod P) (rowSet P n rows) →
    (∀ r ∈ rows, ∀ h : r.1 < n, z ⟨r.1, h⟩ = 0) → z = 0
  | [], _, _, z, hz, _ => by
    simpa [rowSet] using hz
  | r :: rest, ⟨h1, h2, h3⟩, hr, z, hz, h0 => by
    have hP : 0 < P := Nat.Prime.pos Fact.out
    have hrr := hr r (List.mem_cons_self ..)
    rw [rowSet_cons, Submodule.mem_span_insert] at hz
    obtain ⟨c, z', hz', rfl⟩ := hz
    have hpn : r.1 < n := by
      by_contra hc
      exact h1 (List.getD_eq_default _ _ (by rw [hrr.1]; omega))
    -- `z'` vanishes at the pivot `r.1`
    have hz'p : z' ⟨r.1, hpn⟩ = 0 := by
      have hle : Submodule.span (ZMod P) (rowSet P n rest) ≤
          LinearMap.ker (LinearMap.proj (R := ZMod P) (φ := fun _ : Fin n => ZMod P) ⟨r.1, hpn⟩) := by
        rw [Submodule.span_le]
        rintro _ ⟨s, hs, rfl⟩
        simp only [toVecZ, SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply]
        rw [h2 s hs]; simp
      exact hle hz'
    have hc : c = 0 := by
      have := h0 r (List.mem_cons_self ..) hpn
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hz'p, add_zero, toVecZ] at this
      exact (mul_eq_zero.mp this).resolve_right (natCast_ne P _ (getD_lt P hP hrr.2 _) h1)
    subst hc
    rw [zero_smul, zero_add] at h0 ⊢
    exact span_zero n rest h3 (fun s hs => hr s (List.mem_cons_of_mem _ hs)) z' hz'
      (fun s hs => h0 s (List.mem_cons_of_mem _ hs))

private theorem span_insert_swap [Fact P.Prime] {M : Type} [AddCommGroup M] [Module (ZMod P) M] (s t : Set M)
    (a b : M) (u : ZMod P) (hu : u ≠ 0) (hst : Submodule.span (ZMod P) s = Submodule.span (ZMod P) t)
    (hab : b - u • a ∈ Submodule.span (ZMod P) t) :
    Submodule.span (ZMod P) (insert a s) = Submodule.span (ZMod P) (insert b t) := by
  rw [Submodule.span_insert, Submodule.span_insert, hst]
  apply le_antisymm
  · apply sup_le _ le_sup_right
    rw [Submodule.span_singleton_le_iff_mem]
    have : a = u⁻¹ • b - u⁻¹ • (b - u • a) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hu, one_smul]; abel
    rw [this]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self b))) (Submodule.mem_sup_right (Submodule.smul_mem _ _ hab))
  · apply sup_le _ le_sup_right
    rw [Submodule.span_singleton_le_iff_mem]
    have : b = (b - u • a) + u • a := by abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.mem_sup_right hab) (Submodule.mem_sup_left
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)))

end

section
variable (P : ℕ) [Fact P.Prime]

omit [Fact P.Prime] in
private theorem toV_mod (n : ℕ) (l : List ℕ) : toVecZ P n (l.map (· % P)) = toVecZ P n l := by
  funext i; simp only [toVecZ]
  by_cases hi : (i : ℕ) < l.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
      List.getD_eq_getElem _ _ hi, ZMod.natCast_mod]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

private theorem toV_eq_zero (n : ℕ) (w : List ℕ) (hw : EOK P w) (hl : w.length = n) :
    toVecZ P n w = 0 ↔ ∀ i, w.getD i 0 = 0 := by
  have hP : 0 < P := Nat.Prime.pos Fact.out
  constructor
  · intro h i
    by_cases hi : i < n
    · have := congrFun h ⟨i, hi⟩
      simp only [toVecZ, Pi.zero_apply] at this
      by_contra hne; exact natCast_ne P _ (getD_lt P hP hw i) hne this
    · exact List.getD_eq_default _ _ (by omega)
  · intro h; funext i; simp only [toVecZ, h, Nat.cast_zero, Pi.zero_apply]

omit [Fact P.Prime] in
private theorem keptSet_append {α : Type} (V : α → (Fin n → ZMod P)) (kept : List α) (x : α) :
    {v | ∃ y ∈ kept ++ [x], V y = v} = insert (V x) {v | ∃ y ∈ kept, V y = v} := by
  ext z; simp only [List.mem_append, List.mem_singleton, Set.mem_ofPred_eq, Set.mem_insert_iff]
  constructor
  · rintro ⟨y, hy | rfl, rfl⟩
    · exact Or.inr ⟨y, hy, rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨y, hy, rfl⟩)
    · exact ⟨x, Or.inr rfl, rfl⟩
    · exact ⟨y, Or.inl hy, rfl⟩

open Classical in
private theorem gauss_fold_eq {α : Type} (vec : α → List ℕ) (n : ℕ) (C : List α)
    (hC : ∀ x ∈ C, (vec x).length = n) (st : List α × List (ℕ × List ℕ))
    (h2 : Good st.2) (h3 : ∀ r ∈ st.2, r.2.length = n ∧ EOK P r.2)
    (h4 : Submodule.span (ZMod P) {v | ∃ y ∈ st.1, toVecZ P n (vec y) = v} =
      Submodule.span (ZMod P) (rowSet P n st.2)) :
    (C.foldl (gaussStep P vec) st).1 = C.foldl (fun kept x =>
      if toVecZ P n (vec x) ∈ Submodule.span (ZMod P) {v | ∃ y ∈ kept, toVecZ P n (vec y) = v}
      then kept else kept ++ [x]) st.1 := by
  induction C generalizing st with
  | nil => rfl
  | cons x C ih =>
    simp only [List.foldl_cons]
    have hP : 0 < P := Nat.Prime.pos Fact.out
    have hxl := hC x (List.mem_cons_self ..)
    have hC' := fun y hy => hC y (List.mem_cons_of_mem _ hy)
    have hv0l : ((vec x).map (· % P)).length = n := by simp [hxl]
    have hv0e : EOK P ((vec x).map (· % P)) := by
      intro e he; obtain ⟨a, -, rfl⟩ := List.mem_map.mp he; exact Nat.mod_lt _ hP
    obtain ⟨u, hu, hs⟩ := reduceV_span P n st.2 h2 h3 _ hv0l hv0e
    rw [toV_mod] at hs
    have hwl := reduceV_len_eq P n st.2 (fun r hr => (h3 r hr).1) _ hv0l
    have hwe := reduceV_eok P hP st.2 _ hv0e
    unfold gaussStep
    split
    · next hnone =>
      have hz := (toV_eq_zero P n _ hwe hwl).mpr ((fnz_none _).mp hnone)
      rw [hz, zero_sub, neg_mem_iff, Submodule.smul_mem_iff _ hu, ← h4] at hs
      rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]; exact ih hC' st h2 h3 h4
    · next p hp =>
      have hnin : toVecZ P n (vec x) ∉
          Submodule.span (ZMod P) {v | ∃ y ∈ st.1, toVecZ P n (vec y) = v} := by
        intro hin
        rw [h4] at hin
        have hw := Submodule.add_mem _ hs (Submodule.smul_mem _ u hin)
        rw [sub_add_cancel] at hw
        have h0 := span_zero P n st.2 h2 h3 _ hw (fun r hr h => by
          simp only [toVecZ]; rw [reduceV_zero P hP _ h2 _ hv0e r hr]; simp)
        exact (fnz_some _ _ hp).2 ((toV_eq_zero P n _ hwe hwl).mp h0 p)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnin)]
      apply ih hC'
      · exact good_append _ _ _ h2 (reduceV_zero P hP _ h2 _ hv0e) (fnz_some _ _ hp).2
      · intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact h3 r hr
        · rw [List.mem_singleton.mp hr]; exact ⟨hwl, hwe⟩
      · simp only
        rw [rowSet_append, keptSet_append]
        exact span_insert_swap P _ _ _ _ u hu h4 hs

end

theorem gaussSel_eq_greedy (P : ℕ) [Fact P.Prime] {α : Type} (vec : α → List ℕ) (n : ℕ)
    (C : List α) (hC : ∀ x ∈ C, (vec x).length = n) :
    gaussSel P vec C = greedy (ZMod P) (fun x => toVecZ P n (vec x)) C := by
  unfold gaussSel greedy
  exact gauss_fold_eq P vec n C hC ([], []) trivial (by simp) (by simp [rowSet])

end RingCSP.Cont.Pack
