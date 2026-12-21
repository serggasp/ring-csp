module

public import RingCSP.Zamir.ZHashLev1

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC

/-- Unit helper: `zOff` as a `Finset` sum, for `k` at most the length of the profile. -/
theorem ZHashExists_zOff_eq (t : LECT) (es : List ℕ) :
    ∀ k, k ≤ es.length → zOff t es k = ∑ l ∈ Finset.range k, zCell t (es.getD l 0) := by
  intro k
  induction k with
  | zero => intro _; simp [zOff]
  | succ k ih =>
    intro hk
    have hk' : k < es.length := hk
    have hs : zOff t es (k + 1) = zOff t es k + zCell t (es.getD k 0) := by
      unfold zOff
      rw [List.take_add_one, List.map_append, List.sum_append, List.getD_eq_getElem _ _ hk',
        List.getElem?_eq_getElem hk']
      simp
    rw [hs, ih (by omega), Finset.sum_range_succ]

/-- Unit helper: an earlier bucket block ends before a later one starts. -/
theorem ZHashExists_off_lt (t : LECT) (es : List ℕ) (i j : ℕ) (hij : i < j)
    (hj : j ≤ es.length) :
    zOff t es i + zCell t (es.getD i 0) ≤ zOff t es j := by
  rw [ZHashExists_zOff_eq t es i (by omega), ZHashExists_zOff_eq t es j hj]
  have h := Finset.sum_le_sum_of_subset (f := fun l => zCell t (es.getD l 0))
    (Finset.range_subset_range.mpr (show i + 1 ≤ j by omega))
  rw [Finset.sum_range_succ] at h
  exact h

/-- Unit helper: the inner list of a family of per-bucket pairs `(a_i, c_i)`, bounded by `G`. -/
theorem ZHashExists_build (G : ℕ → ℕ) (es : List ℕ) :
    ∀ ac : ℕ → ℕ × ℕ, (∀ i < es.length, (ac i).1 ≤ G (es.getD i 0) ∧ (ac i).2 ≤ G (es.getD i 0)) →
    ∃ r' : List ℕ, List.Forall₂ (· ≤ ·) r' (es.flatMap fun e => [G e, G e]) ∧
      ∀ i < es.length, r'.getD (2 * i) 0 = (ac i).1 ∧ r'.getD (2 * i + 1) 0 = (ac i).2 := by
  induction es with
  | nil => intro ac _; exact ⟨[], List.Forall₂.nil, fun i hi => absurd hi (by simp)⟩
  | cons e es ih =>
    intro ac hac
    obtain ⟨r'', hF, hget⟩ := ih (fun i => ac (i + 1)) (fun i hi => by
      have h := hac (i + 1) (by simp; omega)
      simpa using h)
    have h0 := hac 0 (by simp)
    simp only [List.getD_cons_zero] at h0
    refine ⟨(ac 0).1 :: (ac 0).2 :: r'', ?_, ?_⟩
    · simp only [List.flatMap_cons, List.cons_append, List.nil_append]
      exact List.Forall₂.cons h0.1 (List.Forall₂.cons h0.2 hF)
    · intro i hi
      cases i with
      | zero => simp
      | succ j =>
        have hj : j < es.length := by simpa using hi
        obtain ⟨h1, h2⟩ := hget j hj
        simp only [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, List.getD_cons_succ]
        exact ⟨h1, h2⟩

/-- Unit helper: a set of bucket-`i` codes, with level-1 values `< 2^L₂`, is hashed injectively
by a pair of a polynomial hash and a multiplicative hash, when the counts fit. -/
theorem ZHashExists_bucket (q cell L2 : ℕ) (hq : q.Prime) (hcell : 1 ≤ cell) (S : Finset ℕ)
    (hS : ∀ y ∈ S, y < 2 ^ L2) (hc1 : S.card * S.card * L2 < q)
    (hc2 : S.card * (S.card - 1) < cell) :
    ∃ a < q, ∃ c, 1 ≤ c ∧ c < q ∧
      Set.InjOn (fun y => mulHash q cell c (polyHash q a y L2)) (↑S : Set ℕ) := by
  obtain ⟨a, ha, hinj⟩ := polyHash_inj_exists q hq L2 S hS hc1
  have hcard : (S.image (fun y => polyHash q a y L2)).card = S.card :=
    Finset.card_image_of_injOn hinj
  have hlt : ∀ y ∈ S.image (fun y => polyHash q a y L2), y < q := by
    intro y hy
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hy
    exact polyHash_lt _ _ _ _ hq.pos
  obtain ⟨c, hc1', hcq, hinj2⟩ :=
    mulHash_inj_exists q hq cell hcell _ hlt (by rw [hcard]; exact hc2)
  refine ⟨a, ha, c, hc1', hcq, ?_⟩
  intro y1 hy1 y2 hy2 heq
  have h1 : polyHash q a y1 L2 ∈ (↑(S.image (fun y => polyHash q a y L2)) : Set ℕ) :=
    Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hy1))
  have h2 : polyHash q a y2 L2 ∈ (↑(S.image (fun y => polyHash q a y L2)) : Set ℕ) :=
    Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hy2))
  have heq' : mulHash q cell c (polyHash q a y1 L2) = mulHash q cell c (polyHash q a y2 L2) :=
    heq
  exact hinj (Finset.mem_coe.mp hy1) (Finset.mem_coe.mp hy2) (hinj2 h1 h2 heq')

/-- **The hash family is perfect for `K`-sets**: for every set `X` of `2m` codes there is a
member of the family (a kept outer list, an inner list) injective on `X`. -/
theorem zHash_exists (t : LECT) (X : Finset ℕ) (hX : X.card = 2 * zm t)
    (hlt : ∀ z ∈ X, z < 2 ^ zL t) :
    ∃ r ∈ boundedLists (outB t), zGood t r = true ∧
      ∃ r' ∈ boundedLists (inB t r), Set.InjOn (zHash t r r') (↑X : Set ℕ) := by
  obtain ⟨r, hr, hgood, hinj1, hbk⟩ := zLevel1_exists t X hX hlt
  obtain ⟨-, hlen, -, -, -, -⟩ := outB_mem t r hr
  have hB1 : 1 ≤ zBm (zm t) := Nat.le_add_left 1 _
  have hR1 : 1 ≤ zK2m (zm t) := by unfold zK2m; exact le_max_left _ _
  have hL2 : ∀ z ∈ X, zLev1 t r z < 2 ^ zL2m (zm t) := by
    intro z _
    have h1 : zLev1 t r z < zK2m (zm t) := by
      unfold zLev1; exact mulHash_lt _ _ _ _ hR1
    have h2 : zK2m (zm t) < 2 ^ zL2m (zm t) := by
      unfold zL2m; exact Nat.lt_size_self _
    omega
  have hbucket : ∀ z, zBucket t r (zLev1 t r z) < (zEs r).length := by
    intro z
    rw [hlen]
    unfold zBucket
    exact mulHash_lt _ _ _ _ hB1
  -- the per-bucket choice of the inner parameters
  have hloc : ∀ i : ℕ, ∃ p : ℕ × ℕ, i < (zEs r).length →
      (p.1 < zQ t ((zEs r).getD i 0) ∧ 1 ≤ p.2 ∧ p.2 < zQ t ((zEs r).getD i 0) ∧
        Set.InjOn (fun z => mulHash (zQ t ((zEs r).getD i 0)) (zCell t ((zEs r).getD i 0)) p.2
          (polyHash (zQ t ((zEs r).getD i 0)) p.1 (zLev1 t r z) (zL2m (zm t))))
          ↑(X.filter fun z => zBucket t r (zLev1 t r z) = i)) := by
    intro i
    by_cases hi : i < (zEs r).length
    · have hi' : i < zBm (zm t) := by omega
      obtain ⟨hte, hEi⟩ := hbk i hi'
      generalize (zEs r).getD i 0 = e at hte hEi ⊢
      have hcell : zCell t e = 4 ^ e := by
        unfold zCell; rw [min_eq_left hEi]
      obtain ⟨hqp, hqlo, -⟩ := zQ_spec t e
      rw [hcell] at hqlo
      set F := X.filter (fun z => zBucket t r (zLev1 t r z) = i) with hF
      have hFX : (↑F : Set ℕ) ⊆ ↑X := Finset.coe_subset.mpr (Finset.filter_subset _ _)
      have hinjF : Set.InjOn (zLev1 t r) ↑F := hinj1.mono hFX
      have hcardS : (F.image (zLev1 t r)).card = F.card := Finset.card_image_of_injOn hinjF
      have hSlt : ∀ y ∈ F.image (zLev1 t r), y < 2 ^ zL2m (zm t) := by
        intro y hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        exact hL2 z (Finset.mem_filter.mp hz).1
      have hpow : F.card * F.card < 4 ^ e := by
        have h2 : (4:ℕ) ^ e = 2 ^ e * 2 ^ e := by
          rw [show (4:ℕ) = 2 * 2 by norm_num, mul_pow]
        rw [h2]
        exact Nat.mul_lt_mul'' hte hte
      have hc1 : F.card * F.card * zL2m (zm t) < zQ t e := by
        have h3 := Nat.mul_le_mul_right (zL2m (zm t)) hpow.le
        linarith
      have hc2 : F.card * (F.card - 1) < zCell t e := by
        rw [hcell]
        exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) hpow
      obtain ⟨a, ha, c, hc1', hcq, hinjS⟩ :=
        ZHashExists_bucket (zQ t e) (zCell t e) (zL2m (zm t)) hqp (zCell_pos t e)
          (F.image (zLev1 t r)) hSlt (by rw [hcardS]; exact hc1) (by rw [hcardS]; exact hc2)
      refine ⟨(a, c), fun _ => ⟨ha, hc1', hcq, ?_⟩⟩
      intro z hz w hw hEq
      have hEq' : mulHash (zQ t e) (zCell t e) c (polyHash (zQ t e) a (zLev1 t r z) (zL2m (zm t)))
          = mulHash (zQ t e) (zCell t e) c (polyHash (zQ t e) a (zLev1 t r w) (zL2m (zm t))) :=
        hEq
      have hy := hinjS
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hz)))
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hw))) hEq'
      exact hinjF hz hw hy
    · exact ⟨(0, 0), fun h => absurd h hi⟩
  choose ac hac using hloc
  obtain ⟨r', hr'F, hr'get⟩ := ZHashExists_build (fun e => zQ t e - 1) (zEs r) ac (fun i hi => by
    obtain ⟨h1, h2, h3, h4⟩ := hac i hi
    show (ac i).1 ≤ zQ t ((zEs r).getD i 0) - 1 ∧ (ac i).2 ≤ zQ t ((zEs r).getD i 0) - 1
    exact ⟨by omega, by omega⟩)
  have hmem : r' ∈ boundedLists (inB t r) :=
    (mem_boundedLists_iff _ _).2 (by unfold inB; exact hr'F)
  refine ⟨r, hr, hgood, r', hmem, ?_⟩
  -- the value of the hash at a point, in terms of its bucket
  have hH : ∀ z, zHash t r r' z = 2 * zm t + zOff t (zEs r) (zBucket t r (zLev1 t r z)) +
      mulHash (zQ t ((zEs r).getD (zBucket t r (zLev1 t r z)) 0))
        (zCell t ((zEs r).getD (zBucket t r (zLev1 t r z)) 0))
        (ac (zBucket t r (zLev1 t r z))).2
        (polyHash (zQ t ((zEs r).getD (zBucket t r (zLev1 t r z)) 0))
          (ac (zBucket t r (zLev1 t r z))).1 (zLev1 t r z) (zL2m (zm t))) := by
    intro z
    obtain ⟨h1, h2⟩ := hr'get _ (hbucket z)
    dsimp only [zHash]
    rw [h1, h2]
  have hM : ∀ z, mulHash (zQ t ((zEs r).getD (zBucket t r (zLev1 t r z)) 0))
        (zCell t ((zEs r).getD (zBucket t r (zLev1 t r z)) 0))
        (ac (zBucket t r (zLev1 t r z))).2
        (polyHash (zQ t ((zEs r).getD (zBucket t r (zLev1 t r z)) 0))
          (ac (zBucket t r (zLev1 t r z))).1 (zLev1 t r z) (zL2m (zm t)))
      < zCell t ((zEs r).getD (zBucket t r (zLev1 t r z)) 0) :=
    fun z => mulHash_lt _ _ _ _ (zCell_pos _ _)
  intro z hz w hw hEq
  have hz' := Finset.mem_coe.mp hz
  have hw' := Finset.mem_coe.mp hw
  rw [hH z, hH w] at hEq
  rcases Nat.lt_trichotomy (zBucket t r (zLev1 t r z)) (zBucket t r (zLev1 t r w)) with
    hlt2 | heq2 | hgt2
  · exfalso
    have hd := ZHashExists_off_lt t (zEs r) _ _ hlt2 (hbucket w).le
    have hcz := hM z
    omega
  · rw [← heq2] at hEq
    have hMeq : mulHash (zQ t ((zEs r).getD (zBucket t r (zLev1 t r z)) 0))
        (zCell t ((zEs r).getD (zBucket t r (zLev1 t r z)) 0))
        (ac (zBucket t r (zLev1 t r z))).2
        (polyHash (zQ t ((zEs r).getD (zBucket t r (zLev1 t r z)) 0))
          (ac (zBucket t r (zLev1 t r z))).1 (zLev1 t r z) (zL2m (zm t)))
        = mulHash (zQ t ((zEs r).getD (zBucket t r (zLev1 t r z)) 0))
        (zCell t ((zEs r).getD (zBucket t r (zLev1 t r z)) 0))
        (ac (zBucket t r (zLev1 t r z))).2
        (polyHash (zQ t ((zEs r).getD (zBucket t r (zLev1 t r z)) 0))
          (ac (zBucket t r (zLev1 t r z))).1 (zLev1 t r w) (zL2m (zm t))) := by
      omega
    obtain ⟨-, -, -, hinjF⟩ := hac (zBucket t r (zLev1 t r z)) (hbucket z)
    have hzF : z ∈ X.filter (fun z' => zBucket t r (zLev1 t r z') = zBucket t r (zLev1 t r z)) :=
      Finset.mem_filter.mpr ⟨hz', rfl⟩
    have hwF : w ∈ X.filter (fun z' => zBucket t r (zLev1 t r z') = zBucket t r (zLev1 t r z)) :=
      Finset.mem_filter.mpr ⟨hw', heq2.symm⟩
    exact hinjF (Finset.mem_coe.mpr hzF) (Finset.mem_coe.mpr hwF) hMeq
  · exfalso
    have hd := ZHashExists_off_lt t (zEs r) _ _ hgt2 (hbucket z).le
    have hcw := hM w
    omega

end RingCSP.Zamir
