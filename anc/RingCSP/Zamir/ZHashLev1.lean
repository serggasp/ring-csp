module

public import RingCSP.Zamir.ZPolyInj
public import RingCSP.Zamir.ZMulInj
public import RingCSP.Zamir.ZBucket
public import RingCSP.Zamir.ZProfile
public import RingCSP.Zamir.ZFamCount

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC

/-- Unit helper: a sum over `List.range` is the `Finset` sum. -/
theorem ZHashLev1_list_sum (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- Unit helper: a list bounded entrywise by `E` is related to `replicate (length) E`. -/
theorem ZHashLev1_forall2 (es : List ℕ) (E : ℕ) (hb : ∀ e ∈ es, e ≤ E) :
    List.Forall₂ (· ≤ ·) es (List.replicate es.length E) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [List.length_cons, List.replicate_succ]
    exact List.Forall₂.cons (hb e (by simp))
      (ih fun x hx => hb x (by simp [hx]))

/-- Unit helper: an outer list with a valid profile lies in `boundedLists (outB t)`. -/
theorem ZHashLev1_outer_mem (t : LECT) (a b c : ℕ) (es : List ℕ) (ha : a < zP1 t)
    (hb : b < zP1 t) (hc : c < zP1 t) (hlen : es.length = zBm (zm t))
    (hes : ∀ e ∈ es, e ≤ zEm (zm t)) :
    [a, b, c] ++ es ∈ boundedLists (outB t) := by
  rw [mem_boundedLists_iff]
  unfold outB
  rw [← hlen]
  exact List.rel_append
    (List.Forall₂.cons (show a ≤ zP1 t - 1 by omega)
      (List.Forall₂.cons (show b ≤ zP1 t - 1 by omega)
        (List.Forall₂.cons (show c ≤ zP1 t - 1 by omega) List.Forall₂.nil)))
    (ZHashLev1_forall2 es _ hes)

/-- Unit helper: the level-1 bound `2m(2m−1) < max 1 (4m²)`. -/
theorem ZHashLev1_K_lt (m : ℕ) : 2 * m * (2 * m - 1) < max 1 (4 * m * m) := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    simp
  · refine lt_of_lt_of_le ?_ (le_max_right _ _)
    have h1 : 2 * m - 1 < 2 * m := by omega
    have h2 : 2 * m * (2 * m - 1) < 2 * m * (2 * m) :=
      Nat.mul_lt_mul_of_pos_left h1 (by omega)
    calc 2 * m * (2 * m - 1) < 2 * m * (2 * m) := h2
      _ = 4 * m * m := by ring

/-- Level 1 and the bucketing: an outer list with a kept profile, `zLev1` injective on `X`, and
every bucket's load below `2^{e_i}`. -/
theorem zLevel1_exists (t : LECT) (X : Finset ℕ) (hX : X.card = 2 * zm t)
    (hlt : ∀ z ∈ X, z < 2 ^ zL t) :
    ∃ r ∈ boundedLists (outB t), zGood t r = true ∧ Set.InjOn (zLev1 t r) (↑X : Set ℕ) ∧
      ∀ i < zBm (zm t),
        (X.filter fun z => zBucket t r (zLev1 t r z) = i).card < 2 ^ ((zEs r).getD i 0) ∧
          (zEs r).getD i 0 ≤ zEm (zm t) := by
  obtain ⟨hpp, hpl, -⟩ := zP1_spec t
  have hp2 := hpp.two_le
  have hR1 : 1 ≤ zK2m (zm t) := by unfold zK2m; exact le_max_left _ _
  have hR_lt : zK2m (zm t) < zP1 t := by
    have h4 : 4 * zm t * zm t ≤ 4 * zm t * zm t * (zL t + 1) := by
      nlinarith [Nat.zero_le (zm t * zm t * zL t)]
    unfold zK2m
    apply max_lt
    · omega
    · omega
  -- level 1: the polynomial hash
  have hXL : X.card * X.card * zL t < zP1 t := by
    rw [hX]
    nlinarith [Nat.zero_le (zm t * zm t * zL t)]
  obtain ⟨a₁, ha₁, hinj₁⟩ := polyHash_inj_exists (zP1 t) hpp (zL t) X hlt hXL
  obtain ⟨Y₁, hY₁⟩ : ∃ Y₁ : Finset ℕ,
      Y₁ = X.image (fun z => polyHash (zP1 t) a₁ z (zL t)) := ⟨_, rfl⟩
  have hY₁card : Y₁.card = 2 * zm t := by
    rw [hY₁, Finset.card_image_of_injOn hinj₁, hX]
  have hY₁lt : ∀ y ∈ Y₁, y < zP1 t := by
    intro y hy
    rw [hY₁] at hy
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hy
    exact polyHash_lt _ _ _ _ hpp.pos
  -- level 1: the multiplicative hash
  have hK : Y₁.card * (Y₁.card - 1) < zK2m (zm t) := by
    rw [hY₁card]
    unfold zK2m
    exact ZHashLev1_K_lt (zm t)
  obtain ⟨b₁, -, hb₁, hinj₂⟩ := mulHash_inj_exists (zP1 t) hpp (zK2m (zm t)) hR1 Y₁ hY₁lt hK
  obtain ⟨Y, hY⟩ : ∃ Y : Finset ℕ,
      Y = Y₁.image (mulHash (zP1 t) (zK2m (zm t)) b₁) := ⟨_, rfl⟩
  have hYcard : Y.card = 2 * zm t := by
    rw [hY, Finset.card_image_of_injOn hinj₂, hY₁card]
  have hYlt : ∀ y ∈ Y, y < zP1 t := by
    intro y hy
    rw [hY] at hy
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hy
    exact (mulHash_lt _ _ _ _ hR1).trans hR_lt
  -- bucketing: the multiplicative hash into `zBm` buckets
  have hB1 : 1 ≤ zBm (zm t) := by
    unfold zBm
    exact Nat.le_add_left 1 _
  obtain ⟨b₂, hb₂1, hb₂, hbk⟩ := mulHash_bucket_exists (zP1 t) hpp (zBm (zm t)) hB1 Y hYlt
  obtain ⟨ts, hts⟩ : ∃ ts : List ℕ, ts = (List.range (zBm (zm t))).map
      (fun i => (Y.filter fun y => mulHash (zP1 t) (zBm (zm t)) b₂ y = i).card) := ⟨_, rfl⟩
  have hlen : ts.length = zBm (zm t) := by
    rw [hts]
    simp
  have hmaps : (Y : Set ℕ).MapsTo (fun y => mulHash (zP1 t) (zBm (zm t)) b₂ y)
      ↑(Finset.range (zBm (zm t))) := by
    intro y _
    rw [Finset.mem_coe, Finset.mem_range]
    exact mulHash_lt _ _ _ _ hB1
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  rw [hYcard] at hfib
  have hsumts : ts.sum = 2 * zm t := by
    rw [hts, ZHashLev1_list_sum]
    exact hfib.symm
  have hsq_eq : (ts.map (· ^ 2)).sum = ∑ i ∈ Finset.range (zBm (zm t)),
      (Y.filter fun y => mulHash (zP1 t) (zBm (zm t)) b₂ y = i).card ^ 2 := by
    simp only [hts, List.map_map, Function.comp_def]
    exact ZHashLev1_list_sum _ _
  have hsq : zBm (zm t) * (ts.map (· ^ 2)).sum
      ≤ zBm (zm t) * (2 * zm t) + 2 * (2 * zm t) * (2 * zm t - 1) := by
    rw [hsq_eq]
    rw [hYcard] at hbk
    exact hbk
  obtain ⟨hsumle, hxs⟩ := zProfile_good (zm t) ts hlen hsumts hsq
  have hes : ∀ e ∈ ts.map Nat.size, e ≤ zEm (zm t) := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact (hxs x hx).1
  have hlen' : (ts.map Nat.size).length = zBm (zm t) := by
    rw [List.length_map, hlen]
  obtain ⟨r, hr⟩ : ∃ r : List ℕ, r = [a₁, b₁, b₂] ++ ts.map Nat.size := ⟨_, rfl⟩
  have hmem : r ∈ boundedLists (outB t) := by
    rw [hr]
    exact ZHashLev1_outer_mem t a₁ b₁ b₂ (ts.map Nat.size) ha₁ hb₁ hb₂ hlen' hes
  have hr0 : r.getD 0 0 = a₁ := by rw [hr]; simp
  have hr1 : r.getD 1 0 = b₁ := by rw [hr]; simp
  have hr2 : r.getD 2 0 = b₂ := by rw [hr]; simp
  have hEs : zEs r = ts.map Nat.size := by rw [hr]; simp [zEs]
  have hzl : ∀ z, zLev1 t r z
      = mulHash (zP1 t) (zK2m (zm t)) b₁ (polyHash (zP1 t) a₁ z (zL t)) := by
    intro z
    unfold zLev1
    rw [hr0, hr1]
  -- the level-1 value is injective on `X`
  have hinjZ : Set.InjOn (zLev1 t r) (↑X : Set ℕ) := by
    intro z hz w hw hEq
    rw [hzl z, hzl w] at hEq
    have hz' : polyHash (zP1 t) a₁ z (zL t) ∈ (↑Y₁ : Set ℕ) := by
      rw [hY₁]
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hz)
    have hw' : polyHash (zP1 t) a₁ w (zL t) ∈ (↑Y₁ : Set ℕ) := by
      rw [hY₁]
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hw)
    exact hinj₁ hz hw (hinj₂ hz' hw' hEq)
  have hzY : ∀ z ∈ X, zLev1 t r z ∈ Y := by
    intro z hz
    rw [hzl z, hY]
    apply Finset.mem_image_of_mem
    rw [hY₁]
    exact Finset.mem_image_of_mem _ hz
  have hbk' : ∀ y, zBucket t r y = mulHash (zP1 t) (zBm (zm t)) b₂ y := by
    intro y
    unfold zBucket
    rw [hr2]
  have hcardF : ∀ i, (X.filter fun z => zBucket t r (zLev1 t r z) = i).card
      = (Y.filter fun y => mulHash (zP1 t) (zBm (zm t)) b₂ y = i).card := by
    intro i
    apply Finset.card_bij (fun z _ => zLev1 t r z)
    · intro z hz
      rw [Finset.mem_filter] at hz
      rw [Finset.mem_filter, ← hbk']
      exact ⟨hzY z hz.1, hz.2⟩
    · intro a ha b hb hab
      rw [Finset.mem_filter] at ha hb
      exact hinjZ (Finset.mem_coe.mpr ha.1) (Finset.mem_coe.mpr hb.1) hab
    · intro y hy
      rw [Finset.mem_filter] at hy
      obtain ⟨hyY, hyQ⟩ := hy
      rw [hY] at hyY
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hyY
      rw [hY₁] at hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
      refine ⟨z, Finset.mem_filter.mpr ⟨hz, ?_⟩, hzl z⟩
      rw [hbk', hzl z]
      exact hyQ
  -- the profile and the bucket loads
  refine ⟨r, hmem, ?_, hinjZ, ?_⟩
  · simpa [zGood, zS4, zCell, hEs, List.map_map, Function.comp_def] using hsumle
  · intro i hi
    have hi' : i < ts.length := by rw [hlen]; exact hi
    have hget : ts.getD i 0 = (Y.filter fun y => mulHash (zP1 t) (zBm (zm t)) b₂ y = i).card := by
      rw [hts, List.getD_eq_getElem?_getD]
      simp [hi]
    have hEsi : (zEs r).getD i 0 = Nat.size (ts.getD i 0) := by
      rw [hEs, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      simp [hi']
    have hmemts : ts.getD i 0 ∈ ts := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
      simp
    rw [hcardF i, hEsi, ← hget]
    exact ⟨Nat.lt_size_self _, (hxs _ hmemts).1⟩

end RingCSP.Zamir
