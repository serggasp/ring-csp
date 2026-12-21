module

public import RingCSP.Value.Parse

@[expose] public section

namespace RingCSP.Value

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Unif RingCSP.Rcsp Groundwork

private theorem WidthFacts_domL_le (d : ℕ) (hd : 1 ≤ d) (dom : List ℕ) (hdom : ∀ k ∈ dom, k ≤ d)
    (y : ℕ) : domL dom y ≤ d := by
  unfold domL
  rw [List.getD_eq_getElem?_getD]
  cases hy : dom[y]? with
  | none => simpa using hd
  | some v => simpa using hdom v (List.mem_of_getElem? hy)

private theorem WidthFacts_rem_mem (r d h' : ℕ) (hd : 1 ≤ d) (dom : List ℕ) (C : List VCon)
    (hwf : VWF dom C) (hdom : ∀ k ∈ dom, k ≤ d) (har : ∀ c ∈ C, c.1.length ≤ r)
    (c : VCon) (hc : c ∈ remV h' dom C) : c.1.length ≤ r ∧ c.2.length ≤ d ^ r := by
  unfold remV at hc
  simp only [List.mem_map, List.mem_filter] at hc
  obtain ⟨c0, ⟨hc0, -⟩, rfl⟩ := hc
  have hr := har c0 hc0
  refine ⟨le_trans (List.length_filter_le _ _) hr, ?_⟩
  simp only [capT, List.length_map]
  rw [(hwf.2 c0 hc0).2.2]
  unfold prodDom
  calc (c0.1.map (domL dom)).prod ≤ d ^ (c0.1.map (domL dom)).length :=
        List.prod_le_pow_length _ _ (by
          intro x hx
          simp only [List.mem_map] at hx
          obtain ⟨y, -, rfl⟩ := hx
          exact WidthFacts_domL_le d hd dom hdom y)
    _ ≤ d ^ r := by
        rw [List.length_map]
        exact Nat.pow_le_pow_right hd hr

private theorem WidthFacts_foldr_max (l : List ℕ) (b : ℕ) (hl : ∀ x ∈ l, x ≤ b) :
    l.foldr max 0 ≤ b := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact max_le (hl a (by simp)) (ih fun x hx => hl x (by simp [hx]))

private theorem WidthFacts_tabLenMax (r d h' : ℕ) (hd : 1 ≤ d) (dom : List ℕ) (C : List VCon)
    (hwf : VWF dom C) (hdom : ∀ k ∈ dom, k ≤ d) (har : ∀ c ∈ C, c.1.length ≤ r) :
    tabLenMax (remV h' dom C) ≤ d ^ r := by
  unfold tabLenMax
  apply WidthFacts_foldr_max
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨c, hc, rfl⟩ := hx
  exact (WidthFacts_rem_mem r d h' hd dom C hwf hdom har c hc).2

private theorem WidthFacts_kvars_nodup (dom : List ℕ) (R : List VCon) : (kvars dom R).Nodup :=
  List.nodup_range.filter _

private theorem WidthFacts_kvars_len (r : ℕ) (dom : List ℕ) (R : List VCon)
    (har : ∀ c ∈ R, c.1.length ≤ r) : (kvars dom R).length ≤ R.length * r := by
  have hsub : kvars dom R ⊆ R.flatMap (fun c => c.1) := by
    intro x hx
    unfold kvars at hx
    simp only [List.mem_filter, List.any_eq_true, List.contains_iff_mem] at hx
    obtain ⟨-, c, hc, hxc⟩ := hx
    exact List.mem_flatMap.2 ⟨c, hc, by simpa using hxc⟩
  have h1 := ((WidthFacts_kvars_nodup dom R).subperm hsub).length_le
  rw [List.length_flatMap] at h1
  refine le_trans h1 ?_
  have := List.sum_le_length_nsmul (R.map fun c => c.1.length) r (by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    exact har c hc)
  simpa [smul_eq_mul] using this

private theorem WidthFacts_scope_card (r : ℕ) (dom : List ℕ) (R : List VCon)
    (har : ∀ c ∈ R, c.1.length ≤ r) (k : Fin (shapeOfSD (sdV dom R)).m) :
    ((shapeOfSD (sdV dom R)).scope k).card ≤ r := by
  have hk : k.val < R.length := k.isLt
  set X := kvars dom R with hX
  have hsc : (sdV dom R).scope k.val =
      (List.range X.length).filter fun i => R[k.val].1.contains (X.getD i 0) := by
    simp only [SData.scope, sdV, hX]
    rw [List.getD_eq_getElem _ _ (by simpa using hk)]
    simp
  have hn : (sdV dom R).n = X.length := rfl
  refine le_trans ?_ (le_trans (List.toFinset_card_le R[k.val].1) (har _ (List.getElem_mem hk)))
  apply Finset.card_le_card_of_injOn (fun x : Fin (shapeOfSD (sdV dom R)).n => X.getD x.val 0)
  · intro x hx
    have hx' : (show Fin (sdV dom R).n from x) ∈ ((List.finRange (sdV dom R).n).filter
        fun x => ((sdV dom R).scope k).contains x.val).toFinset := hx
    rw [hsc] at hx'
    rw [List.mem_toFinset] at hx'
    have hx'' := (List.mem_filter.1 hx').2
    simp only [List.contains_iff_mem, List.mem_filter, List.mem_range] at hx'' 
    simpa using hx''.2
  · intro x _ y _ hxy
    have hx : x.val < X.length := x.isLt
    have hy : y.val < X.length := y.isLt
    simp only [List.getD_eq_getElem _ _ hx, List.getD_eq_getElem _ _ hy] at hxy
    exact Fin.ext ((WidthFacts_kvars_nodup dom R).getElem_inj_iff.1 hxy)

private theorem WidthFacts_core (r d h : ℕ) (hd : 2 ≤ d) (I : VInst) (hI : I.WellFormed)
    (hdom : ∀ k ∈ I.dom, k ≤ d) (har : ∀ c ∈ I.C, c.scope.length ≤ r) (p : VPrep)
    (hp : vPrepT (h, toVT I) = .inr p) :
    (∀ c ∈ p.R, c.1.length ≤ r) ∧ p.R.length ≤ d ^ r * h ∧ p.h' ≤ h ∧
      p.sd = sdV p.dom p.R ∧ (∀ y, domL p.dom y ≤ d) ∧
      p.K = KV (sdV p.dom p.R) ∧ p.N = NV p.K p.R.length p.h' := by
  have hwf : VWF (toVT I).2.1 (toVT I).2.2 := toVT_wf I hI
  have hdom' : ∀ k ∈ (toVT I).2.1, k ≤ d := hdom
  have har' : ∀ c ∈ (toVT I).2.2, c.1.length ≤ r := by
    intro c hc
    simp only [toVT, List.mem_map] at hc
    obtain ⟨c', hc', rfl⟩ := hc
    exact har c' hc'
  obtain ⟨_, -, hlt, rfl⟩ := vPrepT_inr hp
  have hd1 : 1 ≤ d := by omega
  refine ⟨fun c hc => (WidthFacts_rem_mem r d _ hd1 _ _ hwf hdom' har' c hc).1, ?_, ?_, rfl,
    fun y => WidthFacts_domL_le d hd1 _ hdom' y, rfl, rfl⟩
  · show (remV _ _ _).length ≤ d ^ r * h
    have h1 := WidthFacts_tabLenMax r d (h - kapV h (toVT I).2.1 (toVT I).2.2) hd1 _ _ hwf hdom' har'
    have h2 : h - kapV h (toVT I).2.1 (toVT I).2.2 ≤ h := Nat.sub_le _ _
    exact le_trans hlt.le (Nat.mul_le_mul h1 h2)
  · exact Nat.sub_le _ _

/-- **V17a.** -/
theorem vS_bounds (r d h : ℕ) (hd : 2 ≤ d) (I : VInst) (hI : I.WellFormed)
    (hdom : ∀ k ∈ I.dom, k ≤ d) (har : ∀ c ∈ I.C, c.scope.length ≤ r) (p : VPrep)
    (hp : vPrepT (h, toVT I) = .inr p) :
    (∀ k, ((shapeOfSD p.sd).scope k).card ≤ r) ∧ (∀ x, (shapeOfSD p.sd).dom x ≤ d) ∧
      ((shapeOfSD p.sd).m : ℝ) ≤ (d : ℝ) ^ r * h := by
  obtain ⟨harR, hm, -, hsd, hdL, -, -⟩ := WidthFacts_core r d h hd I hI hdom har p hp
  rw [hsd]
  refine ⟨WidthFacts_scope_card r _ _ harR, ?_, ?_⟩
  · intro x
    show max 1 ((sdV p.dom p.R).d x) ≤ d
    refine max_le (by omega) ?_
    simp only [SData.d, sdV]
    rw [List.getD_eq_getElem?_getD]
    cases hy : ((kvars p.dom p.R).map (domL p.dom))[x]? with
    | none => simp; omega
    | some v =>
      simp only [Option.getD_some]
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hy)
      exact hdL y
  · show ((sdV p.dom p.R).m : ℝ) ≤ (d : ℝ) ^ r * h
    show ((p.R.length : ℕ) : ℝ) ≤ (d : ℝ) ^ r * h
    exact_mod_cast hm

/-- **V17a.** `N` is polynomial in `h`. -/
theorem vN_bound (r d : ℕ) (hd : 2 ≤ d) : ∃ A : ℕ, ∀ (h : ℕ) (I : VInst), 1 ≤ h →
    I.WellFormed → (∀ k ∈ I.dom, k ≤ d) → (∀ c ∈ I.C, c.scope.length ≤ r) →
    ∀ p : VPrep, vPrepT (h, toVT I) = .inr p → p.N + 1 ≤ A * h ^ 3 := by
  refine ⟨(d ^ r * r * Nat.size d + 1) * (d ^ r + 1) + 1, ?_⟩
  intro h I h1 hI hdom har p hp
  obtain ⟨harR, hm, hh', -, hdL, hK, hN⟩ := WidthFacts_core r d h hd I hI hdom har p hp
  have hX := WidthFacts_kvars_len r p.dom p.R harR
  have hKle : p.K ≤ (kvars p.dom p.R).length * Nat.size d + 1 := by
    rw [hK]
    simp only [KV, sdV, List.map_map]
    have := List.sum_le_length_nsmul ((kvars p.dom p.R).map (Nat.size ∘ domL p.dom)) (Nat.size d)
      (by
        intro x hx
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
        exact Nat.size_le_size (hdL y))
    simp only [smul_eq_mul, List.length_map] at this
    omega
  set D := d ^ r
  set x := p.R.length
  set s := Nat.size d
  have hK2 : p.K ≤ (D * r * s + 1) * h := by
    calc p.K ≤ x * r * s + 1 := by
          refine le_trans hKle (Nat.add_le_add_right (Nat.mul_le_mul_right _ hX) 1)
      _ ≤ D * h * r * s + 1 := by gcongr
      _ = (D * r * s) * h + 1 := by ring
      _ ≤ (D * r * s + 1) * h := by nlinarith
  have hT : x * p.h' + 1 ≤ (D + 1) * h ^ 2 := by
    calc x * p.h' + 1 ≤ D * h * h + 1 := by gcongr
      _ ≤ (D + 1) * h ^ 2 := by nlinarith
  have h3 : 1 ≤ h ^ 3 := Nat.one_le_pow _ _ h1
  rw [hN]
  unfold NV
  calc p.K * (x * p.h' + 1) + 1 ≤ (D * r * s + 1) * h * ((D + 1) * h ^ 2) + h ^ 3 :=
        Nat.add_le_add (Nat.mul_le_mul hK2 hT) h3
    _ = ((D * r * s + 1) * (D + 1) + 1) * h ^ 3 := by ring

end RingCSP.Value
