module

public import RingCSP.TspRand.RDefs
public import RingCSP.Cont.TGen
public import RingCSP.TspRand.RLayout

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp

/-- Helper: membership in the blocks read by the constraint of group `h`. -/
theorem RFormat_rScBlocks_mem (P : Digraph) (h : ℕ) (b : ℕ × ℕ) :
    b ∈ rScBlocks P h ↔ b ∈ rBList (tZ P.n) ∧ (b.1 = h ∨ b.2 = h) := by
  unfold rScBlocks
  simp [List.mem_filter]

/-- Helper: the bits of a block of group `h` lie in its scope. -/
theorem RFormat_rScope_mem (P : Digraph) (r : List ℕ) (h : ℕ) (b : ℕ × ℕ)
    (hb : b ∈ rScBlocks P h) (i : ℕ) (hi : i < rBits P r b) :
    rOff P r b + i ∈ rScope P r h := by
  unfold rScope
  exact List.mem_flatMap.2 ⟨b, hb, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩⟩

/-- Helper: a block of group `h` is decoded from the scope values only. -/
theorem RFormat_rBSet_congr (P : Digraph) (r : List ℕ) (h : ℕ) (φ ψ : ℕ → ℕ)
    (hφψ : ∀ x ∈ rScope P r h, φ x = ψ x) (b : ℕ × ℕ) (hb : b ∈ rScBlocks P h) :
    rBSet P r φ b = rBSet P r ψ b := by
  have hval : rBVal P r φ b = rBVal P r ψ b := by
    unfold rBVal
    congr 1
    refine List.map_congr_left fun i hi => ?_
    exact hφψ _ (RFormat_rScope_mem P r h b hb i (List.mem_range.1 hi))
  unfold rBSet
  rw [hval]

/-- Helper: the blocks `(h, q)` and `(p, h)` of group `h < z` are read by its constraint. -/
theorem RFormat_out_mem (P : Digraph) (h q : ℕ) (hh : h < tZ P.n) (hq : q < tZ P.n) :
    (h, q) ∈ rScBlocks P h :=
  (RFormat_rScBlocks_mem P h (h, q)).2 ⟨(rBList_mem _ _).2 ⟨hh, hq⟩, Or.inl rfl⟩

theorem RFormat_in_mem (P : Digraph) (h p : ℕ) (hh : h < tZ P.n) (hp : p < tZ P.n) :
    (p, h) ∈ rScBlocks P h :=
  (RFormat_rScBlocks_mem P h (p, h)).2 ⟨(rBList_mem _ _).2 ⟨hp, hh⟩, Or.inr rfl⟩

/-- Helper: the value of constraint `h` only reads the scope variables. -/
theorem RFormat_rCval_congr (P : Digraph) (r : List ℕ) (h : ℕ) (hh : h < tZ P.n) (φ ψ : ℕ → ℕ)
    (hφψ : ∀ x ∈ rScope P r h, φ x = ψ x) : rCval P r φ h = rCval P r ψ h := by
  have hB : ∀ b ∈ rScBlocks P h, rBSet P r φ b = rBSet P r ψ b := fun b hb =>
    RFormat_rBSet_congr P r h φ ψ hφψ b hb
  have houts : (List.range (tZ P.n)).flatMap (fun q => (rBSet P r φ (h, q)).getD []) =
      (List.range (tZ P.n)).flatMap (fun q => (rBSet P r ψ (h, q)).getD []) := by
    refine List.flatMap_congr fun q hq => ?_
    rw [hB _ (RFormat_out_mem P h q hh (List.mem_range.1 hq))]
  have hins : (List.range (tZ P.n)).flatMap (fun p => (rBSet P r φ (p, h)).getD []) =
      (List.range (tZ P.n)).flatMap (fun p => (rBSet P r ψ (p, h)).getD []) := by
    refine List.flatMap_congr fun p hp => ?_
    rw [hB _ (RFormat_in_mem P h p hh (List.mem_range.1 hp))]
  have hall : ((rScBlocks P h).all (fun b => (rBSet P r φ b).isSome)) =
      ((rScBlocks P h).all (fun b => (rBSet P r ψ b).isSome)) := by
    apply Bool.eq_iff_iff.2
    simp only [List.all_eq_true]
    exact ⟨fun H b hb => by rw [← hB b hb]; exact H b hb,
      fun H b hb => by rw [hB b hb]; exact H b hb⟩
  unfold rCval
  dsimp only
  rw [houts, hins, hall]

/-- Helper: the engine's constraint on the scope values is the constraint. -/
theorem RFormat_rEv_scope (P : Digraph) (r : List ℕ) (h : ℕ) (hh : h < tZ P.n) (ψ : ℕ → ℕ) :
    rEv P r h ((rScope P r h).map ψ) = rCval P r ψ h := by
  unfold rEv
  apply RFormat_rCval_congr P r h hh
  intro x hx
  have hi : (rScope P r h).idxOf x < (rScope P r h).length := List.idxOf_lt_length_iff.2 hx
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some, Option.getD_some]
  rw [List.getElem_idxOf hi]

open TGen in
/-- **M01.** -/
theorem gfCoef_rBCsp (P : Digraph) (r : List ℕ) (j : ℕ) (hn : P.n ≤ P.arcs.length) :
    gfCoef rEvG (rBCsp P r) j = rSatCount P r j := by
  have hN : (rBCsp P r).n = rNv P r := by simp [rBCsp, BCsp.n, BCsp.dom]
  have hdom : ∀ x : Fin (rBCsp P r).n, (rBCsp P r).domAt x = 2 := by
    intro x
    have : (x : ℕ) < rNv P r := hN ▸ x.2
    simp [rBCsp, BCsp.domAt, BCsp.dom, this]
  have hdat : ∀ k vals, rEvG (rBCsp P r).dat k vals = rEv P r k vals := by
    intro k vals
    simp only [rEvG, rEvE, BCsp.dat, rBCsp, digRest, toDig, hn, ↓reduceIte]
  -- the two maps
  let e : (rBCsp P r).Asg → (Fin (rNv P r) → Bool) := fun φ x =>
    decide ((φ (Fin.cast hN.symm x)).val = 1)
  let d : (Fin (rNv P r) → Bool) → (rBCsp P r).Asg := fun ψ x =>
    ⟨(ψ (Fin.cast hN x)).toNat, by rw [hdom x]; cases ψ (Fin.cast hN x) <;> simp⟩
  have hvals : ∀ φ : (rBCsp P r).Asg, ∀ s, (rBCsp P r).vals φ s =
      s.map (bitsFn (rNv P r) (e φ)) := by
    intro φ s
    unfold BCsp.vals
    refine List.map_congr_left fun x _ => ?_
    unfold bitsFn
    by_cases hx : x < rNv P r
    · have hx' : x < (rBCsp P r).n := hN ▸ hx
      rw [dif_pos hx', dif_pos hx]
      have h2 : (φ ⟨x, hx'⟩).val < 2 := lt_of_lt_of_eq (φ _).2 (hdom _)
      simp only [e, Fin.cast_mk]
      exact (fin2_aux _ h2).symm
    · rw [dif_neg (by omega), dif_neg hx]
  have hm : (rBCsp P r).m = tZ P.n := by simp [rBCsp, BCsp.m, BCsp.sc]
  have hsc : ∀ k < tZ P.n, (rBCsp P r).scope k = rScope P r k := by
    intro k hk; simp [rBCsp, BCsp.scope, BCsp.sc, hk]
  have hkey : ∀ φ : (rBCsp P r).Asg, bWt rEvG (rBCsp P r) φ = some j ↔
      rSat P r (bitsFn (rNv P r) (e φ)) j := by
    intro φ
    unfold bWt
    rw [hm]
    have : ((List.range (tZ P.n)).map fun k => rEvG (rBCsp P r).dat k
        ((rBCsp P r).vals φ ((rBCsp P r).scope k))) =
        (List.range (tZ P.n)).map fun k => rCval P r (bitsFn (rNv P r) (e φ)) k := by
      refine List.map_congr_left fun k hk => ?_
      rw [hdat, hsc k (List.mem_range.1 hk), hvals,
        RFormat_rEv_scope P r k (List.mem_range.1 hk)]
    rw [this, optSum_map, listSum_range]
    unfold rSat
    simp only [List.mem_range]
  unfold gfCoef rSatCount
  refine Finset.card_bij' (fun φ _ => e φ) (fun ψ _ => d ψ) ?_ ?_ ?_ ?_
  · intro φ hφ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
    exact (hkey φ).1 hφ
  · intro ψ hψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hψ ⊢
    rw [hkey]
    have : e (d ψ) = ψ := by
      funext x
      simp only [e, d, Fin.cast_cast, Fin.cast_eq_self]
      exact bool_aux _
    rw [this]; exact hψ
  · intro φ _
    funext x
    apply Fin.ext
    have h2 : (φ x).val < 2 := lt_of_lt_of_eq (φ _).2 (hdom _)
    simp only [e, d, Fin.cast_cast, Fin.cast_eq_self]
    exact fin2_aux _ h2
  · intro ψ _
    funext x
    simp only [e, d, Fin.cast_cast, Fin.cast_eq_self]
    exact bool_aux _

end RingCSP.TspRand
