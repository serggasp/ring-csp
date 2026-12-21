module

public import RingCSP.Unif.ShapeDefs

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform

/-- The length of the encoding of a number. -/
private def SValid_ell (k : ℕ) : ℕ := (encNat k).length

private theorem SValid_ell_eq (k : ℕ) : SValid_ell k = 2 * k.size + 1 := by
  unfold SValid_ell encNat
  simp [List.length_flatMap, Nat.size_eq_bits_len]
  omega

private theorem SValid_ell_pos (k : ℕ) : 1 ≤ SValid_ell k := by
  rw [SValid_ell_eq]; omega

private theorem SValid_len_le {α : Type} (f : α → ℕ) :
    ∀ l : List α, l.length ≤ (l.map fun x => SValid_ell (f x)).sum
  | [] => by simp
  | a :: l => by
    have h1 := SValid_ell_pos (f a)
    have h2 := SValid_len_le f l
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- The scope of constraint `c` in the data of `S`. -/
private theorem SValid_scope (S : Shape) (c : ℕ) (hc : c < S.m) :
    SData.scope (sdata S) c = (scopeList S ⟨c, hc⟩).map Fin.val := by
  unfold SData.scope sdata
  rw [List.getD_eq_getElem _ _ (by simpa using hc)]
  simp [List.getElem_ofFn]

/-- The domain size in the data of `S`. -/
private theorem SValid_d (S : Shape) (x : Fin S.n) : SData.d (sdata S) x.val = S.dom x := by
  unfold SData.d sdata
  rw [List.getD_eq_getElem _ _ (by simp [x.isLt])]
  simp

/-- **S04.** The data of a reduced shape is valid. -/
theorem sdata_valid (S : Shape) (hS : S.Reduced) : (sdata S).Valid := by
  obtain ⟨hm, hne, hdom, hcov⟩ := hS
  refine ⟨by simp [sdata], by simp [sdata], hm, ?_, ?_⟩
  · intro c hc
    rw [SValid_scope S c hc]
    refine ⟨?_, ?_, ?_⟩
    · have h1 : List.Pairwise (· < ·) (scopeList S ⟨c, hc⟩) := by
        unfold scopeList
        have h := List.Pairwise.and (Finset.pairwise_sort (S.scope ⟨c, hc⟩) (· ≤ ·))
          (Finset.sort_nodup (S.scope ⟨c, hc⟩) (· ≤ ·))
        exact h.imp (fun hh => lt_of_le_of_ne hh.1 hh.2)
      exact List.Pairwise.map Fin.val (fun a b hab => hab) h1
    · intro h
      have hlen : 0 < (scopeList S ⟨c, hc⟩).length := by
        unfold scopeList
        rw [Finset.length_sort]
        exact Finset.card_pos.mpr (hne _)
      have := congrArg List.length h
      simp only [List.length_map, List.length_nil] at this
      omega
    · intro x hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      exact y.isLt
  · intro x hx
    refine ⟨?_, ?_⟩
    · rw [show SData.d (sdata S) x = S.dom ⟨x, hx⟩ from SValid_d S ⟨x, hx⟩]
      exact hdom _
    · obtain ⟨c, hc⟩ := hcov ⟨x, hx⟩
      refine ⟨c.val, c.isLt, ?_⟩
      rw [SValid_scope S c.val c.isLt]
      exact List.mem_map.mpr ⟨⟨x, hx⟩, by simpa [scopeList] using hc, rfl⟩

/-- The length of the description as a sum over its numbers. -/
private theorem SValid_descLen_eq (S : Shape) :
    descLen S = SValid_ell S.n + SValid_ell S.m + ∑ x : Fin S.n, SValid_ell (S.dom x) +
      ∑ c : Fin S.m, (SValid_ell (scopeList S c).length +
        ((scopeList S c).map fun x => SValid_ell x.val).sum) := by
  unfold descLen encNats shapeNats SValid_ell
  rw [List.length_flatMap]
  simp [List.map_append, List.sum_append, List.map_flatten, List.sum_flatten, List.map_map,
    List.map_ofFn, List.sum_ofFn, Function.comp_def]
  ring

/-- **S04.** `n`, `m` and `L` are bounded by the length of the description. -/
theorem descLen_bounds (S : Shape) :
    S.n ≤ descLen S ∧ S.m ≤ descLen S ∧ S.totalWidth ≤ (descLen S : ℝ) ^ 2 := by
  have hd := SValid_descLen_eq S
  have hA : S.n ≤ ∑ x : Fin S.n, SValid_ell (S.dom x) := by
    have : ∑ _x : Fin S.n, (1 : ℕ) ≤ ∑ x : Fin S.n, SValid_ell (S.dom x) :=
      Finset.sum_le_sum fun x _ => SValid_ell_pos _
    simpa using this
  have hB1 : ∀ c : Fin S.m, (scopeList S c).length + 1 ≤
      SValid_ell (scopeList S c).length + ((scopeList S c).map fun x => SValid_ell x.val).sum := by
    intro c
    have h1 := SValid_ell_pos (scopeList S c).length
    have h2 := SValid_len_le Fin.val (scopeList S c)
    omega
  have hB' : (∑ c : Fin S.m, (scopeList S c).length) + S.m ≤
      ∑ c : Fin S.m, (SValid_ell (scopeList S c).length +
        ((scopeList S c).map fun x => SValid_ell x.val).sum) := by
    have := Finset.sum_le_sum (fun c (_ : c ∈ (Finset.univ : Finset (Fin S.m))) => hB1 c)
    simpa [Finset.sum_add_distrib] using this
  have hN : ∑ c : Fin S.m, (scopeList S c).length = ∑ c : Fin S.m, (S.scope c).card := by
    simp [scopeList, Finset.length_sort]
  have hNle : ∑ c : Fin S.m, (S.scope c).card ≤ descLen S := by omega
  have hmle : S.m ≤ descLen S := by omega
  have hnle : S.n ≤ descLen S := by omega
  refine ⟨hnle, hmle, ?_⟩
  -- each width is at most the length of the description
  have hw : ∀ x : Fin S.n, S.width x ≤ (descLen S : ℝ) := by
    intro x
    have hpos : (0 : ℝ) < (S.dom x : ℝ) := by exact_mod_cast S.dom_pos x
    have h1 : S.width x ≤ ((S.dom x).size : ℝ) := by
      unfold Shape.width
      rw [Real.logb_le_iff_le_rpow (by norm_num) hpos, Real.rpow_natCast]
      exact_mod_cast (Nat.lt_size_self _).le
    have h2 : (S.dom x).size ≤ SValid_ell (S.dom x) := by
      rw [SValid_ell_eq]; omega
    have h3 : SValid_ell (S.dom x) ≤ ∑ x' : Fin S.n, SValid_ell (S.dom x') :=
      Finset.single_le_sum (f := fun x' => SValid_ell (S.dom x')) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ x)
    have h4 : (S.dom x).size ≤ descLen S := by omega
    have h5 : ((S.dom x).size : ℝ) ≤ (descLen S : ℝ) := by exact_mod_cast h4
    linarith
  unfold Shape.totalWidth Shape.cwidth
  have hsum : ∑ c : Fin S.m, ∑ x ∈ S.scope c, S.width x ≤
      ∑ c : Fin S.m, ∑ _x ∈ S.scope c, (descLen S : ℝ) :=
    Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun x _ => hw x
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul] at hsum
  have hcard : (∑ c : Fin S.m, ((S.scope c).card : ℝ)) ≤ (descLen S : ℝ) := by
    exact_mod_cast hNle
  calc ∑ c : Fin S.m, ∑ x ∈ S.scope c, S.width x
      ≤ (∑ c : Fin S.m, ((S.scope c).card : ℝ)) * (descLen S : ℝ) := hsum
    _ ≤ (descLen S : ℝ) * (descLen S : ℝ) :=
        mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _)
    _ = (descLen S : ℝ) ^ 2 := (sq _).symm

end RingCSP.Unif
