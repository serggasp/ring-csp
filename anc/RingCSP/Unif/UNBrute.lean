module

public import RingCSP.Unif.UNodeMean
public import RingCSP.Unif.SWidth
public import RingCSP.Alg.MixedRadix

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform RingCSP.Rcsp RingCSP.Alg

variable {R : Type} [CommRing R]

/-- Reading a list built by `List.ofFn` at an in-range index. -/
private theorem UNBrute_getD_ofFn {n : ℕ} (g : Fin n → ℕ) (i : ℕ) (hi : i < n) (d : ℕ) :
    (List.ofFn g).getD i d = g ⟨i, hi⟩ := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem UNBrute_mrDigit_lt (S : Shape) (k : ℕ) (x : Fin S.n) :
    mrDigit (List.ofFn fun y : Fin S.n => S.dom y) k x.val < S.dom x := by
  have h := mrDigit_lt (List.ofFn fun y : Fin S.n => S.dom y) k x.val
    (by rw [UNBrute_getD_ofFn _ x.val x.isLt 1]; exact S.dom_pos x)
  rw [UNBrute_getD_ofFn _ x.val x.isLt 1] at h
  exact h

/-- The assignment of the brute-force code `k`. -/
private def UNBrute_I (S : Shape) (k : ℕ) (x : Fin S.n) : Fin (S.dom x) :=
  ⟨mrDigit (List.ofFn fun y : Fin S.n => S.dom y) k x.val, UNBrute_mrDigit_lt S k x⟩

private theorem UNBrute_hlt (S : Shape) (φ : S.FullAssign) :
    ∀ i < (List.ofFn fun x : Fin S.n => (φ x).val).length,
      (List.ofFn fun x : Fin S.n => (φ x).val).getD i 0 <
        (List.ofFn fun y : Fin S.n => S.dom y).getD i 1 := by
  intro i hi
  rw [List.length_ofFn] at hi
  rw [UNBrute_getD_ofFn _ i hi 0, UNBrute_getD_ofFn _ i hi 1]
  exact (φ ⟨i, hi⟩).isLt

private theorem UNBrute_enc_lt (S : Shape) (φ : S.FullAssign) :
    mrEncode (List.ofFn fun y : Fin S.n => S.dom y) (List.ofFn fun x : Fin S.n => (φ x).val) <
      (List.ofFn fun y : Fin S.n => S.dom y).prod :=
  mrEncode_lt _ _ (by simp) (UNBrute_hlt S φ)

private theorem UNBrute_scope (S : Shape) (c : Fin S.m) :
    (sdata S).scope c = (scopeList S c).map Fin.val := by
  simp [SData.scope, sdata, List.getD_eq_getElem?_getD]

private theorem UNBrute_key (S : Shape) (f : Fns S R) (k c : ℕ) (hc : c < S.m) :
    envS S f (UNode.bfQuery (sdata S) k c) = f ⟨c, hc⟩ (fun x => UNBrute_I S k x.1) := by
  have e : envS S f (UNode.bfQuery (sdata S) k c) =
      f ⟨c, hc⟩ (assignOf S ⟨c, hc⟩ (List.map (UNode.bfVal (sdata S) k) ((sdata S).scope c))) := by
    simp [envS, UNode.bfQuery, hc]
  rw [e]
  congr 1
  funext x
  apply Fin.ext
  have hmem : x.1 ∈ scopeList S ⟨c, hc⟩ := by
    unfold scopeList
    exact (Finset.mem_sort _).2 x.2
  have hi := List.idxOf_lt_length_iff.mpr hmem
  have hel := List.getElem_idxOf hi
  simp only [assignOf, UNBrute_I]
  rw [UNBrute_scope S ⟨c, hc⟩, List.getD_eq_getElem _ _ (by simpa using hi),
    List.getElem_map, List.getElem_map, hel]
  exact Nat.mod_eq_of_lt (UNBrute_mrDigit_lt S k x.1)

/-- **N13.** -/
theorem mean_bfAll (S : Shape) (f : Fns S R) :
    UNode.mean (envS S f) (.bfAll (sdata S)) = partitionFn S R f := by
  have hsc : (sdata S).sc.length = S.m := by simp [sdata]
  have hdom : (sdata S).dom = List.ofFn (fun y : Fin S.n => S.dom y) := rfl
  show ∑ φ ∈ Finset.range (sdata S).dom.prod,
      ∏ c ∈ Finset.range (sdata S).sc.length, envS S f (UNode.bfQuery (sdata S) φ c) =
        partitionFn S R f
  rw [hsc, hdom]
  unfold partitionFn
  refine Finset.sum_bij' (fun k _ => UNBrute_I S k)
    (fun φ _ => mrEncode (List.ofFn fun y : Fin S.n => S.dom y)
      (List.ofFn fun x : Fin S.n => (φ x).val))
    (fun _ _ => Finset.mem_univ _) (fun φ _ => Finset.mem_range.mpr (UNBrute_enc_lt S φ)) ?_ ?_ ?_
  · intro k hk
    have hk' : k < (List.ofFn fun y : Fin S.n => S.dom y).prod := Finset.mem_range.mp hk
    have hl : (List.ofFn fun x : Fin S.n => (UNBrute_I S k x).val) =
        (List.range (List.ofFn fun y : Fin S.n => S.dom y).length).map
          (mrDigit (List.ofFn fun y : Fin S.n => S.dom y) k) := by
      apply List.ext_getElem <;> simp [UNBrute_I]
    rw [hl]
    exact mrEncode_mrDigit _ k hk'
  · intro φ _
    funext x
    apply Fin.ext
    show mrDigit (List.ofFn fun y : Fin S.n => S.dom y)
      (mrEncode (List.ofFn fun y : Fin S.n => S.dom y)
        (List.ofFn fun x : Fin S.n => (φ x).val)) x.val = (φ x).val
    rw [mrDigit_mrEncode _ _ (by simp) (UNBrute_hlt S φ) x.val (by simp)]
    rw [UNBrute_getD_ofFn (fun x : Fin S.n => (φ x).val) x.val x.isLt 0]
  · intro k hk
    calc ∏ c ∈ Finset.range S.m, envS S f (UNode.bfQuery (sdata S) k c)
        = ∏ c : Fin S.m, envS S f (UNode.bfQuery (sdata S) k c.val) :=
          (Fin.prod_univ_eq_prod_range (fun c : ℕ => envS S f (UNode.bfQuery (sdata S) k c)) S.m).symm
      _ = ∏ c : Fin S.m, f c (fun x => UNBrute_I S k x.1) :=
          Finset.prod_congr rfl (fun c _ => UNBrute_key S f k c.val c.isLt)

end RingCSP.Unif
