module

public import RingCSP.UnifSeg.SNodeDefs
public import RingCSP.Unif.UNExpEq

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg RingCSP.Unif

variable (T : List (List ℕ)) (st : STab) (g s : ℕ) {c₀ DP : ℕ}
  (hp : PiecesProps c₀ DP st.lam st.NC st.AC st.crC st.ccC st.FrC st.HrC st.FcC st.HcC)
  (ι : Grid.Rect g → Fin (mkPD hp).n) (hι : ∀ q, (ι q : ℕ) = iotaS st g s (rectIdx q))

/-- A sum over `Rect g` along `rectIdx` is a sum over `range (nRect g)`. -/
private theorem SegGrid_sum_rect {M : Type} [AddCommMonoid M] (g : ℕ) (F : ℕ → M) :
    ∑ q : Grid.Rect g, F (rectIdx q) = ∑ k ∈ Finset.range (nRect g), F k := by
  refine Finset.sum_nbij (fun q : Grid.Rect g => rectIdx q)
    (fun q _ => Finset.mem_range.2 (rectIdx_lt q)) (fun a _ b _ h => rectIdx_injective g h)
    ?_ (fun _ _ => rfl)
  intro k hk
  obtain ⟨q, hq⟩ := rectIdx_surj (g := g) k (Finset.mem_range.1 (Finset.mem_coe.1 hk))
  exact ⟨q, Finset.mem_coe.2 (Finset.mem_univ _), hq⟩

/-- A list sum over `range n` is a `Finset` sum. -/
private theorem SegGrid_list_sum {M : Type} [AddCommMonoid M] (F : ℕ → M) (n : ℕ) :
    ((List.range n).map F).sum = ∑ k ∈ Finset.range n, F k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

include hι

private theorem SegGrid_pd_cr (q : Grid.Rect g) :
    (mkPD hp).cr (ι q) = st.crC (iotaS st g s (rectIdx q)) := by
  rw [← hι q]; rfl

private theorem SegGrid_pd_cc (q : Grid.Rect g) :
    (mkPD hp).cc (ι q) = st.ccC (iotaS st g s (rectIdx q)) := by
  rw [← hι q]; rfl

private theorem SegGrid_pd_fr (q : Grid.Rect g) (a b ℓ : ℕ) :
    (mkPD hp).fr (ι q) a b ℓ = st.FrC (iotaS st g s (rectIdx q)) a b ℓ := by
  rw [← hι q]; rfl

private theorem SegGrid_pd_hr (q : Grid.Rect g) (a b ℓ : ℕ) :
    (mkPD hp).hr (ι q) a b ℓ = st.HrC (iotaS st g s (rectIdx q)) a b ℓ := by
  rw [← hι q]; rfl

private theorem SegGrid_pd_fc (q : Grid.Rect g) (a b ℓ : ℕ) :
    (mkPD hp).fc (ι q) a b ℓ = st.FcC (iotaS st g s (rectIdx q)) a b ℓ := by
  rw [← hι q]; rfl

private theorem SegGrid_pd_hc (q : Grid.Rect g) (a b ℓ : ℕ) :
    (mkPD hp).hc (ι q) a b ℓ = st.HcC (iotaS st g s (rectIdx q)) a b ℓ := by
  rw [← hι q]; rfl

private theorem SegGrid_pd_A (q : Grid.Rect g) (x y u v : ℕ) :
    (mkPD hp).A (ι q) x y u v = st.AC (iotaS st g s (rectIdx q)) x y u v := by
  rw [← hι q]; rfl

/-- **G05.** -/
theorem oS'_eq : oS' st g s = Grid.oS (mkPD hp) ι := by
  have hc := SegGrid_sum_rect g (fun k => st.crC (iotaS st g s k))
  have hc' := SegGrid_sum_rect g (fun k => st.ccC (iotaS st g s k))
  have e1 : ∑ q : Grid.Rect g, (mkPD hp).cr (ι q) =
      ∑ k ∈ Finset.range (nRect g), st.crC (iotaS st g s k) := by
    rw [← hc]; exact Finset.sum_congr rfl fun q _ => SegGrid_pd_cr st g s hp ι hι q
  have e2 : ∑ q : Grid.Rect g, (mkPD hp).cc (ι q) =
      ∑ k ∈ Finset.range (nRect g), st.ccC (iotaS st g s k) := by
    rw [← hc']; exact Finset.sum_congr rfl fun q _ => SegGrid_pd_cc st g s hp ι hι q
  unfold oS' Grid.oS
  simp only [SegGrid_list_sum]
  rw [e1, e2]
  rfl

private theorem SegGrid_cS (q : Grid.Rect g) :
    cS' st g s (rectIdx q) = Grid.cS (mkPD hp) ι q := by
  unfold cS' Grid.cS crS
  rw [oS'_eq st g s hp ι hι, SegGrid_pd_cr st g s hp ι hι q, SegGrid_pd_cc st g s hp ι hι q]
  rfl

theorem rS'_eq (q : Grid.Rect g) :
    rS' T st g s (rectIdx q) = Grid.rS (gridD g (tbl T)) (mkPD hp) ι q := by
  unfold rS' Grid.rS
  rw [SegGrid_cS st g s hp ι hι q, d1N_rectIdx, d2N_rectIdx]

theorem LfS'_eq (q : Grid.Rect g) :
    LfS' T st g s (rectIdx q) = Grid.LfS (gridD g (tbl T)) (mkPD hp) ι q := by
  funext a b ℓ
  simp only [LfS', Grid.LfS, SegGrid_cS st g s hp ι hι q, oS'_eq st g s hp ι hι, d2N_rectIdx,
    SegGrid_pd_fr st g s hp ι hι q, SegGrid_pd_fc st g s hp ι hι q]

theorem RfS'_eq (q : Grid.Rect g) :
    RfS' T st g s (rectIdx q) = Grid.RfS (gridD g (tbl T)) (mkPD hp) ι q := by
  funext a b ℓ
  simp only [RfS', Grid.RfS, SegGrid_cS st g s hp ι hι q, oS'_eq st g s hp ι hι, d1N_rectIdx,
    d2N_rectIdx, SegGrid_pd_hr st g s hp ι hι q, SegGrid_pd_hc st g s hp ι hι q,
    SegGrid_pd_A st g s hp ι hι q]

end RingCSP.UnifSeg
