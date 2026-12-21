module

public import RingCSP.Unif.UNodeDefs
public import RingCSP.Alg.RectList
public import RingCSP.Alg.DecompOurs
public import RingCSP.Rcsp.SqrtDefs

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg

variable (T : List (List ℕ)) (tab : PTab) (g s : ℕ) {c₀ DP : ℕ}
  (hp : PiecesProps c₀ DP tab.lam tab.N tab.Af tab.crf tab.ccf tab.frf tab.hrf tab.fcf tab.hcf)
  (ι : Grid.Rect g → Fin (mkPD hp).n) (hι : ∀ q, (ι q : ℕ) = iotaU tab g s (rectIdx q))

/-- A sum over `Rect g` along `rectIdx` is a sum over `range (nRect g)`. -/
private theorem N08_sum_rect {M : Type} [AddCommMonoid M] (g : ℕ) (F : ℕ → M) :
    ∑ q : Grid.Rect g, F (rectIdx q) = ∑ k ∈ Finset.range (nRect g), F k := by
  refine Finset.sum_nbij (fun q : Grid.Rect g => rectIdx q)
    (fun q _ => Finset.mem_range.2 (rectIdx_lt q)) (fun a _ b _ h => rectIdx_injective g h)
    ?_ (fun _ _ => rfl)
  intro k hk
  obtain ⟨q, hq⟩ := rectIdx_surj (g := g) k (Finset.mem_range.1 (Finset.mem_coe.1 hk))
  exact ⟨q, Finset.mem_coe.2 (Finset.mem_univ _), hq⟩

/-- A list sum over `range n` is a `Finset` sum. -/
private theorem N08_list_sum {M : Type} [AddCommMonoid M] (F : ℕ → M) (n : ℕ) :
    ((List.range n).map F).sum = ∑ k ∈ Finset.range n, F k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

include hι

private theorem N08_pd_cr (q : Grid.Rect g) :
    (mkPD hp).cr (ι q) = tab.crf (iotaU tab g s (rectIdx q)) := by
  rw [← hι q]; rfl

private theorem N08_pd_cc (q : Grid.Rect g) :
    (mkPD hp).cc (ι q) = tab.ccf (iotaU tab g s (rectIdx q)) := by
  rw [← hι q]; rfl

private theorem N08_pd_fr (q : Grid.Rect g) (a b ℓ : ℕ) :
    (mkPD hp).fr (ι q) a b ℓ = tab.frf (iotaU tab g s (rectIdx q)) a b ℓ := by
  rw [← hι q]; rfl

private theorem N08_pd_hr (q : Grid.Rect g) (a b ℓ : ℕ) :
    (mkPD hp).hr (ι q) a b ℓ = tab.hrf (iotaU tab g s (rectIdx q)) a b ℓ := by
  rw [← hι q]; rfl

private theorem N08_pd_fc (q : Grid.Rect g) (a b ℓ : ℕ) :
    (mkPD hp).fc (ι q) a b ℓ = tab.fcf (iotaU tab g s (rectIdx q)) a b ℓ := by
  rw [← hι q]; rfl

private theorem N08_pd_hc (q : Grid.Rect g) (a b ℓ : ℕ) :
    (mkPD hp).hc (ι q) a b ℓ = tab.hcf (iotaU tab g s (rectIdx q)) a b ℓ := by
  rw [← hι q]; rfl

private theorem N08_pd_A (q : Grid.Rect g) (x y u v : ℕ) :
    (mkPD hp).A (ι q) x y u v = tab.Af (iotaU tab g s (rectIdx q)) x y u v := by
  rw [← hι q]; rfl

theorem oU_eq : oU tab g s = Grid.oS (mkPD hp) ι := by
  have hc := N08_sum_rect g (fun k => tab.crf (iotaU tab g s k))
  have hc' := N08_sum_rect g (fun k => tab.ccf (iotaU tab g s k))
  have e1 : ∑ q : Grid.Rect g, (mkPD hp).cr (ι q) =
      ∑ k ∈ Finset.range (nRect g), tab.crf (iotaU tab g s k) := by
    rw [← hc]; exact Finset.sum_congr rfl fun q _ => N08_pd_cr tab g s hp ι hι q
  have e2 : ∑ q : Grid.Rect g, (mkPD hp).cc (ι q) =
      ∑ k ∈ Finset.range (nRect g), tab.ccf (iotaU tab g s k) := by
    rw [← hc']; exact Finset.sum_congr rfl fun q _ => N08_pd_cc tab g s hp ι hι q
  unfold oU Grid.oS
  simp only [N08_list_sum]
  rw [e1, e2]

private theorem N08_cU (q : Grid.Rect g) :
    cU tab g s (rectIdx q) = Grid.cS (mkPD hp) ι q := by
  unfold cU Grid.cS
  rw [oU_eq tab g s hp ι hι, N08_pd_cr tab g s hp ι hι q, N08_pd_cc tab g s hp ι hι q]

theorem rU_eq (q : Grid.Rect g) :
    rU T tab g s (rectIdx q) = Grid.rS (gridD g (tbl T)) (mkPD hp) ι q := by
  unfold rU Grid.rS
  rw [N08_cU tab g s hp ι hι q, d1N_rectIdx, d2N_rectIdx]

theorem LfU_eq (q : Grid.Rect g) :
    LfU T tab g s (rectIdx q) = Grid.LfS (gridD g (tbl T)) (mkPD hp) ι q := by
  funext a b ℓ
  simp only [LfU, Grid.LfS, N08_cU tab g s hp ι hι q, oU_eq tab g s hp ι hι, d2N_rectIdx,
    N08_pd_fr tab g s hp ι hι q, N08_pd_fc tab g s hp ι hι q]

theorem RfU_eq (q : Grid.Rect g) :
    RfU T tab g s (rectIdx q) = Grid.RfS (gridD g (tbl T)) (mkPD hp) ι q := by
  funext a b ℓ
  simp only [RfU, Grid.RfS, N08_cU tab g s hp ι hι q, oU_eq tab g s hp ι hι, d1N_rectIdx,
    d2N_rectIdx, N08_pd_hr tab g s hp ι hι q, N08_pd_hc tab g s hp ι hι q,
    N08_pd_A tab g s hp ι hι q]

end RingCSP.Unif
