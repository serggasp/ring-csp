module

public import RingCSP.UnifSeg.SNodeDefs
public import RingCSP.Unif.UNSumIota

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg RingCSP.Unif

variable {R : Type} [CommRing R]

/-- Both diagonals of a rectangle are non-diagonal edges. -/
private theorem SNSumIota_diag_le (g lam : ℕ) (d' : Sym2 (Grid.Cell g) → ℕ)
    (hdle : ∀ E : Sym2 (Grid.Cell g), ¬ E.IsDiag → d' E ≤ 2 ^ lam) (q : Grid.Rect g) :
    Grid.d1 d' q ≤ 2 ^ lam ∧ Grid.d2 d' q ≤ 2 ^ lam := by
  have hi : q.i < q.i' := q.2.1
  constructor
  · apply hdle
    rw [Sym2.mk_isDiag_iff]
    intro h
    have h1 := congrArg Prod.fst h
    simp [Grid.Rect.corner, Grid.Rect.i, Grid.Rect.i'] at h1
    exact absurd h1 (ne_of_lt hi)
  · apply hdle
    rw [Sym2.mk_isDiag_iff]
    intro h
    have h1 := congrArg Prod.fst h
    simp [Grid.Rect.corner, Grid.Rect.i, Grid.Rect.i'] at h1
    exact absurd h1 (ne_of_lt hi)

private theorem SNSumIota_digit_lt (g N s : ℕ) (hN : 0 < N) (q : Grid.Rect g) :
    groupMap (nRect g) N s (rectIdx q) < N := by
  have hq := rectIdx_lt q
  have h1 : (List.replicate (nRect g) N).getD (rectIdx q) 1 = N := by
    simp [List.getD_eq_getElem?_getD, hq]
  have := mrDigit_lt (List.replicate (nRect g) N) s (rectIdx q) (by rw [h1]; exact hN)
  rw [h1] at this
  exact this

/-- The maps `ι : Rect g → Fin N` are the base-`N` digit patterns of the codes `s < N^{nRect g}`. -/
private theorem SNSumIota_sum_rect {M : Type} [AddCommMonoid M] (g N : ℕ) (hN : 0 < N)
    (F : (Grid.Rect g → ℕ) → M) :
    ∑ s ∈ Finset.range (N ^ nRect g), F (fun q => groupMap (nRect g) N s (rectIdx q)) =
      ∑ ι : Grid.Rect g → Fin N, F (fun q => (ι q).val) := by
  classical
  let φ : ℕ → Grid.Rect g → Fin N := fun s q =>
    ⟨groupMap (nRect g) N s (rectIdx q), SNSumIota_digit_lt g N s hN q⟩
  have hprod : (List.replicate (nRect g) N).prod = N ^ nRect g := List.prod_replicate _ _
  have hinj : Set.InjOn φ (Finset.range (N ^ nRect g) : Set ℕ) := by
    intro k hk k' hk' h
    simp only [Finset.mem_coe, Finset.mem_range] at hk hk'
    apply mrDigit_inj (List.replicate (nRect g) N) k k' (by rw [hprod]; exact hk)
      (by rw [hprod]; exact hk')
    intro i hi
    rw [List.length_replicate] at hi
    obtain ⟨q, hq⟩ := rectIdx_surj i hi
    have := congrArg Fin.val (congrFun h q)
    simp only [φ, groupMap] at this
    rw [hq] at this
    exact this
  have himg : (Finset.range (N ^ nRect g)).image φ = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, Fintype.card_fun, Fintype.card_fin,
      card_rect]
  have h := Finset.sum_image (f := fun ι : Grid.Rect g → Fin N => F (fun q => (ι q).val)) hinj
  rw [himg] at h
  exact h.symm

/-- **N03.** -/
theorem ZNF_eq_sum_iotaS (g : ℕ) (dN : ℕ → ℕ → ℕ) (st : STab) {c₀ DP : ℕ}
    (hp : PiecesProps c₀ DP st.lam st.NC st.AC st.crC st.ccC st.FrC st.HrC st.FcC st.HcC)
    (hd : ∀ e : Sym2 (Grid.Cell g), ¬ e.IsDiag → 0 < gridD g dN e)
    (hdle : ∀ e : Sym2 (Grid.Cell g), ¬ e.IsDiag → gridD g dN e ≤ 2 ^ st.lam)
    (env : NFO (g * g) (toSym2 (g * g) dN) → R) :
    ZNF (g * g) (toSym2 (g * g) dN) R env =
      ∑ s ∈ Finset.range (st.NC ^ nRect g),
        Grid.ZC hd (fun q => st.AC (iotaS st g s (rectIdx q))) R
          (fun o => gmap (toSym2 (g * g) dN) o R env) := by
  classical
  have hA : ZNF (g * g) (toSym2 (g * g) dN) R env
      = Grid.ZC hd Grid.Tnat R (fun o => gmap (toSym2 (g * g) dN) o R env) :=
    (Z_grid_eq_ZNF _ R env).symm.trans (Grid.ZC_Tnat hd R _).symm
  have hcong : ∀ (q : Grid.Rect g) (x y u v : ℕ),
      x < Grid.d1 (gridD g dN) q → y < Grid.d2 (gridD g dN) q →
      u < Grid.d2 (gridD g dN) q → v < Grid.d1 (gridD g dN) q →
      (Grid.Tnat : Grid.Pieces g) q x y u v
        = (fun (q : Grid.Rect g) (x y u v : ℕ) =>
            ∑ θ, (fun (θ : Fin st.NC) (_ : Grid.Rect g) => st.AC θ.val) θ q x y u v)
          q x y u v := by
    intro q x y u v hx hy hu hv
    have hdg := SNSumIota_diag_le g st.lam (gridD g dN) hdle q
    have hx' : x < 2 ^ st.lam := lt_of_lt_of_le hx hdg.1
    have hy' : y < 2 ^ st.lam := lt_of_lt_of_le hy hdg.2
    have hu' : u < 2 ^ st.lam := lt_of_lt_of_le hu hdg.2
    have hv' : v < 2 ^ st.lam := lt_of_lt_of_le hv hdg.1
    simp only [Grid.Tnat]
    rw [Fin.sum_univ_eq_sum_range (fun θ => st.AC θ x y u v)]
    exact (hp.sum_eq x y u v hx' hy' hu' hv').symm
  rw [hA, Grid.ZC_congr hd hcong R _,
    Grid.ZC_sum hd (fun (θ : Fin st.NC) (_ : Grid.Rect g) => st.AC θ.val) R _]
  simp only [OVal.sum]
  exact (SNSumIota_sum_rect g st.NC hp.one_le_n
    (fun ι => Grid.ZC hd (fun q => st.AC (ι q)) R
      (fun o => gmap (toSym2 (g * g) dN) o R env))).symm

end RingCSP.UnifSeg
