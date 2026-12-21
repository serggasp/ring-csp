module

public import RingCSP.Unif.PcCVec
public import RingCSP.Rcsp.PcT1Lemma10
public import RingCSP.Rcsp.PcN1Mono

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc MvPolynomial

private theorem PcCPhi_lsum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

private theorem PcCPhi_getD_map {β : Type} (f : ℕ → β) (n w : ℕ) (d : β) (hw : w < n) :
    ((List.range n).map f).getD w d = f w := by simp [hw]

private theorem PcCPhi_ppart_mem (E i : ℕ) (hi : i < (partsL E).length) : ppart E i ∈ partsL E := by
  unfold ppart; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _

private theorem PcCPhi_toV_mem (E : ℕ) (v : List ℚ) :
    toV E v ∈ weightedHomogeneousSubmodule ℚ wt E := by
  unfold toV
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [C_mul']
  refine Submodule.smul_mem _ _ ?_
  have := (mem_partsL E _).1 (PcCPhi_ppart_mem E i (Finset.mem_range.1 hi))
  have h2 := tpowM_mem_VE (ppart E i : Multiset ℕ) (fun p hp => this.1 p (Multiset.mem_coe.1 hp))
  rw [Multiset.sum_coe, this.2.1] at h2
  exact h2

private theorem PcCPhi_wcomp_toV (k w : ℕ) (v : List ℚ) :
    wcomp k (toV w v) = if k = w then toV w v else 0 :=
  weightedHomogeneousComponent_of_mem (PcCPhi_toV_mem w v)

private theorem PcCPhi_wcomp_mul (w i j : ℕ) (u v : List ℚ) :
    wcomp w (toV i u * toV j v) = if w = i + j then toV i u * toV j v else 0 :=
  weightedHomogeneousComponent_of_mem ((mem_weightedHomogeneousSubmodule _ _ _ _).2
    (((mem_weightedHomogeneousSubmodule _ _ _ _).1 (PcCPhi_toV_mem i u)).mul
      ((mem_weightedHomogeneousSubmodule _ _ _ _).1 (PcCPhi_toV_mem j v))))

private theorem PcCPhi_wcomp_gtoV (a : List (List ℚ)) (k : ℕ) :
    wcomp k (gtoV a) = if k < a.length then toV k (a.getD k []) else 0 := by
  unfold gtoV
  rw [map_sum]
  simp_rw [PcCPhi_wcomp_toV]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

private theorem PcCPhi_gtoV_map (W : ℕ) (f : ℕ → List ℚ) :
    gtoV ((List.range (W + 1)).map f) = ∑ w ∈ Finset.range (W + 1), toV w (f w) := by
  unfold gtoV
  rw [List.length_map, List.length_range]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [PcCPhi_getD_map _ _ _ _ (Finset.mem_range.1 hw)]

private theorem PcCPhi_good_map (W : ℕ) (f : ℕ → List ℚ) (hf : ∀ w ≤ W, GoodV w (f w)) :
    GoodG W ((List.range (W + 1)).map f) := by
  refine ⟨by simp, fun w hw => ?_⟩
  rw [PcCPhi_getD_map _ _ _ _ (by omega)]
  exact hf w hw

private theorem PcCPhi_zeroV (w : ℕ) : GoodV w (zeroV QOps w) ∧ toV w (zeroV QOps w) = 0 := by
  refine ⟨by simp [GoodV, zeroV], ?_⟩
  unfold toV
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  simp [zeroV, List.getD_eq_getElem?_getD, hi', QOps, ringOps]

private theorem PcCPhi_vscale (w : ℕ) (c : ℚ) (u : List ℚ) (hu : GoodV w u) :
    GoodV w (QOps.vscale c u) ∧ toV w (QOps.vscale c u) = C c * toV w u := by
  refine ⟨?_, toV_vscale w c u⟩
  unfold GoodV at *; simp [ROps.vscale, hu]

private noncomputable def PcCPhi_tr (W : ℕ) (f : V) : V := ∑ w ∈ Finset.range (W + 1), wcomp w f

private theorem PcCPhi_tr_of_WtLe (W d : ℕ) (f : V) (hf : WtLe f d) (hd : d ≤ W) :
    PcCPhi_tr W f = f := by
  ext m
  simp only [PcCPhi_tr, coeff_sum, wcomp, coeff_weightedHomogeneousComponent]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · by_contra hc
    have := hf m (mem_support_iff.2 (Ne.symm hc))
    exact h (Finset.mem_range.2 (by unfold mwt at this; omega))

private theorem PcCPhi_gmul (W : ℕ) (a b : List (List ℚ)) (ha : GoodG W a) (hb : GoodG W b) :
    GoodG W (gmul QOps W a b) ∧ gtoV (gmul QOps W a b) = PcCPhi_tr W (gtoV a * gtoV b) := by
  have hcomp : ∀ w ≤ W, GoodV w (QOps.vsumN (partsL w).length ((List.range (w + 1)).map fun w1 =>
      vmul QOps w1 (w - w1) (a.getD w1 []) (b.getD (w - w1) []))) ∧
      toV w (QOps.vsumN (partsL w).length ((List.range (w + 1)).map fun w1 =>
      vmul QOps w1 (w - w1) (a.getD w1 []) (b.getD (w - w1) []))) = ∑ w1 ∈ Finset.range (w + 1),
        toV w1 (a.getD w1 []) * toV (w - w1) (b.getD (w - w1) []) := by
    intro w hw
    have hv : ∀ v ∈ (List.range (w + 1)).map (fun w1 =>
        vmul QOps w1 (w - w1) (a.getD w1 []) (b.getD (w - w1) [])), GoodV w v := by
      intro v hv
      obtain ⟨w1, hw1, rfl⟩ := List.mem_map.1 hv
      have := goodV_vmul w1 (w - w1) (a.getD w1 []) (b.getD (w - w1) [])
      rwa [Nat.add_sub_cancel' (by simp at hw1; omega)] at this
    refine ⟨(toV_vsumN w _ hv).1, ?_⟩
    rw [(toV_vsumN w _ hv).2, List.map_map, PcCPhi_lsum]
    refine Finset.sum_congr rfl fun w1 hw1 => ?_
    have hw1' : w1 ≤ w := by simp at hw1; omega
    have := toV_vmul w1 (w - w1) (a.getD w1 []) (b.getD (w - w1) []) (ha.2 w1 (by omega))
      (hb.2 (w - w1) (by omega))
    rw [Nat.add_sub_cancel' hw1'] at this
    exact this
  refine ⟨PcCPhi_good_map W _ fun w hw => (hcomp w hw).1, ?_⟩
  rw [gmul, PcCPhi_gtoV_map, PcCPhi_tr]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hw' : w ≤ W := by simp at hw; omega
  rw [(hcomp w hw').2, gtoV, gtoV, ha.1, hb.1, Finset.sum_mul_sum]
  simp_rw [map_sum, PcCPhi_wcomp_mul]
  have inner : ∀ i ∈ Finset.range (W + 1), (∑ j ∈ Finset.range (W + 1),
      if w = i + j then toV i (a.getD i []) * toV j (b.getD j []) else 0) =
      if i ≤ w then toV i (a.getD i []) * toV (w - i) (b.getD (w - i) []) else 0 := by
    intro i _
    split_ifs with hi
    · rw [Finset.sum_eq_single (w - i)]
      · rw [if_pos (by omega)]
      · intro j _ hj; rw [if_neg]; omega
      · intro h; simp at h; omega
    · apply Finset.sum_eq_zero; intro j _; rw [if_neg]; omega
  rw [Finset.sum_congr rfl inner, ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext x; simp; omega

private theorem PcCPhi_sgn (k : ℕ) : QOps.sgn k = (-1 : ℚ) ^ k := by
  unfold ROps.sgn
  rcases Nat.even_or_odd k with h | h
  · rw [if_pos (Nat.even_iff.1 h), h.neg_one_pow]; rfl
  · rw [if_neg (by rw [Nat.odd_iff.1 h]; omega), h.neg_one_pow]; rfl

private theorem PcCPhi_phiP (W n : ℕ) (hn : 1 ≤ n) (hnW : n ≤ W) :
    GoodG W (phiP QOps W n) ∧ gtoV (phiP QOps W n) = Phi (t n) := by
  have hcomp : ∀ w ≤ W, GoodV w (if 1 ≤ w ∧ w ≤ n then
      QOps.vscale (QOps.mul (QOps.sgn (n - 1)) (QOps.nat (n.choose w))) (basisV QOps w [w])
      else zeroV QOps w) ∧ toV w (if 1 ≤ w ∧ w ≤ n then
      QOps.vscale (QOps.mul (QOps.sgn (n - 1)) (QOps.nat (n.choose w))) (basisV QOps w [w])
      else zeroV QOps w) = if 1 ≤ w ∧ w ≤ n then
        ((-1 : ℚ) ^ (n - 1) * (n.choose w : ℚ)) • t w else 0 := by
    intro w _
    split_ifs with h
    · have hb : GoodV w (basisV QOps w [w]) := by simp [GoodV, basisV]
      refine ⟨(PcCPhi_vscale w _ _ hb).1, ?_⟩
      rw [(PcCPhi_vscale w _ _ hb).2, toV_basisV w [w] (by
        rw [mem_partsL]; simp; omega), C_mul', PcCPhi_sgn]
      simp [tpowM]; rfl
    · exact PcCPhi_zeroV w
  refine ⟨PcCPhi_good_map W _ fun w hw => (hcomp w hw).1, ?_⟩
  rw [phiP, PcCPhi_gtoV_map]
  rw [Finset.sum_congr rfl fun w hw => (hcomp w (by simp at hw; omega)).2, ← Finset.sum_filter]
  rw [Phi, t, aeval_X, Nat.sub_add_cancel hn, Finset.smul_sum]
  have hset : (Finset.range (W + 1)).filter (fun w => 1 ≤ w ∧ w ≤ n) = Finset.Icc 1 n := by
    ext x; simp; omega
  rw [hset]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]

private theorem PcCPhi_gone (W : ℕ) : GoodG W (gone QOps W) ∧ gtoV (gone QOps W) = 1 := by
  have h0 : (partsL 0) = [[]] := by simp [partsL, partsAux]
  refine ⟨PcCPhi_good_map W _ fun w _ => ?_, ?_⟩
  · split_ifs with h
    · subst h; simp [GoodV, h0]
    · exact (PcCPhi_zeroV w).1
  · rw [gone, PcCPhi_gtoV_map, Finset.sum_eq_single 0]
    · simp [toV, h0, ppart, tpowM, QOps, ringOps]
    · intro w _ hw; rw [if_neg hw]; exact (PcCPhi_zeroV w).2
    · intro h; simp at h

private theorem PcCPhi_fold (W : ℕ) : ∀ (l : List ℕ) (acc : List (List ℚ)) (p : Multiset ℕ),
    GoodG W acc → gtoV acc = Phi (tpowM p) → PosParts p → (∀ n ∈ l, 1 ≤ n) → p.sum + l.sum ≤ W →
    GoodG W (l.foldl (fun acc n => gmul QOps W acc (phiP QOps W n)) acc) ∧
      gtoV (l.foldl (fun acc n => gmul QOps W acc (phiP QOps W n)) acc) = Phi (tpowM (p + l)) := by
  intro l
  induction l with
  | nil => intro acc p h1 h2 _ _ _; simpa using ⟨h1, h2⟩
  | cons n l ih =>
    intro acc p h1 h2 h3 h4 h5
    simp only [List.foldl_cons]
    have hn := h4 n (by simp)
    have hsum : p.sum + n + l.sum ≤ W := by simp at h5; omega
    obtain ⟨g1, g2⟩ := PcCPhi_phiP W n hn (by omega)
    obtain ⟨m1, m2⟩ := PcCPhi_gmul W acc _ h1 g1
    have hpos : PosParts (p + {n}) := by
      intro q hq
      rcases Multiset.mem_add.1 hq with hq | hq
      · exact h3 q hq
      · rw [Multiset.mem_singleton.1 hq]; exact hn
    have key : gtoV (gmul QOps W acc (phiP QOps W n)) = Phi (tpowM (p + {n})) := by
      rw [m2, h2, g2, ← map_mul]
      have : tpowM p * t n = tpowM (p + {n}) := by
        simp [tpowM, Multiset.map_add, Multiset.prod_add]
      rw [this]
      exact PcCPhi_tr_of_WtLe W (p + {n}).sum _ (Phi_WtLe _ _ (tpowM_mem_VE _ hpos))
        (by simp; omega)
    have hl : ∀ m ∈ l, 1 ≤ m := fun m hm => h4 m (List.mem_cons_of_mem _ hm)
    have hs : (p + {n}).sum + l.sum ≤ W := by rw [Multiset.sum_add, Multiset.sum_singleton]; omega
    have := ih (gmul QOps W acc (phiP QOps W n)) (p + {n})
    have h2 := this m1
    have h3 := h2 key
    have h4 := h3 hpos hl hs
    rwa [add_assoc, Multiset.singleton_add, Multiset.cons_coe] at h4

private theorem PcCPhi_phiMono (W E : ℕ) (hE : E ≤ W) (μ : List ℕ) (hμ : μ ∈ partsL E) :
    GoodG W (phiMono QOps W μ) ∧ gtoV (phiMono QOps W μ) = Phi (tpowM (μ : Multiset ℕ)) := by
  obtain ⟨h1, h2, -⟩ := (mem_partsL E _).1 hμ
  have := PcCPhi_fold W μ (gone QOps W) 0 (PcCPhi_gone W).1
    (by rw [(PcCPhi_gone W).2]; simp [tpowM]) (by intro q hq; simp at hq) h1 (by simp; omega)
  simpa [phiMono] using this

/-- **PC10.** `Φ`. -/
theorem gtoV_phiV (W E : ℕ) (v : List ℚ) (hE : E ≤ W) (hv : GoodV E v) :
    GoodG W (phiV QOps W E v) ∧ gtoV (phiV QOps W E v) = Phi (toV E v) := by
  have hmono : ∀ i ∈ Finset.range (partsL E).length, GoodG W (phiMono QOps W (ppart E i)) ∧
      gtoV (phiMono QOps W (ppart E i)) = Phi (tpowM (ppart E i : Multiset ℕ)) := fun i hi =>
    PcCPhi_phiMono W E hE _ (PcCPhi_ppart_mem E i (Finset.mem_range.1 hi))
  have hcomp : ∀ w ≤ W, GoodV w (QOps.vsumN (partsL w).length
      ((List.range (partsL E).length).map fun i =>
        QOps.vscale (QOps.get v i) ((phiMono QOps W (ppart E i)).getD w []))) ∧
      toV w (QOps.vsumN (partsL w).length
      ((List.range (partsL E).length).map fun i =>
        QOps.vscale (QOps.get v i) ((phiMono QOps W (ppart E i)).getD w []))) =
      ∑ i ∈ Finset.range (partsL E).length,
        C (v.getD i 0) * toV w ((phiMono QOps W (ppart E i)).getD w []) := by
    intro w hw
    have hv : ∀ u ∈ (List.range (partsL E).length).map (fun i =>
        QOps.vscale (QOps.get v i) ((phiMono QOps W (ppart E i)).getD w [])), GoodV w u := by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hu
      exact (PcCPhi_vscale w _ _ ((hmono i (by simpa using hi)).1.2 w hw)).1
    refine ⟨(toV_vsumN w _ hv).1, ?_⟩
    rw [(toV_vsumN w _ hv).2, List.map_map, PcCPhi_lsum]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact (PcCPhi_vscale w _ _ ((hmono i hi).1.2 w hw)).2
  refine ⟨PcCPhi_good_map W _ fun w hw => (hcomp w hw).1, ?_⟩
  rw [phiV, PcCPhi_gtoV_map,
    Finset.sum_congr rfl fun w hw => (hcomp w (by simp at hw; omega)).2, Finset.sum_comm]
  conv_rhs => rw [toV, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_mul, ← (hmono i hi).2, ← Finset.mul_sum, gtoV, (hmono i hi).1.1]
  congr 1
  simp [Phi]

/-- **PC10.** `a⟨i⟩`. -/
theorem gtoV_abrC (h : ℕ) (a : List (List ℚ)) (ha : GoodG h a) (i : ℕ) :
    GoodG h (abrC QOps h a i) ∧ gtoV (abrC QOps h a i) = abr (gtoV a) h i := by
  refine ⟨PcCPhi_good_map h _ fun w hw => (PcCPhi_vscale w _ _ (ha.2 w hw)).1, ?_⟩
  rw [abrC, PcCPhi_gtoV_map, abr]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [(PcCPhi_vscale w _ _ (ha.2 w (by simp at hw; omega))).2, PcCPhi_wcomp_gtoV, ha.1,
    if_pos (by simpa using hw), C_mul']
  rfl

/-- **PC10.** A homogeneous vector as a graded one. -/
theorem gtoV_gOf (E : ℕ) (v : List ℚ) (hv : GoodV E v) :
    GoodG E (gOf QOps E v) ∧ gtoV (gOf QOps E v) = toV E v := by
  refine ⟨PcCPhi_good_map E _ fun w hw => ?_, ?_⟩
  · split_ifs with h
    · subst h; exact hv
    · exact (PcCPhi_zeroV w).1
  · rw [gOf, PcCPhi_gtoV_map, Finset.sum_eq_single E]
    · rw [if_pos rfl]
    · intro w _ hw; rw [if_neg hw]; exact (PcCPhi_zeroV w).2
    · intro h; simp at h

end RingCSP.Unif
