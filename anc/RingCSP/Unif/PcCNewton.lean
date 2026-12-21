module

public import RingCSP.Unif.PcCVec

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc MvPolynomial

private theorem PcCNewton_toV_vmul' (E E1 E2 : ℕ) (hE : E = E1 + E2) (a b : List ℚ)
    (ha : GoodV E1 a) (hb : GoodV E2 b) :
    GoodV E (vmul QOps E1 E2 a b) ∧ toV E (vmul QOps E1 E2 a b) = toV E1 a * toV E2 b := by
  subst hE
  exact ⟨goodV_vmul E1 E2 a b, toV_vmul E1 E2 a b ha hb⟩

private theorem PcCNewton_basis (k : ℕ) :
    GoodV (k + 1) (basisV QOps (k + 1) [k + 1]) ∧
      toV (k + 1) (basisV QOps (k + 1) [k + 1]) = t (k + 1) := by
  refine ⟨by simp [GoodV, basisV], ?_⟩
  rw [toV_basisV]
  · simp [tpowM]
  · rw [mem_partsL]; simp

private theorem PcCNewton_listsum (n : ℕ) (g : ℕ → V) :
    ((List.range n).map g).sum = ∑ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

private theorem PcCNewton_zero :
    GoodV 0 [QOps.one] ∧ toV 0 [QOps.one] = 1 := by
  have h0 : partsL 0 = [[]] := by decide
  refine ⟨by simp [GoodV, h0], ?_⟩
  simp [toV, h0, ppart, QOps, ringOps, tpowM]

private theorem PcCNewton_sgn (k : ℕ) : QOps.sgn k = (-1 : ℚ) ^ k := by
  unfold ROps.sgn
  rcases Nat.even_or_odd k with h | h
  · rw [if_pos (Nat.even_iff.mp h), h.neg_one_pow]; rfl
  · rw [if_neg (by have := Nat.odd_iff.mp h; omega), h.neg_one_pow]; rfl

private theorem PcCNewton_inv (n : ℕ) : QOps.inv (n + 1) = ((n + 1 : ℚ))⁻¹ := by
  simp [QOps, ringOps]

private theorem PcCNewton_getD_append (tab : List (List ℚ)) (x : List ℚ) (m : ℕ) :
    (tab ++ [x]).getD m [] = if m < tab.length then tab.getD m [] else if m = tab.length then x else [] := by
  split_ifs with h1 h2
  · rw [List.getD_append _ _ _ _ h1]
  · subst h2; rw [List.getD_append_right _ _ _ _ le_rfl]; simp
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by simp; omega)]; rfl

private theorem PcCNewton_hstep (tab : List (List ℚ)) (n : ℕ) (hl : tab.length = n + 1)
    (ih : ∀ m ≤ n, GoodV m (tab.getD m []) ∧ toV m (tab.getD m []) = hN m) :
    (hStep QOps tab n).length = n + 2 ∧ ∀ m ≤ n + 1,
      GoodV m ((hStep QOps tab n).getD m []) ∧ toV m ((hStep QOps tab n).getD m []) = hN m := by
  refine ⟨by simp [hStep, hl], fun m hm => ?_⟩
  unfold hStep
  rw [PcCNewton_getD_append, hl]
  by_cases hmn : m < n + 1
  · rw [if_pos hmn]; exact ih m (by omega)
  rw [if_neg hmn, if_pos (by omega)]
  obtain rfl : m = n + 1 := by omega
  have hmem : ∀ v ∈ (List.range (n + 1)).map (fun k => vmul QOps (k + 1) (n - k)
      (basisV QOps (k + 1) [k + 1]) (tab.getD (n - k) [])), GoodV (n + 1) v := by
    intro v hv
    simp only [List.mem_map, List.mem_range] at hv
    obtain ⟨k, hk, rfl⟩ := hv
    exact (PcCNewton_toV_vmul' (n + 1) (k + 1) (n - k) (by omega) _ _ (PcCNewton_basis k).1
      (ih (n - k) (by omega)).1).1
  obtain ⟨hg, hs⟩ := toV_vsumN (n + 1) _ hmem
  refine ⟨by simpa [GoodV, ROps.vscale] using hg, ?_⟩
  rw [toV_vscale, hs, List.map_map, PcCNewton_listsum, hN_succ, PcCNewton_inv, C_mul',
    Fin.sum_univ_eq_sum_range (fun k => t (k + 1) * hN (n - k))]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  simp only [Function.comp]
  rw [(PcCNewton_toV_vmul' (n + 1) (k + 1) (n - k) (by omega) _ _ (PcCNewton_basis k).1
      (ih (n - k) (by omega)).1).2, (PcCNewton_basis k).2, (ih (n - k) (by omega)).2]

private theorem PcCNewton_estep (tab : List (List ℚ)) (n : ℕ) (hl : tab.length = n + 1)
    (ih : ∀ m ≤ n, GoodV m (tab.getD m []) ∧ toV m (tab.getD m []) = eN m) :
    (eStep QOps tab n).length = n + 2 ∧ ∀ m ≤ n + 1,
      GoodV m ((eStep QOps tab n).getD m []) ∧ toV m ((eStep QOps tab n).getD m []) = eN m := by
  refine ⟨by simp [eStep, hl], fun m hm => ?_⟩
  unfold eStep
  rw [PcCNewton_getD_append, hl]
  by_cases hmn : m < n + 1
  · rw [if_pos hmn]; exact ih m (by omega)
  rw [if_neg hmn, if_pos (by omega)]
  obtain rfl : m = n + 1 := by omega
  have hmem : ∀ v ∈ (List.range (n + 1)).map (fun k => QOps.vscale (QOps.sgn k) (vmul QOps (k + 1)
      (n - k) (basisV QOps (k + 1) [k + 1]) (tab.getD (n - k) []))), GoodV (n + 1) v := by
    intro v hv
    simp only [List.mem_map, List.mem_range] at hv
    obtain ⟨k, hk, rfl⟩ := hv
    simpa [GoodV, ROps.vscale] using (PcCNewton_toV_vmul' (n + 1) (k + 1) (n - k) (by omega) _ _
      (PcCNewton_basis k).1 (ih (n - k) (by omega)).1).1
  obtain ⟨hg, hs⟩ := toV_vsumN (n + 1) _ hmem
  refine ⟨by simpa [GoodV, ROps.vscale] using hg, ?_⟩
  rw [toV_vscale, hs, List.map_map, PcCNewton_listsum, eN_succ, PcCNewton_inv, C_mul',
    Fin.sum_univ_eq_sum_range (fun k => ((-1 : ℚ) ^ k) • (t (k + 1) * eN (n - k)))]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  simp only [Function.comp]
  rw [toV_vscale, (PcCNewton_toV_vmul' (n + 1) (k + 1) (n - k) (by omega) _ _ (PcCNewton_basis k).1
      (ih (n - k) (by omega)).1).2, (PcCNewton_basis k).2, (ih (n - k) (by omega)).2,
    PcCNewton_sgn, C_mul']

private theorem PcCNewton_hInv (W : ℕ) : (hTab QOps W).length = W + 1 ∧
    ∀ n ≤ W, GoodV n ((hTab QOps W).getD n []) ∧ toV n ((hTab QOps W).getD n []) = hN n := by
  induction W with
  | zero =>
    refine ⟨rfl, fun n hn => ?_⟩
    obtain rfl : n = 0 := by omega
    simpa [hTab, hN_zero] using PcCNewton_zero
  | succ W ih =>
    have : hTab QOps (W + 1) = hStep QOps (hTab QOps W) W := by
      simp only [hTab, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [this]
    exact PcCNewton_hstep _ W ih.1 ih.2

private theorem PcCNewton_eInv (W : ℕ) : (eTab QOps W).length = W + 1 ∧
    ∀ n ≤ W, GoodV n ((eTab QOps W).getD n []) ∧ toV n ((eTab QOps W).getD n []) = eN n := by
  induction W with
  | zero =>
    refine ⟨rfl, fun n hn => ?_⟩
    obtain rfl : n = 0 := by omega
    simpa [eTab, eN_zero] using PcCNewton_zero
  | succ W ih =>
    have : eTab QOps (W + 1) = eStep QOps (eTab QOps W) W := by
      simp only [eTab, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [this]
    exact PcCNewton_estep _ W ih.1 ih.2

/-- **PC06.** `h_n`. -/
theorem hTab_spec (W n : ℕ) (hn : n ≤ W) :
    GoodV n ((hTab QOps W).getD n []) ∧ toV n ((hTab QOps W).getD n []) = hN n :=
  (PcCNewton_hInv W).2 n hn

/-- **PC06.** `e_n`. -/
theorem eTab_spec (W n : ℕ) (hn : n ≤ W) :
    GoodV n ((eTab QOps W).getD n []) ∧ toV n ((eTab QOps W).getD n []) = eN n :=
  (PcCNewton_eInv W).2 n hn

private theorem PcCNewton_prod (tab : List (List ℚ)) (f : ℕ → V) (W : ℕ)
    (htab : ∀ n ≤ W, GoodV n (tab.getD n []) ∧ toV n (tab.getD n []) = f n) :
    ∀ (ρ : List ℕ) (acc : ℕ × List ℚ), (∀ i ∈ ρ, i ≤ W) → GoodV acc.1 acc.2 →
      GoodV (acc.1 + ρ.sum) (ρ.foldl (fun (acc : ℕ × List ℚ) n =>
          (acc.1 + n, vmul QOps acc.1 n acc.2 (tab.getD n []))) acc).2 ∧
      (ρ.foldl (fun (acc : ℕ × List ℚ) n =>
          (acc.1 + n, vmul QOps acc.1 n acc.2 (tab.getD n []))) acc).1 = acc.1 + ρ.sum ∧
      toV (acc.1 + ρ.sum) (ρ.foldl (fun (acc : ℕ × List ℚ) n =>
          (acc.1 + n, vmul QOps acc.1 n acc.2 (tab.getD n []))) acc).2 =
        toV acc.1 acc.2 * ((ρ : Multiset ℕ).map f).prod := by
  intro ρ
  induction ρ with
  | nil => intro acc _ h; simpa using h
  | cons a ρ ih =>
    intro acc hW hg
    have ha := htab a (hW a (by simp))
    have hstep := PcCNewton_toV_vmul' (acc.1 + a) acc.1 a rfl acc.2 _ hg ha.1
    obtain ⟨h1, h2, h3⟩ := ih (acc.1 + a, vmul QOps acc.1 a acc.2 (tab.getD a []))
      (fun i hi => hW i (by simp [hi])) hstep.1
    simp only [List.foldl_cons, List.sum_cons]
    rw [show acc.1 + (a + ρ.sum) = acc.1 + a + ρ.sum by omega]
    refine ⟨h1, by rw [h2], ?_⟩
    rw [h3, hstep.2, ha.2]
    simp [mul_assoc]

private theorem PcCNewton_prodV (tab : List (List ℚ)) (f : ℕ → V) (W E : ℕ)
    (htab : ∀ n ≤ W, GoodV n (tab.getD n []) ∧ toV n (tab.getD n []) = f n)
    (ρ : List ℕ) (hρ : ρ ∈ partsL E) (hE : E ≤ W) :
    GoodV E (productV QOps tab ρ) ∧ toV E (productV QOps tab ρ) = ((ρ : Multiset ℕ).map f).prod := by
  have hs : ρ.sum = E := ((mem_partsL E ρ).mp hρ).2.1
  have hW : ∀ i ∈ ρ, i ≤ W := fun i hi => le_trans (hs ▸ List.le_sum_of_mem hi) hE
  obtain ⟨h1, -, h3⟩ := PcCNewton_prod tab f W htab ρ (0, [QOps.one]) hW PcCNewton_zero.1
  simp only [zero_add, hs] at h1 h3
  refine ⟨h1, ?_⟩
  unfold productV
  rw [h3, PcCNewton_zero.2, one_mul]

/-- **PC06.** `h_ρ`. -/
theorem productV_hTab (W E : ℕ) (ρ : List ℕ) (hρ : ρ ∈ partsL E) (hE : E ≤ W) :
    GoodV E (productV QOps (hTab QOps W) ρ) ∧
      toV E (productV QOps (hTab QOps W) ρ) = hM (ρ : Multiset ℕ) :=
  PcCNewton_prodV _ hN W E (fun n hn => hTab_spec W n hn) ρ hρ hE

/-- **PC06.** `e_ρ`. -/
theorem productV_eTab (W E : ℕ) (ρ : List ℕ) (hρ : ρ ∈ partsL E) (hE : E ≤ W) :
    GoodV E (productV QOps (eTab QOps W) ρ) ∧
      toV E (productV QOps (eTab QOps W) ρ) = eM (ρ : Multiset ℕ) :=
  PcCNewton_prodV _ eN W E (fun n hn => eTab_spec W n hn) ρ hρ hE

end RingCSP.Unif
