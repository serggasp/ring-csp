module

public import RingCSP.Sparse.Defs

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

variable {V : Type} [Fintype V] [DecidableEq V]

theorem CSExist_good (r : ℕ) (hr : 2 ≤ r) (p : ℚ) (hp0 : 0 < p) (Hi : Hyp V)
    (hA : IsAntichain (· ⊆ ·) (Hi : Set (Finset V))) (hE : ∀ E ∈ Hi, E.Nonempty ∧ E.card ≤ r)
    (hw : p * (cSet Hi).card < pw p (big Hi)) : ∃ s L, CSGood r p Hi s L := by
  -- an edge of size at least two lies in `C`
  have hmemb : ∀ E, E ∈ big Hi ↔ E ∈ Hi ∧ 2 ≤ E.card := fun E => Finset.mem_filter
  have hsubC : ∀ E ∈ big Hi, E ⊆ cSet Hi := by
    intro E hE v hv
    obtain ⟨hEi, h2⟩ := (hmemb E).1 hE
    refine Finset.mem_filter.2 ⟨Finset.mem_univ v, ?_⟩
    intro hvH
    have hne : ({v} : Finset V) ≠ E := by
      intro h
      have hc : ({v} : Finset V).card = E.card := by rw [h]
      rw [Finset.card_singleton] at hc
      omega
    exact hA (Finset.mem_coe.2 hvH) (Finset.mem_coe.2 hEi) hne (Finset.singleton_subset_iff.2 hv)
  -- the link of a single vertex, times `p`, is the weight of the `s`-edges through it
  have hlink : ∀ (v : V) (s : ℕ), p * pw p (sLink {v} Hi s) =
      ∑ E ∈ Hi.filter (fun E => E.card = s ∧ ({v} : Finset V) ⊆ E), p ^ E.card := by
    intro v s
    have hinj : ∀ E ∈ Hi.filter (fun E => E.card = s ∧ ({v} : Finset V) ⊆ E),
        ∀ E' ∈ Hi.filter (fun E => E.card = s ∧ ({v} : Finset V) ⊆ E),
        E \ {v} = E' \ {v} → E = E' := by
      intro E hE E' hE' heq
      have hv : v ∈ E := Finset.singleton_subset_iff.1 (Finset.mem_filter.1 hE).2.2
      have hv' : v ∈ E' := Finset.singleton_subset_iff.1 (Finset.mem_filter.1 hE').2.2
      rw [Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase] at heq
      calc E = insert v (E.erase v) := (Finset.insert_erase hv).symm
        _ = insert v (E'.erase v) := by rw [heq]
        _ = E' := Finset.insert_erase hv'
    have hinj' : Set.InjOn (fun E : Finset V => E \ {v})
        ↑(Hi.filter (fun E => E.card = s ∧ ({v} : Finset V) ⊆ E)) := by
      intro E hE E' hE' heq
      exact hinj E (Finset.mem_coe.1 hE) E' (Finset.mem_coe.1 hE') heq
    unfold sLink pw
    rw [Finset.sum_image hinj', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro E hE
    have hvE : ({v} : Finset V) ⊆ E := (Finset.mem_filter.1 hE).2.2
    have hc : 1 ≤ E.card := Finset.card_pos.2 ⟨v, Finset.singleton_subset_iff.1 hvE⟩
    rw [Finset.card_sdiff_of_subset hvE, Finset.card_singleton, ← pow_succ', Nat.sub_add_cancel hc]
  -- the double counting, summed over `v ∈ C` and `s ∈ [2, r]`
  have hsumX : ∑ v ∈ cSet Hi, p * ∑ s ∈ Finset.Icc 2 r, pw p (sLink {v} Hi s) =
      ∑ E ∈ big Hi, (E.card : ℚ) * p ^ E.card := by
    have h1 : ∀ v ∈ cSet Hi, p * ∑ s ∈ Finset.Icc 2 r, pw p (sLink {v} Hi s) =
        ∑ s ∈ Finset.Icc 2 r, ∑ E ∈ Hi,
          (if E.card = s ∧ ({v} : Finset V) ⊆ E then p ^ E.card else 0) := by
      intro v _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [hlink v s, Finset.sum_filter]
    have hE_val : ∀ E ∈ Hi, (∑ v ∈ cSet Hi, ∑ s ∈ Finset.Icc 2 r,
        (if E.card = s ∧ ({v} : Finset V) ⊆ E then p ^ E.card else 0)) =
        (if 2 ≤ E.card then (E.card : ℚ) * p ^ E.card else 0) := by
      intro E hEi
      by_cases h2 : 2 ≤ E.card
      · have hEr : E.card ≤ r := (hE E hEi).2
        have hmem : E.card ∈ Finset.Icc 2 r := Finset.mem_Icc.2 ⟨h2, hEr⟩
        rw [if_pos h2]
        have hEC : E ⊆ cSet Hi := hsubC E ((hmemb E).2 ⟨hEi, h2⟩)
        have hinner : ∀ v ∈ cSet Hi, (∑ s ∈ Finset.Icc 2 r,
            (if E.card = s ∧ ({v} : Finset V) ⊆ E then p ^ E.card else 0)) =
            (if ({v} : Finset V) ⊆ E then p ^ E.card else 0) := by
          intro v _
          rw [Finset.sum_eq_single E.card]
          · simp
          · intro s _ hs
            exact if_neg (fun h => hs h.1.symm)
          · intro h
            exact absurd hmem h
        rw [Finset.sum_congr rfl hinner]
        have hfilt : (cSet Hi).filter (fun v => ({v} : Finset V) ⊆ E) = E := by
          ext v
          simp only [Finset.mem_filter, Finset.singleton_subset_iff]
          exact ⟨fun h => h.2, fun hv => ⟨hEC hv, hv⟩⟩
        rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]
      · rw [if_neg h2]
        apply Finset.sum_eq_zero
        intro v _
        apply Finset.sum_eq_zero
        intro s hs
        rw [Finset.mem_Icc] at hs
        exact if_neg (fun h => h2 (by rw [h.1]; exact hs.1))
    calc ∑ v ∈ cSet Hi, p * ∑ s ∈ Finset.Icc 2 r, pw p (sLink {v} Hi s)
        = ∑ v ∈ cSet Hi, ∑ s ∈ Finset.Icc 2 r, ∑ E ∈ Hi,
            (if E.card = s ∧ ({v} : Finset V) ⊆ E then p ^ E.card else 0) :=
          Finset.sum_congr rfl h1
      _ = ∑ v ∈ cSet Hi, ∑ E ∈ Hi, ∑ s ∈ Finset.Icc 2 r,
            (if E.card = s ∧ ({v} : Finset V) ⊆ E then p ^ E.card else 0) :=
          Finset.sum_congr rfl (fun v _ => Finset.sum_comm)
      _ = ∑ E ∈ Hi, ∑ v ∈ cSet Hi, ∑ s ∈ Finset.Icc 2 r,
            (if E.card = s ∧ ({v} : Finset V) ⊆ E then p ^ E.card else 0) :=
          Finset.sum_comm
      _ = ∑ E ∈ Hi, (if 2 ≤ E.card then (E.card : ℚ) * p ^ E.card else 0) :=
          Finset.sum_congr rfl hE_val
      _ = ∑ E ∈ big Hi, (E.card : ℚ) * p ^ E.card := by
          unfold big
          rw [Finset.sum_filter]
  -- the weight of `big Hi` is at most the double count
  have hbig : pw p (big Hi) ≤ ∑ E ∈ big Hi, (E.card : ℚ) * p ^ E.card := by
    unfold pw
    apply Finset.sum_le_sum
    intro E hE
    have hc : 1 ≤ E.card := by
      have := ((hmemb E).1 hE).2
      omega
    exact le_mul_of_one_le_left (pow_nonneg hp0.le _) (by exact_mod_cast hc)
  have hlt : p * ((cSet Hi).card : ℚ) < p * ∑ v ∈ cSet Hi, ∑ s ∈ Finset.Icc 2 r,
      pw p (sLink {v} Hi s) := by
    calc p * ((cSet Hi).card : ℚ) < pw p (big Hi) := hw
      _ ≤ ∑ E ∈ big Hi, (E.card : ℚ) * p ^ E.card := hbig
      _ = ∑ v ∈ cSet Hi, p * ∑ s ∈ Finset.Icc 2 r, pw p (sLink {v} Hi s) := hsumX.symm
      _ = p * ∑ v ∈ cSet Hi, ∑ s ∈ Finset.Icc 2 r, pw p (sLink {v} Hi s) := by
          rw [Finset.mul_sum]
  have hlt2 : ((cSet Hi).card : ℚ) < ∑ v ∈ cSet Hi, ∑ s ∈ Finset.Icc 2 r,
      pw p (sLink {v} Hi s) := lt_of_mul_lt_mul_left hlt hp0.le
  -- some `v ∈ C` has link weight sum above `1`
  obtain ⟨v, hvC, hXv⟩ : ∃ v ∈ cSet Hi, 1 < ∑ s ∈ Finset.Icc 2 r, pw p (sLink {v} Hi s) := by
    by_contra hcon
    push_neg at hcon
    have hle := Finset.sum_le_sum hcon
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hle
    linarith
  -- and then some `s` has link weight above `1/(4r)`
  obtain ⟨s, hsI, hpw⟩ : ∃ s ∈ Finset.Icc 2 r, 1 / (4 * (r : ℚ)) < pw p (sLink {v} Hi s) := by
    by_contra hcon
    push_neg at hcon
    have h1 := Finset.sum_le_card_nsmul _ _ _ hcon
    have hcard : (Finset.Icc 2 r).card ≤ r := by
      rw [Nat.card_Icc]
      omega
    have hcardQ : ((Finset.Icc 2 r).card : ℚ) ≤ r := by exact_mod_cast hcard
    have hr0 : (r : ℚ) ≠ 0 := by
      have : (0 : ℚ) < r := by exact_mod_cast (by omega : 0 < r)
      exact ne_of_gt this
    have h4 : ((Finset.Icc 2 r).card : ℚ) * (1 / (4 * (r : ℚ))) ≤ 1 / 4 := by
      calc ((Finset.Icc 2 r).card : ℚ) * (1 / (4 * (r : ℚ)))
          ≤ (r : ℚ) * (1 / (4 * (r : ℚ))) :=
            mul_le_mul_of_nonneg_right hcardQ (by positivity)
        _ = 1 / 4 := by
            rw [mul_one_div, div_eq_iff (mul_ne_zero (by norm_num) hr0)]
            ring
    rw [nsmul_eq_mul] at h1
    linarith
  refine ⟨s, {v}, ?_⟩
  unfold CSGood
  exact ⟨(Finset.mem_Icc.1 hsI).1, (Finset.mem_Icc.1 hsI).2, Finset.singleton_nonempty v,
    (Finset.mem_filter.1 hvC).2, hpw⟩

end RingCSP.Sparse
