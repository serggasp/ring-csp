module

public import RingCSP.OS.Insert
public import RingCSP.OS.InsArith

@[expose] public section

namespace RingCSP.OS

open RingCSPSpecOaiSparsify

theorem DepthB_geo_eq (m x : ℕ) : geo m x = ∑ i ∈ Finset.range m, x ^ i := by
  induction m with
  | zero => simp [geo]
  | succ m ih => simp [geo, Finset.sum_range_succ, ih]

theorem DepthB_sum_Ico (k x : ℕ) : ∑ j ∈ Finset.Ico 1 k, x ^ (j - 1) = geo (k - 1) x := by
  rw [Finset.sum_Ico_eq_sum_range, DepthB_geo_eq]
  exact Finset.sum_congr rfl fun i _ => by simp

theorem ins_wid {M n k d : ℕ} {F : ℕ → Fm} {b : ℕ → Bool} (hP : IsPath M n k F b d) :
    ∀ t < d, ∀ S ∈ ins F t, 1 ≤ S.card ∧ S.card < k := by
  intro t ht S hS
  have hG : Good n k (F t) := isPath_good hP t ht.le
  obtain ⟨c, H, hch, hnext⟩ := hP.2 t ht
  have hX : F (t + 1) = kidA (F t) c H ∨ F (t + 1) = kidB (F t) c H := by
    rw [hnext]
    split_ifs <;> simp
  have hS' : S ∈ F (t + 1) \ F t := hS
  obtain ⟨h1, h2⟩ := kid_ins_width hG hch.1 hX S hS'
  have hc : c ≤ k := (viol_c_le hG hch.1).2
  exact ⟨h1, by omega⟩

theorem depth_le {M n k d : ℕ} {F : ℕ → Fm} {b : ℕ → Bool} (hM : 2 ≤ M)
    (hP : IsPath M n k F b d) : d ≤ Cc k M * n := by
  -- every step inserts at least one clause
  have hstep : ∀ t < d, 1 ≤ (ins F t).card := by
    intro t ht
    have hG : Good n k (F t) := isPath_good hP t ht.le
    obtain ⟨c, H, hch, hnext⟩ := hP.2 t ht
    have hV := hch.1
    have hX : F (t + 1) = kidA (F t) c H ∨ F (t + 1) = kidB (F t) c H := by
      rw [hnext]
      split_ifs <;> simp
    rcases hX with hX | hX
    · have hins : ins F t = {H} := by
        unfold ins
        rw [hX]
        exact kidA_ins hG hV
      rw [hins]
      simp
    · have hcard : ((sel (F t) c H).image (· \ H)).card = deg (F t) c H :=
        card_petals (F t) c H
      have hne : ((sel (F t) c H).image (· \ H)).Nonempty := by
        rw [← Finset.card_pos, hcard]
        exact hV.2.2.1
      have hsub : (sel (F t) c H).image (· \ H) ⊆ ins F t := by
        intro P hP'
        unfold ins
        rw [hX]
        exact petals_sub hG hV hP'
      exact le_trans (Finset.card_pos.mpr hne) (Finset.card_le_card hsub)
  -- the widths of the insertions
  have hsum_card : ∀ t < d, (ins F t).card
      = ∑ j ∈ Finset.Ico 1 k, (wid j (ins F t)).card := by
    intro t ht
    have hmem : ∀ S ∈ ins F t, S.card ∈ Finset.Ico 1 k := fun S hS =>
      Finset.mem_Ico.mpr (ins_wid hP t ht S hS)
    exact Finset.card_eq_sum_card_fiberwise hmem
  have hd : d ≤ ∑ t ∈ Finset.range d, (ins F t).card := by
    calc d = ∑ t ∈ Finset.range d, 1 := by simp
      _ ≤ ∑ t ∈ Finset.range d, (ins F t).card :=
          Finset.sum_le_sum fun t ht => hstep t (Finset.mem_range.mp ht)
  have hsw : ∑ t ∈ Finset.range d, (ins F t).card = ∑ j ∈ Finset.Ico 1 k, Tins F j d := by
    calc ∑ t ∈ Finset.range d, (ins F t).card
        = ∑ t ∈ Finset.range d, ∑ j ∈ Finset.Ico 1 k, (wid j (ins F t)).card :=
          Finset.sum_congr rfl fun t ht => hsum_card t (Finset.mem_range.mp ht)
      _ = ∑ j ∈ Finset.Ico 1 k, Tins F j d := Finset.sum_comm
  have hbound : ∑ j ∈ Finset.Ico 1 k, Tins F j d
      ≤ ∑ j ∈ Finset.Ico 1 k, 4 * (3 * M) ^ (j - 1) * n :=
    Finset.sum_le_sum fun j hj =>
      ins_closed n M (fun j => Tins F j d) (Tins_rec hM hP) j (Finset.mem_Ico.mp hj).1
  have hC : ∑ j ∈ Finset.Ico 1 k, 4 * (3 * M) ^ (j - 1) * n = Cc k M * n := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, DepthB_sum_Ico]
    rfl
  rw [hsw] at hd
  exact hd.trans (hbound.trans hC.le)

theorem countB_le {M n k d : ℕ} {F : ℕ → Fm} {b : ℕ → Bool} (hM : 2 ≤ M)
    (hP : IsPath M n k F b d) : M * ((Finset.range d).filter fun t => b t = true).card ≤ Gam k * n := by
  -- each `B` step has a width `j ∈ [1, k)` with `M^j` petals inserted of that width
  have key : ∀ t, ∃ j, (t < d ∧ b t = true) →
      (1 ≤ j ∧ j < k ∧ M ^ j ≤ (wid j (ins F t)).card) := by
    intro t
    by_cases h : t < d ∧ b t = true
    · obtain ⟨ht, hb⟩ := h
      have hG : Good n k (F t) := isPath_good hP t ht.le
      obtain ⟨c, H, hch, hnext⟩ := hP.2 t ht
      have hV := hch.1
      have hF : F (t + 1) = kidB (F t) c H := by
        rw [hnext]
        simp [hb]
      have hHpos : 0 < H.card := Finset.card_pos.mpr hV.1
      have hHc : H.card < c := hV.2.1
      have hck : c ≤ k := (viol_c_le hG hV).2
      refine ⟨c - H.card, fun _ => ⟨by omega, by omega, ?_⟩⟩
      have hsub : (sel (F t) c H).image (· \ H) ⊆ wid (c - H.card) (ins F t) := by
        intro P hP'
        have hPk : P ∈ ins F t := by
          unfold ins
          rw [hF]
          exact petals_sub hG hV hP'
        exact Finset.mem_filter.mpr ⟨hPk, petal_card (F t) c H P hP'⟩
      have hle := Finset.card_le_card hsub
      rw [card_petals (F t) c H] at hle
      exact le_trans hV.2.2.2 hle
    · exact ⟨0, fun h' => absurd h' h⟩
  choose J hJ using key
  set B := (Finset.range d).filter fun t => b t = true with hBdef
  have hJmem : ∀ t ∈ B, J t ∈ Finset.Ico 1 k := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨h1, h2, -⟩ := hJ t ⟨Finset.mem_range.mp ht1, ht2⟩
    exact Finset.mem_Ico.mpr ⟨h1, h2⟩
  have hcard : B.card = ∑ j ∈ Finset.Ico 1 k, (B.filter fun t => J t = j).card :=
    Finset.card_eq_sum_card_fiberwise hJmem
  have hbound : ∀ j ∈ Finset.Ico 1 k,
      M * (B.filter fun t => J t = j).card ≤ 4 * 3 ^ (j - 1) * n := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have h1 : M ^ j * (B.filter fun t => J t = j).card
        ≤ Tins F j d := by
      calc M ^ j * (B.filter fun t => J t = j).card
          = ∑ t ∈ B.filter (fun t => J t = j), M ^ j := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ t ∈ B.filter (fun t => J t = j), (wid j (ins F t)).card := by
            refine Finset.sum_le_sum fun t ht => ?_
            obtain ⟨htB, hJt⟩ := Finset.mem_filter.mp ht
            obtain ⟨htd, hbt⟩ := Finset.mem_filter.mp htB
            have h3 := (hJ t ⟨Finset.mem_range.mp htd, hbt⟩).2.2
            rw [hJt] at h3
            exact h3
        _ ≤ ∑ t ∈ Finset.range d, (wid j (ins F t)).card :=
            Finset.sum_le_sum_of_subset fun t ht =>
              (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
        _ = Tins F j d := rfl
    have h4 : Tins F j d ≤ 4 * (3 * M) ^ (j - 1) * n :=
      ins_closed n M (fun j => Tins F j d) (Tins_rec hM hP) j hj1
    have h5 : M ^ j * (B.filter fun t => J t = j).card ≤ 4 * (3 * M) ^ (j - 1) * n :=
      le_trans h1 h4
    have hpowj : M ^ j = M * M ^ (j - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have hMpos : 0 < M ^ (j - 1) := pow_pos (by omega) _
    have hmul : (M * (B.filter fun t => J t = j).card) * M ^ (j - 1)
        ≤ (4 * 3 ^ (j - 1) * n) * M ^ (j - 1) := by
      calc (M * (B.filter fun t => J t = j).card) * M ^ (j - 1)
          = M ^ j * (B.filter fun t => J t = j).card := by
            rw [hpowj]
            ring
        _ ≤ 4 * (3 * M) ^ (j - 1) * n := h5
        _ = (4 * 3 ^ (j - 1) * n) * M ^ (j - 1) := by
            rw [mul_pow]
            ring
    exact Nat.le_of_mul_le_mul_right hmul hMpos
  have hsumb : M * B.card = ∑ j ∈ Finset.Ico 1 k, M * (B.filter fun t => J t = j).card := by
    rw [hcard, Finset.mul_sum]
  have hfin : ∑ j ∈ Finset.Ico 1 k, M * (B.filter fun t => J t = j).card
      ≤ ∑ j ∈ Finset.Ico 1 k, 4 * 3 ^ (j - 1) * n :=
    Finset.sum_le_sum hbound
  have hGsum : ∑ j ∈ Finset.Ico 1 k, 4 * 3 ^ (j - 1) * n = Gam k * n := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, DepthB_sum_Ico]
    rfl
  rw [hsumb]
  exact hfin.trans hGsum.le

end RingCSP.OS
