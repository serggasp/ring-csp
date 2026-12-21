module

public import RingCSP.ContSp.ChBodySp
public import RingCSP.Chrom.LoopRuns

@[expose] public section

namespace RingCSP.ContSp

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSPSpecChrom RingCSP.Value RingCSP.Chrom RingCSP.Unif Groundwork

private theorem ChS2_size_nat (n : ℕ) : size n ≤ n + 1 := by
  change n.size + 1 ≤ n + 1
  have : n.size ≤ n := Nat.size_le.2 Nat.lt_two_pow_self
  omega

private theorem ChS2_size_edges (B : ℕ) (l : List (ℕ × ℕ))
    (hl : ∀ e ∈ l, e.1 ≤ B ∧ e.2 ≤ B) : size l ≤ l.length * (2 * B + 3) + 1 := by
  induction l with
  | nil => change ([] : List ℕ).sum + 1 ≤ _; simp
  | cons a t ih =>
    have ih' := ih fun e he => hl e (List.mem_cons_of_mem _ he)
    have ha := hl a List.mem_cons_self
    change ((a :: t).map fun x => size x + 1).sum + 1 ≤ _
    change (t.map fun x => size x + 1).sum + 1 ≤ _ at ih'
    rw [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := ChS2_size_nat a.1
    have h2 := ChS2_size_nat a.2
    change size a.1 + size a.2 + 1 + _ + 1 ≤ _
    nlinarith

private theorem ChS2_size_natWord_le (n : ℕ) (hn : n ≤ 1) : size (natWord n) ≤ 3 := by
  interval_cases n <;> decide

set_option maxHeartbeats 800000 in
/-- **Ch-S2.** `chM_runs` for `chSegM`, with polynomial space. -/
theorem chSegM_runs (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ c : ℝ, 0 < c ∧ ∃ e k : ℕ, ∀ G : Graph, G.WellFormed →
      ∃ t Sz : ℕ,
        t ≤ (2 * G.E.length + 2) * ((bodyMax c G.E.length * (G.E.length + 2)) ^ e + 1) + 1 ∧
        Sz ≤ k * ((chInput G).length + 1) ^ k ∧
        (RingCSP.ContSp.chSegM c1 cp x0).Runs (chInput G) t Sz (natWord G.chrom) := by
  obtain ⟨x0, hx0, c, hc, e', hbody⟩ := chBodySM_runs c1 hc1 cp
  refine ⟨x0, hx0, c, hc, e', 2 ^ e' + 13, fun G hG => ?_⟩
  unfold RingCSP.ContSp.chSegM
  set L := (chInput G).length with hL
  have hmL := length_le_input G
  have hP1 : 1 ≤ L + 1 := by omega
  have h2p : 1 ≤ 2 ^ e' := Nat.one_le_two_pow
  have hQ : 1 ≤ (L + 1) ^ (2 ^ e' + 13) := Nat.one_le_pow _ _ hP1
  by_cases hE : G.E = []
  · have hsel : chSel (chInput G) = .inl (natWord (min G.n 1)) := by
      rw [chSel_chInput]; simp [hE]
    have hr := Stepped.branch_runs_inl (M₂ := chLoopSM c1 cp x0) hsel
      (Stepped.ofFun_runs (id : List Bool → List Bool) (natWord (min G.n 1)))
    have hw := ChS2_size_natWord_le (min G.n 1) (min_le_right _ _)
    simp only [id, max_self] at hr
    refine ⟨1, 5, ?_, ?_, ?_⟩
    · exact Nat.le_add_left _ _
    · have h13 : 13 ≤ 2 ^ e' + 13 := by omega
      calc 5 ≤ 13 * 1 := by norm_num
        _ ≤ 13 * (L + 1) ^ (2 ^ e' + 13) := Nat.mul_le_mul_left _ hQ
        _ ≤ (2 ^ e' + 13) * (L + 1) ^ (2 ^ e' + 13) := Nat.mul_le_mul_right _ h13
    · rw [chrom_nil G hE]; exact hr.mono le_rfl (by omega)
  · have hE' : ∀ e ∈ G.E, e.1 ≠ e.2 := fun e he => (hG.1 e he).2.2
    obtain ⟨hok, hlen, hn⟩ := compact_ok G.E hE'
    set g := compact G.E with hg
    set m := G.E.length with hm
    have hsel : chSel (chInput G) = .inr g := by
      rw [chSel_chInput, hg]; simp [hE]
    set Sm := (g.2.length + 2) ^ e' with hSm
    set B := (bodyMax c m * (m + 2)) ^ e' with hB
    have hb : ∀ q, q ≤ g.1 → ∃ t : ℕ, t ≤ B ∧
        (chBodySM c1 cp x0).Runs (g, q) t Sm (colAns g q) := by
      intro q hq
      obtain ⟨t, Sz, ht, hSz, hr⟩ := hbody g q hok (by omega) hq
      have hle : (bodyLam c g.2.length q * (g.2.length + 2)) ^ e' ≤ B := by
        rw [hB, hlen]
        apply Nat.pow_le_pow_left
        apply Nat.mul_le_mul_right
        exact bodyLam_le_bodyMax c m q (by omega)
      exact ⟨t, ht.trans hle, hr.mono le_rfl hSz⟩
    choose! tq htq hrq using hb
    have hfr := Stepped.firstRange_runs (N := fun g : CG => g.1 + 1) (M := chBodySM c1 cp x0)
      (p := id) (a := g) tq (colAns g) Sm (fun y hy => hrq y (by simp at hy; omega))
    have hfind : ((List.range (g.1 + 1)).find? fun y => id (colAns g y)) =
        some (toGraph g).chrom := find_chrom g hok
    rw [hfind] at hfr
    have hloop := Stepped.mapOut_runs (f := fun o : Option ℕ => natWord (o.getD 0)) hfr
    have hr := Stepped.branch_runs_inr (M₁ := Stepped.ofFun (id : List Bool → List Bool)) hsel hloop
    have hch : (toGraph g).chrom = G.chrom := by
      unfold Graph.chrom
      congr 1
      ext q
      exact (colourable_compact G hG hE q).symm
    simp only [Option.getD_some, hch] at hr
    refine ⟨_, _, ?_, ?_, hr⟩
    · -- steps
      have hsum : (∑ y ∈ Finset.range (g.1 + 1), (tq y + 1)) ≤ (g.1 + 1) * (B + 1) := by
        calc (∑ y ∈ Finset.range (g.1 + 1), (tq y + 1))
            ≤ ∑ _y ∈ Finset.range (g.1 + 1), (B + 1) := by
              apply Finset.sum_le_sum
              intro y hy
              have := htq y (by simp at hy; omega)
              omega
          _ = (g.1 + 1) * (B + 1) := by simp
      have : (g.1 + 1) * (B + 1) ≤ (2 * m + 2) * (B + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      change (∑ y ∈ Finset.range (g.1 + 1), (tq y + 1)) ≤ _
      omega
    · -- space
      have hs1 := ChS2_size_nat (g.1 + 1)
      have hs0 := ChS2_size_nat g.1
      have hs2 := ChS2_size_edges g.1 g.2 fun e he => ⟨(hok e he).1.le, (hok e he).2.1.le⟩
      have hsg : size g = size g.1 + size g.2 := rfl
      rw [hlen] at hs2
      have hmL' : m ≤ L := hmL
      have hq : g.1 ≤ 2 * L := by omega
      have hA : m * (2 * g.1 + 3) ≤ L * (4 * L + 3) :=
        Nat.mul_le_mul hmL' (by omega)
      have hSmB : Sm ≤ 2 ^ e' * (L + 1) ^ e' := by
        rw [hSm, hlen, ← mul_pow]
        exact Nat.pow_le_pow_left (by omega) e'
      have hPe : (L + 1) ^ e' ≤ (L + 1) ^ (2 ^ e' + 13) :=
        Nat.pow_le_pow_right hP1 (by have := Nat.lt_two_pow_self (n := e'); omega)
      have hP2 : (L + 1) ^ 2 ≤ (L + 1) ^ (2 ^ e' + 13) :=
        Nat.pow_le_pow_right hP1 (by omega)
      have hB2 : L * (4 * L + 3) + 9 * L + 6 ≤ 13 * (L + 1) ^ 2 := by nlinarith
      have hT : size g + size (g.1 + 1) + (size (g.1 + 1) + 1 + Sm) + 1 + 1 ≤
          Sm + 13 * (L + 1) ^ 2 := by
        linarith [hs0, hs1, hs2, hsg, hA, hB2]
      have hfin : Sm + 13 * (L + 1) ^ 2 ≤ (2 ^ e' + 13) * (L + 1) ^ (2 ^ e' + 13) := by
        have h2 : 2 ^ e' * (L + 1) ^ e' ≤ 2 ^ e' * (L + 1) ^ (2 ^ e' + 13) :=
          Nat.mul_le_mul_left _ hPe
        rw [add_mul]
        omega
      exact hT.trans hfin
