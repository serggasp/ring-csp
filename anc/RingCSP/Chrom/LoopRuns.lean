module

public import RingCSP.Chrom.ChDefs
public import RingCSP.Chrom.Parse
public import RingCSP.Chrom.CompactWF
public import RingCSP.Chrom.CompactCol
public import RingCSP.Chrom.ChromFind

@[expose] public section

namespace RingCSP.Chrom

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSPSpecChrom RingCSP.Value RingCSP.Unif Groundwork

private theorem LoopRuns_size_nat (n : ℕ) : size n ≤ n + 1 := by
  change n.size + 1 ≤ n + 1
  have : n.size ≤ n := Nat.size_le.2 Nat.lt_two_pow_self
  omega

private theorem LoopRuns_size_edges (B : ℕ) (l : List (ℕ × ℕ))
    (hl : ∀ e ∈ l, e.1 ≤ B ∧ e.2 ≤ B) : size l ≤ l.length * (2 * B + 3) + 1 := by
  induction l with
  | nil => change ([] : List ℕ).sum + 1 ≤ _; simp
  | cons a t ih =>
    have ih' := ih fun e he => hl e (List.mem_cons_of_mem _ he)
    have ha := hl a List.mem_cons_self
    change ((a :: t).map fun x => size x + 1).sum + 1 ≤ _
    change (t.map fun x => size x + 1).sum + 1 ≤ _ at ih'
    rw [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := LoopRuns_size_nat a.1
    have h2 := LoopRuns_size_nat a.2
    change size a.1 + size a.2 + 1 + _ + 1 ≤ _
    nlinarith

private theorem LoopRuns_size_natWord_le (n : ℕ) (hn : n ≤ 1) : size (natWord n) ≤ 3 := by
  interval_cases n <;> decide

/-- **H17.** -/
theorem chM_runs (c1 cp x0 : ℕ) (c : ℝ) (e : ℕ)
    (hbody : ∀ (g : CG) (q : ℕ), CGOK g → g.1 ≤ 2 * g.2.length → q ≤ g.1 →
      ∃ t Sz : ℕ, t ≤ (bodyLam c g.2.length q * (g.2.length + 2)) ^ e ∧
        Sz ≤ (bodyLam c g.2.length q * (g.2.length + 2)) ^ e ∧
        (bodyM c1 cp x0).Runs (g, q) t Sz (colAns g q)) :
    ∃ k : ℕ, ∀ G : Graph, G.WellFormed → ∃ t Sz : ℕ,
      t ≤ (2 * G.E.length + 2) * ((bodyMax c G.E.length * (G.E.length + 2)) ^ e + 1) + 1 ∧
      Sz ≤ (bodyMax c G.E.length * (G.E.length + 2)) ^ e + k * ((chInput G).length + 1) ^ k ∧
      (chM c1 cp x0).Runs (chInput G) t Sz (natWord G.chrom) := by
  refine ⟨16, fun G hG => ?_⟩
  set L := (chInput G).length with hL
  have hmL := length_le_input G
  have hpowL : (L + 1) ^ 2 ≤ (L + 1) ^ 16 := Nat.pow_le_pow_right (by omega) (by norm_num)
  by_cases hE : G.E = []
  · -- no edges: one step of `ofFun id`
    have hsel : chSel (chInput G) = .inl (natWord (min G.n 1)) := by
      rw [chSel_chInput]; simp [hE]
    have hr := Stepped.branch_runs_inl (M₂ := loopM c1 cp x0) hsel
      (Stepped.ofFun_runs (id : List Bool → List Bool) (natWord (min G.n 1)))
    have hw := LoopRuns_size_natWord_le (min G.n 1) (min_le_right _ _)
    simp only [id, max_self] at hr
    refine ⟨1, 5, ?_, ?_, ?_⟩
    · omega
    · have : 1 ≤ (L + 1) ^ 16 := Nat.one_le_pow _ _ (by omega)
      omega
    · rw [chrom_nil G hE]; exact hr.mono le_rfl (by omega)
  · have hE' : ∀ e ∈ G.E, e.1 ≠ e.2 := fun e he => (hG.1 e he).2.2
    obtain ⟨hok, hlen, hn⟩ := compact_ok G.E hE'
    set g := compact G.E with hg
    set m := G.E.length with hm
    have hsel : chSel (chInput G) = .inr g := by
      rw [chSel_chInput, hg]; simp [hE]
    set B := (bodyMax c m * (m + 2)) ^ e with hB
    have hb : ∀ q, q ≤ g.1 → ∃ t Sz : ℕ, t ≤ B ∧
        (bodyM c1 cp x0).Runs (g, q) t B (colAns g q) := by
      intro q hq
      obtain ⟨t, Sz, ht, hSz, hr⟩ := hbody g q hok (by omega) hq
      have hle : (bodyLam c g.2.length q * (g.2.length + 2)) ^ e ≤ B := by
        rw [hB, hlen]
        apply Nat.pow_le_pow_left
        apply Nat.mul_le_mul_right
        exact bodyLam_le_bodyMax c m q (by omega)
      exact ⟨t, Sz, ht.trans hle, hr.mono le_rfl (hSz.trans hle)⟩
    choose! tq _ htq hrq using hb
    have hfr := Stepped.firstRange_runs (N := fun g : CG => g.1 + 1) (M := bodyM c1 cp x0)
      (p := id) (a := g) tq (colAns g) B (fun y hy => hrq y (by simp at hy; omega))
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
    · -- sizes
      have hs1 := LoopRuns_size_nat (g.1 + 1)
      have hs0 := LoopRuns_size_nat g.1
      have hs2 := LoopRuns_size_edges g.1 g.2 fun e he => ⟨(hok e he).1.le, (hok e he).2.1.le⟩
      have hsg : size g = size g.1 + size g.2 := rfl
      rw [hlen] at hs2
      have hq : g.1 ≤ 2 * L := by omega
      have hmL' : m ≤ L := hmL
      have key : size g + size (g.1 + 1) + (size (g.1 + 1) + 1 + B) + 1 + 1 ≤
          B + 16 * (L + 1) ^ 2 := by
        nlinarith
      change size g + size (g.1 + 1) + (size (g.1 + 1) + 1 + B) + 1 + 1 ≤ _
      nlinarith

end RingCSP.Chrom
