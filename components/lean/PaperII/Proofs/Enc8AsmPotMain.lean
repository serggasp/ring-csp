/-
Paper II, Appendix A, Part G, `enc:assembly` (potential pairs): the count of the pairs of
potential vertices joined by a walk of small total mass, `AssemblyPotM`, with `c_a = 52`.
-/
import PaperII.Proofs.Enc8AsmPotCount

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.multiGoal false

namespace PaperII.Batch8.G.Enc8AsmPot

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

/-- The starting vertices: potential vertices of mass less than `2^k`. -/
lemma card_start (hb : b ∈ extBranches (keyData x C) (params x)) (k : ℕ) :
    ((Vpot x C b).filter fun v => potMass v < 2 ^ k).card ≤
      (keyData x C).n + 2 * (keyData x C).r' +
        k * ((keyData x C).n * 2 ^ (17 * (params x).lam * 2 ^ k)) := by
  set n := (keyData x C).n
  set A0 := (range n).image fun v => ((0, v, 0, 0, 0, 0) : V6)
  set A1 := (range (2 * (keyData x C).r')).image fun p => ((1, p, 0, 0, 0, 0) : V6)
  set F := (range k).filter fun i => 4 ^ i < 2 ^ k
  set Hs := F.biUnion fun i => (range n).biUnion fun v =>
    (Vpot x C b).filter fun w => w.1 = 2 ∧ w.2.1 = i ∧ potTask x C w = v
  have hsub : ((Vpot x C b).filter fun v => potMass v < 2 ^ k) ⊆ A0 ∪ A1 ∪ Hs := by
    intro w hw
    obtain ⟨hwV, hm⟩ := mem_filter.1 hw
    have hwV' := hwV
    unfold Vpot at hwV'
    rcases mem_union.1 hwV' with h01 | h2
    · exact mem_union_left _ h01
    · have hw2 : w.1 = 2 := by
        simp only [mem_biUnion, mem_image] at h2
        obtain ⟨i, -, ρ, -, y, -, kz, -, rfl⟩ := h2
        rfl
      obtain ⟨y, z, hy, hz, -⟩ := vpot_hosted hwV hw2
      have hmass : potMass w = 4 ^ w.2.1 := by unfold potMass; rw [if_pos hw2]
      rw [hmass] at hm
      have hik : w.2.1 < k := by
        have : 2 ^ w.2.1 < 2 ^ k :=
          lt_of_le_of_lt (Nat.pow_le_pow_left (by norm_num) _) hm
        exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
      refine mem_union_right _ (mem_biUnion.2 ⟨w.2.1, mem_filter.2 ⟨mem_range.2 hik, hm⟩,
        mem_biUnion.2 ⟨w.2.2.2.2.2, mem_range.2 (hz ▸ z.2), mem_filter.2 ⟨hwV, hw2, rfl, ?_⟩⟩⟩)
      exact potTask_hosted hw2
  have hA0 : A0.card ≤ n := card_image_le.trans (by rw [card_range])
  have hA1 : A1.card ≤ 2 * (keyData x C).r' := card_image_le.trans (by rw [card_range])
  have hHs : Hs.card ≤ k * (n * 2 ^ (17 * (params x).lam * 2 ^ k)) := by
    refine card_biUnion_le.trans ?_
    have hF : F.card ≤ k := (card_filter_le _ _).trans (by rw [card_range])
    calc ∑ i ∈ F, ((range n).biUnion fun v =>
          (Vpot x C b).filter fun w => w.1 = 2 ∧ w.2.1 = i ∧ potTask x C w = v).card
        ≤ ∑ i ∈ F, (n * 2 ^ (17 * (params x).lam * 2 ^ k)) := by
          refine sum_le_sum fun i hi => card_biUnion_le.trans ?_
          have h4 : 4 ^ i ≤ 2 ^ k := (mem_filter.1 hi).2.le
          have hN : Ni x i ≤ 2 ^ (17 * (params x).lam * 2 ^ k) := by
            have h1 := Ni_num (x := x) i
            have h2 : Ni x i ≤ (2 * Ni x i + 1) * 2 ^ (i + 3) :=
              (by omega : Ni x i ≤ 2 * Ni x i + 1).trans (Nat.le_mul_of_pos_right _ (by positivity))
            exact h2.trans (h1.trans (Nat.pow_le_pow_right (by norm_num)
              (Nat.mul_le_mul_left _ h4)))
          calc ∑ v ∈ range n, ((Vpot x C b).filter fun w =>
                w.1 = 2 ∧ w.2.1 = i ∧ potTask x C w = v).card
              ≤ ∑ v ∈ range n, 2 ^ (17 * (params x).lam * 2 ^ k) :=
                sum_le_sum fun v _ => (card_Htask hb v i).trans hN
            _ = _ := by rw [sum_const, card_range, smul_eq_mul]
      _ = F.card * (n * 2 ^ (17 * (params x).lam * 2 ^ k)) := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ hF
  calc _ ≤ (A0 ∪ A1 ∪ Hs).card := card_le_card hsub
    _ ≤ (A0 ∪ A1).card + Hs.card := card_union_le _ _
    _ ≤ A0.card + A1.card + Hs.card := Nat.add_le_add_right (card_union_le _ _) _
    _ ≤ _ := by omega

/-- The final arithmetic. -/
lemma final_arith (n r' k l : ℕ) (hl : 1 ≤ l) :
    (n + 2 * r' + k * (n * 2 ^ (17 * l * 2 ^ k))) * (2 ^ (17 * l)) ^ (2 ^ (k + 1)) ≤
      (n + 2 * r') * 2 ^ (52 * 2 ^ k * l) := by
  set Q := l * 2 ^ k
  have hk : k + 1 ≤ 2 ^ Q := by
    have h1 : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    exact h1.trans (Nat.pow_le_pow_right (by norm_num)
      ((Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_left _ (by omega))))
  have hY : 2 ^ (17 * l * 2 ^ k) = 2 ^ (17 * Q) := by congr 1; ring
  have hX : (2 ^ (17 * l)) ^ (2 ^ (k + 1)) = 2 ^ (34 * Q) := by
    rw [← pow_mul]; congr 1; rw [pow_succ]; ring
  have hE : 2 ^ (52 * 2 ^ k * l) = 2 ^ Q * 2 ^ (17 * Q) * 2 ^ (34 * Q) := by
    rw [← pow_add, ← pow_add]; congr 1; ring
  rw [hY, hX, hE]
  set a := n + 2 * r'
  have h1 : n + 2 * r' + k * (n * 2 ^ (17 * Q)) ≤ a * ((k + 1) * 2 ^ (17 * Q)) := by
    have hp : 1 ≤ 2 ^ (17 * Q) := Nat.one_le_two_pow
    have hn : n ≤ a := by omega
    have : k * (n * 2 ^ (17 * Q)) ≤ k * (a * 2 ^ (17 * Q)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hn)
    have e : a * ((k + 1) * 2 ^ (17 * Q)) = k * (a * 2 ^ (17 * Q)) + a * 2 ^ (17 * Q) := by ring
    rw [e]
    have : a ≤ a * 2 ^ (17 * Q) := Nat.le_mul_of_pos_right _ hp
    omega
  calc _ ≤ a * ((k + 1) * 2 ^ (17 * Q)) * 2 ^ (34 * Q) := Nat.mul_le_mul_right _ h1
    _ ≤ a * (2 ^ Q * 2 ^ (17 * Q)) * 2 ^ (34 * Q) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hk))
    _ = _ := by ring

/-- **enc:assembly** (potential pairs). -/
theorem assemblyPotM : AssemblyPotM := by
  intro B C hB hC
  refine ⟨52, fun x hx hNF b hb k => ?_⟩
  set G := potGraph x C b
  set M := 2 ^ (k + 1) - 1
  set X := 2 ^ (17 * (params x).lam)
  have hl := lam_pos' x
  have hX4 : 4 ≤ X := by
    have : 2 ^ 2 ≤ 2 ^ (17 * (params x).lam) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have hEr := Er_bound G potMass potMass_pos (Nb b) (fun u w h => adj_mem h) X hX4
    (fun u D => wsum hb u D)
  set S := (Vpot x C b).filter fun v => potMass v < 2 ^ k
  set T := S.biUnion fun v => ((hEr M v).1.toFinset).image fun p => (v, p)
  have hsubT : potPairs x C b k ⊆ (T : Set _) := by
    rintro ⟨v, p⟩ ⟨hv, hp, hm, w, hw⟩
    simp only [T, coe_biUnion, Set.mem_iUnion, mem_coe, mem_image, Set.Finite.mem_toFinset]
    refine ⟨v, mem_filter.2 ⟨hv, hm⟩, p, ⟨w, ?_⟩, rfl⟩
    show (w.support.map potMass).sum ≤ M
    omega
  have hsubV : potPairs x C b k ⊆ ((Vpot x C b ×ˢ Vpot x C b : Finset _) : Set _) := by
    rintro ⟨v, p⟩ ⟨hv, hp, -⟩
    simp only [coe_product, Set.mem_prod, mem_coe]
    exact ⟨hv, hp⟩
  refine ⟨Set.Finite.subset (finite_toSet _) hsubV, ?_⟩
  have hT : T.card ≤ S.card * X ^ (2 ^ (k + 1)) := by
    refine card_biUnion_le.trans ?_
    calc ∑ v ∈ S, (((hEr M v).1.toFinset).image fun p => (v, p)).card
        ≤ ∑ v ∈ S, X ^ (2 ^ (k + 1)) := by
          refine sum_le_sum fun v _ => card_image_le.trans ?_
          rw [← Set.ncard_eq_toFinset_card _ (hEr M v).1]
          exact (hEr M v).2.trans (Nat.pow_le_pow_right (by omega)
            ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
      _ = _ := by rw [sum_const, smul_eq_mul]
  calc (potPairs x C b k).ncard ≤ (T : Set _).ncard := Set.ncard_le_ncard hsubT (finite_toSet _)
    _ = T.card := Set.ncard_coe_finset _
    _ ≤ S.card * X ^ (2 ^ (k + 1)) := hT
    _ ≤ ((keyData x C).n + 2 * (keyData x C).r' +
        k * ((keyData x C).n * 2 ^ (17 * (params x).lam * 2 ^ k))) * X ^ (2 ^ (k + 1)) :=
        Nat.mul_le_mul_right _ (card_start hb k)
    _ ≤ _ := final_arith _ _ _ _ hl

end

end PaperII.Batch8.G.Enc8AsmPot
