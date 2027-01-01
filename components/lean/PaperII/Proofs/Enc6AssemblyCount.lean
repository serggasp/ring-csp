/-
`enc:assembly-fixed` (Paper II, Appendix A), bound (b): the numbers `cnt_k` of pointers with
`k`: `Σ_k cnt_k ≤ |V|` and `Σ_k 2^k cnt_k ≤ 4^{ℓ_0} 𝔡 m(V)`.
Does not depend on `TandonHyp`.
-/
import PaperII.Proofs.Enc6AssemblyBounds

namespace PaperII.Batch6.AsmCount

open PaperII.Batch6 Expo Asm CentroidsProof ExpoBase AsmTree AsmKept AsmCanon AsmConds AsmForward
  AsmBounds

open Classical

variable {n : ℕ} {F : Frame n} {T : SimpleGraph (Fin n)} {ℓ0 Be : ℕ}

/-- (b), first part (for any assembly data). -/
lemma part_b1 (A : AsmData n) (K : ℕ) :
    ∑ k ∈ Finset.range K, (Finset.univ.filter fun v => ∃ p, A.ptr v = some (p, k)).card ≤ n := by
  rw [← Finset.card_biUnion]
  · exact (Finset.card_le_univ _).trans (by simp)
  · intro k _ k' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv hv'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv hv'
    obtain ⟨p, hp⟩ := hv; obtain ⟨p', hp'⟩ := hv'
    rw [hp] at hp'; simp only [Option.some.injEq, Prod.mk.injEq] at hp'
    exact hne hp'.2

section
variable (hh : H0 F T) (h0 : 1 ≤ ℓ0)
include hh h0

omit h0 in
lemma act_info {p : Fin n} (hp : (canon F T ℓ0 Be).act p = true) :
    ∃ d, DecNode F T (pieceOf F T Be p) ((canon F T ℓ0 Be).S p) d ∧ ℓ0 ∣ d ∧
      dep F T ℓ0 Be p = d ∧ d / ℓ0 < dd ℓ0 Be ∧ IsSubtree T ((canon F T ℓ0 Be).S p) := by
  obtain ⟨Y, hY⟩ := canon_act_iff.mp hp
  obtain ⟨hK, -⟩ := (hosted_some hh).mp hY
  obtain ⟨d, hd, h2, hdv⟩ := hK
  have hd' : DecNode F T (pieceOf F T Be p) ((canon F T ℓ0 Be).S p) d := by
    rw [canon_S_of_some hY]; exact hd
  refine ⟨d, hd', hdv, dep_spec hh hd', (part_a2 hh (pieceOf_spec hh Be p).1 hd h2).2, ?_⟩
  rw [canon_S_of_some hY]; exact dec_subtree (Q_sub hh p) hd

/-- The kept internal nodes, by their hosts, have total mass at most `𝔡 m(V)`. -/
lemma act_mass :
    ∑ p ∈ Finset.univ.filter (fun p => (canon F T ℓ0 Be).act p = true),
      F.massOf ((canon F T ℓ0 Be).S p) ≤ dd ℓ0 Be * F.massOf Finset.univ := by
  set Act := Finset.univ.filter (fun p => (canon F T ℓ0 Be).act p = true)
  have hmaps : ∀ p ∈ Act, dep F T ℓ0 Be p / ℓ0 ∈ Finset.range (dd ℓ0 Be) := by
    intro p hp
    obtain ⟨d, -, -, hdep, hlt, -⟩ := act_info hh (Finset.mem_filter.mp hp).2
    rw [Finset.mem_range, hdep]; exact hlt
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc _ ≤ ∑ _j ∈ Finset.range (dd ℓ0 Be), F.massOf Finset.univ := by
        apply Finset.sum_le_sum
        intro j _
        set Fj := Act.filter fun p => dep F T ℓ0 Be p / ℓ0 = j
        have hdisj : (Fj : Set (Fin n)).PairwiseDisjoint (canon F T ℓ0 Be).S := by
          intro p hp p' hp' hne
          simp only [Fj, Act, Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
            Set.mem_setOf_eq] at hp hp'
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx hx'
          obtain ⟨d, hd, hdv, hdep, -, -⟩ := act_info hh hp.1
          obtain ⟨d', hd', hdv', hdep', -, -⟩ := act_info hh hp'.1
          have hq : pieceOf F T Be p = pieceOf F T Be x :=
            (pieceOf_eq hh (pieceOf_spec hh Be p).1 (S_sub_Q hh p hx)).symm
          have hq' : pieceOf F T Be p' = pieceOf F T Be x :=
            (pieceOf_eq hh (pieceOf_spec hh Be p').1 (S_sub_Q hh p' hx')).symm
          rw [hq] at hd; rw [hq'] at hd'
          obtain ⟨m, rfl⟩ := hdv; obtain ⟨m', rfl⟩ := hdv'
          have hl := hp.2; have hl' := hp'.2
          rw [hdep, Nat.mul_div_cancel_left _ (by omega)] at hl
          rw [hdep', Nat.mul_div_cancel_left _ (by omega)] at hl'
          rw [hl, ← hl'] at hd
          exact hne (S_inj hh (dec_same_depth hh hd hd' ⟨x, Finset.mem_inter.mpr ⟨hx, hx'⟩⟩))
        calc ∑ p ∈ Fj, F.massOf ((canon F T ℓ0 Be).S p)
            = F.massOf (Fj.biUnion (canon F T ℓ0 Be).S) := by
              unfold Frame.massOf; rw [Finset.sum_biUnion hdisj]
          _ ≤ F.massOf Finset.univ := massOf_mono F (Finset.subset_univ _)
    _ = dd ℓ0 Be * F.massOf Finset.univ := by simp

/-- (b), second part. -/
lemma part_b2 (hdeg : ∀ v, (Finset.univ.filter (T.Adj v)).card ≤ 3) :
    ∑ k ∈ Finset.range (Be + 1), 2 ^ k *
        (Finset.univ.filter fun v => ∃ p, (canon F T ℓ0 Be).ptr v = some (p, k)).card ≤
      4 ^ ℓ0 * dd ℓ0 Be * F.massOf Finset.univ := by
  set A := canon F T ℓ0 Be with hA
  set Ck : ℕ → Finset (Fin n) := fun k => Finset.univ.filter fun v => ∃ p, A.ptr v = some (p, k)
  set N := Finset.univ.filter fun v => ¬ ∃ P, IsHost F T Be P v
  set g : Fin n → ℕ := fun v => F.massOf (parentOf F T ℓ0 Be v)
  set tgt : Fin n → Fin n := fun v => lcOr F T (parentOf F T ℓ0 Be v) v
  set Act := Finset.univ.filter (fun p => A.act p = true)
  have hptr : ∀ v p k, A.ptr v = some (p, k) → (¬ ∃ P, IsHost F T Be P v) ∧ p = tgt v ∧
      k = Nat.log 2 (g v) := by
    intro v p k h
    by_cases hv : ∃ P, IsHost F T Be P v
    · rw [hA, ptr_host hv] at h; cases h
    · rw [hA, ptr_nonhost hv] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨hv, h.1.symm, h.2.symm⟩
  -- step 1
  have s1 : ∑ k ∈ Finset.range (Be + 1), 2 ^ k * (Ck k).card ≤ ∑ v ∈ N, g v := by
    calc _ ≤ ∑ k ∈ Finset.range (Be + 1), ∑ v ∈ Ck k, g v := by
          apply Finset.sum_le_sum
          intro k _
          rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
          apply Finset.sum_le_sum
          intro v hv
          simp only [Ck, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          obtain ⟨p, hp⟩ := hv
          obtain ⟨hvn, -, rfl⟩ := hptr v p k hp
          have := (parent_mass hh hvn (ℓ0 := ℓ0) (Be := Be)).1
          exact Nat.pow_log_le_self 2 (by simp only [g]; omega)
      _ = ∑ v ∈ (Finset.range (Be + 1)).biUnion Ck, g v := by
          rw [Finset.sum_biUnion]
          intro k _ k' _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro v hv hv'
          simp only [Ck, Finset.mem_filter, Finset.mem_univ, true_and] at hv hv'
          obtain ⟨p, hp⟩ := hv; obtain ⟨p', hp'⟩ := hv'
          rw [hp] at hp'; simp only [Option.some.injEq, Prod.mk.injEq] at hp'
          exact hne hp'.2
      _ ≤ ∑ v ∈ N, g v := by
          apply Finset.sum_le_sum_of_subset
          intro v hv
          simp only [Ck, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          obtain ⟨k, -, p, hp⟩ := hv
          simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (hptr v p k hp).1
  -- step 2
  have hmaps : ∀ v ∈ N, tgt v ∈ Act := by
    intro v hv
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [Act, Finset.mem_filter, Finset.mem_univ, true_and]
    exact canon_act_iff.mpr ⟨_, hosted_parent hh hv⟩
  have hgS : ∀ v ∈ N, g v = F.massOf (A.S (tgt v)) := by
    intro v hv
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [g, tgt]; rw [hA, canon_S_of_some (hosted_parent hh hv)]
  have hfib : ∀ p ∈ Act, (N.filter fun v => tgt v = p).card ≤ 4 ^ ℓ0 := by
    intro p hp
    obtain ⟨-, -, -, -, -, hps⟩ := act_info hh (Finset.mem_filter.mp hp).2
    set Fp := N.filter fun v => tgt v = p
    have hinj : Set.InjOn A.S Fp := fun a _ b _ he => S_inj hh he
    rw [← Finset.card_image_of_injOn hinj, ← Set.ncard_coe_finset]
    refine le_trans (Set.ncard_le_ncard ?_) (fr_card (F := F) hdeg hps ℓ0)
    intro Y hY
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hY
    obtain ⟨v, hv, rfl⟩ := hY
    simp only [Fp, N, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have := S_mem_fr hh h0 hv.1 (ℓ0 := ℓ0) (Be := Be)
    have hS := canon_S_of_some (hosted_parent hh hv.1 (ℓ0 := ℓ0) (Be := Be))
    rw [← hS] at this
    rw [hA, ← hv.2]; exact this
  calc _ ≤ ∑ v ∈ N, g v := s1
    _ = ∑ p ∈ Act, ∑ v ∈ N.filter (fun v => tgt v = p), g v :=
        (Finset.sum_fiberwise_of_maps_to hmaps g).symm
    _ ≤ ∑ p ∈ Act, 4 ^ ℓ0 * F.massOf (A.S p) := by
        apply Finset.sum_le_sum
        intro p hp
        calc ∑ v ∈ N.filter (fun v => tgt v = p), g v
            = ∑ _v ∈ N.filter (fun v => tgt v = p), F.massOf (A.S p) := by
              apply Finset.sum_congr rfl
              intro v hv
              rw [Finset.mem_filter] at hv
              rw [hgS v hv.1, hv.2]
          _ = (N.filter fun v => tgt v = p).card * F.massOf (A.S p) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 4 ^ ℓ0 * F.massOf (A.S p) := Nat.mul_le_mul_right _ (hfib p hp)
    _ = 4 ^ ℓ0 * ∑ p ∈ Act, F.massOf (A.S p) := by rw [Finset.mul_sum]
    _ ≤ 4 ^ ℓ0 * (dd ℓ0 Be * F.massOf Finset.univ) := Nat.mul_le_mul_left _ (act_mass hh h0)
    _ = 4 ^ ℓ0 * dd ℓ0 Be * F.massOf Finset.univ := by ring

end

end PaperII.Batch6.AsmCount
