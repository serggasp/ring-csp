module

public import RingCSP.Prog.RunO
public import RingCSP.Prog.TruncCoef
public import RingCSP.SLP

@[expose] public section

namespace RingCSP.Prog.Bit

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSP.Prog

private theorem compileRun_pos_lt (s D : ℕ) (a : Exps s D) :
    (eix s D a : ℕ) * sb s D + 2 * KK s D < bl s D := by
  have hx := (eix s D a).isLt
  have h1 : ((eix s D a : ℕ) + 1) * sb s D ≤ KK s D * sb s D := Nat.mul_le_mul_right _ hx
  rw [Nat.succ_mul] at h1
  have : sb s D = 2 * KK s D + 1 := rfl
  simp only [bl]
  omega

private theorem compileRun_loc_lt (s D k i : ℕ) (a : Exps s D) :
    loc s D k i a < 1 + k * bl s D := by
  unfold loc
  split_ifs with hi
  · have h1 := compileRun_pos_lt s D a
    have h2 : (i + 1) * bl s D ≤ k * bl s D := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at h2
    omega
  · omega

/-- One sub-block computes the right coefficient. -/
private theorem compileRun_sub {S : Shape} {s N D : ℕ} (g : Fns S (TruncRing s N D))
    (h : CoefIdx S s D → ZMod (2 ^ N)) (hh : ∀ c y e, h ⟨c, y, e⟩ = tcoef (g c y) e)
    (k : ℕ) (ins : Instr S) (src : List (TruncRing s N D)) (regs : List (ZMod (2 ^ N))) (n : ℕ)
    (e : Exps s D) (hn : regs.length = n) (hloc : ∀ i a, loc s D k i a < n)
    (hread : ∀ i a, regs.getD (loc s D k i a) 0 = tcoef (src.getD i 0) a) :
    ((subBlock k ins n e).foldl (oStep h) regs).getD (n + 2 * KK s D) 0 =
      tcoef (RingCSP.SLP.step g src ins) e := by
  cases ins with
  | mul i j =>
    rw [(subBlock_mul_run h k i j n e regs hn (fun a => ⟨hloc i a, hloc j a⟩)).2,
      RingCSP.SLP.step, tcoef_mul]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [hread, hread]
  | _ =>
    rw [subBlock_other_run h k _ (by intros; simp) n e regs]
    have hr : ∀ m, m < n →
        (regs ++ List.replicate (2 * KK s D) (0 : ZMod (2 ^ N))).getD m 0 = regs.getD m 0 := by
      intro m hm; rw [List.getD_append _ _ _ _ (by omega)]
    rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_append, List.length_replicate, hn, Nat.sub_self, List.getD_cons_zero]
    simp only [single, RingCSP.SLP.step, oVal]
    first
    | rw [tcoef_zero]
    | (split_ifs <;> simp_all [tcoef_one])
    | rw [hr _ (hloc _ _), hread, tcoef_neg]
    | rw [hr _ (hloc _ _), hr _ (hloc _ _), hread, hread, tcoef_add]
    | rw [hh]

private theorem compileRun_block {S : Shape} {s N D : ℕ} (g : Fns S (TruncRing s N D))
    (h : CoefIdx S s D → ZMod (2 ^ N)) (hh : ∀ c y e, h ⟨c, y, e⟩ = tcoef (g c y) e)
    (k : ℕ) (ins : Instr S) (src : List (TruncRing s N D)) (regs : List (ZMod (2 ^ N)))
    (hlen : regs.length = 1 + k * bl s D)
    (hread : ∀ i a, regs.getD (loc s D k i a) 0 = tcoef (src.getD i 0) a) :
    ∀ u ≤ KK s D,
      ((((List.finRange (KK s D)).take u).flatMap (fun (t : Fin (KK s D)) =>
        subBlock k ins (1 + k * bl s D + (t : ℕ) * sb s D) ((eix s D).symm t))).foldl
          (oStep h) regs).length = 1 + k * bl s D + u * sb s D ∧
      ∀ t : Fin (KK s D), (t : ℕ) < u →
        ((((List.finRange (KK s D)).take u).flatMap (fun (t : Fin (KK s D)) =>
        subBlock k ins (1 + k * bl s D + (t : ℕ) * sb s D) ((eix s D).symm t))).foldl
          (oStep h) regs).getD (1 + k * bl s D + (t : ℕ) * sb s D + 2 * KK s D) 0 =
        tcoef (RingCSP.SLP.step g src ins) ((eix s D).symm t) := by
  intro u
  induction u with
  | zero => intro _; simp [hlen]
  | succ u ih =>
    intro hu
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have htake : (List.finRange (KK s D)).take (u + 1) =
        (List.finRange (KK s D)).take u ++ [⟨u, by omega⟩] := by
      rw [List.take_add_one]
      congr 1
      rw [List.getElem?_eq_getElem (by rw [List.length_finRange]; omega)]
      simp
    rw [htake, List.flatMap_append, List.foldl_append, List.flatMap_singleton]
    set R := (((List.finRange (KK s D)).take u).flatMap (fun (t : Fin (KK s D)) =>
        subBlock k ins (1 + k * bl s D + (t : ℕ) * sb s D) ((eix s D).symm t))).foldl
          (oStep h) regs with hR
    refine ⟨?_, ?_⟩
    · rw [length_foldl_oStep, length_subBlock, ih1, Nat.succ_mul]; omega
    · intro t ht
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | ht
      · rw [getD_foldl_oStep]
        · exact ih2 t ht
        · have : sb s D = 2 * KK s D + 1 := rfl
          have h2 : ((t : ℕ) + 1) * sb s D ≤ u * sb s D := Nat.mul_le_mul_right _ ht
          rw [Nat.succ_mul] at h2
          omega
      · obtain ⟨t, htK⟩ := t
        simp only at ht
        subst ht
        refine compileRun_sub g h hh k ins src R _ _ ih1 ?_ ?_
        · intro i a; have := compileRun_loc_lt s D k i a; omega
        · intro i a
          rw [getD_foldl_oStep _ _ _ (by rw [hlen]; exact compileRun_loc_lt s D k i a)]
          exact hread i a

private theorem compileRun_aux {S : Shape} {s N D : ℕ} (g : Fns S (TruncRing s N D))
    (h : CoefIdx S s D → ZMod (2 ^ N)) (hh : ∀ c y e, h ⟨c, y, e⟩ = tcoef (g c y) e)
    (P : List (Instr S)) :
    ∀ (k : ℕ) (regs : List (ZMod (2 ^ N))) (src : List (TruncRing s N D)),
      regs.length = 1 + k * bl s D → src.length = k → regs.getD 0 0 = 0 →
      (∀ i < k, ∀ e, regs.getD (loc s D k i e) 0 = tcoef (src.getD i 0) e) →
      ((compAux s D k P).foldl (oStep h) regs).length = 1 + (k + P.length) * bl s D ∧
      ∀ i < k + P.length, ∀ e, ((compAux s D k P).foldl (oStep h) regs).getD
        (loc s D (k + P.length) i e) 0 = tcoef ((RingCSP.SLP.runFrom g src P).getD i 0) e := by
  induction P with
  | nil => intro k regs src h1 _ _ h4; simpa [compAux] using ⟨h1, h4⟩
  | cons ins P ih =>
    intro k regs src h1 h2 h3 h4
    have hread : ∀ i a, regs.getD (loc s D k i a) 0 = tcoef (src.getD i 0) a := by
      intro i a
      by_cases hi : i < k
      · exact h4 i hi a
      · have : loc s D k i a = 0 := by simp [loc, hi]
        rw [this, h3, List.getD_eq_default _ _ (by omega), tcoef_zero]
    obtain ⟨b1, b2⟩ := compileRun_block g h hh k ins src regs h1 hread (KK s D) le_rfl
    rw [List.take_of_length_le (by simp)] at b1 b2
    simp only [compAux, List.foldl_append, RingCSP.SLP.runFrom_cons, List.length_cons]
    rw [show k + (P.length + 1) = k + 1 + P.length by omega]
    refine ih (k + 1) _ _ ?_ ?_ ?_ ?_
    · simp only [block]; rw [b1, Nat.succ_mul]; simp only [bl]; ring
    · simp [h2]
    · simp only [block]
      rw [getD_foldl_oStep _ _ _ (by omega), h3]
    · intro i hi e
      simp only [block]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · have hl : loc s D (k + 1) i e = loc s D k i e := by simp [loc, hi, show i < k + 1 by omega]
        rw [hl, getD_foldl_oStep _ _ _ (by rw [h1]; exact compileRun_loc_lt s D k i e),
          List.getD_append _ _ _ _ (by omega), h4 i hi e]
      · rw [hi]
        have hl : loc s D (k + 1) k e =
            1 + k * bl s D + (eix s D e : ℕ) * sb s D + 2 * KK s D := by simp [loc]
        rw [hl, b2 _ (eix s D e).isLt, List.getD_append_right _ _ _ _ (by omega)]
        simp [h2]

theorem compile_run {S : Shape} {s N D : ℕ} (g : Fns S (TruncRing s N D)) (P : List (Instr S))
    (h : CoefIdx S s D → ZMod (2 ^ N)) (hh : ∀ c y e, h ⟨c, y, e⟩ = tcoef (g c y) e) :
    ∀ i < P.length, ∀ e : Exps s D,
      (runO (ZMod (2 ^ N)) h (compile s D P)).getD (loc s D P.length i e) 0 =
        tcoef ((runSLP S (TruncRing s N D) g P).getD i 0) e := by
  intro i hi e
  have := (compileRun_aux g h hh P 0 [0] [] (by simp) rfl rfl (by simp)).2 i (by omega) e
  rw [Nat.zero_add] at this
  rw [runO_eq_foldl, compile, List.foldl_cons]
  exact this

end RingCSP.Prog.Bit
