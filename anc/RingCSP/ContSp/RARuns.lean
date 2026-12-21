module

public import RingCSP.ContSp.RAValue
public import RingCSP.ContSp.EngSegRuns

@[expose] public section

namespace RingCSP.ContSp

open RingCSPSpec RingCSPSpecUniform RingCSP.Cont RingCSP.Front RingCSP.Main RingCSP.Unif Groundwork
open Algolean.Problems.SAT

private theorem RAS2_size_list {α : Type} [HasSize α] (l : List α) (B : ℕ)
    (h : ∀ x ∈ l, size x ≤ B) : size l ≤ l.length * (B + 1) + 1 := by
  rw [size_list]
  have := List.sum_le_length_nsmul (l.map fun x => size x + 1) (B + 1) (by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    have := h x hx; omega)
  rw [List.length_map, smul_eq_mul] at this
  omega

private theorem RAS2_size_nat (x : ℕ) : size x ≤ x + 1 := by
  have : x.size ≤ x := Nat.size_le.2 x.lt_two_pow_self
  simp only [size_nat]; omega

private theorem RAS2_sum_sub {α : Type} (f : α → ℕ) {l l' : List α} (h : List.Sublist l l') :
    (l.map f).sum ≤ (l'.map f).sum := by
  induction h with
  | slnil => simp
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega

private theorem RAS2_clause_le (cl : Clause Variable) :
    (cl.map Literal.name).length ≤ (certificateEncoding.encode cl ++ [(.inr 4 : CodeSymbol)]).length := by
  rw [certificateEncoding_encode_eq_flatMap]
  induction cl with
  | nil => simp
  | cons l rest ih =>
    cases l <;> simp only [List.map_cons, List.flatMap_cons, literalPrefix, List.length_append,
      List.length_cons, List.length_map, List.length_nil, List.cons_append,
      List.nil_append, List.append_assoc] at ih ⊢ <;> omega

private theorem RAS2_names_le (F : RingCSPSpec.Formula) :
    (F.flatMap fun cl => cl.map Literal.name).length ≤ (formulaPrefix F).length := by
  induction F with
  | nil => simp [formulaPrefix]
  | cons cl rest ih =>
    have hc := RAS2_clause_le cl
    have hp : formulaPrefix (cl :: rest) =
        (certificateEncoding.encode cl ++ [(.inr 4 : CodeSymbol)]) ++ formulaPrefix rest := by
      simp [formulaPrefix]
    rw [List.flatMap_cons, hp]
    simp only [List.length_append] at hc ⊢
    omega

/-- `encLen F = |formulaPrefix F| + 1`. -/
private theorem RAS2_encLen_eq (F : RingCSPSpec.Formula) : encLen F = (formulaPrefix F).length + 1 := by
  unfold encLen
  rw [encoding_encode_eq_formulaPrefix, List.length_append]
  simp only [List.length_singleton]

private theorem RAS2_encLen_pos (F : RingCSPSpec.Formula) : 2 ≤ encLen F + 1 := by
  rw [RAS2_encLen_eq]; omega

/-- The total number of literals of the renamed formula is at most `encLen F`. -/
private theorem RAS2_lit_le (F : RingCSPSpec.Formula) : ((ren F).map List.length).sum ≤ encLen F := by
  have h1 : ((ren F).map List.length).sum ≤
      (((F.map fun cl => cl.map (renLit (occ F))).map List.length)).sum := by
    unfold ren
    exact RAS2_sum_sub (fun l : List (ℕ × Bool) => l.length)
      (List.dedup_sublist (F.map fun cl => cl.map (renLit (occ F))))
  have h2 : (((F.map fun cl => cl.map (renLit (occ F))).map List.length)).sum =
      (F.flatMap fun cl => cl.map Literal.name).length := by
    simp [List.length_flatMap, List.map_map, Function.comp_def]
  have h3 := RAS2_names_le F
  rw [RAS2_encLen_eq]
  omega

private theorem RAS2_raDat_len (R : RCNF) :
    (raDat R).length = R.length + (R.map List.length).sum := by
  induction R with
  | nil => simp [raDat]
  | cons cl R ih =>
    simp only [raDat, List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      List.length_map, List.sum_cons] at ih ⊢
    omega

/-- The data entries are at most `2 N` when all clauses have length and variables below `N`. -/
private theorem RAS2_raDat_mem (R : RCNF) (N : ℕ) (hl : ∀ cl ∈ R, cl.length ≤ N)
    (hW : ∀ cl ∈ R, ∀ l ∈ cl, l.1 < N) : ∀ x ∈ raDat R, x ≤ 2 * N := by
  intro x hx
  unfold raDat at hx
  obtain ⟨L, hL, hx⟩ := List.mem_flatten.1 hx
  obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hL
  rcases List.mem_cons.1 hx with rfl | hx
  · have := hl cl hcl; omega
  · obtain ⟨l, hlm, rfl⟩ := List.mem_map.1 hx
    have := hW cl hcl l hlm
    unfold litCode
    split <;> omega

private theorem RAS2_engLam_pos (c : ℝ) (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) :
    1 ≤ engLam c ev b := by
  unfold engLam
  split
  · exact le_rfl
  · exact Nat.ceil_pos.2 (by unfold TsqU; positivity)

/-- The size of the engine instance is at most `(encLen F + 1)^27`. -/
private theorem RAS2_size (F : RingCSPSpec.Formula) : size (raBF F) + 1 ≤ (encLen F + 1) ^ 27 := by
  have hM2 := RAS2_encLen_pos F
  have hn : nVars F ≤ encLen F := nVars_le_encLen F
  have hL : ((ren F).map List.length).sum ≤ encLen F := RAS2_lit_le F
  have hR : (ren F).length ≤ encLen F := length_ren_le_encLen F
  have hW : ∀ cl ∈ ren F, ∀ l ∈ cl, l.1 < nVars F := fun cl h l hl => ren_WF F cl h l hl
  have hcl : ∀ cl ∈ ren F, cl.length ≤ encLen F := by
    intro cl h
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) h)
    omega
  have hW' : ∀ cl ∈ ren F, ∀ l ∈ cl, l.1 < encLen F := fun cl h l hl => by
    have := hW cl h l hl; omega
  -- the data list
  have hA0 : size (raDat (ren F)) ≤ (raDat (ren F)).length * (2 * encLen F + 1 + 1) + 1 :=
    RAS2_size_list _ _ (fun x hx => le_trans (RAS2_size_nat x)
      (by have := RAS2_raDat_mem (ren F) (encLen F) hcl hW' x hx; omega))
  have hlenA : (raDat (ren F)).length ≤ 2 * encLen F := by
    rw [RAS2_raDat_len]; omega
  have hA : size (raDat (ren F)) ≤ 2 * encLen F * (2 * encLen F + 1 + 1) + 1 := by
    have := Nat.mul_le_mul_right (2 * encLen F + 1 + 1) hlenA
    omega
  -- the unary variable list
  have hB0 := RAS2_size_list ((List.replicate (nVars F) ()).map fun _ => (2 : ℕ)) 3
    (fun x hx => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hx
      exact RAS2_size_nat 2)
  rw [List.length_map, List.length_replicate] at hB0
  have hB : size ((List.replicate (nVars F) ()).map fun _ => (2 : ℕ)) ≤ 4 * encLen F + 1 := by
    omega
  -- the scopes
  have hinner : ∀ cl ∈ ren F, size (raScope cl) ≤ encLen F * (encLen F + 2) + 1 := by
    intro cl h
    have hlen : (raScope cl).length ≤ encLen F := by
      unfold raScope
      have := (List.dedup_sublist (cl.map Prod.fst)).length_le
      simp only [List.length_map] at this
      have := hcl cl h
      omega
    have helem : ∀ x ∈ raScope cl, size x ≤ encLen F + 1 := by
      intro x hx
      unfold raScope at hx
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hx)
      have := hW' cl h l hl
      have := RAS2_size_nat l.1
      omega
    have h1 := RAS2_size_list (raScope cl) (encLen F + 1) helem
    have h2 : (raScope cl).length * (encLen F + 1 + 1) ≤ encLen F * (encLen F + 2) :=
      Nat.mul_le_mul hlen (by omega)
    omega
  have hC0 := RAS2_size_list ((ren F).map raScope) (encLen F * (encLen F + 2) + 1)
    (fun s hs => by
      obtain ⟨cl, hcl', rfl⟩ := List.mem_map.1 hs
      exact hinner cl hcl')
  rw [List.length_map] at hC0
  have hC1 : (ren F).length * (encLen F * (encLen F + 2) + 1 + 1) ≤
      encLen F * (encLen F * (encLen F + 2) + 1 + 1) := Nat.mul_le_mul_right _ hR
  have hnil : size ([] : List Unit) = 1 := by simp [size_list]
  have hsplit : size (raBF F) = size (raDat (ren F)) + (size ((List.replicate (nVars F) ()).map
      fun _ => (2 : ℕ)) + (size ((ren F).map raScope) + size ([] : List Unit))) := by
    unfold raBF RingCSP.ContSp.raB
    simp only [size_prod]
  have hpoly : size (raDat (ren F)) + (4 * encLen F + 1) +
      (encLen F * (encLen F * (encLen F + 2) + 1 + 1) + 1) + 3 ≤ 8 * (encLen F + 1) ^ 3 := by
    nlinarith [Nat.zero_le (encLen F * encLen F), Nat.zero_le (encLen F * encLen F * encLen F)]
  have h27 : 8 * (encLen F + 1) ^ 3 ≤ (encLen F + 1) ^ 27 := by
    have h24 : 2 ^ 24 ≤ (encLen F + 1) ^ 24 := Nat.pow_le_pow_left hM2 24
    calc 8 * (encLen F + 1) ^ 3 ≤ 2 ^ 24 * (encLen F + 1) ^ 3 :=
          Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ (encLen F + 1) ^ 24 * (encLen F + 1) ^ 3 := Nat.mul_le_mul_right _ h24
      _ = (encLen F + 1) ^ 27 := by rw [← pow_add]
  rw [hsplit, hnil]
  omega

private theorem RAS2_size_nil_nat : size (natWord 0) = 1 := by
  simp [natWord, size_list]

/-- The exponent bookkeeping of the nonempty case (pure arithmetic). -/
private theorem RAS2_arith (L M sz t S e' : ℕ) (hL : 1 ≤ L) (hM : 2 ≤ M)
    (hsz : sz + 1 ≤ M ^ 27) (ht : t ≤ (L * (sz + 1)) ^ e') (hS : S ≤ (sz + 1) ^ e') :
    t ≤ (L * M) ^ (28 * e' + 2) ∧ S + 1 ≤ M ^ (28 * e' + 2) := by
  have hLM : 0 < L * M := Nat.mul_pos (by omega) (by omega)
  have key1 : L * (sz + 1) ≤ (L * M) ^ 28 := by
    calc L * (sz + 1) ≤ L * M ^ 27 := Nat.mul_le_mul_left _ hsz
      _ ≤ L ^ 28 * M ^ 28 := Nat.mul_le_mul (Nat.le_self_pow (by norm_num) _)
          (Nat.pow_le_pow_right (by omega) (by norm_num))
      _ = (L * M) ^ 28 := (mul_pow _ _ _).symm
  have ht2 : t ≤ (L * M) ^ (28 * e') := by
    calc t ≤ (L * (sz + 1)) ^ e' := ht
      _ ≤ ((L * M) ^ 28) ^ e' := Nat.pow_le_pow_left key1 e'
      _ = (L * M) ^ (28 * e') := (pow_mul _ _ _).symm
  refine ⟨le_trans ht2 (Nat.pow_le_pow_right hLM (by omega)), ?_⟩
  have hS2 : S ≤ M ^ (27 * e') := by
    calc S ≤ (sz + 1) ^ e' := hS
      _ ≤ (M ^ 27) ^ e' := Nat.pow_le_pow_left hsz e'
      _ = M ^ (27 * e') := (pow_mul _ _ _).symm
  have hX : 1 ≤ M ^ (27 * e') := Nat.one_le_pow _ _ (by omega)
  have hpow : M ^ (27 * e') * M ≤ M ^ (28 * e' + 2) := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have h2X : M ^ (27 * e') * 2 ≤ M ^ (27 * e') * M := Nat.mul_le_mul_left _ hM
  omega

/-- **RA-S2.** The machine of `cor:rates`(a): time `(engLam · (encLen + 1))^e`, polynomial space. -/
theorem raSM_runs (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ c : ℝ, 0 < c ∧ ∃ e : ℕ, ∀ F : RingCSPSpec.Formula,
      ∃ t Sz : ℕ, t ≤ (engLam c RingCSP.ContSp.raEv (raBF F) * (encLen F + 1)) ^ e ∧
        Sz ≤ (encLen F + 1) ^ e ∧
        (RingCSP.ContSp.raSM c1 cp x0).Runs (encWord F) t Sz (natWord (countSat F)) := by
  obtain ⟨x0, hx0, c, hc, e', hE⟩ := engSegM_runs c1 hc1 cp
  refine ⟨x0, hx0, c, hc, 28 * e' + 2, fun F => ?_⟩
  have hM2 := RAS2_encLen_pos F
  have hsz := RAS2_size F
  have hL := RAS2_engLam_pos c RingCSP.ContSp.raEv (raBF F)
  unfold RingCSP.ContSp.raSM
  cases hF : hasEmpty F with
  | true =>
    have hsel : RingCSP.ContSp.raSel (encWord F) = .inl (natWord 0) := by
      simp [raSel_encWord, hF]
    have h1 := Stepped.branch_runs_inl
      (M₂ := Stepped.mapOut (RingCSP.ContSp.engSegM c1 cp x0 RingCSP.ContSp.raEv)
        (fun l => natWord (l.headD 0))) hsel
      (Stepped.ofFun_runs (id : List Bool → List Bool) (natWord 0))
    rw [countSat_hasEmpty F hF]
    have hM3 : 3 ≤ (encLen F + 1) ^ 2 := by
      rw [pow_two]; exact le_trans (by norm_num) (Nat.mul_le_mul hM2 hM2)
    refine ⟨1, 3, ?_, ?_, ?_⟩
    · exact Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (by omega))
    · exact le_trans hM3 (Nat.pow_le_pow_right (by omega) (by omega))
    · exact Stepped.Runs.mono h1 le_rfl (by simp only [id_eq, RAS2_size_nil_nat]; norm_num)
  | false =>
    have hsel : RingCSP.ContSp.raSel (encWord F) = .inr (raBF F) := by
      simp [raSel_encWord, hF]
    obtain ⟨t, S, ht, hS, hr⟩ := hE RingCSP.ContSp.raEv (raBF F) (raB_wf F)
    rw [gf_raB F hF] at hr
    have h2 := Stepped.mapOut_runs (f := fun l : List ℕ => natWord (l.headD 0)) hr
    have h3 := Stepped.branch_runs_inr (M₁ := Stepped.ofFun (id : List Bool → List Bool)) hsel h2
    have ha := RAS2_arith _ _ _ _ _ _ hL hM2 hsz ht hS
    refine ⟨t, S + 1, ha.1, ha.2, ?_⟩
    simpa using h3

end RingCSP.ContSp
