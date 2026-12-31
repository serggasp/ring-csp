import PaperII.Proofs.Enc6Messages

/-! Counting message variables of a local system (generic part of `enc:parameters-fixed`):
per type, from `enc:messages`, with the elementary bound `c log₂(e a / c) ≤ 2a`. -/

namespace PaperII.Batch7.Proofs

open PaperII.Batch5.Enc PaperII.Batch6 Loc Loc.LocalSystem

open Classical

/-- `c log₂(e a / c) ≤ 2a` for `c > 0`, `a ≥ 0`. -/
lemma clog_ea (c a : ℝ) (hc : 0 < c) (ha : 0 ≤ a) :
    c * Real.logb 2 (Real.exp 1 * a / c) ≤ 2 * a := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  have hl2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hpos : 0 < Real.exp 1 * a / c := by positivity
  have h1 : Real.log (Real.exp 1 * a / c) = 1 + Real.log (a / c) := by
    rw [mul_div_assoc, Real.log_mul (by positivity) (by positivity), Real.log_exp]
  have h2 : Real.log (a / c) ≤ a / c - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h3 : c * Real.log (Real.exp 1 * a / c) ≤ a := by
    rw [h1]
    have : c * (a / c) = a := by field_simp
    nlinarith
  unfold Real.logb
  rw [mul_div_assoc', div_le_iff₀ (by linarith)]
  nlinarith

/-- `c log₂(e p / c) ≤ 2a + c m` if `p ≤ a 2^m`. -/
lemma clog_ea_pow (c a p : ℝ) (m : ℕ) (hc : 0 < c) (ha : 0 ≤ a) (hp : 0 ≤ p)
    (hpa : p ≤ a * 2 ^ m) :
    c * Real.logb 2 (Real.exp 1 * p / c) ≤ 2 * a + c * m := by
  rcases hp.eq_or_lt with rfl | hp
  · simp; positivity
  have ha' : 0 < a := by
    by_contra h; push Not at h
    have : a = 0 := le_antisymm h ha
    rw [this] at hpa; linarith
  have hmono : Real.logb 2 (Real.exp 1 * p / c) ≤ Real.logb 2 (Real.exp 1 * a / c) + m := by
    have : Real.logb 2 (Real.exp 1 * a / c) + m = Real.logb 2 (Real.exp 1 * a / c * 2 ^ m) := by
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one]
    rw [this]
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    rw [div_mul_eq_mul_div, mul_assoc]
    gcongr
  have := clog_ea c a hc ha
  nlinarith

variable {nU : ℕ} (L : LocalSystem nU) (o : L.OuterData)

lemma domain_nonempty (γ : L.Chan) (h0 : o.cnt γ = 0 → o.len γ = 0)
    (hP : o.cnt γ ≤ (L.potLinks γ).card) : (L.domain o γ).Nonempty := by
  have hM := MessagesProof.encMessagesM.1 L.Link (L.potLinks γ) (o.cnt γ) (o.len γ)
  rw [← Finset.card_pos]
  unfold domain
  rcases Nat.eq_zero_or_pos (o.cnt γ) with h | h
  · rw [hM.1 h, if_pos (h0 h)]; norm_num
  · rw [(hM.2.2.2 h hP).1]
    have := Nat.choose_pos hP
    have := Nat.choose_pos (show o.cnt γ - 1 ≤ o.len γ + o.cnt γ - 1 by omega)
    positivity

/-- The message variables of the channels of type `θ`, when the potential links of type `θ`
crossing blocks are at most `a 2^m`. -/
lemma nvar_type (θ : L.Ty) (a : ℕ) (m : ℕ)
    (hpot : (Finset.univ.filter fun ψ => L.ty ψ = θ ∧ L.blk (L.snd ψ) ≠ L.blk (L.rcv ψ)).card ≤
      a * 2 ^ m)
    (hne : ∀ γ : L.Chan, γ.1.2.2 = θ → (L.domain o γ).Nonempty) :
    ((∑ γ ∈ Finset.univ.filter (fun γ : L.Chan => γ.1.2.2 = θ), L.nVar o γ : ℕ) : ℝ) ≤
      2 * a + (∑ γ ∈ Finset.univ.filter (fun γ : L.Chan => γ.1.2.2 = θ), o.cnt γ : ℕ) * m +
      3 * (∑ γ ∈ Finset.univ.filter (fun γ : L.Chan => γ.1.2.2 = θ), o.len γ : ℕ) +
      2 * (∑ γ ∈ Finset.univ.filter (fun γ : L.Chan => γ.1.2.2 = θ), o.cnt γ : ℕ) +
      (L.J : ℝ) * ((L.J : ℝ) - 1) := by
  have hM := MessagesProof.encMessagesM.2 nU L o θ (a * 2 ^ m) hpot hne
  simp only at hM
  set cθ := ∑ γ ∈ Finset.univ.filter (fun γ : L.Chan => γ.1.2.2 = θ), o.cnt γ
  set lθ := ∑ γ ∈ Finset.univ.filter (fun γ : L.Chan => γ.1.2.2 = θ), o.len γ
  have hJJ : (0 : ℝ) ≤ (L.J : ℝ) * ((L.J : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos L.J with h | h
    · rw [h]; simp
    · have : (1 : ℝ) ≤ L.J := by exact_mod_cast h
      nlinarith
  rcases Nat.eq_zero_or_pos cθ with h | h
  · rw [hM.1 h, Nat.cast_zero]; positivity
  · refine (hM.2.1 h).trans ?_
    have hc : (0 : ℝ) < cθ := by exact_mod_cast h
    have h1 := clog_ea_pow (cθ : ℝ) a ((a * 2 ^ m : ℕ) : ℝ) m hc (by positivity) (by positivity)
      (by push_cast; exact le_rfl)
    have h2 := clog_ea (cθ : ℝ) ((lθ : ℝ) + cθ) hc (by positivity)
    linarith

/-- A channel has at most `cnt (4 + ⌈log₂ |links|⌉) + 3 len + 1` message variables. -/
lemma nvar_chan (γ : L.Chan) (hP : o.cnt γ ≤ (L.potLinks γ).card) :
    L.nVar o γ ≤ o.cnt γ * (4 + Nat.clog 2 (Fintype.card L.Link)) + 3 * o.len γ + 1 := by
  have hM := MessagesProof.encMessagesM.1 L.Link (L.potLinks γ) (o.cnt γ) (o.len γ)
  unfold nVar domain
  rcases Nat.eq_zero_or_pos (o.cnt γ) with h | h
  · rw [hM.2.2.1 (Or.inl h)]; omega
  · have hb := (hM.2.2.2 h hP).2.2
    have hc : (0 : ℝ) < o.cnt γ := by exact_mod_cast h
    have hc1 : (1 : ℝ) ≤ o.cnt γ := by exact_mod_cast h
    have h2 := clog_ea (o.cnt γ : ℝ) ((o.len γ : ℝ) + o.cnt γ) hc (by positivity)
    set P := (L.potLinks γ).card
    have hPpos : 0 < P := lt_of_lt_of_le h hP
    have hPL : P ≤ Fintype.card L.Link := Finset.card_le_univ _
    have hlog : Real.logb 2 (Real.exp 1 * P / o.cnt γ) ≤ 2 + Nat.clog 2 (Fintype.card L.Link) := by
      have he : Real.exp 1 < 4 := by
        have := Real.exp_one_lt_d9; linarith
      have hP' : (P : ℝ) ≤ 2 ^ Nat.clog 2 (Fintype.card L.Link) := by
        exact_mod_cast hPL.trans (Nat.le_pow_clog (by norm_num) _)
      have : Real.exp 1 * P / o.cnt γ ≤ 2 ^ (2 + Nat.clog 2 (Fintype.card L.Link)) := by
        rw [div_le_iff₀ hc, pow_add]
        have : (0 : ℝ) < P := by exact_mod_cast hPpos
        nlinarith [Real.exp_pos 1]
      calc Real.logb 2 (Real.exp 1 * P / o.cnt γ)
          ≤ Real.logb 2 ((2 : ℝ) ^ (2 + Nat.clog 2 (Fintype.card L.Link))) :=
            Real.logb_le_logb_of_le (by norm_num) (by
              have : (0 : ℝ) < P := by exact_mod_cast hPpos
              positivity) this
        _ = _ := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; push_cast; ring
    have : (Nat.clog 2 (max 1 (msgDomain (L.potLinks γ) (o.cnt γ) (o.len γ)).card) : ℝ) ≤
        o.cnt γ * (4 + Nat.clog 2 (Fintype.card L.Link)) + 3 * o.len γ + 1 := by
      refine hb.trans ?_
      have := mul_le_mul_of_nonneg_left hlog hc.le
      nlinarith
    exact_mod_cast this

/-- The number of variables of `𝒬_o`. -/
lemma nX_eq : (L.inst o).nX = ∑ γ : L.Chan, L.nVar o γ + nU := by
  show Fintype.card (L.VarT o) = _
  simp [VarT, Fintype.card_sum, Fintype.card_sigma]

/-- The scope of a block: message variables of the channels from and into it, and the `y_u` of
its cells. -/
lemma scope_card (g : Fin L.J) :
    (L.scope o g).card ≤
      ∑ γ ∈ Finset.univ.filter (fun γ : L.Chan => γ.1.1 = g ∨ γ.1.2.1 = g), L.nVar o γ +
      (Finset.univ.filter fun u => L.blk (L.cellU u) = g).card := by
  let S : Finset (L.VarT o) :=
    ((Finset.univ.filter (fun γ : L.Chan => γ.1.1 = g ∨ γ.1.2.1 = g)).sigma
        (fun γ => (Finset.univ : Finset (Fin (L.nVar o γ))))).map Function.Embedding.inl ∪
      (Finset.univ.filter fun u => L.blk (L.cellU u) = g).map Function.Embedding.inr
  have hsub : L.scope o g ⊆ S.image (L.ve o) := by
    intro v hv
    simp only [scope, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [Finset.mem_image]
    refine ⟨(L.ve o).symm v, ?_, by simp⟩
    rcases h : (L.ve o).symm v with m | u
    · rw [h] at hv
      simp only [S, Finset.mem_union, Finset.mem_map, Finset.mem_sigma, Finset.mem_filter,
        Finset.mem_univ, true_and, Function.Embedding.inl_apply]
      exact Or.inl ⟨m, ⟨hv, trivial⟩, rfl⟩
    · rw [h] at hv
      simp only [S, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, Function.Embedding.inr_apply]
      exact Or.inr ⟨u, hv, rfl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
    ((Finset.card_union_le _ _).trans ?_))
  rw [Finset.card_map, Finset.card_map, Finset.card_sigma]
  simp

end PaperII.Batch7.Proofs

#print axioms PaperII.Batch7.Proofs.nvar_chan
