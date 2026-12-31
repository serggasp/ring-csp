module

public import RingCSP.Space2.HostSp
public import RingCSP.Space2.Tm2Sp
public import RingCSP.Cont.IOBridge

@[expose] public section

namespace RingCSP.Space2

open RingCSPSpecSpace2 Groundwork

/-- Helper: a flat map of singleton images is the ordinary map. -/
private theorem S11_flatMap_singleton {β γ : Type} (f : β → γ) (l : List β) :
    l.flatMap (fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- Helper: the polynomial space arithmetic of `io_bridge_space`. -/
private theorem S11_space_arith (C q c e : ℕ) :
    ∃ c' e' : ℕ, ∀ (P len S : ℕ), len ≤ P → S ≤ c * (P + 1) ^ e →
      C * (q * (len + S + 1) ^ q + len + 1) ≤ c' * (P + 1) ^ e' := by
  refine ⟨C * (q + 1) * (c + 1) ^ (q + 1), (e + 1) * (q + 1), ?_⟩
  intro P len S hlen hS
  set Y := P + 1 with hY
  have hY1 : 1 ≤ Y := by omega
  set D := (c + 1) * Y ^ (e + 1) with hD
  have hYe : Y ≤ Y ^ (e + 1) := Nat.le_self_pow (Nat.succ_ne_zero e) Y
  have hcY : c * Y ^ e ≤ c * Y ^ (e + 1) :=
    Nat.mul_le_mul_left c (Nat.pow_le_pow_right hY1 (by omega))
  have hD' : D = Y ^ (e + 1) + c * Y ^ (e + 1) := by rw [hD]; ring
  have hX : len + S + 1 ≤ D := by omega
  have hD1 : Y ≤ D := by omega
  have hXq : (len + S + 1) ^ q ≤ D ^ (q + 1) :=
    le_trans (Nat.pow_le_pow_left hX q) (Nat.pow_le_pow_right (by omega) (by omega))
  have hlenq : len + 1 ≤ D ^ (q + 1) :=
    le_trans (by omega) (Nat.le_self_pow (Nat.succ_ne_zero q) D)
  have hmain : q * (len + S + 1) ^ q + len + 1 ≤ (q + 1) * D ^ (q + 1) := by
    have h1 : q * (len + S + 1) ^ q ≤ q * D ^ (q + 1) := Nat.mul_le_mul_left q hXq
    have h2 : (q + 1) * D ^ (q + 1) = q * D ^ (q + 1) + D ^ (q + 1) := by ring
    omega
  calc C * (q * (len + S + 1) ^ q + len + 1) ≤ C * ((q + 1) * D ^ (q + 1)) :=
        Nat.mul_le_mul_left C hmain
    _ = C * (q + 1) * (c + 1) ^ (q + 1) * Y ^ ((e + 1) * (q + 1)) := by
        rw [hD, mul_pow, ← pow_mul]; ring

/-- **S11a.** One single-tape machine runs the step machine `M` in time and space. -/
theorem stepped_singleTape_space (M : Stepped (List Bool) (List Bool)) [IsPolyT M] :
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (TM : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (C q : ℕ), Function.Injective enc ∧
      ∀ (x : List Bool) (T S : ℕ) (w : List Bool), M.Runs x T S w →
        OutputsWithinTimeSpace TM (x.map enc) (w.map enc)
          (C * (q * (T + 1) * (x.length + S + 1) ^ q + x.length + 1) ^ 2)
          (C * (q * (x.length + S + 1) ^ q + x.length + 1)) := by
  obtain ⟨N, q, hfin, hN⟩ := exists_tmW_space M
  obtain ⟨Γ, i1, i2, i3, i4, outΓ, hout, H⟩ := tm2_single_tape_space N.tm hfin
  have henc : Function.Injective (outΓ ∘ N.outputAlphabet.invFun) :=
    hout.comp N.outputAlphabet.symm.injective
  have hblkinj : Function.Injective (fun x : Bool => [(outΓ ∘ N.outputAlphabet.invFun) x]) := by
    intro x y h
    exact henc (List.cons.inj h).1
  obtain ⟨M', C, hM⟩ := H Bool (fun x => [(outΓ ∘ N.outputAlphabet.invFun) x])
    (fun x => [N.inputAlphabet.invFun x]) 1 (by simp) (by simp) hblkinj
  refine ⟨Γ, i1, i2, i3, i4, M', outΓ ∘ N.outputAlphabet.invFun, C, q, henc,
    fun x T S w h => ?_⟩
  obtain ⟨hr, hs⟩ := hN x T S w h
  have e1 : x.flatMap (fun a => [N.inputAlphabet.invFun a]) = x.map N.inputAlphabet.invFun :=
    S11_flatMap_singleton _ _
  rw [← e1] at hr hs
  have h2 := hM x (w.map N.outputAlphabet.invFun) (q * (T + 1) * (x.length + S + 1) ^ q)
    (q * (x.length + S + 1) ^ q) hr hs
  have e2 : x.flatMap (fun a => [(outΓ ∘ N.outputAlphabet.invFun) a]) =
      x.map (outΓ ∘ N.outputAlphabet.invFun) :=
    S11_flatMap_singleton _ _
  have e3 : (w.map N.outputAlphabet.invFun).map outΓ = w.map (outΓ ∘ N.outputAlphabet.invFun) := by
    simp [List.map_map]
  rw [e2, e3, List.length_map] at h2
  exact h2

/-- **S11b.** `io_bridge` with space: runs within `c ⌈2^{c₀ r}⌉ (P+1)^e` steps and with states of
size `≤ c (P+1)^e` give one single-tape machine within `c' ⌈2^{c₀' r}⌉ (P+1)^{e'}` steps and
`c' (P+1)^{e'}` cells. -/
theorem io_bridge_space (M : Stepped (List Bool) (List Bool)) [IsPolyT M] (c₀ : ℝ)
    (hc₀ : 0 < c₀) (c e : ℕ) :
    ∃ c₀' : ℝ, 0 < c₀' ∧
      ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
        (TM : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c' e' : ℕ),
        Function.Injective enc ∧
        ∀ (x w : List Bool) (r : ℝ) (P T S : ℕ), 0 ≤ r → x.length ≤ P → M.Runs x T S w →
          T ≤ c * ⌈(2 : ℝ) ^ (c₀ * r)⌉₊ * (P + 1) ^ e →
          S ≤ c * (P + 1) ^ e →
          OutputsWithinTimeSpace TM (x.map enc) (w.map enc)
            (c' * ⌈(2 : ℝ) ^ (c₀' * r)⌉₊ * (P + 1) ^ e') (c' * (P + 1) ^ e') := by
  obtain ⟨Γ, i1, i2, i3, i4, TM, enc, C, q, hinj, hTM⟩ := stepped_singleTape_space M
  obtain ⟨c₀', hc₀', ct, et, hart⟩ := RingCSP.Cont.bridge_arith C q c e c₀ hc₀
  obtain ⟨cs, es, hsp⟩ := S11_space_arith C q c e
  refine ⟨c₀', hc₀', Γ, i1, i2, i3, i4, TM, enc, ct + cs, max et es, hinj, ?_⟩
  intro x w r P T S hr hx hrun hT hS
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c₀ * r) := Real.one_le_rpow (by norm_num) (by positivity)
  have hN1 : 1 ≤ ⌈(2 : ℝ) ^ (c₀ * r)⌉₊ := by
    rw [Nat.one_le_ceil_iff]; linarith
  have hcN : c * 1 ≤ c * ⌈(2 : ℝ) ^ (c₀ * r)⌉₊ := Nat.mul_le_mul_left c hN1
  have hS' : S ≤ c * ⌈(2 : ℝ) ^ (c₀ * r)⌉₊ * (P + 1) ^ e := by
    calc S ≤ c * (P + 1) ^ e := hS
      _ = (c * 1) * (P + 1) ^ e := by ring
      _ ≤ (c * ⌈(2 : ℝ) ^ (c₀ * r)⌉₊) * (P + 1) ^ e := Nat.mul_le_mul hcN le_rfl
  have ht := hart r P x.length T S hr hx hT hS'
  have hsp' := hsp P x.length S hx hS
  have hM := hTM x T S w hrun
  have hct : ct ≤ ct + cs := by omega
  have hcs : cs ≤ ct + cs := by omega
  have hetmax : (P + 1) ^ et ≤ (P + 1) ^ (max et es) :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have hesmax : (P + 1) ^ es ≤ (P + 1) ^ (max et es) :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  refine OutputsWithinTimeSpace.mono hM ?_ ?_
  · exact le_trans ht (Nat.mul_le_mul (Nat.mul_le_mul hct le_rfl) hetmax)
  · exact le_trans hsp' (Nat.mul_le_mul hcs hesmax)

end RingCSP.Space2
