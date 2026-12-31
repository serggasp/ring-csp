module

public import RingCSP.Sparse2.PSDefs
public import RingCSP.ContSp.KSFold

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree RingCSP.Cont

/-- The visitor's function: fold the body's result for a member of size `≤ ℓ − 1`. -/
private def KSSharp_vf {β γ : Type} (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (g : γ → β → γ) (vB : Finset ℕ → β)
    (X : List ℕ) (acc : OAcc γ) : OAcc γ :=
  if X.length ≤ ℓ - 1 then (acc.1, g acc.2 (vB (contOf u ℓ d mem X.toFinset))) else acc

private theorem KSSharp_fold {β γ : Type} (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (g : γ → β → γ)
    (vB : Finset ℕ → β) (l : List (Finset ℕ)) (p : ℕ × ℕ × ℕ) (a : γ) :
    l.foldl (fun acc T => KSSharp_vf u ℓ d mem g vB (sortL T) acc) (p, a) =
      (p, ((l.filter fun X => decide (X.card ≤ ℓ - 1)).map (contOf u ℓ d mem)).foldl
        (fun a K => g a (vB K)) a) := by
  induction l generalizing a with
  | nil => rfl
  | cons T l ih =>
    rw [List.foldl_cons]
    by_cases h : T.card ≤ ℓ - 1
    · have e : KSSharp_vf u ℓ d mem g vB (sortL T) (p, a) = (p, g a (vB (contOf u ℓ d mem T))) := by
        simp [KSSharp_vf, sortL_length, sortL_toFinset, h]
      rw [e, ih]
      simp [h]
    · have e : KSSharp_vf u ℓ d mem g vB (sortL T) (p, a) = (p, a) := by
        simp [KSSharp_vf, sortL_length, h]
      rw [e, ih]
      simp [h]

private theorem KSSharp_sum (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (tB : Finset ℕ → ℕ) (A : ℕ)
    (l : List (Finset ℕ)) :
    (l.map fun T => (if (sortL T).length ≤ ℓ - 1 then
        A + 1 + (tB (contOf u ℓ d mem (sortL T).toFinset) + 1 + 1) else 1) + 1).sum ≤
      l.length * (A + 3) +
        (((l.filter fun X => decide (X.card ≤ ℓ - 1)).map (contOf u ℓ d mem)).map
          fun K => tB K + 1).sum := by
  induction l with
  | nil => simp
  | cons T l ih =>
    simp only [sortL_length, sortL_toFinset] at ih ⊢
    by_cases h : T.card ≤ ℓ - 1
    · simp [h] at ih ⊢
      linarith
    · simp [h] at ih ⊢
      linarith

private theorem KSSharp_len (u ℓ : ℕ) (mem : Finset ℕ → Bool) :
    size (dfsList u ℓ mem).length ≤ u + 2 := by
  have h1 : (dfsList u ℓ mem).length ≤ 2 ^ u := by
    rw [← List.toFinset_card_of_nodup (dfsList_nodup u ℓ mem)]
    have : (dfsList u ℓ mem).toFinset ⊆ (Finset.range u).powerset := by
      intro T hT
      exact Finset.mem_powerset.2 (dfsList_bound u ℓ mem T (List.mem_toFinset.1 hT)).1
    have := Finset.card_le_card this
    simpa using this
  change Nat.size _ + 1 ≤ _
  have : Nat.size (dfsList u ℓ mem).length ≤ u + 1 :=
    Nat.size_le.2 (lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  omega

private theorem KSSharp_size_nodup (L : List ℕ) (u : ℕ) (hn : L.Nodup) (hu : ∀ y ∈ L, y < u) :
    size L ≤ u * (u + 1) + 1 := by
  have hlen : L.length ≤ u := by
    rw [← List.toFinset_card_of_nodup hn]
    have : L.toFinset ⊆ Finset.range u := fun y hy =>
      Finset.mem_range.2 (hu y (List.mem_toFinset.1 hy))
    simpa using Finset.card_le_card this
  exact size_list_le' L u u hlen (fun y hy => size_nat_le (hu y hy))

private theorem KSSharp_size_sortL (T : Finset ℕ) (u ℓ : ℕ) (hT : T ⊆ Finset.range u) (hc : T.card ≤ ℓ) :
    size (sortL T) ≤ ℓ * (u + 1) + 1 :=
  size_list_le' _ ℓ u (by rw [sortL_length]; exact hc) (fun y hy => by
    have : y ∈ T := by rw [← sortL_toFinset T]; exact List.mem_toFinset.2 hy
    exact size_nat_le (Finset.mem_range.1 (hT this)))

private theorem KSSharp_time (c1 cA N u ℓ d tO X Y T : ℕ)
    (hT : T ≤ c1 * (N + 1) * (u + 2) * (tO + 2) + c1 * X)
    (hX : X ≤ N * (cA * (u + 2) ^ 3 * (N + 1) * (tO + 2) + 3) + Y) :
    T ≤ (c1 * (5 * cA + 30) + 4) * (N + 1) ^ 2 * (u + ℓ + d + 2) ^ (c1 * (5 * cA + 30) + 4) *
      (tO + 1) + (c1 * (5 * cA + 30) + 4) * Y := by
  set c := c1 * (5 * cA + 30) + 4 with hc
  set M := u + ℓ + d + 2 with hM
  have hM3 : M ^ 3 ≤ M ^ c := Nat.pow_le_pow_right (by omega) (by omega)
  have hu3 : (u + 2) ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hu1 : u + 2 ≤ (u + 2) ^ 3 := by
    calc u + 2 = (u + 2) ^ 1 := by ring
      _ ≤ (u + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hN2 : N + 1 ≤ (N + 1) ^ 2 := by nlinarith
  set W := (N + 1) ^ 2 * M ^ 3 * (tO + 1) with hW
  have ht2 : tO + 2 ≤ 2 * (tO + 1) := by omega
  have A1 : (N + 1) * (u + 2) * (tO + 2) ≤ 2 * W := by
    calc (N + 1) * (u + 2) * (tO + 2) ≤ (N + 1) ^ 2 * M ^ 3 * (2 * (tO + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul hN2 (hu1.trans hu3)) ht2
      _ = 2 * W := by rw [hW]; ring
  have A2 : N * (cA * (u + 2) ^ 3 * (N + 1) * (tO + 2)) ≤ 2 * cA * W := by
    calc N * (cA * (u + 2) ^ 3 * (N + 1) * (tO + 2))
        ≤ (N + 1) * (cA * M ^ 3 * (N + 1) * (2 * (tO + 1))) := by gcongr; omega
      _ = 2 * cA * W := by rw [hW]; ring
  have A3 : N ≤ W := by
    have : 1 ≤ M ^ 3 * (tO + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc N ≤ (N + 1) ^ 2 * 1 := by nlinarith
      _ ≤ (N + 1) ^ 2 * (M ^ 3 * (tO + 1)) := Nat.mul_le_mul_left _ this
      _ = W := by rw [hW]; ring
  have hWW : W ≤ (N + 1) ^ 2 * M ^ c * (tO + 1) := by rw [hW]; gcongr
  have hX' : X ≤ (2 * cA + 3) * W + Y := by
    have e : N * (cA * (u + 2) ^ 3 * (N + 1) * (tO + 2) + 3) =
      N * (cA * (u + 2) ^ 3 * (N + 1) * (tO + 2)) + 3 * N := by ring
    have : (2 * cA + 3) * W = 2 * cA * W + 3 * W := by ring
    omega
  have h1 : T ≤ c1 * (2 * W) + c1 * ((2 * cA + 3) * W + Y) := by
    have := Nat.mul_le_mul_left c1 A1
    have := Nat.mul_le_mul_left c1 hX'
    have e : c1 * (N + 1) * (u + 2) * (tO + 2) = c1 * ((N + 1) * (u + 2) * (tO + 2)) := by ring
    omega
  have h2 : c1 * (2 * W) + c1 * ((2 * cA + 3) * W + Y) = c1 * (2 * cA + 5) * W + c1 * Y := by ring
  have h3 : c1 * (2 * cA + 5) ≤ c := by rw [hc]; nlinarith
  have h4 : c1 ≤ c := by rw [hc]; nlinarith
  have h5 : c1 * (2 * cA + 5) * W ≤ c * ((N + 1) ^ 2 * M ^ c * (tO + 1)) := Nat.mul_le_mul h3 hWW
  have h6 : c1 * Y ≤ c * Y := Nat.mul_le_mul_right _ h4
  have e : c * (N + 1) ^ 2 * M ^ c * (tO + 1) = c * ((N + 1) ^ 2 * M ^ c * (tO + 1)) := by ring
  rw [e]; omega

private theorem KSSharp_space (c1 cA sx SO SB Sc su sl sd sN u ℓ d S : ℕ)
    (hsu : su ≤ u + 1) (hsl : sl ≤ ℓ + 1) (hsd : sd ≤ d + 1) (hsN : sN ≤ u + 2)
    (hS : S ≤ c1 * (sx + SO + (sx + cA * (sx + SO + sd + sN + (u + ℓ + 2) * (u + ℓ + 2) *
      (su + sl + 2)) + SB + (ℓ + u) * (u + 1) + 6) + (su + (sl + sd) + Sc) +
      (ℓ + 2) * (ℓ + 2) * (su + sl + 2))) :
    S ≤ (c1 * (5 * cA + 30) + 4) * (sx + SO + SB + Sc +
      (u + ℓ + d + 2) ^ (c1 * (5 * cA + 30) + 4)) := by
  set c := c1 * (5 * cA + 30) + 4 with hc
  set M := u + ℓ + d + 2 with hM
  have hM3 : M ^ 3 ≤ M ^ c := Nat.pow_le_pow_right (by omega) (by omega)
  have hM1 : M ≤ M ^ 3 := by
    calc M = M ^ 1 := by ring
      _ ≤ M ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hM2 : M * M ≤ M ^ 3 := by
    calc M * M = M ^ 2 := by ring
      _ ≤ M ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hE1 : (u + ℓ + 2) * (u + ℓ + 2) * (su + sl + 2) ≤ 2 * M ^ 3 := by
    calc (u + ℓ + 2) * (u + ℓ + 2) * (su + sl + 2) ≤ M * M * (2 * M) := by gcongr <;> omega
      _ = 2 * M ^ 3 := by ring
  have hE2 : (ℓ + 2) * (ℓ + 2) * (su + sl + 2) ≤ 2 * M ^ 3 := by
    calc (ℓ + 2) * (ℓ + 2) * (su + sl + 2) ≤ M * M * (2 * M) := by gcongr <;> omega
      _ = 2 * M ^ 3 := by ring
  have hE3 : (ℓ + u) * (u + 1) ≤ M ^ 3 := le_trans (by gcongr <;> omega) hM2
  have hSA : cA * (sx + SO + sd + sN + (u + ℓ + 2) * (u + ℓ + 2) * (su + sl + 2)) ≤
      cA * (sx + SO) + 4 * cA * M ^ 3 := by
    calc cA * (sx + SO + sd + sN + (u + ℓ + 2) * (u + ℓ + 2) * (su + sl + 2))
        ≤ cA * (sx + SO + 4 * M ^ 3) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hin : sx + SO + (sx + cA * (sx + SO + sd + sN + (u + ℓ + 2) * (u + ℓ + 2) *
      (su + sl + 2)) + SB + (ℓ + u) * (u + 1) + 6) + (su + (sl + sd) + Sc) +
      (ℓ + 2) * (ℓ + 2) * (su + sl + 2) ≤ (5 * cA + 30) * (sx + SO + SB + Sc + M ^ c) := by
    have hcA : cA * (sx + SO) ≤ cA * (sx + SO + SB + Sc) := Nat.mul_le_mul_left _ (by omega)
    have hcM : 4 * cA * M ^ 3 ≤ 4 * cA * M ^ c := Nat.mul_le_mul_left _ hM3
    have e : (5 * cA + 30) * (sx + SO + SB + Sc + M ^ c) =
      cA * (sx + SO + SB + Sc) + 4 * cA * (sx + SO + SB + Sc) + 30 * (sx + SO + SB + Sc) +
        4 * cA * M ^ c + cA * M ^ c + 30 * M ^ c := by ring
    have : 1 ≤ M ^ 3 := le_trans (by omega) hM1
    omega
  calc S ≤ c1 * ((5 * cA + 30) * (sx + SO + SB + Sc + M ^ c)) :=
        le_trans hS (Nat.mul_le_mul_left _ hin)
    _ = c1 * (5 * cA + 30) * (sx + SO + SB + Sc + M ^ c) := by ring
    _ ≤ c * (sx + SO + SB + Sc + M ^ c) := Nat.mul_le_mul_right _ (by omega)

theorem KSSharp_runs : ∃ c : ℕ, ∀ {C β γ : Type} [HasSize C] [HasSize β] [HasSize γ]
    (O : Stepped (C × List ℕ) Bool) (B : Stepped (C × List ℕ) β) (g : γ → β → γ)
    (c₀ : C → γ) (x : C) (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (tO SO SB Sc : ℕ)
    (tB : Finset ℕ → ℕ) (vB : Finset ℕ → β), 1 ≤ ℓ → DownClosed u mem →
    (∀ q : List ℕ, q.length ≤ ℓ → (∀ y ∈ q, y < u) → O.Runs (x, q) tO SO (mem q.toFinset)) →
    (∀ K ∈ contsSpec u ℓ d mem, ∀ L : List ℕ, L.Nodup → L.toFinset = K →
      B.Runs (x, L) (tB K) SB (vB K)) →
    (∀ K ∈ contsSpec u ℓ d mem, size (vB K) ≤ SB) →
    (∀ l, l <+: contsSpec u ℓ d mem → size (l.foldl (fun a K => g a (vB K)) (c₀ x)) ≤ Sc) →
    ∃ T S : ℕ, (contFoldSM O B g c₀).Runs (x, (u, ℓ, d)) T S
        (contFoldSpec u ℓ d mem vB g (c₀ x)) ∧
      T ≤ c * ((dfsList u ℓ mem).length + 1) ^ 2 * (u + ℓ + d + 2) ^ c * (tO + 1) +
        c * ((contsSpec u ℓ d mem).map fun K => tB K + 1).sum ∧
      S ≤ c * (size x + SO + SB + Sc + (u + ℓ + size d + 2) ^ c) := by
  obtain ⟨c1, hD⟩ := dfsVisitM_runs
  obtain ⟨cA, hA⟩ := algM_runs
  refine ⟨c1 * (5 * cA + 30) + 4, ?_⟩
  intro C β γ _ _ _ O B g c₀ x u ℓ d mem tO SO SB Sc tB vB hℓ hdc hO hB hvB hSc
  set N := (dfsList u ℓ mem).length with hN
  set TA := cA * (u + 2) ^ 3 * (N + 1) * (tO + 2) with hTA
  set SA := cA * (size x + SO + size d + size N +
    (u + ℓ + 2) * (u + ℓ + 2) * (size u + size ℓ + 2)) with hSA
  set SV := size x + SA + SB + (ℓ + u) * (u + 1) + 6 with hSV
  set tV : List ℕ → ℕ := fun X => if X.length ≤ ℓ - 1 then
    TA + 1 + (tB (contOf u ℓ d mem X.toFinset) + 1 + 1) else 1 with htV
  have hV : ∀ T ∈ dfsList u ℓ mem, ∀ acc : OAcc γ, acc.1 = (u, ℓ, d) →
      (outV O B g).Runs (x, (sortL T, acc)) (tV (sortL T))
        (SV + size acc + size (KSSharp_vf u ℓ d mem g vB (sortL T) acc))
        (KSSharp_vf u ℓ d mem g vB (sortL T) acc) := by
    intro T hT acc hacc
    obtain ⟨p, a⟩ := acc
    simp only at hacc
    subst hacc
    obtain ⟨hTu, hTc⟩ := dfsList_bound u ℓ mem T hT
    have hsT := KSSharp_size_sortL T u ℓ hTu hTc
    by_cases hc : T.card ≤ ℓ - 1
    · obtain ⟨TA', SA', L, hr, hL1, hL2, hL3, hT', hS'⟩ :=
        hA O x u ℓ d mem T tO SO hℓ hdc hT hc hO
      have hK : contOf u ℓ d mem T ∈ contsSpec u ℓ d mem :=
        List.mem_map.2 ⟨T, List.mem_filter.2 ⟨hT, by simp [hc]⟩, rfl⟩
      have hb := hB _ hK L hL2 hL1
      have hsL := KSSharp_size_nodup L u hL2 hL3
      have hvb := hvB _ hK
      rw [← hN] at hT' hS'
      have hlu : (ℓ + u) * (u + 1) = ℓ * (u + 1) + u * (u + 1) := by ring
      have hrun := Stepped.branch_runs_inl (sel := outSel)
        (M₂ := Stepped.ofFun (id : OAcc γ → OAcc γ))
        (a := (x, (sortL T, ((u, ℓ, d), a)))) (x := (x, (sortL T, ((u, ℓ, d), a))))
        (by simp [outSel, sortL_length, hc])
        (Stepped.bind_runs (Stepped.mapIn_runs (f := outAlgIn) hr)
          (Stepped.bind_runs (Stepped.mapIn_runs
              (f := fun q : (C × (List ℕ × OAcc γ)) × List ℕ => (q.1.1, q.2)) hb)
            (Stepped.ofFun_runs (outFold g) _)))
      have e : KSSharp_vf u ℓ d mem g vB (sortL T) ((u, ℓ, d), a) =
          ((u, ℓ, d), g a (vB (contOf u ℓ d mem T))) := by
        simp [KSSharp_vf, sortL_length, sortL_toFinset, hc]
      rw [e]
      refine hrun.mono ?_ ?_
      · simp only [htV, sortL_length, sortL_toFinset, hc, ite_true]
        omega
      · simp only [size_prod, outFold] at hrun ⊢
        omega
    · have hrun := Stepped.branch_runs_inr (sel := outSel)
        (M₁ := Stepped.bind (Stepped.mapIn outAlgIn (algM O))
          (Stepped.bind (Stepped.mapIn (fun q : (C × (List ℕ × OAcc γ)) × List ℕ => (q.1.1, q.2)) B)
            (Stepped.ofFun (outFold g))))
        (a := (x, (sortL T, ((u, ℓ, d), a)))) (y := ((u, ℓ, d), a))
        (by simp [outSel, sortL_length, hc])
        (Stepped.ofFun_runs (id : OAcc γ → OAcc γ) _)
      have e : KSSharp_vf u ℓ d mem g vB (sortL T) ((u, ℓ, d), a) = ((u, ℓ, d), a) := by
        simp [KSSharp_vf, sortL_length, hc]
      rw [e]
      refine hrun.mono ?_ ?_
      · simp only [htV, sortL_length, hc, ite_false]
        omega
      · simp only [id]
        omega
  have hPv : ∀ (T : List ℕ) (acc : OAcc γ), acc.1 = (u, ℓ, d) →
      (KSSharp_vf u ℓ d mem g vB T acc).1 = (u, ℓ, d) := by
    intro T acc h
    unfold KSSharp_vf
    split_ifs <;> simpa using h
  have hSc' : ∀ l, l <+: dfsList u ℓ mem →
      size (l.foldl (fun acc T => KSSharp_vf u ℓ d mem g vB (sortL T) acc) ((u, ℓ, d), c₀ x)) ≤
        size (u, ℓ, d) + Sc := by
    intro l hl
    rw [KSSharp_fold]
    exact Nat.add_le_add_left (hSc _ ((hl.filter _).map _)) _
  obtain ⟨T, S, hr, hT, hS⟩ := hD O (outV O B g) x u ℓ mem (KSSharp_vf u ℓ d mem g vB)
    (fun acc => acc.1 = (u, ℓ, d)) ((u, ℓ, d), c₀ x) tO SO SV (size (u, ℓ, d) + Sc) tV hO rfl
    hPv hV hSc'
  rw [KSSharp_fold] at hr
  have hrun := Stepped.mapOut_runs (f := Prod.snd)
    (Stepped.mapIn_runs (f := contIn c₀) (a := (x, (u, ℓ, d))) hr)
  refine ⟨T, S, hrun, ?_, ?_⟩
  · have hsum : ((dfsList u ℓ mem).map fun T => tV (sortL T) + 1).sum ≤ N * (TA + 3) +
        ((contsSpec u ℓ d mem).map fun K => tB K + 1).sum :=
      KSSharp_sum u ℓ d mem tB TA (dfsList u ℓ mem)
    exact KSSharp_time c1 cA N u ℓ d tO _ _ T hT hsum
  · exact KSSharp_space c1 cA (size x) SO SB Sc (size u) (size ℓ) (size d) (size N) u ℓ (size d) S
      (size_nat_le' u) (size_nat_le' ℓ) (Nat.le_succ _) (KSSharp_len u ℓ mem) hS

end RingCSP.Sparse2
