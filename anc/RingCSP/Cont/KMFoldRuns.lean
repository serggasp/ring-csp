module

public import RingCSP.Cont.KMContRuns
public import QueryMachines.Runs

@[expose] public section

namespace RingCSP.Cont

open Groundwork QueryMachines

/-! ### Helpers (K16) -/

theorem contsL_size_le (u ℓ d : ℕ) (mem : Finset ℕ → Bool) :
    size (contsL u ℓ d ((dfsList u ℓ mem).map sortL)) ≤
      (dfsList u ℓ mem).length * (2 * u * (u + 1) + 1 + 1) + 1 := by
  have hK : ∀ K ∈ contsL u ℓ d ((dfsList u ℓ mem).map sortL),
      K.length ≤ 2 * u ∧ ∀ x ∈ K, x < u := by
    intro K hK
    refine ⟨?_, fun x hx => contsL_lt u ℓ d _ K hK x hx⟩
    unfold contsL at hK
    obtain ⟨X, -, rfl⟩ := List.mem_map.1 hK
    exact contOfL_length_le u ℓ d _ X
  have hsf_inner : ∀ K ∈ contsL u ℓ d ((dfsList u ℓ mem).map sortL),
      size K ≤ 2 * u * (u + 1) + 1 := by
    intro K hKm
    obtain ⟨hl, hx⟩ := hK K hKm
    exact size_list_le' K (2 * u) u hl (fun x hxK => size_nat_le (hx x hxK))
  have hlen : (contsL u ℓ d ((dfsList u ℓ mem).map sortL)).length ≤ (dfsList u ℓ mem).length := by
    have := contsL_length_le u ℓ d ((dfsList u ℓ mem).map sortL)
    rwa [List.length_map] at this
  exact size_list_le' _ _ _ hlen hsf_inner

theorem sum_getD_eq (f : List ℕ → ℕ) (l : List (List ℕ)) :
    ∑ y ∈ Finset.range l.length, f (l.getD y []) = (l.map f).sum := by
  have h1 : ∀ n : ℕ, ∑ y ∈ Finset.range n, f (l.getD y []) =
      ((List.range n).map (fun y => f (l.getD y []))).sum := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]
      simp
  rw [h1]
  congr 1
  apply List.ext_getElem
  · simp
  · intro n hn1 hn2
    have hn : n < l.length := by simpa using hn2
    simp [List.getElem?_eq_getElem hn]

theorem contFold_arith (c14 N u ℓ d own nLq tO S14 SO SB Sc sx sa sL nL SumTB Y : ℕ)
    (hY : (u + ℓ + d + 2) ^ 2 ≤ Y) (hYc : (u + ℓ + d + 2) ^ c14 ≤ Y)
    (hown : own ≤ c14 * (N + 1) * (u + ℓ + d + 2) ^ c14)
    (hnLq : nLq ≤ (N + 1) * (u + 1))
    (hS14 : S14 ≤ c14 * (N + 1) * (u + ℓ + d + 2) ^ c14)
    (hsa : sa ≤ u + ℓ + d + 3)
    (hsL : sL ≤ N * (2 * u * (u + 1) + 1 + 1) + 1)
    (hnL : nL ≤ N) :
    own + nLq * (tO + 2) + 1 + SumTB ≤ (c14 + 10) * ((N + 1) * Y) * (tO + 1) + SumTB ∧
    (sx + sa) + (sx + S14 + SO + 1) + 1 ≤ (c14 + 10) * (sx + SO + SB + Sc + (N + 1) * Y) ∧
    max ((sx + sa) + (sx + S14 + SO + 1)) ((sx + sa + sL) + (nL + 1) + (Sc + SB) + 1) + 1 ≤
      (c14 + 10) * (sx + SO + SB + Sc + (N + 1) * Y) := by
  have hM2 : 2 ≤ u + ℓ + d + 2 := by omega
  have hMY : u + ℓ + d + 2 ≤ Y := by
    have : u + ℓ + d + 2 ≤ (u + ℓ + d + 2) ^ 2 := by nlinarith
    omega
  have hu1 : u + 1 ≤ Y := by omega
  have hY1 : 1 ≤ Y := by omega
  have huu : u * (u + 1) ≤ Y := by
    have := Nat.mul_le_mul (show u ≤ u + ℓ + d + 2 by omega) (show u + 1 ≤ u + ℓ + d + 2 by omega)
    have h2 : (u + ℓ + d + 2) * (u + ℓ + d + 2) = (u + ℓ + d + 2) ^ 2 := by ring
    omega
  have hW : Y ≤ (N + 1) * Y := Nat.le_mul_of_pos_left Y (by omega)
  have hW1 : 1 ≤ (N + 1) * Y := by omega
  have hown' : own ≤ c14 * ((N + 1) * Y) := by
    have h3 := Nat.mul_le_mul_left (c14 * (N + 1)) hYc
    have h1 : c14 * (N + 1) * (u + ℓ + d + 2) ^ c14 ≤ c14 * ((N + 1) * Y) := by
      calc c14 * (N + 1) * (u + ℓ + d + 2) ^ c14 ≤ c14 * (N + 1) * Y := h3
        _ = c14 * ((N + 1) * Y) := by ring
    omega
  have hS14' : S14 ≤ c14 * ((N + 1) * Y) := by
    have h3 := Nat.mul_le_mul_left (c14 * (N + 1)) hYc
    have h1 : c14 * (N + 1) * (u + ℓ + d + 2) ^ c14 ≤ c14 * ((N + 1) * Y) := by
      calc c14 * (N + 1) * (u + ℓ + d + 2) ^ c14 ≤ c14 * (N + 1) * Y := h3
        _ = c14 * ((N + 1) * Y) := by ring
    omega
  -- time
  have hnLq' : nLq * (tO + 2) ≤ (N + 1) * Y * (tO + 2) :=
    Nat.mul_le_mul_right _ (le_trans hnLq (Nat.mul_le_mul_left _ hu1))
  have hA : (N + 1) * Y * (tO + 2) ≤ 2 * ((N + 1) * Y * (tO + 1)) := by
    have e : (N + 1) * Y * (tO + 2) = (N + 1) * Y * (tO + 1) + (N + 1) * Y := by ring
    have h4 : (N + 1) * Y ≤ (N + 1) * Y * (tO + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hB : c14 * ((N + 1) * Y) ≤ c14 * ((N + 1) * Y) * (tO + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hC : (N + 1) * Y ≤ (N + 1) * Y * (tO + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hTime : own + nLq * (tO + 2) + 1 + SumTB ≤ (c14 + 10) * ((N + 1) * Y) * (tO + 1) + SumTB := by
    have e : (c14 + 10) * ((N + 1) * Y) * (tO + 1) =
        c14 * ((N + 1) * Y) * (tO + 1) + 10 * ((N + 1) * Y * (tO + 1)) := by ring
    omega
  -- space
  have hMY2 : u + ℓ + d + 3 ≤ Y := by nlinarith
  have hWN : N + 1 ≤ (N + 1) * Y := Nat.le_mul_of_pos_right _ (by omega)
  have hsaY : sa ≤ (N + 1) * Y := by omega
  have hsLY : sL ≤ 4 * ((N + 1) * Y) + 1 := by
    have h5 : 2 * u * (u + 1) + 1 + 1 ≤ 4 * Y := by
      have e : 2 * u * (u + 1) = 2 * (u * (u + 1)) := by ring
      omega
    have h6 := Nat.mul_le_mul_left N h5
    have h7 : N * (4 * Y) = 4 * (N * Y) := by ring
    have h8 : (N + 1) * Y = N * Y + Y := by ring
    omega
  have hnLY : nL + 1 ≤ (N + 1) * Y := by omega
  have hC1 : 1 ≤ (N + 1) * Y * (tO + 1) := by omega
  have hc4 : (c14 + 10) * ((N + 1) * Y) ≥ 10 * ((N + 1) * Y) := Nat.mul_le_mul_right _ (by omega)
  have hc6 : (c14 + 10) * ((N + 1) * Y) ≥ c14 * ((N + 1) * Y) + ((N + 1) * Y) := by
    have e : (c14 + 10) * ((N + 1) * Y) = c14 * ((N + 1) * Y) + 10 * ((N + 1) * Y) := by ring
    omega
  have hX1 : (c14 + 10) * (sx + SO + SB + Sc + (N + 1) * Y) =
      (c14 + 10) * (sx + SO + SB + Sc) + (c14 + 10) * ((N + 1) * Y) := by ring
  have hX2 : (c14 + 10) * (sx + SO + SB + Sc) ≥ 10 * (sx + SO + SB + Sc) :=
    Nat.mul_le_mul_right _ (by omega)
  have hS : S14 + sa + 2 ≤ (c14 + 10) * ((N + 1) * Y) := by
    have e : (c14 + 10) * ((N + 1) * Y) = c14 * ((N + 1) * Y) + 10 * ((N + 1) * Y) := by ring
    omega
  have hA1 : (sx + sa) + (sx + S14 + SO + 1) + 1 ≤ (c14 + 10) * (sx + SO + SB + Sc + (N + 1) * Y) := by
    rw [hX1]
    have : 2 * sx + SO ≤ (c14 + 10) * (sx + SO + SB + Sc) := by omega
    omega
  have hB1 : (sx + sa + sL) + (nL + 1) + (Sc + SB) + 1 + 1 ≤ (c14 + 10) * (sx + SO + SB + Sc + (N + 1) * Y) := by
    omega
  refine ⟨hTime, hA1, ?_⟩
  rcases max_choice ((sx + sa) + (sx + S14 + SO + 1)) ((sx + sa + sL) + (nL + 1) + (Sc + SB) + 1) with h | h <;>
    rw [h] <;> omega

theorem contFoldM_runs : ∃ c : ℕ, ∀ {C β γ : Type} [HasSize C] [HasSize γ]
    (O : Stepped (C × List ℕ) Bool) (B : Stepped (C × List ℕ) β) (g : γ → ℕ → β → γ)
    (c₀ : C → γ) (x : C) (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (tO SO SB Sc : ℕ)
    (tB : List ℕ → ℕ) (vB : List ℕ → β),
    (∀ q : List ℕ, q.length ≤ ℓ → (∀ y ∈ q, y < u) → O.Runs (x, q) tO SO (mem q.toFinset)) →
    (∀ K ∈ contsL u ℓ d ((dfsList u ℓ mem).map sortL), B.Runs (x, K) (tB K) SB (vB K)) →
    (∀ k ≤ (contsL u ℓ d ((dfsList u ℓ mem).map sortL)).length,
      size ((List.range k).foldl (fun a y =>
        g a y (vB ((contsL u ℓ d ((dfsList u ℓ mem).map sortL)).getD y []))) (c₀ x)) ≤ Sc) →
    ∃ T S : ℕ, (contFoldM O B g c₀).Runs (x, (u, ℓ, d)) T S
        ((List.range (contsL u ℓ d ((dfsList u ℓ mem).map sortL)).length).foldl (fun a y =>
          g a y (vB ((contsL u ℓ d ((dfsList u ℓ mem).map sortL)).getD y []))) (c₀ x)) ∧
      T ≤ c * ((dfsList u ℓ mem).length + 1) * (u + ℓ + d + 2) ^ c * (tO + 1) +
        ((contsL u ℓ d ((dfsList u ℓ mem).map sortL)).map fun K => tB K + 1).sum ∧
      S ≤ c * (size x + SO + SB + Sc + ((dfsList u ℓ mem).length + 1) * (u + ℓ + d + 2) ^ c) := by
  obtain ⟨c14, hc14⟩ := contQM_runs
  refine ⟨c14 + 10, ?_⟩
  intro C β γ _ _ O B g c₀ x u ℓ d mem tO SO SB Sc tB vB hO hB hc
  obtain ⟨own, Lq, S14, hrun, hLq, hLqlen, hown, hS14⟩ := hc14 u ℓ d mem
  have hLs_len : (contsL u ℓ d ((dfsList u ℓ mem).map sortL)).length ≤ (dfsList u ℓ mem).length := by
    have := contsL_length_le u ℓ d ((dfsList u ℓ mem).map sortL)
    rwa [List.length_map] at this
  -- membership answers, plugged into the container machine
  have hR : ∀ q ∈ Lq, ∀ v, memO mem q = some v → O.Runs (x, q) tO SO v := by
    intro q hq v hv
    have hv' : v = mem q.toFinset := (Option.some.inj hv).symm
    subst hv'
    exact hO q (hLq q hq).1 (hLq q hq).2
  have hplug := QueryMachines.stPlug (List ℕ) Bool C (ℕ × ℕ × ℕ) (List (List ℕ)) contQM O
    (memO mem) x (u, ℓ, d) own S14 SO Lq _ (fun _ => tO) hrun hR
  -- the body on each container
  have hM : ∀ y < (contsL u ℓ d ((dfsList u ℓ mem).map sortL)).length,
      (Stepped.mapIn bodyIn B).Runs (((x, (u, ℓ, d)), contsL u ℓ d ((dfsList u ℓ mem).map sortL)), y)
        (tB ((contsL u ℓ d ((dfsList u ℓ mem).map sortL)).getD y []))
        SB (vB ((contsL u ℓ d ((dfsList u ℓ mem).map sortL)).getD y [])) := by
    intro y hy
    have hmem : (contsL u ℓ d ((dfsList u ℓ mem).map sortL)).getD y [] ∈
        contsL u ℓ d ((dfsList u ℓ mem).map sortL) := by
      rw [List.getD_eq_getElem _ _ hy]
      exact List.getElem_mem _
    exact Stepped.mapIn_runs (f := bodyIn) (hB _ hmem)
  have hfold := Stepped.foldRange_runs (N := fun p : (C × (ℕ × ℕ × ℕ)) × List (List ℕ) => p.2.length)
    (M := Stepped.mapIn bodyIn B) (g := g) (c₀ := fun p => c₀ p.1.1)
    (a := ((x, (u, ℓ, d)), contsL u ℓ d ((dfsList u ℓ mem).map sortL)))
    (fun y => tB ((contsL u ℓ d ((dfsList u ℓ mem).map sortL)).getD y []))
    (fun y => vB ((contsL u ℓ d ((dfsList u ℓ mem).map sortL)).getD y [])) Sc SB hM hc
  have hbind := Stepped.bind_runs hplug hfold
  unfold contFoldM contM
  refine ⟨_, _, hbind, ?_, ?_⟩
  · -- time
    have hTq : (Lq.map fun _ => tO + 2).sum = Lq.length * (tO + 2) :=
      QueryMachine.sum_map_const Lq (tO + 2)
    have hT2 : ∑ y ∈ Finset.range (contsL u ℓ d ((dfsList u ℓ mem).map sortL)).length,
        (tB ((contsL u ℓ d ((dfsList u ℓ mem).map sortL)).getD y []) + 1) =
        ((contsL u ℓ d ((dfsList u ℓ mem).map sortL)).map fun K => tB K + 1).sum := by
      have := sum_getD_eq (fun K => tB K + 1) (contsL u ℓ d ((dfsList u ℓ mem).map sortL))
      simpa using this
    have hsa : size (u, ℓ, d) ≤ u + ℓ + d + 3 := by
      have h1 := size_nat_le' u
      have h2 := size_nat_le' ℓ
      have h3 := size_nat_le' d
      show size u + (size ℓ + size d) ≤ _
      omega
    have key := contFold_arith c14 (dfsList u ℓ mem).length u ℓ d own Lq.length tO S14 SO SB Sc
      (size x) (size (u, ℓ, d)) (size (contsL u ℓ d ((dfsList u ℓ mem).map sortL)))
      (contsL u ℓ d ((dfsList u ℓ mem).map sortL)).length
      ((contsL u ℓ d ((dfsList u ℓ mem).map sortL)).map fun K => tB K + 1).sum
      ((u + ℓ + d + 2) ^ (c14 + 10))
      (Nat.pow_le_pow_right (by omega) (by omega))
      (Nat.pow_le_pow_right (by omega) (by omega))
      hown hLqlen hS14 hsa (contsL_size_le u ℓ d mem) hLs_len
    rw [hTq, hT2]
    have e : (c14 + 10) * ((dfsList u ℓ mem).length + 1) * (u + ℓ + d + 2) ^ (c14 + 10) * (tO + 1)
        = (c14 + 10) * (((dfsList u ℓ mem).length + 1) * (u + ℓ + d + 2) ^ (c14 + 10)) * (tO + 1) := by
      ring
    rw [e]
    linarith [key.1]
  · -- space
    have hsa : size (u, ℓ, d) ≤ u + ℓ + d + 3 := by
      have h1 := size_nat_le' u
      have h2 := size_nat_le' ℓ
      have h3 := size_nat_le' d
      show size u + (size ℓ + size d) ≤ _
      omega
    have key := contFold_arith c14 (dfsList u ℓ mem).length u ℓ d own Lq.length tO S14 SO SB Sc
      (size x) (size (u, ℓ, d)) (size (contsL u ℓ d ((dfsList u ℓ mem).map sortL)))
      (contsL u ℓ d ((dfsList u ℓ mem).map sortL)).length
      ((contsL u ℓ d ((dfsList u ℓ mem).map sortL)).map fun K => tB K + 1).sum
      ((u + ℓ + d + 2) ^ (c14 + 10))
      (Nat.pow_le_pow_right (by omega) (by omega))
      (Nat.pow_le_pow_right (by omega) (by omega))
      hown hLqlen hS14 hsa (contsL_size_le u ℓ d mem) hLs_len
    have hL : size (((x, (u, ℓ, d)), contsL u ℓ d ((dfsList u ℓ mem).map sortL))) =
        size x + size (u, ℓ, d) + size (contsL u ℓ d ((dfsList u ℓ mem).map sortL)) := rfl
    have hA : size ((contsL u ℓ d ((dfsList u ℓ mem).map sortL)).length) ≤
        (contsL u ℓ d ((dfsList u ℓ mem).map sortL)).length + 1 := size_nat_le' _
    have hpl : size (x, (u, ℓ, d)) = size x + size (u, ℓ, d) := rfl
    refine le_trans (Nat.add_le_add_right (max_le_max ?_ ?_) 1) key.2.2
    · rw [hpl]
    · dsimp only
      rw [hL]
      omega

end RingCSP.Cont
