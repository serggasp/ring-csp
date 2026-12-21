module

public import RingCSP.Sparse2.PSDefs
public import RingCSP.Sparse2.KSSharp
public import RingCSP.Sparse2.PSCount
public import RingCSP.Sparse2.PSCover
public import RingCSP.ContSp.WhileRuns
public import RingCSP.Cont.KEnum
public import RingCSP.Cont.KMConts

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree RingCSP.Cont

private theorem PSFold_range_prefix {α : Type} (f : ℕ → List α) (hi : ℕ) :
    ∀ j, hi ≤ j → (List.range hi).flatMap f <+: (List.range j).flatMap f := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ j _ ih =>
    rw [List.range_succ, List.flatMap_append]
    exact ih.trans (List.prefix_append _ _)

private theorem PSFold_pref {α : Type} (f : ℕ → List α) (hi j : ℕ) (l : List α)
    (hl : l <+: f hi) (hj : hi < j) :
    (List.range hi).flatMap f ++ l <+: (List.range j).flatMap f := by
  have h1 : (List.range hi).flatMap f ++ l <+: (List.range hi).flatMap f ++ f hi :=
    (List.prefix_append_right_inj _).2 hl
  have h2 : (List.range (hi + 1)).flatMap f = (List.range hi).flatMap f ++ f hi := by
    rw [List.range_succ, List.flatMap_append]; simp
  have h3 := PSFold_range_prefix f (hi + 1) j hj
  rw [h2] at h3
  exact h1.trans h3

private theorem PSFold_sum_const {α : Type} (l : List α) (k : ℕ) :
    (l.map fun _ => k).sum = l.length * k := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

/-- The fold `psDNP` is the power `2^{14} q^{min(d, |pad|)}`. -/
private theorem PSFold_foldl_mul (q : ℕ) (l : List Unit) (a : ℕ) :
    l.foldl (fun x _ => q * x) a = q ^ l.length * a := by
  induction l generalizing a with
  | nil => simp
  | cons _ l ih => rw [List.foldl_cons, ih, List.length_cons, pow_succ]; ring

/-- `psDNP` is `psDN` when `d ≤ |pad|`. -/
theorem PSFold_dnp (pad : List Unit) (d j ρ : ℕ) (h : d ≤ pad.length) :
    psDNP pad d j ρ = psDN d j ρ := by
  unfold psDNP psDN
  rw [PSFold_foldl_mul, List.length_take, min_eq_left h]
  ring

/-- `psDNP` is `psDN` on reachable data. -/
theorem PSFold_dnp_ok (D : PSD) (hD : PSDOK D) :
    psDNP (psPad D) (psDd D) (psJ D) (psRho D) = psDN (psDd D) (psJ D) (psRho D) := by
  apply PSFold_dnp
  obtain ⟨-, -, hr1, -, -, hpad, -⟩ := hD
  have h1 : psDd D ≤ psDd D * psRho D := Nat.le_mul_of_pos_right _ hr1
  unfold psPadLen at hpad
  omega

set_option maxHeartbeats 4000000 in
theorem PSFold_runs : ∃ C : ℕ, ∀ {β γ : Type} [HasSize β] [HasSize γ]
    (B : Stepped (PSC γ × List ℕ) β) (g : γ → β → γ) (D : PSD) (acc : γ)
    (tO SO tB SB Sc : ℕ) (vB : Finset ℕ → β),
    PSDOK D → Real.logb 2 ((psDd D : ℝ) * psJ D) ≤ psRho D →
    (∀ (z : PSC γ) (q : List ℕ), z.1 = D → z.2.1 < psHL D → size z.2.2 ≤ Sc →
      q.length ≤ psRho D → (∀ y ∈ q, y < (piSets (psI D)).length) →
      (psOM (γ := γ)).Runs (z, q) tO SO (psMem D z.2.1 q.toFinset)) →
    (∀ (z : PSC γ) (L : List ℕ), z.1 = D → z.2.1 < psHL D → size z.2.2 ≤ Sc → L.Nodup →
      L.length < 2 * psRho D * psDN (psDd D) (psJ D) (psRho D) →
      (∀ y ∈ L, y < (piSets (psI D)).length) → B.Runs (z, L) tB SB (vB L.toFinset)) →
    (∀ K : Finset ℕ, K ⊆ Finset.range (piSets (psI D)).length → size (vB K) ≤ SB) →
    (∀ l, l <+: (List.range (psHL D)).flatMap (psConts D) →
      size (l.foldl (fun a K => g a (vB K)) acc) ≤ Sc) →
    ∃ T S : ℕ, (psFoldM B g).Runs (D, acc) T S
        (((List.range (psHL D)).flatMap (psConts D)).foldl (fun a K => g a (vB K)) acc) ∧
      T ≤ C * psHL D * ((psDN (psDd D) (psJ D) (psRho D) ^ psRho D + 1) ^ 2 *
          ((piSets (psI D)).length + psRho D + psDN (psDd D) (psJ D) (psRho D) + 2) ^ C * (tO + 1) +
          psDN (psDd D) (psJ D) (psRho D) ^ psRho D * (tB + 1)) + C * (psHL D + 1) ∧
      S ≤ C * (size D + SO + SB + Sc + size (psHL D) +
        ((piSets (psI D)).length + psRho D + size (psDN (psDd D) (psJ D) (psRho D)) + 2) ^ C) := by
  obtain ⟨cK, hK⟩ := KSSharp_runs
  refine ⟨2 * cK + 5, ?_⟩
  intro β γ _ _ B g D acc tO SO tB SB Sc vB hD hρ hO hB hvB hSc
  obtain ⟨-, -, hr1, -⟩ := id hD
  set H := psHL D with hHdef
  set m := (piSets (psI D)).length with hmdef
  set ρ := psRho D with hρdef
  set DN := psDN (psDd D) (psJ D) ρ with hDNdef
  set C := 2 * cK + 5 with hCdef
  have hC5 : 5 ≤ C := by omega
  have hCc : cK + 3 ≤ C := by omega
  have hCX' : ∀ X : ℕ, C * X = 2 * (cK * X) + 5 * X := fun X => by rw [hCdef]; ring
  have hsH : 1 ≤ size H := by
    show 1 ≤ H.size + 1
    omega
  have hM1 : 1 ≤ (m + ρ + size DN + 2) ^ C := Nat.one_le_pow _ _ (by omega)
  have hXsge : Sc + 2 ≤ size D + SO + SB + Sc + size H + (m + ρ + size DN + 2) ^ C := by
    omega
  have hCXge := Nat.mul_le_mul_right (size D + SO + SB + Sc + size H + (m + ρ + size DN + 2) ^ C) hC5
  have hcontS : ∀ hi, ∀ K ∈ psConts D hi, K.card < 2 * ρ * DN ∧ K ⊆ Finset.range m := by
    intro hi K hK'
    have hmem : K ∈ containers m ρ DN (psMem D hi) := by
      rw [← contsSpec_toFinset m ρ DN (psMem D hi) (PSCount_down D hi) hr1, List.mem_toFinset]
      exact hK'
    exact (container_lemma m ρ DN (psMem D hi) (PSCount_down D hi) hr1
      (PSCount_lt D hD hρ hi)).2.2 K hmem
  have hdfsL : ∀ hi, (dfsList m ρ (psMem D hi)).length < DN ^ ρ := by
    intro hi
    rw [← List.toFinset_card_of_nodup (dfsList_nodup m ρ (psMem D hi)),
      dfsList_toFinset m ρ (psMem D hi) (PSCount_down D hi)]
    exact PSCount_lt D hD hρ hi
  have hcsL : ∀ hi, (contsSpec m ρ DN (psMem D hi)).length < DN ^ ρ := fun hi =>
    lt_of_le_of_lt (contsSpec_length_le m ρ DN (psMem D hi) (PSCount_down D hi))
      (PSCount_lt D hD hρ hi)
  have hsizeP : ∀ j, j ≤ H → size (((List.range j).flatMap (psConts D)).foldl
      (fun x K => g x (vB K)) acc) ≤ Sc := fun j hj =>
    hSc _ (PSFold_range_prefix (psConts D) j H hj)
  have hinvS : ∀ (hi : ℕ) (a : γ), hi < H →
      a = ((List.range hi).flatMap (psConts D)).foldl (fun x K => g x (vB K)) acc →
      (psConts D hi).foldl (fun x K => g x (vB K)) a =
        ((List.range (hi + 1)).flatMap (psConts D)).foldl (fun x K => g x (vB K)) acc := by
    intro hi a _ ha
    rw [List.range_succ, List.flatMap_append, List.foldl_append, ← ha]
    simp
  have hstep : ∀ (hi : ℕ) (a : γ), hi < H →
      a = ((List.range hi).flatMap (psConts D)).foldl (fun x K => g x (vB K)) acc →
      ∃ T S, (psStep B g).Runs ((D, hi, a) : PSC γ) T S
          (Sum.inl (D, hi + 1, (psConts D hi).foldl (fun x K => g x (vB K)) a)) ∧
        T + 1 ≤ C * ((DN ^ ρ + 1) ^ 2 * (m + ρ + DN + 2) ^ C * (tO + 1) + DN ^ ρ * (tB + 1)) ∧
        S + 1 ≤ C * (size D + SO + SB + Sc + size H + (m + ρ + size DN + 2) ^ C) := by
    intro hi a hhi ha
    have hhi' : hi ≤ H := le_of_lt hhi
    have hsa : size a ≤ Sc := by rw [ha]; exact hsizeP hi hhi'
    have hszH : size hi ≤ size H := by
      have := Nat.size_le_size hhi'
      show hi.size + 1 ≤ H.size + 1
      omega
    have hszH1 : size (hi + 1) ≤ size H := by
      have := Nat.size_le_size (show hi + 1 ≤ H from hhi)
      show (hi + 1).size + 1 ≤ H.size + 1
      omega
    have hsnew : size ((psConts D hi).foldl (fun x K => g x (vB K)) a) ≤ Sc := by
      rw [hinvS hi a hhi ha]
      exact hsizeP (hi + 1) (show hi + 1 ≤ H from hhi)
    have hScK : ∀ l, l <+: psConts D hi →
        size (l.foldl (fun x K => g x (vB K)) ((fun x : PSC γ => x.2.2) ((D, hi, a) : PSC γ))) ≤ Sc := by
      intro l hl
      have h1 := hSc _ (PSFold_pref (psConts D) hi H l hl hhi)
      rw [List.foldl_append, ← ha] at h1
      exact h1
    have hOK : ∀ q : List ℕ, q.length ≤ ρ → (∀ y ∈ q, y < m) →
        (psOM (γ := γ)).Runs (((D, hi, a) : PSC γ), q) tO SO (psMem D hi q.toFinset) :=
      fun q hq hy => hO ((D, hi, a) : PSC γ) q rfl hhi hsa hq hy
    have hBK : ∀ K ∈ contsSpec m ρ DN (psMem D hi), ∀ L : List ℕ, L.Nodup → L.toFinset = K →
        B.Runs (((D, hi, a) : PSC γ), L) tB SB (vB K) := by
      intro K hKm L hL hLK
      subst hLK
      have hc := hcontS hi L.toFinset hKm
      exact hB ((D, hi, a) : PSC γ) L rfl hhi hsa hL
        (by rw [← List.toFinset_card_of_nodup hL]; exact hc.1)
        (fun y hy => Finset.mem_range.1 (hc.2 (List.mem_toFinset.2 hy)))
    have hvBK : ∀ K ∈ contsSpec m ρ DN (psMem D hi), size (vB K) ≤ SB :=
      fun K hK => hvB K (hcontS hi K hK).2
    obtain ⟨Tc, Sc', hrun, hT, hS⟩ := hK (psOM (γ := γ)) B g (fun x : PSC γ => x.2.2)
      ((D, hi, a) : PSC γ) m ρ DN (psMem D hi) tO SO SB Sc (fun _ => tB) vB hr1
      (PSCount_down D hi) hOK hBK hvBK hScK
    have hT2 : Tc + 3 ≤ C * ((DN ^ ρ + 1) ^ 2 * (m + ρ + DN + 2) ^ C * (tO + 1) + DN ^ ρ * (tB + 1)) := by
      have hT' := hT
      simp only [PSFold_sum_const] at hT'
      have h1 : ((dfsList m ρ (psMem D hi)).length + 1) ^ 2 * (m + ρ + DN + 2) ^ cK ≤
          (DN ^ ρ + 1) ^ 2 * (m + ρ + DN + 2) ^ C :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by have := hdfsL hi; omega) 2)
          (Nat.pow_le_pow_right (by omega) (by omega))
      have h2 : (contsSpec m ρ DN (psMem D hi)).length * (tB + 1) ≤ DN ^ ρ * (tB + 1) :=
        Nat.mul_le_mul_right _ (le_of_lt (hcsL hi))
      have hX1 : 1 ≤ (DN ^ ρ + 1) ^ 2 * (m + ρ + DN + 2) ^ C * (tO + 1) := by
        have : 0 < (DN ^ ρ + 1) ^ 2 * (m + ρ + DN + 2) ^ C * (tO + 1) := by positivity
        omega
      have hCA : (cK + 3) * ((DN ^ ρ + 1) ^ 2 * (m + ρ + DN + 2) ^ C * (tO + 1) + DN ^ ρ * (tB + 1))
          ≤ C * ((DN ^ ρ + 1) ^ 2 * (m + ρ + DN + 2) ^ C * (tO + 1) + DN ^ ρ * (tB + 1)) :=
        Nat.mul_le_mul_right _ hCc
      have hX := Nat.mul_le_mul_left cK (Nat.mul_le_mul_right (tO + 1) h1)
      have hY := Nat.mul_le_mul_left cK h2
      linarith [Nat.zero_le (DN ^ ρ * (tB + 1))]
    have hSc2 : Sc' ≤ 2 * (cK * (size D + SO + SB + Sc + size H + (m + ρ + size DN + 2) ^ C)) := by
      have hp : (m + ρ + size DN + 2) ^ cK ≤ (m + ρ + size DN + 2) ^ C :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hsx : size ((D, hi, a) : PSC γ) ≤ size D + size H + Sc := by
        have e1 : size ((D, hi, a) : PSC γ) = size D + (size hi + size a) := rfl
        omega
      have hq : size ((D, hi, a) : PSC γ) + SO + SB + Sc + (m + ρ + size DN + 2) ^ cK ≤
          2 * (size D + SO + SB + Sc + size H + (m + ρ + size DN + 2) ^ C) := by
        omega
      calc Sc' ≤ cK * (size ((D, hi, a) : PSC γ) + SO + SB + Sc + (m + ρ + size DN + 2) ^ cK) := hS
        _ ≤ cK * (2 * (size D + SO + SB + Sc + size H + (m + ρ + size DN + 2) ^ C)) :=
          Nat.mul_le_mul_left _ hq
        _ = 2 * (cK * (size D + SO + SB + Sc + size H + (m + ρ + size DN + 2) ^ C)) := by ring
    have hrun' : (contFoldSM (psOM (γ := γ)) B g fun x : PSC γ => x.2.2).Runs
        (((D, hi, a) : PSC γ), (m, ρ, psDNP (psPad D) (psDd D) (psJ D) (psRho D))) Tc Sc'
        (contFoldSpec m ρ DN (psMem D hi) vB g a) := by
      rw [PSFold_dnp_ok D hD]
      exact hrun
    have hMs := Stepped.mapIn_runs
      (f := fun s : PSC γ => (s, ((piSets (psI s.1)).length, psRho s.1,
        psDNP (psPad s.1) (psDd s.1) (psJ s.1) (psRho s.1))))
      (a := ((D, hi, a) : PSC γ)) hrun'
    have hNs := Stepped.ofFun_runs
      (fun p : PSC γ × γ => (Sum.inl (p.1.1, p.1.2.1 + 1, p.2) : PSC γ ⊕ γ))
      (((D, hi, a) : PSC γ), (psConts D hi).foldl (fun x K => g x (vB K)) a)
    have hBind := Stepped.bind_runs hMs hNs
    have hsel : (fun s : PSC γ => if s.2.1 < psHL s.1 then (Sum.inl s : PSC γ ⊕ γ) else Sum.inr s.2.2)
        ((D, hi, a) : PSC γ) = Sum.inl ((D, hi, a) : PSC γ) := by
      show (if hi < psHL D then (Sum.inl ((D, hi, a) : PSC γ) : PSC γ ⊕ γ) else Sum.inr a) = _
      simp only [show hi < psHL D from hhi, ↓reduceIte]
    have e2 : size (((D, hi, a) : PSC γ), (psConts D hi).foldl (fun x K => g x (vB K)) a) =
        size ((D, hi, a) : PSC γ) + size ((psConts D hi).foldl (fun x K => g x (vB K)) a) := rfl
    have e3 : size (Sum.inl (D, hi + 1, (psConts D hi).foldl (fun x K => g x (vB K)) a) :
        PSC γ ⊕ γ) = size D + (size (hi + 1) + size ((psConts D hi).foldl (fun x K => g x (vB K)) a)) + 1 := rfl
    have e1 : size ((D, hi, a) : PSC γ) = size D + (size hi + size a) := rfl
    have hCX := hCX' (size D + SO + SB + Sc + size H + (m + ρ + size DN + 2) ^ C)
    obtain ⟨S_s, hrunS, hSs⟩ : ∃ S, (psStep B g).Runs ((D, hi, a) : PSC γ) (Tc + 1 + 1) S
        (Sum.inl (D, hi + 1, (psConts D hi).foldl (fun x K => g x (vB K)) a)) ∧
        S + 1 ≤ C * (size D + SO + SB + Sc + size H + (m + ρ + size DN + 2) ^ C) :=
      ⟨_, by unfold psStep; exact Stepped.branch_runs_inl hsel hBind, by dsimp only; omega⟩
    exact ⟨Tc + 1 + 1, S_s, hrunS, by omega, hSs⟩
  have key : ∀ n hi (a : γ), hi + n = H →
      a = ((List.range hi).flatMap (psConts D)).foldl (fun x K => g x (vB K)) acc →
      ∃ T S, (whileM (psStep B g)).Runs ((D, hi, a) : PSC γ) T S
          (((List.range H).flatMap (psConts D)).foldl (fun x K => g x (vB K)) acc) ∧
        T ≤ C * n * ((DN ^ ρ + 1) ^ 2 * (m + ρ + DN + 2) ^ C * (tO + 1) + DN ^ ρ * (tB + 1)) +
          C * (n + 1) ∧
        S ≤ C * (size D + SO + SB + Sc + size H + (m + ρ + size DN + 2) ^ C) := by
    intro n
    induction n with
    | zero =>
      intro hi a hh ha
      have hiH : hi = H := by omega
      have ha' : a = ((List.range H).flatMap (psConts D)).foldl (fun x K => g x (vB K)) acc := by
        rw [ha, hiH]
      have hsa : size a ≤ Sc := by rw [ha']; exact hSc _ (List.prefix_refl _)
      have hnot : ¬ (hi < psHL D) := by
        show ¬ (hi < H)
        omega
      have hsel : (fun s : PSC γ => if s.2.1 < psHL s.1 then (Sum.inl s : PSC γ ⊕ γ) else Sum.inr s.2.2)
          ((D, hi, a) : PSC γ) = Sum.inr a := by
        show (if hi < psHL D then (Sum.inl ((D, hi, a) : PSC γ) : PSC γ ⊕ γ) else Sum.inr a) = _
        simp only [hnot, ↓reduceIte]
      have hrS : (psStep B g).Runs ((D, hi, a) : PSC γ) 1
          (max (size a) (size (Sum.inr a : PSC γ ⊕ γ)) + 1 + 1) (Sum.inr a) := by
        unfold psStep
        exact Stepped.branch_runs_inr hsel (Stepped.ofFun_runs (Sum.inr : γ → PSC γ ⊕ γ) a)
      have esum : size (Sum.inr a : PSC γ ⊕ γ) = size a + 1 := rfl
      obtain ⟨S2, hrW, hS2⟩ : ∃ S2, (whileM (psStep B g)).Runs ((D, hi, a) : PSC γ) (1 + 1) S2 a ∧
          S2 ≤ size a + 4 :=
        ⟨_, whileM_stop (psStep B g) hrS, by omega⟩
      refine ⟨1 + 1, S2, ?_, ?_, ?_⟩
      · rw [← ha']
        exact hrW
      · simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add, Nat.mul_one]
        omega
      · omega
    | succ n ih =>
      intro hi a hh ha
      have hhi : hi < H := by omega
      obtain ⟨T1, S1, hrun1, hT1, hS1⟩ := hstep hi a hhi ha
      obtain ⟨T2, S2, hrun2, hT2, hS2⟩ :=
        ih (hi + 1) ((psConts D hi).foldl (fun x K => g x (vB K)) a) (by omega)
          (hinvS hi a hhi ha)
      refine ⟨T1 + 1 + T2, max (S1 + 1) S2, whileM_cont (psStep B g) hrun1 hrun2, ?_, ?_⟩
      · have e1 : C * (n + 1) * ((DN ^ ρ + 1) ^ 2 * (m + ρ + DN + 2) ^ C * (tO + 1) + DN ^ ρ * (tB + 1))
            = C * n * ((DN ^ ρ + 1) ^ 2 * (m + ρ + DN + 2) ^ C * (tO + 1) + DN ^ ρ * (tB + 1))
              + C * ((DN ^ ρ + 1) ^ 2 * (m + ρ + DN + 2) ^ C * (tO + 1) + DN ^ ρ * (tB + 1)) := by
          ring
        have e2 : C * (n + 1 + 1) = C * (n + 1) + C := by ring
        omega
      · exact max_le hS1 hS2
  obtain ⟨T, S, hrun, hT, hS⟩ := key H 0 acc (by simp) (by simp)
  exact ⟨T, S, Stepped.mapIn_runs hrun, hT, hS⟩

end RingCSP.Sparse2
