module

public import RingCSP.Circ.Split
public import RingCSP.Circ.Shape

@[expose] public section

namespace RingCSP.Circ

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCircuits Groundwork

theorem M5_getD_map (L : List ℕ) (f : ℕ → List ℕ) (t : ℕ) (ht : t < L.length) :
    (L.map f).getD t [] = f (L.getD t 0) := by
  have ht' : t < (L.map f).length := by simpa using ht
  rw [List.getD_eq_getElem _ _ ht', List.getD_eq_getElem _ _ ht, List.getElem_map]

theorem M5_len {α : Type} (C : Circ α) :
    (cScopes C).length = (keptG C).length + (actQ C).length + (actQ C).length := by
  unfold cScopes
  simp [Nat.add_assoc]

theorem M5_getD_kept {α : Type} (C : Circ α) (c : ℕ) (h : c < (keptG C).length) :
    (cScopes C).getD c [] = gateScope C ((keptG C).getD c 0) := by
  unfold cScopes
  have hA : c < ((keptG C).map (gateScope C) ++ (actQ C).map (fun i => [segBase C i])).length := by
    simp only [List.length_append, List.length_map]; omega
  have hB : c < ((keptG C).map (gateScope C)).length := by
    simp only [List.length_map]; omega
  rw [List.getD_append _ _ _ _ hA, List.getD_append _ _ _ _ hB, M5_getD_map _ _ _ h]

theorem M5_getD_act {α : Type} (C : Circ α) (c : ℕ) (h1 : (keptG C).length ≤ c)
    (h2 : c < (keptG C).length + (actQ C).length) :
    (cScopes C).getD c [] = [segBase C ((actQ C).getD (c - (keptG C).length) 0)] := by
  unfold cScopes
  have hA : c < ((keptG C).map (gateScope C) ++ (actQ C).map (fun i => [segBase C i])).length := by
    simp only [List.length_append, List.length_map]; omega
  have hB : ((keptG C).map (gateScope C)).length ≤ c := by
    simp only [List.length_map]; omega
  have hC : c - (keptG C).length < (actQ C).length := by omega
  rw [List.getD_append _ _ _ _ hA, List.getD_append_right _ _ _ _ hB]
  simp only [List.length_map]
  rw [M5_getD_map _ _ _ hC]

theorem M5_getD_last {α : Type} (C : Circ α) (c : ℕ) (h1 : (keptG C).length + (actQ C).length ≤ c)
    (h2 : c < (keptG C).length + (actQ C).length + (actQ C).length) :
    (cScopes C).getD c [] = [segBase C ((actQ C).getD (c - ((keptG C).length + (actQ C).length)) 0)
      + tcnt C ((actQ C).getD (c - ((keptG C).length + (actQ C).length)) 0)] := by
  unfold cScopes
  have hB : ((keptG C).map (gateScope C) ++ (actQ C).map (fun i => [segBase C i])).length ≤ c := by
    simp only [List.length_append, List.length_map]; omega
  have hC : c - ((keptG C).length + (actQ C).length) < (actQ C).length := by omega
  rw [List.getD_append_right _ _ _ _ hB]
  simp only [List.length_append, List.length_map]
  rw [M5_getD_map _ _ _ hC]

/-- The in-range form of `cVal_congr`: constraint indices below `(cScopes C).length`. -/
theorem M5_cVal_lt (R : Type) [CommRing R] (C : Circ R) (c : ℕ) (hc : c < (cScopes C).length)
    (σ σ' : ℕ → Bool) (h : ∀ v ∈ (cScopes C).getD c [], σ v = σ' v) :
    cVal R C c σ = cVal R C c σ' := by
  have hlen := M5_len C
  unfold cVal
  by_cases h1 : c < (keptG C).length
  · rw [M5_getD_kept C c h1] at h
    generalize (keptG C).getD c 0 = j at h ⊢
    have hin : ∀ q ∈ (gateAt C j).qubits, σ (inSeg C j q) = σ' (inSeg C j q) := fun q hq =>
      h _ (by unfold gateScope; exact List.mem_append_left _ (List.mem_map_of_mem hq))
    have hout : ∀ q ∈ (gateAt C j).qubits, σ (outSeg C j q) = σ' (outSeg C j q) := fun q hq =>
      h _ (by unfold gateScope; exact List.mem_append_right _ (List.mem_map_of_mem hq))
    have hl1 : locIn C j σ = locIn C j σ' := by
      unfold locIn; congr 1; apply List.map_congr_left; intro q hq
      show (if σ (inSeg C j q) then 1 else 0) = (if σ' (inSeg C j q) then 1 else 0)
      rw [hin q hq]
    have hl2 : locOut C j σ = locOut C j σ' := by
      unfold locOut; congr 1; apply List.map_congr_left; intro q hq
      show (if σ (outSeg C j q) then 1 else 0) = (if σ' (outSeg C j q) then 1 else 0)
      rw [hout q hq]
    simp only [if_pos h1, hl1, hl2]
  · by_cases h2 : c < (keptG C).length + (actQ C).length
    · rw [M5_getD_act C c (by omega) h2] at h
      have hv := h _ (List.mem_singleton_self _)
      simp only [if_neg h1, if_pos h2, hv]
    · have h3 : c < (keptG C).length + (actQ C).length + (actQ C).length := by omega
      rw [M5_getD_last C c (by omega) h3] at h
      have hv := h _ (List.mem_singleton_self _)
      have e : c - (keptG C).length - (actQ C).length
          = c - ((keptG C).length + (actQ C).length) := by omega
      simp only [if_neg h1, if_neg h2, e, hv]

theorem M5_act {α : Type} (C : Circ α) (i : ℕ) (h : 1 ≤ tcnt C i) : i ∈ actQ C := by
  have h' : 0 < (occList C i).length := h
  obtain ⟨j, hj⟩ := List.exists_mem_of_length_pos h'
  obtain ⟨hlt, hq⟩ := (M4_mem_occList C i j).1 hj
  exact (M4_mem_actQ C i).2 ⟨gateAt C j, M4_gateAt_mem C j hlt, hq⟩

theorem M5_occ_pw {α : Type} (C : Circ α) (i : ℕ) : (occList C i).Pairwise (· < ·) := by
  unfold occList
  exact List.Pairwise.filter _ List.pairwise_lt_range

theorem M5_cnt (j : ℕ) : ∀ L : List ℕ, L.Pairwise (· < ·) → j ∈ L →
    (L.filter (fun x => decide (x < j + 1))).length = L.idxOf j + 1 ∧
      (L.filter (fun x => decide (x < j))).length = L.idxOf j := by
  intro L
  induction L with
  | nil => intro _ hj; simp at hj
  | cons a l ih =>
    intro hp hj
    have hpa : ∀ b ∈ l, a < b := (List.pairwise_cons.1 hp).1
    have hpl : l.Pairwise (· < ·) := (List.pairwise_cons.1 hp).2
    rcases List.mem_cons.1 hj with h | hjl
    · rw [h]
      have hf1 : l.filter (fun x => decide (x < a + 1)) = [] :=
        List.filter_eq_nil_iff.2 (fun b hb => by
          have := hpa b hb; simp only [decide_eq_true_eq]; omega)
      have hf0 : l.filter (fun x => decide (x < a)) = [] :=
        List.filter_eq_nil_iff.2 (fun b hb => by
          have := hpa b hb; simp only [decide_eq_true_eq]; omega)
      constructor
      · rw [List.filter_cons_of_pos (p := fun x => decide (x < a + 1)) (a := a) (by simp),
          List.length_cons, hf1, List.idxOf_cons_self, List.length_nil]
      · rw [List.filter_cons_of_neg (p := fun x => decide (x < a)) (a := a) (by simp),
          hf0, List.idxOf_cons_self, List.length_nil]
    · have hlt : a < j := hpa j hjl
      have hne : a ≠ j := by omega
      have ih' := ih hpl hjl
      constructor
      · rw [List.filter_cons_of_pos (p := fun x => decide (x < j + 1)) (a := a)
            (by simp only [decide_eq_true_eq]; omega),
          List.length_cons, ih'.1, List.idxOf_cons_ne _ hne]
      · rw [List.filter_cons_of_pos (p := fun x => decide (x < j)) (a := a)
            (by simp only [decide_eq_true_eq]; omega),
          List.length_cons, ih'.2, List.idxOf_cons_ne _ hne]

theorem M5_bitAt {α : Type} (C : Circ α) (hC : C.Shape) (σ : ℕ → Bool) (k j : ℕ)
    (hj : j < C.gates.length) (q : ℕ) (hq : q ∈ (gateAt C j).qubits) :
    bitAt (pathOf C σ k) q =
      if σ (segBase C q + ((occList C q).filter fun j' => decide (j' < k)).length) then 1 else 0 := by
  have hqn : q < C.n := (hC.2.2 _ (M4_gateAt_mem C j hj)).2.1 q hq
  have htc : 1 ≤ tcnt C q := by
    unfold tcnt
    exact List.length_pos_of_mem ((M4_mem_occList C q j).2 ⟨hj, hq⟩)
  unfold bitAt
  rw [dif_pos hqn]
  unfold pathOf
  rw [if_pos htc]

-- Planner fix: `hc` added (false without it: no gates, x = [false], y = [true], c = 0).
theorem cVal_congr (R : Type) [CommRing R] (C : Circ R) (c : ℕ) (hc : c < (cScopes C).length)
    (σ σ' : ℕ → Bool)
    (h : ∀ v ∈ (cScopes C).getD c [], σ v = σ' v) : cVal R C c σ = cVal R C c σ' :=
  M5_cVal_lt R C c hc σ σ' h

theorem cFns_segAsg (R : Type) [CommRing R] (C : Circ R) (φ : (cShape C).FullAssign)
    (c : Fin (cShape C).m) : cFns R C c (fun x => φ x) = cVal R C c.val (segAsg C φ) := by
  unfold cFns
  apply M5_cVal_lt R C c.val c.isLt
  intro v hv
  by_cases h : v < (cShape C).n
  · have hx : (⟨v, h⟩ : Fin (cShape C).n) ∈ (cShape C).scope c :=
      (M4_mem_scope C c ⟨v, h⟩).2 hv
    simp [asgOf, segAsg, h, hx]
  · simp [asgOf, segAsg, h]

theorem pathOf_zero {R : Type} [CommRing R] (C : Circ R) (hC : C.Shape) (σ : ℕ → Bool)
    (hx : ∀ i ∈ actQ C, σ (segBase C i) = C.x.getD i false) :
    pathOf C σ 0 = basisOf C.n C.x := by
  funext i
  unfold basisOf pathOf
  by_cases htc : 1 ≤ tcnt C i.val
  · have hf : (occList C i.val).filter (fun j' => decide (j' < 0)) = [] :=
      List.filter_eq_nil_iff.2 (fun a _ => by simp)
    rw [if_pos htc, hf]
    simpa using hx _ (M5_act C i.val htc)
  · rw [if_neg htc]

theorem pathOf_last {R : Type} [CommRing R] (C : Circ R) (hC : C.Shape) (σ : ℕ → Bool)
    (hidle : idleOK C = true)
    (hy : ∀ i ∈ actQ C, σ (segBase C i + tcnt C i) = C.y.getD i false) :
    pathOf C σ C.gates.length = basisOf C.n C.y := by
  funext i
  unfold basisOf pathOf
  by_cases htc : 1 ≤ tcnt C i.val
  · have hf : (occList C i.val).filter (fun j' => decide (j' < C.gates.length)) = occList C i.val :=
      List.filter_eq_self.2 (fun a ha => by simpa using ((M4_mem_occList C i.val a).1 ha).1)
    rw [if_pos htc, hf]
    exact hy _ (M5_act C i.val htc)
  · have hn : i.val ∉ actQ C := fun h => htc (M4_tcnt_pos C _ h)
    have hxl : C.x.length = C.n := hC.1
    have hyl : C.y.length = C.n := hC.2.1
    have hmax : i.val < max C.x.length C.y.length := by
      have := i.isLt; omega
    have hid := hidle
    unfold idleOK at hid
    rw [List.all_eq_true] at hid
    have hmem := hid i.val (List.mem_range.2 hmax)
    have hc : (actQ C).contains i.val = false := by simpa using hn
    rw [if_neg htc]
    rw [hc, Bool.false_or] at hmem
    exact beq_iff_eq.1 hmem

theorem pathOf_step {R : Type} [CommRing R] (C : Circ R) (hC : C.Shape) (σ : ℕ → Bool) (j : ℕ)
    (hj : j < C.gates.length) :
    (∀ i : Fin C.n, (i : ℕ) ∉ (gateAt C j).qubits → pathOf C σ (j + 1) i = pathOf C σ j i) ∧
      localIdx (gateAt C j).qubits (pathOf C σ j) = locIn C j σ ∧
      localIdx (gateAt C j).qubits (pathOf C σ (j + 1)) = locOut C j σ := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hnot : j ∉ occList C i.val := fun h => hi ((M4_mem_occList C i.val j).1 h).2
    have hf : (occList C i.val).filter (fun j' => decide (j' < j + 1)) =
        (occList C i.val).filter (fun j' => decide (j' < j)) := by
      apply List.filter_congr
      intro x hx
      have hxj : x ≠ j := fun h => hnot (h ▸ hx)
      simp only [decide_eq_decide]
      constructor <;> intro hh <;> omega
    unfold pathOf
    by_cases htc : 1 ≤ tcnt C i.val
    · rw [if_pos htc, if_pos htc, hf]
    · rw [if_neg htc, if_neg htc]
  · unfold localIdx locIn
    congr 1
    apply List.map_congr_left
    intro q hq
    show bitAt (pathOf C σ j) q = if σ (inSeg C j q) then 1 else 0
    unfold inSeg
    rw [M5_bitAt C hC σ j j hj q hq,
      (M5_cnt j (occList C q) (M5_occ_pw C q) ((M4_mem_occList C q j).2 ⟨hj, hq⟩)).2]
  · unfold localIdx locOut
    congr 1
    apply List.map_congr_left
    intro q hq
    show bitAt (pathOf C σ (j + 1)) q = if σ (outSeg C j q) then 1 else 0
    unfold outSeg inSeg
    rw [M5_bitAt C hC σ (j + 1) j hj q hq,
      (M5_cnt j (occList C q) (M5_occ_pw C q) ((M4_mem_occList C q j).2 ⟨hj, hq⟩)).1, Nat.add_assoc]

end RingCSP.Circ
