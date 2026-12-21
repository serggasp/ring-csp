module

public import RingCSP.Cont.TDefs
public import RingCSP.Cont.SCEta

@[expose] public section

namespace RingCSP.Cont

open Finset RingCSPSpecCont

private lemma t03_getD_flatMap_pair {α : Type} (f : α → List α) (hf : ∀ x, (f x).length = 2)
    (L : List α) (i : ℕ) (hi : i < L.length) (d : α) :
    (L.flatMap f).getD (2 * i) d = (f (L.getD i d)).getD 0 d ∧
      (L.flatMap f).getD (2 * i + 1) d = (f (L.getD i d)).getD 1 d := by
  induction L generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      simp only [Nat.mul_zero, List.getD_cons_zero, Nat.zero_add]
      constructor
      · rw [List.getD_append _ _ _ _ (by rw [hf]; norm_num)]
      · rw [List.getD_append _ _ _ _ (by rw [hf]; norm_num)]
    | succ j =>
      have hj : j < xs.length := by simpa using hi
      have ih' := ih j hj
      have e1 : 2 * (j + 1) = 2 + 2 * j := by ring
      have e2 : 2 * (j + 1) + 1 = 2 + (2 * j + 1) := by ring
      simp only [List.getD_cons_succ]
      constructor
      · rw [e1, List.getD_append_right _ _ _ _ (by rw [hf]; omega)]
        simp only [hf, Nat.add_sub_cancel_left]
        exact ih'.1
      · rw [e2, List.getD_append_right _ _ _ _ (by rw [hf]; omega)]
        simp only [hf]
        have : 2 + (2 * j + 1) - 2 = 2 * j + 1 := by omega
        rw [this]
        exact ih'.2

private lemma t03_length_flatMap_range {α : Type} (g : ℕ → List α) (L : ℕ) (hg : ∀ i, (g i).length = L)
    (n : ℕ) : ((List.range n).flatMap g).length = n * L := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [hg]
    ring

private lemma t03_getD_flatMap_range {α : Type} (g : ℕ → List α) (L : ℕ) (hg : ∀ i, (g i).length = L)
    (n i j : ℕ) (hi : i < n) (hj : j < L) (d : α) :
    ((List.range n).flatMap g).getD (i * L + j) d = (g i).getD j d := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hlen := t03_length_flatMap_range g L hg n
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · rw [List.getD_append _ _ _ _ (by rw [hlen]; nlinarith)]
      exact ih h
    · subst h
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]; nlinarith), hlen]
      congr 1
      omega

private lemma t03_nodup_flatMap {α β : Type} (l : List α) (f : α → List β) (hl : l.Nodup)
    (hf : ∀ x ∈ l, (f x).Nodup) (hd : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → ∀ b ∈ f x, b ∉ f y) :
    (l.flatMap f).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨hf, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ hl
  intro a b ha hb hab
  exact List.disjoint_left.2 fun c hc hc' => hd a ha b hb (fun h => by
    subst h; exact (hab rfl).elim) c hc hc'

private lemma t03_tri_length_succ (δ ℓ : ℕ) :
    (tri δ (ℓ + 1)).length = 2 * (tri δ ℓ).length := by
  show ((tri δ ℓ).flatMap _).length = _
  rw [List.length_flatMap]
  simp [mul_comm]

theorem tri_getD (δ ℓ : ℕ) (hℓ : ℓ < δ) :
    (tri δ ℓ).length = 2 ^ ℓ ∧ ∀ i < 2 ^ ℓ, (tri δ ℓ).getD i (0, 0, 0) =
      (i * 2 ^ (δ - ℓ), i * 2 ^ (δ - ℓ) + 2 ^ (δ - ℓ - 1), (i + 1) * 2 ^ (δ - ℓ)) := by
  induction ℓ with
  | zero =>
    refine ⟨by simp [tri], fun i hi => ?_⟩
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    simp [tri]
  | succ ℓ ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    obtain ⟨k, hk⟩ : ∃ k, δ = ℓ + 2 + k := ⟨δ - (ℓ + 2), by omega⟩
    have e1 : δ - ℓ = k + 2 := by omega
    have e2 : δ - (ℓ + 1) = k + 1 := by omega
    have e3 : δ - (ℓ + 1) - 1 = k := by omega
    have e4 : δ - ℓ - 1 = k + 1 := by omega
    rw [e1, show k + 2 - 1 = k + 1 from rfl] at ih2
    have h4 : (2 : ℕ) ^ (k + 2) = 4 * 2 ^ k := by ring
    have h2 : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [h4, h2] at ih2
    have hf : ∀ t : ℕ × ℕ × ℕ, ((fun t : ℕ × ℕ × ℕ => [(t.1, (t.1 + t.2.1) / 2, t.2.1),
        (t.2.1, (t.2.1 + t.2.2) / 2, t.2.2)]) t).length = 2 := fun t => rfl
    refine ⟨?_, fun i hi => ?_⟩
    · rw [t03_tri_length_succ, ih1, pow_succ]
      ring
    · rw [e2, show k + 1 - 1 = k from rfl, h2]
      rw [pow_succ] at hi
      obtain ⟨j, rfl | rfl⟩ : ∃ j, i = 2 * j ∨ i = 2 * j + 1 := ⟨i / 2, by omega⟩
      · have hj : j < 2 ^ ℓ := by omega
        show ((tri δ ℓ).flatMap _).getD (2 * j) _ = _
        rw [(t03_getD_flatMap_pair _ hf (tri δ ℓ) j (by rw [ih1]; exact hj) _).1, ih2 j hj]
        simp only [List.getD_cons_zero, Prod.mk.injEq]
        exact ⟨by ring, Nat.div_eq_of_eq_mul_left (by norm_num) (by ring), by ring⟩
      · have hj : j < 2 ^ ℓ := by omega
        show ((tri δ ℓ).flatMap _).getD (2 * j + 1) _ = _
        rw [(t03_getD_flatMap_pair _ hf (tri δ ℓ) j (by rw [ih1]; exact hj) _).2, ih2 j hj]
        simp only [List.getD_cons_succ, List.getD_cons_zero, Prod.mk.injEq]
        exact ⟨by ring, Nat.div_eq_of_eq_mul_left (by norm_num) (by ring), by ring⟩

theorem bList_getD (δ z ℓ p q : ℕ) (hℓ : ℓ < δ) (hp : p < z) (hq : q < z) :
    (bList δ z).length = δ * z * z ∧ (bList δ z).getD (bIdx z ℓ p q) (0, 0, 0) = (ℓ, p, q) ∧
      (bList δ z).Nodup := by
  have hg' : ∀ ℓ' : ℕ, ∀ p' : ℕ, ((List.range z).map fun q' => (ℓ', p', q')).length = z :=
    fun _ _ => by simp
  have hg : ∀ ℓ' : ℕ, ((List.range z).flatMap fun p' => (List.range z).map fun q' =>
      (ℓ', p', q')).length = z * z := fun ℓ' => by
    rw [t03_length_flatMap_range _ z (fun p' => hg' ℓ' p') z]
  have hbl : bList δ z = (List.range δ).flatMap fun ℓ' => (List.range z).flatMap fun p' =>
      (List.range z).map fun q' => (ℓ', p', q') := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hbl, t03_length_flatMap_range _ (z * z) hg δ, mul_assoc]
  · have hidx : bIdx z ℓ p q = ℓ * (z * z) + (p * z + q) := by unfold bIdx; ring
    have hj : p * z + q < z * z := by nlinarith
    have hA := t03_getD_flatMap_range (fun ℓ' => (List.range z).flatMap fun p' =>
      (List.range z).map fun q' => (ℓ', p', q')) (z * z) hg δ ℓ (p * z + q) hℓ hj (0, 0, 0)
    have hB := t03_getD_flatMap_range (fun p' => (List.range z).map fun q' => (ℓ, p', q')) z
      (fun p' => hg' ℓ p') z p q hp hq (0, 0, 0)
    rw [hbl, hidx, hA, hB]
    simp [List.getD_eq_getElem?_getD, hq]
  · have hnd_in : ∀ ℓ' : ℕ, ((List.range z).flatMap fun p' => (List.range z).map fun q' =>
        (ℓ', p', q')).Nodup := by
      intro ℓ'
      refine t03_nodup_flatMap _ _ (List.nodup_range) (fun p' _ => ?_) ?_
      · refine List.Nodup.map (f := fun q' => (ℓ', p', q')) ?_ (List.nodup_range)
        intro a b h
        simpa using h
      · intro x _ y _ hxy b hb hb'
        simp only [List.mem_map, List.mem_range] at hb hb'
        obtain ⟨a, _, rfl⟩ := hb
        obtain ⟨c, _, h2⟩ := hb'
        exact hxy (congrArg (fun t => t.2.1) h2.symm)
    rw [hbl]
    refine t03_nodup_flatMap _ _ (List.nodup_range) (fun ℓ' _ => hnd_in ℓ') ?_
    intro x _ y _ hxy b hb hb'
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hb hb'
    obtain ⟨p1, _, q1, _, h1⟩ := hb
    obtain ⟨p2, _, q2, _, h2⟩ := hb'
    exact hxy (congrArg (fun t => t.1) (h1.trans h2.symm))

theorem tDom_nodup (G : Digraph) (ℓ p q : ℕ) : (tDom G ℓ p q).Nodup := by
  unfold tDom
  refine t03_nodup_flatMap _ _ (List.nodup_range) (fun u _ => ?_) ?_
  · refine t03_nodup_flatMap _ _ (List.nodup_range) (fun v _ => ?_) ?_
    · refine List.Nodup.map (f := fun w => (u, v, w)) ?_ (List.Nodup.filter _ List.nodup_range)
      intro a b h
      simpa using h
    · intro x _ y _ hxy b hb hb'
      simp only [List.mem_map, List.mem_filter] at hb hb'
      obtain ⟨a, _, h1⟩ := hb
      obtain ⟨c, _, h2⟩ := hb'
      exact hxy (congrArg (fun t => t.2.1) (h1.trans h2.symm))
  · intro x _ y _ hxy b hb hb'
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter] at hb hb'
    obtain ⟨v1, _, w1, _, h1⟩ := hb
    obtain ⟨v2, _, w2, _, h2⟩ := hb'
    exact hxy (congrArg (fun t => t.1) (h1.trans h2.symm))

private lemma t03_S_succ_ge {α : Type} (L : List α) (f : α → ℕ) (k : ℕ) :
    ((L.take k).map f).sum ≤ ((L.take (k + 1)).map f).sum := by
  rw [List.take_succ]
  simp only [List.map_append, List.sum_append]
  omega

private lemma t03_S_mono {α : Type} (L : List α) (f : α → ℕ) (k k' : ℕ) (h : k ≤ k') :
    ((L.take k).map f).sum ≤ ((L.take k').map f).sum := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [show k + (d + 1) = (k + d) + 1 from by ring]
    exact le_trans ih (t03_S_succ_ge L f _)

private lemma t03_S_succ_eq {α : Type} (L : List α) (f : α → ℕ) (k : ℕ) (hk : k < L.length) :
    ((L.take (k + 1)).map f).sum = ((L.take k).map f).sum + f (L[k]) := by
  rw [List.take_succ, List.getElem?_eq_getElem hk]
  simp only [Option.toList_some, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  omega

theorem bOff_disjoint (G : Digraph) (r : List ℕ) (b b' : ℕ × ℕ × ℕ)
    (hb : b ∈ bList (tDelta G.n) (tZ G.n)) (hb' : b' ∈ bList (tDelta G.n) (tZ G.n)) :
    bOff G r b + bBits G r b ≤ tNv G r ∧
      (b ≠ b' → bOff G r b + bBits G r b ≤ bOff G r b' ∨ bOff G r b' + bBits G r b' ≤ bOff G r b) := by
  set L := bList (tDelta G.n) (tZ G.n) with hLdef
  -- index of a block in the list
  have hK : ∀ c ∈ L, bIdx (tZ G.n) c.1 c.2.1 c.2.2 < L.length ∧
      L.getD (bIdx (tZ G.n) c.1 c.2.1 c.2.2) (0, 0, 0) = c := by
    intro c hc
    simp only [hLdef, bList, List.mem_flatMap, List.mem_range, List.mem_map] at hc
    obtain ⟨ℓ, hℓ, p, hp, q, hq, rfl⟩ := hc
    obtain ⟨hlen, hget, _⟩ := bList_getD (tDelta G.n) (tZ G.n) ℓ p q hℓ hp hq
    dsimp only
    refine ⟨?_, hget⟩
    rw [← hLdef] at hlen
    have h1 : ℓ + 1 ≤ tDelta G.n := hℓ
    have h2 : bIdx (tZ G.n) ℓ p q < (ℓ + 1) * tZ G.n * tZ G.n := by
      unfold bIdx
      nlinarith
    have h3 : (ℓ + 1) * tZ G.n * tZ G.n ≤ tDelta G.n * tZ G.n * tZ G.n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
    omega
  have hS : bOff G r b = ((L.take (bIdx (tZ G.n) b.1 b.2.1 b.2.2)).map (bBits G r)).sum := rfl
  have hbin : ∀ c ∈ L, bOff G r c + bBits G r c = ((L.take (bIdx (tZ G.n) c.1 c.2.1 c.2.2 + 1)).map (bBits G r)).sum := by
    intro c hc
    obtain ⟨hlt, hget⟩ := hK c hc
    have heq : L[bIdx (tZ G.n) c.1 c.2.1 c.2.2] = c := by
      rw [← List.getD_eq_getElem _ _ hlt]
      exact hget
    rw [t03_S_succ_eq L (bBits G r) _ hlt, heq]
    rfl
  have htot : tNv G r = ((L.take L.length).map (bBits G r)).sum := by
    simp [tNv, hLdef]
  constructor
  · rw [hbin b hb, htot]
    obtain ⟨hlt, _⟩ := hK b hb
    exact t03_S_mono L (bBits G r) _ _ hlt
  · intro hne
    have hbb : bIdx (tZ G.n) b.1 b.2.1 b.2.2 ≠ bIdx (tZ G.n) b'.1 b'.2.1 b'.2.2 := by
      intro heq
      apply hne
      obtain ⟨hlt, hget⟩ := hK b hb
      obtain ⟨_, hget'⟩ := hK b' hb'
      rw [← hget, ← hget', heq]
    rw [hbin b hb, hbin b' hb', hS]
    rcases Nat.lt_or_gt_of_ne hbb with h | h
    · left
      exact t03_S_mono L (bBits G r) _ _ h
    · right
      exact t03_S_mono L (bBits G r) _ _ h

private lemma t03_bSet_congr (G : Digraph) (r : List ℕ) (φ ψ : ℕ → ℕ) (b : ℕ × ℕ × ℕ)
    (h : ∀ i < bBits G r b, φ (bOff G r b + i) = ψ (bOff G r b + i)) :
    bSet G r φ b = bSet G r ψ b := by
  have hv : bVal G r φ b = bVal G r ψ b := by
    unfold bVal
    congr 1
    apply List.map_congr_left
    intro i hi
    exact h i (List.mem_range.1 hi)
  unfold bSet
  rw [hv]

private lemma t03_mem_bList (δ z ℓ p q : ℕ) (hℓ : ℓ < δ) (hp : p < z) (hq : q < z) :
    (ℓ, p, q) ∈ bList δ z := by
  obtain ⟨hlen, hget, _⟩ := bList_getD δ z ℓ p q hℓ hp hq
  have hi : bIdx z ℓ p q < (bList δ z).length := by
    have h2 : bIdx z ℓ p q < δ * z * z := by
      unfold bIdx
      have h1 : ℓ + 1 ≤ δ := hℓ
      have h2 : (ℓ * z + p) * z + q < (ℓ + 1) * z * z := by nlinarith
      have h3 : (ℓ + 1) * z * z ≤ δ * z * z := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
      omega
    omega
  rw [← hget, List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem _

private lemma t03_tZ_pos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ tZ n := by
  unfold tZ
  cases hf : (List.range (n + 1)).find? (fun z => decide (n ≤ z ^ 3)) with
  | none => simpa [hf] using hn
  | some z =>
    have hz := List.find?_some hf
    simp only [decide_eq_true_eq] at hz
    simp only [Option.getD_some]
    rcases Nat.eq_zero_or_pos z with h0 | hpos
    · subst h0; simp at hz; omega
    · exact hpos

private lemma t03_tDom_nil (G : Digraph) (ℓ p q : ℕ) (hpq : tZ G.n ≤ p ∨ tZ G.n ≤ q) :
    tDom G ℓ p q = [] := by
  by_cases hn : G.n = 0
  · simp [tDom, hn]
  · have hz := t03_tZ_pos G.n (by omega)
    unfold tDom
    rw [List.flatMap_eq_nil_iff]
    have hempty : ∀ v ∈ List.range G.n, ∀ w ∈ List.range G.n,
        ¬ (v % tZ G.n = p ∧ w % tZ G.n = q) := by
      intro v _ w _ ⟨h1, h2⟩
      have := Nat.mod_lt v (show 0 < tZ G.n by omega)
      have := Nat.mod_lt w (show 0 < tZ G.n by omega)
      omega
    intro u _
    rw [List.flatMap_eq_nil_iff]
    intro v hv
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro w hw h
    simp only [decide_eq_true_eq] at h
    exact hempty v hv w hw ⟨h.1, h.2.1⟩

private lemma t03_bBits_zero (G : Digraph) (r : List ℕ) (ℓ p q : ℕ)
    (hpq : tZ G.n ≤ p ∨ tZ G.n ≤ q) : bBits G r (ℓ, p, q) = 0 := by
  unfold bBits
  rw [t03_tDom_nil G ℓ p q hpq]
  unfold blkBits
  generalize rAt (tZ G.n) r ℓ p q = c
  cases c <;> simp

private lemma t03_flatMap_congr {α β : Type} (l : List α) (f g : α → List β)
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  unfold List.flatMap
  congr 1
  exact List.map_congr_left h

theorem cval_congr (G : Digraph) (r : List ℕ) (φ ψ : ℕ → ℕ) (h : ℕ)
    (hφψ : ∀ x ∈ tScope G r h, φ x = ψ x) : cval G r φ h = cval G r ψ h := by
  have hA : ∀ b ∈ scBlocks G h, bSet G r φ b = bSet G r ψ b := by
    intro b hb
    apply t03_bSet_congr
    intro i hi
    apply hφψ
    unfold tScope
    exact List.mem_flatMap.2 ⟨b, hb, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩⟩
  have hR : ∀ ℓ p q, ℓ < tDelta G.n → p < tZ G.n → q < tZ G.n → (p = h ∨ q = h) →
      bSet G r φ (ℓ, p, q) = bSet G r ψ (ℓ, p, q) := by
    intro ℓ p q hℓ hp hq hpq
    apply hA
    unfold scBlocks
    exact List.mem_filter.2 ⟨t03_mem_bList _ _ ℓ p q hℓ hp hq, by simpa using hpq⟩
  -- blocks `(ℓ, p, h)` and `(ℓ, h, q)` agree
  have hY : ∀ ℓ, ℓ < tDelta G.n → (List.range (tZ G.n)).flatMap (fun p => (bSet G r φ (ℓ, p, h)).getD []) =
      (List.range (tZ G.n)).flatMap (fun p => (bSet G r ψ (ℓ, p, h)).getD []) := by
    intro ℓ hℓ
    apply t03_flatMap_congr
    intro p hp
    have hp' := List.mem_range.1 hp
    by_cases hh : h < tZ G.n
    · rw [hR ℓ p h hℓ hp' hh (Or.inr rfl)]
    · have hz : tZ G.n ≤ h := by omega
      rw [t03_bSet_congr G r φ ψ (ℓ, p, h)]
      intro i hi
      rw [t03_bBits_zero G r ℓ p h (Or.inr hz)] at hi
      omega
  have hM : ∀ ℓ, ℓ < tDelta G.n → (List.range (tZ G.n)).flatMap (fun q => (bSet G r φ (ℓ, h, q)).getD []) =
      (List.range (tZ G.n)).flatMap (fun q => (bSet G r ψ (ℓ, h, q)).getD []) := by
    intro ℓ hℓ
    apply t03_flatMap_congr
    intro q hq
    have hq' := List.mem_range.1 hq
    by_cases hh : h < tZ G.n
    · rw [hR ℓ h q hℓ hh hq' (Or.inl rfl)]
    · have hz : tZ G.n ≤ h := by omega
      rw [t03_bSet_congr G r φ ψ (ℓ, h, q)]
      intro i hi
      rw [t03_bBits_zero G r ℓ h q (Or.inl hz)] at hi
      omega
  have hδ : 0 < tDelta G.n := by unfold tDelta; omega
  unfold cval
  dsimp only
  have hall : ((scBlocks G h).all fun b => (bSet G r φ b).isSome) =
      ((scBlocks G h).all fun b => (bSet G r ψ b).isSome) := by
    apply Bool.eq_iff_iff.2
    simp only [List.all_eq_true]
    constructor
    · intro H b hb
      rw [← hA b hb]
      exact H b hb
    · intro H b hb
      rw [hA b hb]
      exact H b hb
  refine if_congr ?_ ?_ rfl
  · rw [hall]
    apply and_congr Iff.rfl
    apply and_congr
    · apply forall_congr'
      intro ℓ
      apply forall_congr'
      intro hℓ
      by_cases h1 : 1 ≤ ℓ
      · have hl : ℓ < tDelta G.n := List.mem_range.1 hℓ
        rw [hY ℓ hl, hM (ℓ - 1) (by omega), hY (ℓ - 1) (by omega)]
      · simp [h1]
    · apply forall_congr'
      intro a
      apply forall_congr'
      intro _
      apply imp_congr_right
      intro _
      rw [hM (tDelta G.n - 1) (by omega), hY (tDelta G.n - 1) (by omega)]
  · rw [hY (tDelta G.n - 1) (by omega), hY 0 hδ]

private lemma t03_find {α : Type} (L : List α) (f : α → ℕ) (x : ℕ) :
    ∀ n, x < ((L.take n).map f).sum →
      ∃ k, k < n ∧ ((L.take k).map f).sum ≤ x ∧ x < ((L.take (k + 1)).map f).sum := by
  intro n
  induction n with
  | zero => intro h; simp at h
  | succ n ih =>
    intro h
    by_cases hn : x < ((L.take n).map f).sum
    · obtain ⟨k, hk, h1, h2⟩ := ih hn
      exact ⟨k, by omega, h1, h2⟩
    · exact ⟨n, by omega, by omega, h⟩

private lemma t03_bList_nodup (δ z : ℕ) : (bList δ z).Nodup := by
  have hg' : ∀ ℓ' : ℕ, ∀ p' : ℕ, ((List.range z).map fun q' => (ℓ', p', q')).length = z :=
    fun _ _ => by simp
  have hnd_in : ∀ ℓ' : ℕ, ((List.range z).flatMap fun p' => (List.range z).map fun q' =>
      (ℓ', p', q')).Nodup := by
    intro ℓ'
    refine t03_nodup_flatMap _ _ (List.nodup_range) (fun p' _ => ?_) ?_
    · refine List.Nodup.map (f := fun q' => (ℓ', p', q')) ?_ (List.nodup_range)
      intro a b h
      simpa using h
    · intro x _ y _ hxy b hb hb'
      simp only [List.mem_map, List.mem_range] at hb hb'
      obtain ⟨a, _, rfl⟩ := hb
      obtain ⟨c, _, h2⟩ := hb'
      exact hxy (congrArg (fun t => t.2.1) h2.symm)
  unfold bList
  refine t03_nodup_flatMap _ _ (List.nodup_range) (fun ℓ' _ => hnd_in ℓ') ?_
  intro x _ y _ hxy b hb hb'
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hb hb'
  obtain ⟨p1, _, q1, _, h1⟩ := hb
  obtain ⟨p2, _, q2, _, h2⟩ := hb'
  exact hxy (congrArg (fun t => t.1) (h1.trans h2.symm))

theorem tEv_scope (G : Digraph) (r : List ℕ) (φ : ℕ → ℕ) (h : ℕ) :
    tEv G r h ((tScope G r h).map φ) = cval G r φ h := by
  unfold tEv
  symm
  apply cval_congr
  intro x hx
  have hi : (tScope G r h).idxOf x < (tScope G r h).length := List.idxOf_lt_length_iff.2 hx
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
    Option.map_some, Option.getD_some]
  rw [List.getElem_idxOf hi]

theorem tScope_lt (G : Digraph) (r : List ℕ) (h : ℕ) (x : ℕ) (hx : x ∈ tScope G r h) :
    x < tNv G r := by
  unfold tScope at hx
  obtain ⟨b, hb, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  have hbl := (List.mem_filter.1 hb).1
  have := (bOff_disjoint G r b b hbl hbl).1
  have hi' := List.mem_range.1 hi
  omega

theorem tScope_nodup (G : Digraph) (r : List ℕ) (h : ℕ) : (tScope G r h).Nodup := by
  unfold tScope
  refine t03_nodup_flatMap _ _ (List.Nodup.filter _ (t03_bList_nodup _ _)) (fun b _ => ?_) ?_
  · refine List.Nodup.map ?_ List.nodup_range
    intro a b' hab
    simpa using hab
  · intro b hb b' hb' hne x hx hx'
    have hbl := (List.mem_filter.1 hb).1
    have hbl' := (List.mem_filter.1 hb').1
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    obtain ⟨j, hj, hj'⟩ := List.mem_map.1 hx'
    have hi' := List.mem_range.1 hi
    have hj'' := List.mem_range.1 hj
    have hd := (bOff_disjoint G r b b' hbl hbl').2 hne
    omega

theorem tBCsp_wf (G : Digraph) (r : List ℕ) : (tBCsp G r).WF := by
  unfold BCsp.WF
  refine ⟨?_, ?_⟩
  · intro d hd
    simp only [tBCsp, BCsp.dom, List.mem_replicate] at hd
    omega
  · intro s hs
    simp only [tBCsp, BCsp.sc, List.mem_map, List.mem_range] at hs
    obtain ⟨h, _, rfl⟩ := hs
    refine ⟨tScope_nodup G r h, fun x hx => ?_⟩
    have := tScope_lt G r h x hx
    simpa [BCsp.n, BCsp.dom, tBCsp] using this

private lemma t03_bIdx_getElem (G : Digraph) (k : ℕ)
    (hk : k < (bList (tDelta G.n) (tZ G.n)).length) :
    bIdx (tZ G.n) (bList (tDelta G.n) (tZ G.n))[k].1
      (bList (tDelta G.n) (tZ G.n))[k].2.1 (bList (tDelta G.n) (tZ G.n))[k].2.2 = k := by
  have hmem := List.getElem_mem hk
  obtain ⟨ℓ, hℓ, p, hp, q, hq, hc⟩ : ∃ ℓ, ℓ < tDelta G.n ∧ ∃ p, p < tZ G.n ∧
      ∃ q, q < tZ G.n ∧ (ℓ, p, q) = (bList (tDelta G.n) (tZ G.n))[k] := by
    unfold bList at hmem
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hmem
    obtain ⟨ℓ, hℓ, p, hp, q, hq, h⟩ := hmem
    exact ⟨ℓ, hℓ, p, hp, q, hq, h⟩
  rw [← hc]
  dsimp only
  obtain ⟨hlen, hget, hnd⟩ := bList_getD (tDelta G.n) (tZ G.n) ℓ p q hℓ hp hq
  have hi : bIdx (tZ G.n) ℓ p q < (bList (tDelta G.n) (tZ G.n)).length := by
    rw [hlen]
    have h2 : bIdx (tZ G.n) ℓ p q < (ℓ + 1) * tZ G.n * tZ G.n := by
      unfold bIdx
      nlinarith
    have h3 : (ℓ + 1) * tZ G.n * tZ G.n ≤ tDelta G.n * tZ G.n * tZ G.n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hℓ)
    omega
  have hget' : (bList (tDelta G.n) (tZ G.n))[bIdx (tZ G.n) ℓ p q] = (ℓ, p, q) := by
    rw [← List.getD_eq_getElem _ _ hi]
    exact hget
  exact (List.Nodup.getElem_inj_iff (t03_bList_nodup _ _)).1 (hget'.trans hc)

private lemma t03_map_getD_inj (D : List (ℕ × ℕ × ℕ)) (hD : D.Nodup) (l1 l2 : List ℕ)
    (h1 : ∀ i ∈ l1, i < D.length) (h2 : ∀ i ∈ l2, i < D.length) (d : ℕ × ℕ × ℕ)
    (heq : l1.map (fun i => D.getD i d) = l2.map (fun i => D.getD i d)) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b l2 => simp at heq
  | cons a l1 ih =>
    cases l2 with
    | nil => simp at heq
    | cons b l2 =>
      simp only [List.map_cons, List.cons.injEq] at heq
      have hab : a = b := by
        have ha := h1 a List.mem_cons_self
        have hb := h2 b List.mem_cons_self
        rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at heq
        exact (List.Nodup.getElem_inj_iff hD).1 heq.1
      subst hab
      rw [ih l2 (fun i hi => h1 i (List.mem_cons_of_mem _ hi))
        (fun i hi => h2 i (List.mem_cons_of_mem _ hi)) heq.2]

private lemma t03_bVal_eq (G : Digraph) (r : List ℕ) (φ ψ : ℕ → ℕ) (b : ℕ × ℕ × ℕ)
    (hφ : (bSet G r φ b).isSome) (heq : bSet G r φ b = bSet G r ψ b) :
    bVal G r φ b = bVal G r ψ b := by
  unfold bSet at hφ heq
  by_cases h1 : bVal G r φ b < bCodes G r b
  · by_cases h2 : bVal G r ψ b < bCodes G r b
    · rw [if_pos h1, if_pos h2] at heq
      have hl := Option.some.inj heq
      have hu := t03_map_getD_inj (tDom G b.1 b.2.1 b.2.2) (tDom_nodup G _ _ _)
        (unrankSub (tDom G b.1 b.2.1 b.2.2).length (rAt (tZ G.n) r b.1 b.2.1 b.2.2) (bVal G r φ b))
        (unrankSub (tDom G b.1 b.2.1 b.2.2).length (rAt (tZ G.n) r b.1 b.2.1 b.2.2) (bVal G r ψ b))
        (fun i hi => (SC.unrankSub_spec _ _ _ (by unfold bCodes at h1; exact h1)).2.2 i hi)
        (fun i hi => (SC.unrankSub_spec _ _ _ (by unfold bCodes at h2; exact h2)).2.2 i hi)
        (0, 0, 0) hl
      have hfin : (unrankSub (tDom G b.1 b.2.1 b.2.2).length (rAt (tZ G.n) r b.1 b.2.1 b.2.2)
          (bVal G r φ b)).toFinset = (unrankSub (tDom G b.1 b.2.1 b.2.2).length
          (rAt (tZ G.n) r b.1 b.2.1 b.2.2) (bVal G r ψ b)).toFinset := by
        rw [hu]
      unfold bCodes at h1 h2
      exact (SC.unrankSub_bijOn (tDom G b.1 b.2.1 b.2.2).length
        (rAt (tZ G.n) r b.1 b.2.1 b.2.2)).injOn (Set.mem_Iio.2 h1) (Set.mem_Iio.2 h2) hfin
    · rw [if_pos h1, if_neg h2] at heq
      simp at heq
  · rw [if_neg h1] at hφ
    simp at hφ

private lemma t03_bits_eq (G : Digraph) (r : List ℕ) (φ ψ : ℕ → ℕ) (b : ℕ × ℕ × ℕ)
    (hφb : ∀ i < bBits G r b, φ (bOff G r b + i) ≤ 1)
    (hψb : ∀ i < bBits G r b, ψ (bOff G r b + i) ≤ 1)
    (heq : bVal G r φ b = bVal G r ψ b) :
    ∀ i < bBits G r b, φ (bOff G r b + i) = ψ (bOff G r b + i) := by
  have hbij := SC.ofBitsL_bijOn (bBits G r b)
  have hmem : ∀ (f : ℕ → ℕ), (∀ i < bBits G r b, f (bOff G r b + i) ≤ 1) →
      ((List.range (bBits G r b)).map fun i => f (bOff G r b + i)) ∈
        {vs : List ℕ | vs.length = bBits G r b ∧ ∀ v ∈ vs, v < 2} := by
    intro f hf
    refine ⟨by simp, ?_⟩
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
    have := hf i (List.mem_range.1 hi)
    omega
  have hl := hbij.injOn (hmem φ hφb) (hmem ψ hψb) heq
  intro i hi
  have h := congrArg (fun l => l[i]?) hl
  simpa [List.getElem?_map, List.getElem?_range hi] using h

theorem bSet_determines (G : Digraph) (r : List ℕ) (φ ψ : ℕ → ℕ) (hφ : ∀ x, φ x ≤ 1)
    (hψ : ∀ x, ψ x ≤ 1)
    (hb : ∀ b ∈ bList (tDelta G.n) (tZ G.n), (bSet G r φ b).isSome ∧ bSet G r φ b = bSet G r ψ b) :
    ∀ x < tNv G r, φ x = ψ x := by
  intro x hx
  have htot : tNv G r = (List.map (bBits G r)
      (List.take (bList (tDelta G.n) (tZ G.n)).length (bList (tDelta G.n) (tZ G.n)))).sum := by
    simp [tNv]
  obtain ⟨k, hk, hSk, hSk1⟩ := t03_find (bList (tDelta G.n) (tZ G.n)) (bBits G r) x
    (bList (tDelta G.n) (tZ G.n)).length (by rw [← htot]; exact hx)
  have hkl : k < (bList (tDelta G.n) (tZ G.n)).length := hk
  have hbk : (bList (tDelta G.n) (tZ G.n))[k] ∈ bList (tDelta G.n) (tZ G.n) := List.getElem_mem hkl
  have hidx := t03_bIdx_getElem G k hkl
  have hoff : bOff G r ((bList (tDelta G.n) (tZ G.n))[k]) =
      ((bList (tDelta G.n) (tZ G.n)).take k |>.map (bBits G r)).sum := by
    unfold bOff
    rw [hidx]
  have hsucc := t03_S_succ_eq (bList (tDelta G.n) (tZ G.n)) (bBits G r) k hkl
  set b := (bList (tDelta G.n) (tZ G.n))[k] with hbdef
  have hlo : bOff G r b ≤ x := by rw [hoff]; exact hSk
  have hhi : x < bOff G r b + bBits G r b := by rw [hoff]; omega
  have hi : x - bOff G r b < bBits G r b := by omega
  have hsb := hb b hbk
  have hv := t03_bVal_eq G r φ ψ b hsb.1 hsb.2
  have hbits := t03_bits_eq G r φ ψ b
    (fun i _ => hφ _) (fun i _ => hψ _) hv (x - bOff G r b) hi
  have hxe : bOff G r b + (x - bOff G r b) = x := by omega
  rw [hxe] at hbits
  exact hbits

end RingCSP.Cont
