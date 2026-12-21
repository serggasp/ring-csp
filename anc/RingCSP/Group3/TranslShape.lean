module

public import RingCSP.Group3.G3Defs

@[expose] public section

namespace RingCSP.Group3

open RingCSPSpecGroup3 RingCSPSpecUniform RingCSP.Front

private theorem TranslShape_encNat_pos (k : ℕ) : 1 ≤ (encNat k).length := by
  unfold encNat
  simp only [List.length_append, List.length_singleton]
  omega

private theorem TranslShape_len_le_encNats (l : List ℕ) : l.length ≤ (encNats l).length := by
  induction l with
  | nil => simp [encNats]
  | cons a l ih =>
    have h := TranslShape_encNat_pos a
    simp only [encNats, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    omega

private theorem TranslShape_flatMap_len_eq {α β : Type} (f : α → List β) (k : ℕ) :
    ∀ l : List α, (∀ a ∈ l, (f a).length = k) → (l.flatMap f).length = k * l.length
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.length_append, h a (by simp),
      TranslShape_flatMap_len_eq f k l (fun x hx => h x (by simp [hx])), List.length_cons]
    ring

private theorem TranslShape_flatMap_len_le {α β : Type} (f : α → List β) (k : ℕ) :
    ∀ l : List α, (∀ a ∈ l, (f a).length ≤ k) → (l.flatMap f).length ≤ k * l.length
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h a (by simp)
    have h2 := TranslShape_flatMap_len_le f k l (fun x hx => h x (by simp [hx]))
    nlinarith

private theorem TranslShape_flatten_ge {α : Type} :
    ∀ L : List (List α), (∀ x ∈ L, x ≠ []) → L.length ≤ L.flatten.length
  | [], _ => by simp
  | a :: L, h => by
    have h1 : 1 ≤ a.length := List.length_pos_of_ne_nil (h a (by simp))
    have h2 := TranslShape_flatten_ge L (fun x hx => h x (by simp [hx]))
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    omega

private theorem TranslShape_blockLits_len (b x v : ℕ) : (blockLits b x v).length = b := by
  simp [blockLits]

private theorem TranslShape_blockLits_lt (b n x v : ℕ) (hx : x < n) (l : ℕ × Bool)
    (hl : l ∈ blockLits b x v) : l.1 < b * n := by
  unfold blockLits at hl
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
  rw [List.mem_range] at hi
  have h2 : b * (x + 1) ≤ b * n := Nat.mul_le_mul_left b (by omega)
  have h3 : b * (x + 1) = b * x + b := by ring
  show b * x + i < b * n
  omega

private theorem TranslShape_forbidCl_len (b : ℕ) (sc t : List ℕ) :
    (forbidCl b sc t).length = b * (sc.zip t).length :=
  TranslShape_flatMap_len_eq (fun p : ℕ × ℕ => blockLits b p.1 p.2) b _
    (fun p _ => TranslShape_blockLits_len b p.1 p.2)

private theorem TranslShape_forbidCl_lt (b n : ℕ) (sc t : List ℕ) (hsc : ∀ x ∈ sc, x < n)
    (l : ℕ × Bool) (hl : l ∈ forbidCl b sc t) : l.1 < b * n := by
  unfold forbidCl at hl
  obtain ⟨p, hp, hl⟩ := List.mem_flatMap.1 hl
  rcases p with ⟨a, c⟩
  exact TranslShape_blockLits_lt b n a c (hsc a (List.of_mem_zip hp).1) l hl

private theorem TranslShape_tuples_len (b : ℕ) : ∀ ℓ : ℕ, (tuples b ℓ).length = (2 ^ b) ^ ℓ
  | 0 => by simp [tuples]
  | ℓ + 1 => by
    rw [tuples, TranslShape_flatMap_len_eq _ ((2 ^ b) ^ ℓ) _
      (fun v _ => by rw [List.length_map, TranslShape_tuples_len b ℓ])]
    simp only [List.length_range]
    ring

private theorem TranslShape_tupsOf_len (b r ℓ : ℕ) : (tupsOf b r ℓ).length ≤ 2 ^ (b * r) := by
  unfold tupsOf
  by_cases h : ℓ < r + 1
  · have hg : ((List.range (r + 1)).map (tuples b)).getD ℓ [] = tuples b ℓ := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
    rw [hg, TranslShape_tuples_len, pow_mul]
    exact Nat.pow_le_pow_right (by positivity) (by omega)
  · have hl : ((List.range (r + 1)).map (tuples b)).length ≤ ℓ := by simp; omega
    rw [List.getD_eq_default _ _ hl]
    simp

private theorem TranslShape_conCls_len (b r : ℕ) (c : CCon) :
    (conCls b r c).length ≤ 2 ^ (b * r) := by
  unfold conCls
  rw [List.length_map]
  exact le_trans (List.length_filter_le _ _) (TranslShape_tupsOf_len b r _)

private theorem TranslShape_con_part (b r : ℕ) (L : List CCon) :
    (L.flatMap (conCls b r)).length ≤ 2 ^ (b * r) * L.length :=
  TranslShape_flatMap_len_le _ _ _ (fun a _ => TranslShape_conCls_len b r a)

private theorem TranslShape_domCls_len (b : ℕ) (dom : List ℕ) :
    (domCls b dom).length ≤ 2 ^ b * dom.length := by
  unfold domCls
  have h := TranslShape_flatMap_len_le
    (fun x => ((List.range (2 ^ b)).filter fun v => dom.getD x 0 ≤ v).map (blockLits b x))
    (2 ^ b) (List.range dom.length) (by
      intro x _
      rw [List.length_map]
      exact le_trans (List.length_filter_le _ _) (by simp))
  simpa using h

private theorem TranslShape_nats_len (I : CSPInst) (hd : I.dom.length = I.n) :
    I.n + I.C.length ≤ I.nats.length := by
  have hX := TranslShape_flatten_ge
    (I.C.map fun c => c.scope.length :: c.scope ++ c.allowed.length :: c.allowed.flatten) (by
      intro x hx
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
      simp)
  rw [List.length_map] at hX
  unfold CSPInst.nats
  simp only [List.length_append, List.length_singleton]
  omega

/-- **Group3-06.** The number of Boolean variables. -/
theorem transl_fst (b r : ℕ) (I : CSPInst) (hI : I.WellFormed) :
    (transl b r (toCT I)).1 = b * I.n := by
  unfold CSPInst.WellFormed at hI
  obtain ⟨hd, -, -⟩ := hI
  simp only [transl, toCT, hd]

/-- **Group3-06.** Clauses have width `≤ b r` and variables `< b n`. -/
theorem transl_clauses (b r : ℕ) (hr1 : 1 ≤ r) (I : CSPInst) (hI : I.WellFormed)
    (hr : ∀ c ∈ I.C, c.scope.length ≤ r) :
    ∀ cl ∈ psiOf b r I, cl.length ≤ b * r ∧ ∀ l ∈ cl, l.1 < b * I.n := by
  intro cl hcl
  unfold CSPInst.WellFormed at hI
  obtain ⟨hd, -, hC⟩ := hI
  simp only [psiOf, transl, toCT] at hcl
  rw [List.mem_append] at hcl
  rcases hcl with hcl | hcl
  · unfold domCls at hcl
    obtain ⟨x, hx, hcl⟩ := List.mem_flatMap.1 hcl
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hcl
    rw [List.mem_range] at hx
    refine ⟨?_, fun l hl => TranslShape_blockLits_lt b I.n x v (by omega) l hl⟩
    rw [TranslShape_blockLits_len]
    exact Nat.le_mul_of_pos_right b (by omega)
  · obtain ⟨a, ha, hcl⟩ := List.mem_flatMap.1 hcl
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 ha
    unfold conCls at hcl
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hcl
    have hc := hC c0 hc0
    show (forbidCl b c0.scope t).length ≤ b * r ∧
      ∀ l ∈ forbidCl b c0.scope t, l.1 < b * I.n
    refine ⟨?_, fun l hl => TranslShape_forbidCl_lt b I.n c0.scope t hc.1 l hl⟩
    rw [TranslShape_forbidCl_len]
    have hz : (c0.scope.zip t).length ≤ c0.scope.length := by
      rw [List.length_zip]; exact Nat.min_le_left _ _
    exact Nat.mul_le_mul_left b (le_trans hz (hr c0 hc0))

/-- **Group3-06.** The number of clauses is linear in the input length. -/
theorem transl_length_le (b r : ℕ) (I : CSPInst) (hI : I.WellFormed) :
    (psiOf b r I).length ≤ 2 ^ (b * (r + 1)) * ((encNats I.nats).length + 1) := by
  unfold CSPInst.WellFormed at hI
  obtain ⟨hd, -, -⟩ := hI
  have hnats := TranslShape_nats_len I hd
  have hE := TranslShape_len_le_encNats I.nats
  have hnC : I.dom.length + I.C.length ≤ (encNats I.nats).length + 1 := by omega
  have hdom := TranslShape_domCls_len b I.dom
  have hcon := TranslShape_con_part b r (I.C.map fun c => (c.scope, c.allowed.length, c.allowed.flatten))
  rw [List.length_map] at hcon
  have hA : 2 ^ b ≤ 2 ^ (b * (r + 1)) :=
    Nat.pow_le_pow_right (by positivity) (Nat.le_mul_of_pos_right b (by omega))
  have hB : 2 ^ (b * r) ≤ 2 ^ (b * (r + 1)) :=
    Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul_left b (by omega))
  simp only [psiOf, transl, toCT]
  rw [List.length_append]
  refine le_trans (Nat.add_le_add hdom hcon) ?_
  refine le_trans (Nat.add_le_add (Nat.mul_le_mul_right I.dom.length hA)
    (Nat.mul_le_mul_right I.C.length hB)) ?_
  rw [← mul_add]
  exact Nat.mul_le_mul_left _ hnC

/-- **Group3-06.** The number of variables is at most the input length. -/
theorem n_le_length (I : CSPInst) (hI : I.WellFormed) : I.n ≤ (encNats I.nats).length := by
  unfold CSPInst.WellFormed at hI
  obtain ⟨hd, -, -⟩ := hI
  have h1 := TranslShape_nats_len I hd
  have h2 := TranslShape_len_le_encNats I.nats
  omega

end RingCSP.Group3
