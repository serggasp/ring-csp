module

public import RingCSP.Group3W.OCount

@[expose] public section

namespace RingCSP.Group3W

open Groundwork Groundwork.Sparsify RingCSP.Front

private theorem OSize_size_list {α : Type} [HasSize α] (l : List α) :
    size l = (l.map fun x => size x + 1).sum + 1 := rfl

private theorem OSize_cons {α : Type} [HasSize α] (a : α) (l : List α) :
    size (a :: l) = size a + size l + 1 := by
  rw [OSize_size_list, OSize_size_list]
  simp only [List.map_cons, List.sum_cons]
  omega

private theorem OSize_sub {α : Type} [HasSize α] {l₁ l₂ : List α} (h : l₁.Sublist l₂) :
    size l₁ ≤ size l₂ := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih => rw [OSize_cons]; omega
  | cons_cons a _ ih => rw [OSize_cons, OSize_cons]; omega

private theorem OSize_mem_le {α : Type} [HasSize α] (l : List α) (x : α) (h : x ∈ l) :
    size x ≤ size l := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    rw [OSize_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

private theorem OSize_len_le {α : Type} [HasSize α] (l : List α) : l.length ≤ size l := by
  induction l with
  | nil => simp
  | cons x l ih => rw [OSize_cons]; simp only [List.length_cons]; omega

private theorem OSize_list_le {α : Type} [HasSize α] (l : List α) (B L : ℕ)
    (hB : ∀ x ∈ l, size x ≤ B) (hL : l.length ≤ L) : size l ≤ L * (B + 1) + 1 := by
  rw [OSize_size_list]
  have := List.sum_le_length_nsmul (l.map fun x => size x + 1) (B + 1) (by
    intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; have := hB x hx; omega)
  simp only [List.length_map, smul_eq_mul] at this
  have : l.length * (B + 1) ≤ L * (B + 1) := Nat.mul_le_mul_right _ hL
  omega

private theorem OSize_lit (x : ℕ) (b : Bool) (n : ℕ) (hx : x < n) : size (x, b) ≤ n + 1 := by
  show size x + size b ≤ n + 1
  rw [size_nat, size_bool]
  have : x.size ≤ x := Nat.size_le.2 Nat.lt_two_pow_self
  omega

/-- A node satisfying the invariant has size `≤ 3 (size F + n + 2)^2`. -/
theorem oNode_size (k' n : ℕ) (hk : 1 ≤ k') (F : RCNF) (m : ℕ) (y : ONd) (p t : ℕ)
    (hy : OInv k' n F m y p t) : size y ≤ 3 * (size F + n + 2) ^ 2 := by
  have hb := (oInv_bound k' n hk F m y p t hy).2
  unfold OInv at hy
  obtain ⟨ht, -, hU, -, -, hsub, hlen, -⟩ := hy
  have hy' : size y = size y.1 + (size y.2.1 + size y.2.2) := by
    rw [size_prod, size_prod]
  have hcl : ∀ c ∈ y.1 ++ y.2.1, size c ≤ size F := by
    intro c hc
    obtain ⟨cl, hcF, hsc⟩ := hsub c hc
    exact le_trans (OSize_sub hsc) (OSize_mem_le F cl hcF)
  have hLong : size y.1 ≤ F.length * (size F + 1) + 1 :=
    OSize_list_le y.1 (size F) F.length (fun c hc => hcl c (List.mem_append_left _ hc))
      (by omega)
  have hShort : size y.2.1 ≤ F.length * (size F + 1) + 1 :=
    OSize_list_le y.2.1 (size F) F.length (fun c hc => hcl c (List.mem_append_right _ hc))
      (by omega)
  have hUs : size y.2.2 ≤ n * (n + 2) + 1 :=
    OSize_list_le y.2.2 (n + 1) n (fun l hl => by
      have := OSize_lit l.1 l.2 n (hU l hl)
      exact this) (by omega)
  have hFS : F.length ≤ size F := OSize_len_le F
  have h1 : F.length * (size F + 1) ≤ size F * (size F + 1) :=
    Nat.mul_le_mul_right _ hFS
  rw [hy']
  nlinarith

/-- The stack of the outer walk with the data `X` attached. -/
theorem oStack_size (k' n : ℕ) (hk : 1 ≤ k') (F : RCNF) (hF : ∀ cl ∈ F, ∀ l ∈ cl, l.1 < n)
    (X : OX) (i : ℕ) :
    size ((round (oStep k'))^[i] ([oRoot k' (F, X)], [])).1 ≤
      (F.length + n + 2) * (3 * (size F + n + 2) ^ 2 + size X + 2) := by
  have e : (round (oStep k'))^[i] ([oRoot k' (F, X)], []) =
      Prod.map (List.map (·, X)) (List.map (·, X))
        ((round (oStepN k'))^[i] ([oSettle k' (F, [], [])], [])) :=
    round_oStep_iterate k' i X [oSettle k' (F, [], [])] []
  rw [e]
  show size (List.map (·, X) ((round (oStepN k'))^[i] ([oSettle k' (F, [], [])], [])).1) ≤ _
  obtain ⟨hlen, hmem⟩ := oStack_spec k' n hk F hF i
  generalize ((round (oStepN k'))^[i] ([oSettle k' (F, [], [])], [])).1 = l at hlen hmem ⊢
  have hnode : ∀ z ∈ l, size z ≤ 3 * (size F + n + 2) ^ 2 := by
    intro z hz
    obtain ⟨p, t, h⟩ := hmem z hz
    exact oNode_size k' n hk F _ z p t h
  have hpair : ∀ x ∈ l.map (·, X), size x ≤ 3 * (size F + n + 2) ^ 2 + size X := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    have := hnode z hz
    show size z + size X ≤ _
    omega
  have hLen : (l.map (·, X)).length ≤ F.length + n + 1 := by
    rw [List.length_map]
    have := List.length_filter_le (fun cl => decide (k' < cl.length)) F
    have := Nat.div_le_self n k'
    omega
  have hsz := OSize_list_le (l.map (·, X)) (3 * (size F + n + 2) ^ 2 + size X)
    (F.length + n + 1) hpair hLen
  have hLC : (F.length + n + 1) * (3 * (size F + n + 2) ^ 2 + size X + 1) ≤
      (F.length + n + 2) * (3 * (size F + n + 2) ^ 2 + size X + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

end RingCSP.Group3W
