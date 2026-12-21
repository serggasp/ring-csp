module

public import RingCSP.Chrom.ChDefs

@[expose] public section

namespace RingCSP.Chrom

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSPSpecChrom RingCSP.Value RingCSP.Unif Groundwork

private theorem ColInst_domOf (g : CG) (q x : ℕ) (hx : x < g.1) :
    (colInst g q).domOf x = q := by
  simp [VInst.domOf, colInst, hx]

private theorem ColInst_neqTab_length (q : ℕ) : (neqTab q).length = q * q := by
  simp [neqTab]

private theorem ColInst_neqTab_get (q a b : ℕ) (ha : a < q) (hb : b < q) :
    (neqTab q).getD (a + q * b) 0 = if a = b then 0 else 1 := by
  have hq : 0 < q := by omega
  have hlt : a + q * b < q * q := by nlinarith
  have hmod : (a + q * b) % q = a := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have hdiv : (a + q * b) / q = b := by
    rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt ha, zero_add]
  simp [neqTab, List.getD_eq_getElem?_getD, hlt, hmod, hdiv]

private theorem ColInst_neqTab_le (q i : ℕ) : (neqTab q).getD i 0 ≤ 1 := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : (neqTab q)[i]? with _ | v
  · simp
  · have hv := List.mem_of_getElem? h
    simp only [neqTab, List.mem_map] at hv
    obtain ⟨j, -, rfl⟩ := hv
    simp only [Option.getD_some]
    split <;> omega

private theorem ColInst_costAt (g : CG) (hg : CGOK g) (q : ℕ) (φ : ℕ → ℕ) (e : ℕ × ℕ)
    (he : e ∈ g.2) (h1 : φ e.1 < q) (h2 : φ e.2 < q) :
    (colInst g q).costAt ⟨[e.1, e.2], neqTab q⟩ φ = if φ e.1 = φ e.2 then 0 else 1 := by
  obtain ⟨he1, he2, -⟩ := hg e he
  simp only [VInst.costAt, VInst.tabIdx, ColInst_domOf g q _ he1, ColInst_domOf g q _ he2,
    mul_zero, add_zero]
  exact ColInst_neqTab_get q _ _ h1 h2

private theorem ColInst_sum_le (l : List ℕ) (h : ∀ a ∈ l, a ≤ 1) : l.sum ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.length_cons]
    have := h a (by simp)
    have := ih (fun b hb => h b (by simp [hb]))
    omega

private theorem ColInst_all_one (l : List ℕ) (h : ∀ a ∈ l, a ≤ 1) (hs : l.length ≤ l.sum) :
    ∀ a ∈ l, a = 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.sum_cons, List.length_cons] at hs
    have ha := h a (by simp)
    have hl := ColInst_sum_le l (fun b hb => h b (by simp [hb]))
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · omega
    · exact ih (fun c hc => h c (by simp [hc])) (by omega) b hb

/-- **H05a.** -/
theorem colInst_wf (g : CG) (hg : CGOK g) (q : ℕ) (hq : 1 ≤ q) : (colInst g q).WellFormed := by
  refine ⟨by simp [colInst], ?_, ?_⟩
  · intro k hk
    simp only [colInst, List.mem_replicate] at hk
    omega
  · intro c hc
    simp only [colInst, List.mem_map] at hc
    obtain ⟨e, he, rfl⟩ := hc
    obtain ⟨he1, he2, hne⟩ := hg e he
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> assumption
    · simp [hne]
    · simp [ColInst_neqTab_length, ColInst_domOf g q _ he1, ColInst_domOf g q _ he2]

/-- **H05b.** -/
theorem colInst_hasCost (g : CG) (hg : CGOK g) (q : ℕ) (hq : 1 ≤ q) :
    (colInst g q).HasCost g.2.length ↔ (toGraph g).Colourable q := by
  constructor
  · rintro ⟨φ, hφ, hc⟩
    have hφ' : ∀ x, x < g.1 → φ x < q := fun x hx => by
      have := hφ x hx
      rwa [ColInst_domOf g q x hx] at this
    refine ⟨φ, hφ', ?_⟩
    intro e he
    obtain ⟨he1, he2, -⟩ := hg e he
    have hall := ColInst_all_one
      ((colInst g q).C.map fun c => (colInst g q).costAt c φ)
      (by
        intro a ha
        simp only [List.mem_map] at ha
        obtain ⟨c, hcC, rfl⟩ := ha
        simp only [colInst, List.mem_map] at hcC
        obtain ⟨e', -, rfl⟩ := hcC
        exact ColInst_neqTab_le q _)
      (by simpa [VInst.totalCost, colInst] using hc)
    have := hall ((colInst g q).costAt ⟨[e.1, e.2], neqTab q⟩ φ)
      (List.mem_map.mpr ⟨_, by simp only [colInst]; exact List.mem_map.mpr ⟨e, he, rfl⟩, rfl⟩)
    rw [ColInst_costAt g hg q φ e he (hφ' _ he1) (hφ' _ he2)] at this
    intro h; simp [h] at this
  · rintro ⟨φ, hφ1, hφ2⟩
    refine ⟨φ, fun x hx => ?_, ?_⟩
    · rw [ColInst_domOf g q x hx]; exact hφ1 x hx
    · have : ∀ e ∈ g.2, (colInst g q).costAt ⟨[e.1, e.2], neqTab q⟩ φ = 1 := by
        intro e he
        obtain ⟨he1, he2, -⟩ := hg e he
        rw [ColInst_costAt g hg q φ e he (hφ1 _ he1) (hφ1 _ he2), ite_eq_right_iff.mpr ?_]
        · exact fun h => absurd h (hφ2 e he)
      have hm : ((colInst g q).C.map fun c => (colInst g q).costAt c φ) = g.2.map fun _ => 1 := by
        conv_lhs => rw [show (colInst g q).C = g.2.map fun e => ⟨[e.1, e.2], neqTab q⟩ from rfl]
        rw [List.map_map]
        exact List.map_congr_left (fun e he => this e he)
      simp [VInst.totalCost, hm]

end RingCSP.Chrom
