module

public import RingCSP.Rcsp.GenDefs
public import RingCSP.Rcsp.OracleSum

@[expose] public section

namespace RingCSP.Rcsp.RT

open RingCSPSpec Finset

variable (S : Shape)

/-! ### Helpers on lists of consecutive pairs -/

private theorem rt_zip_fst_inj {α : Type} : ∀ (L : List α), L.Nodup →
    ∀ p ∈ L.zip L.tail, ∀ q ∈ L.zip L.tail, p.1 = q.1 → p = q
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: M, h => by
    have hnot : a ∉ b :: M := (List.nodup_cons.mp h).1
    have ih := rt_zip_fst_inj (b :: M) (List.nodup_cons.mp h).2
    simp only [List.tail_cons] at ih
    intro p hp q hq hpq
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp hq
    rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · rfl
    · exfalso
      have h1 := (List.of_mem_zip hq).1
      simp only at hpq
      exact hnot (by rw [hpq]; exact h1)
    · exfalso
      have h1 := (List.of_mem_zip hp).1
      simp only at hpq
      exact hnot (by rw [← hpq]; exact h1)
    · exact ih p hp q hq hpq

private theorem rt_cons_nodup (x : Fin S.n) : (cons S x).Nodup :=
  (List.nodup_finRange S.m).filter _

private theorem rt_mem_cons (x : Fin S.n) (c : Fin S.m) : c ∈ cons S x ↔ x ∈ S.scope c := by
  simp [cons]

private theorem rt_links_fst_inj (x : Fin S.n) {p q : Fin S.m × Fin S.m}
    (hp : p ∈ links S x) (hq : q ∈ links S x) (h : p.1 = q.1) : p = q :=
  rt_zip_fst_inj (cons S x) (rt_cons_nodup S x) p hp q hq h

private theorem rt_links_snd_inj (x : Fin S.n) {p q : Fin S.m × Fin S.m}
    (hp : p ∈ links S x) (hq : q ∈ links S x) (h : p.2 = q.2) : p = q := by
  have hnd : (List.map Prod.snd (links S x)).Nodup := by
    have hlen : (cons S x).tail.length ≤ (cons S x).length := by simp
    unfold links
    rw [List.map_snd_zip hlen]
    exact List.Nodup.sublist (List.tail_sublist _) (rt_cons_nodup S x)
  exact List.inj_on_of_nodup_map hnd hp hq h

private theorem rt_links_mem (x : Fin S.n) {u v : Fin S.m} (h : (u, v) ∈ links S x) :
    u ∈ cons S x ∧ v ∈ cons S x := by
  unfold links at h
  exact ⟨(List.of_mem_zip h).1, List.mem_of_mem_tail (List.of_mem_zip h).2⟩

/-- A linked pair `s(c,b)` of `x` is a pair of consecutive constraints of `x`, in some order. -/
private theorem rt_linked_cases {c b : Fin S.m} {x : Fin S.n} (h : Linked S s(c, b) x) :
    ∃ p ∈ links S x, (p.1 = c ∧ p.2 = b) ∨ (p.1 = b ∧ p.2 = c) := by
  obtain ⟨p, hp, he⟩ := h
  exact ⟨p, hp, Sym2.eq_iff.mp he⟩

private theorem rt_linked_mem_scope {c b : Fin S.m} {x : Fin S.n} (h : Linked S s(c, b) x) :
    x ∈ S.scope c := by
  obtain ⟨p, hp, hc⟩ := rt_linked_cases S h
  obtain ⟨u, v⟩ := p
  have hm := rt_links_mem S x hp
  rw [← rt_mem_cons]
  rcases hc with ⟨h1, _⟩ | ⟨_, h2⟩
  · simp only at h1; subst h1; exact hm.1
  · simp only at h2; subst h2; exact hm.2

private theorem rt_contra_fst {x : Fin S.n} {p q : Fin S.m × Fin S.m}
    (hp : p ∈ links S x) (hq : q ∈ links S x) {b b' : Fin S.m} (h : p.1 = q.1)
    (f : p.2 = b) (g : q.2 = b') (hne : b ≠ b') : False := by
  have hpq := rt_links_fst_inj S x hp hq h
  exact hne (by rw [← f, ← g, hpq])

private theorem rt_contra_snd {x : Fin S.n} {p q : Fin S.m × Fin S.m}
    (hp : p ∈ links S x) (hq : q ∈ links S x) {b b' : Fin S.m} (h : p.2 = q.2)
    (f : p.1 = b) (g : q.1 = b') (hne : b ≠ b') : False := by
  have hpq := rt_links_snd_inj S x hp hq h
  exact hne (by rw [← f, ← g, hpq])

/-- Each variable `x` is linked to at most two pairs through a fixed constraint `c`. -/
private theorem rt_card_linked_le_two (c : Fin S.m) (x : Fin S.n) :
    (univ.filter fun b : Fin S.m => Linked S s(c, b) x).card ≤ 2 := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨b1, hb1, b2, hb2, b3, hb3, h12, h13, h23⟩ := Finset.two_lt_card.mp hlt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb1 hb2 hb3
  obtain ⟨p1, hp1, c1⟩ := rt_linked_cases S hb1
  obtain ⟨p2, hp2, c2⟩ := rt_linked_cases S hb2
  obtain ⟨p3, hp3, c3⟩ := rt_linked_cases S hb3
  rcases c1 with ⟨e1, f1⟩ | ⟨f1, e1⟩ <;> rcases c2 with ⟨e2, f2⟩ | ⟨f2, e2⟩ <;>
    rcases c3 with ⟨e3, f3⟩ | ⟨f3, e3⟩
  all_goals first
    | exact rt_contra_fst S hp1 hp2 (e1.trans e2.symm) f1 f2 h12
    | exact rt_contra_snd S hp1 hp2 (e1.trans e2.symm) f1 f2 h12
    | exact rt_contra_fst S hp1 hp3 (e1.trans e3.symm) f1 f3 h13
    | exact rt_contra_snd S hp1 hp3 (e1.trans e3.symm) f1 f3 h13
    | exact rt_contra_fst S hp2 hp3 (e2.trans e3.symm) f2 f3 h23
    | exact rt_contra_snd S hp2 hp3 (e2.trans e3.symm) f2 f3 h23

private theorem rt_width_nonneg (x : Fin S.n) : 0 ≤ S.width x :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast S.dom_pos x)

private theorem rt_two_rpow_width (x : Fin S.n) : (2 : ℝ) ^ S.width x = S.dom x :=
  Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast S.dom_pos x)

private theorem rt_card_prod_dom (U : Finset (Fin S.n)) :
    ((∏ x ∈ U, S.dom x : ℕ) : ℝ) = (2 : ℝ) ^ (∑ x ∈ U, S.width x) := by
  rw [Real.rpow_sum_of_pos (by norm_num), Nat.cast_prod]
  exact Finset.prod_congr rfl (fun x _ => (rt_two_rpow_width S x).symm)

/-- The domain of the copies on a pair: a product over the linked variables. -/
private theorem rt_card_rtD (a b : Fin S.m) :
    Fintype.card ((rtGI S).D s(a, b)) = ∏ x ∈ univ.filter (fun x => Linked S s(a, b) x), S.dom x := by
  have h1 : Fintype.card ((rtGI S).D s(a, b)) =
      ∏ x : {x : Fin S.n // Linked S s(a, b) x}, S.dom x.1 := by
    show Fintype.card ((x : {x : Fin S.n // Linked S s(a, b) x}) → Fin (S.dom x.1)) = _
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
  rw [h1]
  exact (Finset.prod_subtype _ (fun x => by simp) _).symm

private theorem rt_logb_card_rtD (a b : Fin S.m) :
    Real.logb 2 (Fintype.card ((rtGI S).D s(a, b))) =
      ∑ x ∈ univ.filter (fun x => Linked S s(a, b) x), S.width x := by
  rw [rt_card_rtD, Nat.cast_prod, Real.logb_prod]
  · rfl
  · intro x _
    exact_mod_cast (S.dom_pos x).ne'

/-- The contribution of one variable `x` to the sum over the pairs `s(c,b)`. -/
private theorem rt_term_le (c : Fin S.m) (x : Fin S.n) :
    ∑ b ∈ univ.erase c, (if Linked S s(c, b) x then S.width x else 0) ≤
      if x ∈ S.scope c then 2 * S.width x else 0 := by
  by_cases hx : x ∈ S.scope c
  · rw [if_pos hx, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsub : (univ.erase c).filter (fun b => Linked S s(c, b) x) ⊆
        univ.filter (fun b => Linked S s(c, b) x) := fun b hb =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
    have hcard : (((univ.erase c).filter (fun b => Linked S s(c, b) x)).card : ℝ) ≤ 2 := by
      exact_mod_cast le_trans (Finset.card_le_card hsub) (rt_card_linked_le_two S c x)
    exact mul_le_mul_of_nonneg_right hcard (rt_width_nonneg S x)
  · rw [if_neg hx]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro b _
    rw [if_neg]
    intro h
    exact hx (rt_linked_mem_scope S h)

/-! ### The statements -/

theorem one_le_card_rtD (a b : Fin S.m) (_hab : a ≠ b) :
    1 ≤ Fintype.card ((rtGI S).D s(a, b)) := by
  rw [rt_card_rtD]
  exact Finset.prod_pos (fun x _ => S.dom_pos x)

theorem sum_logb_card_rtD_le (c : Fin S.m) :
    ∑ b ∈ univ.erase c, Real.logb 2 (Fintype.card ((rtGI S).D s(c, b))) ≤ 2 * S.cwidth c := by
  have h1 : ∑ b ∈ univ.erase c, Real.logb 2 (Fintype.card ((rtGI S).D s(c, b))) =
      ∑ b ∈ univ.erase c, ∑ x, (if Linked S s(c, b) x then S.width x else 0) :=
    Finset.sum_congr rfl (fun b _ => by rw [rt_logb_card_rtD S c b, Finset.sum_filter])
  rw [h1, Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum fun x _ => rt_term_le S c x) ?_
  simp [Shape.cwidth, Finset.mul_sum, Finset.sum_ite_mem]

theorem sum_sum_logb_card_rtD_le :
    ∑ c, ∑ b ∈ univ.erase c, Real.logb 2 (Fintype.card ((rtGI S).D s(c, b))) ≤
      2 * S.totalWidth := by
  rw [Shape.totalWidth, Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ => sum_logb_card_rtD_le S c

private theorem rt_card_cost (a : Fin S.m) (B : ℝ) (hB : S.cwidth a ≤ B)
    (s : Finset (S.Assign (S.scope a))) : s.card * (1 + 1) + 1 ≤ t1 B := by
  have hA : Fintype.card (S.Assign (S.scope a)) = ∏ x ∈ S.scope a, S.dom x := by
    simp only [Shape.Assign, Fintype.card_pi, Fintype.card_fin]
    exact Finset.prod_coe_sort (S.scope a) (fun x => S.dom x)
  have hAr : (Fintype.card (S.Assign (S.scope a)) : ℝ) = (2 : ℝ) ^ S.cwidth a := by
    rw [hA, rt_card_prod_dom]
    rfl
  have h1 : (s.card : ℝ) ≤ (Fintype.card (S.Assign (S.scope a)) : ℝ) := by
    exact_mod_cast Finset.card_le_univ s
  have h2 : (2 : ℝ) ^ S.cwidth a ≤ 2 ^ B :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hB
  have h3 : (2 : ℝ) ^ B ≤ ⌈(2 : ℝ) ^ B⌉₊ := Nat.le_ceil _
  have h4 : (s.card : ℝ) ≤ ⌈(2 : ℝ) ^ B⌉₊ := by linarith
  have hnat : s.card ≤ ⌈(2 : ℝ) ^ B⌉₊ := by exact_mod_cast h4
  unfold t1
  omega

theorem FCost_rtGI (B : ℝ) (hB : ∀ c, S.cwidth c ≤ B) : (rtGI S).FCost (t1 B) := by
  intro a z
  exact OCost.mono (cost_sum _ _ 1 (fun y _ => cost_ev _)) (rt_card_cost S a B (hB a) _)

end RingCSP.Rcsp.RT
