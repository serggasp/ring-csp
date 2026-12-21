module

public import RingCSP.WR.WRDefs
public import VariableBound.Net.Main
public import VariableBound.Params.Ineq

@[expose] public section

namespace RingCSP.WR

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate Finset
open Groundwork Groundwork.Prog PaddedDescent.F VariableBound VariableBound.Net
open ClauseBound.ParityChecks (LD Vof)
open PaddedDescent.F.Mark (qv WfL occ)

/-- `capD` is symmetric. -/
private theorem WRN2_capD_comm (g n : ℕ) (D : Dat) (y a b : ℕ) :
    capD g n D y a b = capD g n D y b a := by
  simp only [capD, tst, mu, min_comm a b, max_comm a b]

/-- Sums over the scope of node `a` are sums over the other nodes. -/
private theorem WRN2_sum_scope {M : Type*} [AddCommMonoid M] (g : ℕ) (a : Fin g)
    (F : Fin g × Fin g → M) :
    ∑ i ∈ univ.filter (fun i => (prOf g i).1 = a ∨ (prOf g i).2 = a), F (prOf g i) =
      ∑ b ∈ univ.erase a, F (min a b, max a b) := by
  have hmem : ∀ b ∈ (univ : Finset (Fin g)).erase a, (min a b, max a b) ∈ prs g := by
    intro b hb
    have hb' : b ≠ a := (mem_erase.1 hb).1
    simp only [prs, pairs, mem_filter, mem_univ, true_and]
    rcases lt_or_gt_of_ne hb' with h | h
    · simp [min_eq_right h.le, max_eq_left h.le, h]
    · simp [min_eq_left h.le, max_eq_right h.le, h]
  have hpr : ∀ i, prOf g i ∈ prs g := fun i => ((prEq g).symm i).2
  have hlt : ∀ i, (prOf g i).1 < (prOf g i).2 := fun i => by
    have := hpr i
    simpa [prs, pairs] using this
  have hof : ∀ p (hp : p ∈ prs g), prOf g (prEq g ⟨p, hp⟩) = p := fun p hp => by
    simp [prOf]
  symm
  refine Finset.sum_bij' (fun b hb => prEq g ⟨(min a b, max a b), hmem b hb⟩)
    (fun i _ => other g a i) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    simp only [mem_filter, mem_univ, true_and, hof]
    rcases le_total a b with h | h
    · left; simp [min_eq_left h]
    · right; simp [max_eq_left h]
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    simp only [mem_erase, mem_univ, and_true, other]
    split_ifs with h1
    · intro h; have := hlt i; rw [h1, h] at this; exact lt_irrefl _ this
    · rw [← (hi.resolve_left h1)]; exact ne_of_lt (hlt i)
  · intro b hb
    have hb' : b ≠ a := (mem_erase.1 hb).1
    simp only [other, hof]
    rcases le_total a b with h | h
    · simp [min_eq_left h, max_eq_right h]
    · have : min a b ≠ a := by rw [min_eq_right h]; exact hb'
      simp [min_eq_right h, hb']
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    have hp : (min a (other g a i), max a (other g a i)) = prOf g i := by
      simp only [other]
      split_ifs with h1
      · have := hlt i; rw [h1] at this
        ext <;> simp [min_eq_left this.le, max_eq_right this.le, h1]
      · have h2 := hi.resolve_left h1
        have := hlt i; rw [h2] at this
        ext <;> simp [min_eq_right this.le, max_eq_left this.le, h2]
    have : (⟨(min a (other g a i), max a (other g a i)), hmem _ (by
        simp only [mem_erase, mem_univ, and_true, other]
        split_ifs with h1
        · intro h; have := hlt i; rw [h1, h] at this; exact lt_irrefl _ this
        · rw [← (hi.resolve_left h1)]; exact ne_of_lt (hlt i))⟩ : {p // p ∈ prs g}) =
        (prEq g).symm i := Subtype.ext hp
    simp only [this, Equiv.apply_symm_apply]
  · intro b hb
    simp [hof]

/-- The sum over the scope of `a` of `c_i + 1`. -/
private theorem WRN2_sum_cap (g n : ℕ) (D : Dat) (y : ℕ) (a : Fin g) :
    ∑ i ∈ univ.filter (fun i : Fin (prs g).card => (prOf g i).1 = a ∨ (prOf g i).2 = a),
      (capD g n D y (prOf g i).1 (prOf g i).2 + 1) =
      ∑ b ∈ univ.erase a, (capD g n D y a b + 1) := by
  rw [WRN2_sum_scope g a (fun p => capD g n D y p.1 p.2 + 1)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases le_total a b with h | h
  · simp [min_eq_left h, max_eq_right h]
  · simp [min_eq_right h, max_eq_left h, WRN2_capD_comm g n D y b.val a.val]

/-- The width of the constraint of node `a`. -/
private theorem WRN2_cwidth (g n : ℕ) (D : Dat) (y : ℕ) (a : Fin g) :
    (netShape g n D y).cwidth a = ((∑ b ∈ univ.erase a, (capD g n D y a b + 1) : ℕ) : ℝ) := by
  rw [← WRN2_sum_cap]
  simp only [Shape.cwidth, Shape.width, netShape]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  push_cast; ring

/-- The number of assignments of the scope of node `a`. -/
private theorem WRN2_card_assign (g n : ℕ) (D : Dat) (y : ℕ) (a : Fin g) :
    Fintype.card ((netShape g n D y).Assign ((netShape g n D y).scope a)) =
      2 ^ (∑ b ∈ univ.erase a, (capD g n D y a b + 1)) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Finset.prod_coe_sort ((netShape g n D y).scope a) (fun i => (netShape g n D y).dom i)]
  rw [← WRN2_sum_cap, ← Finset.prod_pow_eq_pow_sum]
  rfl

/-- The scope of node `a` has `g - 1` pairs. -/
private theorem WRN2_card_scope (g n : ℕ) (D : Dat) (y : ℕ) (a : Fin g) :
    ((netShape g n D y).scope a).card = g - 1 := by
  have := WRN2_sum_scope g a (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at this
  show (univ.filter fun i : Fin (prs g).card => (prOf g i).1 = a ∨ (prOf g i).2 = a).card = g - 1
  rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

/-- `log₂ x ≤ ⌈log₂ x⌉`. -/
private theorem WRN2_lg_le_clog (x : ℕ) : lg (x : ℝ) ≤ (Nat.clog 2 x : ℝ) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [lg]
  have h1 : (x : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 x := by exact_mod_cast Nat.le_pow_clog one_lt_two x
  have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by exact_mod_cast hx) h1
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2

/-- The total of the network of an admissible profile. -/
private theorem WRN2_U {k n Δ ν : ℕ} (Φ : Fml) (hocc : ∀ v, (occ Φ v).length ≤ Δ)
    (hm : Φ.length ≤ Δ * n) (hΔ : 2 ≤ Δ) (hν : 1 ≤ ν) (hC : ChkOK k n Δ Φ) (y : ℕ)
    (hy : admD k (gW n) n (nbW n Δ) (MW n Δ ν Φ) (Φ, chk n Δ Φ) true y = true) :
    (netDN (gW n) (ctx (gW n) n (Φ, chk n Δ Φ) y true)).U ≤ UW k n Δ ν := by
  have hg0 : 0 < gW n := lt_of_lt_of_le two_pos (le_max_left _ _)
  by_cases hsm : Φ.length ≤ nbW n Δ
  · have hchk : chk n Δ Φ = [] := by simp [chk, hsm]
    have hwf := hC.wf
    rw [hchk] at hy hwf ⊢
    have h := (Main.small k (gW n) n Δ (nbW n Δ) (MW n Δ ν Φ) Φ true y hg0 hwf hocc hsm hy).2
    have hnb : nbW n Δ ≤ n := by
      have h1 := hC.isNb.2.1
      have h2 : 2 ^ nbW n Δ ≤ (2 * Δ) ^ nbW n Δ := Nat.pow_le_pow_left (by omega) _
      have h3 : 2 ^ nbW n Δ ≤ 2 ^ n := h2.trans h1
      exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h3
    have h4 : 2 * (k - 1) * nbW n Δ ≤ 6 * k * (n + LD Δ) := by
      have : k - 1 ≤ k := Nat.sub_le _ _
      calc 2 * (k - 1) * nbW n Δ ≤ 6 * k * n := by
            have := Nat.mul_le_mul this hnb
            nlinarith
        _ ≤ 6 * k * (n + LD Δ) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    unfold UW
    omega
  · rw [not_le] at hsm
    have hset : Setting k n Δ (nbW n Δ) (MW n Δ ν Φ) (Φ, chk n Δ Φ) :=
      { wf := hC.wf, two := hΔ, occ_le := hocc, m_le := hm, isNb := hC.isNb, lt_m := hsm,
        r_le := le_trans hC.r_le (Nat.le_add_right _ _), one_le := le_trans hν (Nat.le_add_left _ _),
        row := hC.row }
    have h := Main.u k (gW n) n Δ (nbW n Δ) (MW n Δ ν Φ) (Φ, chk n Δ Φ) true y hg0 hset hy
    have hL : lg (2 * Δ) ≤ (LD Δ : ℝ) := by
      have := WRN2_lg_le_clog (2 * Δ); push_cast at this; exact this
    have hL2 : 2 ≤ lg (2 * Δ) := Ineq.two_le_lg hΔ
    have hΔR : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    have hL3 : lg (96 * Δ * lg (2 * Δ)) ≤ (Nat.clog 2 (96 * Δ * LD Δ) : ℝ) := by
      have h1 : lg (96 * Δ * lg (2 * Δ)) ≤ lg ((96 * Δ * LD Δ : ℕ) : ℝ) := by
        apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
        push_cast
        gcongr
      exact h1.trans (WRN2_lg_le_clog _)
    have hL4 : 0 ≤ lg (96 * Δ * lg (2 * Δ)) := by
      apply Real.logb_nonneg (by norm_num)
      nlinarith
    have hM : (MW n Δ ν Φ : ℝ) ≤ 13 * n + ν := by
      have := hC.rb_le
      unfold MW
      push_cast
      have : (rbW n Δ Φ : ℝ) ≤ 13 * n := by exact_mod_cast this
      linarith
    have hk : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le _ _
    have hfin : ((netDN (gW n) (ctx (gW n) n (Φ, chk n Δ Φ) y true)).U : ℝ) ≤ (UW k n Δ ν : ℝ) := by
      refine h.trans ?_
      unfold UW
      push_cast
      have e1 : 6 * ((k - 1 : ℕ) : ℝ) * (n + lg (2 * Δ)) ≤ 6 * k * (n + LD Δ) := by
        gcongr
      have e2 : 2 * (k : ℝ) * (MW n Δ ν Φ : ℝ) * lg (96 * Δ * lg (2 * Δ)) ≤
          2 * k * (13 * n + ν) * (Nat.clog 2 (96 * Δ * LD Δ) : ℝ) := by
        gcongr
      linarith
    exact_mod_cast hfin

/-- The sizes of the instance of an admissible profile of a sparse formula. -/
theorem netShape_sizes {k n Δ ν : ℕ} (Φ : Fml) (hk : 2 ≤ k) (hψ : WfL k n [Φ])
    (hocc : ∀ v, (occ Φ v).length ≤ Δ) (hm : Φ.length ≤ Δ * n) (hΔ : 2 ≤ Δ)
    (hn : 29 * LD Δ + 19 ≤ n) (hν : 1 ≤ ν) (hC : ChkOK k n Δ Φ) (y : ℕ)
    (hy : admD k (gW n) n (nbW n Δ) (MW n Δ ν Φ) (Φ, chk n Δ Φ) true y = true) :
    let S := netShape (gW n) n (Φ, chk n Δ Φ) y
    S.Reduced ∧ S.totalWidth ≤ (UW k n Δ ν + gW n ^ 2 : ℕ) ∧ S.maxWidth ≤ (PW n Δ + gW n : ℕ) ∧
      (∀ a : Fin (gW n), qv (gW n) n + (tch (gW n) n (Φ, chk n Δ Φ) a).length ≤ PW n Δ) ∧
      Fintype.card (EvalIdx S) ≤ nValW n Δ ∧
      (∀ a z, |WD (gW n) n (Φ, chk n Δ Φ) y true a z| ≤ 2 ^ BD k (13 * n + ν)) := by
  intro S
  have hg2 : 2 ≤ gW n := le_max_left _ _
  have hg0 : 0 < gW n := by omega
  set g := gW n with hg_def
  set D : Dat := (Φ, chk n Δ Φ) with hD
  set N := netDN g (ctx g n D y true) with hN
  have hsz : N.Sized (PW n Δ) (BD k (MW n Δ ν Φ)) :=
    Main.sized k g n Δ (nbW n Δ) (MW n Δ ν Φ) (tbMax n Δ) (10 * n) (sbMax Δ) D true y hg0
      (by positivity) hC.wf hocc hC.r10 (fun L hL => by exact_mod_cast hC.sb L hL) hC.col hy
  have hc : ∀ a b : Fin g, N.c a b = capD g n D y a b := by
    intro a b; simp [N, netDN, netD, ctx, rep]
  have hW : ∀ (a : Fin g) z, N.W a z = WD g n D y true a z := by
    intro a z; simp [N, netDN, netD, ctx, rep]
  have hSa : ∀ a : Fin g, N.S a = words (qv g n + (tch g n D a).length) := by
    intro a; simp [N, netDN, netD, ctx, rep]
  have hdom : ∀ i, S.dom i = 2 ^ (capD g n D y (prOf g i).1 (prOf g i).2 + 1) := fun i => rfl
  have hcN : ∀ a : Fin g, ∑ b ∈ univ.erase a, (N.c a b + 1) =
      ∑ b ∈ univ.erase a, (capD g n D y a b + 1) := fun a => by simp_rw [hc]
  have hsumc : ∀ a : Fin g, ∑ b ∈ univ.erase a, (capD g n D y a b + 1) ≤ PW n Δ + g := by
    intro a
    rw [← hcN, Finset.sum_add_distrib]
    have h1 := hsz.sum_c a
    have h2 : ∑ b ∈ (univ : Finset (Fin g)).erase a, (1 : ℕ) ≤ g := by
      simp only [sum_const, smul_eq_mul, mul_one]
      exact (card_erase_le).trans (by simp)
    omega
  have hcwR : ∀ a : Fin g, S.cwidth a = ((∑ b ∈ univ.erase a, (capD g n D y a b + 1) : ℕ) : ℝ) :=
    fun a => WRN2_cwidth g n D y a
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show 0 < g; exact hg0
  · intro a
    rw [← card_pos]
    have h := WRN2_card_scope g n D y a
    exact (by omega : 0 < g - 1).trans_eq h.symm
  · intro i
    rw [hdom i]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  · intro i
    exact ⟨(prOf g i).1, Finset.mem_filter.2 ⟨mem_univ _, Or.inl rfl⟩⟩
  · -- total width
    have hU : N.U ≤ UW k n Δ ν := WRN2_U Φ hocc hm hΔ hν hC y hy
    have hnat : ∑ a : Fin g, ∑ b ∈ univ.erase a, (capD g n D y a b + 1) ≤ UW k n Δ ν + g ^ 2 := by
      have e : ∑ a : Fin g, ∑ b ∈ univ.erase a, (capD g n D y a b + 1) =
          N.U + ∑ a : Fin g, ∑ b ∈ (univ : Finset (Fin g)).erase a, 1 := by
        rw [Network.U, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← hcN, Finset.sum_add_distrib]
      have e2 : ∑ a : Fin g, ∑ b ∈ (univ : Finset (Fin g)).erase a, (1 : ℕ) ≤ g ^ 2 := by
        calc ∑ a : Fin g, ∑ b ∈ (univ : Finset (Fin g)).erase a, (1 : ℕ)
            ≤ ∑ a : Fin g, g := by
              refine Finset.sum_le_sum fun a _ => ?_
              simp only [sum_const, smul_eq_mul, mul_one]
              exact (card_erase_le).trans (by simp)
          _ = g ^ 2 := by simp [sq]
      rw [e]; omega
    show ∑ a : Fin g, S.cwidth a ≤ _
    rw [Finset.sum_congr rfl fun a _ => hcwR a]
    exact_mod_cast hnat
  · -- maximal width
    have : Nonempty (Fin g) := ⟨⟨0, hg0⟩⟩
    show (⨆ a : Fin g, S.cwidth a) ≤ _
    refine ciSup_le fun a => ?_
    rw [hcwR a]
    exact_mod_cast hsumc a
  · intro a
    have h := hsz.card_S a
    rw [hSa a, card_words] at h
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h
  · -- the number of node values
    rw [Fintype.card_sigma]
    have hca : ∀ a : Fin g, Fintype.card (S.Assign (S.scope a)) ≤ 2 ^ (PW n Δ + g) := by
      intro a
      rw [WRN2_card_assign]
      exact Nat.pow_le_pow_right (by norm_num) (hsumc a)
    calc ∑ a : Fin g, Fintype.card (S.Assign (S.scope a)) ≤ ∑ _a : Fin g, 2 ^ (PW n Δ + g) :=
          Finset.sum_le_sum fun a _ => hca a
      _ = nValW n Δ := by simp [nValW, g]
  · -- the values
    intro a z
    have hB : (2 : ℤ) ^ BD k (MW n Δ ν Φ) ≤ 2 ^ BD k (13 * n + ν) := by
      apply pow_le_pow_right₀ (by norm_num)
      unfold BD MW
      have := hC.rb_le
      gcongr
    by_cases ha : a < g
    · have h := hsz.abs_W ⟨a, ha⟩ z
      rw [hW] at h
      exact h.trans hB
    · unfold WD
      split_ifs
      · have hf : ((List.range D.2.length).filter fun j => home g j == a) = [] := by
          rw [List.filter_eq_nil_iff]
          intro j _
          have := Nat.mod_lt j hg0
          simp [home]; omega
        rw [hf]
        simp
        exact one_le_pow₀ (by norm_num)
      · simp

/-- The number of profiles tried. -/
theorem length_admList_le {k n Δ ν : ℕ} (Φ : Fml) (hC : ChkOK k n Δ Φ) :
    (admList k (gW n) n (nbW n Δ) (MW n Δ ν Φ) (Φ, chk n Δ Φ)).length ≤ nPrW n Δ := by
  calc (admList k (gW n) n (nbW n Δ) (MW n Δ ν Φ) (Φ, chk n Δ Φ)).length
        ≤ nPr (gW n) (Φ, chk n Δ Φ) := by
          unfold admList
          exact (List.length_filter_le _ _).trans (by simp)
    _ = ((objs (Φ, chk n Δ Φ)).length + 1) ^ (2 * gW n ^ 2) := by
          simp only [nPr, PaddedDescent.F.Mark.nProf]; ring_nf
    _ ≤ nPrW n Δ := Nat.pow_le_pow_left (by have := hC.objs; omega) _

end RingCSP.WR
