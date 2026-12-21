module

public import RingCSP.Steps.ChkDefsB
import VariableBound.Params.Cert
import ClauseBound.ParityChecks.CertLib

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps PaddedDescent.F Groundwork

open ClauseBound.ParityChecks.CertLib

/-- `Pairwise (· < ·)` as a test on neighbours. -/
theorem S36_pw : ∀ l : List ℕ, l.Pairwise (· < ·) ↔ ∀ q ∈ l.zip l.tail, q.1 < q.2
  | [] => by simp
  | [a] => by simp
  | a :: b :: t => by
    have ih := S36_pw (b :: t)
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at ih ⊢
    rw [List.pairwise_cons, ih]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1 b (List.mem_cons_self ..), h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun x hx => ?_, h2⟩
      have hp : (b :: t).Pairwise (· < ·) := (S36_pw (b :: t)).2 (by simpa using h2)
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h1
      · exact h1.trans (List.rel_of_pairwise_cons hp hx)

/-- `structB` as a Boolean expression. -/
theorem S36_sb (m nb rb tb : ℕ) (L : List (List ℕ)) : structB m nb rb tb L =
    (decide (L.length ≤ rb) && L.all (fun l => ((l.zip l.tail).all fun q => decide (q.1 < q.2)) &&
      l.all (fun E => decide (E < m)) && decide (nb * l.length ≤ 16 * m)) &&
      (List.range m).all fun E => decide ((L.filter fun l => l.contains E).length ≤ tb + 2)) := by
  unfold structB VariableBound.StructD
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true, S36_pw, List.mem_range, and_assoc]

/-- The ℚ test of `tbF`, with the denominator cleared. -/
theorem S36_tb (m nb rb c : ℕ) : decide ((m : ℚ) * (1 + AppVariables.pp nb) ^ rb ≤ 2 ^ c) =
    if nb = 0 then decide (m ≤ 2 ^ c) else decide (m * (15 * nb + 16) ^ rb ≤ 2 ^ c * (15 * nb) ^ rb) := by
  split_ifs with h
  · subst h; simp [AppVariables.pp]; exact_mod_cast Iff.rfl
  · rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    have hpos : (0 : ℚ) < 15 * nb := by positivity
    have : (1 + AppVariables.pp nb) = (15 * nb + 16 : ℚ) / (15 * nb) := by
      unfold AppVariables.pp; field_simp
    rw [this, div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hpos _)]
    exact_mod_cast Iff.rfl

theorem S36_rb_le (β : ℕ) : rbF β ≤ 3 * β + 4 := by
  unfold rbF
  cases h : (List.range (3 * β + 4)).find? fun r => decide (3 ^ r * 2 ^ β < 4 ^ r) with
  | none => simp
  | some r => simpa using (List.mem_range.1 (List.mem_of_find?_eq_some h)).le

theorem S36_tb_le (m nb rb : ℕ) : tbF m nb rb ≤ m + rb + 2 := by
  unfold tbF
  cases h : (List.range (m + rb + 2)).find? fun c =>
      decide ((m : ℚ) * (1 + AppVariables.pp nb) ^ rb ≤ 2 ^ c) with
  | none => simp
  | some r => simpa using (List.mem_range.1 (List.mem_of_find?_eq_some h)).le

variable {α : Type} [Enc α]

theorem S36_rb_unary {β : α → ℕ} (hβ : Unary β) : Unary fun x => rbF (β x) := by
  have hN : Unary fun x => 3 * β x + 4 := ((Unary.const 3).mul hβ).add (Unary.const 4)
  have hmin : Unary fun p : α × ℕ => min p.2 (3 * β p.1 + 4) :=
    unary_min_right PolyT.id'.snd (hN.comp PolyT.id'.fst)
  have hb : Unary fun p : α × ℕ => β p.1 := hβ.comp PolyT.id'.fst
  have hf : PolyT fun x => ((List.range (3 * β x + 4)).find? fun r =>
      decide (3 ^ min r (3 * β x + 4) * 2 ^ β x < 4 ^ min r (3 * β x + 4))).getD 0 :=
    PolyT.optionGetD (PolyT.find? (PolyT.decide_lt ((PolyT.pow_unary (PolyT.const 3) hmin).mul
      (PolyT.two_pow hb)) (PolyT.pow_unary (PolyT.const 4) hmin)) (PolyT.range hN)) (PolyT.const 0)
  refine Unary.of_le hN (hf.congr fun x => ?_) fun x => S36_rb_le _
  unfold rbF
  rw [List.find?_congr fun r hr => by rw [min_eq_left (List.mem_range.1 hr).le]]

theorem S36_tb_unary {m nb rb : α → ℕ} (hm : Unary m) (hnb : Unary nb) (hrb : Unary rb) :
    Unary fun x => tbF (m x) (nb x) (rb x) := by
  have hN : Unary fun x => m x + rb x + 2 := (hm.add hrb).add (Unary.const 2)
  have hmin : Unary fun p : α × ℕ => min p.2 (m p.1 + rb p.1 + 2) :=
    unary_min_right PolyT.id'.snd (hN.comp PolyT.id'.fst)
  have hm' : PolyT fun p : α × ℕ => m p.1 := PolyT.comp hm.poly PolyT.id'.fst
  have hnb' : PolyT fun p : α × ℕ => 15 * nb p.1 := (PolyT.const 15).mul (PolyT.comp hnb.poly PolyT.id'.fst)
  have hrb' : Unary fun p : α × ℕ => rb p.1 := hrb.comp PolyT.id'.fst
  have ht : PolyT fun p : α × ℕ => if nb p.1 = 0 then decide (m p.1 ≤ 2 ^ min p.2 (m p.1 + rb p.1 + 2))
      else decide (m p.1 * (15 * nb p.1 + 16) ^ rb p.1 ≤
        2 ^ min p.2 (m p.1 + rb p.1 + 2) * (15 * nb p.1) ^ rb p.1) :=
    PolyT.ite' (PolyT.decide_eq (PolyT.comp hnb.poly PolyT.id'.fst) (PolyT.const 0))
      (PolyT.decide_le hm' (PolyT.two_pow hmin))
      (PolyT.decide_le (hm'.mul (PolyT.pow_unary (hnb'.add (PolyT.const 16)) hrb'))
        ((PolyT.two_pow hmin).mul (PolyT.pow_unary hnb' hrb')))
  have hf := PolyT.optionGetD (PolyT.find? (f := fun x c => if nb x = 0 then decide (m x ≤ 2 ^ min c (m x + rb x + 2))
      else decide (m x * (15 * nb x + 16) ^ rb x ≤ 2 ^ min c (m x + rb x + 2) * (15 * nb x) ^ rb x)) ht (PolyT.range hN)) (PolyT.const 0)
  refine Unary.of_le hN (hf.congr fun x => ?_) fun x => S36_tb_le _ _ _
  unfold tbF
  rw [List.find?_congr fun c hc => by
    rw [min_eq_left (List.mem_range.1 hc).le, ← S36_tb]]

theorem parA_unary {α : Type} [Enc α] (nn nbb : α → ℕ) (F : α → FmlS) (hn : Unary nn)
    (hnb : Unary nbb) (hF : PolyT F) :
    Unary (fun x => (parA (nn x) (nbb x) (F x)).1) ∧ Unary (fun x => (parA (nn x) (nbb x) (F x)).2.1) ∧
      Unary (fun x => (parA (nn x) (nbb x) (F x)).2.2.1) ∧
      Unary (fun x => (parA (nn x) (nbb x) (F x)).2.2.2) := by
  have hm : Unary fun x => (F x).length := Unary.of_length hF
  have hβ : Unary fun x => AppVariables.beta (nn x) (F x).length (nbb x) :=
    VariableBound.Cert.beta_unary hn hm.poly hnb
  have hr := S36_rb_unary hβ
  exact ⟨hm, hβ, hr, S36_tb_unary hm hnb hr⟩

theorem evW_polyT {α : Type} [Enc α] (ev : α → List (List ℕ) → ℤ) (m nb rb tb : α → ℕ)
    (hev : PolyT fun p : α × List (List ℕ) => ev p.1 p.2) (hm : Unary m) (hnb : Unary nb)
    (hrb : Unary rb) (htb : Unary tb) :
    PolyT fun p : α × List (List ℕ) => evW (ev p.1) (m p.1) (nb p.1) (rb p.1) (tb p.1) p.2 := by
  have hm' : Unary fun p : α × List (List ℕ) => m p.1 := hm.comp PolyT.id'.fst
  have hrb' : PolyT fun p : α × List (List ℕ) => rb p.1 := PolyT.comp hrb.poly PolyT.id'.fst
  have hs : PolyT fun p : α × List (List ℕ) => structB (m p.1) (nb p.1) (rb p.1) (tb p.1) p.2 := by
    refine PolyT.congr ?_ fun p => (S36_sb _ _ _ _ _).symm
    have hr := PolyT.range hm'
    have hA : PolyT fun p : α × List (List ℕ) => decide (p.2.length ≤ rb p.1) :=
      PolyT.decide_le (PolyT.length PolyT.id'.snd) hrb'
    have hB1 : PolyT fun q : (α × List (List ℕ)) × List ℕ => (q.2.zip q.2.tail).all fun r => decide (r.1 < r.2) :=
      PolyT.all (f := fun (_ : (α × List (List ℕ)) × List ℕ) (r : ℕ × ℕ) => decide (r.1 < r.2)) (l := fun q : (α × List (List ℕ)) × List ℕ => q.2.zip q.2.tail)
        (PolyT.decide_lt (PolyT.fst PolyT.id'.snd) (PolyT.snd PolyT.id'.snd))
        (PolyT.zip PolyT.id'.snd (PolyT.tail PolyT.id'.snd))
    have hB2m : PolyT fun r : ((α × List (List ℕ)) × List ℕ) × ℕ => m r.1.1.1 :=
      PolyT.comp (f := m) (g := fun r : ((α × List (List ℕ)) × List ℕ) × ℕ => r.1.1.1) hm.poly
        (PolyT.fst (PolyT.fst (PolyT.fst PolyT.id')))
    have hB2t : PolyT fun r : ((α × List (List ℕ)) × List ℕ) × ℕ => decide (r.2 < m r.1.1.1) :=
      PolyT.decide_lt PolyT.id'.snd hB2m
    have hB2 : PolyT fun q : (α × List (List ℕ)) × List ℕ => q.2.all fun E => decide (E < m q.1.1) :=
      PolyT.all (f := fun (q : (α × List (List ℕ)) × List ℕ) (E : ℕ) => decide (E < m q.1.1)) (l := fun q : (α × List (List ℕ)) × List ℕ => q.2)
        hB2t PolyT.id'.snd
    have hB3 : PolyT fun q : (α × List (List ℕ)) × List ℕ => decide (nb q.1.1 * q.2.length ≤ 16 * m q.1.1) :=
      PolyT.decide_le (PolyT.mul (PolyT.comp (f := nb) (g := fun q : (α × List (List ℕ)) × List ℕ => q.1.1) hnb.poly
          (PolyT.fst (PolyT.fst PolyT.id'))) (PolyT.length PolyT.id'.snd))
        (PolyT.mul (PolyT.const 16) (PolyT.comp (f := m) (g := fun q : (α × List (List ℕ)) × List ℕ => q.1.1) hm.poly
          (PolyT.fst (PolyT.fst PolyT.id'))))
    have hB : PolyT fun p : α × List (List ℕ) => p.2.all fun l => ((l.zip l.tail).all fun q => decide (q.1 < q.2)) &&
        l.all (fun E => decide (E < m p.1)) && decide (nb p.1 * l.length ≤ 16 * m p.1) :=
      PolyT.all (f := fun (p : α × List (List ℕ)) (l : List ℕ) => ((l.zip l.tail).all fun q => decide (q.1 < q.2)) &&
        l.all (fun E => decide (E < m p.1)) && decide (nb p.1 * l.length ≤ 16 * m p.1)) (l := fun p => p.2)
        (PolyT.and' (PolyT.and' hB1 hB2) hB3) PolyT.id'.snd
    have hC1 : PolyT fun q : (α × List (List ℕ)) × ℕ => (q.1.2.filter fun l => l.contains q.2).length :=
      PolyT.length (PolyT.filter (f := fun (q : (α × List (List ℕ)) × ℕ) (l : List ℕ) => l.contains q.2) (l := fun q : (α × List (List ℕ)) × ℕ => q.1.2)
        (PolyT.contains (PolyT.snd PolyT.id'.fst) PolyT.id'.snd) (PolyT.snd PolyT.id'.fst))
    have hC : PolyT fun p : α × List (List ℕ) =>
        (List.range (m p.1)).all fun E => decide ((p.2.filter fun l => l.contains E).length ≤ tb p.1 + 2) :=
      PolyT.all (f := fun (p : α × List (List ℕ)) (E : ℕ) => decide ((p.2.filter fun l => l.contains E).length ≤ tb p.1 + 2))
        (l := fun p : α × List (List ℕ) => List.range (m p.1))
        (PolyT.decide_le hC1 (PolyT.add (PolyT.comp (f := tb) (g := fun q : (α × List (List ℕ)) × ℕ => q.1.1) htb.poly
          (PolyT.fst (PolyT.fst PolyT.id'))) (PolyT.const 2))) hr
    exact PolyT.and' (PolyT.and' hA hB) hC
  unfold evW
  exact PolyT.ite' (PolyT.decide_eq_true hs) hev (PolyT.const 0)

end RingCSP.Steps
