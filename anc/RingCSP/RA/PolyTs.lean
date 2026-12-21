module

public import RingCSP.RA.RADefs
public import RingCSP.Front.ReducePolyT

@[expose] public section

namespace RingCSP.RA

open Groundwork RingCSP.Front

theorem postRA_polyT : PolyT postRA := by
  unfold postRA
  fun_prop

private theorem PolyTs_replicate_true {α : Type} [Enc α] {k : α → ℕ} (hk : Unary k) :
    PolyT fun x => List.replicate (k x) true := by
  have h : PolyT fun x => (List.replicate (k x) ()).map fun _ => true := by
    have hk' : PolyT fun x => List.replicate (k x) () := hk
    fun_prop
  exact h.congr fun x => by simp

private theorem PolyTs_encK {α : Type} [Enc α] {k N : α → ℕ} {G : α → RCNF} (hk : Unary k)
    (hN : Unary N) (hG : PolyT G) : PolyT fun x => encK (k x) (N x) (G x) := by
  have hNp : PolyT N := hN.poly
  have hw : Unary fun x => Nat.log2 (2 * N x) + 1 := by
    refine Unary.of_le (g := fun x => 2 * N x + 1) (((Unary.const 2).mul hN).add (Unary.const 1))
      (by fun_prop) fun x => ?_
    have := Nat.log2_le_self (2 * N x)
    omega
  have hr : PolyT fun p : α × List (ℕ × Bool) => List.range (k p.1) := PolyT.range (hk.comp PolyT.id'.fst)
  have hr2 : PolyT fun p : (α × List (ℕ × Bool)) × ℕ => List.range (Nat.log2 (2 * N p.1.1) + 1) :=
    PolyT.range (hw.comp PolyT.id'.fst.fst)
  have hs : PolyT fun p : (((α × List (ℕ × Bool)) × ℕ) × ℕ) => (Wrap.slotNat p.1.1.2[p.1.2]?).testBit p.2 :=
    PolyT.testBit (Wrap.slotNat_polyT (by fun_prop)) (by fun_prop)
  have h1 := PolyTs_replicate_true hk
  have h2 := PolyTs_replicate_true hN
  unfold encK
  fun_prop

private theorem PolyTs_kOf_le (G : RCNF) : kOf G ≤ 1 + G.flatten.length := by
  induction G with
  | nil => simp [kOf]
  | cons C G ih =>
    simp only [kOf, List.foldr_cons, List.flatten_cons, List.length_append] at ih ⊢
    omega

private theorem PolyTs_kOf_le_len (G : RCNF) : ∀ m, kOf (G.drop m) ≤ len G := by
  intro m
  calc kOf (G.drop m) ≤ 1 + (G.drop m).flatten.length := PolyTs_kOf_le _
    _ ≤ 1 + G.flatten.length := by
        have : (G.drop m).flatten.length ≤ G.flatten.length := by
          conv_rhs => rw [← List.take_append_drop m G]
          rw [List.flatten_append, List.length_append]
          omega
        omega
    _ ≤ len G := by
        clear m
        induction G with
        | nil => simp [len_nil]
        | cons C G ih =>
          have hC : C.length ≤ len C := by
            induction C with
            | nil => simp [len_nil]
            | cons l C ihC => rw [len_cons, List.length_cons]; omega
          rw [len_cons, List.flatten_cons, List.length_append]
          omega

private theorem PolyTs_kOf_polyT : PolyT kOf := by
  have h : PolyT fun G : RCNF => G.foldr (fun cl a => max cl.length a) 1 := by
    refine PolyT.foldr (g := fun (_ : RCNF) (cl : List (ℕ × Bool)) (a : ℕ) => max cl.length a) PolyT.id' (PolyT.const 1) (by fun_prop)
      ⟨fun n => 3 * n + 2, ((PB.const 3).mul PB.id').add (PB.const 2), fun G m => ?_⟩
    change len (kOf (G.drop m)) ≤ 3 * len G + 2
    have h2 := len_nat_mono (PolyTs_kOf_le_len G m)
    have h3 : Nat.size (len G) ≤ len G := Nat.size_le.2 Nat.lt_two_pow_self
    rw [len_nat (len G)] at h2
    omega
  exact h

private theorem PolyTs_kOf_unary : Unary kOf :=
  Unary.of_le (g := fun G => 1 + G.flatten.length)
    ((Unary.const 1).add (Unary.of_length (by fun_prop))) PolyTs_kOf_polyT PolyTs_kOf_le

theorem preRA_polyT : PolyT preRA := by
  have hb : PolyT fun p : List Bool × (Bool × List Unit × RCNF) =>
      encK (kOf p.2.2.2) (p.2.2.1.length + 2) (pad2 p.2.2.1.length p.2.2.2) := by
    refine PolyTs_encK (PolyTs_kOf_unary.comp (by fun_prop))
      ((Unary.of_length (by fun_prop)).add (Unary.const 2)) ?_
    unfold pad2
    fun_prop
  unfold preRA
  exact PolyT.optionElim frontW_polyT (PolyT.const []) hb

end RingCSP.RA
