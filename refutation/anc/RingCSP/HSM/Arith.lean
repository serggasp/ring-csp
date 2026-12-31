module

public import RingCSP.HSM.Defs
public import RingCSP.HS.Index

@[expose] public section

namespace RingCSP.HSM

open RingCSPSpecHamSparse RingCSPSpecUniform Groundwork

theorem B16_size_le_self (k : ℕ) : Nat.size k ≤ k := Nat.size_le.2 Nat.lt_two_pow_self

theorem B16_pairs (l : List Bool) : (l.flatMap fun b => [true, b]).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [List.flatMap_cons, ih]; omega

theorem B16_encNat_length (k : ℕ) : (encNat k).length = 2 * Nat.size k + 1 := by
  unfold encNat
  rw [List.length_append, B16_pairs, Nat.size_eq_bits_len]
  rfl

theorem B16_encNats_length (l : List ℕ) :
    (encNats l).length = (l.map fun k => 2 * Nat.size k + 1).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h : encNats (a :: l) = encNat a ++ encNats l := rfl
    rw [h, List.length_append, ih, B16_encNat_length, List.map_cons, List.sum_cons]

theorem B16_natAbs_le_zcode (c : ℤ) : c.natAbs ≤ zcode c := by
  unfold zcode
  split_ifs with h
  · omega
  · omega

theorem B16_arith (c F A B : ℕ) (hc : c ≤ A) (hF : F ≤ B) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    c * (F * (2 * c + 2) + 2) ≤ 6 * A * A * B := by
  have h1 : F * (2 * c + 2) ≤ B * (2 * A + 2) := Nat.mul_le_mul hF (by omega)
  have h2 : B * (2 * A + 2) + 2 ≤ 6 * A * B := by nlinarith
  have h3 : F * (2 * c + 2) + 2 ≤ 6 * A * B := le_trans (Nat.add_le_add_right h1 2) h2
  calc c * (F * (2 * c + 2) + 2) ≤ A * (6 * A * B) := Nat.mul_le_mul hc h3
    _ = 6 * A * A * B := by ring

theorem tB_le (G : ZDigraph) (hG : G.WellFormed) (h2 : 2 ≤ G.n) {r : ℕ} (hr1 : 1 ≤ r)
    (hrn : r ≤ G.n) : tB (hsI G r) ≤ 16 * (G.n + 1) ^ (8 * r) := by
  have hm : G.m + G.n ≤ G.n * G.n := ZDigraph.m_le hG
  have hmN : G.m + 2 ≤ G.n * G.n := by linarith
  have hA1 : 1 ≤ G.n ^ (2 * r) := Nat.one_le_pow _ _ (by omega)
  have hB1 : 1 ≤ G.n ^ r := Nat.one_le_pow _ _ (by omega)
  have hmC : mC (hsI G r) ≤ G.n ^ (2 * r) := by
    show G.m.choose (min r G.m) ≤ _
    calc G.m.choose (min r G.m) ≤ G.m ^ (min r G.m) := Nat.choose_le_pow _ _
      _ ≤ (G.n * G.n) ^ (min r G.m) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (G.n * G.n) ^ r := Nat.pow_le_pow_right (by positivity) (min_le_left _ _)
      _ = G.n ^ (2 * r) := by rw [← pow_two, ← pow_mul]
  have hF : (hRc (hsI G r)).factorial ≤ G.n ^ r := by
    show (min r G.m).factorial ≤ G.n ^ r
    calc (min r G.m).factorial ≤ r.factorial := Nat.factorial_le (min_le_left _ _)
      _ ≤ r ^ r := Nat.factorial_le_pow r
      _ ≤ G.n ^ r := Nat.pow_le_pow_left hrn r
  have ht1 : t1B (hsI G r) ≤ 6 * G.n ^ (2 * r) * G.n ^ (2 * r) * G.n ^ r :=
    B16_arith _ _ _ _ hmC hF hA1 hB1
  have hpos : 0 < G.n ^ (2 * r) * G.n ^ (2 * r) * G.n ^ r := by positivity
  have htB : tB (hsI G r) ≤ G.n * G.n * (8 * G.n ^ (2 * r) * G.n ^ (2 * r) * G.n ^ r) := by
    show (G.m + 2) * (t1B (hsI G r) + 2) ≤ _
    apply Nat.mul_le_mul hmN
    have hpos' : 1 ≤ G.n ^ (2 * r) * G.n ^ (2 * r) * G.n ^ r := hpos
    linarith
  have hpow : G.n * G.n * (8 * G.n ^ (2 * r) * G.n ^ (2 * r) * G.n ^ r) = 8 * G.n ^ (5 * r + 2) := by
    ring
  have hfin : G.n ^ (5 * r + 2) ≤ (G.n + 1) ^ (8 * r) :=
    le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) (by omega))
  rw [hpow] at htB
  linarith

theorem B16_arcs : ∀ as : List (ℕ × ℕ × ℤ),
    (as.map fun a => size a + 1).sum ≤
        2 * (((as.map fun a => [a.1, a.2.1, zcode a.2.2]).flatten).map
          fun k => 2 * Nat.size k + 1).sum ∧
      3 * as.length ≤ (((as.map fun a => [a.1, a.2.1, zcode a.2.2]).flatten).map
          fun k => 2 * Nat.size k + 1).sum
  | [] => by simp
  | a :: as => by
    obtain ⟨ih1, ih2⟩ := B16_arcs as
    have hc : Nat.size a.2.2.natAbs ≤ Nat.size (zcode a.2.2) :=
      Nat.size_le_size (B16_natAbs_le_zcode _)
    have ha1 : size a + 1 ≤ 2 * ((2 * Nat.size a.1 + 1) + (2 * Nat.size a.2.1 + 1) +
        (2 * Nat.size (zcode a.2.2) + 1)) := by
      simp only [size_prod, size_nat, size_int]
      omega
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatten_cons,
      List.map_append, List.sum_append, List.map_nil] at *
    constructor <;> omega

theorem B16_sum_le (s : ℕ) : ∀ (l : List ℕ), (∀ x ∈ l, size x ≤ s) →
    (l.map fun x => size x + 1).sum ≤ l.length * (s + 1)
  | [], _ => by simp
  | a :: l, h => by
    have h1 := h a (by simp)
    have h2 := B16_sum_le s l (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem B16_size_list (s : ℕ) (l : List ℕ) (hs : ∀ x ∈ l, size x ≤ s) :
    size l ≤ l.length * (s + 1) + 1 := by
  rw [size_list]
  have := B16_sum_le s l hs
  omega

theorem size_hsI_le (G : ZDigraph) {r : ℕ} (hrn : r ≤ G.n) (hnm : G.n ≤ G.m) (i : ℕ)
    {Zl : List ℕ} (hZ : ∀ j ∈ Zl, j < G.m) (hZl : Zl.length ≤ r) :
    size (hsI G r, Zl) ≤ 8 * ((alsxInput G r i).length + 1) ^ 2 := by
  have hlen : (alsxInput G r i).length =
      (2 * Nat.size r + 1) + (2 * Nat.size i + 1) + (2 * Nat.size G.n + 1) +
        (2 * Nat.size G.m + 1) + (((G.arcs.map fun a => [a.1, a.2.1, zcode a.2.2]).flatten).map
          fun k => 2 * Nat.size k + 1).sum := by
    unfold alsxInput
    rw [B16_encNats_length]
    simp only [ZDigraph.nats, ZDigraph.m, List.map_cons, List.sum_cons, List.map_append,
      List.sum_append, List.map_nil, List.sum_nil]
    omega
  obtain ⟨hX, hY⟩ := B16_arcs G.arcs
  have hsz : size (hsI G r, Zl) =
      (size r + (size G.n + ((G.arcs.map fun a => size a + 1).sum + 1))) + size Zl := rfl
  have hsize_list : size Zl ≤ r * ((alsxInput G r i).length + 1) + 1 := by
    have h3 : G.m ≤ (alsxInput G r i).length := by
      rw [hlen]
      have : G.m = G.arcs.length := rfl
      omega
    have hb := B16_size_list ((alsxInput G r i).length) Zl (by
      intro x hx
      have h1 := hZ x hx
      have h2 := B16_size_le_self x
      show Nat.size x + 1 ≤ _
      omega)
    have hm := Nat.mul_le_mul_right ((alsxInput G r i).length + 1) hZl
    omega
  have hrl : r ≤ (alsxInput G r i).length := by
    have : G.m = G.arcs.length := rfl
    rw [hlen] at *
    omega
  have hrl' : r * ((alsxInput G r i).length + 1) ≤
      (alsxInput G r i).length * ((alsxInput G r i).length + 1) :=
    Nat.mul_le_mul_right _ hrl
  rw [hsz]
  have hsr : size r = Nat.size r + 1 := rfl
  have hsn : size G.n = Nat.size G.n + 1 := rfl
  rw [hsr, hsn]
  rw [hlen] at hrl' hsize_list ⊢
  nlinarith

end RingCSP.HSM
