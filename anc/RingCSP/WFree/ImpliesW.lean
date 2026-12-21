module

public import RingCSP.SpecSpace3
public import RingCSP.WFree.WAppDefs

@[expose] public section

namespace RingCSP.WFree

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecSpace2 RingCSPSpecSpace3 RingCSP.Cont
  RingCSP.ContSp RingCSP.Cont.TM RingCSP.Cont.Y

/-- Monotonicity of `OutputsWithinTimeSpace` in the time and the space bound (one run). -/
theorem F3_TS_mono {Γ : Type} [Inhabited Γ] [Fintype Γ] (M : Cslib.Turing.SingleTapeTM Γ)
    {l l' : List Γ} {t t' s s' : ℕ}
    (h : RingCSPSpecSpace2.OutputsWithinTimeSpace M l l' t s) (ht : t ≤ t') (hs : s ≤ s') :
    RingCSPSpecSpace2.OutputsWithinTimeSpace M l l' t' s' := by
  obtain ⟨⟨m, hm, h1⟩, h2⟩ := h
  exact ⟨⟨m, hm.trans ht, h1⟩, fun i c hc => (h2 i c hc).trans hs⟩

theorem F3_encNat_length (k : ℕ) : (encNat k).length = 2 * Nat.size k + 1 := by
  simp [encNat, Nat.size_eq_bits_len, List.length_flatMap, mul_comm]

theorem F3_encNats_length (K : ℕ) : ∀ (l : List ℕ), (∀ x ∈ l, Nat.size x ≤ K) →
    (encNats l).length ≤ l.length * (2 * K + 1)
  | [], _ => by simp [encNats]
  | a :: l, h => by
      have ha : Nat.size a ≤ K := h a (by simp)
      have hl := F3_encNats_length K l (fun x hx => h x (by simp [hx]))
      have hea : (encNat a).length ≤ 2 * K + 1 := by rw [F3_encNat_length]; omega
      have hsplit : encNats (a :: l) = encNat a ++ encNats l := by simp [encNats]
      rw [hsplit, List.length_append, List.length_cons]
      nlinarith

theorem F3_hamCount_le (G : Digraph) (w : ℕ) : G.hamCount w ≤ G.n ^ G.n := by
  classical
  unfold Digraph.hamCount
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem F3_size_hamCount (G : Digraph) (hG : 2 ≤ G.n) (w : ℕ) :
    Nat.size (G.hamCount w) ≤ G.n * G.n := by
  rw [Nat.size_le]
  calc G.hamCount w ≤ G.n ^ G.n := F3_hamCount_le G w
    _ < (2 ^ G.n) ^ G.n := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
    _ = 2 ^ (G.n * G.n) := by rw [← pow_mul]

theorem F3_count_bound (G : Digraph) (hG : 2 ≤ G.n) :
    (encNats G.hamCounts).length ≤ (G.n * G.W + 1) * (2 * (G.n * G.n) + 1) := by
  have h := F3_encNats_length (G.n * G.n) G.hamCounts (by
    intro x hx
    simp only [Digraph.hamCounts, List.mem_map, List.mem_range] at hx
    obtain ⟨w, _, rfl⟩ := hx
    exact F3_size_hamCount G hG w)
  have hlen : G.hamCounts.length = G.n * G.W + 1 := by simp [Digraph.hamCounts]
  rw [hlen] at h
  exact h

/-- The polynomial algebra: `n + |input| + |output| + 1 ≤ 7 N^4` for `N = n + |input| + W + 1`. -/
theorem F3_poly (n len W out : ℕ) (hout : out ≤ (n * W + 1) * (2 * (n * n) + 1)) :
    n + len + out + 1 ≤ 7 * (n + len + W + 1) ^ 4 := by
  set N := n + len + W + 1 with hNdef
  have hN : 1 ≤ N := by omega
  have hnN : n ≤ N := by omega
  have hWN : W ≤ N := by omega
  have h1 : n * W ≤ N * N := Nat.mul_le_mul hnN hWN
  have h2 : n * W + 1 ≤ 2 * (N * N) := by nlinarith
  have h3 : n * n ≤ N * N := Nat.mul_le_mul hnN hnN
  have h4 : 2 * (n * n) + 1 ≤ 3 * (N * N) := by nlinarith
  have h5 : out ≤ (2 * (N * N)) * (3 * (N * N)) := hout.trans (Nat.mul_le_mul h2 h4)
  have h6 : N ≤ N * N := Nat.le_mul_of_pos_left N (by omega)
  have h7 : N * N ≤ (N * N) * (N * N) := Nat.le_mul_of_pos_left (N * N) (by nlinarith)
  have h8 : (N * N) * (N * N) = N ^ 4 := by ring
  have h9 : n + len ≤ N := by omega
  nlinarith

/-- **F3.** -/
theorem impliesSpace2W : ImpliesSpace2W := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `thm:tsp`, minimum: same machine, same constants; the space bound only grows.
    intro hW
    obtain ⟨c₀, hc₀, Γ, i, f, d, n, M, enc, c, e, hinj, h⟩ := hW
    refine ⟨c₀, hc₀, Γ, i, f, d, n, M, enc, c, e, hinj, fun G hG h2 => ?_⟩
    obtain ⟨o, ho, hT⟩ := h G hG h2
    refine ⟨o, ho, F3_TS_mono M hT le_rfl ?_⟩
    unfold RingCSPSpecSpace3.wfSpace RingCSPSpecSpace2.tspSpace
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) e)
  · -- `thm:tsp`, counts: the output is polynomial, so the exponent grows to `4 e`.
    intro hW a
    obtain ⟨c₀, hc₀, Γ, i, f, d, n, M, enc, c, e, hinj, h⟩ := hW a
    refine ⟨c₀, hc₀, Γ, i, f, d, n, M, enc, c * 7 ^ e, 4 * e, hinj,
      fun G hG h2 hA => ?_⟩
    have hT := h G hG h2 hA
    have hpoly := F3_poly G.n (encNats G.nats).length G.W (encNats G.hamCounts).length
      (F3_count_bound G h2)
    set N := G.n + (encNats G.nats).length + G.W + 1 with hNdef
    set C := ⌈(2 : ℝ) ^ (c₀ * RingCSPSpecCont.tspRate G.n)⌉₊ with hCdef
    have hN1 : 1 ≤ N := by omega
    have hc : c ≤ c * 7 ^ e := Nat.le_mul_of_pos_right c (by positivity)
    have hNe : N ^ e ≤ N ^ (4 * e) := Nat.pow_le_pow_right hN1 (by omega)
    have ht : RingCSPSpecCont.tspBound c₀ c e G.n G.W (encNats G.nats).length ≤
        RingCSPSpecCont.tspBound c₀ (c * 7 ^ e) (4 * e) G.n G.W (encNats G.nats).length := by
      unfold RingCSPSpecCont.tspBound
      rw [← hCdef, ← hNdef]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right C hc) hNe
    have hs : RingCSPSpecSpace3.wfSpaceOut c e G.n (encNats G.nats).length
        (encNats G.hamCounts).length ≤
        RingCSPSpecSpace2.tspSpace (c * 7 ^ e) (4 * e) G.n G.W (encNats G.nats).length := by
      unfold RingCSPSpecSpace3.wfSpaceOut RingCSPSpecSpace2.tspSpace
      rw [← hNdef]
      have h1 : (G.n + (encNats G.nats).length + (encNats G.hamCounts).length + 1) ^ e ≤
          (7 * N ^ 4) ^ e := Nat.pow_le_pow_left hpoly e
      have h2' : (7 * N ^ 4) ^ e = 7 ^ e * N ^ (4 * e) := by
        rw [mul_pow, ← pow_mul]
      calc c * (G.n + (encNats G.nats).length + (encNats G.hamCounts).length + 1) ^ e
          ≤ c * (7 ^ e * N ^ (4 * e)) := by rw [← h2']; exact Nat.mul_le_mul_left c h1
        _ = c * 7 ^ e * N ^ (4 * e) := by ring
    exact F3_TS_mono M hT ht hs
  · -- `thm:subset-cycles`, Longest Cycle
    intro hW
    obtain ⟨c₀, hc₀, Γ, i, f, d, n, M, enc, c, e, hinj, h⟩ := hW
    refine ⟨c₀, hc₀, Γ, i, f, d, n, M, enc, c, e, hinj, fun I hI => ?_⟩
    obtain ⟨o, ho, hT⟩ := h I hI
    refine ⟨o, ho, F3_TS_mono M hT le_rfl ?_⟩
    unfold RingCSPSpecSpace3.wfSpace RingCSPSpecSpace2.tspSpace
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) e)
  · -- `thm:subset-cycles`, Prize-Collecting TSP
    intro hW
    obtain ⟨c₀, hc₀, Γ, i, f, d, n, M, enc, c, e, hinj, h⟩ := hW
    refine ⟨c₀, hc₀, Γ, i, f, d, n, M, enc, c, e, hinj, fun I hI => ?_⟩
    obtain ⟨o, ho, hT⟩ := h I hI
    refine ⟨o, ho, F3_TS_mono M hT le_rfl ?_⟩
    unfold RingCSPSpecSpace3.wfSpace RingCSPSpecSpace2.tspSpace
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) e)
  · -- `thm:subset-cycles`, Orienteering
    intro hW
    obtain ⟨c₀, hc₀, Γ, i, f, d, n, M, enc, c, e, hinj, h⟩ := hW
    refine ⟨c₀, hc₀, Γ, i, f, d, n, M, enc, c, e, hinj, fun b I hI => ?_⟩
    obtain ⟨o, ho, hT⟩ := h b I hI
    refine ⟨o, ho, F3_TS_mono M hT le_rfl ?_⟩
    unfold RingCSPSpecSpace3.wfSpace RingCSPSpecSpace2.tspSpace
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) e)

end RingCSP.WFree
