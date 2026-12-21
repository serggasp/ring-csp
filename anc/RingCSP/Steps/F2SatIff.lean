module

public import RingCSP.Steps.F5Data
public import RingCSP.Steps.F6Cval
public import RingCSP.Cont.TTriples

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps RingCSPSpecCont RingCSP.Cont RingCSP.Cont.TM

private theorem FILE_evF_eq (G : Digraph) (hwf : G.WellFormed) (harcs : G.n ≤ G.arcs.length)
    (r : List ℕ) (c' : ℕ) (vals : List ℕ) :
    evF (G.nats ++ r, c', vals) = (tEv G r c' vals).isSome := by
  obtain ⟨h1, h2⟩ := parse_nats G hwf r
  show (tEvG (G.nats ++ r) c' vals).isSome = _
  unfold tEvG tEvE
  rw [h1, h2, if_pos harcs]

private theorem FILE_filter_map (N : ℕ) (φ : Fin N → Bool) (L : List ℕ) (hL : ∀ x ∈ L, x < N) :
    (L.filterMap fun x => if hx : x < N then some (⟨x, hx⟩ : Fin N) else none).map
      (fun x => (φ x).toNat) = L.map (bitsFn N φ) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ha : a < N := hL a List.mem_cons_self
    have ih' := ih (fun x hx => hL x (List.mem_cons_of_mem a hx))
    simp [List.filterMap_cons, ha, ih', bitsFn]

private theorem FILE_vals (G : Digraph) (r : List ℕ) (c' : ℕ) (φ : Fin (tNv G r) → Bool) :
    (scopeF G r c').map (fun x => (φ x).toNat) = (tScope G r c').map (bitsFn (tNv G r) φ) := by
  unfold scopeF
  exact FILE_filter_map (tNv G r) φ (tScope G r c') (fun x hx => tScope_lt G r c' x hx)

theorem sat_iff (G : Digraph) (hwf : G.WellFormed) (harcs : G.n ≤ G.arcs.length) (r : List ℕ)
    (hr : r ∈ tGuesses G) (φ : Fin (tNv G r) → Bool) :
    (∀ c' < tZ G.n, evF (G.nats ++ r, c', (scopeF G r c').map fun x => (φ x).toNat) = true) ↔
      ∀ h < tZ G.n, (cval G r (bitsFn (tNv G r) φ) h).isSome := by
  constructor
  · intro H h hh
    have := H h hh
    rw [FILE_evF_eq G hwf harcs r h, FILE_vals G r h φ, tEv_map G r h (bitsFn (tNv G r) φ)] at this
    exact this
  · intro H c' hc'
    rw [FILE_evF_eq G hwf harcs r c', FILE_vals G r c' φ, tEv_map G r c' (bitsFn (tNv G r) φ)]
    exact H c' hc'

theorem sat_false (G : Digraph) (hwf : G.WellFormed) (harcs : G.arcs.length < G.n) (r : List ℕ)
    (c' : ℕ) (vals : List ℕ) : evF (G.nats ++ r, c', vals) = false := by
  obtain ⟨h1, _⟩ := parse_nats G hwf r
  have hn : ¬ G.n ≤ G.arcs.length := by omega
  show (tEvG (G.nats ++ r) c' vals).isSome = false
  unfold tEvG
  rw [h1, if_neg hn]
  rfl

end RingCSP.Steps
