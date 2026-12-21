module

public import RingCSP.HS.Basic

@[expose] public section

namespace RingCSPSpecHamSparse.ZDigraph

open Classical

variable {G : ZDigraph}

/-- The successor function on `ℕ` (identity beyond the vertex set). -/
noncomputable def A02_t {n : ℕ} (s : Fin n → Fin n) (v : ℕ) : ℕ :=
  if h : v < n then ((s ⟨v, h⟩ : Fin n) : ℕ) else v

/-- `ρ y`: the first vertex of `X` on the walk `y, t y, t² y, …`. -/
noncomputable def A02_rho (X : Finset ℕ) (t : ℕ → ℕ) (y : ℕ) : ℕ :=
  if h : ∃ k, t^[k] y ∈ X then t^[Nat.find h] y else 0

/-- The successor of the exchanged cycle on `ℕ`: `headOf N` on `X`, `t` elsewhere. -/
noncomputable def A02_u (G : ZDigraph) (X N : Finset ℕ) (t : ℕ → ℕ) (v : ℕ) : ℕ :=
  if v ∈ X then G.headOf N v else t v

/-- The exchanged successor function on `Fin G.n`. -/
noncomputable def A02_sp (G : ZDigraph) (X N : Finset ℕ) (t : ℕ → ℕ)
    (h : ∀ v : Fin G.n, A02_u G X N t (v : ℕ) < G.n) : Fin G.n → Fin G.n :=
  fun v => ⟨A02_u G X N t v, h v⟩

theorem A02_t_def {n : ℕ} (s : Fin n → Fin n) {v : ℕ} (hv : v < n) :
    A02_t s v = ((s ⟨v, hv⟩ : Fin n) : ℕ) := by
  unfold A02_t
  rw [dif_pos hv]

theorem A02_t_fin {n : ℕ} (s : Fin n → Fin n) (w : Fin n) :
    A02_t s (w : ℕ) = ((s w : Fin n) : ℕ) := by
  rw [A02_t_def s w.isLt]

theorem A02_t_iter {n : ℕ} (s : Fin n → Fin n) (k : ℕ) :
    ∀ (v : ℕ) (h : v < n), (A02_t s)^[k] v = ((s^[k] ⟨v, h⟩ : Fin n) : ℕ) := by
  induction k with
  | zero => intro v h; simp
  | succ k ih =>
    intro v h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih v h, A02_t_fin]

theorem A02_t_lt {n : ℕ} (s : Fin n → Fin n) {v : ℕ} (hv : v < n) : A02_t s v < n := by
  rw [A02_t_def s hv]
  exact (s _).isLt

theorem A02_t_iter_lt {n : ℕ} (s : Fin n → Fin n) (k : ℕ) {v : ℕ} (hv : v < n) :
    (A02_t s)^[k] v < n := by
  rw [A02_t_iter s k v hv]
  exact (s^[k] _).isLt

theorem A02_t_inj_iter {n : ℕ} (s : Fin n → Fin n) (hs : Function.Injective s) (k : ℕ) {p q : ℕ}
    (hp : p < n) (hq : q < n) (h : (A02_t s)^[k] p = (A02_t s)^[k] q) : p = q := by
  rw [A02_t_iter s k p hp, A02_t_iter s k q hq] at h
  have h2 : s^[k] ⟨p, hp⟩ = s^[k] ⟨q, hq⟩ := Fin.ext h
  have h3 := (hs.iterate k) h2
  exact congrArg Fin.val h3

theorem A02_t_arc (hG : G.WellFormed) {s : Fin G.n → Fin G.n} (hs : G.IsHam s) {j : ℕ}
    (hj : j ∈ G.hamArcs s) : A02_t s (G.tl j) = G.hd j := by
  obtain ⟨_, h1, e1⟩ := (mem_hamArcs hG).1 hj
  rw [A02_t_def s h1]
  exact e1

theorem A02_ham_inj {s : Fin G.n → Fin G.n} (hs : G.IsHam s) : Function.Injective s := by
  have hsurj : Function.Surjective s := by
    intro w
    obtain ⟨j, hj⟩ := hs.2 (s w) w
    cases j with
    | zero => exact ⟨w, by simpa using hj⟩
    | succ k =>
      refine ⟨s^[k] (s w), ?_⟩
      rw [Function.iterate_succ_apply'] at hj
      exact hj
  exact Finite.injective_iff_surjective.2 hsurj

theorem A02_tl_inj (hG : G.WellFormed) {s : Fin G.n → Fin G.n} {j j' : ℕ}
    (hj : j ∈ G.hamArcs s) (hj' : j' ∈ G.hamArcs s) (ht : G.tl j = G.tl j') : j = j' := by
  obtain ⟨hjm, h1, e1⟩ := (mem_hamArcs hG).1 hj
  obtain ⟨hjm', h1', e1'⟩ := (mem_hamArcs hG).1 hj'
  apply idx_inj hG hjm hjm' ht
  rw [← e1, ← e1']
  have hfin : (⟨G.tl j, h1⟩ : Fin G.n) = ⟨G.tl j', h1'⟩ := Fin.ext ht
  rw [hfin]

theorem A02_mm {s : Fin G.n → Fin G.n} (hG : G.WellFormed) {M : Finset ℕ}
    (hM : M ⊆ G.hamArcs s) : ∀ j ∈ M, j < G.m :=
  fun j hj => ((mem_hamArcs hG).1 (hM hj)).1

theorem A02_tails_lt (hG : G.WellFormed) {N : Finset ℕ} (hN : ∀ j ∈ N, j < G.m) {x : ℕ}
    (hx : x ∈ G.tails N) : x < G.n := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
  exact tl_lt hG (hN j hj)

theorem A02_heads_lt (hG : G.WellFormed) {N : Finset ℕ} (hN : ∀ j ∈ N, j < G.m) {y : ℕ}
    (hy : y ∈ G.heads N) : y < G.n := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
  exact hd_lt hG (hN j hj)

theorem A02_card_tails {N : Finset ℕ} {r : ℕ} (hN : G.IsConn r N) :
    (G.tails N).card = N.card :=
  Finset.card_image_of_injOn hN.2.2.1

theorem A02_card_heads {N : Finset ℕ} {r : ℕ} (hN : G.IsConn r N) :
    (G.heads N).card = N.card :=
  Finset.card_image_of_injOn hN.2.2.2

theorem A02_headOf_eq {N : Finset ℕ} {r : ℕ} (hN : G.IsConn r N) {j : ℕ} (hj : j ∈ N) :
    G.headOf N (G.tl j) = G.hd j := by
  have hex : ∃ j' ∈ N, G.tl j' = G.tl j := ⟨j, hj, rfl⟩
  unfold RingCSPSpecHamSparse.ZDigraph.headOf
  rw [dif_pos hex]
  have hc := hex.choose_spec
  have hcj : hex.choose = j := hN.2.2.1 hc.1 hj hc.2
  rw [hcj]

theorem A02_headOf_spec {N : Finset ℕ} {r : ℕ} (hN : G.IsConn r N) {v : ℕ}
    (hv : v ∈ G.tails N) : ∃ j ∈ N, G.tl j = v ∧ G.headOf N v = G.hd j := by
  obtain ⟨j, hj, htj⟩ := Finset.mem_image.1 hv
  exact ⟨j, hj, htj, by rw [← htj]; exact A02_headOf_eq hN hj⟩

theorem A02_headOf_lt (hG : G.WellFormed) {N : Finset ℕ} {r : ℕ} (hN : G.IsConn r N) {v : ℕ}
    (hv : v ∈ G.tails N) : G.headOf N v < G.n := by
  obtain ⟨j, hj, -, e⟩ := A02_headOf_spec hN hv
  rw [e]
  exact hd_lt hG (hN.2.1 j hj)

theorem A02_headOf_t (hG : G.WellFormed) {s : Fin G.n → Fin G.n} (hs : G.IsHam s)
    {M : Finset ℕ} (hM : M ⊆ G.hamArcs s) {r : ℕ} (hMc : G.IsConn r M) {x : ℕ}
    (hx : x ∈ G.tails M) : G.headOf M x = A02_t s x := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
  rw [A02_headOf_eq hMc hj, A02_t_arc hG hs (hM hj)]

theorem A02_u_of_mem {X N : Finset ℕ} {t : ℕ → ℕ} {v : ℕ} (hv : v ∈ X) :
    A02_u G X N t v = G.headOf N v := by
  unfold A02_u
  rw [if_pos hv]

theorem A02_u_of_not_mem {X N : Finset ℕ} {t : ℕ → ℕ} {v : ℕ} (hv : v ∉ X) :
    A02_u G X N t v = t v := by
  unfold A02_u
  rw [if_neg hv]

theorem A02_u_lt (hG : G.WellFormed) {N X : Finset ℕ} {r : ℕ} (hN : G.IsConn r N)
    (hXN : G.tails N = X) {t : ℕ → ℕ} (ht : ∀ v, v < G.n → t v < G.n) (v : ℕ) (hv : v < G.n) :
    A02_u G X N t v < G.n := by
  unfold A02_u
  split_ifs with h
  · exact A02_headOf_lt hG hN (by rw [hXN]; exact h)
  · exact ht v hv

theorem A02_sp_iter (X N : Finset ℕ) (t : ℕ → ℕ) (h : ∀ v : Fin G.n, A02_u G X N t (v : ℕ) < G.n)
    (k : ℕ) : ∀ v : Fin G.n,
      ((A02_sp G X N t h)^[k] v : ℕ) = (A02_u G X N t)^[k] (v : ℕ) := by
  induction k with
  | zero => intro v; simp
  | succ k ih =>
    intro v
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact congrArg (A02_u G X N t) (ih v)

theorem A02_rho_eq {X : Finset ℕ} {t : ℕ → ℕ} {y : ℕ} (h : ∃ k, t^[k] y ∈ X) :
    A02_rho X t y = t^[Nat.find h] y := by
  unfold A02_rho
  rw [dif_pos h]

theorem A02_ex {n : ℕ} {s : Fin n → Fin n} (horb : ∀ v w : Fin n, ∃ j, s^[j] v = w)
    {X : Finset ℕ} {b : ℕ} (hb : b < n) (hbX : b ∈ X) {y : ℕ} (hy : y < n) :
    ∃ k, (A02_t s)^[k] y ∈ X := by
  obtain ⟨j, hj⟩ := horb ⟨y, hy⟩ ⟨b, hb⟩
  refine ⟨j, ?_⟩
  rw [A02_t_iter s j y hy, hj]
  exact hbX

theorem A02_rho_mem {n : ℕ} {s : Fin n → Fin n} (horb : ∀ v w : Fin n, ∃ j, s^[j] v = w)
    {X : Finset ℕ} {b : ℕ} (hb : b < n) (hbX : b ∈ X) {y : ℕ} (hy : y < n) :
    A02_rho X (A02_t s) y ∈ X := by
  rw [A02_rho_eq (A02_ex horb hb hbX hy)]
  exact Nat.find_spec (A02_ex horb hb hbX hy)

theorem A02_walk (X : Finset ℕ) (t u : ℕ → ℕ) (hu : ∀ z, z ∉ X → u z = t z) {y : ℕ}
    (h : ∃ k, t^[k] y ∈ X) : ∀ i, i ≤ Nat.find h → u^[i] y = t^[i] y := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have hlt : i < Nat.find h := by omega
    have hnot : t^[i] y ∉ X := Nat.find_min h hlt
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega), hu _ hnot]

theorem A02_key (X : Finset ℕ) (t u : ℕ → ℕ) (hu : ∀ z, z ∉ X → u z = t z) {x y : ℕ}
    (hux : u x = y) (h : ∃ k, t^[k] y ∈ X) :
    u^[Nat.find h + 1] x = A02_rho X t y := by
  rw [Function.iterate_succ_apply, hux, A02_rho_eq h]
  exact A02_walk X t u hu h (Nat.find h) le_rfl

theorem A02_step (hG : G.WellFormed) {s : Fin G.n → Fin G.n} (hs : G.IsHam s) {X N : Finset ℕ}
    {r : ℕ} (hN : G.IsConn r N) (hNt : G.tails N = X) {c : ℕ} (hcn : c < G.n) (hc : c ∈ X)
    {x : ℕ} (hx : x ∈ X) :
    ∃ m, (A02_u G X N (A02_t s))^[m] x = A02_rho X (A02_t s) (G.headOf N x) := by
  have hxN : x ∈ G.tails N := by
    rw [hNt]
    exact hx
  have hlt : G.headOf N x < G.n := A02_headOf_lt hG hN hxN
  have hex := A02_ex hs.2 hcn hc hlt
  exact ⟨Nat.find hex + 1,
    A02_key X (A02_t s) (A02_u G X N (A02_t s)) (fun z hz => A02_u_of_not_mem hz)
      (A02_u_of_mem hx) hex⟩

theorem A02_inj_aux {n : ℕ} {s : Fin n → Fin n} (hs : Function.Injective s) {X : Finset ℕ}
    (hXn : ∀ a ∈ X, a < n) {y y' : ℕ} (hy : y < n) (hy' : y' < n)
    (hyY : ∃ a ∈ X, A02_t s a = y) (hex : ∃ k, (A02_t s)^[k] y ∈ X)
    (hex' : ∃ k, (A02_t s)^[k] y' ∈ X) (hle : Nat.find hex ≤ Nat.find hex')
    (h : (A02_t s)^[Nat.find hex] y = (A02_t s)^[Nat.find hex'] y') : y = y' := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  have hmin' : ∀ i < Nat.find hex', (A02_t s)^[i] y' ∉ X := fun i hi => Nat.find_min hex' hi
  have h1 : (A02_t s)^[Nat.find hex] y = (A02_t s)^[Nat.find hex] ((A02_t s)^[d] y') := by
    rw [h, ← Function.iterate_add_apply, hd]
  have h2 : y = (A02_t s)^[d] y' :=
    A02_t_inj_iter s hs (Nat.find hex) hy (A02_t_iter_lt s d hy') h1
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · simp [h2, hd0]
  · obtain ⟨e, he⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    have h3 : y = A02_t s ((A02_t s)^[e] y') := by
      rw [h2, he, Function.iterate_succ_apply']
    obtain ⟨a, haX, hta⟩ := hyY
    have hep : (A02_t s)^[e] y' < n := A02_t_iter_lt s e hy'
    have h4 : (A02_t s)^[e] y' = a := by
      apply A02_t_inj_iter s hs 1 hep (hXn a haX)
      rw [Function.iterate_one, ← h3, hta]
    have h5 : (A02_t s)^[e] y' ∈ X := by
      rw [h4]
      exact haX
    exact absurd h5 (hmin' e (by omega))

theorem A02_rho_inj_Y (hG : G.WellFormed) {s : Fin G.n → Fin G.n} (hs : G.IsHam s)
    {M : Finset ℕ} (hM : M ⊆ G.hamArcs s) {b : ℕ} (hb : b < G.n) (hbX : b ∈ G.tails M)
    {y y' : ℕ} (hy : y ∈ G.heads M) (hy' : y' ∈ G.heads M)
    (h : A02_rho (G.tails M) (A02_t s) y = A02_rho (G.tails M) (A02_t s) y') : y = y' := by
  have hMm := A02_mm hG hM
  have hyn : y < G.n := A02_heads_lt hG hMm hy
  have hyn' : y' < G.n := A02_heads_lt hG hMm hy'
  have hYa : ∀ z ∈ G.heads M, ∃ a ∈ G.tails M, A02_t s a = z := by
    intro z hz
    obtain ⟨j, hj, hjz⟩ := Finset.mem_image.1 hz
    exact ⟨G.tl j, Finset.mem_image_of_mem G.tl hj, (A02_t_arc hG hs (hM hj)).trans hjz⟩
  have hex := A02_ex hs.2 hb hbX hyn
  have hex' := A02_ex hs.2 hb hbX hyn'
  rw [A02_rho_eq hex, A02_rho_eq hex'] at h
  have hXn : ∀ a ∈ G.tails M, a < G.n := fun a ha => A02_tails_lt hG hMm ha
  rcases le_total (Nat.find hex) (Nat.find hex') with hle | hle
  · exact A02_inj_aux (A02_ham_inj hs) hXn hyn hyn' (hYa y hy) hex hex' hle h
  · exact (A02_inj_aux (A02_ham_inj hs) hXn hyn' hyn (hYa y' hy') hex' hex hle h.symm).symm

theorem A02_chain (hG : G.WellFormed) {s : Fin G.n → Fin G.n} (hs : G.IsHam s) {M : Finset ℕ}
    (hM : M ⊆ G.hamArcs s) {r : ℕ} (hMc : G.IsConn r M) (j : ℕ) :
    ∀ x : ℕ, x ∈ G.tails M → (A02_t s)^[j] x ∈ G.tails M →
      ∃ k, (fun v => A02_rho (G.tails M) (A02_t s) (G.headOf M v))^[k] x = (A02_t s)^[j] x := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro x hx hjx
    rcases j with _ | j'
    · exact ⟨0, rfl⟩
    · have hxn : x < G.n := A02_tails_lt hG (A02_mm hG hM) hx
      have hhx : G.headOf M x = A02_t s x := A02_headOf_t hG hs hM hMc hx
      have hp : (A02_t s)^[j'] (A02_t s x) ∈ G.tails M := by
        rw [← Function.iterate_succ_apply]
        exact hjx
      have hex : ∃ k, (A02_t s)^[k] (A02_t s x) ∈ G.tails M := ⟨j', hp⟩
      have hk1 : Nat.find hex ≤ j' := Nat.find_min' hex hp
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk1
      have hc1X : A02_rho (G.tails M) (A02_t s) (A02_t s x) ∈ G.tails M :=
        A02_rho_mem hs.2 hxn hx (A02_t_lt s hxn)
      have he2 : (A02_t s)^[Nat.find hex + 1] x = A02_rho (G.tails M) (A02_t s) (A02_t s x) := by
        rw [Function.iterate_succ_apply, A02_rho_eq hex]
      have he : (A02_t s)^[j' + 1] x = (A02_t s)^[r] ((A02_t s)^[Nat.find hex + 1] x) := by
        rw [← Function.iterate_add_apply, show r + (Nat.find hex + 1) = j' + 1 by omega]
      have h1 : (A02_t s)^[r] (A02_rho (G.tails M) (A02_t s) (A02_t s x))
          = (A02_t s)^[j' + 1] x := by
        rw [he, he2]
      have hrX : (A02_t s)^[r] (A02_rho (G.tails M) (A02_t s) (A02_t s x)) ∈ G.tails M := by
        rw [h1]
        exact hjx
      have hrlt : r < j' + 1 := by omega
      obtain ⟨k, hk⟩ := ih r hrlt (A02_rho (G.tails M) (A02_t s) (A02_t s x)) hc1X hrX
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      try dsimp only
      rw [hhx, hk, h1]

theorem A02_completes_self (hG : G.WellFormed) {s : Fin G.n → Fin G.n} (hs : G.IsHam s)
    {M : Finset ℕ} (hM : M ⊆ G.hamArcs s) {r : ℕ} (hMc : G.IsConn r M) {x x' : ℕ}
    (hx : x ∈ G.tails M) (hx' : x' ∈ G.tails M) :
    ∃ k, (fun v => A02_rho (G.tails M) (A02_t s) (G.headOf M v))^[k] x = x' := by
  have hxn : x < G.n := A02_tails_lt hG (A02_mm hG hM) hx
  have hxn' : x' < G.n := A02_tails_lt hG (A02_mm hG hM) hx'
  obtain ⟨j, hj⟩ := hs.2 ⟨x, hxn⟩ ⟨x', hxn'⟩
  have hj' : (A02_t s)^[j] x = x' := by
    rw [A02_t_iter s j x hxn]
    exact congrArg Fin.val hj
  obtain ⟨k, hk⟩ := A02_chain hG hs hM hMc j x hx (by rw [hj']; exact hx')
  exact ⟨k, hk.trans hj'⟩

theorem A02_reachX (hG : G.WellFormed) {s : Fin G.n → Fin G.n} (hs : G.IsHam s)
    {N X : Finset ℕ} {r : ℕ} (hN : G.IsConn r N) (hNt : G.tails N = X)
    (hcomp : G.Completes N (A02_rho X (A02_t s))) {c : ℕ} (hcn : c < G.n) (hc : c ∈ X) :
    ∀ x ∈ X, ∃ i, (A02_u G X N (A02_t s))^[i] c = x := by
  unfold RingCSPSpecHamSparse.ZDigraph.Completes at hcomp
  have hsig : ∀ k, (fun v => A02_rho X (A02_t s) (G.headOf N v))^[k] c ∈ X ∧
      ∃ i, (A02_u G X N (A02_t s))^[i] c = (fun v => A02_rho X (A02_t s) (G.headOf N v))^[k] c := by
    intro k
    induction k with
    | zero => exact ⟨hc, 0, rfl⟩
    | succ k ih =>
      obtain ⟨hmem, i, hi⟩ := ih
      have hyN : (fun v => A02_rho X (A02_t s) (G.headOf N v))^[k] c ∈ G.tails N := by
        rw [hNt]
        exact hmem
      have hmem' : (fun v => A02_rho X (A02_t s) (G.headOf N v))^[k + 1] c ∈ X := by
        rw [Function.iterate_succ_apply']
        exact A02_rho_mem hs.2 hcn hc (A02_headOf_lt hG hN hyN)
      obtain ⟨m, hm⟩ := A02_step hG hs hN hNt hcn hc hmem
      refine ⟨hmem', m + i, ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_add_apply, hi, hm]
  intro x hx
  obtain ⟨k, hk⟩ := hcomp c (by rw [hNt]; exact hc) x (by rw [hNt]; exact hx)
  obtain ⟨_, i, hi⟩ := hsig k
  exact ⟨i, hi.trans hk⟩

theorem A02_close (hG : G.WellFormed) {s : Fin G.n → Fin G.n} (hs : G.IsHam s)
    {M N : Finset ℕ} {r : ℕ} (hM : M ⊆ G.hamArcs s) (hN : G.IsConn r N)
    (hNt : G.tails N = G.tails M) (hNh : G.heads N = G.heads M) {c : ℕ}
    (hX : ∀ x ∈ G.tails M, ∃ i, (A02_u G (G.tails M) N (A02_t s))^[i] c = x) {w : ℕ}
    (hi : ∃ i, (A02_u G (G.tails M) N (A02_t s))^[i] c = w) :
    ∃ i, (A02_u G (G.tails M) N (A02_t s))^[i] c = A02_t s w := by
  obtain ⟨i, hi⟩ := hi
  by_cases hwX : w ∈ G.tails M
  · obtain ⟨jM, hjM, hjw⟩ := Finset.mem_image.1 hwX
    have ht : A02_t s w = G.hd jM := by
      rw [← hjw, A02_t_arc hG hs (hM hjM)]
    have hdmem : G.hd jM ∈ G.heads N := by
      rw [hNh]
      exact Finset.mem_image_of_mem G.hd hjM
    obtain ⟨j, hj, hdj⟩ := Finset.mem_image.1 hdmem
    have hvX : G.tl j ∈ G.tails M := by
      rw [← hNt]
      exact Finset.mem_image_of_mem G.tl hj
    obtain ⟨i2, hi2⟩ := hX (G.tl j) hvX
    refine ⟨i2 + 1, ?_⟩
    rw [Function.iterate_succ_apply', hi2, A02_u_of_mem hvX, A02_headOf_eq hN hj, ht, hdj]
  · refine ⟨i + 1, ?_⟩
    rw [Function.iterate_succ_apply', hi, A02_u_of_not_mem hwX]

theorem A02_reachAll (hG : G.WellFormed) {s : Fin G.n → Fin G.n} (hs : G.IsHam s)
    {M : Finset ℕ} (hM : M ⊆ G.hamArcs s) {N : Finset ℕ} {r : ℕ} (hN : G.IsConn r N)
    (hNt : G.tails N = G.tails M) (hNh : G.heads N = G.heads M) {c : ℕ} (hcn : c < G.n)
    (hX : ∀ x ∈ G.tails M, ∃ i, (A02_u G (G.tails M) N (A02_t s))^[i] c = x) (w : ℕ)
    (hw : w < G.n) : ∃ i, (A02_u G (G.tails M) N (A02_t s))^[i] c = w := by
  have hT : ∀ j, ∃ i, (A02_u G (G.tails M) N (A02_t s))^[i] c = (A02_t s)^[j] c := by
    intro j
    induction j with
    | zero => exact ⟨0, rfl⟩
    | succ j ih =>
      obtain ⟨i, hi⟩ := ih
      rw [Function.iterate_succ_apply']
      exact A02_close hG hs hM hN hNt hNh hX ⟨i, hi⟩
  obtain ⟨j, hj⟩ := hs.2 ⟨c, hcn⟩ ⟨w, hw⟩
  have hjw : (A02_t s)^[j] c = w := by
    rw [A02_t_iter s j c hcn]
    exact congrArg Fin.val hj
  obtain ⟨i, hi⟩ := hT j
  exact ⟨i, hi.trans hjw⟩

theorem A02_newHam (hG : G.WellFormed) {s : Fin G.n → Fin G.n} (hs : G.IsHam s)
    {M : Finset ℕ} (hM : M ⊆ G.hamArcs s) {r : ℕ} (hMc : G.IsConn r M) (hr : 1 ≤ M.card)
    {N : Finset ℕ} {r' : ℕ} (hN : G.IsConn r' N) (hNt : G.tails N = G.tails M)
    (hNh : G.heads N = G.heads M)
    (hcomp : G.Completes N (A02_rho (G.tails M) (A02_t s))) :
    ∃ s', G.IsHam s' ∧ G.hamArcs s' = (G.hamArcs s \ M) ∪ N ∧
      (∀ v : Fin G.n, (v : ℕ) ∉ G.tails M → s' v = s v) ∧
      ∀ v : Fin G.n, (v : ℕ) ∈ G.tails M → (s' v : ℕ) = G.headOf N v := by
  have hMm := A02_mm hG hM
  have hX : (G.tails M).Nonempty := by
    rw [← Finset.card_pos, A02_card_tails hMc]
    omega
  obtain ⟨b0, hb0⟩ := hX
  have hb0n : b0 < G.n := A02_tails_lt hG hMm hb0
  have hbound : ∀ v : Fin G.n, A02_u G (G.tails M) N (A02_t s) (v : ℕ) < G.n :=
    fun v => A02_u_lt hG hN hNt (t := A02_t s) (fun v' hv' => A02_t_lt s hv') (v : ℕ) v.isLt
  have hval : ∀ v : Fin G.n, ((A02_sp G (G.tails M) N (A02_t s) hbound v : Fin G.n) : ℕ)
      = A02_u G (G.tails M) N (A02_t s) (v : ℕ) := fun v => rfl
  refine ⟨A02_sp G (G.tails M) N (A02_t s) hbound, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro v
      rw [isArc_iff hG]
      by_cases hv : (v : ℕ) ∈ G.tails M
      · obtain ⟨j, hj, htj, hdj⟩ := A02_headOf_spec hN (v := (v : ℕ)) (by rw [hNt]; exact hv)
        refine ⟨j, hN.2.1 j hj, htj, ?_⟩
        rw [hval v, A02_u_of_mem hv]
        exact hdj.symm
      · obtain ⟨j, hj, htj, hdj⟩ := (isArc_iff hG _ _).1 (hs.1 v)
        refine ⟨j, hj, htj, ?_⟩
        rw [hval v, A02_u_of_not_mem hv, A02_t_fin]
        exact hdj
    · intro v w
      have hvb : (v : ℕ) < G.n := v.isLt
      have hfind := A02_ex hs.2 hb0n hb0 hvb
      have hc : A02_rho (G.tails M) (A02_t s) (v : ℕ) ∈ G.tails M :=
        A02_rho_mem hs.2 hb0n hb0 hvb
      have hcn : A02_rho (G.tails M) (A02_t s) (v : ℕ) < G.n :=
        A02_tails_lt hG hMm hc
      have hu_f : (A02_u G (G.tails M) N (A02_t s))^[Nat.find hfind] (v : ℕ)
          = A02_rho (G.tails M) (A02_t s) (v : ℕ) := by
        rw [A02_rho_eq hfind]
        exact A02_walk (G.tails M) (A02_t s) (A02_u G (G.tails M) N (A02_t s))
          (fun z hz => A02_u_of_not_mem hz) hfind (Nat.find hfind) le_rfl
      have hreachc := A02_reachX hG hs hN hNt hcomp hcn hc
      obtain ⟨i, hi⟩ := A02_reachAll hG hs hM hN hNt hNh hcn hreachc (w : ℕ) w.isLt
      refine ⟨i + Nat.find hfind, Fin.ext ?_⟩
      rw [A02_sp_iter (G.tails M) N (A02_t s) hbound, Function.iterate_add_apply, hu_f, hi]
  · ext j
    rw [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · intro hj
      obtain ⟨hjm, h1, e1⟩ := (mem_hamArcs hG).1 hj
      have e1' : A02_u G (G.tails M) N (A02_t s) (G.tl j) = G.hd j :=
        (hval ⟨G.tl j, h1⟩).symm.trans e1
      by_cases hX : G.tl j ∈ G.tails M
      · right
        obtain ⟨j0, hj0, hj0t, hj0d⟩ :=
          A02_headOf_spec hN (v := G.tl j) (by rw [hNt]; exact hX)
        rw [A02_u_of_mem hX, hj0d] at e1'
        have hjj : j = j0 := idx_inj hG hjm (hN.2.1 j0 hj0) hj0t.symm e1'.symm
        rw [hjj]
        exact hj0
      · left
        have hjS : j ∈ G.hamArcs s := by
          refine (mem_hamArcs hG).2 ⟨hjm, h1, ?_⟩
          rw [A02_u_of_not_mem hX] at e1'
          exact (A02_t_def s h1).symm.trans e1'
        exact ⟨hjS, fun hjM => hX (Finset.mem_image_of_mem G.tl hjM)⟩
    · intro hj
      rcases hj with ⟨hjS, hjM⟩ | hjN
      · obtain ⟨hjm, h1, e1⟩ := (mem_hamArcs hG).1 hjS
        have hX : G.tl j ∉ G.tails M := by
          intro hX
          obtain ⟨j', hj', hj't⟩ := Finset.mem_image.1 hX
          have hjj : j = j' := A02_tl_inj hG hjS (hM hj') hj't.symm
          exact hjM (by rw [hjj]; exact hj')
        refine (mem_hamArcs hG).2 ⟨hjm, h1, ?_⟩
        refine (hval ⟨G.tl j, h1⟩).trans ((A02_u_of_not_mem hX).trans ?_)
        exact (A02_t_def s h1).trans e1
      · have hjm := hN.2.1 j hjN
        have hXj : G.tl j ∈ G.tails M := by
          rw [← hNt]
          exact Finset.mem_image_of_mem G.tl hjN
        refine (mem_hamArcs hG).2 ⟨hjm, tl_lt hG hjm, ?_⟩
        refine (hval ⟨G.tl j, tl_lt hG hjm⟩).trans ((A02_u_of_mem hXj).trans ?_)
        exact A02_headOf_eq hN hjN
  · intro v hv
    apply Fin.ext
    rw [hval v, A02_u_of_not_mem hv, A02_t_fin]
  · intro v hv
    rw [hval v, A02_u_of_mem hv]

theorem exchange (hG : G.WellFormed) {s : Fin G.n → Fin G.n} (hs : G.IsHam s)
    {M : Finset ℕ} (hM : M ⊆ G.hamArcs s) (hr : 1 ≤ M.card) :
    ∃ ρ, IsRouting (G.tails M) (G.heads M) ρ ∧ G.Completes M ρ ∧
      ∀ N, G.SameEnds M.card N M → G.Completes N ρ →
        ∃ s', G.IsHam s' ∧ G.hamArcs s' = (G.hamArcs s \ M) ∪ N ∧
          (∀ v : Fin G.n, (v : ℕ) ∉ G.tails M → s' v = s v) ∧
          ∀ v : Fin G.n, (v : ℕ) ∈ G.tails M → (s' v : ℕ) = G.headOf N v := by
  have hMc : G.IsConn M.card M := isConn_of_subset hG hs hM
  have hMm : ∀ j ∈ M, j < G.m := A02_mm hG hM
  have hX : (G.tails M).Nonempty := by
    rw [← Finset.card_pos, A02_card_tails hMc]
    omega
  obtain ⟨b0, hb0⟩ := hX
  have hb0n : b0 < G.n := A02_tails_lt hG hMm hb0
  have hmaps : Set.MapsTo (A02_rho (G.tails M) (A02_t s)) (G.heads M : Set ℕ)
      (G.tails M : Set ℕ) := by
    intro y hy
    exact Finset.mem_coe.2 (A02_rho_mem hs.2 hb0n hb0 (A02_heads_lt hG hMm (Finset.mem_coe.1 hy)))
  have hinj : Set.InjOn (A02_rho (G.tails M) (A02_t s)) (G.heads M : Set ℕ) := by
    intro y hy y' hy' h
    exact A02_rho_inj_Y hG hs hM hb0n hb0 (Finset.mem_coe.1 hy) (Finset.mem_coe.1 hy') h
  have hsurj : Set.SurjOn (A02_rho (G.tails M) (A02_t s)) (G.heads M : Set ℕ)
      (G.tails M : Set ℕ) :=
    Finset.surjOn_of_injOn_of_card_le _ hmaps hinj
      (le_of_eq (by rw [A02_card_tails hMc, A02_card_heads hMc]))
  refine ⟨A02_rho (G.tails M) (A02_t s), ?_, ?_, ?_⟩
  · unfold IsRouting
    refine ⟨⟨hmaps, hinj, hsurj⟩, ?_⟩
    intro u hu
    obtain ⟨hu1, -⟩ := Finset.mem_inter.1 hu
    have hex : ∃ k, (A02_t s)^[k] u ∈ G.tails M := ⟨0, hu1⟩
    have h0 : Nat.find hex ≤ 0 := Nat.find_min' hex (show (A02_t s)^[0] u ∈ G.tails M from hu1)
    rw [A02_rho_eq hex, Nat.le_zero.1 h0, Function.iterate_zero, id_eq]
  · unfold RingCSPSpecHamSparse.ZDigraph.Completes
    intro x hx x' hx'
    exact A02_completes_self hG hs hM hMc hx hx'
  · intro N hN hcomp
    unfold SameEnds at hN
    obtain ⟨hNc, hNt, hNh⟩ := hN
    exact A02_newHam hG hs hM hMc hr hNc hNt hNh hcomp

end RingCSPSpecHamSparse.ZDigraph
