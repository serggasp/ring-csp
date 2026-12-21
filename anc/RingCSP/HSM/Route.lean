module

public import RingCSP.HSM.Bridge
public import RingCSP.Cont.TMLink

@[expose] public section

namespace RingCSP.HSM

open RingCSPSpecHamSparse RingCSPSpecUniform Groundwork

theorem B06_rhoF_cons (a p : ℕ) (Yl P : List ℕ) (y : ℕ) :
    rhoF ((a :: Yl).zip (p :: P)) y = if a = y then p else rhoF (Yl.zip P) y := by
  by_cases h : a = y
  · subst h
    simp [rhoF]
  · simp [rhoF, h]

theorem B06_key : ∀ (Yl P : List ℕ), Yl.Nodup → ∀ (hl : P.length = Yl.length) (k : ℕ)
    (hk : k < Yl.length), rhoF (Yl.zip P) Yl[k] = P[k]'(hl ▸ hk) := by
  intro Yl
  induction Yl with
  | nil => intro P _ _ k hk; simp at hk
  | cons a Yl ih =>
    intro P hY hl k hk
    cases P with
    | nil => simp at hl
    | cons p P =>
      have hl' : P.length = Yl.length := by simpa using hl
      have hY' := List.nodup_cons.mp hY
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero]
        rw [B06_rhoF_cons, if_pos rfl]
      | succ k =>
        have hk' : k < Yl.length := by simp at hk; omega
        have hne : a ≠ Yl[k] := fun h => hY'.1 (by
          have := List.getElem_mem hk'
          rwa [← h] at this)
        simp only [List.getElem_cons_succ]
        rw [B06_rhoF_cons, if_neg hne]
        exact ih P hY'.2 hl' k hk'

theorem B06_out : ∀ (Yl P : List ℕ) (y : ℕ), y ∉ Yl → rhoF (Yl.zip P) y = y := by
  intro Yl
  induction Yl with
  | nil => intro P y _; simp [rhoF]
  | cons a Yl ih =>
    intro P y hy
    cases P with
    | nil => simp [rhoF]
    | cons p P =>
      have hay : a ≠ y := fun h => hy (by rw [← h]; exact List.mem_cons_self)
      rw [B06_rhoF_cons, if_neg hay]
      exact ih P y (fun h => hy (List.mem_cons_of_mem _ h))

theorem B06_zip_map (f : ℕ → ℕ) : ∀ L : List ℕ, L.zip (L.map f) = L.map (fun x => (x, f x)) := by
  intro L
  induction L with
  | nil => rfl
  | cons a L ih => simp [ih]

theorem B06_rhoF_map : ∀ (Yl : List ℕ) (f : ℕ → ℕ) (y : ℕ), y ∈ Yl →
    rhoF (Yl.zip (Yl.map f)) y = f y := by
  intro Yl
  induction Yl with
  | nil => intro f y hy; simp at hy
  | cons a Yl ih =>
    intro f y hy
    rw [List.map_cons, B06_rhoF_cons]
    by_cases h : a = y
    · rw [if_pos h, h]
    · rw [if_neg h]
      refine ih f y ?_
      rcases List.mem_cons.mp hy with h' | h'
      · exact absurd h'.symm h
      · exact h'

theorem rhoF_zip {Yl P : List ℕ} (hY : Yl.Nodup) (hl : P.length = Yl.length) :
    (∀ k (hk : k < Yl.length), rhoF (Yl.zip P) Yl[k] = P[k]'(hl ▸ hk)) ∧
      ∀ y, y ∉ Yl → rhoF (Yl.zip P) y = y :=
  ⟨fun k hk => B06_key Yl P hY hl k hk, fun y hy => B06_out Yl P y hy⟩

/-- A candidate built from a permutation of `Xl` on the heads `Yl` is a routing. -/
theorem B06_routing (Xl Yl P : List ℕ) (hY : Yl.Nodup) (hX : Xl.Nodup) (hP : P.Perm Xl)
    (hl : P.length = Yl.length)
    (hfix : ∀ p ∈ Yl.zip P, p.1 ∈ Xl → p.2 = p.1) :
    ZDigraph.IsRouting Xl.toFinset Yl.toFinset (rhoF (Yl.zip P)) := by
  have hPn : P.Nodup := hP.nodup_iff.mpr hX
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro y hy
    rw [Finset.mem_coe, List.mem_toFinset] at hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
    rw [B06_key Yl P hY hl k hk, Finset.mem_coe, List.mem_toFinset]
    exact hP.subset (List.getElem_mem _)
  · intro y1 hy1 y2 hy2 heq
    obtain ⟨k1, hk1, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (Finset.mem_coe.mp hy1))
    obtain ⟨k2, hk2, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (Finset.mem_coe.mp hy2))
    rw [B06_key Yl P hY hl k1 hk1, B06_key Yl P hY hl k2 hk2] at heq
    have hk : k1 = k2 := (hPn.getElem_inj_iff).mp heq
    subst hk
    rfl
  · intro x hx
    have hx' : x ∈ Xl := List.mem_toFinset.mp (Finset.mem_coe.mp hx)
    obtain ⟨i, hi, hiP⟩ := List.getElem_of_mem (hP.symm.subset hx')
    have hi' : i < Yl.length := by omega
    refine ⟨Yl[i]'hi', Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.getElem_mem _)), ?_⟩
    rw [B06_key Yl P hY hl i hi']
    exact hiP
  · intro u hu
    rw [Finset.mem_inter, List.mem_toFinset, List.mem_toFinset] at hu
    obtain ⟨hux, huy⟩ := hu
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem huy
    rw [B06_key Yl P hY hl k hk]
    have hlt : k < (Yl.zip P).length := by rw [List.length_zip]; omega
    have hmem : (Yl.zip P)[k]'hlt ∈ Yl.zip P := List.getElem_mem hlt
    rw [List.getElem_zip] at hmem
    exact hfix _ hmem hux

theorem rhoL_routing (G : ZDigraph) (r : ℕ) {N : List ℕ} (hX : (N.map G.tl).Nodup)
    (hY : (N.map G.hd).Nodup) {j : ℕ} (hj : j < N.length.factorial)
    (hok : routeOK (hsI G r) N (rhoL (hsI G r) N j) = true) :
    ZDigraph.IsRouting (G.tails N.toFinset) (G.heads N.toFinset)
      (rhoF (rhoL (hsI G r) N j)) := by
  have hPerm := RingCSP.Cont.TM.permUnrank_perm (N.map (tlI (hsI G r))) j
    (by rw [List.length_map]; exact hj)
  rw [List.length_map] at hPerm
  have hlen : (RingCSP.Cont.TM.permUnrank N.length (N.map (tlI (hsI G r))) j).length =
      (N.map (hdI (hsI G r))).length := by
    rw [hPerm.length_eq, List.length_map, List.length_map]
  unfold routeOK rhoL at hok
  unfold rhoL
  rw [tails_toFinset G r N, heads_toFinset G r N]
  have hfix : ∀ p ∈ (N.map (hdI (hsI G r))).zip
      (RingCSP.Cont.TM.permUnrank N.length (N.map (tlI (hsI G r))) j),
      p.1 ∈ N.map (tlI (hsI G r)) → p.2 = p.1 := by
    intro p hp hc
    have h := List.all_eq_true.mp hok p hp
    have hc' : (N.map (tlI (hsI G r))).contains p.1 = true := by simpa using hc
    rw [hc'] at h
    simpa using h
  exact B06_routing _ _ _ hY hX hPerm hlen hfix

theorem route_iff (G : ZDigraph) (r : ℕ) {N : List ℕ} (hX : (N.map G.tl).Nodup)
    (hY : (N.map G.hd).Nodup) (P : (ℕ → ℕ) → Prop)
    (hP : ∀ ρ ρ', ZDigraph.IsRouting (G.tails N.toFinset) (G.heads N.toFinset) ρ →
      ZDigraph.IsRouting (G.tails N.toFinset) (G.heads N.toFinset) ρ' →
      (∀ y ∈ G.heads N.toFinset, ρ y = ρ' y) → (P ρ ↔ P ρ')) :
    (∃ ρ, ZDigraph.IsRouting (G.tails N.toFinset) (G.heads N.toFinset) ρ ∧ P ρ) ↔
      ∃ j < N.length.factorial, routeOK (hsI G r) N (rhoL (hsI G r) N j) = true ∧
        P (rhoF (rhoL (hsI G r) N j)) := by
  constructor
  · rintro ⟨ρ, hρ, hPρ⟩
    have hYl : ∀ y, y ∈ N.map (hdI (hsI G r)) ↔ y ∈ G.heads N.toFinset := by
      intro y; rw [heads_toFinset G r N]; simp
    have hXl : ∀ x, x ∈ N.map (tlI (hsI G r)) ↔ x ∈ G.tails N.toFinset := by
      intro x; rw [tails_toFinset G r N]; simp
    obtain ⟨hB, hfix⟩ := hρ
    have hYn : (N.map (hdI (hsI G r))).Nodup := hY
    have hXn : (N.map (tlI (hsI G r))).Nodup := hX
    have hQ : ((N.map (hdI (hsI G r))).map ρ).Nodup := by
      refine List.Nodup.map_on ?_ hYn
      intro x hx y hy hxy
      exact hB.injOn (Finset.mem_coe.mpr ((hYl x).mp hx)) (Finset.mem_coe.mpr ((hYl y).mp hy)) hxy
    have hQperm : ((N.map (hdI (hsI G r))).map ρ).Perm (N.map (tlI (hsI G r))) := by
      apply List.perm_of_nodup_nodup_toFinset_eq hQ hXn
      ext x
      rw [List.mem_toFinset, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (hXl _).mpr (Finset.mem_coe.mp (hB.mapsTo (Finset.mem_coe.mpr ((hYl y).mp hy))))
      · intro hx
        obtain ⟨y, hy, hyx⟩ := hB.surjOn (Finset.mem_coe.mpr ((hXl x).mp hx))
        exact ⟨y, (hYl y).mpr (Finset.mem_coe.mp hy), hyx⟩
    obtain ⟨j, hj, hjQ⟩ := RingCSP.Cont.TM.permUnrank_surj _ _ hQperm
    rw [List.length_map] at hj hjQ
    have hok : routeOK (hsI G r) N (rhoL (hsI G r) N j) = true := by
      unfold routeOK rhoL
      rw [hjQ, B06_zip_map, List.all_eq_true]
      intro p hp
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
      by_cases hc : y ∈ N.map (tlI (hsI G r))
      · have hc' : (N.map (tlI (hsI G r))).contains y = true := by simpa using hc
        have hfy := hfix y (Finset.mem_inter.mpr ⟨(hXl y).mp hc, (hYl y).mp hy⟩)
        show (!((N.map (tlI (hsI G r))).contains y) || (ρ y == y)) = true
        rw [hc', hfy]
        simp
      · have hc' : (N.map (tlI (hsI G r))).contains y = false := by simpa using hc
        show (!((N.map (tlI (hsI G r))).contains y) || (ρ y == y)) = true
        rw [hc']
        rfl
    refine ⟨j, hj, hok, ?_⟩
    have hρ' := rhoL_routing G r hX hY hj hok
    refine (hP ρ (rhoF (rhoL (hsI G r) N j)) ⟨hB, hfix⟩ hρ' ?_).mp hPρ
    intro y hy
    unfold rhoL
    rw [hjQ]
    exact (B06_rhoF_map _ _ y ((hYl y).mpr hy)).symm
  · rintro ⟨j, hj, hok, hPj⟩
    exact ⟨_, rhoL_routing G r hX hY hj hok, hPj⟩

end RingCSP.HSM
