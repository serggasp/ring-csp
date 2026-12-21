module

public import RingCSP.TspRand.RDefs
public import RingCSP.Cont.HSparsify

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp

theorem RGW_arc_mem (G : Digraph) (ρ : List ℕ) (i : ℕ) (hi : i < G.arcs.length) :
    ((G.arcs.getD i (0, 0, 0)).1, (G.arcs.getD i (0, 0, 0)).2.1,
      bMul G.n G.arcs.length * (G.arcs.getD i (0, 0, 0)).2.2 + ρ.getD i 0) ∈ (gW G ρ).arcs := by
  exact List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩

theorem RGW_ends (G : Digraph) (ρ : List ℕ) :
    (gW G ρ).arcs.map (fun a => (a.1, a.2.1)) = G.arcs.map (fun a => (a.1, a.2.1)) := by
  apply List.ext_getElem
  · simp [gW]
  · intro k h1 h2
    have hk : k < G.arcs.length := by simpa [gW] using h1
    simp [gW, List.getElem?_eq_getElem hk]

theorem RGW_find (u v : ℕ) : ∀ (L : List (ℕ × ℕ × ℕ)), (L.map fun a => (a.1, a.2.1)).Nodup →
    ∀ x ∈ L, x.1 = u → x.2.1 = v → L.find? (fun a => a.1 = u ∧ a.2.1 = v) = some x
  | [], _, x, hx, _, _ => by simp at hx
  | y :: L, hnd, x, hx, hxu, hxv => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hy, hL⟩ := hnd
    by_cases hyp : y.1 = u ∧ y.2.1 = v
    · have hfy : (decide (y.1 = u ∧ y.2.1 = v)) = true := decide_eq_true hyp
      simp only [List.find?_cons, hfy]
      rcases List.mem_cons.1 hx with rfl | hx'
      · rfl
      · exfalso
        apply hy
        refine List.mem_map.2 ⟨x, hx', ?_⟩
        show (x.1, x.2.1) = (y.1, y.2.1)
        rw [hxu, hxv, hyp.1, hyp.2]
    · have hfy : (decide (y.1 = u ∧ y.2.1 = v)) = false := decide_eq_false hyp
      simp only [List.find?_cons, hfy]
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact absurd ⟨hxu, hxv⟩ hyp
      · exact RGW_find u v L hL x hx' hxu hxv

theorem RGW_arcAt_inj (G : Digraph) (hwf : G.WellFormed) {i j : ℕ} (hi : i < G.arcs.length)
    (hj : j < G.arcs.length) (h : arcAt G i = arcAt G j) : i = j := by
  have key : ∀ k (hk : k < G.arcs.length),
      arcAt G k = (G.arcs.map fun a => (a.1, a.2.1))[k]'(by simpa using hk) := by
    intro k hk
    simp [arcAt, List.getElem?_eq_getElem hk]
  have hnd := hwf.2
  rw [key i hi, key j hj] at h
  exact (List.Nodup.getElem_inj_iff hnd).1 h

theorem RGW_arcWt (G : Digraph) (hwf : G.WellFormed) (ρ : List ℕ) (i : ℕ) (hi : i < G.arcs.length)
    (u v : ℕ) (hiuv : arcAt G i = (u, v)) :
    (gW G ρ).arcWt u v = bMul G.n G.arcs.length * G.arcWt u v + ρ.getD i 0 := by
  have hx : G.arcs.getD i (0, 0, 0) ∈ G.arcs := by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have hu : (G.arcs.getD i (0, 0, 0)).1 = u := congrArg Prod.fst hiuv
  have hv : (G.arcs.getD i (0, 0, 0)).2.1 = v := congrArg (fun p : ℕ × ℕ => p.2) hiuv
  have hG : G.arcWt u v = (G.arcs.getD i (0, 0, 0)).2.2 := by
    unfold Digraph.arcWt
    rw [RGW_find u v G.arcs hwf.2 _ hx hu hv]
    rfl
  have hgW := RGW_arc_mem G ρ i hi
  have hnd : ((gW G ρ).arcs.map fun a => (a.1, a.2.1)).Nodup := by
    rw [RGW_ends G ρ]; exact hwf.2
  rw [hG]
  unfold Digraph.arcWt
  rw [RGW_find u v (gW G ρ).arcs hnd _ hgW hu hv]
  rfl

theorem RGW_idx (G : Digraph) (hwf : G.WellFormed) (s : Fin G.n → Fin G.n) (hs : G.IsHam s) :
    ∃ idx : Fin G.n → ℕ, (∀ v, idx v < G.arcs.length ∧ arcAt G (idx v) = ((v : ℕ), (s v : ℕ))) ∧
      ∀ g : ℕ → ℕ, ∑ i ∈ arcIdxSet G s, g i = ∑ v, g (idx v) := by
  have hex : ∀ v : Fin G.n, ∃ i, i < G.arcs.length ∧ arcAt G i = ((v : ℕ), (s v : ℕ)) := by
    intro v
    obtain ⟨w, hw⟩ := hs.1 v
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.1 hw
    refine ⟨i, hi, ?_⟩
    simp [arcAt, List.getElem?_eq_getElem hi, heq]
  choose idx hidx using hex
  refine ⟨idx, hidx, fun g => ?_⟩
  have hset : arcIdxSet G s =
      Finset.univ.image (fun v : Fin G.n => (⟨idx v, (hidx v).1⟩ : Fin G.arcs.length)) := by
    ext i
    simp only [arcIdxSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨v, Fin.ext ?_⟩
      exact (RGW_arcAt_inj G hwf i.2 (hidx v).1 (hv.trans (hidx v).2.symm)).symm
    · rintro ⟨v, rfl⟩
      exact ⟨v, (hidx v).2⟩
  rw [hset, Finset.sum_image]
  intro x _ y _ hxy
  have hxy' : idx x = idx y := congrArg Fin.val hxy
  have h2 : ((x : ℕ), (s x : ℕ)) = ((y : ℕ), (s y : ℕ)) := by
    rw [← (hidx x).2, ← (hidx y).2, hxy']
  exact Fin.ext (Prod.mk.inj h2).1

theorem gW_n (G : Digraph) (ρ : List ℕ) : (gW G ρ).n = G.n := rfl

theorem gW_arcs_length (G : Digraph) (ρ : List ℕ) : (gW G ρ).arcs.length = G.arcs.length := by
  simp [gW]

theorem gW_wf (G : Digraph) (hwf : G.WellFormed) (ρ : List ℕ)
    (hρ : ∀ i < G.arcs.length, ρ.getD i 0 < 2 * G.arcs.length) : (gW G ρ).WellFormed := by
  have hnd : ((gW G ρ).arcs.map fun a => (a.1, a.2.1)).Nodup := by
    rw [RGW_ends G ρ]; exact hwf.2
  refine ⟨?_, hnd⟩
  intro a ha
  simp only [gW, List.mem_map, List.mem_range] at ha
  obtain ⟨i, hi, rfl⟩ := ha
  have hx : G.arcs.getD i (0, 0, 0) ∈ G.arcs := by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  obtain ⟨h1, h2, h3, h4⟩ := hwf.1 _ hx
  have hw : bMul G.n G.arcs.length * (G.arcs.getD i (0, 0, 0)).2.2
      ≤ bMul G.n G.arcs.length * G.W := Nat.mul_le_mul_left _ h4
  have hr : ρ.getD i 0 ≤ 2 * G.arcs.length := le_of_lt (hρ i hi)
  exact ⟨h1, h2, h3, Nat.add_le_add hw hr⟩

theorem gW_isArc (G : Digraph) (ρ : List ℕ) (u v : ℕ) : (gW G ρ).IsArc u v ↔ G.IsArc u v := by
  constructor
  · rintro ⟨w, hw⟩
    simp only [gW, List.mem_map, List.mem_range] at hw
    obtain ⟨i, hi, he⟩ := hw
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1, h2, -⟩ := he
    subst h1 h2
    exact ⟨(G.arcs.getD i (0, 0, 0)).2.2, by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi⟩
  · rintro ⟨w, hw⟩
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.1 hw
    have hg : G.arcs.getD i (0, 0, 0) = (u, v, w) := by
      rw [List.getD_eq_getElem _ _ hi]; exact heq
    refine ⟨bMul G.n G.arcs.length * w + ρ.getD i 0, ?_⟩
    have h := RGW_arc_mem G ρ i hi
    rw [hg] at h
    exact h

theorem gW_isHam (G : Digraph) (ρ : List ℕ) (s : Fin G.n → Fin G.n) :
    (gW G ρ).IsHam s ↔ G.IsHam s := by
  exact and_congr (forall_congr' fun v => gW_isArc G ρ _ _) Iff.rfl

theorem gW_hamWt (G : Digraph) (hwf : G.WellFormed) (ρ : List ℕ) (s : Fin G.n → Fin G.n)
    (hs : G.IsHam s) :
    (gW G ρ).hamWt s = bMul G.n G.arcs.length * G.hamWt s + ∑ i ∈ arcIdxSet G s, ρ.getD i 0 := by
  obtain ⟨idx, hidx, hsum⟩ := RGW_idx G hwf s hs
  have hw : (gW G ρ).hamWt s = ∑ v : Fin G.n,
      (bMul G.n G.arcs.length * G.arcWt (v : ℕ) (s v : ℕ) + ρ.getD (idx v) 0) := by
    unfold Digraph.hamWt
    apply Finset.sum_congr rfl
    intro v _
    exact RGW_arcWt G hwf ρ (idx v) (hidx v).1 (v : ℕ) (s v : ℕ) (hidx v).2
  have h1 := hsum (fun i => ρ.getD i 0)
  rw [hw, Finset.sum_add_distrib, ← Finset.mul_sum, h1]
  rfl

theorem rho_sum_lt (G : Digraph) (hwf : G.WellFormed) (ρ : List ℕ)
    (hρ : ∀ i < G.arcs.length, ρ.getD i 0 < 2 * G.arcs.length) (s : Fin G.n → Fin G.n)
    (hs : G.IsHam s) : ∑ i ∈ arcIdxSet G s, ρ.getD i 0 < bMul G.n G.arcs.length := by
  obtain ⟨idx, hidx, hsum⟩ := RGW_idx G hwf s hs
  have h1 := hsum (fun i => ρ.getD i 0)
  rw [h1]
  have h2 : ∑ v : Fin G.n, ρ.getD (idx v) 0 ≤ ∑ _v : Fin G.n, 2 * G.arcs.length :=
    Finset.sum_le_sum fun v _ => le_of_lt (hρ _ (hidx v).1)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  unfold bMul
  nlinarith [h2]

end RingCSP.TspRand
