module

public import RingCSP.HSM.Prec
public import RingCSP.HSM.Compl
public import RingCSP.HSM.Route

@[expose] public section

namespace RingCSP.HSM

open RingCSPSpecHamSparse RingCSPSpecUniform Groundwork

theorem B07_map_nodup (f : ℕ → ℕ) {N : List ℕ} (hN : N.Nodup)
    (hinj : Set.InjOn f (N.toFinset : Set ℕ)) : (N.map f).Nodup := by
  refine List.Nodup.map_on ?_ hN
  intro x hx y hy hxy
  exact hinj (Finset.mem_coe.mpr (List.mem_toFinset.mpr hx))
    (Finset.mem_coe.mpr (List.mem_toFinset.mpr hy)) hxy

theorem B07_connB_nodup (G : ZDigraph) (r : ℕ) {N : List ℕ}
    (h : connB (hsI G r) N = true) : (N.map G.tl).Nodup ∧ (N.map G.hd).Nodup := by
  unfold connB at h
  rw [Bool.and_eq_true, nodupB_iff, nodupB_iff] at h
  exact h

theorem B07_mapsTo {X Y : Finset ℕ} {ρ : ℕ → ℕ} (h : ZDigraph.IsRouting X Y ρ) :
    ∀ y ∈ Y, ρ y ∈ X := by
  obtain ⟨hB, _⟩ := h
  intro y hy
  exact Finset.mem_coe.mp (hB.mapsTo (Finset.mem_coe.mpr hy))

theorem anyBad_iff (G : ZDigraph) {r : ℕ} (hrm : r ≤ G.m) {N : List ℕ} (hN : N.Nodup)
    (hlen : N.length = r) (hlt : ∀ j ∈ N, j < G.m)
    (hti : Set.InjOn G.tl (N.toFinset : Set ℕ)) (hhi : Set.InjOn G.hd (N.toFinset : Set ℕ))
    {ρL : List (ℕ × ℕ)}
    (hρ : ZDigraph.IsRouting (G.tails N.toFinset) (G.heads N.toFinset) (rhoF ρL)) :
    anyBad (hsI G r) N ρL = true ↔
      ∃ N', G.SameEnds r N' N.toFinset ∧ G.Prec N' N.toFinset ∧ G.Completes N' (rhoF ρL) := by
  have hmapOf : ∀ L : Finset ℕ, G.tails L = G.tails N.toFinset → G.heads L = G.heads N.toFinset →
      ∀ y ∈ G.heads L, rhoF ρL y ∈ G.tails L := by
    intro L ht hh y hy
    rw [hh] at hy
    rw [ht]
    exact B07_mapsTo hρ y hy
  unfold anyBad
  rw [List.any_eq_true]
  constructor
  · rintro ⟨c, hc, hbad⟩
    have hcl : c < mC (hsI G r) := List.mem_range.mp hc
    obtain ⟨hl0, hnd, hlt'⟩ := candN_spec G r hcl
    rw [hRc_hsI G hrm] at hl0
    simp only [badB, Bool.and_eq_true] at hbad
    obtain ⟨⟨⟨hcb, hsb⟩, hpb⟩, hcob⟩ := hbad
    have hs := (sameB_iff G r _ N).mp hsb
    have hX' := B07_connB_nodup G r hcb
    have hi' := ((connB_iff G r hnd).mp hcb).1
    have hic := (isConn_iff G hnd hl0 hlt').mpr hcb
    refine ⟨(candN (hsI G r) c).toFinset, ⟨hic, hs.1, hs.2⟩, ?_, ?_⟩
    · exact (precB_iff G r hnd hN hi' hti hX'.1 (B07_map_nodup G.tl hN hti) hs.1).mp hpb
    · exact (complB_iff G r ρL hi' (hmapOf _ hs.1 hs.2)).mp hcob
  · rintro ⟨N', ⟨hic, ht, hh⟩, hprec, hcomp⟩
    have hmem : N' ∈ (Finset.range G.m).powersetCard (hRc (hsI G r)) := by
      rw [hRc_hsI G hrm]
      exact Finset.mem_powersetCard.mpr ⟨fun j hj => Finset.mem_range.mpr (hic.2.1 j hj), hic.1⟩
    obtain ⟨c, hc, hcN⟩ := (candN_bij G r).surjOn (Finset.mem_coe.mpr hmem)
    have hcl : c < mC (hsI G r) := Set.mem_Iio.mp hc
    have hcN' : (candN (hsI G r) c).toFinset = N' := hcN
    obtain ⟨hl0, hnd, hlt'⟩ := candN_spec G r hcl
    rw [hRc_hsI G hrm] at hl0
    have hic' : G.IsConn r (candN (hsI G r) c).toFinset := by rw [hcN']; exact hic
    have hcb : connB (hsI G r) (candN (hsI G r) c) = true :=
      (isConn_iff G hnd hl0 hlt').mp hic'
    have hi' := ((connB_iff G r hnd).mp hcb).1
    have hX' := B07_connB_nodup G r hcb
    have hs1 : G.tails (candN (hsI G r) c).toFinset = G.tails N.toFinset := by
      rw [hcN']; exact ht
    have hs2 : G.heads (candN (hsI G r) c).toFinset = G.heads N.toFinset := by
      rw [hcN']; exact hh
    have hsb : sameB (hsI G r) (candN (hsI G r) c) N = true :=
      (sameB_iff G r _ N).mpr ⟨hs1, hs2⟩
    have hpb : precB (hsI G r) (candN (hsI G r) c) N = true :=
      (precB_iff G r hnd hN hi' hti hX'.1 (B07_map_nodup G.tl hN hti) hs1).mpr (by
        rw [hcN']; exact hprec)
    have hcob : complB (hsI G r) (candN (hsI G r) c) ρL = true :=
      (complB_iff G r ρL hi' (hmapOf _ hs1 hs2)).mpr (by rw [hcN']; exact hcomp)
    refine ⟨c, List.mem_range.mpr hcl, ?_⟩
    simp only [badB, Bool.and_eq_true]
    exact ⟨⟨⟨hcb, hsb⟩, hpb⟩, hcob⟩

theorem inFB_iff (G : ZDigraph) {r : ℕ} (hrm : r ≤ G.m) {N : List ℕ} (hN : N.Nodup)
    (hlen : N.length = r) (hlt : ∀ j ∈ N, j < G.m)
    (hti : Set.InjOn G.tl (N.toFinset : Set ℕ)) (hhi : Set.InjOn G.hd (N.toFinset : Set ℕ)) :
    inFB (hsI G r) N = true ↔ G.InF r N.toFinset := by
  have hX : (N.map G.tl).Nodup := B07_map_nodup G.tl hN hti
  have hY : (N.map G.hd).Nodup := B07_map_nodup G.hd hN hhi
  have hcb : connB (hsI G r) N = true := (connB_iff G r hN).mpr ⟨hti, hhi⟩
  have hIC : G.IsConn r N.toFinset := (isConn_iff G hN hlen hlt).mpr hcb
  have hPc : ∀ ρ ρ' : ℕ → ℕ,
      ZDigraph.IsRouting (G.tails N.toFinset) (G.heads N.toFinset) ρ →
      ZDigraph.IsRouting (G.tails N.toFinset) (G.heads N.toFinset) ρ' →
      (∀ y ∈ G.heads N.toFinset, ρ y = ρ' y) →
      ((G.Completes N.toFinset ρ ∧ ∀ N' : Finset ℕ, G.SameEnds r N' N.toFinset →
          G.Prec N' N.toFinset → ¬ G.Completes N' ρ) ↔
        (G.Completes N.toFinset ρ' ∧ ∀ N' : Finset ℕ, G.SameEnds r N' N.toFinset →
          G.Prec N' N.toFinset → ¬ G.Completes N' ρ')) := by
    intro ρ ρ' h1 _ heq
    have hm1 := B07_mapsTo h1
    have hcN : G.Completes N.toFinset ρ ↔ G.Completes N.toFinset ρ' :=
      completes_congr G (fun y hy => hm1 y hy) heq
    have hcongr : ∀ N' : Finset ℕ, G.SameEnds r N' N.toFinset →
        (G.Completes N' ρ ↔ G.Completes N' ρ') := by
      intro N' hs
      obtain ⟨_, ht, hh⟩ := hs
      refine completes_congr G (N := N') (fun y hy => ?_) (fun y hy => ?_)
      · rw [hh] at hy
        rw [ht]
        exact hm1 y hy
      · rw [hh] at hy
        exact heq y hy
    constructor
    · rintro ⟨hc, hn⟩
      exact ⟨hcN.mp hc, fun N' hs hp hc' => hn N' hs hp ((hcongr N' hs).mpr hc')⟩
    · rintro ⟨hc, hn⟩
      exact ⟨hcN.mpr hc, fun N' hs hp hc' => hn N' hs hp ((hcongr N' hs).mp hc')⟩
  have hRoute := route_iff G r hX hY
    (fun ρ => G.Completes N.toFinset ρ ∧ ∀ N' : Finset ℕ, G.SameEnds r N' N.toFinset →
      G.Prec N' N.toFinset → ¬ G.Completes N' ρ) hPc
  have hInF : G.InF r N.toFinset ↔ ∃ ρ, ZDigraph.IsRouting (G.tails N.toFinset)
      (G.heads N.toFinset) ρ ∧ (G.Completes N.toFinset ρ ∧ ∀ N' : Finset ℕ,
        G.SameEnds r N' N.toFinset → G.Prec N' N.toFinset → ¬ G.Completes N' ρ) := by
    constructor
    · rintro ⟨_, ρ, hr, hc, hn⟩
      exact ⟨ρ, hr, hc, hn⟩
    · rintro ⟨ρ, hr, hc, hn⟩
      exact ⟨hIC, ρ, hr, hc, hn⟩
  have hper : ∀ j, j < N.length.factorial →
      ((rtB (hsI G r) N j && !anyBad (hsI G r) N (rhoL (hsI G r) N j)) = true ↔
        (routeOK (hsI G r) N (rhoL (hsI G r) N j) = true ∧
          (G.Completes N.toFinset (rhoF (rhoL (hsI G r) N j)) ∧
            ∀ N' : Finset ℕ, G.SameEnds r N' N.toFinset → G.Prec N' N.toFinset →
              ¬ G.Completes N' (rhoF (rhoL (hsI G r) N j))))) := by
    intro j hj
    by_cases hok : routeOK (hsI G r) N (rhoL (hsI G r) N j) = true
    · have hr := rhoL_routing G r hX hY hj hok
      have hcomp := complB_iff G r (rhoL (hsI G r) N j) hti (B07_mapsTo hr)
      have hbad := anyBad_iff G hrm hN hlen hlt hti hhi hr
      have hnb : ∀ b : Bool, (!b) = true ↔ ¬ (b = true) := by decide
      have hb : (rtB (hsI G r) N j && !anyBad (hsI G r) N (rhoL (hsI G r) N j)) = true ↔
          (routeOK (hsI G r) N (rhoL (hsI G r) N j) = true ∧
            complB (hsI G r) N (rhoL (hsI G r) N j) = true) ∧
            ¬ (anyBad (hsI G r) N (rhoL (hsI G r) N j) = true) := by
        simp only [rtB, Bool.and_eq_true, hnb]
      rw [hb, hcomp, hbad]
      exact ⟨fun h => ⟨h.1.1, h.1.2, fun N' a b c => h.2 ⟨N', a, b, c⟩⟩,
        fun h => ⟨⟨h.1, h.2.1⟩, fun ⟨N', a, b, c⟩ => h.2.2 N' a b c⟩⟩
    · simp [rtB, hok]
  have key : (∃ x ∈ List.range N.length.factorial,
      (rtB (hsI G r) N x && !anyBad (hsI G r) N (rhoL (hsI G r) N x)) = true) ↔
      ∃ j < N.length.factorial, routeOK (hsI G r) N (rhoL (hsI G r) N j) = true ∧
        (G.Completes N.toFinset (rhoF (rhoL (hsI G r) N j)) ∧
          ∀ N' : Finset ℕ, G.SameEnds r N' N.toFinset → G.Prec N' N.toFinset →
            ¬ G.Completes N' (rhoF (rhoL (hsI G r) N j))) := by
    constructor
    · rintro ⟨j, hj, h⟩
      exact ⟨j, List.mem_range.mp hj, (hper j (List.mem_range.mp hj)).mp h⟩
    · rintro ⟨j, hj, h⟩
      exact ⟨j, List.mem_range.mpr hj, (hper j hj).mpr h⟩
  unfold inFB
  rw [List.any_eq_true]
  exact key.trans (hRoute.symm.trans hInF.symm)

end RingCSP.HSM
