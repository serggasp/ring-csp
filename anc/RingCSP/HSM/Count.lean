module

public import RingCSP.HSM.InF

@[expose] public section

namespace RingCSP.HSM

open RingCSPSpecHamSparse RingCSPSpecUniform Groundwork

/-- The test of the candidate `c` in the count `cntF`. -/
def B08_sel (G : ZDigraph) (r : ℕ) (Z : List ℕ) (c : ℕ) : Bool :=
  candOK (hsI G r) Z (candN (hsI G r) c) && inFB (hsI G r) (candN (hsI G r) c)

theorem B08_sel_iff (G : ZDigraph) {r : ℕ} (hrm : r ≤ G.m) (Z : List ℕ) {c : ℕ}
    (hc : c < mC (hsI G r)) :
    B08_sel G r Z c = true ↔
      G.InF r (candN (hsI G r) c).toFinset ∧ Z.toFinset ⊆ (candN (hsI G r) c).toFinset := by
  obtain ⟨hl, hnd, hlt⟩ := candN_spec G r hc
  have hlen : (candN (hsI G r) c).length = r := hl.trans (hRc_hsI G hrm)
  have hco := candOK_iff G Z hnd hlen hlt
  unfold B08_sel
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨hc1, hS⟩ := hco.mp h1
    obtain ⟨_, _, hti, hhi⟩ := hc1
    exact ⟨(inFB_iff G hrm hnd hlen hlt hti hhi).mp h2, hS⟩
  · rintro ⟨hF, hS⟩
    obtain ⟨hconn, _⟩ := id hF
    obtain ⟨_, _, hti, hhi⟩ := id hconn
    exact ⟨hco.mpr ⟨hconn, hS⟩, (inFB_iff G hrm hnd hlen hlt hti hhi).mpr hF⟩

theorem cntF_eq (G : ZDigraph) {r : ℕ} (hrm : r ≤ G.m) (Z : List ℕ) :
    cntF (hsI G r) Z = (G.FamZ r Z.toFinset).card := by
  obtain ⟨T, hT⟩ : ∃ T : Finset ℕ,
      T = ((List.range (mC (hsI G r))).filter (B08_sel G r Z)).toFinset := ⟨_, rfl⟩
  have hT_mem : ∀ c, c ∈ T ↔ c < mC (hsI G r) ∧ B08_sel G r Z c = true := by
    intro c
    rw [hT, List.mem_toFinset, List.mem_filter, List.mem_range]
  have hcnt : cntF (hsI G r) Z = T.card := by
    unfold cntF
    rw [hT, List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range),
      List.countP_eq_length_filter]
    rfl
  have hinj : Set.InjOn (fun c => (candN (hsI G r) c).toFinset) (T : Set ℕ) := by
    intro a ha b hb hab
    exact (candN_bij G r).injOn (Set.mem_Iio.mpr ((hT_mem a).mp (Finset.mem_coe.mp ha)).1)
      (Set.mem_Iio.mpr ((hT_mem b).mp (Finset.mem_coe.mp hb)).1) hab
  have himg : T.image (fun c => (candN (hsI G r) c).toFinset) = G.FamZ r Z.toFinset := by
    ext N
    simp only [ZDigraph.FamZ, ZDigraph.Fam, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨hcl, hsel⟩ := (hT_mem c).mp hc
      have hF := (B08_sel_iff G hrm Z hcl).mp hsel
      have hmem := (candN_bij G r).mapsTo (Set.mem_Iio.mpr hcl)
      rw [hRc_hsI G hrm] at hmem
      exact ⟨⟨Finset.mem_coe.mp hmem, hF.1⟩, hF.2⟩
    · rintro ⟨⟨hmem, hF⟩, hS⟩
      have hmem' : N ∈ (Finset.range G.m).powersetCard (hRc (hsI G r)) := by
        rw [hRc_hsI G hrm]; exact hmem
      obtain ⟨c, hc, hfc⟩ := (candN_bij G r).surjOn (Finset.mem_coe.mpr hmem')
      have hcl := Set.mem_Iio.mp hc
      have hfc' : (candN (hsI G r) c).toFinset = N := hfc
      have hsel := (B08_sel_iff G hrm Z hcl).mpr (by rw [hfc']; exact ⟨hF, hS⟩)
      exact ⟨c, (hT_mem c).mpr ⟨hcl, hsel⟩, hfc⟩
  calc cntF (hsI G r) Z = T.card := hcnt
    _ = (T.image (fun c => (candN (hsI G r) c).toFinset)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ = (G.FamZ r Z.toFinset).card := by rw [himg]

end RingCSP.HSM
