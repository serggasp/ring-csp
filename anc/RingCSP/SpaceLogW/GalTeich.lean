module

public import RingCSP.SpaceLogW.GalBasic

@[expose] public section

namespace RingCSP.SpaceLogW

open RingCSPSpecSpaceLogW Polynomial

/-- The residue field `𝔽 = 𝔽_q[z]/(f mod q)`. -/
private abbrev GalTeich_F (q : ℕ) (f : Polynomial ℤ) : Type :=
  AdjoinRoot (f.map (Int.castRingHom (ZMod q)))

private theorem GalTeich_eval (q ν : ℕ) (f : Polynomial ℤ) (h : q ∣ q ^ ν) :
    eval₂ ((AdjoinRoot.of (f.map (Int.castRingHom (ZMod q)))).comp (ZMod.castHom h (ZMod q)))
      (AdjoinRoot.root (f.map (Int.castRingHom (ZMod q))))
      (f.map (Int.castRingHom (ZMod (q ^ ν)))) = 0 := by
  rw [eval₂_map]
  have : ((AdjoinRoot.of (f.map (Int.castRingHom (ZMod q)))).comp
      (ZMod.castHom h (ZMod q))).comp (Int.castRingHom (ZMod (q ^ ν))) =
      (AdjoinRoot.of (f.map (Int.castRingHom (ZMod q)))).comp (Int.castRingHom (ZMod q)) :=
    RingHom.ext_int _ _
  rw [this, ← eval₂_map, AdjoinRoot.eval₂_root]

/-- The reduction `ρ : 𝔾 → 𝔽`. -/
private noncomputable def GalTeich_rho (q ν : ℕ) (f : Polynomial ℤ) (h : q ∣ q ^ ν) :
    GalRing q ν f →+* GalTeich_F q f :=
  AdjoinRoot.lift _ _ (GalTeich_eval q ν f h)

private theorem GalTeich_rho_root (q ν : ℕ) (f : Polynomial ℤ) (h : q ∣ q ^ ν) :
    GalTeich_rho q ν f h (AdjoinRoot.root _) = AdjoinRoot.root _ :=
  AdjoinRoot.lift_root _

private theorem GalTeich_rho_mk (q ν : ℕ) (f : Polynomial ℤ) (h : q ∣ q ^ ν)
    (p : Polynomial (ZMod (q ^ ν))) :
    GalTeich_rho q ν f h (AdjoinRoot.mk _ p) = AdjoinRoot.mk _ (p.map (ZMod.castHom h (ZMod q))) := by
  unfold GalTeich_rho
  rw [AdjoinRoot.lift_mk, ← eval₂_map, ← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq]

private theorem GalTeich_rho_surj (q ν : ℕ) (f : Polynomial ℤ) (h : q ∣ q ^ ν) :
    Function.Surjective (GalTeich_rho q ν f h) := by
  intro y
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective y
  obtain ⟨p', rfl⟩ := Polynomial.map_surjective _ (ZMod.ringHom_surjective (ZMod.castHom h (ZMod q))) p
  exact ⟨AdjoinRoot.mk _ p', GalTeich_rho_mk q ν f h p'⟩

/-- The kernel of `ρ` is `q 𝔾`. -/
private theorem GalTeich_ker (q ν : ℕ) (f : Polynomial ℤ) (hq : q.Prime) (h : q ∣ q ^ ν)
    (x : GalRing q ν f) (hx : GalTeich_rho q ν f h x = 0) : ∃ w, x = (q : GalRing q ν f) * w := by
  have : NeZero (q ^ ν) := ⟨pow_ne_zero _ hq.ne_zero⟩
  set c := ZMod.castHom h (ZMod q)
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [GalTeich_rho_mk, AdjoinRoot.mk_eq_zero] at hx
  obtain ⟨a, ha⟩ := hx
  obtain ⟨a', rfl⟩ := Polynomial.map_surjective _ (ZMod.ringHom_surjective c) a
  have hmap : (f.map (Int.castRingHom (ZMod (q ^ ν)))).map c = f.map (Int.castRingHom (ZMod q)) := by
    rw [Polynomial.map_map]
    congr 1
    exact RingHom.ext_int _ _
  have hker : p - f.map (Int.castRingHom (ZMod (q ^ ν))) * a' ∈ RingHom.ker (Polynomial.mapRingHom c) := by
    rw [RingHom.mem_ker, coe_mapRingHom, Polynomial.map_sub, Polynomial.map_mul, hmap, ha, sub_self]
  have hkc : RingHom.ker c ≤ Ideal.span {((q : ℕ) : ZMod (q ^ ν))} := by
    intro y hy
    rw [RingHom.mem_ker] at hy
    rw [← ZMod.natCast_zmod_val y, map_natCast, ZMod.natCast_eq_zero_iff] at hy
    obtain ⟨k, hk⟩ := hy
    rw [Ideal.mem_span_singleton']
    refine ⟨(k : ZMod (q ^ ν)), ?_⟩
    rw [← ZMod.natCast_zmod_val y, hk, Nat.cast_mul, mul_comm]
  rw [Polynomial.ker_mapRingHom] at hker
  have hker2 := Ideal.map_mono (f := Polynomial.C) hkc hker
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton'] at hker2
  obtain ⟨b, hb⟩ := hker2
  refine ⟨AdjoinRoot.mk _ b, ?_⟩
  have : p = f.map (Int.castRingHom (ZMod (q ^ ν))) * a' + b * C ((q : ℕ) : ZMod (q ^ ν)) := by
    rw [hb]; ring
  rw [this, map_add, map_mul, AdjoinRoot.mk_self, zero_mul, zero_add, map_mul, map_natCast,
    map_natCast, mul_comm]

/-- `ρ a = ρ b` gives `a^{q^{ν−1}} = b^{q^{ν−1}}`. -/
private theorem GalTeich_pow_eq (q ν : ℕ) (f : Polynomial ℤ) (hq : q.Prime) (hν : 1 ≤ ν) (h : q ∣ q ^ ν)
    (a b : GalRing q ν f) (hab : GalTeich_rho q ν f h a = GalTeich_rho q ν f h b) :
    a ^ q ^ (ν - 1) = b ^ q ^ (ν - 1) := by
  obtain ⟨w, hw⟩ := GalTeich_ker q ν f hq h (a - b) (by rw [map_sub, hab, sub_self])
  have h1 := dvd_sub_pow_of_dvd_sub (p := q) (a := a) (b := b) ⟨w, hw⟩ (ν - 1)
  rw [Nat.sub_add_cancel hν, galRing_pow_eq_zero, zero_dvd_iff, sub_eq_zero] at h1
  exact h1

/-- `ρ u ≠ 0` gives that `u` is a unit. -/
private theorem GalTeich_isUnit (q ν : ℕ) (f : Polynomial ℤ) (hq : q.Prime) (h : q ∣ q ^ ν)
    [Fact q.Prime] [Fact (Irreducible (f.map (Int.castRingHom (ZMod q))))]
    (u : GalRing q ν f) (hu : GalTeich_rho q ν f h u ≠ 0) : IsUnit u := by
  obtain ⟨v, hv⟩ := GalTeich_rho_surj q ν f h (GalTeich_rho q ν f h u)⁻¹
  obtain ⟨w, hw⟩ := GalTeich_ker q ν f hq h (1 - u * v)
    (by rw [map_sub, map_one, map_mul, hv, mul_inv_cancel₀ hu, sub_self])
  have hnil : IsNilpotent (1 - u * v) :=
    ⟨ν, by rw [hw, mul_pow, galRing_pow_eq_zero, zero_mul]⟩
  have := hnil.isUnit_one_sub
  rw [sub_sub_cancel] at this
  exact isUnit_of_mul_isUnit_left this

/-- `j % q^β` from the base-`q` digits. -/
private theorem GalTeich_digits (q β j : ℕ) :
    j % q ^ β = ∑ i ∈ Finset.range β, (j / q ^ i % q) * q ^ i := by
  induction β with
  | zero => simp [Nat.mod_one]
  | succ β ih => rw [Nat.mod_pow_succ, ih, Finset.sum_range_succ, mul_comm (q ^ β)]

private theorem GalTeich_rho_digit (q ν β : ℕ) (f : Polynomial ℤ) (h : q ∣ q ^ ν) (j : ℕ) :
    GalTeich_rho q ν f h (digitElt q ν β f j) =
      ∑ i ∈ Finset.range β, ((j / q ^ i % q : ℕ) : GalTeich_F q f) * AdjoinRoot.root _ ^ i := by
  unfold digitElt
  simp only [map_sum, map_mul, map_natCast, map_pow, GalTeich_rho_root]

/-- The digit polynomials of `j < q^β` have pairwise different residues. -/
private theorem GalTeich_digit_inj (q ν β : ℕ) (f : Polynomial ℤ) (hf : IsGaloisModulus q β f)
    (h : q ∣ q ^ ν) [Fact q.Prime] [Fact (Irreducible (f.map (Int.castRingHom (ZMod q))))]
    (j k : ℕ) (hj : j < q ^ β) (hk : k < q ^ β)
    (hjk : GalTeich_rho q ν f h (digitElt q ν β f j) = GalTeich_rho q ν f h (digitElt q ν β f k)) :
    j = k := by
  have hne : f.map (Int.castRingHom (ZMod q)) ≠ 0 := (hf.1.map _).ne_zero
  set pb := AdjoinRoot.powerBasis hne
  have hdim : pb.dim = β := by
    rw [AdjoinRoot.powerBasis_dim, hf.1.natDegree_map, hf.2.1]
  have key : ∀ m : ℕ, GalTeich_rho q ν f h (digitElt q ν β f m) =
      ∑ i : Fin pb.dim, ((m / q ^ (i : ℕ) % q : ℕ) : ZMod q) • pb.basis i := by
    intro m
    rw [GalTeich_rho_digit]
    simp only [PowerBasis.coe_basis, pb, AdjoinRoot.powerBasis_gen]
    rw [Fin.sum_univ_eq_sum_range (fun i => ((m / q ^ i % q : ℕ) : ZMod q) •
      AdjoinRoot.root (f.map (Int.castRingHom (ZMod q))) ^ i) pb.dim, hdim]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_natCast]
  rw [key, key] at hjk
  have hc := congrArg (fun y => (pb.basis.repr y : Fin pb.dim → ZMod q)) hjk
  rw [Module.Basis.repr_sum_self, Module.Basis.repr_sum_self] at hc
  have hdig : ∀ i < β, j / q ^ i % q = k / q ^ i % q := by
    intro i hi
    have := congrFun hc ⟨i, by omega⟩
    simp only at this
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod, Nat.mod_mod] at this
    exact this
  rw [← Nat.mod_eq_of_lt hj, ← Nat.mod_eq_of_lt hk, GalTeich_digits, GalTeich_digits]
  exact Finset.sum_congr rfl fun i hi => by rw [hdig i (Finset.mem_range.1 hi)]

private theorem GalTeich_rho_digit_zero (q ν β : ℕ) (f : Polynomial ℤ) (h : q ∣ q ^ ν) :
    GalTeich_rho q ν f h (digitElt q ν β f 0) = 0 := by
  rw [GalTeich_rho_digit]
  simp only [Nat.zero_div, Nat.zero_mod, Nat.cast_zero, zero_mul, Finset.sum_const_zero]

/-- `𝔽` has `q^β` elements. -/
private theorem GalTeich_card (q β : ℕ) (f : Polynomial ℤ) (hf : IsGaloisModulus q β f)
    [Fact q.Prime] [Fact (Irreducible (f.map (Int.castRingHom (ZMod q))))] :
    ∃ _ : Fintype (GalTeich_F q f), Fintype.card (GalTeich_F q f) = q ^ β := by
  have hne : f.map (Int.castRingHom (ZMod q)) ≠ 0 := (hf.1.map _).ne_zero
  set pb := AdjoinRoot.powerBasis hne
  have hdim : pb.dim = β := by
    rw [AdjoinRoot.powerBasis_dim, hf.1.natDegree_map, hf.2.1]
  let e := pb.basis.equivFun.toEquiv
  let inst : Fintype (GalTeich_F q f) := Fintype.ofEquiv _ e.symm
  refine ⟨inst, ?_⟩
  rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_fin, hdim]

/-- **M2.** The Teichmüller points are the powers of one element `γ` of order dividing
`r = q^β − 1`, with `γ^a − 1` a unit for `0 < a < r`. -/
theorem teich_cyclic (q ν β : ℕ) (f : Polynomial ℤ) (hq : q.Prime) (hν : 1 ≤ ν) (hβ : 1 ≤ β) (hf : IsGaloisModulus q β f) :
    ∃ γ : GalRing q ν f, γ ^ (q ^ β - 1) = 1 ∧
      (∀ a : ℕ, 0 < a → a < q ^ β - 1 → IsUnit (γ ^ a - 1)) ∧
      ∀ j < q ^ β - 1, ∃ i < q ^ β - 1, teichPt q ν β f j = γ ^ i := by
  have hdvd : q ∣ q ^ ν := dvd_pow_self q (by omega)
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (Irreducible (f.map (Int.castRingHom (ZMod q)))) := ⟨hf.2.2⟩
  classical
  obtain ⟨_, hcard⟩ := GalTeich_card q β f hf
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GalTeich_F q f)ˣ)
  have hord : orderOf g = q ^ β - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
      hcard]
  obtain ⟨x, hx⟩ := GalTeich_rho_surj q ν f hdvd (g : GalTeich_F q f)
  have hqβ : 0 < q ^ β := pow_pos hq.pos β
  have hcop : Nat.Coprime (q ^ β - 1) q := by
    have h1 : Nat.Coprime (q ^ β) (q ^ β - 1) :=
      (Nat.coprime_self_sub_right (by omega)).2 (Nat.coprime_one_right _)
    exact (h1.coprime_dvd_left (dvd_pow_self q (by omega))).symm
  refine ⟨x ^ q ^ (ν - 1), ?_, ?_, ?_⟩
  · rw [← pow_mul, mul_comm (q ^ (ν - 1)) (q ^ β - 1), pow_mul,
      GalTeich_pow_eq q ν f hq hν hdvd (x ^ (q ^ β - 1)) 1
        (by rw [map_pow, hx, map_one, ← Units.val_pow_eq_pow_val, ← hord, pow_orderOf_eq_one,
          Units.val_one]), one_pow]
  · intro a ha0 har
    apply GalTeich_isUnit q ν f hq hdvd
    rw [map_sub, map_one, map_pow, map_pow, hx, ← pow_mul, ← Units.val_pow_eq_pow_val, sub_ne_zero,
      Ne, Units.val_eq_one]
    intro h1
    have h2 := orderOf_dvd_of_pow_eq_one h1
    rw [hord] at h2
    have h3 : q ^ β - 1 ∣ a := (Nat.Coprime.pow_right (ν - 1) hcop).dvd_of_dvd_mul_left h2
    exact absurd (Nat.le_of_dvd ha0 h3) (by omega)
  · intro j hj
    have hne : GalTeich_rho q ν f hdvd (digitElt q ν β f (j + 1)) ≠ 0 := by
      intro h0
      rw [← GalTeich_rho_digit_zero q ν β f hdvd] at h0
      have := GalTeich_digit_inj q ν β f hf hdvd _ _ (by omega) hqβ h0
      omega
    have hmem := hg (Units.mk0 _ hne)
    rw [mem_zpowers_iff_mem_range_orderOf, Finset.mem_image] at hmem
    obtain ⟨i, hi, hgi⟩ := hmem
    rw [Finset.mem_range, hord] at hi
    refine ⟨i, hi, ?_⟩
    unfold teichPt
    rw [← pow_mul, mul_comm (q ^ (ν - 1)) i, pow_mul]
    exact GalTeich_pow_eq q ν f hq hν hdvd _ _
      (by rw [map_pow, hx, ← Units.val_pow_eq_pow_val, hgi, Units.val_mk0])

/-- **M2.** The Teichmüller points with numbers `< q^β − 1` are pairwise different. -/
theorem teichPt_injOn (q ν β : ℕ) (f : Polynomial ℤ) (hq : q.Prime) (hν : 1 ≤ ν) (hβ : 1 ≤ β) (hf : IsGaloisModulus q β f) :
    Set.InjOn (teichPt q ν β f) (Finset.range (q ^ β - 1) : Set ℕ) := by
  intro j hj k hk hjk
  simp only [Finset.coe_range, Set.mem_Iio] at hj hk
  have hdvd : q ∣ q ^ ν := dvd_pow_self q (by omega)
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (Irreducible (f.map (Int.castRingHom (ZMod q)))) := ⟨hf.2.2⟩
  have : CharP (GalTeich_F q f) q :=
    charP_of_injective_algebraMap (algebraMap (ZMod q) (GalTeich_F q f)).injective q
  have : ExpChar (GalTeich_F q f) q := ExpChar.prime hq
  have h1 := congrArg (GalTeich_rho q ν f hdvd) hjk
  unfold teichPt at h1
  rw [map_pow, map_pow, ← iterateFrobenius_def, ← iterateFrobenius_def] at h1
  have h2 := iterateFrobenius_inj _ q (ν - 1) h1
  have := GalTeich_digit_inj q ν β f hf hdvd _ _ (by omega) (by omega) h2
  omega

end RingCSP.SpaceLogW
