module

public import RingCSP.SpecSteps
public import RingCSP.Rcsp.PcL7Lemma9
public import RingCSP.Rcsp.PcO1Vop

@[expose] public section

namespace RingCSP.Steps

open Finset MvPolynomial RingCSPSpecSteps RingCSP.Rcsp RingCSP.Rcsp.Pc

private lemma FILE_mwt_pos {d : ℕ →₀ ℕ} (hd : d ≠ 0) : 0 < mwt d := by
  have hex : ∃ i, d i ≠ 0 := by
    by_contra h
    push Not at h
    exact hd (Finsupp.ext fun i => by simpa using h i)
  obtain ⟨i, hi⟩ := hex
  unfold mwt
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_pos' (fun j _ => Nat.zero_le _) ⟨i, Finsupp.mem_support_iff.2 hi, ?_⟩
  rw [smul_eq_mul]
  unfold wt
  exact Nat.mul_pos (Nat.pos_of_ne_zero hi) (Nat.succ_pos i)

private lemma FILE_eq_C {p : V} (hp : p ∈ VE 0) : p = C (p.coeff 0) := by
  ext d
  rw [coeff_C]
  split_ifs with h
  · rw [← h]
  · by_contra hne
    have hd := (mem_VE_iff 0 p).1 hp d (mem_support_iff.2 hne)
    have hpos := FILE_mwt_pos (Ne.symm h)
    omega

private lemma FILE_wcomp_mem (E : ℕ) (f : V) : wcomp E f ∈ VE E := by
  unfold wcomp VE
  rw [mem_weightedHomogeneousSubmodule]
  exact weightedHomogeneousComponent_isWeightedHomogeneous (w := wt) (n := E) (φ := f)

theorem lemThreeIdentities : LemThreeIdentities := by
  intro h _hh b hb a ha
  refine ⟨fun θ => ?_, fun θ hθ f hf => ?_, ?_⟩
  · refine LinearMap.ext fun f => ?_
    have hv : f = ∑ᶠ E : ℕ, wcomp E f := by
      unfold wcomp
      exact (sum_weightedHomogeneousComponent wt f).symm
    rw [hv]
    refine finsum_induction (fun x : V => Qs a b h θ x = QsSwap a b h θ x) (by simp)
      (fun x y hx hy => ?_) (fun E => ?_)
    · rw [map_add, map_add, hx, hy]
    · exact (lemma9 a b h hb ha E _ (FILE_wcomp_mem E f)).1 θ
  · rcases lt_abs.mp hθ with h1 | h1
    · exact (lemma9 a b h hb ha h f hf).2.1 θ (by push_cast; linarith)
    · rw [(lemma9 a b h hb ha h f hf).1 θ]
      exact (lemma9 a b h hb ha h f hf).2.2.1 θ (by push_cast; linarith)
  · have hc := vop_mem_VE a (-(h : ℤ)) h b hb (by omega)
    have h0 : ((h : ℤ) + -(h : ℤ)).toNat = 0 := by omega
    rw [h0] at hc
    refine ⟨(vop a (-(h : ℤ)) b).coeff 0, FILE_eq_C hc, ?_⟩
    intro f hf
    have key := (lemma9 a b h hb ha h f hf).2.2.2
    have e : ((h + h : ℕ) : ℤ) = 2 * (h : ℤ) := by push_cast; ring
    rw [e] at key
    exact key

end RingCSP.Steps
