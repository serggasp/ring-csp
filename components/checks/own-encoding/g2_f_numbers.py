#!/usr/bin/env python3
"""Check G2f of sec:own-encoding (main.tex): the numbers of G.2 in log space.

Model family of the general route: N = n_0 + r with n_0 = r = N/2, so
n = 2 n_0 + 1 ~ N; ell = ceil(log2(N+2)), lambda = ceil(log2 2 ell),
Delta_s = ell^2, k_* = ceil(N/ell), t_i = 2^(2^i+i+1), P_i the products,
h the least i with P_i >= ell^2.  The numbers imported from G1 are
written with explicit constants: H_rec = c_rec N lambda, M_tr = c_M N,
|V^pot| <= N 2^(c_pot lambda^3) so w_nu^G = ell + c_pot lambda^3, the
constant c_0 of enc:checkprog (10 there) and the constant c_tr of
enc:transcript, which the paper leaves unnamed (its proof only shows that the transcript has O(lambda) bits); the
script takes c_tr = 3 c_1 + 24 c_0, with c_1 a bound on the outcome bits
of a check program divided by lambda, which is a valid choice by the
count in that proof.  Every
number of G2 is then computed exactly as in sec:own-encoding:
M_0 = n Delta_s, H_b, H'_b, n_rw (nu here), ld_max, L_max = n_rw ceil(M_0/k_*), R_tr, Q', Y_max, q_max,
H_pf, M_pf, R_pf, E_G, K_G.
Reported and checked for N = 2^10, ..., 2^60 and mu' in {0, N, N^2},
over several choices of the imported constants:
  F1  2^h < 4 lambda + 2, 4^h = O(lambda^2) and w_h = O(lambda^3);
  F2  ld_max / (ell lambda) is bounded and does not grow from N = 2^40
      to N = 2^60, and L_max / Y_max <= ell^4 (the claim
      L_max/Y_max = ell^{O(1)});
  F3  nu, H_b, R_tr, Q', Y_max, q_max over N lambda + mu' are bounded
      and do not grow there;
  F4  H_pf, M_pf, R_pf, E_G, K_G over N lambda^2 + lambda mu' are
      bounded and do not grow there by more than 5 per cent.  (lambda is
      a step function of ell, so inside a plateau of lambda the factor
      log2(e(L_max+Y_max)/Y_max), which the proof bounds by O(lambda)
      through log ell <= lambda, still drifts upwards by a few per
      cent; the script also checks that factor against 4 lambda.)
Mutations (each must be detected by F4):
  M1  the choices (Y_s) counted as all 2^{L_max} subsets instead of
      those of at most Y_max slots;
  M2  q_max without the cap (K2), that is k_* - 1 + L_max.
Run: python3 -I checks/g2_f_numbers.py   Prints "[result] PASS" or FAIL.
"""
import math
import sys

FAILS = []
CAP = 1.0e6
TOL = 1.05   # lambda is a step function of ell, so a ratio may
# drift by a few per cent inside a plateau of lambda; see F4 below


def fail(s):
    FAILS.append(s)
    if len(FAILS) <= 15:
        print("  FAIL", s)


def cl(x):
    return math.ceil(x)


def numbers(Lg, mu, c_rec=4, c_M=8, c_pot=4, c0=10, c1=8, mutation=None):
    ctr = 3 * c1 + 24 * c0
    N = 2.0 ** Lg
    ell = cl(math.log2(N + 2))
    lam = cl(math.log2(2 * ell))
    Delta = ell * ell
    k = cl(N / ell)
    n = N + 1
    # levels
    P, h, i = 1.0, 0, 0
    while P < ell * ell:
        P *= 2.0 ** (2 ** i + i + 1)
        i += 1
        h = i
    w_h = cl(32 * 4 ** h * math.log2(2 * Delta + 1)) + 1
    M0 = n * Delta
    H_rec = c_rec * N * lam
    H_b = H_rec + k * cl(math.log2(M0 + 1))
    Hp = H_b + mu
    nu = 3 * (H_b + 2) if M0 >= k else 0
    ld_max = 2 + cl(math.log2(M0)) + cl(3 * nu / k)
    d_row = cl(M0 / k)
    L = nu * d_row
    M_tr = c_M * N
    w_nu = ell + c_pot * lam ** 3
    lam_nu = cl(math.log2(2 * w_nu))
    R_tr = 2 * (Hp + 4 * M_tr + 4)
    Qp = R_tr + M_tr * lam_nu
    Y = Hp + nu + Qp
    q = k - 1 + (L if mutation == "M2" else Y)
    ychoices = L if mutation == "M1" else \
        Y * math.log2(math.e * (L + Y) / Y)
    H_pf = (Hp + 2 * R_tr + M_tr * (lam_nu + 3) + 2 * Y + cl(ychoices)
            + q * (ctr * lam + 1))
    M_pf = 2 * c0 * (h + 1) * q
    R_pf = 2 * (H_pf + 4 * M_pf + 4)
    E_G = Qp + R_pf + q * ctr * lam
    K_G = (H_pf + 2 * R_tr + M_tr * (2 * lam_nu + 1) + 3 * R_pf
           + 2 * q * ctr * lam + M_pf)
    return dict(N=N, ell=ell, lam=lam, h=h, w_h=w_h, M0=M0, k=k, H_b=H_b,
                Hp=Hp, nu=nu, ld_max=ld_max, L=L, R_tr=R_tr, Qp=Qp, Y=Y,
                q=q, H_pf=H_pf, M_pf=M_pf, R_pf=R_pf, E_G=E_G, K_G=K_G,
                ref1=N * lam + mu, ref2=N * lam * lam + lam * mu)


def main():
    consts = [dict(), dict(c_rec=1, c_M=1, c_pot=1, c0=1, c1=1),
              dict(c_rec=16, c_M=32, c_pot=8, c0=16, c1=16)]
    for cs in consts:
        for mu_kind in ('0', 'N', 'N2'):
            prev = {}
            for Lg in range(10, 61, 5):
                mu = {'0': 0.0, 'N': 2.0 ** Lg,
                      'N2': 4.0 ** Lg}[mu_kind]
                v = numbers(Lg, mu, **cs)
                # F1
                if not 2 ** v['h'] < 4 * v['lam'] + 2:
                    fail("F1 2^h at N=2^%d" % Lg)
                if 4 ** v['h'] > CAP * v['lam'] ** 2:
                    fail("F1 4^h at N=2^%d" % Lg)
                if v['w_h'] > CAP * v['lam'] ** 3:
                    fail("F1 w_h at N=2^%d" % Lg)
                # F2
                r_ld = v['ld_max'] / (v['ell'] * v['lam'])
                if r_ld > CAP:
                    fail("F2 ld_max at N=2^%d" % Lg)
                if v['L'] > v['Y'] * v['ell'] ** 4:
                    fail("F2 L_max/Y_max at N=2^%d" % Lg)
                if math.log2(math.e * (v['L'] + v['Y']) / v['Y']) \
                        > 4 * v['lam']:
                    fail("F2 the logarithm of H_pf above 4 lambda at "
                         "N=2^%d" % Lg)
                # F3, F4
                rats = {}
                for key in ('nu', 'H_b', 'R_tr', 'Qp', 'Y', 'q'):
                    rats[key] = v[key] / v['ref1']
                for key in ('H_pf', 'M_pf', 'R_pf', 'E_G', 'K_G'):
                    rats[key] = v[key] / v['ref2']
                rats['ld'] = r_ld
                for key, x in rats.items():
                    if x > CAP:
                        fail("ratio %s = %.1f at N=2^%d mu=%s"
                             % (key, x, Lg, mu_kind))
                if Lg >= 40 and prev:
                    for key, x in rats.items():
                        if x > prev[key] * TOL:
                            fail("ratio %s grows at N=2^%d mu=%s (%.4g > "
                                 "%.4g)" % (key, Lg, mu_kind, x, prev[key]))
                prev = rats
    print("[G2f] ratios bounded by %g, and growing by at most %g from "
          "N=2^40 to 2^60, for 3 choices of the imported constants and "
          "mu' in {0, N, N^2}" % (CAP, TOL))
    # mutations
    det = {}
    for m in ("M1", "M2"):
        bad = False
        prev = {}
        for Lg in range(10, 61, 5):
            v = numbers(Lg, 2.0 ** Lg, mutation=m)
            rats = {key: v[key] / v['ref2']
                    for key in ('H_pf', 'M_pf', 'R_pf', 'E_G', 'K_G')}
            for key, x in rats.items():
                if x > CAP:
                    bad = True
                if Lg >= 40 and prev and x > prev[key] * TOL:
                    bad = True
            prev = rats
        det[m] = bad
        if not bad:
            fail("mutation %s not detected" % m)
    print("[G2f] mutations detected:", det)
    print("[result] %s" % ("FAIL" if FAILS else "PASS"))
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
