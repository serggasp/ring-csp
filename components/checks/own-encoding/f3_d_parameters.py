"""Check F3d: the numbers of enc:parameters-fixed with explicit constants.

Model family: n_0 = N/4 variables with domains {0..n_0} (C = 1), m_0 = N/4
comparisons, r = N/2 further constraints on B = 2 variables, |U| = n_0/2.
All quantities are those of the proofs of enc:assembly-fixed,
enc:parameters-fixed and enc:payload-fixed, with the explicit bounds written
there (record widths, code lengths, b_max under the cap (K1), kappa, the
pointer universe 3*2^{2^{k+1}}|V|, admissible counts and lengths, with the
single cap per block Delta_F = 3 + max{B,2}^2 + 4^{ell_0} links per cell
from and into a block), and the
bound of enc:messages per message type.

Reported for N = 2^10, ..., 2^60 and mu' in {0, N, N^2}:
  ratio_s = s / ((N lambda^2 + lambda mu') / log2(2 lambda)),
  d and beta as powers of N, and the outer bits against
  N/ell + N^{1/2} lambda log2(N + mu').
As ell_0 = 1 for every N < 2^{2^{15}}, the gain of log(2 lambda) cannot be
seen for real N; the script therefore also evaluates s/N in log space, for
ell up to 2^60 (lambda up to 61), where the N^{1/2} terms vanish.
Checks: ratio_s stays below a fixed cap and, in log space, does not grow
from lambda = 31 to lambda = 61; d / (N^{3/4} lambda ell^4) and
beta / (N^{3/4} ell^4) stay below a cap and do not grow from N = 2^40 to
2^60; outer bits / reference stays below a cap and does not grow there.
(For real N the polylogarithmic factors dominate N^{3/4}, so the exponent
of N itself is not informative.) Mutation (M1): keep every depth (ell_0 = 1); (M2): rank each
assembly link by log2 of the whole universe (no concavity). Both must
violate the growth check of ratio_s in log space.
Run: python3 -I f3_d_parameters.py
"""
import math

LOG2E = math.log2(math.e)
# Explicit constants of the construction are large (D ~ 2 ell digits, codes,
# records, 9|V|/B_e pieces); the caps only witness boundedness.
CAP_S, CAP_OUT, CAP_D = 4000, 4000, 1000


def lg(x):
    return math.log2(x)


def cl(x):
    return math.ceil(x)


def model(Lg, mu_over_N, mutation=None, real=True, mu_abs=None):
    """Lg = log2 N. Returns dict of bounds; densities per N if not real."""
    N = 2.0 ** Lg if real else 1.0          # in log space everything is per N
    n0 = N / 4
    m0 = N / 4
    r = N / 2
    U = n0 / 2
    Bp = 2
    ell = cl(Lg)                             # ell(n_0+r) ~ log2 N
    lam = cl(lg(2 * ell))
    ell0 = 1 if mutation == "M1" else max(1, int(math.floor(math.log(lam, 4))))
    Be = ell * ell
    kmax = int(math.floor(lg(Be)))
    kappa = kmax // ell0 + 1
    n = 2 * n0 + 1
    tests = Bp * Bp * (r + 2 * n0 + 1) + U
    items = m0 + tests
    V = n + 2 * items
    E = 1.5 * V
    D = cl(Lg) + cl(Lg + 1)                  # value digits + tie digits
    dD = cl(lg(D + 1))
    w = cl(Lg + lg(12))                      # ceil(log2(|V|+1)), |V| <= 12N
    Lw = cl(lg(2 * w))
    if real:
        mu = mu_over_N * N if mu_abs is None else mu_abs
        mu_d = mu
    else:
        mu_d = mu_over_N                     # mu' in units of N
    H0 = items * (dD + 1) + 2 * n * dD + 1.59 * V
    H1 = H0 + mu_d
    R1 = 2 * (H1 + 4 * E + 4)
    code_fixed = cl(lg(w + 1)) + 2 + 2 * Lw
    bmax = E * code_fixed + 2 * min(R1, E * w)
    r0 = 3 * (1 + dD + 1 + 1) + 2 * cl(lg(D + 2))
    rmax = r0 + 3 * (code_fixed + 2 * w)
    J2 = math.sqrt(2.0 ** Lg) if real else 0.0   # J^2 = N^{1/2}
    # edge and outcome messages
    Ke = items + n
    Pe = Ke * (dD + 2) + bmax
    s_edge = Ke * LOG2E + Pe + Ke * LOG2E + Pe * LOG2E + J2
    Ko = tests
    Po = 2 * Ko
    s_out = Ko * LOG2E + Po + Ko * LOG2E + Po * LOG2E + J2
    # assembly
    sum2k = 4 ** ell0 * kappa * V
    if mutation == "M2":
        rank = V * (lg(3 * math.e) + Lg + 2 * 2 ** (kmax + 1))
    else:
        rank = V * lg(3 * math.e * kmax) + 2 * sum2k
    Pa = (kappa + 1) * (V * (r0 + 3) + 2 * bmax)
    frame = 2 * sum2k + V * lg(rmax + 4) + V * LOG2E
    s_asm = rank + Pa + frame + kmax * J2
    s = U + s_edge + s_out + s_asm
    target = (N * lam * lam + lam * mu_d) / lg(2 * lam)
    out = dict(N=N, ell=ell, lam=lam, ell0=ell0, s=s, ratio=s / target)
    if real:
        J = math.ceil(2.0 ** (Lg / 4))
        sites_g = cl(V / J) + cl((r + 2 * n0 + 1) / J) + cl(U / J)
        WF = Be * (rmax + 3)
        Delta_F = 3 + Bp * Bp + 4 ** ell0         # single cap per block (per cell)
        links_site = 2 * Delta_F                  # channels from and into a block
        logU = lg(3 * V) + 2 ** (kmax + 1) + LOG2E
        d = sites_g * links_site * (logU + WF + lg(WF + 1) + 2 * LOG2E) + 2 * J * (2 + kmax) + U / J
        beta = sites_g * (WF + 3 * rmax)
        pieces = 8 * V / Be + 1  # bounded format: at most 8|V|/B_e + 1 hosts
        idb = cl(lg(V))
        Xbits = pieces * (idb + cl(lg(Be)) + 2) + (pieces - 1) * (dD + cl(lg(E)) + 4 * idb) \
            + 2 * (pieces - 1) * 2 * (2 * idb + dD + cl(lg(E))) + 2 * (pieces - 1) * 2 * D
        tot = s_edge + s_out + Pa + 2 * V * w * D
        obits = J * 4 * cl(lg(tot + 1)) + J * J * (2 + kmax) * 2 * cl(lg(tot + 1))
        ref = N / ell + math.sqrt(N) * lam * lg(N + mu)
        out.update(d_exp=math.log(d, N), beta_exp=math.log(beta, N), outer_ratio=(Xbits + obits) / ref,
                   d_norm=d / (N ** 0.75 * lam * ell ** 4), beta_norm=beta / (N ** 0.75 * ell ** 4))
    return out


def main():
    ok = True
    print("F3d: real N")
    print(f"{'log2N':>5} {'mu/N':>6} {'ell':>4} {'lam':>4} {'ell0':>4} {'ratio_s':>8} {'d_exp':>6} {'d_norm':>7} {'b_norm':>7} {'outer':>7}")
    rows = []
    for Lg in (10, 20, 30, 40, 50, 60):
        for mu_name, mu in (("0", 0.0), ("N", 1.0), ("N^2", None)):
            if mu is None:
                o = model(Lg, 0.0, mu_abs=(2.0 ** Lg) ** 2)
            else:
                o = model(Lg, mu)
            rows.append((Lg, o))
            print(f"{Lg:>5} {mu_name:>6} {o['ell']:>4} {o['lam']:>4} {o['ell0']:>4} {o['ratio']:>8.2f} "
                  f"{o['d_exp']:>6.3f} {o['d_norm']:>7.2f} {o['beta_norm']:>7.2f} {o['outer_ratio']:>7.1f}")
            ok &= o["ratio"] < CAP_S and o["outer_ratio"] < CAP_OUT and o["d_norm"] < CAP_D and o["beta_norm"] < CAP_D
    # d/N^{3/4}, beta/N^{3/4} polylogarithmic; outer bits O(reference): non-increasing at the top
    for key in ("d_norm", "beta_norm", "outer_ratio"):
        v40 = max(o[key] for Lg, o in rows if Lg == 40)
        v60 = max(o[key] for Lg, o in rows if Lg == 60)
        ok &= v60 <= v40 * 1.02
    print("F3d: log space (per N, J^2 terms vanish)")

    def growth(mutation):
        vals = []
        for Lg in (2 ** 15, 2 ** 20, 2 ** 30, 2 ** 40, 2 ** 60):
            o = model(Lg, 0.0, mutation=mutation, real=False)
            vals.append((o["lam"], o["ell0"], o["ratio"]))
        return vals

    base = growth(None)
    print("  correct:", [(lam, l0, round(rt, 2)) for lam, l0, rt in base])
    ok &= base[-1][2] <= base[2][2] * 1.02 and all(rt < CAP_S for _, _, rt in base)
    detected = []
    for m in ("M1", "M2"):
        g = growth(m)
        print(f"  mutation {m}:", [(lam, l0, round(rt, 2)) for lam, l0, rt in g])
        detected.append(g[-1][2] > g[2][2] * 1.02)
    assert ok, "F3d FAILED"
    assert all(detected), "a mutation was not detected"
    print("F3d: all checks passed; all mutations detected")


if __name__ == "__main__":
    main()
