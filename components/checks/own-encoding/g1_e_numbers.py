#!/usr/bin/env python3
"""Check G1e of sec:own-encoding (main.tex): the numbers of enc:locality and the parameters
of Part G (paragraph Parameters of enc:sec-G), with explicit constants.

For ell = 10..60 and ell = 2^10..2^60 (lambda = ceil(log2(2 ell))),
Delta_s = ell^2, t_i = 2^(2^i+i+1), P_i = prod_{j<i} t_j,
h = min{i : P_i >= ell^2}, bar h = floor(h/2) (written c in the code), D = 2 ell (encoding constant
C = 1), r' <= 3N, n <= 2N + 1.  Computed in log space where the numbers are
huge.  Verified:
  - 2^h < 4 lambda + 2 and 4^{bar h} <= 2^h;
  - the series sum_i (i+1)^2 4^i t_i / P_i and the ratios m_ret/n,
    m_host/n are at most the values of the infinite series (i < 60), which
    are constants independent of ell;
  - H_rec/(N lambda) is at most the constant obtained from these limits;
  - w_i / (4^i lambda) is bounded;
  - log2(V^pot_max / N) / lambda^3 is bounded, and w_nu^G / ell -> 0;
  - steps c0 (h+1) with c0 = 10 and the outcome bits of enc:checkprog
    divided by lambda are bounded.
P_{bar h} is reported against lambda (it exceeds lambda only for large ell;
enc:eq-Pc states lambda = O(P_{bar h}), checked with explicit constants in
g3_d_parameters.py).  the paper writes the
constants that only feed O(lambda) bounds (c_id, c_tr, c_I and those of
enc:eq-Pc) without values; c0 = 10 of enc:checkprog stays explicit, and the
bounds checked here are the O(.) statements with the constants printed.
Mutation (must be detected): t_i = 2^(2^i) (the factor 2^(i+1) dropped);
then m_ret/n exceeds the limit of the true series for large ell.
Run: python3 -I checks/g1_e_numbers.py   Prints "[result] PASS"/"FAIL".
"""
import math
import sys


def params(ell, mutate=False):
    lam = math.ceil(math.log2(2 * ell))
    L2D = math.log2(2 * ell * ell + 1)              # log2(2 Delta + 1)
    L4D = math.ceil(math.log2(4 * ell * ell + 2))   # ceil log2(4 Delta + 2)
    lt = lambda i: (2 ** i) if mutate else (2 ** i + i + 1)          # log2 t_i
    lP = lambda i: sum(lt(j) for j in range(i))                       # log2 P_i
    h = 0
    while lP(h) < 2 * math.log2(ell):
        h += 1
    c = h // 2
    D = 2 * ell
    ratio = lambda i: 2.0 ** (lt(i) - lP(i))                          # t_i / P_i
    inv = lambda i: 2.0 ** (-lP(i))                                   # 1 / P_i
    ser = sum((i + 1) ** 2 * 4 ** i * ratio(i) for i in range(h))
    mret = sum(2 * ratio(i) + 2 * inv(i) for i in range(h))           # m_ret / n
    mhost = sum(2 * 4 ** i * (2 * ratio(i) + 2 * inv(i)) for i in range(h))
    e_over_P = sum(inv(i) + (4 * ratio(i) + 8 * inv(i)) * 4 ** i * L4D for i in range(h))
    # H_rec / N with n <= 2N + 1 ~ 2N, r' <= 3N
    rho = 3.0
    Vmax = 2 + 2 * (2 * mret + rho)
    Hrec = 2 * e_over_P + (2 * mret + rho) * math.ceil(math.log2(2 * D)) \
        + 4 * math.ceil(math.log2(D + 1)) + Vmax * math.log2(3)
    w = lambda i: math.ceil(32 * 4 ** i * L2D) + 1
    wratio = max(w(i) / (4 ** i * lam) for i in range(h + 1))
    # V^pot_max / N <= 2 + 2 rho... + 8 sum_i t_i (2 Delta + 1)^{2 4^i} (n ~ 2N)
    lvp = math.log2(8 * h) + max(lt(i) + 2 * 4 ** i * L2D for i in range(h))
    steps = 10 * (h + 1)
    bits = sum(3 + math.ceil(math.log2(2 * 2 ** lt(i) + 2)) if lt(i) < 900 else 3 + lt(i) + 2
               for i in range(h)) \
        + sum(6 * math.ceil(math.log2(2 * w(i + 1) + 1)) for i in range(h)) \
        + math.ceil(math.log2(2 * D + 1))
    return dict(ell=ell, lam=lam, h=h, c=c, ser=ser, mret=mret, mhost=mhost,
                Hrec_over_Nlam=Hrec / lam, wratio=wratio, lvp_over_lam3=lvp / lam ** 3,
                wnu_over_ell=(math.log2(ell) + 2 + lvp) / ell if ell < 2 ** 1000 else 0.0,
                steps=steps, bits_over_lam=bits / lam, Pc=lP(c), lP=lP)


def main():
    ok = True
    rows = [params(l) for l in range(10, 61)] + [params(2 ** k) for k in range(10, 61)]
    for r in rows:
        if not (2 ** r['h'] < 4 * r['lam'] + 2 and 4 ** r['c'] <= 2 ** r['h']):
            ok = False
            print("  FAIL 2^h or 4^c at ell", r['ell'])
    big = [r for r in rows if r['ell'] >= 2 ** 10]
    lt = lambda i: 2 ** i + i + 1
    lP = lambda i: sum(lt(j) for j in range(i))
    lim = {'ser': sum((i + 1) ** 2 * 4 ** i * 2.0 ** (lt(i) - lP(i)) for i in range(60)),
           'mret': sum(2 * 2.0 ** (lt(i) - lP(i)) + 2 * 2.0 ** (-lP(i)) for i in range(60)),
           'mhost': sum(2 * 4 ** i * (2 * 2.0 ** (lt(i) - lP(i)) + 2 * 2.0 ** (-lP(i)))
                        for i in range(60))}
    for key in ('ser', 'mret', 'mhost'):
        mx = max(r[key] for r in rows)
        print("%-6s max over all ell %.4f, limit of the series %.4f" % (key, mx, lim[key]))
        if mx > lim[key] + 1e-9:
            ok = False
    # H_rec/N <= 2 sum_i e_i/P_i + (2 m_ret/n + 3) ceil log2(4 ell) + 4 ceil log2(2 ell + 1)
    #           + V_max/N log2 3, with ceil log2(4 Delta + 2) <= 2 lambda + 3,
    # ceil log2(4 ell) = lambda + 1, ceil log2(2 ell + 1) <= lambda + 1, lambda >= 5:
    sP = lambda i: 2.0 ** (-lP(i))
    cH = 2 * sum(0.2 * sP(i) + (4 * 2.0 ** (lt(i) - lP(i)) + 8 * sP(i)) * 4 ** i * 2.6
                 for i in range(60)) \
        + (2 * lim['mret'] + 3) * 1.2 + 4 * 1.2 + (2 + 2 * (2 * lim['mret'] + 3)) * math.log2(3) * 0.2
    for key in ('Hrec_over_Nlam', 'wratio', 'lvp_over_lam3', 'bits_over_lam'):
        vals = [r[key] for r in rows]
        print("%-15s ell=10: %.2f  ell=2^10: %.2f  ell=2^60: %.2f  max: %.2f"
              % (key, vals[0], big[0][key], big[-1][key], max(vals)))
    if max(r['Hrec_over_Nlam'] for r in rows) > cH:
        ok = False
    print("constant bound on H_rec/(N lambda): %.1f" % cH)
    if max(r['wratio'] for r in rows) > 32 * 3 + 2:
        ok = False
    if max(r['lvp_over_lam3'] for r in rows) > 64:
        ok = False
    if max(r['bits_over_lam'] for r in rows) > 60:
        ok = False
    wn = [(r['ell'], r['wnu_over_ell']) for r in big]
    print("w_nu^G / ell at ell = 2^10, 2^20, 2^30: %.3g %.3g %.3g"
          % (wn[0][1], wn[10][1], wn[20][1]))
    if not (wn[20][1] < wn[10][1] < wn[0][1] and wn[20][1] < 1e-3):
        ok = False
    print("h, c, log2 P_c, lambda at ell = 10, 60, 2^10, 2^30, 2^60:",
          [(r['h'], r['c'], r['Pc'], r['lam']) for r in (rows[0], rows[50], big[0], big[20], big[-1])])
    print("largest c0 (h + 1):", max(r['steps'] for r in rows))
    m0, m1 = params(2 ** 10, True)['mret'], params(2 ** 60, True)['mret']
    det = m1 > lim['mret']
    print("mutation 't_i = 2^(2^i)': m_ret/n %.2f at 2^10, %.2f at 2^60; detected: %s" % (m0, m1, det))
    ok = ok and det
    print("[result]", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
