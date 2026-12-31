#!/usr/bin/env python3
"""Check F1e of sec:own-encoding (main.tex): lemma enc:rounding-fixed.

On tiny structures as in f1_kruskal_count.py, with random A of values below
2^mu', we run the pipeline of enc:rounding-fixed in exact rationals.  For
every F, every pair (f,T) of fields passing the direction checks and
spanning trees containing the copy edges (false trees included) with
(f,T) pin-consistent and F(f,T) = F, the tree tests of the non-tree edges
use the naming "least vertex of the component of T^{>e}" in w_nu bits.
The valid codes of each test are counted per case: for a grade rho and a
branch +-eta_rho' with 0 < rho' < w_nu, the valid summands (xi, zeta) are
the xi in F_rho' with f_x(xi) = f_x'(xi), with zeta = f_x(xi), each with
coefficient +-2^-(rho'+lambda_nu); for rho' = w_nu the summand y = x is
valid exactly if x = x'.  Multiplying out over the non-tree edges with
total grade at most R gives the unsigned counts N_{sigma,e}(A).  The
paper's case (sigma,E), coefficient sigma 2^{-E}, 0 <= E <= E_1, is the
code's (sigma,e).  Tested:
  E1  |S_F(A) - sum sigma 2^-e N_{sigma,e}(A)| <= 1/16 and rounding gives
      S_F(A), with R = R_1 of sec:own-encoding (main.tex) and with R = 2(H_1+4M+4) for the
      least H_1 with ||S_F||_1 <= 2^H_1 and the actual largest number M of
      tests in a term;
  E2  every case has 0 <= e <= E_1, and 0 <= N_{sigma,e}(A) < 2^K;
  E3  Z_A = sum_F 2^F S_F(A) equals the brute-force sum over assignments.
At these sizes w_nu < 8, so R >= 8M > (number of tests) * w_nu and both
truncations keep every grade tuple: E1 then tests the expansion by codes,
the grouping by case and the rounding, not the truncation error (that is
tested in ../equality_expansion.py).
Mutations (each must be detected):
  M1  a naming that is not injective (constant): rounding misses S_F(A);
  M2  truncation at R = (number of tests), below the bound of
      lem:truncation: the error exceeds 1/16 somewhere.
Run: python3 -I checks/f1_rounding.py   Prints "[result] PASS" or "FAIL".
"""
import itertools
import math
import os
import random
import sys
from fractions import Fraction

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from f1_common import clog2  # noqa: E402
from f1_kruskal_count import random_structure, value_fn  # noqa: E402
from f1_record_identity import local_fields  # noqa: E402
import f1_codes  # noqa: E402

SEED = 20270101
FAILS = []
STATS = dict(false=0, pairs=0)


def fail(s):
    FAILS.append(s)
    if len(FAILS) <= 15:
        print("  FAIL", s)


def valid_code_cases(x, xp, w, rho):
    """{(sigma, e): number of valid codes} for one test of grade rho."""
    lam = clog2(2 * w)
    out = {}
    for sg, rp in ((1, rho), (-1, rho - 1)):
        if rp == 0:
            continue
        if rp < w:
            deg = rp + lam
            m = f1_codes.irreducibles(deg)[0]
            cnt = sum(1 for xi in range(1 << deg)
                      if f1_codes.f_eval(x, w, xi, m) == f1_codes.f_eval(xp, w, xi, m))
            if cnt:
                out[(sg, deg)] = out.get((sg, deg), 0) + cnt
        else:
            if x == xp:
                out[(sg, 0)] = out.get((sg, 0), 0) + 1
    return out


def test_words(S, f, T, wnu, naming):
    words = []
    for e in range(S.M1):
        if e in T:
            continue
        pe = S.prio(f, e)
        cid = S.comps([k for k in T if S.prio(f, k) > pe])
        name = {}
        for x in range(S.nv):
            name.setdefault(cid[x], x)
        u, v, _, _ = S.edges[e]
        if naming == 'least':
            words.append((name[cid[u]], name[cid[v]]))
        else:
            words.append((0, 0))
    return words


def expand(words, wnu, R):
    """{(sigma, e): count} over code tuples with total grade <= R."""
    cur = {(0, 1, 0): 1}                # (total grade, sigma, e) -> count
    for x, xp in words:
        nxt = {}
        per = {rho: valid_code_cases(x, xp, wnu, rho) for rho in range(1, wnu + 1)}
        for (g, sg, e), c in cur.items():
            for rho, d in per.items():
                if g + rho > R:
                    continue
                for (s2, e2), c2 in d.items():
                    k = (g + rho, sg * s2, e + e2)
                    nxt[k] = nxt.get(k, 0) + c * c2
        cur = nxt
    out = {}
    for (g, sg, e), c in cur.items():
        out[(sg, e)] = out.get((sg, e), 0) + c
    return out


def run(S, A, naming='least', Rmode='R1'):
    """Return (list of (F, S_F, approx), max e, max N, numbers)."""
    trees = list(S.spanning_trees())
    nV, M1 = S.nv, S.M1
    wnu = clog2(nV + 1)
    lamnu = clog2(2 * wnu)
    D, n = S.D, S.n
    m1 = len(S.arcs)
    rp = len(S.tests)
    Phi = (2 * D) ** (m1 + rp) * (D + 1) ** (2 * n)
    mu = max(1, max(A.values()).bit_length())
    H0 = math.ceil(math.log2(Phi)) + math.ceil(nV * math.log2(3))
    Hp = H0 + mu
    R1 = 2 * (Hp + 4 * M1 + 4)
    E1 = R1 + M1 * lamnu
    K = Hp + 3 * R1 + M1 * (2 * lamnu + 1)
    exact = {}
    pairs = {}
    for f in local_fields(S):
        Ts = S.kruskal(f)
        vp = S.varpi(f, value_fn)
        a = A[S.aU(f)]
        for T in trees:
            pc, F = S.pin_consistent_and_F(f, T)
            if not pc:
                continue
            t = vp * a
            if t and T != Ts:
                STATS['false'] += 1
            if t:
                STATS['pairs'] += 1
            if T == Ts:
                exact[F] = exact.get(F, 0) + t
            pairs.setdefault(F, []).append((f, T, t))
    results = []
    maxe, maxN = 0, 0
    for F, lst in pairs.items():
        norm = sum(abs(t) for _, _, t in lst)
        k = M1 - nV + 1
        if Rmode == 'R1':
            R = R1
        elif Rmode == 'H1':
            H1 = max(0, math.ceil(math.log2(norm))) if norm else 0
            R = 2 * (H1 + 4 * k + 4)
        else:
            R = k
        Ncase = {}
        for f, T, t in lst:
            if t == 0:
                continue
            for (sg, e), c in expand(test_words(S, f, T, wnu, naming), wnu, R).items():
                Ncase[(sg, e)] = Ncase.get((sg, e), 0) + c * A[S.aU(f)]
        approx = sum(Fraction(sg, 1 << e) * c for (sg, e), c in Ncase.items())
        for (sg, e), c in Ncase.items():
            maxe = max(maxe, e)
            maxN = max(maxN, c)
        results.append((F, exact.get(F, 0), approx))
    return results, maxe, maxN, dict(E1=E1, K=K, R1=R1)


def main():
    rnd = random.Random(SEED)
    nstruct = nF = nnz = 0
    configs = [(2, 1, 2), (2, 2, 2), (3, 1, 2), (3, 2, 1), (2, 3, 1), (3, 3, 1),
               (3, 2, 3), (4, 1, 3), (4, 2, 3)]
    for n, Dval, nitems in configs:
        for rep in range(15):
            S = random_structure(rnd, n, Dval, nitems)
            A = {a: rnd.randrange(8) for a in itertools.product((0, 1), repeat=len(S.U))}
            z = 0
            for a in S.assignments():
                if all(a[x] <= a[y] and S.key(x, a[x]) < S.key(y, a[y]) for x, y in S.arcs):
                    p = 1
                    for c in S.further:
                        p *= value_fn(c, {x: a[x] for x in c[1]})
                    z += p * A[tuple(a[u] for u in S.U)]
            for Rmode in ('R1', 'H1'):
                res, maxe, maxN, num = run(S, A, 'least', Rmode)
                tot = 0
                for F, ex, ap in res:
                    nF += 1
                    nnz += ex != 0
                    if abs(ex - ap) > Fraction(1, 16):
                        fail("E1 error %s (R mode %s)" % (float(ex - ap), Rmode))
                    if math.floor(ap + Fraction(1, 2)) != ex:
                        fail("E1 rounding")
                    tot += (1 << F) * ex
                if maxe > num['E1'] or maxN >= 1 << num['K']:
                    fail("E2 bounds")
                if tot != z:
                    fail("E3 Z_A %d vs %d" % (tot, z))
            nstruct += 1
    print("structures %d, (F, R-mode) sums %d (S_F != 0 in %d), pairs (f,T) with nonzero "
          "weight %d (counted once per R mode), of them with a false tree %d, failures %d"
          % (nstruct, nF, nnz, STATS['pairs'], STATS['false'], len(FAILS)))
    nf = len(FAILS)
    rnd = random.Random(SEED + 5)
    det1 = det2 = False
    for _ in range(30):
        S = random_structure(rnd, 3, 1, 2)
        A = {a: rnd.randrange(1, 8) for a in itertools.product((0, 1), repeat=len(S.U))}
        if not det1:
            res, _, _, _ = run(S, A, 'broken', 'R1')
            det1 = any(math.floor(ap + Fraction(1, 2)) != ex for F, ex, ap in res)
        if not det2:
            res, _, _, _ = run(S, A, 'least', 'tiny')
            det2 = any(abs(ex - ap) > Fraction(1, 16) for F, ex, ap in res)
        if det1 and det2:
            break
    print("mutation M1 (non-injective naming) detected:", det1)
    print("mutation M2 (truncation below the bound) detected:", det2)
    ok = nf == 0 and det1 and det2 and nnz > 0 and STATS['false'] > 0
    print("[result]", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
